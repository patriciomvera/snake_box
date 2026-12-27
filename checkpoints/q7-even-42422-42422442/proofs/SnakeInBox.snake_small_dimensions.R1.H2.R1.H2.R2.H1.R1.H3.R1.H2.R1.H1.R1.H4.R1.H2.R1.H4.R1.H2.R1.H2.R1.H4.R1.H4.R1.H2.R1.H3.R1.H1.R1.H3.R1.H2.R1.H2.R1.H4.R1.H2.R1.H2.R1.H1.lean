import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s42954 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 1062940778772693030) (lf 57349)) (node (lf 12550627467) (lf 1144016568389681187) (lf 12550627467) (lf 12550627467)) (node (lf 125908377215173) (lf 927853678659469376) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 1071931485487235080) (lf 1892547) (lf 1892547))) (node (node (lf 40133852209157) (lf 3162443) (lf 1062952878501363768) (lf 40133852209157)) (node (lf 31339370061863) (lf 6862900443329807499280) (lf 31339370061863) (lf 31339370061863)) (node (lf 100344237589254090412032012) (lf 116011094343692) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 6789149493632830849036) (lf 16040960235) (lf 16040960235))) (node (node (lf 17043571204107) (lf 3408249) (lf 17043571204107) (lf 17043571204107)) (node (lf 1369129474381381648) (lf 7822257240352062128152) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 8117540287063797563540) (lf 1071979317867429924) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389566579) (lf 1062927584633159694) (lf 8389566579) (lf 8389566579))) (node (node (lf 1677893637) (lf 954852741401444376) (lf 1677893637) (lf 1677893637)) (node (lf 11584834533905444192282) (lf 837761893963087912) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2056415) (lf 12617146448) (lf 2056415) (lf 2056415)) (node (lf 141304224653533) (lf 103366039699506) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1335435) (lf 3490079) (lf 1062942977795948586) (lf 1335435)) (node (lf 105014166282383) (lf 138551552344128) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893181639) (lf 9371864833728054919240) (lf 13893181639) (lf 13893181639)) (node (lf 7315693605) (lf 1044909887320621064) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261111943) (lf 3244369) (lf 1062957276816310340) (lf 110512261111943)) (node (lf 92919941079177) (lf 7527109330774125920272) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 1062972117136277518) (lf 1695823) (lf 1695823)) (node (lf 15906726093) (lf 882782497342357516) (lf 15906726093) (lf 15906726093))) (node (node (lf 113809185431687) (lf 3383707) (lf 113809185431687) (lf 113809185431687)) (node (lf 12685041829) (lf 7822338305145354944536) (lf 12685041829) (lf 12685041829)) (node (lf 1777875) (lf 122606955397162) (lf 1777875) (lf 1777875)) (node (lf 1040503) (lf 140748226986004) (lf 1040503) (lf 1040503))) (node (node (lf 2080563219) (lf 86865713848350) (lf 2080563219) (lf 2080563219)) (node (lf 9224227824150620029098) (lf 7600959370658021179432) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 761941) (lf 134148203896912) (lf 761941) (lf 761941)) (node (lf 14093884494345342271550) (lf 127555966599272) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 9463472261) (lf 3162419) (lf 1062947375842476080) (lf 9463472261)) (node (lf 319523) (lf 1144026463994478659) (lf 319523) (lf 319523)) (node (lf 99135754527527676485861384) (lf 9372081009808703979598) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 639588118269378572) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454317793767399556) (lf 3490139) (lf 1062957271447371844) (lf 7379454317793767399556)) (node (lf 15771984011) (lf 7600977371862391160848) (lf 15771984011) (lf 15771984011)) (node (lf 1071978770998018190) (lf 14966587440) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1958123) (lf 1044938477039058956) (lf 1958123) (lf 1958123))) (node (node (lf 26939175854089) (lf 79169334018064) (lf 26939175854089) (lf 26939175854089)) (node (lf 846777896962130068) (lf 7600815249972386922526) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 6510288981) (lf 14966816816) (lf 6510288981) (lf 6510288981)) (node (lf 2056315) (lf 1062930883168305172) (lf 2056315) (lf 2056315))) (node (node (lf 31337759285257) (lf 92363272028195) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114325179) (lf 9298167911833444024360) (lf 17114325179) (lf 17114325179)) (node (lf 1827023) (lf 8781280757807751200776) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 8707610890496253411364) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3473729) (lf 1071964470836232240) (lf 9597689991)) (node (lf 10847144904496058220550) (lf 1144052852273938467) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893214411) (lf 122608164077576) (lf 13893214411) (lf 13893214411)) (node (lf 7047258185) (lf 882793497290637324) (lf 7047258185) (lf 7047258185))) (node (node (lf 106507) (lf 3342697) (lf 106507) (lf 106507)) (node (lf 12819193999) (lf 8264852997332330070040) (lf 12819193999) (lf 12819193999)) (node (lf 696403) (lf 90165523906596) (lf 696403) (lf 696403)) (node (lf 15973843176) (lf 8707529813608332689422) (lf 15973843176) (lf 15973843176))) (node (node (lf 720655664502898824) (lf 734173610880778264) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1107989974287270054) (lf 1008893184392560670) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 761931) (lf 1004407182856798264) (lf 761931) (lf 761931)) (node (lf 16846315707) (lf 828755800662409258) (lf 16846315707) (lf 16846315707))) (node (node (lf 7969714099905612644488) (lf 1144021519011135528) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 581699) (lf 9298077849736501100602) (lf 581699) (lf 581699)) (node (lf 843877) (lf 738665111048454152) (lf 843877) (lf 843877)) (node (lf 3162383) (lf 103365099520036) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155655) (lf 3490073) (lf 882808892198256678) (lf 155655)) (node (lf 156136825372692) (lf 109964249595968) (lf 156136825372692) (lf 156136825372692)) (node (lf 125908377182341) (lf 1144026463994478656) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925283) (lf 828737103596027912) (lf 1925283) (lf 1925283))) (node (node (lf 40134926082057) (lf 3391821) (lf 9002893914660080746552) (lf 40134926082057)) (node (lf 57728185999399) (lf 9297870661063897497616) (lf 57728185999399) (lf 57728185999399)) (node (lf 112713566560397) (lf 140746884276236) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846282987) (lf 8707610877302113878028) (lf 16846282987) (lf 16846282987))) (node (node (lf 43432789811215) (lf 3506553) (lf 43432789811215) (lf 43432789811215)) (node (lf 1378164161560985618) (lf 900803493190172696) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 729171) (lf 91265035534374) (lf 729171) (lf 729171)) (node (lf 7852564565) (lf 103363623125006) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268876947) (lf 1008913529116033048) (lf 10268876947) (lf 10268876947)) (node (lf 11585104749883086422042) (lf 7822257249148155150376) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1728667) (lf 129754989428819) (lf 1728667) (lf 1728667)) (node (lf 139104664527037) (lf 140749435043890) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 1153022671085568042) (lf 7158066364012550996100)) (node (lf 8191210140627843072142) (lf 927851487487967304) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893165191) (lf 9371954905720602493000) (lf 13893165191) (lf 13893165191)) (node (lf 15906709733) (lf 1153049057083326472) (lf 15906709733) (lf 15906709733))) (node (node (lf 92919001325701) (lf 3391829) (lf 129754989428816) (lf 92919001325701)) (node (lf 101716168319113) (lf 9371783738148436525072) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028331806735) (lf 950350790772703252) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980484301) (lf 1098955282677366796) (lf 16980484301) (lf 16980484301))) (node (node (lf 10671480971) (lf 3506559) (lf 10671480971) (lf 10671480971)) (node (lf 16443138213) (lf 9298086838244058185752) (lf 16443138213) (lf 16443138213)) (node (lf 1777815) (lf 122608164356138) (lf 1777815) (lf 1777815)) (node (lf 17114783975) (lf 828743699055116308) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671562903) (lf 900827138461597726) (lf 10671562903) (lf 10671562903)) (node (lf 9224227823600260169882) (lf 7600977385056530694184) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305045) (lf 1099008065611399276) (lf 15101305045) (lf 15101305045)) (node (lf 140204578824383) (lf 140750240350270) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 10000375941) (lf 3326259) (lf 1062950674377408560) (lf 10000375941)) (node (lf 1368227) (lf 1135020368882270286) (lf 1368227) (lf 1368227)) (node (lf 128106595131529) (lf 9372081019704308629600) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 6124985642184786214924) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 3408225) (lf 8781713136357328388164) (lf 9597722763)) (node (lf 7315267627) (lf 8265096187314162008080) (lf 7315267627) (lf 7315267627)) (node (lf 44535523155985) (lf 14966816928) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718415) (lf 140750105968652) (lf 17114718415) (lf 17114718415))) (node (node (lf 44531361882121) (lf 927848735286345744) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098981675118133396) (lf 9371702681051725103134) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 6510288969) (lf 14965932080) (lf 6510288969) (lf 6510288969)) (node (lf 8389615675) (lf 90170691289124) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054252196339615170568) (lf 900812295390167080) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 2089151) (lf 918836583665762362) (lf 2089151) (lf 2089151)) (node (lf 12986944728738600517712) (lf 8707502788712033533960) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260675) (lf 8707628904894762926116) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134610055) (lf 3178821) (lf 17180524592) (lf 10134610055)) (node (lf 15503532199) (lf 5829855753602429288464) (lf 15503532199) (lf 15503532199)) (node (lf 13893197963) (lf 1044951121154342920) (lf 13893197963) (lf 13893197963)) (node (lf 15638257833) (lf 140748226920460) (lf 15638257833) (lf 15638257833))) (node (node (lf 5167521805) (lf 3162479) (lf 5167521805) (lf 5167521805)) (node (lf 16040583335) (lf 756688304577249304) (lf 16040583335) (lf 16040583335)) (node (lf 1728707) (lf 1004403882979688484) (lf 1728707) (lf 1728707)) (node (lf 1990771) (lf 140748226936846) (lf 1990771) (lf 1990771))) (node (node (lf 87970662170760) (lf 878294296514854936) (lf 87970662170760) (lf 87970662170760)) (node (lf 1107989973884518550) (lf 8265042151815214858270) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1007699) (lf 1044951124375568440) (lf 1007699) (lf 1007699)) (node (lf 14020088513050675347548) (lf 1062942981286101034) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7969822190145161560200) (lf 107214866481210) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1663171) (lf 8265096210403906191418) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 846767998537875464) (lf 942183) (lf 942183)) (node (lf 3326223) (lf 1098981674178215972) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 8707745999584586399782) (lf 1204357)) (node (lf 1302559) (lf 113262784528448) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 1144027563506122816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 1044938476770623496) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760605869319544422404) (lf 3539277) (lf 140749837041720) (lf 79791760605869319544422404)) (node (lf 57727649128485) (lf 7527028265980833103888) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886822541) (lf 1004392886386851854) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 846770197829599244) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961593089371192508422) (lf 3375485) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1990835) (lf 1008889885857677336) (lf 1990835) (lf 1990835)) (node (lf 680007) (lf 1004403883113906214) (lf 680007) (lf 680007)) (node (lf 16443662549) (lf 1062927584633421838) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108257235077) (lf 1135014318682636312) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916399583387) (lf 900812289283194920) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956932425629850) (lf 130856850522222) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513899808129212) (lf 101165807829048) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483101701) (lf 3227943) (lf 1098981674580869162) (lf 2483101701)) (node (lf 123705863954577) (lf 1144024269602144328) (lf 123705863954577) (lf 123705863954577)) (node (lf 57729796874309) (lf 8265096220299510841420) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 720654015100207116) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187435657) (lf 3539285) (lf 140753059151976) (lf 110511187435657)) (node (lf 828755251310133384) (lf 954842291477413904) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100949364644900102929465414) (lf 1004403881905946644) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438324303) (lf 7231952416195958210572) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 113810124955783) (lf 139651063988259) (lf 113810124955783) (lf 113810124955783)) (node (lf 16443220153) (lf 9371900836136794882072) (lf 16443220153) (lf 16443220153)) (node (lf 1827015) (lf 1044951123436044330) (lf 1827015) (lf 1827015)) (node (lf 7852597305) (lf 1071938082557001748) (lf 7852597305) (lf 7852597305))) (node (node (lf 1237139) (lf 954870333990141982) (lf 1237139) (lf 1237139)) (node (lf 35738356244511) (lf 9371864816135868874792) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980353237) (lf 720652915320127496) (lf 16980353237) (lf 16980353237)) (node (lf 9445881518900173848766) (lf 17181179984) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 12617121840) (lf 13221666949)) (node (lf 10773348921001831055364) (lf 1008922877850550356) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8560262138234951729288) (lf 1004392885984198664) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 666609716033650700) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403045515) (lf 3539297) (lf 10403045515) (lf 10403045515)) (node (lf 3288637453) (lf 9371954874934276915216) (lf 3288637453) (lf 3288637453)) (node (lf 53331750395977) (lf 129757338665068) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718439) (lf 1153029266142167052) (lf 17114718439) (lf 17114718439))) (node (node (lf 10035389073414974177288) (lf 954870333050617872) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12819308711) (lf 7822257243650597011486) (lf 12819308711) (lf 12819308711)) (node (lf 5973286937) (lf 17181696048) (lf 5973286937) (lf 5973286937)) (node (lf 8255332411) (lf 1098968479770247204) (lf 8255332411) (lf 8255332411))) (node (node (lf 101715631349911) (lf 918841537642201128) (lf 101715631349911) (lf 101715631349911)) (node (lf 1441187619047669808) (lf 1135009369000771642) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457315920) (lf 87970057420808) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326211) (lf 1044925280483147812) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 7010591508201761865778) (lf 13356032135)) (node (lf 1368199) (lf 7379382255796850196496) (lf 1368199) (lf 1368199)) (node (lf 59928551710789) (lf 87970326142988) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108474212521) (lf 6789140486433576091660) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112709673787525) (lf 3342703) (lf 112709673787525) (lf 112709673787525)) (node (lf 130854635782310) (lf 7822176175558769311768) (lf 130854635782310) (lf 130854635782310)) (node (lf 64327135043605) (lf 950367284521107492) (lf 64327135043605) (lf 64327135043605)) (node (lf 111830139851395719213236274) (lf 747675606690611214) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3422740499) (lf 107212584779800) (lf 3422740499) (lf 3422740499)) (node (lf 4362543129) (lf 9298077834343338311710) (lf 4362543129) (lf 4362543129)) (node (lf 1007643) (lf 1098994319904112696) (lf 1007643) (lf 1007643)) (node (lf 14020088513050675347548) (lf 101165807632432) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 221195) (lf 927848738104918074) (lf 221195) (lf 221195)) (node (lf 42336097181701) (lf 9371954898024021098554) (lf 42336097181701) (lf 42336097181701)) (node (lf 106994141370981130044981282) (lf 765686706665242632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 8781713118765142343716) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 828755793683021866) (lf 1204359)) (node (lf 10551960982613777367054) (lf 116561319460928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 6912811079) (lf 1135030259721961536) (lf 6912811079) (lf 6912811079)) (node (lf 7047258181) (lf 855758701360300040) (lf 7047258181) (lf 7047258181))) (node (node (lf 92918464454791) (lf 3457359) (lf 1062953978281427006) (lf 92918464454791)) (node (lf 31339370061833) (lf 9297915697060171284496) (lf 31339370061833) (lf 31339370061833)) (node (lf 1062962225558880396) (lf 950360685974847502) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389501029) (lf 8781415867995595816972) (lf 8389501029) (lf 8389501029))) (node (node (lf 9731956875) (lf 3473789) (lf 9731956875) (lf 9731956875)) (node (lf 16308986035) (lf 7822320290746845429784) (lf 16308986035) (lf 16308986035)) (node (lf 974919) (lf 1098994318696153126) (lf 974919) (lf 974919)) (node (lf 16443547861) (lf 765699907515662356) (lf 16443547861) (lf 16443547861))) (node (node (lf 1237015) (lf 756694358199435294) (lf 1237015) (lf 1237015)) (node (lf 138001528610987) (lf 1008898681950699560) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389402717) (lf 1062972120357503038) (lf 8389402717) (lf 8389402717)) (node (lf 69827243663423) (lf 140749837697080) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 4630618117) (lf 3375405) (lf 1062942977796210730) (lf 4630618117)) (node (lf 123156108132504) (lf 1008918479804039244) (lf 123156108132504) (lf 123156108132504)) (node (lf 99135754527527676485877828) (lf 9372081008709192351820) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 639588116121894924) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379382255801213173892) (lf 3539287) (lf 140753461805166) (lf 7379382255801213173892)) (node (lf 1044936279962452104) (lf 7527172381168909221904) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 131405532684431) (lf 122606553661476) (lf 131405532684431) (lf 131405532684431)) (node (lf 1648386740300103758) (lf 1153022669072302092) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 1187857) (lf 878294295977984016) (lf 1187857) (lf 1187857)) (node (lf 12684927125) (lf 6862945487022662680606) (lf 12684927125) (lf 12684927125)) (node (lf 1630359) (lf 1098994318964588586) (lf 1630359) (lf 1630359)) (node (lf 1693418338862694456) (lf 8560117993903508357140) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1253401) (lf 1144003926154002462) (lf 1253401) (lf 1253401)) (node (lf 1432179870104240158) (lf 9371873823335123632168) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 778319) (lf 6789032397843495747592) (lf 778319) (lf 778319)) (node (lf 17249067233) (lf 747687701318516772) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 134153036005424) (lf 2617319431)) (node (lf 1026913085091496068) (lf 1135030264486920288) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302231115) (lf 122604673695752) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 738678309214519308) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624500363) (lf 3342691) (lf 13624500363) (lf 13624500363)) (node (lf 1351139264657915916) (lf 711652308303462424) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 12396576851988690042896) (lf 950350791846445092) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17248936169) (lf 140746884251660) (lf 17248936169) (lf 17248936169))) (node (node (lf 79724190736521) (lf 1134986279256612880) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819259559) (lf 900806791725056030) (lf 12819259559) (lf 12819259559)) (node (lf 14564368537) (lf 1062965522482430002) (lf 14564368537) (lf 14564368537)) (node (lf 16980598971) (lf 103365234393126) (lf 16980598971) (lf 16980598971))) (node (node (lf 119307280490633) (lf 954870334661230632) (lf 119307280490633) (lf 119307280490633)) (node (lf 1441187619047669808) (lf 9298059835337991585850) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976714764448) (lf 140748226887688) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211529) (lf 846777896021721124) (lf 3211529) (lf 3211529)))) (node (node (node (lf 22541129293831) (lf 3408201) (lf 8781713126461723738162) (lf 22541129293831)) (node (lf 26940786663461) (lf 8264825971336519286800) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 1004396184787566604) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 8781388846397831544844) (lf 7449976939) (lf 7449976939))) (node (node (lf 112159850864778) (lf 3277173) (lf 112159850864778) (lf 112159850864778)) (node (lf 4362477609) (lf 837753097870065688) (lf 4362477609) (lf 4362477609)) (node (lf 134705007206597) (lf 1044951123033391140) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880243) (lf 828740400520232974) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 918817891967852568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416524441) (lf 9371900839435329765406) (lf 12416524441) (lf 12416524441)) (node (lf 1810635) (lf 140752455139384) (lf 1810635) (lf 1810635)) (node (lf 139105067245805) (lf 127554087092272) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10671579283) (lf 954870335869190202) (lf 10671579283) (lf 10671579283)) (node (lf 97926681115943859833552900) (lf 954873077803057216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 103363220209672) (lf 1876163) (lf 1876163)) (node (lf 3277077) (lf 828753594659766310) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3408153) (lf 140748628820006) (lf 90117)) (node (lf 837756402512576650) (lf 1144016570873266234) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 117111478853765) (lf 954875276826345536) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 140746615554056) (lf 1892515) (lf 1892515))) (node (node (lf 22541666230281) (lf 3195211) (lf 140750106329144) (lf 22541666230281)) (node (lf 26940786663433) (lf 711647910256951312) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114947084) (lf 122608164110348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846266603) (lf 846767998806310924) (lf 16846266603) (lf 16846266603))) (node (node (lf 43431850270731) (lf 3424633) (lf 43431850270731) (lf 43431850270731)) (node (lf 1466419) (lf 8264979098121896673304) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 1098994318561935396) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852679253) (lf 140747018207246) (lf 7852679253) (lf 7852679253))) (node (node (lf 5704458261) (lf 954846689523949592) (lf 5704458261) (lf 5704458261)) (node (lf 11585104751532957909034) (lf 7379535391378320605224) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1826971) (lf 14161510480) (lf 1826971) (lf 1826971)) (node (lf 141304224653501) (lf 855781796473192498) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1597579) (lf 3522847) (lf 1071950177184907306) (lf 1597579)) (node (lf 8191075032088930599054) (lf 139648916504640) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15503794375) (lf 9371873840927309676616) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 1062924286098538504) (lf 7852564549) (lf 7852564549))) (node (node (lf 84122371432581) (lf 3293521) (lf 1071964476071067716) (lf 84122371432581)) (node (lf 128104447402149) (lf 7822257235954015617040) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028331806795) (lf 140752454795278) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104127639757) (lf 76971183046668) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10671497359) (lf 3408255) (lf 10671497359) (lf 10671497359)) (node (lf 12685041813) (lf 9298077831044803428376) (lf 12685041813) (lf 12685041813)) (node (lf 1827033) (lf 950357389318963242) (lf 1827033) (lf 1827033)) (node (lf 974951) (lf 8707610881700160389140) (lf 974951) (lf 974951))) (node (node (lf 2080563207) (lf 89620801388574) (lf 2080563207) (lf 2080563207)) (node (lf 9224227824150620029082) (lf 7822320299542938452008) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369933) (lf 1062977069569114216) (lf 8389369933) (lf 8389369933)) (node (lf 115457101795695841518534718) (lf 129754989854828) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10000343173) (lf 3195187) (lf 103366441500720) (lf 10000343173)) (node (lf 352291) (lf 1144026468625399884) (lf 352291) (lf 352291)) (node (lf 128106595147973) (lf 9298167936022699835476) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986864231) (lf 8707502790911056789516) (lf 7986864231) (lf 7986864231))) (node (node (lf 1138699) (lf 3539291) (lf 1098986069003206724) (lf 1138699)) (node (lf 1053944578863022218) (lf 7822338300747308433424) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092016033906830) (lf 101165807853624) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718439) (lf 1062952875548573708) (lf 17114718439) (lf 17114718439))) (node (node (lf 44531361898505) (lf 107212047908880) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098981675520901284) (lf 7822176178857304195102) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 5973385289) (lf 122608297689136) (lf 5973385289) (lf 5973385289)) (node (lf 8523849851) (lf 1098959680724140052) (lf 8523849851) (lf 8523849851))) (node (node (lf 10330428896601853558792) (lf 92369916002344) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819325087) (lf 9371954888128416448552) (lf 12819325087) (lf 12819325087)) (node (lf 2089183) (lf 720654014831771656) (lf 2089183) (lf 2089183)) (node (lf 3195139) (lf 1153012775078117412) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 140750642249776) (lf 10134560903)) (node (lf 1324114368157466630) (lf 1144052854756982908) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 15772262603) (lf 1004407179635572744) (lf 15772262603) (lf 15772262603)) (node (lf 7047028777) (lf 87970326118412) (lf 7047028777) (lf 7047028777))) (node (node (lf 5167489035) (lf 3178861) (lf 5167489035) (lf 5167489035)) (node (lf 16040583339) (lf 9297870665461944008728) (lf 16040583339) (lf 16040583339)) (node (lf 942163) (lf 122606552743972) (lf 942163) (lf 942163)) (node (lf 17181819116) (lf 87970460073998) (lf 17181819116) (lf 17181819116))) (node (node (lf 720655664502898824) (lf 878288798956634136) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1107989974287270038) (lf 1134993975837982750) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1007709) (lf 1004410481391730744) (lf 1007709) (lf 1007709)) (node (lf 16846250171) (lf 103365502828586) (lf 16846250171) (lf 16846250171))) (node (node (lf 7969822190145161576596) (lf 102258876825635) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 614467) (lf 9371864826031473524794) (lf 614467) (lf 614467)) (node (lf 876645) (lf 8560027915313891016712) (lf 876645) (lf 876645)) (node (lf 3211535) (lf 1044938478649671716) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522841) (lf 103365233737766) (lf 77978150488493595035746308)) (node (lf 156136825372684) (lf 112161125400640) (lf 156136825372684) (lf 156136825372684)) (node (lf 8412670172896167502018) (lf 954876376337989696) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 1153022668803866632) (lf 1990851) (lf 1990851))) (node (node (lf 79790579942186610048679940) (lf 3440973) (lf 1153029269094957112) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 9371657637358869921808) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886871693) (lf 140752454778892) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 8781397853597086302220) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789794827) (lf 3539321) (lf 43432789794827) (lf 43432789794827)) (node (lf 11289920815357025861650) (lf 918817891968090136) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 729159) (lf 122606686961702) (lf 729159) (lf 729159)) (node (lf 13724936101522781798484) (lf 1062952875682791438) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117108257235091) (lf 1134990677302861848) (lf 117108257235091) (lf 117108257235091)) (node (lf 105016045559979) (lf 8264979106917989695528) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056395) (lf 129756533588076) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345131228) (lf 103366442352696) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1089541) (lf 3309861) (lf 103365502173226) (lf 1089541)) (node (lf 8191210140077751713934) (lf 954873085252239432) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486430125394151096454) (lf 9372081006510169096264) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443580645) (lf 8781713103371979554824) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187370117) (lf 3424597) (lf 130854501072976) (lf 110511187370117)) (node (lf 128105521160357) (lf 900799095143661584) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028197556295) (lf 950352989795991572) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590605) (lf 140746883989516) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 113810124955787) (lf 3539327) (lf 113810124955787) (lf 113810124955787)) (node (lf 16443138197) (lf 9371873814539030609944) (lf 16443138197) (lf 16443138197)) (node (lf 1728711) (lf 950367284923760682) (lf 1728711) (lf 1728711)) (node (lf 2089207) (lf 103364025516052) (lf 2089207) (lf 2089207))) (node (node (lf 10268893319) (lf 918841536971112478) (lf 10268893319) (lf 10268893319)) (node (lf 16980091067) (lf 7822338313941447966760) (lf 16980091067) (lf 16980091067)) (node (lf 15101305037) (lf 1099008066416705644) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099734106334) (lf 107762877595716) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074117765) (lf 3359035) (lf 1071957873766367280) (lf 11074117765)) (node (lf 1400995) (lf 1144027568137027662) (lf 1400995) (lf 1400995)) (node (lf 1044953874296258756) (lf 950340894362599432) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16577798375) (lf 6272559594774731063308) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403029131) (lf 3440993) (lf 1071986461069115472) (lf 10403029131)) (node (lf 2885984269) (lf 9298113855443775946768) (lf 2885984269) (lf 2885984269)) (node (lf 53331750412361) (lf 104464342736958) (lf 53331750412361) (lf 53331750412361)) (node (lf 2089199) (lf 882782498147827724) (lf 2089199) (lf 2089199))) (node (node (lf 44533509398541) (lf 954842291477176336) (lf 44533509398541) (lf 44533509398541)) (node (lf 1098981675520786580) (lf 837756396404949022) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 794713) (lf 127558314950704) (lf 794713) (lf 794713)) (node (lf 8523833459) (lf 828752502127525924) (lf 8523833459) (lf 8523833459))) (node (node (lf 10330573028832560988168) (lf 900827139132686376) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 17114325151) (lf 927843783054721082) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 666607517010395144) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3285391) (lf 828752495148138532) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 1071986461069115440) (lf 11208351879)) (node (lf 11342766215) (lf 6198790635077291409424) (lf 11342766215) (lf 11342766215)) (node (lf 8634004080183119200394) (lf 1062965519663857672) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108608430249) (lf 6125057699778824273932) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5167521805) (lf 3244399) (lf 5167521805) (lf 5167521805)) (node (lf 16040386703) (lf 7379454317788934766616) (lf 16040386703) (lf 16040386703)) (node (lf 1990867) (lf 116011094540324) (lf 1990867) (lf 1990867)) (node (lf 7852679219) (lf 738668407435853838) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662154376) (lf 837759151089598488) (lf 87970662154376) (lf 87970662154376)) (node (lf 1515577) (lf 9298059819944828796958) (lf 1515577) (lf 1515577)) (node (lf 679963) (lf 1044957721445335096) (lf 679963) (lf 679963)) (node (lf 1711436586065756268) (lf 1098971778305130538) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1269787) (lf 900822184887795747) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 9298113878533520130106) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 8560036922513145774088) (lf 843843) (lf 843843)) (node (lf 3375377) (lf 140750106165284) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 1062940778772955174) (lf 1335429)) (node (lf 10551960965571011592206) (lf 116553870213155) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670172895966150788) (lf 1008922871206674496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 1062952875280138248) (lf 1876069) (lf 1876069))) (node (node (lf 79791760605869320014209030) (lf 3359055) (lf 1153049060304551992) (lf 79791760605869320014209030)) (node (lf 31338833158153) (lf 7600815242275805528080) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306960629901) (lf 950352989393338382) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 7231889365801174908940) (lf 1941613) (lf 1941613))) (node (node (lf 9961593097067841052682) (lf 3391869) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12550824083) (lf 1134990677303099416) (lf 12550824083) (lf 12550824083)) (node (lf 974931) (lf 116011094556710) (lf 974931) (lf 974931)) (node (lf 139104664461525) (lf 1098956382189256718) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295441557) (lf 1143997876691820568) (lf 14295441557) (lf 14295441557)) (node (lf 138001394393259) (lf 918826688061112360) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810525) (lf 134154580099188) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 1044936279357980728) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630585349) (lf 3260711) (lf 140750106214442) (lf 4630585349)) (node (lf 123705863905425) (lf 927853686511222860) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535120437257) (lf 9298113888429124780108) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 6051171644292049518604) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261177481) (lf 3359063) (lf 1071986466303623276) (lf 110512261177481)) (node (lf 1044936279962468516) (lf 1008885487811166224) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100948774286038799349235726) (lf 116011094409236) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438291535) (lf 828739302619283468) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13892706439) (lf 734170311808974864) (lf 13892706439) (lf 13892706439)) (node (lf 12416491669) (lf 9298167903037351002136) (lf 12416491669) (lf 12416491669)) (node (lf 2023647) (lf 1062965521945559082) (lf 2023647) (lf 2023647)) (node (lf 7047159865) (lf 140747420860436) (lf 7047159865) (lf 7047159865))) (node (node (lf 10671546503) (lf 1008895937332641822) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956091) (lf 7822347321140702724136) (lf 69823350956091) (lf 69823350956091)) (node (lf 16980353229) (lf 6124949611188743929864) (lf 16980353229) (lf 16980353229)) (node (lf 9408965512754617893054) (lf 140753058922600) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 127555966140464) (lf 13221798021)) (node (lf 11342749829) (lf 1135023667417153620) (lf 11342749829) (lf 11342749829)) (node (lf 1044953874296258696) (lf 1004393985495842824) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040911015) (lf 8707529812508821061644) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3162467) (lf 11476787339) (lf 11476787339)) (node (lf 7315267621) (lf 9372080975723843518480) (lf 7315267621) (lf 7315267621)) (node (lf 44535388905489) (lf 17181179987) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114718415) (lf 1062926485121794060) (lf 17114718415) (lf 17114718415))) (node (node (lf 10035389090457605750796) (lf 1008913528579162128) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16577454265) (lf 8264979101420431556638) (lf 16577454265) (lf 16577454265)) (node (lf 729113) (lf 950360688390766642) (lf 729113) (lf 729113)) (node (lf 17114833147) (lf 140748495519780) (lf 17114833147) (lf 17114833147))) (node (node (lf 88520954912905) (lf 927848736896958504) (lf 88520954912905) (lf 88520954912905)) (node (lf 1441187619047669808) (lf 1144016568389730362) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 141302345474209) (lf 103364831543304) (lf 141302345474209) (lf 141302345474209)) (node (lf 3350935) (lf 1062939679261065252) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 1153022671622438962) (lf 7305658333200028598407)) (node (lf 1892519) (lf 7526956208386795044880) (lf 1892519) (lf 1892519)) (node (lf 42336231399437) (lf 122606285062156) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638012073) (lf 846766899294666764) (lf 15638012073) (lf 15638012073))) (node (node (lf 79174300680324) (lf 3482023) (lf 79174300680324) (lf 79174300680324)) (node (lf 130853293572238) (lf 8264898033328603856920) (lf 130853293572238) (lf 130853293572238)) (node (lf 102762974726248130400632900) (lf 1004410480049553444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 8707610878401625505806) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 900803493189935128) (lf 10403094675) (lf 10403094675)) (node (lf 3825541145) (lf 9371864810638310735902) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608356753915930) (lf 1099000916973879352) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1711436585663037532) (lf 12617777200) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 483355) (lf 954865381221548067) (lf 483355) (lf 483355)) (node (lf 46734143692805) (lf 9372080998813587701818) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892581) (lf 846770197561163784) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 1153051257985663012) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 103365501911082) (lf 1335431)) (node (lf 88521357615247) (lf 123156241842240) (lf 88521357615247) (lf 88521357615247)) (node (lf 4899528711) (lf 1144037459110920256) (lf 4899528711) (lf 4899528711)) (node (lf 7047258149) (lf 882780299124572168) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499207) (lf 3539279) (lf 140750240579646) (lf 110510650499207)) (node (lf 57728186064937) (lf 9371702673355143708688) (lf 57728186064937) (lf 57728186064937)) (node (lf 1062970472097464460) (lf 116011094360078) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8389501005) (lf 801717702841729036) (lf 8389501005) (lf 8389501005))) (node (node (lf 113809185431691) (lf 3506557) (lf 113809185431691) (lf 113809185431691)) (node (lf 133603213598867) (lf 8265042148516679974936) (lf 133603213598867) (lf 133603213598867)) (node (lf 581655) (lf 140752454991910) (lf 581655) (lf 581655)) (node (lf 1135041812513980628) (lf 87970862727188) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1677910035) (lf 878294296917508126) (lf 1677910035) (lf 1677910035)) (node (lf 102816351084699) (lf 1134999473396121640) (lf 102816351084699) (lf 102816351084699)) (node (lf 794717) (lf 140752455188542) (lf 794717) (lf 794717)) (node (lf 14093884496544902529118) (lf 104466222415934) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483200005) (lf 3178801) (lf 8781713122063677227050) (lf 2483200005)) (node (lf 123156108132496) (lf 1135019269370642508) (lf 123156108132496) (lf 123156108132496)) (node (lf 99135164195684672269221896) (lf 8265096221399022469198) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 6789041407241773760524) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454313395251101828) (lf 3359067) (lf 140753864458356) (lf 7379454313395251101828)) (node (lf 1400875) (lf 7600959357463881646096) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 122606687879206) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1648386740300070990) (lf 855787292689154060) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 9346855575561) (lf 837759150552727568) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443220133) (lf 756691603112132638) (lf 16443220133) (lf 16443220133)) (node (lf 2023575) (lf 140752455024682) (lf 2023575) (lf 2023575)) (node (lf 13872483031964266987576) (lf 103364025778196) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 13745439023113) (lf 1144021518340046878) (lf 13745439023113) (lf 13745439023113)) (node (lf 1432213955031851066) (lf 8265096200508301541416) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1040479) (lf 846753704886501384) (lf 1040479) (lf 1040479)) (node (lf 17249050849) (lf 6789149506826970382372) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1543626759) (lf 3375425) (lf 17181409328) (lf 1543626759)) (node (lf 1368103) (lf 1144037461594194016) (lf 1368103) (lf 1368103)) (node (lf 7181279307) (lf 950360685572194312) (lf 7181279307) (lf 7181279307)) (node (lf 1908841) (lf 765699906978791436) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819194023) (lf 7379409281792660979736) (lf 12819194023) (lf 12819194023)) (node (lf 12396644407632502292496) (lf 1004393987374891044) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17248919785) (lf 8781713105571002810380) (lf 17248919785) (lf 17248919785))) (node (node (lf 88520417992845) (lf 1135014318145765392) (lf 88520417992845) (lf 88520417992845)) (node (lf 12819161239) (lf 918821190502973470) (lf 12819161239) (lf 12819161239)) (node (lf 15101272265) (lf 140752455090226) (lf 15101272265) (lf 15101272265)) (node (lf 17114816755) (lf 140748629737510) (lf 17114816755) (lf 17114816755))) (node (node (lf 101715631349897) (lf 1008898686447255592) (lf 101715631349897) (lf 101715631349897)) (node (lf 175926222979120) (lf 9371846811632964010042) (lf 175926222979120) (lf 175926222979120)) (node (lf 9445746397716005191840) (lf 6125057697579801018376) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227913) (lf 8560118002699601379364) (lf 3227913) (lf 3227913)))) (node (node (node (lf 22541666164743) (lf 3424585) (lf 882808893406216248) (lf 22541666164743)) (node (lf 31338833174565) (lf 9297843639466133225488) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162573) (lf 122604942131212) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742795) (lf 1153011673955860492) (lf 7315742795) (lf 7315742795))) (node (node (lf 112159649513604) (lf 3309941) (lf 112159649513604) (lf 112159649513604)) (node (lf 3288670225) (lf 7379535382582227583000) (lf 3288670225) (lf 3288670225)) (node (lf 121510330671253) (lf 1044957720103157796) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315699) (lf 103363622862862) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 918841536568459288) (lf 1220629) (lf 1220629)) (node (lf 12416524441) (lf 9298167906335885885470) (lf 12416524441) (lf 12416524441)) (node (lf 2056413) (lf 122608298721342) (lf 2056413) (lf 2056413)) (node (lf 141304224719085) (lf 129753110380592) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10671579275) (lf 1008913531397734458) (lf 10671579275) (lf 10671579275)) (node (lf 117111747322053) (lf 1008916274136809536) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 74772159791112) (lf 1876131) (lf 1876131)) (node (lf 3293461) (lf 103365233475622) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3424537) (lf 8560118003799113007142) (lf 155653)) (node (lf 156132396138508) (lf 1144021520219095098) (lf 156132396138508) (lf 156132396138508)) (node (lf 125908377247941) (lf 1008918473160097856) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 801715505831755784) (lf 1990891) (lf 1990891))) (node (node (lf 40133852274697) (lf 3293515) (lf 1153025970560024632) (lf 40133852274697)) (node (lf 57727649128487) (lf 7822131135164449013776) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939107644646129676) (lf 1004407179904008204) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726091) (lf 7231871351402665394188) (lf 15906726091) (lf 15906726091))) (node (node (lf 17043571204103) (lf 3449251) (lf 17043571204103) (lf 17043571204103)) (node (lf 1378133375235407890) (lf 9297996766251510611992) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 9002984002601856041108) (lf 140752454975524) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389566565) (lf 828740402130911246) (lf 8389566565) (lf 8389566565))) (node (node (lf 5704425477) (lf 954870333587488792) (lf 5704425477) (lf 5704425477)) (node (lf 11585104751532957909018) (lf 7527109343968265453608) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1728715) (lf 14966816848) (lf 1728715) (lf 1728715)) (node (lf 141304224522429) (lf 97867272945714) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1335443) (lf 3178789) (lf 846777896424374314) (lf 1335443)) (node (lf 8191210140627843104918) (lf 139651063988288) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490512007) (lf 8265096218100487585864) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 1098953083654373384) (lf 7852564517) (lf 7852564517))) (node (node (lf 92918464454789) (lf 3342673) (lf 140750643232836) (lf 92918464454789)) (node (lf 128105521160359) (lf 8264979093723850162192) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523139599) (lf 122606285127700) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980484325) (lf 1062926485121531916) (lf 16980484325) (lf 16980484325))) (node (node (lf 113810124972175) (lf 3441023) (lf 113810124972175) (lf 113810124972175)) (node (lf 16443220147) (lf 9371864807339775852568) (lf 16443220147) (lf 16443220147)) (node (lf 1777863) (lf 950360687853895722) (lf 1777863) (lf 1777863)) (node (lf 17114783987) (lf 765693303735009300) (lf 17114783987) (lf 17114783987))) (node (node (lf 10256524826167014998022) (lf 86865915412510) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9224227824150619963546) (lf 8265042157312772997160) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 761933) (lf 140753058463827) (lf 761933) (lf 761933)) (node (lf 141304358985975) (lf 17181409440) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 11074084997) (lf 3277107) (lf 101160438923312) (lf 11074084997)) (node (lf 417827) (lf 954876383787122766) (lf 417827) (lf 417827)) (node (lf 110514274869385) (lf 9371954912317672259668) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 8781289767206029213708) (lf 7449927751) (lf 7449927751))) (node (node (lf 1006739467) (lf 3318163) (lf 140750642348100) (lf 1006739467)) (node (lf 3288686629) (lf 9371864802941729341456) (lf 3288686629) (lf 3288686629)) (node (lf 44535523156041) (lf 122607895838776) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911055) (lf 1071960074803331084) (lf 16040911055) (lf 16040911055))) (node (node (lf 44533509398543) (lf 900827137522073616) (lf 44533509398543) (lf 44533509398543)) (node (lf 1098981675520901268) (lf 8264898036627138740254) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 729173) (lf 116011630624816) (lf 729173) (lf 729173)) (node (lf 8389615731) (lf 8781713109969049321492) (lf 8389615731) (lf 8389615731))) (node (node (lf 10330573011789929414664) (lf 92363473551400) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114325179) (lf 9372080988917983051816) (lf 17114325179) (lf 17114325179)) (node (lf 1826975) (lf 639585917098639368) (lf 1826975) (lf 1826975)) (node (lf 3227907) (lf 765702099828031524) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 129749620490288) (lf 11208302727)) (node (lf 1384615) (lf 1144052852273938499) (lf 1384615) (lf 1384615)) (node (lf 13758980235) (lf 116007604191240) (lf 13758980235) (lf 13758980235)) (node (lf 13282128667113555558440) (lf 1062937482385784844) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1140957189) (lf 3195245) (lf 1140957189) (lf 1140957189)) (node (lf 16040419471) (lf 9371657641756916432920) (lf 16040419471) (lf 16040419471)) (node (lf 679955) (lf 950357388916310052) (lf 679955) (lf 679955)) (node (lf 17181819112) (lf 103364831592462) (lf 17181819112) (lf 17181819112))) (node (node (lf 79724123619464) (lf 756688302966595608) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107986675349635222) (lf 1144001175226941470) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 761883) (lf 101160640446520) (lf 761883) (lf 761883)) (node (lf 9372081034555501134010) (lf 882798996190953514) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 7969822186296669536392) (lf 102265520652346) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1614019) (lf 7822347331036307374138) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 1153011673687425032) (lf 942181) (lf 942181)) (node (lf 3244303) (lf 1062952877159186468) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 1062952877293404198) (lf 1106053)) (node (lf 1279072873453092876) (lf 112163272884288) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 7822338331541218279556) (lf 1008919572671742016) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 882808890184990728) (lf 1990819) (lf 1990819))) (node (node (lf 79791760533807327459983364) (lf 3457357) (lf 1062950674377605176) (lf 79791760533807327459983364)) (node (lf 31339370061861) (lf 6862945479326081286160) (lf 31339370061861) (lf 31339370061861)) (node (lf 130306960629957) (lf 122606285078542) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846250155) (lf 765688905688498188) (lf 16846250155) (lf 16846250155))) (node (node (lf 43432789794823) (lf 3187075) (lf 43432789794823) (lf 43432789794823)) (node (lf 1532083) (lf 927825091357048856) (lf 1532083) (lf 1532083)) (node (lf 974937) (lf 950357389050527782) (lf 974937) (lf 974937)) (node (lf 139104664576213) (lf 140750105985038) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295408787) (lf 1134996726496591896) (lf 14295408787) (lf 14295408787)) (node (lf 138001528627387) (lf 9297996775047603634216) (lf 138001528627387) (lf 138001528627387)) (node (lf 1663131) (lf 129754989428831) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345131196) (lf 855785095008075832) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 872488965) (lf 3162407) (lf 1044938479052324906) (lf 872488965)) (node (lf 88521357598865) (lf 1008916280780783688) (lf 88521357598865) (lf 88521357598865)) (node (lf 1646665) (lf 7822347340931912024140) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 1153055654153191432) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261111941) (lf 3473749) (lf 17181409360) (lf 110512261111941)) (node (lf 128104447385737) (lf 918813493921579024) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028197556239) (lf 122605479002132) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135037413930598604) (lf 8707664920497642422284) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13892706443) (lf 107214866432035) (lf 13892706443) (lf 13892706443)) (node (lf 12685090981) (lf 8265096191712208519192) (lf 12685090981) (lf 12685090981)) (node (lf 2023635) (lf 116009885892650) (lf 2023635) (lf 2023635)) (node (lf 2023655) (lf 81369229557780) (lf 2023655) (lf 2023655))) (node (node (lf 1253527) (lf 927848736225869854) (lf 1253527) (lf 1253527)) (node (lf 16912982202) (lf 8265060171711282511912) (lf 16912982202) (lf 16912982202)) (node (lf 16980386013) (lf 140753864745076) (lf 16980386013) (lf 16980386013)) (node (lf 9445881521099733975230) (lf 140750643003460) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 140749836845104) (lf 13221601413)) (node (lf 1466531) (lf 1008922871206674467) (lf 1466531) (lf 1466531)) (node (lf 972888033719779464) (lf 122606285029384) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15638257863) (lf 666609713886167052) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 3490145) (lf 11476770955) (lf 11476770955)) (node (lf 7315218469) (lf 9371900831738748370960) (lf 7315218469) (lf 7315218469)) (node (lf 44535523123217) (lf 122608298491966) (lf 44535523123217) (lf 44535523123217)) (node (lf 1958095) (lf 8707745985290935238668) (lf 1958095) (lf 1958095))) (node (node (lf 44533509398537) (lf 954852740864573456) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819308723) (lf 7379535385880762466334) (lf 12819308723) (lf 12819308723)) (node (lf 6510288921) (lf 129757338239024) (lf 6510288921) (lf 6510288921)) (node (lf 8523833451) (lf 103365100175396) (lf 8523833451) (lf 8523833451))) (node (node (lf 10330573028832560971784) (lf 918826688060915747) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 17114325151) (lf 954865381221597242) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 1153002877594271752) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293443) (lf 103365099257892) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 140753326932016) (lf 13355835527)) (node (lf 15503532199) (lf 6862873421732043227152) (lf 15503532199) (lf 15503532199)) (node (lf 1679437) (lf 140752454746120) (lf 1679437) (lf 1679437)) (node (lf 15638241481) (lf 6272631652368769122316) (lf 15638241481) (lf 15638241481))) (node (node (lf 630797) (lf 3285391) (lf 630797) (lf 630797)) (node (lf 16040583311) (lf 7527028270378879615000) (lf 16040583311) (lf 16040583311)) (node (lf 1728659) (lf 122608164306980) (lf 1728659) (lf 1728659)) (node (lf 7986896947) (lf 846766899428884494) (lf 7986896947) (lf 7986896947))) (node (node (lf 3422724115) (lf 878304192119652376) (lf 3422724115) (lf 3422724115)) (node (lf 35737953443865) (lf 9371846796239801221150) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007691) (lf 1062965522885083192) (lf 1007691) (lf 1007691)) (node (lf 1711436586065756252) (lf 140748898172970) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 253979) (lf 900827140340645946) (lf 253979) (lf 253979)) (node (lf 46734412161093) (lf 9371900854828492554298) (lf 46734412161093) (lf 46734412161093)) (node (lf 843811) (lf 8707610875103090622472) (lf 843811) (lf 843811)) (node (lf 3408145) (lf 1062939679261327396) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 8781713119864653971494) (lf 1597573)) (node (lf 10551960982613777399830) (lf 116559171977280) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630279) (lf 1135023662652096576) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 1071960074534895624) (lf 7315726437) (lf 7315726437))) (node (node (lf 79791760605869320014209028) (lf 3408207) (lf 8781713129760258621496) (lf 79791760605869320014209028)) (node (lf 57728185999397) (lf 7822176171160722800656) (lf 57728185999397) (lf 57728185999397)) (node (lf 1062970472097464516) (lf 1004396184921784334) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792478797) (lf 765688907835981836) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9961593097067841052678) (lf 3416479) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 16308986035) (lf 1143997876692058136) (lf 16308986035) (lf 16308986035)) (node (lf 679959) (lf 950367284655325222) (lf 679959) (lf 679959)) (node (lf 16980549861) (lf 140747018469390) (lf 16980549861) (lf 16980549861))) (node (node (lf 14295408773) (lf 1144003925751349272) (lf 14295408773) (lf 14295408773)) (node (lf 105015911276715) (lf 927833887450071080) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321749) (lf 17181597884) (lf 6510321749) (lf 6510321749)) (node (lf 9445872510601273245884) (lf 1062950677867495480) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1409392645) (lf 3309863) (lf 1153025969620500522) (lf 1409392645)) (node (lf 88521290481808) (lf 954875282128011340) (lf 88521290481808) (lf 88521290481808)) (node (lf 57729259970569) (lf 9371900864724097204300) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 6124958620587021942796) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261243017) (lf 3424599) (lf 1099008064067895404) (lf 110512261243017)) (node (lf 1044928033423917192) (lf 1134986279256588304) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929465358) (lf 1062965520469164052) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1648386740300103782) (lf 8707691942095406694412) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 13892837519) (lf 878285499884830736) (lf 13892837519) (lf 13892837519)) (node (lf 16443187365) (lf 9371954879332323426328) (lf 16443187365) (lf 16443187365)) (node (lf 1826967) (lf 1071972721200316458) (lf 1826967) (lf 1826967)) (node (lf 1693418338862825560) (lf 846777894947979284) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1302679) (lf 1008913529518686238) (lf 1302679) (lf 1302679)) (node (lf 69823350956063) (lf 8265069178910537269288) (lf 69823350956063) (lf 69823350956063)) (node (lf 1135030266232471756) (lf 6272523563778688778248) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 17249067261) (lf 1099008062188847212) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 7231862348606289805445) (lf 3211583) (lf 129754989428784) (lf 7231862348606289805445)) (node (lf 15369314469) (lf 1144030864524427348) (lf 15369314469) (lf 15369314469)) (node (lf 1044953874296242312) (lf 950352988990685192) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16577781927) (lf 8781316788803793485836) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3260771) (lf 13624270987) (lf 13624270987)) (node (lf 7315267597) (lf 6198817661073102192664) (lf 7315267597) (lf 7315267597)) (node (lf 53331750395921) (lf 17181597856) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040960233) (lf 1071933684510752780) (lf 16040960233) (lf 16040960233))) (node (node (lf 10035389090457605750792) (lf 1134986279256350736) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12416508055) (lf 9297996769550045495326) (lf 12416508055) (lf 12416508055)) (node (lf 15101272277) (lf 116011094655026) (lf 15101272277) (lf 15101272277)) (node (lf 16980599027) (lf 765703206855852070) (lf 16980599027) (lf 16980599027))) (node (node (lf 101715631349909) (lf 954855485616750627) (lf 101715631349909) (lf 101715631349909)) (node (lf 175926223028280) (lf 7822320309438543102010) (lf 175926223028280) (lf 175926223028280)) (node (lf 141302345441441) (lf 87970057682952) (lf 141302345441441) (lf 141302345441441)) (node (lf 3547567) (lf 1071946878650023972) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3293511) (lf 1062952878098710578) (lf 1122313)) (node (lf 15503515783) (lf 7600743184681767469072) (lf 15503515783) (lf 15503515783)) (node (lf 59928551710733) (lf 1004392886252634124) (lf 59928551710733) (lf 59928551710733)) (node (lf 1049465172316979368) (lf 738667310071709708) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918813498284261508) (lf 3424627) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130854635782286) (lf 9297915701458217795608) (lf 130854635782286) (lf 130854635782286)) (node (lf 102762089264516544363790356) (lf 116009483239460) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846332147) (lf 765690005200125966) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 900803493190197272) (lf 12013707411) (lf 12013707411)) (node (lf 1515689) (lf 8265096195010743402526) (lf 1515689) (lf 1515689)) (node (lf 1827037) (lf 140749837066296) (lf 1827037) (lf 1827037)) (node (lf 141304224768245) (lf 107762877497392) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 2080595987) (lf 954865386523361338) (lf 2080595987) (lf 2080595987)) (node (lf 97926681079912863791333380) (lf 918844280247222336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 765686708812726280) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 765703199339659302) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597575) (lf 3440927) (lf 882798990016774186) (lf 1597575)) (node (lf 105014166282395) (lf 123158389325888) (lf 105014166282395) (lf 105014166282395)) (node (lf 6912860231) (lf 1144052852273938496) (lf 6912860231) (lf 6912860231)) (node (lf 7852630117) (lf 8707745983091911983112) (lf 7852630117) (lf 7852630117))) (node (node (lf 92919001325703) (lf 3178833) (lf 107764756643908) (lf 92919001325703)) (node (lf 57727649128457) (lf 837748699823554576) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854107422429315212) (lf 122608164126734) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788191944845590604) (lf 828739301008605196) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 87420906365063) (lf 3539325) (lf 87420906365063) (lf 87420906365063)) (node (lf 12685090995) (lf 9298059816646293913624) (lf 12685090995) (lf 12685090995)) (node (lf 974871) (lf 93464058789930) (lf 974871) (lf 974871)) (node (lf 2023543) (lf 828750302298963988) (lf 2023543) (lf 2023543))) (node (node (lf 2080579607) (lf 837759151492251678) (lf 2080579607) (lf 2080579607)) (node (lf 138001260109995) (lf 1144006672785080360) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820749) (lf 1062965523690389572) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902398014) (lf 107764757299268) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630683653) (lf 3244337) (lf 828760191729549360) (lf 4630683653)) (node (lf 123156108083344) (lf 1144026463994478627) (lf 123156108083344) (lf 123156108083344)) (node (lf 99135754527523827993837576) (lf 9298113889528636407886) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9003074085041038983332) (lf 846754804666581004) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379454317793297612932) (lf 3391835) (lf 1062953972912488510) (lf 7379454317793297612932)) (node (lf 12550758539) (lf 7822320286348798918672) (lf 12550758539) (lf 12550758539)) (node (lf 999912930287337614) (lf 116009886548010) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17114718443) (lf 882808890453426188) (lf 17114718443) (lf 17114718443))) (node (node (lf 26939175854093) (lf 878304191582781456) (lf 26939175854093) (lf 26939175854093)) (node (lf 16443220117) (lf 7379454321087469649950) (lf 16443220117) (lf 16443220117)) (node (lf 9076798002143725928598) (lf 122607894986800) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1693418338057388088) (lf 1062952876085444628) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 31337759301653) (lf 837761900606865448) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564859) (lf 9298113868637915480104) (lf 1564859) (lf 1564859)) (node (lf 778271) (lf 630578719991365640) (lf 778271) (lf 778271)) (node (lf 141304291885280) (lf 846768000416923684) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 107757508788272) (lf 2617368583)) (node (lf 1324080283297005574) (lf 1144037459110920259) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 5167996939) (lf 1004403881100640264) (lf 5167996939) (lf 5167996939)) (node (lf 7047274569) (lf 87970325856268) (lf 7047274569) (lf 7047274569))) (node (node (lf 1155085) (lf 3211625) (lf 1155085) (lf 1155085)) (node (lf 11476983951) (lf 7526983234382605828120) (lf 11476983951) (lf 11476983951)) (node (lf 12396644407632502259728) (lf 950352990869733412) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140753462198504) (lf 1153051256375050252) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 88520417992841) (lf 1144003925214478352) (lf 88520417992841) (lf 88520417992841)) (node (lf 16577454247) (lf 927828389891932190) (lf 16577454247) (lf 16577454247)) (node (lf 15101272217) (lf 116011094704184) (lf 15101272217) (lf 15101272217)) (node (lf 17114816747) (lf 93469226172458) (lf 17114816747) (lf 17114816747))) (node (node (lf 119309428072601) (lf 1008913530189774888) (lf 119309428072601) (lf 119309428072601)) (node (lf 1597507) (lf 7822338323837052616762) (lf 1597507) (lf 1597507)) (node (lf 1153045214564941984) (lf 738665108900970504) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293449) (lf 1153022670682914852) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133852209159) (lf 3457353) (lf 103366441697336) (lf 40133852209159)) (node (lf 22542605918217) (lf 9371630615761105649680) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 1004403881369075724) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255299691) (lf 6272640659568023879692) (lf 8255299691) (lf 8255299691))) (node (node (lf 112159850864772) (lf 3252619) (lf 112159850864772) (lf 112159850864772)) (node (lf 4362477585) (lf 7527109335172172431384) (lf 4362477585) (lf 4362477585)) (node (lf 134704470204565) (lf 1062965521542905892) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 882783596853985294) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677893651) (lf 927848735823216664) (lf 1677893651) (lf 1677893651)) (node (lf 1531963) (lf 9371954882630858309662) (lf 1531963) (lf 1531963)) (node (lf 1810587) (lf 107764756668484) (lf 1810587) (lf 1810587)) (node (lf 141304224719069) (lf 134151156957232) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550660251) (lf 1135009369000722467) (lf 12550660251) (lf 12550660251)) (node (lf 125907840344261) (lf 1135017065582231616) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 1044909887320358920) (lf 1925351) (lf 1925351)) (node (lf 3211543) (lf 91264834207782) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 90119) (lf 3473689) (lf 8707691956389057855526) (lf 90119)) (node (lf 1279072873453092876) (lf 109962102112320) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 117111747289221) (lf 1135019264605519936) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 846777894142672904) (lf 1925315) (lf 1925315))) (node (node (lf 40134926016521) (lf 3375437) (lf 8560172056890246201400) (lf 40134926016521)) (node (lf 31338833174537) (lf 8264852992934283558928) (lf 31338833174537) (lf 31338833174537)) (node (lf 130305886871749) (lf 882782498349154316) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 747674509326467084) (lf 15906726059) (lf 15906726059))) (node (node (lf 43431850270727) (lf 3473785) (lf 43431850270727) (lf 43431850270727)) (node (lf 1378164162030886946) (lf 9371783742546483036184) (lf 1378164162030886946) (lf 1378164162030886946)) (node (lf 9003002017000365523092) (lf 950352991003951142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566549) (lf 8707691943194918322190) (lf 8389566549) (lf 8389566549))) (node (node (lf 10182981044251920580612) (lf 1008895936929988632) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11585104751532957843482) (lf 7600896320263237877800) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056403) (lf 127557510332520) (lf 2056403) (lf 2056403)) (node (lf 139104664527069) (lf 1062947379332612146) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597587) (lf 3227941) (lf 8707691958588081111082) (lf 1597587)) (node (lf 8191210140627843104910) (lf 918844288233209928) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15503843527) (lf 9371900862525073948744) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 140746615816200) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499205) (lf 3375445) (lf 127555966140496) (lf 110510650499205)) (node (lf 128104447402121) (lf 9297996761853464100880) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028331806791) (lf 950349691261059092) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906676941) (lf 1071933684510490636) (lf 15906676941) (lf 15906676941))) (node (node (lf 13892722831) (lf 3473791) (lf 13892722831) (lf 13892722831)) (node (lf 12013838485) (lf 7822347312344609701912) (lf 12013838485) (lf 12013838485)) (node (lf 2023641) (lf 116011094589482) (lf 2023641) (lf 2023641)) (node (lf 2023667) (lf 8707628896098669903892) (lf 2023667) (lf 2023667))) (node (node (lf 10268893331) (lf 107212987432990) (lf 10268893331) (lf 10268893331)) (node (lf 9224218816401005428890) (lf 9371846801737359360040) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1024093) (lf 140753059438696) (lf 1024093) (lf 1024093)) (node (lf 141304358985919) (lf 1098982773421408318) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 13221568645) (lf 3309875) (lf 1044936275599491120) (lf 13221568645)) (node (lf 1351843) (lf 1008919579315667022) (lf 1351843) (lf 1351843)) (node (lf 128107668906181) (lf 9372081013107238862932) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 1152999579327774732) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885804043) (lf 3375457) (lf 1153049061109858372) (lf 2885804043)) (node (lf 3288686605) (lf 9298086833846011674640) (lf 3288686605) (lf 3288686605)) (node (lf 53331750412365) (lf 14161510560) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958119) (lf 1098981672567603212) (lf 1958119) (lf 1958119))) (node (node (lf 26939175837705) (lf 918841536031588368) (lf 26939175837705) (lf 26939175837705)) (node (lf 1098979476094877844) (lf 9297915704756752678942) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 5973385241) (lf 122608700391472) (lf 5973385241) (lf 5973385241)) (node (lf 8389615723) (lf 765702107344224292) (lf 8389615723) (lf 8389615723))) (node (node (lf 10330573028832560988180) (lf 107213658521640) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564831) (lf 900822184887844922) (lf 1564831) (lf 1564831)) (node (lf 1843297) (lf 846754804398145544) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 846770199440212004) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 130849266335792) (lf 13355786375)) (node (lf 11342766215) (lf 1144052856904466556) (lf 11342766215) (lf 11342766215)) (node (lf 15772278987) (lf 122604673957896) (lf 15772278987) (lf 15772278987)) (node (lf 15638257865) (lf 1098966279404814348) (lf 15638257865) (lf 15638257865))) (node (node (lf 139277) (lf 3244397) (lf 139277) (lf 139277)) (node (lf 12819161231) (lf 6862945483724127797272) (lf 12819161231) (lf 12819161231)) (node (lf 1745107) (lf 950360687451242532) (lf 1745107) (lf 1745107)) (node (lf 17181802728) (lf 87970460336142) (lf 17181802728) (lf 17181802728))) (node (node (lf 87970662170764) (lf 756688304778575896) (lf 87970662170764) (lf 87970662170764)) (node (lf 1107989974287171734) (lf 7822320294045380313118) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 680011) (lf 122607895183416) (lf 680011) (lf 680011)) (node (lf 2072701) (lf 1044928582776586282) (lf 2072701) (lf 2072701))) (node (node (lf 7969822190145161576584) (lf 102259078201402) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1630403) (lf 9298086856935755857978) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 747672308155727880) (lf 876647) (lf 876647)) (node (lf 3293455) (lf 1071960076413943844) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 140750106181670) (lf 1138821)) (node (lf 156136825323532) (lf 113260637044800) (lf 156136825323532) (lf 156136825323532)) (node (lf 8412634141899923931268) (lf 1135020364117164096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1597603) (lf 103363220471816) (lf 1597603) (lf 1597603))) (node (node (lf 79791760605864921497911300) (lf 3490125) (lf 1098979471933440056) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 756683906530738192) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793800333) (lf 950349690858405902) (lf 121509793800333) (lf 121509793800333)) (node (lf 15772246187) (lf 6789167508031340363788) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961376916589078724614) (lf 3219847) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1466515) (lf 954846689523925016) (lf 1466515) (lf 1466515)) (node (lf 729111) (lf 950360687585460262) (lf 729111) (lf 729111)) (node (lf 16980549875) (lf 8707745986390446866446) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268876933) (lf 1134990677303123992) (lf 10268876933) (lf 10268876933)) (node (lf 103916399648939) (lf 9371783751342576058408) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056347) (lf 129757338894444) (lf 2056347) (lf 2056347)) (node (lf 9445872513900345000124) (lf 882806692772347960) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 1062952877561839658) (lf 1409359877)) (node (lf 123705863954585) (lf 1135017070347386952) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259986953) (lf 9371873843126332932172) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 5460875833932270125068) (lf 15638241445) (lf 15638241445))) (node (node (lf 92919001391241) (lf 3490133) (lf 1062977068025610344) (lf 92919001391241)) (node (lf 128105521160329) (lf 927820693310537744) (lf 128105521160329) (lf 128105521160329)) (node (lf 61028197523471) (lf 950360686377500692) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 846777894411108364) (lf 1957999) (lf 1957999))) (node (node (lf 10671480967) (lf 13086752803) (lf 10671480967) (lf 10671480967)) (node (lf 12685090965) (lf 9298113859841822457880) (lf 12685090965) (lf 12685090965)) (node (lf 1728663) (lf 122606955659306) (lf 1728663) (lf 1728663)) (node (lf 7986913385) (lf 1062930883168043028) (lf 7986913385) (lf 7986913385))) (node (node (lf 10671546515) (lf 954852741804097566) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 9298077839840896450600) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 5239505895649074839560) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099197104318) (lf 134151156957264) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11074183301) (lf 3473723) (lf 107764756545584) (lf 11074183301)) (node (lf 1351717) (lf 1008922871206674499) (lf 1351717) (lf 1351717)) (node (lf 1044945627757707400) (lf 950349690455752712) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257831) (lf 846758103201513484) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 3514795) (lf 13624254603) (lf 13624254603)) (node (lf 7315218445) (lf 9298167898639304491024) (lf 7315218445) (lf 7315218445)) (node (lf 53331750412305) (lf 10738098256) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718443) (lf 8781532961585907662860) (lf 17114718443) (lf 17114718443))) (node (node (lf 10035244958226898321416) (lf 954842291477438480) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12416606375) (lf 7527109338470707314718) (lf 12416606375) (lf 12416606375)) (node (lf 729161) (lf 134155384815664) (lf 729161) (lf 729161)) (node (lf 8523833403) (lf 1062939682751217700) (lf 8523833403) (lf 8523833403))) (node (node (lf 88520954929289) (lf 918826688061136936) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356228145) (lf 1008908577555349562) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348688) (lf 765699906710355976) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3318163) (lf 90165322580004) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 140753863868464) (lf 11208417415)) (node (lf 127004935774343) (lf 684626312492679184) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535388921925) (lf 1004380791624548364) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638241449) (lf 738667307924226060) (lf 15638241449) (lf 15638241449))) (node (node (lf 112709673787531) (lf 3309935) (lf 112709673787531) (lf 112709673787531)) (node (lf 104465014505614) (lf 7600815246673852039192) (lf 104465014505614) (lf 104465014505614)) (node (lf 1744981) (lf 1004407181514620964) (lf 1744981) (lf 1744981)) (node (lf 8255332403) (lf 8707601871202370748430) (lf 8255332403) (lf 8255332403))) (node (node (lf 1812127763) (lf 89620398735384) (lf 1812127763) (lf 1812127763)) (node (lf 4362543145) (lf 7822338308443889827870) (lf 4362543145) (lf 4362543145)) (node (lf 614427) (lf 1062972119954849848) (lf 614427) (lf 614427)) (node (lf 1711436586065690716) (lf 97867272699952) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 221203) (lf 918841538850160698) (lf 221203) (lf 221203)) (node (lf 55530505183301) (lf 9298167921729048674362) (lf 55530505183301) (lf 55530505183301)) (node (lf 942187) (lf 1153012773199069192) (lf 942187) (lf 942187)) (node (lf 3440913) (lf 140748494864420) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 801734195516145706) (lf 1138823)) (node (lf 10551960982613777399822) (lf 116553870237760) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302198343) (lf 1144030862041055296) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 140750105935880) (lf 7852597349) (lf 7852597349))) (node (node (lf 84122371432583) (lf 3440975) (lf 104466221760574) (lf 84122371432583)) (node (lf 57727112224777) (lf 8264898028930557345808) (lf 57727112224777) (lf 57727112224777)) (node (lf 990904631520952460) (lf 122605076348942) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389501035) (lf 8707628891700623392780) (lf 8389501035) (lf 8389501035))) (node (node (lf 87420906365067) (lf 3441021) (lf 87420906365067) (lf 87420906365067)) (node (lf 12550824083) (lf 7527172385566955733016) (lf 12550824083) (lf 12550824083)) (node (lf 778263) (lf 1062965521677123622) (lf 778263) (lf 778263)) (node (lf 16980549845) (lf 8781713106670514438158) (lf 16980549845) (lf 16980549845))) (node (node (lf 954846693886673028) (lf 1144021517937393688) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911211163) (lf 954855485616947240) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 17181696188) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 1098979474886524984) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3326247) (lf 8707746001783609655338) (lf 2483134469)) (node (lf 1008894837821472912) (lf 954875284275494988) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57729796874249) (lf 9371954907919625748556) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 6272532573176966791180) (lf 16443547845) (lf 16443547845))) (node (node (lf 6198790635083801870468) (lf 3490135) (lf 140753327587436) (lf 6198790635083801870468)) (node (lf 1044936279962468488) (lf 1143993478645547024) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644900102929432590) (lf 140752454844436) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648378493627318350) (lf 8781478918390379118604) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 7600770206283894702214) (lf 878288798419763216) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443187349) (lf 9372080980121890029592) (lf 16443187349) (lf 16443187349)) (node (lf 2023623) (lf 1071979318270083114) (lf 2023623) (lf 2023623)) (node (lf 1693418338862825528) (lf 828743700665794580) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1237127) (lf 1135014319085289502) (lf 1237127) (lf 1237127)) (node (lf 69823216705567) (lf 9298086847040151207976) (lf 69823216705567) (lf 69823216705567)) (node (lf 794719) (lf 630578717843881992) (lf 794719) (lf 794719)) (node (lf 141304359002337) (lf 140753864228980) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1006706695) (lf 3244351) (lf 130854501072944) (lf 1006706695)) (node (lf 15369281669) (lf 1144030866671910996) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 74772361117704) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 1153002877862707212) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3309923) (lf 11476885643) (lf 11476885643)) (node (lf 7315169293) (lf 6862900447727854010392) (lf 7315169293) (lf 7315169293)) (node (lf 53331750363153) (lf 17181696160) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248936173) (lf 1098955282677628940) (lf 17248936173) (lf 17248936173))) (node (node (lf 10035389090457605734408) (lf 1134996725959720976) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16577405095) (lf 9371783745845017919518) (lf 16577405095) (lf 16577405095)) (node (lf 14564368585) (lf 97862105563186) (lf 14564368585) (lf 14564368585)) (node (lf 16980599019) (lf 91270202916902) (lf 16980599019) (lf 16980599019))) (node (node (lf 119307817394325) (lf 954855485616971816) (lf 119307817394325) (lf 119307817394325)) (node (lf 175926223028272) (lf 8265042167208377647162) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564942040) (lf 1044923083607834632) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178761) (lf 140748494602276) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13745036271623) (lf 3375433) (lf 1062947375842721842) (lf 13745036271623)) (node (lf 1384489) (lf 7822104113566684741648) (lf 1384489) (lf 1384489)) (node (lf 59928820162629) (lf 950352989259120652) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 8707601870102859120652) (lf 1925227) (lf 1925227))) (node (node (lf 918813498284261508) (lf 3228021) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130854635749518) (lf 9371702677753190219800) (lf 130854635749518) (lf 130854635749518)) (node (lf 102762974726248130400632852) (lf 122606553006116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 8707628892800135020558) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 900827138058944536) (lf 12013756563) (lf 12013756563)) (node (lf 1515673) (lf 9298113863140357341214) (lf 1515673) (lf 1515673)) (node (lf 1810643) (lf 140751649833016) (lf 1810643) (lf 1810643)) (node (lf 141304224768237) (lf 10738073648) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 3959676955) (lf 954865381221621818) (lf 3959676955) (lf 3959676955)) (node (lf 97926681115941660810297348) (lf 927851479636181056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 8707628889501600137224) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 8707628905994274553894) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204363) (lf 3473695) (lf 93463857463338) (lf 1204363)) (node (lf 88521357582479) (lf 138549404860480) (lf 88521357582479) (lf 88521357582479)) (node (lf 98531217785703672605851654) (lf 7822338331533634011208) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 1153029265873731592) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187370119) (lf 3211601) (lf 1044942878306795588) (lf 110511187370119)) (node (lf 101716168335525) (lf 7379535378184181071888) (lf 101716168335525) (lf 101716168335525)) (node (lf 1062970472097415308) (lf 1004407180038225934) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16980484331) (lf 103363488645132) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731956871) (lf 3359103) (lf 9731956871) (lf 9731956871)) (node (lf 12416606373) (lf 9371846792941266337816) (lf 12416606373) (lf 12416606373)) (node (lf 103367511432038938879508502) (lf 116009885630506) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 974963) (lf 103364831641620) (lf 974963) (lf 974963))) (node (node (lf 1677910023) (lf 878304192522305566) (lf 1677910023) (lf 1677910023)) (node (lf 7010609527555859234970) (lf 7527172394363048755240) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369941) (lf 1099000917779185732) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544365527102) (lf 12617777232) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630814725) (lf 3309873) (lf 103366038798384) (lf 4630814725)) (node (lf 303139) (lf 1144026466477916236) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877768) (lf 9371900865823608832078) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 7231763265011608305676) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454317793767399558) (lf 3440987) (lf 140750239694910) (lf 7379454317793767399558)) (node (lf 15772115115) (lf 9371846788543219826704) (lf 15772115115) (lf 15772115115)) (node (lf 1071978770998050958) (lf 122606956314666) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943823) (lf 103363488907276) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361898509) (lf 89619861864464) (lf 44531361898509) (lf 44531361898509)) (node (lf 16443023509) (lf 7527028273677414498334) (lf 16443023509) (lf 16443023509)) (node (lf 1777753) (lf 14161510448) (lf 1777753) (lf 1777753)) (node (lf 1693417238545760312) (lf 1153029266679037972) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 31337759301641) (lf 878304193193394216) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819325087) (lf 9371900844932887904296) (lf 12819325087) (lf 12819325087)) (node (lf 1843423) (lf 8707493781512778776584) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 8560036937906308562980) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3440961) (lf 1062957271447273520) (lf 4764852231)) (node (lf 1324114368224616482) (lf 1144037463741677664) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 99740291179273090748661770) (lf 116011094310920) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274537) (lf 103364831576076) (lf 7047274537) (lf 7047274537))) (node (node (lf 1140957195) (lf 3309929) (lf 1140957195) (lf 1140957195)) (node (lf 16040419495) (lf 7822131139562495524888) (lf 16040419495) (lf 16040419495)) (node (lf 12396644407632368042000) (lf 1004396186398179364) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 140753462198504) (lf 1153055654421626892) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 88520417976457) (lf 1144021517400522768) (lf 88520417976457) (lf 88520417976457)) (node (lf 855785096216887446) (lf 954849988058808350) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14564270233) (lf 122608164470840) (lf 14564270233) (lf 14564270233)) (node (lf 17114816699) (lf 801734202898137130) (lf 17114816699) (lf 17114816699))) (node (node (lf 6789122479188201341064) (lf 1135014319756378152) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 565315) (lf 8265060181606887161914) (lf 565315) (lf 565315)) (node (lf 1153045214564909216) (lf 846766899026231304) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326217) (lf 882808892064038948) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13745036271621) (lf 3490121) (lf 1044938479991849016) (lf 13745036271621)) (node (lf 57727112241189) (lf 6198817656675055681552) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947140) (lf 103363488931852) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960491) (lf 747674507178983436) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 35737416572945) (lf 7600896311467144855576) (lf 35737416572945) (lf 35737416572945)) (node (lf 9003002018649834406084) (lf 1071972720797663268) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 78070694674446) (lf 2007157) (lf 2007157))) (node (node (lf 5704425491) (lf 954846689523687448) (lf 5704425491) (lf 5704425491)) (node (lf 34638576115755) (lf 9372080983420424912926) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827019) (lf 116011631607876) (lf 1827019) (lf 1827019)) (node (lf 141304224719037) (lf 17181179952) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12550627475) (lf 1135014320964337722) (lf 12550627475) (lf 12550627475)) (node (lf 112713432342661) (lf 1144024264971190336) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 1062924286098276360) (lf 1990887) (lf 1990887)) (node (lf 3277079) (lf 1044926379994775590) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p42954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47560c1918389c2460a8e9c30d073d47463a4876ca39f0c341d146bd8d7a1b0c30851c98b7647228e6c921118d461e2dd9186a39706d411251c98b9a231c49091879032247c8c351898b4e46228e3c1fb022e088a8c6c54709c246328e2d0d523870f5446688cf10c5463e8c788a8a383231c8dfc921123d46f61868362a37704ec10351b98eb246de2d986a90f2146ce1df85c5236546d615f8610a36706d486c5189876a46228d8c27306d1467e8cf8814a35f15342e651ad8f3a247c49091ab90b60f528d4c42108a5469e48a8912a34b16f41d881f70429468e46490d4a34322bc8cfc8cf12361db28cec441233722a48ccc91510f122ae48288aaa32f0c941b151958b4213842a084f7221e43528c9c5bb0e8638843ce91919226463e48a8922a31b13dc0e3918b9152245440151898b761d0c7108913122a206c4919187842a14743ce518587821eb28c1c4f7230322ac4828811041145fe3b685cd22034404489517d835a078a8bdc5710ed945e637f876c9043233c4105177875e08528bac915101d456646688cf121144ee1ea913990323896490885a9c4706b439583629c431d0c3b64e1984122064702c921101937ee0d490d89beb16fc89c4de18b5e0fec2804dcb86e2154c0e5482d811e195e416890d0fad195632b86550a79319e3af8c658e561eb2420c7b50f611e2689d8e05000a378411f8c6518ce37ec70c82c505a60b446fa8e231b7a383c125868722d2033486e839322b645cc6e5803b02da38843c48251104a2434420830b0dd6458c712478998ce31946fd80051bc20b4c71182c51bea383c125868721ba0b446de91690726456c30986250f121ab2710cdfb000a37841698e23052245647105173809203ea8b8c90922df233c404516d819a03ca8b5d15110494596316911b0ce938668b28e19227638141bf8df504960df46fd800522d637828b3c24b22cd45968b691651be91e263c48e24a2db00146f0824b1bf60b441698dbd1c1e388c1c59168a27737ec89d80051bc209348b28df522d745ac6de916905a6388a8b5c0051bc20b446fd51698d0e459e06682c2a27744ec8b2cdfb000a0b146f051638f1218c435640fd81ae164207cc0f9001e03f28b0c7830759449e2928527224d457e2d48502a2bb1644867848901f521c64628870a2b7122c2498590a22b108c2294e1b884a00a21fbc3df09e20fda704c5570a7923de028911491cf08040ff80288f7f1efc005425f8482191c12f47c384ca0ada3e0c1ff074511563e1800a800b001470741e98096124407d40059bf60ce46e587c1000a00ac01a803d1b7a386c22a8e23059237d419d8e25064238141238c6518ce033407d846d0922123c24481e91c451f0619c8dcb1bf6115471182d5059236f46fa804b019a03ec23683211c0a05b419d8e251c4603341238c6518ce239c2788e1b091e12240f4c1e90cee1a342c883910dd6091430e83ad0ece1a743e088e291cf11b43758e230c3a03341238c6518ce1f4c8ab8e1b091e12240f486770d1a16441c883ad0ece1c2c34e88f711fa239a22ac33b1c4a0cb4704845522b31b6c713514da29a0c02209c3e50922104a8abc3df0c4613c41fc51558aae140a243c48d090e16428a9c3df0c4613c43e980ed07f1454648688409017072c3eac7d5101523ee2c5849a8f2b1f3c47d478d8f1a15ec3ca48f987ca104a46cc3df07f21c2c437883191da23e23e9c16d0dd6091443487c18f82210418447c7921a20b2328c7c7106112e62f887d311b101b61f3806d09721944215513ba27637d28a7c6830d0a16428a6c82d121a20ea13ac611005209d430880290e5a06dc1b3484582da0c123e5c7cb1089452e1f280530c76103a8a4c3e500a618ec20851478482097a3fdc1870f9f1f3c3fd5145905e210e4878842801309141448008893f16bc24a44558e623882004c45500120c2224cc49f0af212628a1c465093545062af845290db23f443642638482098a89fc24700a618ec12c482791fa209a89ec68f01b20b0a89dc38f1c1d44e62d485550bb144de4908818a26b016422a513381b21642898c6f70c561c6a705ce0b0e6238b2897c5230a420344896c0d50b2144ae390873d22530f64481890510bd449e2df85d50f56162c25d5125920e448e479887ca24316fc2ad85d8a23f16fc27385550a79378e14282791bc543de2df90f6a23b1704879511b888e110c29e4d459a8e351429e51198ec61d8430850dba1b608ac88bc1fb005111563208260889f1154292844ea22b0f9427e86370825444e2af81e4a223157c0f3510f9192443648a88a8a217168427a9109840e441e4558905102144162cd82070b96440e4079101922a232287fc459090143f623484c2a1f70dec0c981e48a2f147428b879ca1f3170421090f788c212f287ac5bf21e7108426050f1884216fc25e50ef8b7e16ac2eb50ed8eb21e4a875c461092943a60e590e79032248440050e58b7a07dc3a7821721c71e7441088cf125143860f98384a1bf1a3c2c841e9a1ba0b0c1c9859083bf07a429481dea1bb0e4406b82c289bf10cc1fa84df074321ac487889e873f0e842c7839ea1b706bc0fc822a8d471a8c3558610a1b307f411250d7816a114286ac5b70a8216542e650d38b2e135424050d18b2e16dc26a85c98a9a1722867c0cb019e1642866c04901e9) (q (ReplayFast.packedGroup 6 0x1d5c3aa8610a68315f42c7879290f7241443d44f589c2060c8f6910709e94cfe044836d26714cf690881c2a6671a94999533b8d5e0bc21e8d30307a14cbe3da87530b664cba40bc867102d4ce62d081830386479c8f652d78b5a4b5a99bc5ad0bb94cd698281caa6671a7c30850f38d9a43ca998c12302d14b163a992c4a65f1aa43c5870f0e2a1af2996c36f24db16ec3a7926ca4cf16fc2d69266a6571cf447f891f924216ec48f879ca6531eec98753278b364c963a781f3076e47268e4850f0a1a438a991c22d0352171409181690446025c05181f9222d4c860d485c50afa048c11145dd8b7e08c42ee531f8ea61ed46324155810e05528ebc7530b861cac8eb531d8b861b243d58537024e1302985c1a9045a17141e5930aa62b171498a531b8ea6319298cc663010e0fb422045038ab2140a632c5c50796319298bc5c50afa4c561e68224a1e71714879531381e200a2879c13521e54c4627084f4a61f17142d6855d045e176a986c5c5075e4c2e0918228a5a74b4c1ed52bba57620122ebc5bf0bad4c262d0818323194c1e0438156a4d716f493548198b7a0f6442d885f1242241440c8903042a4c1628e873ca60745d442e530186de0f620aad2cd02aa21ec48287eea5ff168495452fd882e10fa948c5a52521460e2d09182a5f7091c1a152e3809e065a959c34325c60d12941c3b50e420dbc2de819d0aa64acc94152f9908e1f3600588c50f994afe1e092bea5ef166c0f6921b8b7a486a97ac30d077a4b640ff82012509140e38b8502a5e718a430852f1833a071a8bbc5bd22ed4bbe10084650b2145de38e851d22ee0d8a976c083039549c62e19270a5d715f4974c3bd25b14b9e270817b09ed4b96464880f922a203c10552c5875e4b12971c04f04b14b861d792d8a22306b488852df835a14f296ec9032577241495d48af919e22ba96dc5bf0bb91fd643387f49127248444952d98eb20eac8e741cd808203ca0e1c1cd0a1e070a958c3ab25614b5e3dd9246a40316fc1179200a58b170c96252d58ae2158c10452d3838e4b46907885ea3ef139c8fb52cf81d213240a94de189ce3782966c6630a9e021c20b84cd087d4b2e02680f2a59321941ed52c787fa1262962c7b518c94b0e2d986a90f154b062d9878aa57f0c3471152bd880213fa95dc85f07b5455627385b10e2e455295cc3bf036a07f42e290d9243a08aa91cc5472471140e27385b10a054ade0d485c5045a088c0f381e3022e062492c52b5851e3f62959c92110b623fc40083d90e7a0a740e552b183fa1d641e191cea55f1aa42d98792a55b1d2439092a0a557067489d52a98306082289dc5bd2275388e1bb8e22a54f139c28152a58e720d861b08912a2730ec40ce83d522724692951d1a710b9319e2df83c10f72319a950c3b721c716ec87152818aa64a0294fc5530b4e13840c1870709ee4a7692d8738a35b16ec8d6529b8f76426a939c4e1030649ca94cc195031a00a294bc5c5036a07f411552958a7214dc1b152938b621e4a948c0e9040d4a3e39592618b864982946c4610b2149861e09260a5171cac943c5c30ea60f2494352898b860f043da8c66a50f1ed43d65285835a0ddc1af83630a4e496413881e5031e00a291ac5b70b321d0c91a52839032247c10a85710f394a060e391710e710d8648a890086bf0d7c29d8360a4ff2054467891aa4fb16840c1819d2319489e9138734a1c7438c10a527b835a49e62ac81e2a4ef15ec2be83a2a37b149c8de527589c249ce38384f6a4e30f04633526f8b4e154c38391d4a4db1c841d991aca4d7085489c83d8a4d306740f6837123d7154c2d0818323d5499e3dd85daa4cb38941eb52618ebe4982931c13d07ad210636585c30e562102930c6cb0f65497e0bd8208a39715f42ba91caa4bb02c4888525ba21a240292cc0a3012e00a292bc721232549562db854b0b3245fa426c9151099494e27083ed09e5494602080f6a49f240439c524da37e23fa925c41711672484459851ea4931c943948610a48f16fc2ad85d690cb219c432489991e62262922c6a90935490e0c18707231910262048028a1a7434c920c56f041548fe04281caa47b1c5c2d8878ea47705ec37f8344a473060c0e352378a96166c2e652358f3a47042e652338f6e16b42ed45038326140a916d119245948c61868344a45f13ac2c8522d877a0e8c1d28319236948ae0428788a453433c01452278a3210fa912c3ed1f55461e0f68743076e38161048e05230d488e702891ea443049c87c521f8b3646ba90ec1230479476e42d88631242233c40c88cd23b608528afc4e722bd486e8d7819d11a20854411c867104548661de8362a42f16ac2ec52158b1e1e3a909c59b0a9a46bc0e392119196483e4828804a41b24848c3520b8b5a1d643c7520990b6218c49088cf1032233410a85650b9944ee89d82149c4b389448f52078b8a0f0c86c5205875a3e92901c5c524030f0c6fd51cda39a20628ffc75d0eb618428fec01f01f547ee27385af0a0547e62738502a3ef0fec27f51f581ba082a8f9c20b01ba05828f8c4e709fd47be46788cca3db07cc10451eb838e47a610491e7a2ea200a8f2c1ed033a386410a51e3a1ce071a8f0c19d2349477e1d783d68183109429e40bf817e003406051dd9032248442d83d6a3b7143c2e651d985be0e7a8ebc6cb0f55) (ReplayFast.packedGroup 6 0x6740f68212a7db1b3425f53eb8e861da29f4c5950e0e4354887d10f09e54f9e2cd85cd03da231c9f2d13704254f8e8e085cca7c344349efc8c90b994f762c787b2a7b70fb4988847f27b3223445653d7a62244349eac8c90b95201e2ce83ed100e4c429e9c8b512514f460d78028a79f1c849e6c7430f394f2e2c684c2a7934b543b653c781ba23829e2c9170ed94f0e38b8506a7830c3c0bc53bf8c6e103a0b1c0dd01fe058a9ded25b09e54eee23084baa49f151c383859f09ee4634886851d249d4ee620b845909654ede2b784b2a76b172c88784f6a76706bc0bc53b1a33610ea9d7c71723e14eb61e39398a7570ebc11551db8b4a060c91c83ed23b54ea63e688b8a74f0c3c014538f8f6e4e3a9d2c72b0f594e8e3db9270a60b483c4608553260a48e29d0c5a723a14e7e1be83aca73b154c0c192732737462c0e2539984ca0bda9cbc26506cd4e5606680faa7271efc3fb53918d160b0a9c5c1cb241e4e2a9c7c72b271b1d4c3d6538b919617429c4c6c90ea61eaa9c3c45909614e1619382a306c94e0e2cd937ca6330c341af52ad875e48d291bd1f123f20654207521388fe15b43b7521180a2103a904c123252d479623084bca3b7462c98851d5875e461e132835ea26b095412988f8a217023c3ecc4550fb14416210844aa1f7010c0238500a1cb06dc033853ca1b71bfc0bd85049bc714dc22549218b52175a48ac6af0dc1243e0d88028921b11fc2588893110d24162dc921089bf0f7c26f4155899a0552481c5a7230d23f62db921291eb16dc90448f38b7a4792478c5a123a923b62db91da91b3188c46c48e98b8a436a472c4e1221523862db910491af07dc95648d58a864c62469c3b721c9233e2db9236918b0a0c6f14845848a2112433c28b22691e8e2ac90fa842f16f410b425d848209722e8c5b70ba10c261228308860f0914183430b848a0c2a182c24506090fd61ef83f487f30f7c1fc44b38b7212ca27bc4e109ed13ce27084f28b9f16dc2e7479d8b761e72109c5bd042508662de82188f3f16ec3cf479b8b761e6a25bc5bb0f4512d62dc84b6896316e425842518b7212d211fc23f04a1214e4338852916b233c45a4875919e21d23f9c8cf0fe52056467881490ff233c43f47c591fa1f123edc8fd0fb51ff648787fc88ab243c22a486b921e21aa461c90f11c92236479888c8fe323cc3f846f1920a1bc2440c905110123064828902910724544414889922a2222442c9211109212e490884a90b3216447848bf90b22382452c859114921ce42c88728fff23143ff441f918a107a451c8c511451f9e46287e68fbb23143ee47d191da1f423fcc8ed0ff122ee48688ba88bf243422f47bf921a1efa45ec90d11d11f8648687e08de323d437845f191aa17c245dc8d30be122e646b85f08ae7230c2b948b7917e15ca45ac8c10ae5221645d8572910722f42b9451f9172147a440c8b50a3d21d645b851e88bf220422f47ff910a117a3fec88308bd107e43a841e834b1ff40d247d18ffe0692005c7d100151f263e4800a8f8b1f1400553818e424a863a781f725414dfe32082618482098210ac5bd04294df62a685cb8b6e172a8fbc5570b5e47da9bdc1a904491e862dd87a0a57b16c495e53378f764cda919c5c32465455e01e9156a1fb170487e440b87ca102a208c3e508211bf627586fca1bb092c86e417989da05e212cc24704b1176e2df85da8bb316fc2ec450789ce141a280c4e70a011416273850488d70fa4235440d87ca1032207c3e5081d12f62e084bc8bbf16fc2ef442b87ce10aa161c24b058512fe2e084be8977170425d44c18b821302261c5c109851ece2e187b28f57170c3d547af8b861eba114c5c50451088e2e28222a1b3171486c42258b8a0892113c5c5044d1eb62e187ac8f63170c3d853798ab6485a94bc3bf252d45a61259168a27b092c89e53778ab643ba98cc4d326314dd60da83c7045717141155373884614f29b8c3ed08754846109856f096517262a685b7039648442e4536f88c2126a405c80b11a149369268738a6db09cc32c52bd89ce1c4c95e470d8e261c3435e44ff8cc613fa9b5c5c1084214f28e3c5c5238d4da61df81b506c54d9e1f593658d2612629afc65b0895485e2df9216a43f06b488951af8b4e23328ccc5a723d9461648d888f919e223a8bfc8af1235242620b90ff0876466444448cd83da0822454c7430b4e1db243ec5b722fd20262e1875f2309201e8cd8438900b16dc8d788cd1196233c4828909100a4cd239dc5b7243d07260448663039113fe27380890aa60dcc9af851d0a32072c403880911e6233c43e8909087a1cfc1f586ff09fd07262a9818324e61cec454851d122a200c0e4473b8aa61c1c939925b0e75045e08b811d005149ce2a985a724e54cd62a983730112198c99a45cd8b6e17329b1c74924a94d868f481c2a55b0674956535f89ce154c1b9866322e21cf428d8907121223cc467887d101210f40e183eb02f614028b8c55306e6022433181cb22e21cf29aec22f03c54d6e23093598b5612526fdc5bf045e37ea489c7210e86169c2a287070e72240448a89130ed94d5e4808734a6ab0ddc0c9927aa6a716f40ce8214a6a316840c191eca69f132c97e534d919a233c431934b86de0f6a9a4c17b23f138960bd81e287a738941e953478a9e4d16331873ca687))) (q (ReplayFast.packedGroup 6 0x58208bd3e1022d06ce31482b4822f045c9f08229044e06cc88b55858232047c0144567814a0264014447f8a9a1732071c4d10b3215342db85c9038e00bc217807d086a22cc2b384e5090211fc34a80e31171560e0598168ab030fb42ca90ff11124f52abfc74f2a4955f62c58494aaf707f411355798a5214e42285577892a162c96141218852048425e55578166555a9bed1cd26f94f860fc81af04494ece2ca93e081cb07e49d9400b81ca002aabac665011e55ce3ee88deaae307e42c8556f8dfe4a02ab6c55b296d55ae3ac83a2a7a306cc9e85569810a070aab3c5450a9e2c62ab2c123045154be349952ea49716e4925529d8e0e4a72ab1c5ab25b555860f69352aabf03a42d2820aaabb156c2ef529f8e424a7a94ed29d09e5556e16182e50eba1ecaaacc69b0edd555e339844eaaa35544aac95572035556616282d11d21555e1658e9eaaa33f34aa88fc6aaab0b14169902eaaa70b3482a5551858e39caaa6c54b2a99478e0ce91e326a5553e2b185ccaa9b15142a98b2caa97167427b464b8c9a192c29e5525aa4a172aaa4c3ed2621551e8bf8e20a49b1d0c926879ca2b345642e555458aa62304907873d0a3a071aa66c3ed2999038e07187ccaa8707cc2d3820aaa8338c46e181471dc554fe2a588e0aa7b152ca5748cd8b362332a83c59b2a0e233a888c0b506f24442a9dc35f2a730c9c158553783e6082aa1cd2d70b5a1aa4a1c91b6aa6b03a41f68ed0aa671aa487551918e860edc9d091910f3954c636493baaa5f1abc36f552d8e4254ae0ce92a0aa53483c91c5527a3d20712a92c91f118d548e1b980830385468e8ba91a2aa4316cc3548494aa3f50ac308551d830623f2a8dc7070e7154662d0950721a9545e3a188c9234e5456383876ca737003c05c51bb833a07b42a381830b424e6c27b88a7116244dc40b91bb04254f960f9926ea7b7150c9ed40df833a07b48849273273a04ec9f2400b81d2037c1fa88730015544e02580f2aa23034c014550f826a130aa86c4b900ee002aa85c35f05ba0e7aa84c1830b421ceca83c8c922ea2332a82c6cd0dc9540e2bc85d6aa030c5430852ed86e64bb2a7fc3e90b2153f63839254a9f701d422754f98c721c6a3d8c6cb0f6153d6a7a84f2a9ef0374a7ac3eb092d53ce2ca85caa9e31b2425d54ef857a09c401452e3861a4b641a2834302e64b8aa76c7210e7153ae13282b2a9d3095415946718cd619c430854e784ce0ac2a72c6810c21538e04183730b91538645c887107e951a6084946904a1537e15f83a4a9bb04240a854db8212084aa6cd1a70b3e1db2831c32906c53cce83184f11e65535e319840ea9ab21fc48d54d3a7922402a68c1ed0429533e21c9125a24a1cd2215c42b0a7953362ce90ff27b213caa65c4f32993496c39a54c7910a221aa62c7491109530e2ae9216a9830dec0f354bf901a44dc449946fa8de084aa5ed0cf01e552ee214813321ed48c61d59230a97302d43d154b78ce6114a429c38510a62472a5ac30d243152ce232849ca9632334a57d1030b9952b68f785cca9571aa4352840ea953032407954a78ebe1ecaa52c53708a5528e21084baa43f02d41bc921ea79345d48d393c8a94315b4241549f88b22212a4ec6a90dcd526e026840ca93314ec0f154978b1a126aa4ac6370821524e0848216a923105c9c353d78b2a150426883ed27ad4f869f084f6a91f1044319849aa91b08aca45c129025e00a2a44c0ff08bb11849f6445b88ba116c9d454878eb20eac3c9532f8f6a4cba33dc67b1109489e0438663244d521636684c0a3cb03fc8f254038862196c21a9402a907099c0395481815e077aa3dc5c50a6e14aca3d547f86321bf2a3ec135045551ee3d9821d0b2151e6292853903c951de0cc8212a8eb18ec47c54738a76079aa38c1a903cd51be28d84b2a8db131c9c3546b87d61142a34c56f0425519e1d787aca8cb0194159531b8f6e4c6aa19c5570b621aa46f083fb2865518e1f58480a33b0fb42ce919d2621518608488d2a8bf4a7427b545d8d5e1e6aa2dc04d081d516636684ba920b483c4825457819203daa29c1b528a54e6e9cd84f6a8ab21ec21d5453878e0892a08c5510dfe141c1f58441282210eaa28c58b0939513e136872d0cb1513602380b8a897120ca24c88d1025511e45388b1237e205c3cd8571040d511603080b8903f226440f40c180d20302a21d3430b214b9e37f92e6a883147439c543f86ea4e5aa1ec65b08a150ee023804109314cbe3a9932f0f5550e62c5849b092a0134208543781924b2aa1ac3c706bd50ce24a849908ca50c602480f2a85f462c0e1542d88c61842a15c72706221bf29afc3eb26bd50a610a94278ae21e72a12c2bd0749475e3db91d69243155449054238c22508623386bf0975507e1869294a83b248c8d393a0a3431d0c2d38707234249caa0dc74328331c843cd541783fa08aaa0ac0430171504e0208496a7831b4c25f519ba33613ca0d8c1b12781241640e88971209504628d87310395503e00b80b8a81b1d3ca05c7210f39502621084bca80f0fb49f452358e4248d2a02c4170965500e00282b8a803011c20653ff88c616429fec0b30ce605ac0b4844f009a4fee06480fa921f06dc48753f98d5e4fde32d93f58d261b829f2d3e5114d4fce09384bea213169c0c1910924e54fc60938168a7df) (q (ReplayFast.packedGroup 6 0xb1c69d47c3a2c208fa3bfc62b0ce915fe6308c730b8616fc658884f0afe33ec3de87832c7915fe07f8c6118e632c4427857f0b7e1f0c1d785c319b616fc2e183ad171e2e2c3c188cf0e42231c8df89150f4115fe2df85c5047206e411d81390f86160c2bf85330a6a148c1be83ad0f061dfcb1e8cfb1a160d941268323061e588c0f280a30dc20b8c06d96129a17160c2bf85bf0b8a0924685827105b605ec0c7818901b600a44ee9507133558f629985350642465c1b2561d86425872b1dc1f726a558e62df85c52c751f0e2df85c5047608e405787c2909f318407f85bf0b8a58e4427963bac6a08ea427cc6118e632c407f963919e658dcb1d857f0b7e17142ba85230db61b6424d95c90a0208ec11c80b1109d58ee2e185bf19b70eac3de484f875e16fc1d6877f068e342c1818cdb05e62d0415d963b03e60e044278851111a47bc4678bbb175a2e942d080ed07da131487f563b970a2e0c5c58b8901da37762a78ddcac6f18bcb1b56138b7e1714014961313ba4c9c4cd4cf38b7e17146794cb198c231cc07f8cb11af218d4af685bf0b8a58e4022963504b158e60b295ecac6716fc29a85c50a4657d26bccc8319da0b446a04cb1990632c46bc9632ac6f0ab468856338a6614d46b3832906c935e6af68d79232f0ba43704d798c5e0a8c0b28d11808a0962679c1d3047132c667682d71b1d31ce6398c8518fa0f3c63d4c7398e6366c656cd51079e35e2639c57f0a6616fc29a85c50aea58cc6af919718e60eac3c182390a0634441b1826506420c8cb0c8c5119f6576424d8cb1195a33cc1da83b3169d465e6af85330a6a465ab19c5c30b7e35ecb1987bcac6b02bc11c56339a861e0c16a8d98a2c3015c41587dd011535ce04787dd1055359e2c085750f2631ce2e185bf0f7931866398cc918c23302674c321065a0d8a630c2d105aa0b1c65c8cd1197e0cb466283cf199a335c1c5916098bb33b41478c6098a331746288ce305263162628c299051a314262ecd3d19d20a3c62e4d619ac20a346774d6383aa08e26a7c377239d35260ae95ec9a8f08ec0af81e48ddf0ddc3774d4596be0fb45ac4cf399e635141468d4908f231ea6a2cc7d08f2359a679cc7508f233da658c5310a6614d42918cf31a8a0a346b14cad8a4614d42df85c5047207942ba91f90afe170cb19815f2b8a32b41e78c7d1ae632c46b196351acd32b62ba852323f2170c6a78cad1a8e352463d963589e211e461a56338b8616fc2e2823b19820bfc54583b115513446299853506d20c741b342638ca2098a685c35906a20d1a66dccdb1a7a338c13d8d0a99b758cc66d828d1a2158ce140827919d158c61908362ac5f06240d84c5398a6342c62c827d19c5314e629827905063142629cc53051e336a8e7c5bf0b8a08e25dcc5830b02473a5dac04301752e1e09d805701152d062e085c30b7e17145da8b41170e4c9c5dc4d5f9abe3502b16c265056158ae1bd8238ac5357b466656278a922fe2b12c37506c5588e2df85350b8a148c11c823b012e0792b10c23919ad587e3a191c8ac3b0b6c1b256198b861714b0285c30b8a586459d961b876e2e72b0cc5c30b8a0ec41d98b48ac2f05740f256158a6614d41738364ac27170c29a852315362bdc4f0925903c9584602c95fcac1f0164130560d8b821714064960c9abf0f3c6af560d82b2352ab05c63f0cc9582609c80f48ddf08e466441f580ba57f20b8c6ef02e207d4871560780ba0972b02cb811672580e1da8b8eac031f1c12e55ff86ee079aafec64704c157ee2df85c5047232e2afcc37529d54dfe02e937eabef07b42cd8206abeb079411c55f38e42234aaf8c54b0ba153ce2a094f2abdf4b942e755ed8b7e171411d55eb97322e542638b929ad71f6c41e4d4b80c204da67dccfb1ad634f41488ce88bb715742ed4cfb99f6352c14a8ce299f70a3414d8cfaabd3452c20780470571579e43987deabcb15741199216abc7105c26584b2abc328dc51a8028abbf04d494b55dd80820564a2b46c58d8a109c25d55db8b5e118435384050929510e2d99442abb3112431680470821537626494dcabaf13dc8839290abab152426585caaba705cc0688028ab2f1524acb55d18a921742ae7c50b0a36172c8e68214ab9b166c8e185ccab973a7c7e682d720a95726023862d0892103aae3c04b01f557160af8496ab03004c01080f29bcf18cc31b878c9bbb1344ac04ddb9bba0a44142829d1bb537766ee829704fe379aad7d5c520b53776ad78ddcab8b3fac1688ec8ab873f8c76082d120a55706011801501f556fe38a8342ab7b0114addc63504b14ed62a093b4ab731fd446855b781d2055a550c0ed01ce2a82adacfe11d7e0b4482855b3a19e50c29ead2e50b953fce8ba93d4901f0b544074e7b9fae39ec16a8ff2a1bb44f434590dd0b2145668ac873cab63027401455af85163ee2ad6c5a501da0832107c0e7154908161028565041d56ae2a585ccab5316c435287130f15569e0bd8de0ab4b165c2e555a381f239a2ad0c04d28ad434e464888922ea166c86948df91be1992acfc0f91d9156760278506ab37013c0298500ab3319a436386e4ab2f16642e555958aa6071aac9c141096556461348658ab1f11a4014558d898212fc29c858d045537862ab8de0ab171a1423555898aae114aac3c049009a140288bc099023e) (ReplayFast.packedGroup 6 0x34de29c8529296d34be0d694b8921b116448646f786960d0437b871a9a4307f42e287590b66164268dc22d0352079c8e392589a171164af14d05a12e0f3c83e4d018a4e0d9267dc6010bf2328c33a4cf78aaa16a48f84cf387ca0fa49ac4cef81da251a676c3e519c715640c9850099bf45fc3b54c9d81fe01d40b048c59bb632744628fbf051e37aa66dc3e507ce157c2284cd183ee33361db879d1993147410a4cc5802a008c65280fa99830e5c2c84cbf8abe0f941f3867321ad32ee2e184e907ce32e639592de996f1d642c84cb1876e524a656ccad098e13445144cad9466132c5134ca587ca0fa4a904ca387ca0f9c058855f0899328674e8eb505923a3a64fc3e907ce53c264ecddb1bfa3f4413e8ffe992f165497294f2992b03b41024c91836a0d9a646ca0d07da2862645ca4314620fb452b4c7b86e25652637c35f04d609b44739119074531b608d8469097931868ba91a725aa1dc2629c6af0cb61b7a478c5a90a0113f613283bd06cd0e0e27e841087030e0c2b883808ee7151c478476b8ed6158c3b94c518cb657e25dcc5cf239a085a5a0c5630ae2486a48ac4110929219e6a089151a51104e0268633082514ce6a0853319da14cc6bc82c518a234a48b483bd17711bbe04c94e68a6716fc2e286ef199258ac299484f8d8e1b0430845338dde332429996392c6514ce37783270a6614d43e1c26506c91bbe377884f0f860962427c6350c7231823e1c04f008a58cc6644581972e1c1c5cd43a7874e1f0c299853529690e9e3e185c30b7e1bbc1d587bd074d15fe1208866874f0e9c13b87c306fa213a2bac065016d0e9e5a0857f0f86170c2df8575074e0eac3de82f91aa10e9e5a087c3061a160c2c083a68aff1f0c2c18581065a0c7c1d3c3a305b60e9a2bac7c306fa15fc2e185bf18da1ef42ba83ab009231443bd830d06912d063e1837d0afe14c429985c30b7e2d0400980150082012c0248c5318da1ef41d58c510d3e1b5c36d877b0d4a1964a80834896831f0c1be8b410aea31b66cb884f909e0cb41978d05007632da2bac7c30b8616fc3de83ab0aea350462887c3075615fc3548ced058a4e546944b418f86170c2df82f916821ef41d58d408aeb0c7c19983350ae92d0668d8d5104f20a0c1428d0518da58dc6d347c38b7e17145a0837704721f0a626c24b0586181c01445758b0215d43c983490d4a096248ac2c519d91f0e2e18c4d168216fc66b87bd06a21f0c2bf85810a6214cc2ba89150f2650ac8b486d70db61aa4352869f05e61964ae080c90c22318e00980fa922b170c5a085bf19ae1ef419a877b12292d063e18cc92bda1f0c6648d9718c62d04132857f02b6057c17986d9056d318e62685350a662d041328365061e09343e1857f0a62033417082c31992181caf6815f00e60ac4025802896831f0c2bf8d971682318c8b48d67065231466c78d4105a633b25a0c7c318a23134299853506ca58541748c9d1b222d042548d8498c71f0c66495ed189a17141ac87c31992365c2bf85bf0a6a148c0ad815f05e61b5c6b3832b2be931866b38d9698a31f0c66487c30afe365c6308c8518a2057caf64c6199f6012c12c86350c72359a62cc04b2b75313662687c305f23502626c7c30a6614d46bd9619189a4e5a152c2a50dc131361ba96188f8715fc6308c6f189a06e463d8339067a064c62c8cef2c5232846588139199a057c0ad8c630f86327a62cc57f18c2313463d833918b231446798cc519720a346604c598b8a318429a85330afe313463d832306ca099417482db2c2a064c19e8339037216fc645823b02be04e462c8c911a02323467b4c599962325462c8c970f8700c43e14c95858a325469b8d2f191b12a45a04c8b994632e2626cc6f0afe15d42918c8b195a0c84192832323f2473c6668359194a32e465d803b196208fc41287c704ba016402e8c4d2c1a3232658c6130c4e18943108d9f1b5601342094cad98de31842bf85330b7e14d42e28239195a012c666836504ca0b6c12c8cc1197e18d41648cd0995b16fc2e28239199a16fc2e282390a6614d41b282db2bf6328e66082c5197d32866b08d42991731842df85c504720dbc6624c858c5e31f6025825898df31842bf85330b7e14d42e283af06ce0d8c13283232c3231ec637836d0472331263dc5bf0a6a17142918d4703c531be2e18c6f18e70ed41d88b0698df170c2e28ad707662b92630c32d0afe170c2df837718c245a463787bd1a0a34ec1628d5098df0ddc2df85c50f065882630c32d0b7e171411c8915997233441698cc08aff15fc6378915192e327416a8ca118fa328a48acc6f18c224542bf85bf0a6a17142918c7318f632146568c7d19160f3c6a682d719c60ce465891ce991734f416a8d6e98fb170c2df8c7c990b31ec2e185bf1a860b546cc8d9b18fb1e0c3de4c7b9abe35ea639cc731a92322cb194c6f98c224542bf85bf0a6a17142918c6f18fa31ec64183cf190a31cc19c82391963585c11d4c8b864e585263cc2e1074d1bbe2df85c50ddd31d6375830a98e731cc63a8c9119c60b1c1708cde98eb0b441658c9705c23482639cc6f18f631d416282e118f115fe2bf89159a9e3182427c32d065e0c741988d05196e356c6d686eb02da1894185916b047d15fe63085330a6a31cc2bf8d971aa2322c42782d12c3a3412427cd511916)))) (q (q (ReplayFast.packedGroup 6 0xafc34856ff8aca1732b7ec5990b995bee3659690adf3217c4608736adef1ee4ab156f58e565a32b79c2bd075151062879440ad5b5ab489d56f18da65a42909c5a324255bbe93f820aad370facb4d54bf82121164a5f820aa8d71054a3556ad90be143cb5656eda6060f6ab75c3af2ce55ba61e48f9aadcf0ef47d456e58f72177ab71c0e911c95b868f48c7aadbf1c841da874323595b7694787bcadb7221422c8bf6adb30fb4b6a5129876a44a2b6bc4592d5120663318818adab15142ce84f2ada7435c5dd56d1877a4e62894c72124d6143c89453738e5a4dcab67c50318895b3617d8152ad9743ec0f256c98e56529e1e094a6ad8f18cc20556c5835a0de40f255598b465562b61c5a323a15b0638a870f0c215afe2a7859d07da13cc3988438a9971514a6556bd8e565aee1e4968ca25344a439c56b9874a5ade347846aad6b132487f568583ee0ec48e88911226e5a1469d56b3a2321642b42c4572d0a085ab58c3b5279d5abe28a8882ad5b2304a2056aba30a1212b54c4c909655a0eb418484ad4f0bf4951515f8aaa457ab52c55b08421132951c69b25460f6a70dc3e71c3510be2178880ad472e5cb50c3752d3f0994a49569d87d623c2b4dc17b11e15a662aa95872ca95a5e39094c0ad2b0fb45f556938b165a4639583c90f651ec639583c90f6159661b885530e420ed4b2c4e8f88423a3ab47c26506ea0ac2b46c7b90f615a2e36686e0a24f1ee436492db224e175a9f4c26527d15a2639587aaad0f1ee4923568581fe43c2b41c3eb2d031bfc67b567f8ce61b82b3ec2c51fd559ee3a1874917a559e62bf8059105959de17c83daaceb0d2c31886f6ace71b2c3d954b7a26e46fca5b47138e261a943c9560181260164b0087d6ace34e0460d566f8166114a9c3c459112622142889386acdb59b45e783b517e159b61d883b7183559ae60983b117d159a658883b11605599e1b8913890a7214c8e856658ca60adaa2fc54528bd51d60299474acc71034205914b008e18b415c566187da2c02b2fc0851bb1597605f8dd8916f220445b4de79bce102ab2dc7210e9e0edc99556598e7223fc89b91bf284e4d4ab2bc33f0f2559562aa915f277e23c2b29c687058559468df940aac9f0aec1818388ac9b151493a564b8e4206748b856498a4e14a41b156478dea1d92b22c1090965590e03080b6ac832cc41f68b1eac7f17d4302871aac7b0674a6d45238a461642b1cc5c3227a03342c8875d058558ce13282eeac5718c43198506a2c316f48b05629a4364962aa5c6ff2a95588e03a8168ac43131cad25439a8721ce207bc0cd01ed53be12589df29dd587636b82f0ac3309b415b56178c621c6ab0acc510e694fce36693f2ac2717042108d42ac1b198c2ce83ed22d557fe3909170abf7034c17b4e8f9d1e130446fc13300510f861f088dea8cb519415c55f5a2024742af6c8c129d9571e13280ff27d11c9639287b0a8cb519405c55c1876e50329f5c7070d364faaac7c69b01d6120aabfc065017511c68d3910d0b46151438384f308e24732887c4d107da443c2e5557b8d361daa3b4c2652a7511c62388768aaf3198c2205567848e0d02912c4d12449556e2a981cb0e7a01d432d82b6aaa70954afc4275857e0af413a55498c721e4aa80c3b72afd13f6293852909f953c687d81e086c30d8439b52a3a5461daaa73d2a307ad46a62ad91a8a2570ed4935850f225546ae1da91ab297344dc8df94b8a98b0bf41ed54c1876a44ec2b891aca943158ca5051ab86e246aa88fc72d084e447a935c721076a0f64935885b0ae2247aa5cc3b5296f502c2b8935287a70ecc1e98d4ca1cf0ec40ce963b21ce372aa4cd137237e085c2b8940aa9270ef498c54838aa60dc439e538d8f6e4e32a1cc3610ed1501e334866f23fd4fa636583c905ed4ef684c902f06fe41d29dac3e709d214f29cbd579226b44d415c516b8a8a45aa9acc11f04e233ea7eecfdd209a0b4475c503786264bb280ed01d05aa0b1c81b501da0be0b3c80e504ba08a3be4254904aa62b17d42fe8674a5db069c0bc52df8a4e526295ec1ab00e5490e08f8425884a520a863c3ed0cc6431a90dc24d04920d92680c1ad1a02079a795d04f20b213c47954cfb884a01ca66dc0b119f6336a8e7c061008202ea8e6c4e10b3a220a8cdc54f0b460fb4383919b08710256384870306161f2c2f840938126000404a519d835a57fa39bc7370a1a1cfa8c4c6cd294545ae9de873ea2c307dca6250fd835a02bca6050d787921cac0d68379272d3ad61bd94809d1f04b487e4e09878655ea6fec721076a464a6f5c6cd2239376e2d183ed253936b60da83c7045136ae29285d89b4f17642928529097a16341114d9f8b3a55226cdc0d32ab536663dd94389b23154c9764d858a92501a6bdc5432339201e2a188069adf16549da4d67858a554a3ffc54127d11bc627186f08ffb0f8c3ff445f87c6117a20fc3e30ff90f861f0841e9ac307b48c443838c6e0e0a6afc0cd2b8d356e2a995669aa306d498a48f18aaa23c26a7c557257935363a783b3281535263ac83ab2479351e2d3924299a31d0c1da91c890a30e14428884d1042248c6684c6fa3ba085a3d7c4c1097e10a4ac74729861a09541298c6e8e4b1ca439291ff0d7a1eba6a1c4e71c1134f62658417096134ee89b85bd0e9246940fb85151109) (q (ReplayFast.packedGroup 6 0x5bea1f1c3e31f4f5ac449588651246469c8ba8743076a07b42d3820b07ae3e5e16a876e94bb07dc4284a4f8b3e1c1c8e84a4dad5a0f5239fc8c10dfe51021f1ca5d07c61cfc9aa8377035a29343de8c451f321514383836f1f6e2f0c0f691831f4a05ec19292df0f8529361f1935514ba1cfc95f85a7149a05ec8d7881129ea22acb268be8949b29341b793470e0e4afc86b83c91716388c1d88fa6949b169c0f6837726aa06e478e8f8b1f2e0ebc89d83d50342068c42d885d10be44dc8ba88c1042e082ca2080c5006a1c1c0c38a4f149a4e4a7cbd2bf06ee4d547118f8d064a3e5cb355347a6aa5b4a7b6c8450ff705b43fd4a5d8a965bf44688865119245d42cc83e30e7e0ddc0d68a5d257e0c343de81ed2a0e082c7d2817b25be0d8c1d7838b07ae0b1c7b64a5da68e0f8c0d6837726aa1cfca83817b25be29743de8bed1f323e94383836f1f6e2e3c19287c294bb541c0bd837725be16642a596fd11924d1c9aa91a714ba0dbc86b83c92ce62e243a0951494bb4d1c2a596fd11a2219452e4f978e0e3e5a52ec37726aa0f541ed8f8b075e388c1928f970e0e0be486b8b8887c70f8c1b891390aa6067439f81ed0b4e351c52e92050f7a5b74b7e88c71192232c468913722ea483c43282130416072c1ed80dd027a01d4b898aa32e0e2a82b6ec73f06e244e41d68f8b06ea2e2cb42c2f91ee559a6938881b1006588e10981cb01fe588a938c5a722ea469c105876f08ea11ec667888294bb1cfcb6e830d06e244e49388a5d1f111f3e38c84050a0d0f8e3e783e324094d1e2a596fd11a2219446491a7118e212c2cc934687c71cfc3de83e30e0e59a492a87412df559a638381ed0b4e2c0cb34874929ea4e841058911123a212c4328387058e0f5a1f1c5a703da1cfc3de96850a965bf446388c9109645d48d3820b07c65c8c1d88749070e0b3c3b757238b4e07b42a596fd119245d410580dd16025c1e2d7854b2dfa23248d396fb0e82162cb74c76f0d26126ab61d36d0c210f8e2a596fd118e44dc46496c307621d241f156c38b4e07b42a596fd119245d410580ed15f95a1639f9669075a5ba23e7c73f061a5a149388f89166a152cb7e88c9234e45d42cc837d03da541c105816d108a037401a88470f9e03b40c38b250e0e1ffc9b3d3670ed55a1639f96dc976b05ecaa24a5d9f4a169c0f6824506e206742a98f992e360cc4196818102fa21147db8f53108e45443828825047e0be41ed885b10ba217c431913722ea483c8f782130416072cb8b8057018a29743e6473f8e7e5a145da56a78b3e37f4b2656858aba1c84b58892322ea24a44108743076a169cb83836b235945f61b78f8c976b1cfc2ae81ed22fa2ed439f855d26aa34ec0bd91af29ea5b945f654f5902e24748ba885d101a212c2d3934783da0ec43a4838707ae0b243b7517d8a8a1c1c8be52bb86de498e17f8f70976b2ed438385450e7e15740f6917da30637f60bd8d3b86ee45f25dac73f0aba485c69d873f0aba07b46338a57186a29548ce8377035a0c3403a81e302f6063c0c491af101a2044409913711821fc48bb8dfd159a03a4a6e9493187e099413886cd1d1e2ed26fed0fd01622efc613836f268d34ee9aa873e8ff71fec4234cb18f862bc24bcc1f719611cfe39f897906e25b7a4bcc73f2d6224ac43289291042248c8ba83b51a7637d44bc8dfd14ed45ae17e83d69bfb07b42d3820b24c6085a4bcc1ed0b4e1efe1059727042d0f8e8d391750b7a07b42d3820b235e085410b876f018a00d428a81a10346220c0c383e308ea1fdc4bc87be9a77167c3838dfc8e7f34ec9bc85ab2ac637d43dc873f22d60dc40ce91391a8e2fb28b5cd5b16622c1c2cf870703ee4744a7a891b01ba2054105473f9a7616ac2ec85290a4e4de46fa95630f721cfc0ce83711a8e0c340ce8371184e07b489d83af06c60dd45df808905f24aea39fcd3b0b561764294852726f237d46ad95630f722cc458f8707061a5a1439f836b24311cfe0f687070b3e1cfc331843115ee13cc94e8375114e44dc8bb473f8e0e167c8b5873f07d624049b2d175234e082c3b580dd26c95a161868faf1f3e0cc490c4fa79f360c947d352bba576372aa73c0e704154a8e1d894e69a775c8c69d8b2506e206746fa8d47186934eeb918df51a760dc40ce85a303da351c076820b101a20448ba9137241e21741098dcb07b603fc03a814102d22b3269dc5a3166207b4383972f25462c1cb61968512222cac22c8d3aa5472cc4951969f86d60dbcb4f8af6a5471c1c95196a714f94a8e9fe8af705f24a8ab97cb310e0e15142d1964109e622c440b972d81da082aac3d58701e9566e20190fb2b0e566c02a51dda3ba0852893d1270d9215e42bd84bb0a6e1eaab95caff098a2beab94c20b2e4f03fcb92c0dd02cd5c8e3dc8fa518ce0eb2a48c4c529215c8635e9690ae3f099439583c906cd5c7622c944909015c6e97891e7235d5c662a583b50e420674a5c8b412dff231cb7f90e2ae2f152cb7e57158b3e5932b89c1ed0416058c1095711877a2c12a7ac59f09c24744488891b22c222bc22b94f4ae1f0fec2ab8e1b01361132b86c59f23a15c2e1b891e2ae1305eca8354e78e92539c3b64dab8b5636ac9dd570783da085410481991c495c162ae85d8ae07101467b570182f6460aa2ad45511951a4630886a108c6) (ReplayFast.packedGroup 6 0x59a46fa927118ce519c1b996a1273b49bc5cb5109982e44249ce80dd00ea05aaa33c5a703da06746a38c032e46305a938c1ed24de37d40f685bd18062f3446b8749182e49c439587b910364b6cb1d857b28cd59a6b8383d32cd23012b92c3732d422e62b34c3d32e0e59a42d381ed251e306cb91c7432e271a6c8789711a4fe1dbab34c1ed0b7a2f3c46b8749183659a41b98b992b8e49c440d55c7833a571c1095669979e154c3a481ed033a16f4b34570783da166c39d88c922ea47d40ce88c7226e5bae10980ff02cd5b9e10996e381fe05a2b6ec3732ce75a845cd56398e5659cc2bd85870b1e1b2c17a963902cd5b4eb508b90ad774a3c2a596fd118e46fc2cc87bd162a334c7d887210e861e6c26388850d5e2c3422b94a2ad5b1d2493856958af65beab46c6ff0a09518e22c9462acd70ebc1e092f7279e2c52b26cb81100a2be2b14c377035a077c96f9628a31f4f3c8c79714ab9b56140b050198d26328416782d52031556e2038496a1d306748748212aa371c1c9b154f58a525c7aa47c3fb092d44d60598673226a555a92dc7112855488e0ce8bc927023022888c3752e3d3d6e92d873c9bb701840144bd98a8a546a532c54f1bb5208615d82f287c70f5c981820a87a70f4c53283e310424d548888f5b0aba34ec87e817b29865a845ec4be187da23925ecc3b524462f646a6892b10ca0f5c3908bd911a6353409e892322ea08125eccbd917d6523c5f0854f03da5b8a911caa7159635342d0922323d93d6e1e996a114ca1e5c3de8f7f14ca1e5c3de83d3076a09947ad8821222206b49aa837504ee0f8c7d294ef29ea07dc9c0874f0342068c428825d060620bc1b2884325be0c2419e86eb1f6d53d61da872117de2a9c5ec8beb0a96135c86a85952a4a231c4648571293245d409e820aa9df0dd475a80af06720ac2932d72504153e3e1da8f8da4ca3532410cf8d06e20f4c1f188212d422c12410cf8d1f1e0f4c1ba8a65076a07dc9c0874f03322144181826506ca149c5328d4d125621944948821124645d41b883e31bea485c5978b230b3a53d27c7c3e31f1a0dc45998a6507a65a849938b049f1b3e34532879707a60dd47cc87bd07c64d542ae94092222485c2068f8f24da5a84a47cbd92d2a2f827c6c3d32d4229941e9837507c609947c69037a4da2c127c6c721033a52e447f88012ab53e16aa7940a87b307fc81b43d394ca0ed41f18f8d07a60dbc1b88af526aa0f642ae8d3b02f607b4b3543d987c60f4c1b7837115ea4d545de8a65076a1e5c3de8bc11f521654992948e87a73e3453283b50e420f8c1ec83d324d644a4895885b10c6143c0ce81a10c2e46fca4c91ef28161e842b1874d0e9617347c290f586ee3dc27c2c63f0d5e03fc5998af5160a262c4c78663061a17c458e87cb21ea0c147c284a916513e3653283b50e420f8cb268f8d06d60dbc1b88af50aba4d5469d8bbd02f6063c0c485a103da082440691bf293235343d080ff171a1abc1de949329de0bd27c6ca6524da2994b468377076a3e341f195ccad1b593453283e32cb606742a99659250652e437f880125e205ec91c915f1779596e17c8af4ac9b29941da879707c61ef47d4964d06de2f04b469355177a165499295ccac9b29941da87970f7a3ea41f18f9906ee0d447ad968d25060a14b268b330a96596ab46cbc12e322bd2b26d2832e2105c61828171060d573617c948f877a2e327c9d48f092d29967c983b103ee29941f1964d06de0dc4ae68bc5166e44442ae9355185634ec8ce90fd188e153c0bd807515a616841049183101a20448ba8731226e21ec42e91a5042e0f5c28d8145087d59ae5de85a104124c0c1eb564d9f260ec453283e32b9a59342ae93551a76311c0bd85a123da4c0c1ea564da2722cdaae6c72b2d762992a04c0a9031e077a7c9cf9306e20dbc1f1940917e65a845e2540987c6502458291d5ad422bd27c9c1ed14ca0f8c7c9855d23aa2fcc90b8c392d422f149a3c2f907b64c0c87851d586ee1ee47cc4f939f2607b453283e318ce2cdcb508bc505f20f6c42e885f22ea230490790f1266a30e49bc8c2aa1e31694b964f9383da0f8c582819d22760f8c5f9872b14ca0ebcb464f1d8af243c2532c3e314ca312478e836f06e22f0486b8b329e3b0f8c5328c49251e2fbc1d881f722720f54599885b10963e4a532c3e3268e4d541bb8f1d0f7a29945308c471f32165486a836f118e23245e2913722ea47540fb83b1234a085c0d081a304ca3d6c12e883523da082c0c280c50f9947561bb8bf3061a4754b734f1d83da233c463884b1e3a0ec47c947518f9a0e1c1c088470ea20c227c9c3c92df6388c3a0830307093c7646788cb11824afc1f190d7171a0dbcb84935517d60ddc69d8f1d03be157c5ec86631f261cdcaec84f11f1d502695f90d717194d1e1f188cf11a221949a387bd166e0dc47cc83752cee2f129a3c8cf11a221944649175118e44dc2cd83e30e564d1c1b8940929eb0f8c1b881ed0762085c1eb820b01fe037409e816714f54d1e395854b07c64d1c9c99409a4c22c129c9c3b12b994d1e39588cf1196483c46088c7226e23242cd81ed0a960674a8e92f711fa4694109817b01fe49840ce8dcb0e560f8c2de8beb2dd615ec3a0858b27d22e340448bd91bc2155ca048be123f22f9c37f84590e72144c44151af8b1e))) (q (ReplayFast.packedGroup 6 0x34ec0ef852500ea110421e84cb0a36303c8f2821297c315149eb84d107da05ec75a81df173601d4abc49078ffe0f4c46b935516251ffe1e9890717c21ffc8c8929d1f2257942a2870706ee46f4480892322c24afc1868c1b0e424f3c39a83af0cc60d7c1328b98a2c33e441bb89072bca0f4c5f087ff143a1514383859f09de13845e793a11222246c8b088af08ae49d4279817b07d63ad40ef80a3255a126435383ad04b21bda956c37703be028c75a80ef075a58a40d8830f0afa0d141a084950c6209628ded5e50e0e167c8d391bd179e4afc7108c1a8fff07b4383859f0ffe435294ec9071f2257945f085450e0e167c1e98bfb2dfa4d8c4648bc7234e4afc7108bfea37b1d24a6c5191aa7e3e465f085450e0e241c46b83d30b7a07b47c885ab242e5bdc58a87430e42464494e8af906d64ab449193cf075e46f2956c5450e0e167c2709175221a220c279845707d647d424b4f9183da1514383859f16225bf43ffc7ff11920fac9b24be19f2206b49aa83d3120e5794609854b2dfa07b45f08bf9118e46fc89b837728ce4afc18692ad0f7a305c8bb85371f621d0c3cd84cb0d5e4eec605546786ee2fe4af28c130a965bf446491a722ea2f348cc817b1d6a2e5c3319466a55b0ddc0d692bf061a305c1b191772559519eaf28c130b3247d45e6874923321dbc0bd869303be1264aec83ad1f412f8646491750abe58ec5f04f9191ae0f4c5878df5120e0f4c46b8b1128ce2c242a796fd119245d446588c11f2251dc9b18af90a9e235c1e9966b2db7198cb508ae8acd7235c1e987350e424a3c58a547796221bfcb1d91fa9f230f4c46b8b1128ce2c242a796fd1196230446391bf0a4e14a47c8936315f259ac186836306d60dd439b866315d13e46292890707a6235c0f68b110b32519c584854f2dfa23248ba91f5119621ec46391370dfe51dcb6d87310cc62ba41ba8f991f221ef4265953116195b6e46b83d31612153c0b583eb161201d421e851b2dd551de2d7963b0a0d519e48385af11ae0f4c6f0912102f62c442a596fd119245d4466490791ae0f4ca339477120e2c2c60196db17ea1574b728c090e421514383859f21fa34ec5c9817b0cc6532493a56db8aba5206058919c999f04640b44907a8ce52042ae85d90af25b94a3b83d3199e43f42d1919d1a7601d40518097016205ec0c496db0a9e241c93a83ed115a448cb92972302365c9c33189c7138600a2b93c54f2996146421e5725882e131421d572398225c8c5ca49078a9e286450a8c17172e00a4390866302361cd46058907098a448c97e57238cc61c84a6556db8b4616f45fc8a09140e2ffc0f684e10a8a49d40148743114e046cb6d4ccfa8ce52042ae90fd0bb215e4b7285a328ee0f4c2de87071432285460b8b97233a34ec0f6874300ea028c04b80b103122fe4014854f0cc6046c6058459098a4bf443b8ccf1109046e08d93eca903519ca3b88d707a62c3c2a2870707a6235c0f685bd29025b541f583ed161255742ad87b9162a1d0c390919108e22be44808923061a1cd439c93cf0cb60dac1d796ada52a112aa40c7070b4622ac48b93a115f2319c9f58b14a8ef37d4a33d47707a6519c6098c0507a6235c588948117f654fe058855f233952062a287070b4e0f4c46b8b1107da13cc455891727422f3c95f93eb1835519eb5685990a9651dc1e981ad28ce300c0f687072dfa4d8c46388c911962f241bb9137221a2304186925d24ea45dc5fa817b0e6a52043318b92a8cf06b42a583d306ee49740f696fd119654fc4609466aa7f152cb7e88c9221a1664a9f8d8524ea2e44b89c17b1d6954fe5fc8b9709a23ad4057817b2a7e5aee06e816aa8cf152c1e981ad06ee4974b7e88c7226e07b4a3393632d765c4c95f830d0f7a45dc39a829b1efd5c4e5e68d85178d5aee1bb8f990e6e1ef433192bf178d519e0f683d30e0e2fe42689466ad5b51dc46b83d30b7a2c2c58781ed0e0e36149b18b092d762be2b34c6330c6247c2b1dc17b119958e63de8f98a8ef235c0f683d326aa2c2c588947715f24a3c58a95c78e864e72a3bc54b2dfa23240f685bd2d592f864649175118e44dc2d381ed016247cc0f080ff28ed235e1e988d72e0e30645f096f711ae0f4c60e872111ae0f4cb838c1917c24de45fe819d270245c4b398bd0a26b01240cb489b9136208c1094be191ae0f4cb838c19180e07b42a9819d1bea30540c19439247207141b5837300ea2e6c89a816b17fa03745f054398b4a07b44008803226e45d41099727040d0fc61f893a8a37b14a48de529d8e0e167c270929d28721ce41f5869311fe125422b8884a8cf03b434d939d21e25124a50539d8b4e5c4a938c5370a4e4426339966e91af06741e981ed24e2519c90b93792dee37d4293852911ae571c1b5837322121d0c39090e3075e0d9c132939cab8f06746a38bf9182e1c84a7ad1712d45235e0f6926f179a235c60b5467ae0e0f4ca33972528ce49c4b83819d07a6351c609928f18361ef43908f9906ea2e648b88bfb1bc20cdc8fb5467a4e207b4b8383d3179e235c9378c1b182616bca33836b06e62e64ae3881b22ea469c8cc93a102f61bfca7a91f8a8cf49c4b8383d303da2f3c9378c1311ae306ca338b9906ea0eb47c5546783da154c50d8a1d079258e407f8119023e43a494c80891bc22fea938c1ed07a6) (q (ReplayFast.packedGroup 6 0x13dc1f5817b092a1194b14430b83da233c46391370ffe02542a7817112ce1efc2cd94b906d6232488688cb10f64a2491d83b5042a068428d91c90e961d34390837d0ece140c18683ab2506198432e873113aa273c4e68bab117617c48ca88e30f9605ec34e830b068a3e1c3bd8f8893ab1344b5f89d513ae17c43e5830b1f0148ee5d88503061a0eac5df93d72476443aa5cc1710ffe1efc1bb83ab1f1551de28093bf23f11efe3ff923303da259c0b887bf1716140c5dd85a125162f0c3908d4d11a6248c07f917524c91efe0f6859b119e231c464913722ea51dc1d887bea8ef519c4b388cf119245d4463859b03da2e3c995c3b52e5252628dec4d12d7d43d60bd92de87e70fcc9d44d4f882e5744463889328d9259e1b7817105f243d24b2c721265505c63ff92331a9e07b4a3380950ffe46f4579896715ee25942cd8721076a4c9c7c291c915ce1d343a583ab061a0f5494186610cba17c43e581711f014a0e1b588cf1196230404a854f0e6a1bfcb848344a37b353ca3380950cc60dbc8de96e7166946f61b780950cc6353c0f694670a9e233c46388cb11a244dc46088650e7a14748de92c50429353e04a81ed085e519c3ff8d4f25062f0a217c371033a153c2de872129720ed487188ff10024d4c2b4873d1b9610bc40e52838ffe0254a338d4f06e244e40ce81ed0a9e4a0c0448bf103960eac400913728ee08526a7c3712272166c4679719100a353c5c756eb876a3e141ea56e785f244aab71c6a9290d1a8ea1586a30f255986b308afcad2f02248734095812a48cc3ff557990ba0f6a4e4c18907b102564e4953f01293e162a58f84974b497c8fc49c98ffe2e9404a95790146025c05783ab06ee3e2c1b789c913964ba647392e89f0b216c43191bf23de3e12b35c563235955e604a81ad174a46741bb830d2433149c90c5539849a09241b454ef90ba45d496a4ba5812a54fc5d2538d8f6a1b2c8f9c6a90dc52e9604a87ff25164e341b5836f2a7255e45d280af037204e413294ef23e555e69938ba72e26541aa9ccb83015e340675a82652a7234029c6c7ff012a4a2c9c6957924da30a2abcc54b27254e369c6850317ae2f542ca81ed2a3f23b41ea538d87620ed45ed52338b5a3e463dd92da812b02543ff938d0b5a44847c883ab24662c7c1da94d89f2316b48908afb2a3e07dc8eb8b1f24da1d3c9c0836b1f2221440cc826506060d9429385d8a71b02549c69578ac7707b489d56238e2e457a919c3c524654e363ff83ab0f763e92919d2330a4e4e32abcc3710aa602543ff85ad2242547cabc81ed2272478c5ed817b030659645ea96018dfe457aabcc7ff23ae0252a8fc3b1076a475c5ed4b1b830a4ea204acb1b012a1ffc1d5928928ee53661de8f9aa9030a0cb085477876a5a84b428bc2812b2c6c04a87ff28ee2c0c9458b350e4249b4469836f01fe560c5795477833a0dc4a3396672d2e2fc2a33d28b0ffd47ce6e996011eb12c6e8f98975163602529b2d13726b307b410b4b1b8ffe233c4688865118e2c6c89b83ab26ca4a749ac5365a58a0f529acc3ab061a0ef496c839f03d607fc100824b042e03fc0b481670136029c6628028a58b0ed4b5083db05f22bda94ec3cf1ee547ce4ba91f3012943e607f90f8a3e71ffc46788c71192234489b91bf22ea21949458c73253a0dbc96281f71a9a085c57b80ff23e54b165838ae729324ab605996e2a53b31cc1ea51f38166166c8f95293862219c2368c7530da25a428ded1bf226e469458383b5281615c410a5161813606dc9ac4f83849a092c1cf4d4f8a960dc446388cb226e483c8c881eb25d130960ce915502f623f258dd2890ffd2c66b788be4962f1c5c94946d18d9e1b4438b8d4f2a3d25d61b889738a96241e0f688cf118e232c89b920f232121069618331236d02568b087ff120e025458d8371033a07b491c81831002478ca5c83af108230a204ac5950ffe2c5c58c80952d423e4204ac37d162e25d44b990d51196230446391bf226e07b41869289163e1c841da940b0f421ce439e82150e9a18fc0d08095077a3e0a58ccafb264a4a2c58f4b17a1aa232c907819d06e248e2483c7ff120e2c6c612819d06e244e45eb8d490f6a5a5c61449078ffe241c58c9719184e4b1497b49078ffe16c438b9161120e233c46388c9119644dc8ba920f237a0dc48f28b170d52521c57d9327163e49d63da8753258547960f690f0a37b07b49c991912d422bea8c8c19d2c4545862a585531635241e7c887ff120e2c646129719184e4a249c98bd4920f3e443ff890716362e949418c290f6a352489c8bd69f230dbc1b88aea920f1ffc2d88717120e1aa4a43939315f65c6497b92c517b5241e3ff9393119e231c4659137241e5c242d887170a0e452c5f08afb033a072c03a890697c30c341d58348920f07b4b7348d7824e52123ffc7ff07a6241c46b8b1317c2157487e8b9b182a57946038a1f144217642bc948117fa198c8ce8d3b00ea028c04b817b031200a46bd811b098a303a5f0c3d30ffe235c5898907182a306486a88cb10f623248868377035a49745fe8be1180e23048ba88c7226e07b42ca854514423e4427b817b1d6a34ec0ef8b9b0a4a01d433187350a3245dc21f830f099658a46368c0e9f2306b41bb925d17fa07b42a288cd02f63e4475a866317353e461bb817b09e2) (ReplayFast.packedGroup 6 0x34044b38b989a03153c331873d08820a6482e47d5898a1f5264ed4670e2602943ff8095193a028c04b8d01141a282c604932725d22f22680c0a50ffe140c2168c9d01461034057809700ea0254268859703da3eac1f6854f0b96232c43d8a19182e28545cb87212a02198c5e6843f11ce4b84ae74c9d814a025464e8c09035a0ddc4b99327296a2f2264ec54f0b2e13442e588c922ea02941bb81df02f65aecafb49738a4e51ca3ead3f118191c4e052953f28ce02943ff809517f62ffc5048a07264e2f1c38980a3012e4ba2389c377264e2f1c18681ad24324672386c8e7284a00a20b1c3bd236102963ff9233012a058c3898b150e1a2c3c2d085450ffe029458885cd264e232c57c88c1061a1f545848b150e4215142d986a9290e1bfcb6d87348fab15142d08b110b9a232c46088c9221a2c5439083ab0a8a16cc35494870dfe1c5427b84f30e7205ec1f5836b0682555c63e84988f571d4c3da91b68e2702540b187ff12de25c4052872b265d1c360b180a5012a1ffc6fa8b110e262c54386932715f11c4e38b927482c71ffc9199467033a02540b1970718361c4c9624163812a058c0ce946718364e045e787210f56304c0c185a117f6154c3ff80a50b6607b435494870dfe241c94088a706e644dc5cc92ad0425058e39d87d502c5241e0c184f68fab1ffc1d592f7075e0c341cf824b25b208042c681ed033a1cec4639137042603fc464910d0b361eac2a980a50b6602543548ca50936521c24a80f10dfe1c541f588e7121e1044279809b084a241c1b98b9682c7232c90787ab28ce154c0ce80951f0e060c0e2807502c51eaea33819d014a02543ff870d2e0e25ca386c71713991b461d786d08d9f060c4664163830616840ce81ed118e232489b91750426058c10340a58ffe48cc04a80a516160254588854b0b4a1734464917523c9029604a819d0f561b3c05287d52d421c324bac3ab25c51f5660d8713a7025a845e7470d833a1cec4649175012a23340c18f86814b154c0ce80950ffe1c3421687d5180a306c9c08bcf0eb216c40ce87170756521c389897500ea0294a55850702f650e40e24975a46e05a40b5912f28b603ec0ca85068fab07b40ce873b118e44dc10980ff0ffe16c427387d50ffe1c5c0f6819d0e76231c89b821301fe232c907887b119245d4386842d0b62025491188cd09a205ec283914b02d201d4052941129563df47a882d31f691c3604a870d27fa2fea386c1ed033a1cec4639137042603fc3ff85b109ce1c343eac759075614cc0b48167014a433c07d470d833a1cec4649175012a1ffc4ba8d008d9f154c0ce81ed012a1b3c3869191180a304c0c183ed1b3e239445388b101ba44dc3ea8213193a07128c8c0950ffe1d4c39d88c922ea23340c18c0309a25a4435786d31a9e302a386c7ff012a1c32612d5c92bf122ee8fc85270da31ed43d646cf8f561ffc3a980950da222ec6028bfb182616940c188f30166286c50e83af06ea5a44b8f82650d9e4e5c949835e917706740f6873b118e232489b9175042603fcac188ba8da302543ff86d1012a06740f687ff0e764bdc46388c9075e44dc8ba821301fe22ec0598c2506d60994b1981611abe0ac24bac59b03da497c8aa48bb83da43c45fa47ab833a025494187ab085a25d42d288bb258a20148c892aaa58b2e64aff8c1aa3231cec465920f118e44dc2a981ed012a1ffc96291909177067445d8973ace22f3a45dd64d100a4c9c5ce47ab8ffe025494188bb0aa625cc3d5931d17323014609837303064bba98ec3af0aa602543ff873b11924434483836b06e60eac5c98b9725c6060caa549738ffe025494188bb0aa64b144b98c0517f64bbc0bd9154a5df0674a1c92f0a58b16c43ac836b06e60c341d5871713861c4c95948bb8aa6067445d8d01258a05ec0c191551f0d4b160ce81ed11fa59b48f152ab972e060c9eb52838ffe1d4c04a87b50e1a4e941d787aa88e711cc8e646d1943a286c3688bfa8f5706740f6935325ee20745cc8c13241e0dcc91c470d8f6a1d4cad4872b0f5a1eac1d792f7143a286c386942b0d7949968fc85070aae452a91dd20f25e13e1e60b9381179934065ff9381178d31ce426838693af1abcb4448f98c6623e24c3c7b50ea64c724bacc0917ea2e4cb258b0a917706741b98b9d27022e020b8d1ad29de0f5204ac17111761ffc919946702e202541b5837112ea275c59a8f870e42261c4c481ed1a9a1d3c9c088d3124621440cc80ff109a0c0c1c382bb04ca0bcc1b28727109e19bcaa949d782e2519c04a837112ea233c463936503da233c07f88c922ea166c9324975ad4231ca04ad46702e202544ba89d71a022cd49368f87ad422c0a680c1ed2555275eb50966c92eb233c468886507aa233c46888650a9e4e4c1da8975258a2c1a1c1c05107051f663ec808a93ab0b5c7bd49cf8dfe27362d996e292cf09943df48e38c76104245dc0af06f634023dfc2b7270a0ac22f8c859106d102e1d89602861705ec8f6417183da259c0b880950a9e1ffc91987bf0eb20c2c4ee94b9074e140c18683ab1776102c2d986a90f261bfc4e48cc7230605ec9779628881748cc5dd836b085a2eb41f68f9d229656fc205430b8ffe02540b8896703da1efc46788c71192443494491750b36153c18586a9194a4cac2d985031392521c5df86ff09e6))))) (q (q (q (ReplayFast.packedGroup 6 0x474111479582da13c437581870f2a1c2a3fcc1870ff20fe246cc4f10dd62362801c27d051e400ab94ce17086a4292b93c42308a15c960b98202a2b3152c8ac57238a964f9a5dcc1ed177144861189120ae2759c4adcd5b902a545e68bc915e8bd31f1c8a8960f0bd20c22af3c619086a024caf383f4ae0f440c8cc56ff815600a20f3c1e703c6018402195d2a9e315640c894f09fe7168c0748ff32a855bde1fa886b105d572e94c915e9ce7572c73955fbabf60b0a0dfc5510a3606fc21f52a78ab24a9aacdc5572b351a3634682c2a38357c48e08d4ca9f3231c468884b10ca0e141ea830329f1247e3a183b503da47741eb851d123d5b9e2a983710e715b8e2d39175234e4664b5991d0adb7203448896bba3324e84b59c17b2c013f6e03282a101793f2e7e58fdb050a3eeaae5d6b32b960b4476156b385ae0b4c74f4e739fca39ccae5442b8caa10aab44c2fd05f22a52b38c59709aa173ab26c5b90b2e527ab20d641164914461ff8495092e1b6c020844e895714442558882ac971cac3d956298e76234443288c922ea231c425859b0e9e0ecc0f9838707ae4c76163820a9b4f04946d382310af215f425e85390445226e3148674896b1b3498e4251899e12d4463889b04a14ade0d4822f0451346e95b81f91a3558560c191e2a8d351a41a256038b361732afac18311e5576e0fb83b1042d575e1da94988a1747fcb9044b5912644dc25a42518b9e17442b0825084330864463850a884b028421252438166490a6d3c2311b4d4b8e2a092e2aa771c9ca3f4d9f8a86367a8e7c159239d454e01c91528e53091c394545d8b42575a913c54f244d31862d38c6099a3166466851db86ea54ea666c54723b52426262890889bf00cc26f481f8b3257d4b7e4519882a1464a2e84c28acb07dc8df91370e9e3332285c109099e576c2e885650ac2142c10b881f2c8931e663c83a284a3143c128489b8aca173a128c10911360942906c3b5241957fe26b95d0abb7133c2e78219118d553e36d849899931a9c373491f923e216a3cfd137237e1e7c3d08571199123d61da885b10c623d48df91ef2a9e145a739c2d51ce5573e0428ba6ab7f0fa41f2849cab531d0c3b755a788ae1abc25855839c82051c77f556f8da64c72ab3c0752a7d554e15e80daaa9701d40b2553fab0a05929dbc6370929086644991370212086410b851b276d54c631686e096832d040ce854b0e4252dcb7f4aed86e20dbc576508ba11610d484952e186f64b82a80c10b0d664ea2a77c66d29dd03de02580f684eb0ef4132958505620d7c15b82ef063218bc13a530185f24c02a7fc375056d53e61b58362a9df199c30854cb8d36120aa64c37107b552e623280daa96b1a8c38786110e2a1a8aa58c4e929fd4db636d936ca9571b2491b5473a27e18ec90f8410a8df1c1c5f65469a9f20d02a33caab28ab133c5fb5439a16a40c41649058a84b135c2658aaea81306b41bc87c2a7e30274b6253ed8b3238829d2c6a909314e2e5cd8663010e4b3421f938b181d4e5e1389492a7171054a985385849a559a9b2cab50a062ac2997c0ab22254cae04f9112a63b049c91b52ef86e65a8a974c19d18f544063a485992dfa21be880876e8ff31fe443752e38b2a13ca95ec26725794b8605a9112a58b01d40f252adad422eaa955c5c107ce4eea949c673089548de23084bea33b099491b835e8b83139c2e084610d8a4672946c5c12519101e2038500a50711848c45281ab4e30aa922c5c108c21b1487586a70d4244ba91bc6ff06525852917c4d7010a4e2a914cde123ee05ecab75223809e0ac246fc48b097504b609688dea43309cc17b44b5821251a428d84b4a36f366c17851b18b821b14897519dabb65aca8c8c4610d8a17042109421225e1a9c1fe90eaa25f184488c922ea24711647dac10928dd34062c584c292e703fc9f647ff8842235a3eac5b32489076626594552ba9046e14c873c812b1ffc052811b0faa10b4af2809512e63ed450e8a1b06ee06b428185b30d52448c68080ef0a4e076492c830f03620d941b1858d092a0ba4aec86e09f6b02944b987ff0faa153c2168fb50235448e0518f9307d2163423291229f6b028c28185b30d5232947da8f930932163423284110bf6448e680925903b206c27dac59b0b9a23248ba81ed23e925ce052837703be063c0c481ad12e6486c8ce85250ffe046c652816b01de00a408f8f5098e731cc4914f878b3652bcafb4f5184e24af26bdd4c909ed32761bd94088fab0294a9f87d5012a281c052811b0ffe32942d98c9d0a4e34068ce8d3b0146025c0c4802908ca03bc7c94c9d812a1ffc08d80a52bca2fec64e8bff035a0ddc99394b5178d327650388ad994a4cba3eac0a50a061ffa389c52f035648a208dc7ff2466046a220c59b2961046e04a871328ce327460287d5012a02940578b990cc601d43ff85031826286c50e844102f606246bd9259098a3034234811a888302941bb81ad012a1ffc2818c130b3a0fb460d8721015e2e6433194cb0dfe01d42a781e325be1494680844110ee46fc91888ac9a030ddc0d68a1b143a13146068c6d24b20c3c0d8836306ca163417384bc915b306cb36940d179d1f5604a9467193a306c3908713180a02943ff850318260fb42a7842d035a0ddc0ef897302f6063c6cf840d115a443489189010faa) (q (ReplayFast.packedGroup 6 0x2bc46488cb02f6444c3d19175221a469c4608c21186a082c38384f3030a1dac39a83eb2bce0b5c705972906763792bdcc1ed0b4e233c46491750416232c46088c7226e541c8d28be320e65ede1b796a1176141ce01a8be3164a06b41bb830d22ee41cc5ec8f6ca5a330e4b338be3033a0dc49688ac50b4e07b4b508bb12a970be41ed885b10ba217c89b9175241e084c1058dcb01fe0374aa552d1acce2f8c0ce83712d422ec4a6292d11b215ed661a817b2c455ece1da879eabdf166c0f980e72bdd5ec628a851321c5540e2ad95032945145e491881b0e9e145c8d254f983e653e2a86c36b24d901fe03f950caf375e6c6cf559d80a65672bd7c1231b595eb611e823b0352505abd5c5a103060ec447957a9810a13340a8558f88b2563a926c5450e0e1c8492657a783da47741eb851d10b621748df917525aa1e72bd2c75528555e8e2cd80e705fa5df2bd0c18326215e7e11c80a4af3b1c1c9d9579b914e224ca485799910a5b6abcbc19d03da0ed48715185a30a1dbab41c813102e223448e876f0ed615b4b415795a1e215c4aac49078b42241a63dc371288231ea9e2c8ab0ae24f12bc9c5710415537607491230fd65372acdc1952b355e460f6955eaf1f02e43c4578d808202e400b80f4af1705ec10242078b42060c1035405899a5012a08c5a501d25ad20dfd41102f6070c0e28731037d5e262d88590a4ff49fc4545787a26e5342bc2c80d22ea46fc464879d0a1a1732bc1c1a90786505abc0d6ef1c4153362a7870729994c1e17d9306aeff02a40f2534da69a233abbed5b90b9d477e07f813d23be08aa45ac74909c21c1c45a891b2e1952fe0f680e9099252fabbdd12310194d161b79344aef302bc0f2570f81fe053a935c19d06e249aaa47d7770b1a15f46f0948f02e603bcb879298aeef16342be83ff01e2125abb3c1a92ecd5dd6126824906bd5dce1b786630e424562bb8c5af07f61252bb7c3cd026a1ecc2c5858f098614e4115576d8b3e1c1c92b57658baa0252bafd48b05c24f82a17c36d03060224a1751b784ca4fa436591b6a67b4cf42e640fda27a1a1c07e82c2adeb0ae415b825304ce1c328e1d1c30e755a2609d81c4ac5305ec8af520b8756482aaaac24d04960ea2439ce5d02763742046c8730fbe023265cc5c31971509ea138f48a95b0b3c7e254279eba0b2c72e53ff8492092c1794713834e1c4a97cc3ad1ee548d61d690829f8f157411990fc9f0b3e141eb4d679f8e55546b3901a9f8f3f347f282c91f8d438638393a122fe5c52668c1fb04452b3685d873121612b2635f94a283a307740e8853c956329dc55848518e9e07dc1db8850950b1d248704a7794ee2a149458acc950b33444a58ac9284e29dc4a592b107560ef4542823b076a3e6a668c94b0b362b22565c54b24692a5628694ac94ef252c54a8acd15962b2453b8a85158707b46684a77952a2b344a58ac9158629dc0da9629047a4ffa561cacb152a2b344a58ac90b320ddca138a9512965a843de96892dea4132551c8c7226e07dc1d891a5033253e254aca95150a2b2c4a58ac3047a4be49478aa2a5f3252c56488cf1192469c8ba88c7109616643a481f32a860f2c3b78e2306060b3c1c44ac3952a2a1455ed1af1aa12a564a58211129f08ec1e9494d84ca0bca4a5cabd129a2a144a58acb2cce29dc2ae975f24cd252e4a58acd129e2a5456190d714ed2b0e55e894d2cce2a124a7cabd129a2a144a78a7706da44e24a7c94b159a2af43a4894d150a0ec40fb85bd0aba0dbc1ea913b10ba219428a85a70f7243bc8ba91a704161dbc2b984751585252e55e8749129a2a141d881f71296253c39096b121c6248c42888d30342068c8ba91a72332550c9d08035018a4be4ba04abd95462af45659765159a25345428743076a1c84b7a91acaecb319c55156f586de5d9255ec5ad129a2a143dd92d7157a4a2456696f50bb629dc0f6842eadeb2534baf8a84a7ff481c5515317845e06a43dc93170bb525469ff8610929b5bd40da8951129a0f1c1bb9767845e1574bb392b6adeb29dc1b8976d154649b456683cb2de95db653b837118ce2b3439092b11596169c3a196a1152a0be41ed885b10ba217c8df91a711821e6cad493f929055dae1fe9118aed303fc6d6576783ce0892429c74910a5509e55193e38a964f8c6a648f590b623d447691bf0a1a509abb2d6a115295d8e390837123594ede29784ed0b0a08ac24a849b009a522a6ccc6a90f7616b43c8878d1b32162c9db576186e249b2bafc7bb0b5a084411a855d0bad5d768ba90f0aeb70f0c11557598d4e18420ecc549082e0762a3bd0fb28ed5d5e2d490fb2ca959360da921cab4b131cad2964d118d4876112921d045553861ef94e0a53b3e6c94e8f8aac5758ac28391f90922155ca2d57558c5a1042ba9c47708660fd2ba8c55d0bbd5d3e25484d886ff3e6c1bf8f62ae9b1124b98574b97f6133460657499e9a3dcc13c8f58ae8f04fc72e5745802e003c05b46f98de61be41a4574382da061aba0c6eb06115cfe312803b047d5cf61ab9164ae77003c12c573984f608fab9bd5a12bba1132b9ac1b52c96163c115573384625572b98c62d0ce95cbe11985daa47f154491f565d82720214b2e572d83f2088aa17d42f1b3d448e449913703da448ab8ec5a522be33dc0bd83eb2e3a081208ec1ab045a) (ReplayFast.packedGroup 6 0x31b2092c11d16e6075461c92e9241e232c46792d7186d047651e8a41023a2c941b8855320e630dc377859b119e23248b7917503b223f499e8205041204940cd819f005a07c488541d9823a2c948398c370dde2ec40c181d8824b04745929073186e233c8b78ac5119623248ba88c71126166c2a9837111fa4cf4aa291ed0412146c21b8be30ade4a5c07f8125096630ba839c1d5187241cc99b8ac4a0e7075461c811d164a084c1b882fd01ce5bb41024a3f84625eba109c1832f6904761098c37119e2344432811d158a45ac1d7811d158a084c61b88cf11a2219446491750b3606a40ea8c39148628fc17e934d07b62ec41b592b104ca2f8c1af836723da0c3c293817b1d6b5b149f880a90813522c474411d842630dc46788d110ca23248ba859b0352290c51f822d023a2ec41b7930d07a904760d4822d238e327475a817b0312082401481eb0239084e0ea9329187107563b381d504262c941b8890b186a102461b87bd29a63e641ba8bb09217060c927440983aa37d2109c76703aa0f4c5b98213186e46cc9aa8be32a3630d2109c76703aa0f4c5b9855d23664d5469d8be3186a05ec87041d584262c940ea885d1192242c4678bb1186e0dbc11983db05fe2b12109c767042630dca6988cf2c462ec44648be322ea4d440eccc3508120762109c76725a22dcc1b88231158a084c42e890b07b60bfc5d842138ece4b445b981b506e245d48869273186a5b8c5f183bf061a084c5d883752c760d8c42f871d1c1723040738c25adce5acc102421386e20bfc04183db10be23049078d9103865acca2041d58ece30945d894d306de30dc10986ff0e0e075461a4c25a2ea1d9c6128b73045e08b461b8ac52c722f8c0739542984b469c8ba85a720e607b42ae820902f6487cb6297572d4230d45278be29217206c42e88c9119e30dc1ba8c25164a08bc5b98e0b234a242a612c76706e24b441ea8c2516e558e660494d3119e2ec446491752c462c941168ac5252e03fc07397a3040a135c0bd921f1841588e60481b906e2470c6048c392c462dccb18c1fd075e171cb2656238b8e41caa69cc391812171ca69907316e5565689f8504a9a7534c562908b0dde2c92a69cc0924e30bfc9a6508b845a5eba377c8cf22de2b148458c39036a166c4028c21119e232488692730dde076461a508b8b36201461088cf119245d4845920917c5422e8f6935102f631b68aa8c348ddf30241b788cf11a221941ed829d11964c1461a85570372302446788d110ca232c46085c706de0f541ed83af053a551439b817b0dfe48742be91f8881301d460488cf22de2b141b888d110ca171c1ba86ef184210242be85b10f7a4b445b983d5036a0ebc11581252122132c61746ef9812233c465920f119245d42cd86ef22aa05ec97491ed16e64ac45f146ef86ea3024467916f158a0dc446888650b8e1ef49688b7307aa420c0da83af06ea19cc9389631057110261ba80751812233c1b888cb241e23042e38c21081256540bd86ef0dfe1c5c38c87370f7a196caf4908a8ddf0dd4283914b2c591026610837500ea30241b888cf1196230446491750b36171c28e819d0376520c5b991ed0cb62f8c15c92b122961ef484541d99812233c8b78ac506e2232c90788c10b36152c5218a3f0396070c28e944102f6520c37f865b29a647e428385250aae0fac8a58c2103b24cd46178bb118da0dd41a395e90dde0c3c20454d39812233c465920f06e2152c0e5819d16e606e446888650b8e15f41ea9349875e59328b7c8cb241e21ec4608c090b8e154c1b881b9027208f49a48c3522de308404284d7247e0674a208b73037e0f1c8e553499196483c46491751812171c0dc823d26a2060c5f192e923662dca8b7c1391196483c4608c090b8e0dc40dc823d22de1bfca208c7b1b2205ec5d8915506ea58e28b7c5571196483c8b78b7325a24ba42d89348a2df166c2ab88c922ea0f1c8d991cb17c60c2c8fc4f35846246ca612c3af036a45bc61c94d3075e2f8c132835f1e6a01d461293390e2e30d279ac35f23b60ac4b118321186a060c79a4c2580ea4ce461a962319ee0c9c612516f875e169cb1d8be303e645bc93786ff186a09948af91db02f601d49b0563b836a534e86c823129a545be5218a3f2742244448d8917123a44dc8f7916f1182219446794410e6e30dc32d83d5234a0ebc5b982652c762c942a981cb00ea53fab1dc3792ecd084ebde822f16e608cc56281ed1c16084c5d8963b0762242eb508be284270bfc1ed885b10ca44dc10994db01fe30bc48587370cc637ac61057bd986e41cc4678b7311a208b443294d3a98a2b120eac5a92f72457c0bd85a729a630242d497b92882457c0ea8b73211f08bc6fa41d58b4e05ec3b383d303da08cc0ea8209158a20348ba913710ba423c109814507b55ee637f92a6a0e7382c3b392d1186e1ef4bdc4e0b8ece4b440f685a70a1e382cbdf97bd186e233ca839393118e2324465913722ea2304839820aaf7b1d9c70592d1164a07b42d397bd07a55f060c9915eaf7f1d9c70592d1164a07b42d383d30f7a5ef61198ac52f77039c105917510ba5312705d2d1164a30e41e98e0b04662b14073836f176207b4b508be30762169cb94c2fd07c5382e1b78bb106d614742878c3925a22c940d681ed0b4e0f4c1088c370f7a08ec46795070272))) (q (ReplayFast.packedGroup 6 0xc2c9d88a47061628444d688fd129308e41e948fd861625f40ce830b12fa28441b883e52a3a23f4522817b0b624f0a28dd35114890c2e8bb8a450616292428d8a47237a08cc4a4855d07ca005401187bb25ae43bc5148a3301ea54d28bbc30b0a062922185c51b148e46f41198949061626b48bb8a4b14220bf448f51bda2ee292c508830b135a0ed428d8a470aba4d5469d8a4502f6463c9338a488617146c523855d237a29148bb8a4b142208bc8d989f11a9a248c8ba85a1061634ea8dec51b211e291a8bbc51b148e274e2ae8cba8a37284427483e7119e152c46388c9119644dc8df910d10f6274c4f88d4d1496170c65c85590abe2914514951b14921d4c98f89ad1e3646949c985b30a3646f451949d3919e231c8df91772f9226b450891b3045a2524b50927113a55f265248a112d624a3c5255177919e231c89b87592f9652c44d681ed035a0eac186837722ee541c50888cf061a232c460854b02f60d1437f873906de5f22a58c5c503fa52c2be5c8cf119245d42d98a3323ca4ac44d657c9ad42274abcec54b2f395f1e2d48cecaf8b1bfc927c559249d5e462e281b5276932b66518cacab730f940bd818311e229129a7d1752f213de62a4934e8d771c1c7bc46b9ab72172a2f3c6b90bce1aeabe1c0ed01ce2b12bdfd75d11915ef62d685d6af6f04f478657b583263782bd2c13d1b6150760f9855107da03a40c188e4a5f74f3c383941ca4f3064c93c450dadfa14349e652b3a5f64acabbdc0dd0fa93ef66ef82831f795d460fd9390adcb1d3cbb151b9875646e2b3bc453089e0ffc70d563b826a1172b1cc3710e4205c2b11c7bb124158563dd90eeabeb0c5c1d1504784f6411aab8c70f2f4954ce3a78a5ca9bb0674a6054d38b1a12529d8c3cb036a46bc90e51278f72449a986c36f20994b46393831906c53dae7b59670a20703a4b3891030409493e0c98504a45f063c96f52078aba08bc90b51d9a3b24c628e3c55d04665b928dac1a9045a481a8b7c5cd0a1e46928aec4c929b9455ebb68ab0a21706a4874c1230445437e1d98f8c809301248fe8196a0e70dc448550058b4215449d897a09ff307b4bbd9290920b04242668417033a241491f42b38492091c1594f7b86e23d1a7bcc1ed0ee53dd627695709edf03c4baa4f6ba206557a7b4d0df07513d9e2d99532838b479c0e24f65a36a0bd27b0c2bf07513d7e9a88f5da3ce48e27abc0af047533263368cc89eab40141488ff880a301442064f4783da151cb0a45c18b5e170278dc023004e080ca584f198c561c6c72dc5ff0ce92bae04181f721d1238e11997508fa71684afa47518b4a52fa048c04d22b9002672d800901221f4a0c3c62d28b504963eb808a81231d4400482c91eea049457580090592014c89f8339067609dc1908f711efa3c6c7b7816d0e623de415682a31ba23d5c0e0802f185e01643eb87f70122061c21684ef11c5373e0e0802f01212bae00482c91cb6373c7b947f986ae14f23a8c0090592396c0928dcf0012396c3a887d2811b015c019861f08665d4c0a1808c8f2b13c430f87948ea31d44092800905920ce4019861f06760c847b88f1b1efa3dbc0e084f10f2b05b43ca869b0ff11d463a8800905922bac6e896371ef1373e1968f4895d7396c00487d385923d223a8c12500120b2472d8f4906760cb47b887311ef9049600482c91ee500267b180091eca187c092842d1cb61d447a343f7807a0fda3a8c7d3067200f478c4009824a10b472d8f47227e09dc5758f610ea2373cb1b82a11ece3d5430a86410cca3d8c46d833b06421f1c8a88f6b1ebe1bac004475195d63d8472d8f470ea23dac19d8f6295d7396c7a3832d1ec51d4672d8f47227e1d4472d8f47227e09dc092842d00b22bac78c802f038202443eb8c2f1ebe0c847b14c2f82da17a2575ce5b15d63d1a3e9c33906763c647b587d307ed2bae19c8f628fa70cec3e98f6a824b30bc6e78e5b1e8e1a4c0ea8f5d024a3d8c7b48c85227e3d9c7b28339065a10d414e8f191ec2077c0e08aea9ed3396c7a38f63067209dc72d8f470d260754092804b1ec60cec7b58c2f1b9e3c640178f691eca238c2778321065a3d7c7b0816d0382061c3fb85e90ea33d5415187509ed3396c7a38f6306763dac7b487d38fa60c847af4f69805e396c7a38f6306763dac30e83f722ae10d434d8f6705563d8419081c10f2a3d7a617ce5b1e8e3d8c19d8f6b2c6e3d9c1968c2e98eb05b463a4e5b859a0b4c7ae4c6d81f2397a61cc04729ad29ce07680e714e530be3988f60964b3edc7d987311f3129065208e5b058a3962520c2d1058e3d1a51ece5f058e3d8a3a8c7311ecd076630286ac83ab075416a82cf1eb907567b482c71ef5049672e8e650592396a08ec125164a04745b981ed03aa30e451e8a4103b230d42a285a1185e30dc46788c71192232c4689137109645d44608865035a0ddca83820b02f605fc0c2875117c60eac1869177068a1bfcbdb87388ea303840f683b1234a0f5c0d182c70ea130be0928b250aba075461c8c218b5a1eec2eb46ef85fa31ba215c2330129084e138842a83b3049459281d50a0630e2092c11d16e607b41b88553024a4ba4b85920f0762217c5f196a12cee2ec2092c125184204745b9819d0aa60dc40dc81d51872084c61b8239245e0254562412583aa30e4092817b0306) (q (ReplayFast.packedGroup 6 0x10fe185843f093e1524b10892f9192249e8ba889983e643c224fc30b014a127c21f4897a066416c16490b6893f132c2a4837d0c0e008c24f8ca505860eb40f9859b205641442e888c922ea4c7224fc54907ca225c51d87490b32565c46388c9237e469c6a6876d023a1bfc3838a37093e493c9c993b11355225e8e0928b0239127e2cc93e30e0e047451b89d706e225ea21fc0a5087e28e46528a59093e24448df8d4d14be0f942d383e9112e0374b4a8496893f169c3a483e507d24e843b787070d26127c528489783e65bba43bc5af19d910fe1858417014a0f94262892f12a610fc43b8435112e050482e489792a60c2c22c96a9112a2224a0848778616131421f865b12a6005400e978f098a105c43b854f112e226443d8927087635341f68a5f13ae294243bc4c508b2524435781f30b4a03a4370955f0d26512a21fc953098a11642a7841712fa10fc43b8893237e524425996451a9a1abc07f89b523d2297a4bec4c5082e254c22c846d002a008c07a81f301d2557c40688932b263a8a497c6010bf224bc33a897d13b9274e1d9896492fb198c262854f082e13a41f3897d112e2264460887b241e249c21c93351a9a0fb44c48a5f13a629424bec4c508b2105ca4884b30d5e03fc1b7926d14be25f452889d713125a5c8f489b493af13a41f389d38ab232e24bec66307ca431c8cd87b514b124be2628459082e16e40f985a5125e26d44be84b301fe4fa452f874f0a3525f60f9975d112924bebd7822d13125d849d88a5e90074c7c52c43ef8ab216c428040bd816e1132052c0a512860c2c05e892e8207157c65c40bd89d20f9c05e8c8d017a0df44b8919f221e288205ec0a512860c2c51280bd12e21d3c0f9919f14421eec96b8103141102f60528943017a0c2c00a860b004617e4117855d242e499c50680f514425f1c26480e914321c6c3838ed6817b02944a183ef138e0c2c4d38109017a25c44018a1d13a657cc5124803821202f44b884e907ce133c2a582190ba20edc4658a2510f632e4966855f141102f62a9837315d502961f780a5143a275c51f89a7138e10ac4b88373033a02f450492d70f7224845108d47143102f62158971033a271c1b98553002a18042fc801d085a198c0448675017a072c71488032eca1edc8ba91a712fa28824ebc0a5143a289451f8721134e10aca958970814b0c2c0528a251496275c99389a693af166c4eb4a4b8996131c5048a0d194a28849b1951b0dfe47dc50c49d7944a1c843a7854b06fa181c01195250b960ebc46391bf02461e6c35782c305e902961f7830b07ca18042fc90db014a282433a8dd713ae2884525936293af105c2a58ca50f6a1d4c5069621118e224c4eb946c9baf271c5048663002a00744b880bd26ae02246eb40a5a1b6269c66d80a4a1b7271c9c38a0919b625c41b9931f1412152c1f283e714421664a8d8a190aae113403a936321b64cf29c3c9c70996198c98f8a212b2e232446591a710f63de40448971045a4d549d0870714310fbe1f78943270e25c47e38a1d2786422c4d353c3a64e435c51240a5a6ae02929c3c3ef12860c2c9e19386a83308c46fa53c387ca555c5048a3f143a132cae888c7237e048c1e3826527d20bdc51286af0e9e50629c3c1b907de250c4d3819d012a4d5c9c08a1d2d7a28929c1c8f1067e33da9abc5c7047147a61e59734a33f1d241f281f30b4e49bc50c88f119ee05ec37f919f233132362ae8cb8990f1db48d39356949306d488843ef8616292451283ef125f28741f8c4cf2bdd0fbe0f9874f02720f9400a83e900464b9450481030f7647a4083c5ab01e6125a081c417027224bc2dc83e507ba005401191bd141a03d422c84c901d2169464688f102f64a444068893270e221425986b30d62138c2728c870206041c1f783f0991b28342d284590b72286464684e1298e5042974c3e51242323476552e587ca0f9c2ad9292a3d3283407484c90272005401180f514420f9400e8a09299a2864be388f119ee25c405c833d010a36ea8dec01507d2008c2d590ef26ee15540798f92a21f170c3a985ad263e3c6a525d51b0dfe493c50c4a498272008c00e83752e3e06d409b93e8948b07cc2cd93831453039c9724a118a82443a4f8c991010a28ba4d6c1f72c7925f61f29199274205ec0c186ff0a0a286247ec74f0e92299a28dc3b30a2e5ec4441430b945226b428d8a4b11fa0c2c98d8a4886170c2c4be88fd2b7228448de89f106e20f948cc890b10222914460920f19ee1bfc63d51bd945226b4185897d14220dc428d8a4b11fa1d7ca5885ad0b5229244858a4494530c2c4be855314220dc447e8a29149256e4b8d517783da28ce8f492f09453084428d8a4b11fa16fc2d687531e36146c52593a311f9146e47e830b12fa284451988010a3626b4adc92e88a3728a452488fd0b5a38844f88a33101a23fc185897d14220f941b887210aa61ce437f8cf70a3528ce47e8a29149216b450891bf146626b47108d4d13e138863ac94b0946744dc185897d142206741da94d094530c2c4be8a11146629147108917118228a2710ca33148a291e2cf87071c4128ce1f288fd19ee1bfc519830b12fa22a43908553254928ce185897d06e22842514c3710e422f6247ec8fd14960c2c4be8a11148e1cecb8c88c7135a46fc51492b913e128a66a68a1091fb) (ReplayFast.packedGroup 6 0x6644ef921d04ca466e1bb94929263545caea443f8e86495421f870709965dccb5089d8883b182c2fc871b0b8e1ef4512893114ae299c3d6910f03523edc20e822d12bd3c7e78f91b2a21f289452b8a6720e6265a78fc3e707ca113422585c72412182c2fc83e909d2348438d823d03b6074c1869637068d318694b9209149703fc525443f887e28aa525c95b1377133cbd149ab8e0e1daa4d4c15d089924de49b8a4b136a02944cf830b18c226ec4d589b713520f943a1910f24a926ae4d483ab25d643b43548cc5135603b42638ebe9353269c4d4928913761c8437f854b119e232c460919f0e7126a637f860b0bf226dc38d89d713761d0c92a4937949626d418580a5133e3c7c4db89630b32152c49b85cb119245d488691a7135226ac63089bb0e865562630c0a5251e267a4d4c59907ca0fa493989b10b5e125424b869301ba5e4c3b7493787ca0fa426784c7099624dc4d589a92aae1cec4cd88c906e6242c4d891f71bc25dc437f817b0d26318278fc9b51e3e131c65289aa9e3f258c4da95f1002a009c11c919b13522bac4d8819703060eac78f519b92c6232c460920f266a466a887c707249e26c2525c0a5133e443c4db83ab196e07ac3ac85ad0616329496b87bb135626a43c886931495443e4d383e5221e23c467b97c7067a1bfc4b183370aa60dc484191bd0f7226ea8dec721254a22a2887c9a7014a267c887919f86de466eb50899aa21f269c4d8907312c615744898cbb1375442e50684c9098a2512873c9ed07da27ba65bc5bf07d213a42d68cb6a1b703a44f750c78162444a704d5d12f66231a48cc88d123255626b7c6d71db204f48344c9791a21fd40a84745af5a382220ec541099e173c46888651192469c88688c7112613cc6b7876d0ed600f42b8856d0e8e1d1430f8c9723be578c259841d29c1430e0bd92c4a1771d0c4374ed789c21504ad24e298b364aa26ebc17b0dfe23f26a3c70714a1322e1f283e90b5e125a575c5570b620f949d749898ea2254a4bec3e512f625dc4c88985098a1c1c1f690c292d3261438389908f5b295c3838a66887f1c1c51740a5887e02943d6830a9273167c2a28749116b1c1c64348038b525a1a3d6c8b50f5a200c29385570b364f8c49c8997130a546c943897c9273233c46491750b364f8c2e3837122724d444d893b114ad200e1f281f3119e166c46388c911964f8c89b9175118208240bd880306e22bac89c89392f221c7439596e72d1a295a49cc3e5137626c4b4a85009007265c2e1872b276a5e440cc91a512c51eb61f283e703e624e42e1872b1312555c401855b2d0e1ee49da9791089a15ec2d487ad033201d41d78c8b12d2258c1b7913a99170dc47af90e71361200e49c872b03e6200a4c4c9390e5607cc05e88039312322c2ab8a512f5649bc40189b499170dc4bc89139136902f61f2801507ce00742ad92e5017924e61f2801507ce0074645855b25ca24e405e4c8b94be5d844c4493987ca0f9c2ad92d7089a322c03a83712ec24ce48738a57137616a489048b589d20f9c2af8cb9197e328c6a381f3116a3534491917503e649b41b789dd1272557c08389d0916b32fc6518d470b72297c96b81072f8e299c08e88b514ad351e2cd93e312be49c44f04cdb83324692665c55f01625b1466d4c8d845a06a492e4aeb87ca0f9c1b8935103064ce4408954500ea50f24bec4e907ce299c081899091fb169c8cc8817123a474228dc22d2ac9127e1f2871719ed10fe052830b087e146c24f48b58b3a116445a451b802a009c011801d15d6332c28d87bb11fa25f464595e52f8e28ec52195e107665db2645c9910b4e32324bec60b06fa181c3dd87650b7e0f940dc897d0b5633cc78d83ad0db608c47ce8fa108623e7a47ecaeb199623f42a88c8b2ec2599c6fa8231137523f6665851b0f76169422c88fd03e616e464682330aba10acbe385d90afa351c52b88b514cd351e22c85b91a9a248c8e6910b136132361f2899713220ecc39092fb23265a044c2451b999607cc2df837d0b72238c4908c8d0a9e4cdc2d68ca51e361d044be84590b4a322c4cb851b12c5322ebb08c8b14ad25f64be8a42999716fc1be87b9191a4cdc2d687531e35323649088e306fa32346658d47146e16ac1b885dd227226c26a3c1f32f5649bc51d89b70462558a665c60b0bf21c6c4c889850e0e0eb485d4c8d9242153c47181f30b72116426285a5191a264445a8984991b248464596671f6208c44d84c8b8b4a0fb427a4aebad7a041c57585a508b2041c0f985b91916257c3a783b31a9a5d8428d8923126a24dc441822f078e332a645c5a503e60f94aaf880d102646fc4468d4d2822322c478817b191a5f1c4cb4c8d86e202149b04aeb928e272c5214a4b88b213142d290f101da512a4bed76112f5041e1f2801507d2008c083449f887e0294185849f128a25f451889cb87660bf47c6497d893e25140f985b9002a008c3dc91bd144e03d422c85a52abe03a4a5f880d135225f498f8a2e92fb1d246448884893f07cc24f8a310f72238c4908977145649bcbd58a2f266e26a224fc3b3093e08ccbb08976893f48cc6fa8a2f25f628aa21fc0a5087e28b42a581f30b36233c9f188c7146244dc24f89a907624e4c10b836f01fe4fa44e5449f945a166c9f18a3107ca4c7c51793632a361bfc515924f2761)))) (q (q (ReplayFast.packedGroup 6 0x4d5c0f688cf118e232489b91a703a228143de83b5241a575c49897b30f5a329465182150cfa1d2c086810b0d6627e44f789ed03421c2458d93d683a3233c46588c107ca13a41f386010bf2170c3958cb913ae07442af81d713f227b486b89bf0cea0dbc33190871e7213c439b40bd814a27a41f9807d04220c2c49e80bd13f6133c10c8251076a1abc50296910ea6253a05ec93d13d2085c4b68371120a02f44f6421789d20f9c2ae81ed042e32e4502421782120ed410b88230f7624ac9e789fe87e702941f989fb13d201f4228842b12da24841b889f920e63d1c4ff83af076a4e3c502445180fa02941f989fb04220c2c011801d026e24f4228823502121574877893d002a008c07a90db1c8d0fce05289e900fa0844185849f012a4d5c46788c7226e232c43d88c9234e166c0f6854b125a0f7465189ed082e132c32e8379015e1ec41328a05056e0ed470487ad241a575c3a5874d12621acc32d94d113f204340858709087206841f9465d93da13a41f386010bf226fc33a836f2ee6198c502909303ba32e224fc07d0b8e084411d845180fa0844052830b0046007409b893d02123ba203ec72f08a2029432e896d00fa27ec34a849f13f2060c00a8027032e24dc1f28f211e7e08c408392d721cd1cbe052865d00fa27ec3dd86958cba0294228896d13fe1a544fc907313d11a56052865d126e114403e89fb0d2a28144b6855307ca33dc37f91bd014a1974228896d06e227a234ac96d07ca27a41b8931b13fe242c4fc88f119ee0cf419b87b92105197649b9209126e46cc32e84510479197649b81fd08a20f9465b91b3077e4a5c118865d11e233dc19e832b066e542a330c2dd263119761858107017a197400a801d0172009c0cb860b0bf21c6c4be8661156228dc51584c92455198638390730306442c7a1465d9322256c5298a3b145e27c4264841707da4012303c8f1066e33da228c93708a2480449b8451240601f449b84510c0e4ac452c460780fa24dc11686070ece1ef44a98a1d002a008c07982fd01ce3aaa303d28f08a324dc0d4807d0b8a02944fd855d276a1cac052855d045e281493389ff2f8e27e42ec91cb075e5db220ec36b1c4906fe8f8833f0a01038e26784c7128d02062a58183276501f649b854b014a0c2c1f283e7083a27a4303896d06e201f404080750b36173446580e30dfe06fc4fc855708a2141432d8bb4837f107405289e912da152c1b8859b0b9a232c90788c922ea48e40cc896d0b8e0f1c90e81eb1c51038e2a580a506e2166c2e688cb118217141f396e728821c740da8d43261227e2040c3710a960f942cd88cf267a232c0bd81831182483c4fc8dcb0aae5a34a20407d93da27a44b689450cb60dc426595d11196483c4609335137e0f940df8075086a01f4b73871d0e4228140da837507960ae4831908880fb166c265896d2ba22324886854b037e10d4bd089f91196483c4609335137e01d41f286ff00fa47c428385270a520dd44b3407d8e5e166c26595d1119244342a584352f4227e403e80810cc21974465920f234e2224463889306e224b41ee85b10b5e27fc4f7870124261164685848101c61a54062819b275125161b884cb2ba2232c90788c1266a26fc2a5873d0e42292450241bf89965744465920f118221ec46491a722ea0dc42a58dcb038651040c189f9037e16c42d789ff2f2a27ba303c607126d146e0d4851a8c0f1074052830b13d2181c502894506de26a24a2c41d014a0c2c4f48607140a233c46588c10352152c2e289450e721cdc38e93b50abe27b433189a9a1ae26fa4a2c41d014a0c2c4f48607140a233c46588c10352152c2e289a90e7a1c749da855913f21c1c4a249a98dfe1cbc46788cb11820f9492789f917b2251698f89fe8c0f233c46888650c0e0f6c17e908b1279181e46788c9234e1eb44fc8a4713fe231c449860700460dbc4df83c704ca0b0c65f8ca505de27b44f780ff1a1524c646788c9234e152c46588c10f5a27e452389ff221a1c8497191950e7205ec1b789bf243e27b41f68ca513dd1eb64d4850313fd10762a5830b251e107449887ad144228942cc894510ee28348d984c72c4208b446489431112563a4a2c931144207f42e3934915951eb6947841d0f5a251446788d110ca265c1b8963107a9251646788c9234e45d44988a6710ee5e5452147ad883a24c42a5830b0f5a155c4a2887719da164c8d99297045a03fc2e68cbf119223448d387f51352256c51d89df05fe4b3a4d4c3e52f8a22a24a2c3e507ce25148d989a9252d25162e389ba8f5b171c947841d12621ef418592090f5a25144ddc23d2365251618584cf002a008c43b80f501ce3b62498c5b11c411eb60fe85c7128a233c463889307861d1407f8d0b128e21dcb26441d883a52c43a08e210f5a2864a7e8a208f5b0c2c630830b29fa4a5c9048a770b6b03fc4dd443f8f5a495220ec9310b264a3c0fe85c706164ac42da846d083a467c294859303fa171c5258a53087e0f0c2af921c9497233c46491a703fa171c52383c3243a46d4525822aa33f0c2c0fe928f0b264ac42e385b508da107450c8a211e3f1d0ca7e49319262171c95885b49263164c94781fd06160fa4274846d1a423c7c20e919f143228844988a08a33f1c842e381fd0a9616e421f8a53145e233c270841709960f0c46388b32ee6) (q (ReplayFast.packedGroup 6 0x23474942439da63a5c7668e431d5a051412180c707be015c0b687d8935327fc5178e52824b0b84173812513fe58dc4d48a2b145a28245178e5306723b0a517c2c91d220ce47254a2d9b6a0b246df4a0985062822515ce7d05923a22504c02f13fe016450482c91d2a3a4474c814d290220d43ee808b03820cb480c4a0980b200bc4ff8ed31db60534a4088351d861f7404581c1065a32824d4c12513fe58dc16a82c7207237dc7fb903b205e052c016805929020a0c19c88351e4e1f744d4808b0866070480e8a110bd30aac89f4125944e17a4752906520020fcc7e99637067237fc797814900b200bc75283f31fa6289c190832d024a41022f4ca2714560fcc1678fc51fea407cb1b83391be23c94017814900b20c841969017024b28240b68287038217a40924a2b944e3a9c7468e7f059a191c7379637067236dc7268a2706420cec1968e9b1d5228240b686eb050e583c8a28308944f415474f82cf2035284680c8ca1058e409a504d019209127fe4ff82d105aa0b1c7e449ff93fe39dc1628e9693ff0b241698e6c93e30b4416a8cfc93df047460449ed8a86494a4f0c5790975277e460920f266927465fe83ed1829271e10b823a87330e6466049a9805a052404748a1920e10cc43688a12e9d2626520942692fb1c1cb6c48f5876a23d24bdc0332bcd25de26a8ff292d300b45c3430b8b460c2a4b3c5a72b51256e1089356929f027495e494b8a8e5e824a3c5552ead241e30f97528b2f165c50846238a8e241a233c46715910fde31183f6928b01147ed49378f6a4e22498c76707a524b606c96b6920b327c00a48e18d62540243bc37523391efe2d994b48d4716cc35147ad86ea1efa005c3df00151da62d792aa8e9715146bd472f86ea1da2394c5a327d51aee1ba87288d2b014ca39467d8b46532a32ec59d27b5058e39681628c0f16a4b4c460189aa5c4a2e8c0e90b4645d48d3955f040a15c4255c17b22f1127e0f694e688a309cc1b3443f808252a2203c7612a750fce16b82cb20410fbe026841309225624a6b43dd85a60b5472c43c18b5e101a14acf3320dd0a267e782d51ce909fe14a827f1f960a041448fd0852b0f047aa828d052a3ffa1e0cfbb1f720a6c7df427f84f209fc823430b8992563a10cd0dd05ed038e5ba870716f502f65b180a58e0e2d7a03ec59b1771008e36981a9079a04d4bb7822b0a6e4f2a00ec37b05610056185807d014a02f400e85c7119e231c00a8a21077a4a3c3de8a67076a575cbd984a9217d00560718515061601f405e81ed003a233c4639137004623248ba859b0b8e029400a85f9251e1ef410c8ac3041603741bb96a113c209641b78fdc84334a3c46788c9234e152c51287432b4a283443b8a190e0e4fb2071c01d00fa0c2c05280bd0432541c0bd85c7042207b446788c7226e536c071823b0046332c46491750b36082c06e8ac32e4603fc449928f1462132c1e086af1a9e34f408e856d191610fa1e0d6d113c20cde17c934c86570decbbc42198b8e08440f688cf118e44dca6d80e304765c8c07f8023119646fc464859b0a9616e430085f9257e1ef451287210e86506c35784ab19465b444408a090cea271c3318da481c702541e98942804708449ab809507a625c4b1e8942803b01f405e81ed014a00740118219144226440ce837101c647ac52940e39322154c1f288f119ee181c0bd833d0dfe0cacb859659075e038c533421980fa02f400e802307ca08644b8833711e233dc303817b067a0cfc03e85a703da0294b5089c706e6410c95a9360866f25c435d8a18843301f405e801d0046029410c8c67221e5b7c6b0837112d1086603e85a7017a007401181ed014a0f944788cf702f60cf437f8337065608246b088111182483c63d89970782038e8ec96c8804708444a48a1c803b01f405e80a507ca007450e8a59257e297c6b086ff249e038a00ec30b00fa02f405282110c16008c2fc801d2f8e1c6c21581370432288450c89430e0e042478984c9020e283210cc42b2f8e08644a5895b0e0e358495f895e843310acbe3855d0432169ca5f83dd146e1c1c65d8d6102390f7621581068433041c0848015004603d451d84c901d23902085c6ff0e0e493c55840e39a8e296205ec10b017a01f418583dd194a038c4c48a3881c708640f6854b0b36038c9ea43dd994a28340f683ef19462bacaa683dd14390fbe1f784c7098a28b21f7c0ed03da08441f28095143a282411c854b1bba238450c817b07dd0f76bdf9620821702f418587bb194a4b5c6628a0d141203b426292e8817b01f410880bd0f76042c10b421981ce33ba10bc5ad25b65ef40e8c55d0469042e185807d014a02f42d687bb196e07ac96b8ca52e5e248408581d1076a085c4bb83710431085e217821712f508665158f4712ed085e1f284c5085e43141f6898483a30474518899714ae06741b88ccc821702f463380a4817b01f40f6807d014a02f408581d1076a0eac10882170476536210bc0a500fa02f408581d10a96329410880950472328c656859b0ba223248ba90f1144e5a84bb989d083a3152cb0188c922ea4794652811c8217297c1da83bd194a28e41d58cc501da3aea05ed289014b0fcc03e8211014a0c2c4f480bd012a042c2df842b0ba625b478d874103a21ee450241d18e425e5a085c09513d224b410883dd13f6) (ReplayFast.packedGroup 6 0x34aa153cd0700b200b468f81470532070404587d71a3e0a64693804319ba0c846178d228513010c66e836b1a4e14b42978c8505460c841b242878f8e520213dc15d2c85098e324827a84830df463a4043808634946938241066234e2120cd1f0086349416882d318ee34cc120829104f20a3c6988d0718aa0924327826304f60d4417a42418482189469380431a4a08fc412882922a220c41448767063a0cbc691828719550a2627384131a560c741978d2319561bac278870a850f4e7c63a427b89d613a431494e48483139c01f80371a56104c63b4043997a347c14682411a0e139c143827b00ca010c020815f195600ec16980f91a6611b42098d2d1a56189c11f882b10e20fd4216843101760a9c698427b850e347c1468c550062139c1698d33082634ac6968627086608fc41588710fba0fd412e846d1926056c07c425d80ae050404742438e6234e2120c243104a1f1c167827b228e0974323805d1a6a0bb4649404389ce13b402182408487090c2738288859f096c1b5852d0a5e0d9a144c6270c4234ac6998413050f31dc1688d1e84875ce401580310076315465582431979098e02084e909da03246ed424389ce13b4120c1d3032d0496290852281870fd41d084d880bf1b6c36c81250186017c752906b20ca3c04062813f0952090482f824304c639cc7e983f3071644f424d87850759098eb1b913f1bfe09dc151805707be4002121c0c52b9237fc02b81110fca19441218fd3227e19cc8a5424387e60b6c800827d03e9090636c86db024a030c02f8f0120ca41ac2548ea5027e03141d783eb007211e4aa782412c6e39cc7e983f30c4e0b6c1c59001227a017425f811118021f943f4865110da22940fa83f909b609ec8e242419d4a419423c8f0120d612a409f81651bfe2b04219911d1571017e06186d90db6049402f90671dfe3a8c16782d720a2407c7e7838b05b644f4b1b8339000a3ff425f824102ca3cb401680590276553c82e847d1582090c13b82ab03ea25a48254243865a2a44143904a80bf030c36c86db024a017c71c82cf05ae3bec77a8eeb07160b6c89e96371de205946e2814904823bf4aa78359050e0cb477c42418c5e090a02fc0c30db21b6c09283af00be3a9c16782d720ae408c7ea838b227a18bcb1b833902ca3804798824120c2090e89f80530ce628242084241827e11ec1f5808d0c3e137caa781c123862ab202fc26300be39fc16d8e8d059a39bc3179637054644fc12c8db71d4200ac0b7c1431141017e25486790cb60ebc16782d708f6031409f805f0fca1f8c3f482411186107c45288591246249426d84d90fce1adc2f3887b0b6e17842f585ed0c8a190c34e85990e86090c440888300b605bc3e28039005a10f2121cd0905b6347202fc13f018a11ec25481110226015c02f805b04860a2447788a309b61f9cb019787118d0a262de847b0cf21adc2f385e10c860a243f3889d113e117c461869d0b4e07b49e6874327a51f9e26d854909b10a262de851f10ea208c494942884873384b1b8c56848319e43f187e91186216435b85e70bc2190c9e6869c81871b6436d812504860b6c12080c305a61f9c1448e331cf239ac131c6790952017432386b704c623aa3f3c6d92c6e1f9c72080051daa3a1c75f828300b252040a08339106a39443ee802f011607041968eb28fcf58dc36d86d90fce38f471a8daf1c8a0ce41c5828300b252040a68e2f227a20bc41a802f10d61f74483808f1c7e10b450847e7ac6e059436d86d9028a1f9c7458ec51b820ce41c582831caa44f44d4867305563adc0e0808d1d9e28468a48a09a29616bc24d49a98db244fcaa78ecf08ee2a423f3c1452c6e18bc33c87e704ee44fc12c802b13520a0c1408dbb065a36e24d4cdb31d0a228623b88a08fcf12a4b1b81650db217c46d98e8306720e2c724913d097e2a4c33982ab15763a0421981c11d0a29d43edd149035a1e8a2f8c64703ea17c435b40c39da63b6c7448e43028a12a402e86470fb658dc6df9481106a20dc3f3885902221adc061867705860e2c76147db8c8e01747398e77071609e40fa8835106e1f9c42c81110d6e030c33b82c28483090c16d86d90db6049416882d504823f047778fed1fe2017432380c5027e12a408882630fc9090616d86db0db218bcb1b8241009e0ce412c90a9201a384c8598f0b04ee051402c89a903e90906b1b862f05b61b6c36c824104b209dc1558a09005a051c50880570fb63d048659013211a07d44b4c1c112d128467838ef31dc23c5c0e08059290225a632b808a8fb7051c01680570fb6425480a8f4521660704190808b20f230bc3eb47db80ae03140a384a902221f9432887db290225a479181c1200d28263c48e2b1bda37240a280c50fb3017425483df8fb207d2120d63702ca0b6c36d86d900a6553c12087891c5638747098dc9028a11e41c584a9158244f425f424184820a641419007065a4032120c053005628247888f41215243048659013018a01740fa832107be0904417907702da1152504c14706b243248088f0f290201644d4c0c509521f6641a87e702210d662198479152219cc55c42438db21b6c09282f313fe18bcb1b82a302ca44fc12c954f0056013c1a883591422090c16a82c7203a40e46fb8ef708f2051414c8a90848728b414c89a90382090c1648e371d2a))) (q (q (ReplayFast.packedGroup 6 0x1e4247ccafd160227b457d46fd819a23e237cc759062a1c3c37c86fc8c931b8c32486e6897b0f9c25e801484bf453412f4a318d9a00544274a2f83da06747ae8206804300846314a2d8e9e2212515d0591d8e0b1c8184a27858e3b22508cd411a520b1c6414a09944e282450882c71d8528468178a0985aa0b2474849ff803e004407d49f189ce5e224ead1072b5926a60668c4c92d31f1cb0848f9808203ea1eec8f907ba3d3c1688e6491f33d244ea8e5c859b27fc16648ef826a0052283c5b10a0d23ae0d681e50a4e0d8a385c3b70fa5195615d933a85af05dc10142cd8e160b3416b94ac859b39bc1668e8c84ff1954325827e91b3007c00880f2918741b416b8eaa9147159440648a18b3654f4105489f809a5d5244ec14d0282560a438ce7b05a60b4476e486380ea56da429d711233120c60f98852905706ac9954829861a09c41af47fb8eb20eac38647f7a2960d1a3f3c0e7260d1f8e2cd94e722d65e8c0f587e28e8f232c46088c9221a152497184350e6919ee3a3867b0edd1f8e07f93aa8f8b325ca7947858b4e5b82385c9ff1fa640841658ea48a1b0f5c42d8863237e47bc28643d187a2539a34ec37b06891a2e1bd977e8ccf07dc1d8951e8caf06d41e3948c8c8f169c9e4464599ee48448af4643a20e367a315c62b028a05346e1462b9ba2050c77145ed8116195cb0845db8b66126a291c56f0ae2461424144d98e3247e2261c1f30b4e5bbc9d0437f86fe3e0223cc24904960bc21b0c3612741117e1368366883f19541b444118c5a18ac8f843f9845e176a1fbc16d006a1fecba043f384723e921efc1a9045e08920d9c63503650e8642e83d6854f0f1cbb3428987865232131c74f07660f548d68a9510c5090e1bb81e4848314b42979624806f0a2401b824304c60b1c02182d113e20fe46538cff054e107c1208cf10cd20e82120c41f0c9e336427395d9189e051ca408059105e20d442187dd011e022c21681c12eaa339c1ef800f06623394b2982411a050e8620f80dd07d610442c2852b0aee148436d86670bae12ec67a8497175a2ea42658b9e854f0b1c021828913e21a1c13182d1194e090c12584eb09d214ac29682a7074218441f9865887430b4414482c70086098c12189f1054e0e846788ca709ce18c468184f10d4e03b45d543f3874233c467f86870496161427584e909ce14ac16e84c3191e09cc30886311a0613c45d984a919e90e86343824b09d613a4295852d0c665b0a153d5f905130a9c144824304c60b1c02185890b0e139c295852d0a420fcc2f5913f1966361c31a84db1afe096432c800f008a594c62f972705b610d41d18ba309e20e821f9c2a70bd60954153828904c60b1c02184eb09ce14ac29684db0cb20a7c1f9871b0ef636521f9c2a70512361c6ae87311b250a9e1448263058e010c06e852b0a5a0cec19682d5054e136cac883f2854f0a9c6d143f3a27e16142bb86870c6a0964007965307560fca153cda90e6235b2144c24305120a9c190833b065a58dc16a85210a5e079406e84df09ce32d46358d9d1ab236a46b6803509e20704ba18af10fee0a8c6178d16854f17ac144c62f04860b1c021824b01ba161427584e90aee1a1c26d96370cd253bc89f8259092e003c35696530756317c6bf8d83086611e45cf424384860a0416a828913e2362c1968d6c8513090c1418279050209dc163804309ce0a2401b8ca7054e339c62783f9063a0cc46728d032bb218a434380dd0b0a15dc678841111b21d9c1f9c4970d590a26ade828884870fdc13b8ca907e6093c89f8d130486345419091531a190fce1f983f7858e010c26c83f70c9e27c420fc24b09d613a420f441188f233d21fbc52309b2117c13182c7008617b416889f105f60b7467f8cf9191e0a6c67383df06623394681816d2e82211c43888a307ee33c4319841087ef198c1fb441189ce011c20888f9085a11b4ba78cf48bdb17b4148828f18d117b6627829d19f1148e1fc84d9858e010c26c84db05b6148c2f5c2d51b15148e296852f19d1137e2c284e70aee126ca3a44db849613ac27486870c6a184226cc64f09b20a6414e8d69065a361a26cc64f09b231a414d828889b317cc13b8d1088bf0b1c021845f04ee13646258299195e0cb465944d9849613a4276804500ca00a4b9d863505aa32d220fc68725e5098e20f826308bf0b446534263858e010c1728262854f09e4153443d850a4dfa131c41f058e010c13182df07e70b4466c4263883e0b1c02183f3049610f41688cf904c627c221ec3f9063a0cc421e82d1191d10f61688ce508be340a20fc41f065a0cd418f82c70086092c345843d05ca0b7c6aa8d931966361c64d845f1a25107e163804304961a2c21e841f195e35a46ae832106760b9416f8d531ae23264687845f82da0a149bf91452e8110f627584e90c9218bc308441f86d60b1c1f9804287f30b4467543f38a5a14bc16f82e306cd0f7e190831d19cd00de01b8035194d0e8619483211b250b3e1108238854f0a1467c428998b60cb462f42439a26346419d8cd88087010c66e82432c6e010c66e8d27067634e4698832d0e623492121c04319ba349c121832d1a49090e1448d3100863374693833b04850a2662a804319ba349c1b5833919560704290852f03ca347c14c84e7051231dc15382a315e20cec69c84f1227e) (ReplayFast.packedGroup 6 0x166c617826327c6233c1b78b79118e232433383b111da44dc8ba916b26b2082c55880ff01ba02bc0b2466796864c9c5df42638cce098c5bc4c2f96be4c9c60b4c038b3626b646788c922ea2f723dfc7bf0e76234443288c9234e45d44639137007607cc2cd85c70b6a300c94596fb27621d041058239135a47845bb8f97299126b65af809527de2ac407f89ad2956302a601c03b0b6a1efc39d88c9234e45d40f9859b0b8e300c60f83c7036a59342be858d185e27d410580dd186230b4b748c4698631cec464917503e6166c10580dd13ea469c2da96e9182930be2e38c03183e0f1cb26858d0afa1cec464917503e6166c354820b01ba126a616c8c7237e1d3c1d9879d0e3a53e260fcb792ec22d7a601c73b118e44dc99391e1182d1efe01d8b0f0b8e1efc395928b2df60f24597954d27621d04b7e8aa315bd2f760f994e6945328a4b8b4ac3a34e0fda4fcc0ff11d127d63a78749188d1efe2cd8b0f27c62cc201dc7bf007627d486b8b89066e2f324fac03b0f7e16d40d689f913ea166c5f68bcd15862d449918ab117ba173c46488d122ea21943f14bdd89ae133c5ee8bd495872f342cd81ed15860ed45f586a9119e231c46497b32bae45d435780ff08ba2f9425486e10dc63e1410580dd05aa017c85e4bdda1e62f923dfc03b0f7e16d45ee95df002a4a5c1de81ad0b8e4a3c1bb830d25624c643de977526d2058c1758727175a1b8a5eecb5f17735a8419b8b4289fb2ecc5da427584ca13f48c380af062e09d491196c4976b0ef44e4830d25092ece077846504020464aa94ba986f6094c5d44bad8d425d625d4c0a905612e8e2b794e68f7f00ec2da81ad077a2ea4b5092bf06ee5dd43df833717451efeb5087bf066e27625d4c59b0b8e233c46388c9237e469c5d48c15251e1ef460b8baba8361d0c357876f0d261b8a5d4ca19142a06b43dfc759077a0c341d58163073e0afc3df4ba3977a2b0c5df4b198d5216cc3ea8f6f0929094611d8fa48077171c2da859b04a200ec5e68371119e23244689175234e21943128b1917d60f6c8e183af2c9a4ec40f58bed04160b54ad44b198c4a233c46491750b36171c1e3964d03d616343dbd1f50fa918965e688cf118e44dc2e3823916a25c640ce81ed126202545f68beb15621d4ca6d8b18807709442e387b72572171c11c928f0e762dbc18688d110ca171c3de8f89077a3ea4a6483cf1f323e94196832f06623d4c7908fb70c4a00ec4229151104a0be411f47b78b8e4ae412885c70b6a08e43db4b6f8e76232c9078b5f033a02545588d912d451ede2d9859b0d524a24a4386ff0e762324465917511822dbc3db81ed012a539c55847b78f6e2de25b7c73b119623042a68c1725de53b2590d6a1168509462e38b0104a22cbc95c8b0f0b8e08e44988ade84a3171c95c8b0f0b8e08e456f8a3716625b2435786d3012a09445584a37877a0ed41d58f9a923f03bc98947b78e425b9a3d8c0e70409094656f8251164d16d660185b517ba1edc61a87b11862166c9f148f589ae29122dacc0311ea2dbc3db8c35256216d23dbc7b716de2eb460147b78f6230c460183cb0f6e2c840d483772e3e146c5d5927115611ede0dc93b10f631ec43dc87b680ff4ea403f819f1b951ede60187b7123e30ca3d8ca3716de1ec45588a35846217742be85df0a5243a23d8ca3716de28d41178c0316422e8c3d88c34946b557460f8139146a2c840428dd92f1a039c7344a35946e28d45b74a379752300a3dbc7b7186a28dc60147b78ea61edc60188f518ca2dba47acba918622eb461a859b11ea4c9c5ee83b52d424c045d54bad975230c4395928b18665c5cb7d926107921d045518bdc97532ea4b5e8c348b6b16d46194ba9a3562ea251bcbad156228dc5d98b20946f08cc51b4bb3975a2ac48d58a3f16dd2eb65d98b6f05fa2eb25d9ca3516425d849588bdc975b49ac5d4cb210b6a30cc2ae8c20946f157451b9267186528de51a893116dd28d6601932918664c5c48fc5b518690fde54293a123320fdcaa145b5923e2f741d996e5146a28dc5908ab116de16d42158c30923f247c2da8c30923f247c5908ba316de247c5908ba92dbd247e2da8c3124022dbc48f893104662ac417f92ac8b6b16d45618b6e8b6b0f1c0da8a3717ba4824aef9417156216d46164a37878e0eccb728a351642146c5584a35946a2b2c6184a35adca2c84a86874f146e28d41538b6f1f1e145c52e82ff22ea0c0c5d594090e3a234c09e954297530db49564ba3974628fc5584ba397465d845ee4ba385fa0f1c0da941701fe0dc41ed88612d421fc45d5808301ce053a5cfd41b06e24b24495491992320c2a5c3d6d728d643fa1aec2fd29910d6e91f8c2684270d6c1ae82129637452c0df4aeb8cc6321a0f0c55d045e06a40f04ac98b564a32560c4d12ba12aee25e856702d12ae6366958c952b3fa482c82d11d8d294e5298fe0952317dc72d4a77850a289a53ac00d002e03ea52cc0590c8255d2513d14d26fd209e29285270cb112f61f484bc8fd315e42be80da8fcb416c51390328d6f4ccc3c845e394620bc22f0c7e50fd2209c42c823f0bc2178c35b4a53a0560b148284a4b9e9a3d8c1628f72948f40ccb3e905a94870f9c1f484bb002929061558c849477410c75782d521011f0618987c094730f9c1f49459002927b606691690d1a)) (q (ReplayFast.packedGroup 6 0x5b7cb58836f12462bc48ba884d234e5a841fb8b0080ff01f403b807b00fe1eecbde8529037607bc5f6807d14aa295c3dd85ad095d07be1b88c7a837701f43dd97bd0a52149c96b85ad00f606ec1de953903de0be4b5089d9095d07be1d5905a83775d845a8892f085e2f5203fc07b06e201dc63d807916f2311c5f681ed033a169cb50954b177d01e603d807706e21c8403f807b00ee31ec03c82f929ba2c8203fc72124d62ddca6485a7173e217442f86af234e2304ad493f7290501e6a6e8b5080ef01ec03e807700f22cc403f92b1160101fe99b89cb156101e603d837100fa01dc99b8ab125ae356c03c82fd07b6217c460920f00fe1bfca76944106b501fe3dd920a80f301ec03e8077266e2ac496b807917da309c042835d01ce0bf442e886122ea1fc444c81570b6a1334b1d8c3e80f301ec1b8807d00ee4cdc55892d72ec22f5404280e705fa0f6c43087f102ae053c26984cd01fe16d422e8be480ef01f403f8f35156201dc59895df252e2c9c07f8b2f00f625fc4c180792d422bc203cc2fd01ce169c1b794c510b6217443091bf22ea469c3f8941b29ce0814ad488a9029e1acc35881ef03e21a64380802f00f24ea203bc07b06e201f403f8f35156201dc94b80ff01ce0bf41ed88610fe2053c04196a1177901de1b88f3515624a5c07f8077298a039c17e88610fe2053c0418c8280ef0dc42a991bd0e0a1c842dd85a7298a039c17e885d10be21845cf917511821fc410582052906054c0a7856b0c7e06ec042808300ee220425383e080ff01ec03f8b3118d22cba03fc07b00fe2facbb08c4680ff01ec1b8807d147e2ac403f8bed0b4e53149818bdc80ff28fc558976113e627dc1b88553237a1c1438087210b4e531407382fd10ba217c5cf9175234e2304907820b040a56a4a4181ef03e2060434b863f00fd12be3ac9571061a0eac0b186b6860b1334605407b80fa5af460b807b161e28fc55883052bbe4a5c60580ff095e4ac460a44afa5de154c50b8a130b4e1d0cb508b9701ce020c17d814f0fd61fb43f791bf22ea469c907941b29ce08143b681cb0d621acc0f781f103021c04382819f27510c165878bcd060a1eec1e381b5161e12bc1b58373172e09941b385272f7912be51f8ab101ce4b5c5fc87bb095e16d407c84d31db112be51f8ab1161e4b5c5fc80850f7658ec60584cd2122389c1ba80be860b07cc51f8ab1078e30542d3830506d60dcc5cb8265230e0c0c257880d29cd12be3a7884b237e0e2432a941a860b28fc5588c150b4e1d3c390855317ba20344088817237e230448e941b0e7a4fe43b7407b982e2c3c5af952d179a0674390807b182a4b5ca7a8bf880f72c3c5af952d179a4bbc0ce81ed0e42154c50b8a130b4e1d0c18696a1172e4e748b885b517f24de411a922118160c1447f8801101a2444a76873d25e2072c105876f0e021c1432f818102fa01ec070869727510c162a987430b4e06740f687210b7644dc8df93ef283612bc25684a90d621acc45b84e309ca355c6c08d65060a0cc44248da10e0a12e203ec5c900fa144c31288cf119245d401d83c72c9a07ac8784967a83654bc4b34625965a4ae463b45c980fa304c2cd95ab119245d401d81b5078e48740fe88991799144e9d8807d8472144c03e85c90c4a28dc5dc8b74946f24c404a8ab116de2cbc51b8b3096df06745b7803b0b361354a71971919052dbe8d58c4480fb172403e8c1f15bd01f604a807d15611896580862517d101f603e9667165917265878c13185e2dbc5e6451398b6172436582392d924a2c6358adf16ea144c01d4c6b98ca2cbcb338bea98b717245588b0f18262d7c01d8c5b21a117266358239012a2b7c5ba803b251e144e5ba873b11a2219446491a722ea231c2cd85b706e22d44497953707b64a2cb7d8b770e821dbc23d8475110a14542898cc30b9245641ba829d168532661bb8d1a992f07b41d883e2992709941bc80af056d323e15e8bb4991748dc2da4c83ad422efa63dd139183d31de5f49761188931aebcf8b5e98d32c041d98d4d12462b0e8ba884d1585319610882351261318ebbb88e698c31c9c1b14c5ba69e232262bc5b518ab03a4ad14c4fa2323d843084c4b9d56391c0a28ed8986b07b49ce4c3383da571a616c89f097527d62698788925f07b40f98b5091db049c89e82f48c0303a4300489f8b1616341d14853a34e45d4bca47bf925e1cea28dd5c10aca248c4068911109a0fda286c6e7092a227c24d43f182f6214a131c30f291500ee3df8263035200ec1be85b5185a0eb41f883cb0e5654e4b7d963b0d96163c3ad801523d258bc1bb8d9b0cae0d9c1398bad23fe095c6b343f1985a23b40d489f52c760f1c28d8ab10a1a0fc2616c8ed0b364c7cb1d83c70a362ac49f183f187e230fa286c1f30b360eccbc28c2d0416173c267814b0a1a30f2114d3e1291608a2618c0e72e5123b650c8a15264658ec55883f11815098e3df803b0b6a098c1be81ad25160eb41bb88ed18620cdc86b8b42986307cc2cd8c3123da082c0bd80dd0c6e5bec37bc57b0b16125a31bc3770d2a0d2c31b86f691db07cc2cd8c150e924d8c46786ff119245d48d38bdd041608243b78ab101ba05ec34990c70696452424c407d83e6166c1d888ed07ae30c4105814b027a01f2618c80d22ea44dc464916e8ccf0b940b2426383e6) (ReplayFast.packedGroup 6 0x16a42aa803506e2154c4cb823508061d0c8de97630dfe0ebc67b915f07ca05ec0c68195080e33fcac285f9082259a437086af2836248c4928cd9241e0374ab381c28bf328c490c8cb6880700d411a83bd19fe100c2fc860b1462290a201d6a106e233744f78d0303da06743c2817b22be06740f6878502f623c466e83bd19fe16a42aa87190e22213c201945b28ee059407f93ef10a6206a201c8f1077a33fc18685a90b7e139c8b0840311ce06c465f95852431340e63d8b4899bb0ef467f830d0aaa0f0467a8cc59766324648781632232496c348d119109e1a42564c69b19b909b6186837506be09b413588e712a1265e1e18ab9002a340a4b1c1fd0b5215542df84e7061a06d41df8cff083e24ce3b0925a806b24cc01a899719ce2b744b196a118f62b524cbc9ef2d3e5a84648496183da169c1ea913b10ba217c287851d22ea23045648738806b24cc11a803519ce25844b1c36f2d422b524b0cce7061a258c4b08cf50aaa0f042d385a90b7e139c5d996a1121e2b5417c83db10ba45d48d388a90dfe2e94662403592665a7c01a4935ad422bda01acae5061a07b41be85a709de5a8457b82f907b621748ba820b041200d40bd8f6d22be40fc198903c926708c4691899712660dac1e18ab92eea005466149339a4a24d44994d258e8633a24cbc5a70b5215542df84e713de29f44cb80e90ba221746938d2509b205ec102869b2d05349ea628a7c9a4708c40838d231a4e0dac1e197751985349e3a18231020e33a4499c933198533a6a6280e719d1348e118810719ea15542d485bf09ce29f46918d25932a07f41b5830d036a0efc9b48727083d348e2d394c501ce217466c91751a3f15c4a734d1da06e2cda68dcb0707622b9268cc55303da59641da86ff2c52478a68bc5370e4e508a090c5c10b1e07f409082349a2b12a42f8441f997e1cb420f4d138f722482687c6cb079a11e2121c1ad04853436b6d83b10742130c89b813d26b133c66788d4c9a17491c5b64c83adc60ec46414d0991825514b5987369a0f245c40896ba9a0733fc6614b3fad422cfa67fd77519da3e0a67ec719080233da67cd3d119410c96191832522bd33d638c970299e346fcb6d4cef846637d2676c32f19d90f060ca83c099db0cc48af4cad898613246564ce999b22172661d297025e04a40fe83c7036a16a427385bf061a572c388871919852ae609a8ab899cf169c0f683b51ac21d0c37f915f02f63812672c3030e3a1f0a670d175234e0824b59876a99bb169c076968321e12b2637f962904110e861d896e3074104862d484e708c22b2409081ff123e556c4734cd98b4e45d48d3978b22f132d626c86108f6f115c3db47e9832615644e481ad26aa0ddc27e8bb503ca32d48639477057a057c3f44ccd878e048c9cc93912c650fa62fc860b07d11ece8ff87b299971d9c1d64cc5880e0ef4661c163197d06de0db826b06c933061de9775197920c62d38830997f44647b48610997b101c1de9493105209cc4738c4e997752ec4738ac8989f0c34a4983bd0492313a65ccab11ed600ea65bca311ec932d60ae958503220792658c69b01da4e74aac856f2d550ace1598a3105d253a2657c191078132b637f971c99575a6c1024ca9a2ea469c8bd955e994307f41e18ca0994f59c48818f6b194623240bd857107d6469cb46876c994703a4869967099435554a464951a23225425d2c57d03d62e9264fc385109a320a64dc053089d324663d8af6990721741ea4c7b85f2214cabc4c7788021412635cde11bae47da634c24904960bba382c5a10e09316e35493770b56315e230850c96630fac5984c1f8aba307a61fd0c3029d079e2ae81a9045e0ddc1e394531b5a5dd409a801503cd30be5d6943b11ce309e2d58bad287600a405d82bd08ca0ea4bb58494983f4c842ec4be5802a5612153c377054d2f565b7891097731b349dd4b9f861a0ef4b798bb496df16e4a4f4b3188ae125245bc8b706852cbe1d594d8965b09cc2f14b278d521f54324858b08c65b049614b019eae5b12578c0ff03324f9a56fc0e90c850fa651883e92a1e005252ed08b15a1190e3218204946f1bfcabb4a1781ba1262509c2f9178527de99c80832b9d27ce0f683b5186127660d48985878e0d8c1b3830f04e210224c1c3b52f4d260624c849b07fa50b24bfcf1d248d22de97383408ee716843b993c50c45220609a9782909308f47d24807947e2dfa400c1eb0fdf0f1cb2647158492091c158436d83da5a845e2836d04111c168c08d9e8e03551c27b436d90220db491d46e79e6a2dfa35ec1fd0786487235bc6730dcd1a66364911c8d1744dcaed46558a4e14ec19546258e2a1aac96045c99f2e54da2b5c417098a201a289d31d070d139684d83cf2105138e0c7868a897316ac9b744af8b4248e48c5894a885f1cac1e58c9087c30a8c1efc3cd05ed0d6eb958afc842f09340098025048e065c1a341ef8da6005435e407f8afa088a03ec3f90afa0f7a03dc3ab2ae25b0499990ec80f34a5425d407780fa5af403b807b00fa01fc03c8adf18ca2cbc0ddc7bb042d01e603b807f046a01f403c8ab10f76558c62b407980fe01dc03d807916f23194623407f80ee01ec03e807f1302261456f8b3103762cbc2d687bb2f7a149c29484af16622b7c1da8b010e9e49b452e836b06de0c0c65841bb876a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x517c8ba910d241e4c1438482051296070c21a800a85ff16842a2870720e60c345df885d12021fb40738bed05fe24d25f6c3db06d60dbc94a836315ee1c7439a8153029e10dc03a956d163d2efe8ba91a71a3e1db252bcae520e62dfa52ac03500ee295c55891c7085629544db8b7894af5af452b81ed006a311c2d38bbf17da0ec46184bbf8b4e5a845df836f2f75295eb5e803500ee295452b82a716f10fe687e8b4880ff01fc1fc4c2b81da0472612cc6715a5191e3238b06983f53c45f3c1a9078e08a25dbd46311e12ebe2aa9614950b10942044035ac4600d46fa49b989923fe23d7ca430f5d26de1f39322932f03bc8a14991845a307a37cc3ab0df105be019816e92db056ca5444f58b4213d21f4c4c922450f9e1f383e892c31d84a3f443f82b210fa4a5c5a11295241e019890692bb156465748e18e2a5bd2086c10d11c1255e2bb93b68b47168cb41493b879246da386cf830e192496216965c8e2714d4389487394863a3a27ac54709e9145e1db8516909f092cbaf48218b4e127a377ca7b126229a21f2d54110e60504bd243a197e644e45bf435da54e0cc493c40358b5200d4be38cef045e0e8439086ef254e1bfc38c871106ba255c54481ed076a0f945538a4d0e9e234c28b836f01fe213454c884f070e0994410435d806a064c47885a9254e1c6437783a10aaa24941f2835d06de090c87d893b1a5e103c17e83b503da3e3463780ff021211745f3493b83da1c845c6856528c2234c4068bb701fe557c22e8bae86bb24941ae83a0924b00d437783a1045e0f944e58b548ddf0e843908035045e33bc2d485a70e86339c67886ef15024a9c37f919311520ebc48b88c119d20dbc59c8d2f10ee153c5a646ef8b4e0e8439080352f8e16a495386ff23260ebc2e8c5a9254e1c4438c81930aaa16fc27381ad06ee0c3467f82432632107c87d806511cd0e8601a822f19de5f1c68985a90aaa0e845318ad316fe07b495381930dfe1c6438888f107ca2fcc1d8884f048643ec526836f178a34bc9df86ef01fe042491b8c40874300d41178cef1a2616a41f292a70dfe17445548a8b03e61d24b6d83b109860e8448cc84b058e0e1a2e8cd13006a5f1c677822f07ca064c2d492a70dfe1c6438885d106de169c2aa891903da34345c7824305fa280c42783ad01ce30c474f83af087e4e6248cc5a9254e1bfc414cb570c17039c26145d18c1620a46418a03109e174442e885f234e23043b593f70e6d20a65ab874919d1182e5548c8315150f9601a97c7056716a42aa81ad254e064c1bb87190e22090c87d8263861a0ef44148163189e33fc4734035806a098c1f2860b12420acc1b88d192ec22d52159c721160a2b8c0f9874f24da0ecc9c085172a66234c1b5836f0332213418180ff15ea0e1c3e1918704ca0aec159460b87ca1c84131803504621e14bb08aa705fa182a3c2cb05139629ea1f2c263006a344c59b8bf307ca599c5bf43e5806a344c1188ad304c62fcc0f98b3706e20bf41ed885d10be45d41f2955f13dd0f965698371241e0f945e28375075a0bf4821473f9bc20cf48fb43e58b52155427f92812a45098e01a826306e20f943908d19132e08d44db96a119ba2d1c5b880ed05f20f6c42e885f22ea2304612460b86e20f6c42e885f22ea382a1f2c26306e200d46898a6707ca08d45bf81ed2d4233745e2934713dd0f9601a8d1304622b4c53382630b52155494b89630e32136467a8cf7032a27bcad0840101d230aca22808509a636f2131c0351a262cdc1318ae306ba0dbc8ea435d876a1c84a60817107aa05ec42f873f22bd098e01a8991131a330a01acd130b4e00d413183710aa60d7411a83e50e86339cbb091bd2ec6267c4ce86ff075e33dc8af83eb031a0654ac2860b19622d3a305c99d133e16a42aa8cf523ee2d3427f8b3906ea4e648c38311109d0f961b883e503e61d24b3396e31a0e217468483d50cb60ebc48c89b90b52155467a8c6b16da13fc5a4837504ca0adc8c3815d0622182a1f2c3710b5215545018b5703da06744b0878502f623c48af84d90e2228c41f28ac913dd0f961d78a05140616a42aa83c107f62f6c27f840b06ea4e648c3830f2b090d762a983710b4e1554118835d0e865d848de97630dfe0ebc67b915f07ca06340ca81b5124a24ec32b948b08122e94138880d237e506c35782f6924b0dc469244038d5e4fd21aec371080606d42e881f30e920d7448cd39d13dd0d76b6d884b0e9207cc1b883d5075e16a42aa8cf518d60d744ae8abf09fe2a6c1ba943f04ca461c393964f0bc51746a628aa888070dc442e885f2dc623049078aa90ba2047420186ff22be47dc0bd8647aad22f6a201c3710c8e51040bd923f1bc22f6a131c0351a26098c2018ce719e22b5a201c921160e2b9468d81f30e925b6c641913710960dac1b795db29a20e1c5428af701fe066415d83030f8609948c382b38e4e0bcc36c82b284c700d411884030e8633c453683c715722bfc131891915f9098e67883c7036a25ac4b68555078233d4131915f031a195ca4584090b1e09c4a15860b94620bda131ccf50aaa0f043a18cf1078e25ac4b68711146233a41b5836f15ce4e6413191868807344c01a8231160e29f4b718879078e2ae4595860b023a31ac2018b1e8c1703a46564403a59a133457b8375075a341482840359a26) (q (ReplayFast.packedGroup 6 0xc1c55385178e9e145c86f8513a2ea21342894307833600e47d385e3076a0db47bd8a7b06ee25644aa85a103da0df41de830d2d422a6417c91dd13060f8c1b781a103460614070912920e21f2438187cb060d178e0cd8039076a0db42d083d983da30c20cfc721033e145a1b6c19b00723e9c0f68721006a2ac41b6836f177a5a845f5851728c2234c8ba8c3d01fe557c3668c8a86db066c01c83b50e4259ac4f9419f91a645d409e95368073066c390803506da00e42ae819f16ee15140d683770bc657941198fc716e234ec92e8b4702f62dac1b783d88bc70db40cf803516ee16840cd8a890bc62d540f988288bc70db40cf8a8900720ddc01a8b770a8a15740cd872105fa0ef418696a1252a2d1c1b782ff07b61bfc42e885f22ea23043d8873d02f6196c331834716d644fc225419f83ce00e61b6819b006a01dc01c8ae303060dc4bb08b552d422d1c17c83db10ba217c88688c1241e55144a593350386196c1f594fb16d500e651f836d033600e41b7837115ea5a843c24039806a01dc1b6819b00721e5c68e976113fa002c553403983fa4a5caef812901fe00d403b85a10a8a0db40cd87212d42178c53d895515322b1c0c1819f05f21c0c38483db10b6217442f91bf22ea4434460920f2a8a4b541029311266a197c3cd803901da1ac4a7045e386da00d403b85a10a8a066c39082fd01ce0f6c17f885d10be21848ba888911821fc43d8873d02a6053c0bd818309e2196c03a84370362263459496b5163a2c8c2ad967687f309a42f1436d833600d42d383f90aba0db44c88233035a3f1c391836b06de078c5a1817b0dcd1c8e7e381ad046615743a18035122626bc4d88b4306ee176492e857b0afa2d9c5cf854f0cc6274c5a8436d87f215740cd87430b4e1c840f381ad0e460dac1b7880710c61514383976d0dce22a464383b3079e05ec48d8a811672079490f87f3115e01d45a6836d09e5218e2d3803515622d444978829876630c2403c19b07f2079c391836f06d606b42ae87430b4e1c8401a83bd16421514383976d0dce22a464383cf02f6246c32d81e50fe622bc03a84f307d60c34b50929514fe039c0ab843108962cf2391c1ad0aba1d0c2d38721006a244c55889af13620ddc93691ad16a20ebc4e482fd061a4e5cb5083db02c60d8c5a1885d0e4e039c63d9175041616d410281eb02f6309c12146e78a8a1c1c38043f9833600d403b891320e65db41d9867b147e0fe233dc36f0c3f2b54b508ad687f3066c01a80770e0e22a448891bf28361abc48d88af0fe61c843a185450b4e321c32d89132eda0f3c1d983af20e60dacbba836f07f22ae40da803500ee151427983eb06de187c47c88290ab6378a30fc36f252e5a8407f8a6b15de4b3c57643f987ce06d430f88290e4e1cb41fc461f87ce06d4186816326d21c9c1fccbad0dc10f663318f5b1b3d0e860c1963886db039c21881568337066c1ec836d07f25af433d436d87f208441b683d90c3e0dc4b5e83a08c3f0f64b5e8b3687f35af41ec819b100e2b4a1b6c36d07f210ac30f467b88562b4a1b6cc6707f20f6452a85a10a8a2cdc0c1836c8c3f0f640cd8c2487f30f640cd8c670dce2b4a1ecc19b14aa0f641fc867b085607b438385a12d7a2aa43a483b10c3d19ee1fc83d90cf62952345c1ed0e0e0ec45278831149a2444181836b226e336c1b1467bad7a07b4383821120e616845838d1b0e92187e52792a30986246448843f987b22954383819b0a8a0fe42158c6706ee5a8418681ad077a2a6c1b1836f05f21c7417f43f987b207b42de8a5518ce41cc4c996a115ee0dbc17c8c7b0c3d0f66b5e8a550e0e066c39183d9035a0fe4af282331f8e1a2c08e8b4906de58341bb867a8e472954839819b14fa28fc52b468b8466157452a8da7002a1a2c38fc91b115e5a9a345c7072e1a280c64c43f98aba2a2c554822f1bfa43821ecca5520e61c1c0cd83d90aba48040d68a8b2bca08cc1fc8377023a0dbcb06867ba4ba2db21ecc19b14aa29f479a8a5683370bf4b5e867b07b2066c0f68a550b422fcc1d88c9718de03a407f8109023a1174620467b98ce066c1ec81ed14aa1684b508bc506de5bb4a7343d9ad7a0bf409c819b18ca295434583d90aba07b438381ad140216f433d811d0c3e2e3c0d6855d09c616ac09c80350b7e0eb469f905901ce58fc74f964729790f6617e8a55033607b409c8c650aba06b433d83d9023919ee2a28707230605ec2d08ca92abe21743f68811102e0f6c455891d06d613cc4d581e508ee218a1ecca5503360ef409c8c650a8a07b4383918302f60f640d6855d020e090cb508377061a5dd49cb816306c61c9c617461f8e0e0dbc53185450e0e460c0c285a109c20f6c17f885b10ba1c8c38f910d234e13cc4d5867b0c3e5382531c36f0cc65be41ed468b8e0e168452792a30986244409e868a94c301d4121493583060dc40cf419bad7a066a414d43f15cd14765d68494833f463428e945e8337066c0cf8b7f14ce298c153419f83362954383819f10521514383819f035a0ddc18683bd2d420d8c5a482fd0e3a0dbc17fd2dd0e71067e2ae822f242e047407484c32402280c50282a68337295452b8a55033e066c38390730c162c1a0cfc1b514aa0efc94b80ff05fe066e5308b3700170bf41b881830b42151496983db0a3a066c0cf885d10be) (ReplayFast.packedGroup 6 0x1cac4c2800f0c4a10bc1398e2306224afcb7d83ad034247fc34682572cea359a2f1c00b14ba002c52f8a5b03520bf41e383770bc64ac4b678bf10b422f748ba885d0c4a4d2c5e1943f230e197e293830f1d6919269f884088c4b0ddc1e381a9031e06244ec8be72916102429b81d31ea1187e0d4882b222601d405589f9029d178e17e800b0f7a178c1d6905a8bc70ddcb50930d1785158e0fe82888a2f0f9c2044513a8de2fca24fc0e7187e081201ec03d0f290f8e398905287a316bc953435b86060e020d0c75d0af6275c2ac8193196900d60058035034208e41ad809515c2166c19b93e30c3d0db635486e086b7002c0d08239006a0d6c04a8ae5066e2b54395893b006a002c0d08239012a4a3c572435b8016068411c8035012a2b820d0c03500160d6c09181a106da166c19b93e315ce1fbc1e396332ea24e621b6c1a1006a048c1ad800b160607cc3a78d4d0766248c426838705760f1cb19932d15e50d6e01a800b06b60cdc3f7858f03f65bec9048ccd15ed0d6e9d88b348343482401a419b8ea65bc201ac0350342066c2cd88cf119245d41ad93e314da127c56b435b806a066c46788c703420d6c53497b32bae0cdc35780ff2da229aa1adc37d119e234443288c922ea166c17e94e707b607b433d419b8342002c53c8ae101ce0bf40f683b507c645ac2b1819a8343002c0d0859b119e4f8c464917506b629b440094e686b7002c4dd41a1801608f453c82fd21be46cc5814035801608f40d0836d0b36233c464917507a200d453e928b0ddd00d61ad928b006a2f7456b43d186da233c46491750b360684005823d07a24a3c24f8ae487a329f494486ee86db06840058b3515c21cac94380348343002c11e81a10b36233c464917506da2af453e436d801608f48d9835b1aa24c7c0f583ad1f3e082c0a58f7286b72f7458341a1847a46cc59a8a79263e0bf497c403984e6459201ac00b042208e44988b33166e233c94796fb07921cac58287411545002e01a800b007216b40d0842b00ee16840f6836d07a20ed47bd83a10f764b5c2eb8afb0a4a144cb308afd21e203b440686470f3e52641ad86af01fe1302289c039006a002c2d681a1085601dc1e883b51ef60db42d083a12ae24b5c3dd896b0d5247cc2868a310b1618921e8c513001600e42d681a1085600d43dd92d70bae149c1e89287007216b400587bb034210ac2eb852525ae00d458f811d2c8203b432384c511ae2caa1e8d571194a1aa49458995293a2c64324858b08c60f421b6c00b0072145c1da83ab06d9145e289803900160684215803507561eec96b8d991bce42949d196408a2700d400581a1085649a403b43a1876a07b428b436d877a4a6a183c5a10b4a16d20cfc19f21bd06860058211037600e2005c3070342002c01c83a106da4b5c56d976116990db61d0803500ee068400580390f764b5c1b68ada8743144c2f181a1001600e42d687bb0bae149c29483a103e65d843a78d4d076649b4491836b06de213456a838506061f0a1d0c0390b5a068400587bb0bae14a42939233006a01dc56b899f133a0e841d7943f167250bc04482f9169e380c0af8b268bc710b401a807700721eec2f1865f07da0eac6f390a48cbf00d403b81a1001600e456e836d86da482a2f1c0390f7646e21b6c6ff06d9144e0d0800b007216b411a8f90801700e4994800a8337594442d400b80724cdc28992d7006a01dc2d0800b03e65d841d98c3114e1002e01c92d70f7600d403b819b06da1bfc9058a9f13d6002a0cdc03925ae1eec57d91b90335144e01a80770b42178c0f9874f1a9a0ecc86f85131245178e01c87bb266e00d403b85e30cbe060c1b8836d0dfe482c07c8aa11d92395c1978eb88cbf00e496b87bb006a066c5368afd2cc203a42698647a18a526c76c419b807229cc0cd45e380721eec99b803500ee16b435491b921de558c62d85290bc60db41d086ff075e4b0c2c5858f0bb61254115804d12d9178e01c87bb14da2bfc17e84cd20d113d6a00805103c1068601c87bb2f7a149c94381a087a35b04999878a83430f440f98035034200e4919823300ee1eecbde85290a4e4cdc2d68ae51a16060c1b884f526724cfc3828433169204741ba87c31b320c8c79b43d180721eecbde8527250e00d40d08039246608cc03b87bb266e16b45728b571a16060c8dc811d1856190a0d0c03923ae0c1c0d041a3a56e23bcbb341a1834600d403b83d115522a2c53e83c706e23d7c0cc818303e600e496b8abf267e1c1454d8ac5034250fa1e8c1a30072039c17e803500ee168496b85e303e62f7440688111026224c90787f1111a191c0c1837103860f444fb8075075e0dd43978f288c8f00e496b803500ee168458f8647023a590426994110902054c595845712e5191e96b8b1f0f7616b462d86a91656105c266850d2b4e1b8a2f1c03500ee2c1c0c183710f62479c323436d8b4224d20d1c1a3060f15746108038834700e463387bb07564ac48dc97c3046a31b20d0c5272c29066e1d587bb2372567a01cc035033600e40f68fa7076a0c1c21580770b423dec0d08517160906860cd80391f4e0c1c21583b5006a01dc7bd898b131e16840f687212d422bd4b2d91dd13060f8c1b781a1034606140709129225646b43e687030e12197c3a688b8860f066c01c83b51f4e07b41b685a10bc6))) (q (ReplayFast.packedGroup 6 0x2c3de8967066e2d1a0b8c0e3021605c21ecc0e302160cdc5a44385ad4200d407188cf11a2219446491750b36042c1c283ab066e45ac1ea83d706d60e840f69507041605ec16a830d077a0d14272877b21310e864cd899925ea29fa1c2c0e3119e234443288c922ea231c89b859b021600d400583d507ae0dbc17e83a103da4d641c2820b01fe0b1c25e928f077a1ef46348c8f20690e861b78b47251e2b2c5a44385847624c454c427581c600d4b8492de841f0de42ac8b0124f5067e1bc83bd04e905c619b8a7e81c700d400580e3041e07b40b88385015e067c0d687a307b2143c2c985a1074227ec057968f04aa0dec13282b717521c540d686690ce6017c9a18bd70caa05ec19f87050d462f7a2c9c0af2d1e09541bd8265056e2ea438a81ad0f460f64ab8800b14a22fa402f83a10cd24ccc32a85932686595a287c03502e20e14057968f06420ce432a940887b33e9c0058bef07b2310a1c2c03501c6083c085800b0476067c9aa8385154a2ac41ecc5a107410e161da81ed001630c417e85a11f1e2fa20cfd6a102e3038c107803500160e14281817106de2eec2d0819f07422e2a0cfc10b01c6083c01a838502e20dbc0058503177616840cf89db13ba4bd20cfc3b5001608ec54b819f165e2e2a0b8c03501c6083c1c283b503da1c84085800b24da0f54a608171149a217c0cc850f02f61bfc460837707b208ec86392310bc50f661bb8d3b1f16157c1d585e2870b0ed47d3879700162f043de836f06ee49b484283bd17dd083e071810b006a002c10783d916a607cc3a78d4d0766248c8ba884d070a0c0c312863d16f6140c5ba85a12812497c32a463d841e002c08583d916a6038c3a783b303e63534491884d070a0c0c01a87210b4e4bec8c98b750dfe064c665869c8c4b002c08583d916a6038c1d98d4d125621948b58a8687b35a84107c00b021626d44d980e3006a2d141b7837707b22dd44898b7b0c4a4bd4107462586de002c543823b24c50f66005810b168a0dbc4da89b301c600d49aa823b24da1fa45a9420fa4da2d4a071c0e325160f64071820f006a002c5688625015e0de413282b7056218bc0058a5f14b607b40d686690ce64d0c614863d188a2ea402f865502f60cfc19c87050d46047202fc6692ae24ccc3178a3126860994a1f8365061e0c8419495850d461e341798d5f00bd18f627796ce8c4b002c568800b1426002c5e1836f14be296c0f681ad07b621748ba8503188a15142d0820902f60ddc97a90c72cda206461443d981c6042c005928b16f90d8612a866f0c79038e01a800b01c607b41b08c49257e435c1e496fb17de2f04711874107620dbc1818c9e86c3002c071803506ee06b41b092bf21ae0f2439596fb2a720d9c3a0875b04e606841ec86250e460ec434583d506de2eea391c2f9171518961eb83db07620dbc5c543d98b4e002c42e91a72a2a2fa41d8872286c3002c085820f01c60f6401a8377035a0d84b508265015e0adcb368bf10e9a196c622870712723394418436186c2002c50943618016038c01a836106de2f0cb50966d0e5e2fc21b0c00b0f7a0ddc82640e3806a0ddc0d6820f0216002c4d98b7d150e2dec95f90d707921cacb7d8b53168a0d9c3ad836f04e606845ba80e321c20d840bd86630c491d361d8803509de1e8c0cc91a51586206a397c3d70e47216c42e884b22ea469c30f4625a18e2da230fca4f07ed178e5eb934517150f6611d8931159d083e30f928b0c3e002c01a96cf0b42083c2f1966d07b1187e085800b027208ec2f18931041e00d46248bef07620ddc86b83c922fa2f022f1c10b001604e411d803516fa0ddc86b92bb1689083e085800b027208ec01a89c9035a0ddc18692bf077a083c9cb836314be1d641d5922f0e19083e9478b7d12623122085c0350bc6083c2cd93e30216187c312861f0216166c9f1908b066e2a32312d08b127a192230fc49f24e2233c468886502161fd446491750b364f8c0d489bf137a0f1c1bb862505fa039c3f1861f09ae2e0a24fc37b078e1924bba83e682174ac424f91b5119e23248d3859b02165a84377410b9392220400a91b503521d0c9f6810b2a2a1bfc558855903264a9c2bd8ca1008e090a377c337153119ee32d8966893f5e0c07f88812d4249c446788d10fea2194464917503520bf41ed87e306d6133c26b849f0abe2e82107c5e30f2e00d4005908b041e0dbc33d86ef0c92254c4e589fa8c9306a41e3943f0a4e138c1bb97750cbe1922377c00b152e272c5c5467b878e0ddcbba908b00162204bc192b1061a5a8400a87bd2c922a5c312824301ce0bf421f8eaa841f0f1c1bb97750cbe1e5c0d4800b0cf61c8c312820f0dde50fa391c00b24da27ea107c00b0f2e0ddc33d86e70a060f1cbba908b0c4a002c390926d17162a941078be905f253142a2885f10c223043f8873d0c3e198c5eb46e78f7a48d233dc3c706ee5dd432f88812f064ac41869319002a1ef4b2482dd29161894121904d2052011402082c5058e39c2324c6250c91197e0c4830f01c9178e01a85e30cf60cdc37381a9078e422c1bb977512be2a6c8c386250cbe50fa377c5271d691b9e46788d10fea219446491750b3606a43f182fd29ce45ac26784d707b607ac1d7836b045603fc09a849f0abe308a2f1c0350bc619ee98f83cd06ee5dd401180150352) (q (ReplayFast.packedGroup 6 0xdd48c38f99253a0c843c18f4b05a63e5201cc125006a0dc48e183af066e233c4649175023a00e407183ab25b207ac9a090f10d522cfa092c11d001600d40dc80e304720dc409283ab02e33e2c1ba96851689047600580350372038c11c83710f7a3e647d28331065e0eb418e832d1f6e3c841be8f891ea631d48a888252e7e0be47bf40e3806a06e400593b101c6233c46588c1119245d42cd800b006a06e43f7858d03d64ae40b88215066e43c410580dd04525d843ea811c84531f545c2421583721fbc0fd83c7036a4ae41ba8ccd287e5dd411e871d07ce08a4a41825318a105c607188cf11a2219446491750b36002c01a81b90fde07ac95c83710dce1ef410583db06ea0e82071c00b006a06e49d8803501c65d8400581b925721fbc0fd817114260bf410a4171801600d40dc83712572038cbb081710fde07ec0f583db10ba217c8ba88c1241e43c49a88c3700ee1c5c8fb8c29266a0d6c5e14171875a1b9c3de83751426416a071c00b006a06e495c8bf10e42002c01a81b925721fbc0fd81eb0aa60dc40b883db05fe217437f91750702038a0b8c2fd05f205c21c0c00b006a06e495c87ef03f607ac2a9837107b6217442f9175118243c45ef91f70bc60d6e1ba8ccd047a3dc2160ceaf20860b447ec42758e5a117a092c0350016049210acccd15a105c65c58ccd154904965be976116a5038e97f807681b709e47f5405f835e07e490e4039806a06e437f8717010201da01ac039006a038c46780db00be04940f988c922ea166ca9b80dd23da05ec9458377035a0f24395836704e6388c188830f0606486c463884b075a5bec3a0875d03420e2431b82bb0d96241417a929d0c220574ac2825700a9049601c803521ae00e406d80e3119e23248d3859b006a0cdc9458377035a0f24395836704e6388c188921b171a5bec3a081a12a2a2e22085c57b254d017e01c803521ae038c02f810b001608ec01c8c0302e224c494586ee80bf00e401a90d701c60cdc02f81ed01b6038c46788c922ea166ca738a8c80bf036c0858a81167249c4071403981c6233c4688865119245d4463884b0b3600d401c805f024a0ec4a9b91ed07ae05ec13a8655042909d607188cf118e017c09288c922ea166c8f6817b11a221941d883d72a6e00d401c837b1096042c005823b25be0856163835b2811049601a803901c6017c0f688cf118e44dc13a83b5042a066409280db293203fcbd986af27fe0994179920d0e821c8446588c10a96324c32d87350dfe50ac057968f04aa09945d48c93097a19a430882c1070206243d68c4d0a6e253a1c0c265175202bc1bd865528f250244a793a6824b036c071805f119e231c13a97b30d5e0ed4a4c80ff00720994085800b04760bcc89e93ff070200d464e81ed241a1d041bd88c922ea166ca83820b02f62a8469d92df03be32942d99409013a049418780d700510e0606d800b0f7a481213ac0e3119e017c0f6803901b623248ba859b006a280c502826529ce541c1058aa902f60374057865517525024187953e80bf00d401c80db01c6233c46588c10b36042c13a872127c6017c1c043a78642461a02fc1ad015e1e8c5a88265133e26741bd854b1752324cb47865b0ce619a43378735169a1bfc3838b5500be4d0c32a817b06724f5c3518b4e870300d40d6837b01b6038c46788d110ca23248ba810b001608ec540916b01ce0ebc10290f5287d09d601c80db01c6233c4688865119245d4463884b0b36042c01a8b572a6e47b45ee81ad02f62a2c32a943f28120ebc18183d7058e0e0201cc0db01c6233c4688865119245d446391370b3600d401c827503da0e9c1b5836f081608549ac819901fe45ac878950707ae082c0bd82c701ba102c281884b07aa4f8cbd98a8d170a1abc3548165093257641b643d58a062e3c54d8bb10702431c354816509320c0c0519149292a0d1a1d3c27501b6038c46788d110ca0cdc20583d484eb036c071859b02160cdc1c2403981b6038c2cd827500720dbc1d393e31f4e2e321d3c27501b600e41b7840b01c6233c46388c9234e45d44258b8f0c3e2f121d0c2c705aa0b441d69033216e3facb2986352e7500e6085800b01c61ef401a82750a964e4c1bb8f99047635dc0d680db074e233c468886511962304a8383d502f60ebc1da840b218e2f6c331873d0e6e424c38e86ff0a260d9c01c924e84eb036c071859b02160e141b78274870b2d249f18b3884eb042c06d800b0f7a038c46788cb118223248d388c7237e166c2a5803506ee35d413a872127c61cf433d8b5484eb042c06d80e3119e23248d39175118e166c2db803516ae2dfc0f9953723da1d249b1951b02f61dbc44286ff16f211d42ac91fb16e5036eb5083a103da00d41bb81ad070a0ebc18683632eea4e5c4e480e3119e23248ba859b0216002ca83820b04ea05ec06e823b11d6057405184bd11ce00a45cf82bd0b16036a1d0c385075e038c46788c922ea166c085803509ca0dbc1ec8b4725b20e840f594e687b3042c272836f13360e1494783d9006a0ddc0d683af061a0d8c39381632eea038c46788c9234e45d49f697950e0e1bfc59f8b430d22101492744e5806a0ddc0d68385075e0c341b1871d251e038c46788cb1182152c39e87390cb61bfc27283ab24ee43b435292b289cb0f6407188cf1192469c46391bf0216) (ReplayFast.packedGroup 6 0x3fcb6e85f925e205ec26c436380161ee43dd84b50aba0d8c60e8b650e4e17dc60b472783da1514383872723050d8e3dd87b90016257c25a855d06c617de0c9824286c712d42ae83630bee259c5af45f78aba57942d585bf12d6260c5588a1510420e1440686ff048606b41bb830d080e46fc0c78163283632f45d686af2a6217da4c1c55d12cd25ae4b38bcd0e4e240a4b3c7010e4f05ec12143638e421574af285ab0b7e287c5b18c15156a07b42d08545129e2f44073820b102222ac1de8243035a0ddc186836302f6058c3939311175a0fac2fb494fa8c2234ca448c0e896b253c25a8c1d0ee601dc4b383ac895712ac10449678aaa16ac39f8bff09fe5a845ce44b5929e255403b8df5046a12d41d6495f99e61b5c52144b5896a2ecc00a83bd0aaa0f0467a8cff061a32424acc95500ee155439085ab16c623ac0ce96dd2d4248a45cd84ff17f9255639091a112a72d8c0f685a103060674475820910225b74a94494f92de2c54589897115b21a8c2aa8df519ea0f0411a82fd15f20c3466246a3962a2c4c3a185a700ee172435185450d1622ec32d891b115e5a842798ae907d6113c43643a1812a18dc5ac8b5f16b61d0c1d049498f121334607493d890e0b32477c3b715391a8e35188ee87430e8445d47018a8a1c1c2cf870092770b941664939828a052c6d74935829238e2498c6ff007124be3b98b14923313fc555490581ce060c10648fb8b4e32c247cd157156923be58a8b132eda2c3a475cb632a562f4246ec59f190d0786117855d03c20cbca3848db8e0e0e1245dc59f2a2922e653782351bea22d63b98076912b2254260486d8cc621b41b98b088ee71c1c3b94895897e14942bc85d890db2fe45ff891317f921ae2cf85450d1504765478ab5156e2ac455587210e86150c2cf811c90cb10b433a4863833a15349f348578f86215a3fcc3550ff1218631a86ac90b7132426a8c0c90af429c7078435213920c642b883110b5217e1638ebe90bb002c50d41af835e5cb242bc8571c79216e77d813f20a1215e74f81451d7d005e00b939a9063052c09e8f0890570e6417b47ad87860bda3cacceb1a7e0b446404037806e34fa3c5ce4f1d7a13c47634005800a37e474f814920a109f613e878b1ff50a5e3ca8fcd1bf20a5c829476f8ede1eb46fc482984763e8a412c2391f450036006801701e520660af9250900f4534a404801819a544a3d6c7ad20a11fce0af8fa28fd315f4a69427d8f1609f47e6402d80b200b23f1c57b11f51f362bd94508f9715f4a4b47c9835208aa113c23d044d1f0e3e1909f086e38323e1c4310866384213ec27d1bf11eb60a18efa800b1eb400247b1a7a208aa3d6c14d028e3afa3b7c76f1c1e05146e34575808a15d2047c90f06c900b6016808e80ff08bc03f4037806e3202002cdbb0296001233cc6791a291e7e6c98d7f09e232ca3cac7951bbe0a747f1479585220a3c708478b9f7a0a3c13c8de88f0b10b4207472f886a1cba3c1c42d0866061c850476f829a0504784475d849644643464449889212621fac627007e09f402c84332dee57f2088c05702860442130cacd21050006320866511b623743e3886b04c200041fa474d83b608f239ecec9216e0b5482d472f8066186412e95732c151c8e319945a8e3b056c7d24715980a304c1f68bfa80ff06a403f46efa7e6049c36684c10dcf15e429285d68da329bc584808715d10ece1d98a808a27116428946a3876e2be21d8c6a318120ec45f146a3876a0edc5e4433986760ce4932468b8e421d0c45a467b812a2d2a32ac00b0b4a169c603463d801630542da8c3316bd18de04a8b628c4b35145ad461fa30e2e4a2fbd57d0bed0ee6449800b15b20df42b783b9252e215c07f886d280a0fd22fbc499092a1614ad9420d8b425c5445888ab102e245c10685712a29178e270894b166215ca2e4c707161d117e2ae845e8b272f343838bd08a2716f4441881b112a3ed2287c5a72f0113960058c1d09862f4a22fc1a926b9114687687930d1a359a202c0091f450f6e7b98e5f05a23d321ecc041281e03ca1ebc2831f8507662fb81d887ab1cb422843a1a2fe25f21c2d27f10410e0600580e701da2ab21adc817123a55ea19bc00b01ce03b455b95e518110cb634d85a2864338649f7431d8e86457c8bc86ff2bda245a17fc42b15610bf62b296da84a708a45478089155508a60428083172108560c18ade82e31c9c18c9368824b345cb09411d8e0e2baa071c3c70352472c60f40398b4e495a01ac0e91725002e01a81b900720dc4071811d23865424a8383af00ee05ec2d8800b0ea61c5c45d400b806a00e40ce811d119e232c9078dcb06e2234443283db03da166c46491750416051c00581b9042208e404a855327265c6455496a1066e2a6a08ec11d0e56038c3a98035007206740f683710da244ea08ec0e3001600d40dc8039042208e40ce81ed0aa60dc404a913b076a59b456880e705fa28bc969807702f616c41d58717290e58ac72f40e38072002c01a81b90422252201cc039251600e400580350372038c11c8371023a166c46788c911a245d48d3886507b65bec9478741075a3e2c1ba8337167217245a3411d8072002c01a81b901c608e41b8928f075a05c201cc125066e233c46888650b36047400580350372038c11c837123860f6c1d78039070a)))) (q (q (ReplayFast.packedGroup 6 0x204c3f8830d077a5a8494a8b9b17720bec6078109029d018e19285a90aaa0c7487d873f017e02e403283752869006e08e85a70f7209b466582172832006c1c08063065a3022031c11d0f7209b4665821710e6006e08e87b904da332c10b85a90aaa0c7487d941903fa257c39f80b90032006c0318288842f169c03b85450e0e24bc380868b007222a40c1865b075e246c4b8888f115e085c2798b0b07d60fb4584855b0896441429c8b0d21b20c2c1188a6e842f16ac23680770e0e15140fe85a704221d9c48987010d1600e4454836b03060614488891b042e205445784f307d618649228b0d1e6a29bc07383b9041509b63dc835d240259ec1098a1514320a9a109c22f0aba1c7c45d4121a79e214c491411d8f72169c3b3811d05fe06e419b8b650e86255403b812112ce2d6a090cdf50b52155418e90fb064a139c4d389a3037216fc39f8cf5133a13fc59d8099199604844738375126609b44a8838d04261cb42c88465011d0cde17f855303721d9c08e85a7063a01d40f6819d012a49bca9385d50ba6057c0ae807702f612f419b833b1592302219dc31d22be288c388833b09b223c487d84e70b7e11b420f84ff173a02641d6826d11ce0e2c1c6893c866f0bfc18e8075037207b493780770aa6169c0ce952702f6457c3888331023a02542ea85d309b21d9c0ae84bd0e421d0c87183af075a5dd42fc42ff823a1d9c18e82ff15b22d9405895e5046633bc1d042ff823a0c74215809512e225bc58a85d302ba0acc17e8af9129224cc67a83bd0bf10ace58a8743012a07b42de85a70b9201dc3b6850f09c21514488891b01da22144578b0b08ae13cc1f595c4823b1d9c08e81b9046a0bfc5b2895505650bfe0dc81ed24de0ace6fa8076823b1d9c08e8a8315b22d9415985a9254e064c37f88f107d61da41d642b3823a2d943a18ad906ee15743b385a7014a26bc01c876d0a8a1a2c1d7891b0cb622bc27983eb075a0c3494a844b133a198c4cc411d8b4e0c740f68ccb023a2adc58a8a2529ce204440b88ab123a0bfc1598c1685ff157419b85a70a8a1c1c10684f30ed605ec1f586930d3634ec60485d309321254a1d80cf01e504763a18ccb03da4e7408e82ff1292283415942ff8b5215544af9217046a174495383af126104760f68767023a0e0431e87070a1d04763a18ccb061a1d9c2d3887900721db41c283af123622e417f88af0aba0ddcb5085450d164a5408e935f09e521e6186831d0dfe17242ae83772986074c1a380450d2a58dc8cd96a1077a5ab4abf476981ce1d0c4d185a7063a01d466c88791246143ca0d81eb19621abc5ad87690e7e2d744ce84cd082e153c21d49b394922e6a4a9c70712a5151e2d38ce0838b151c97f81830389228e5e48b5b114630224d8caab10422d621aec1a9045e16a41ae49af80162d7a4d5c00b1539267e0058a82933b002c5ac499b80162aaa22fc17b08bd1f4e5ad952d17910e9e3e983af074e26324ccd6a11675265604a8b3a9327025456c42178bf6183438d8216883f107c4f743a7874e58b24c7c1ed169512c620a84b0931b2cecb0d8b8093171d3c6394985956e23be4778a8293072be41db8ad892d728fc5b148a391462f724a9ccdf24e5252656c8b0b03da2b2249dc19d03da47aa27bc5a106c5107e39f8bfe86c70d8c95443b3876a0eca1b0c3c7287d0c7600587b90f760c741b0841f183a30242d381e1162a13dc03b9419156e03a4196c32d159208142b8817b2d3a32c227bc7bb0f721dcc60e441f863a078420f8361063a002c3dc87bb09ee178c439d419070216a42aa874319b2248ca0d86af1486258c20896690dc121b6a0c8a6f01d2169c3a189528e4f2ae4586441f86c20c7400587bb03c2107c03b94190b520ce41d6866d81f216a42aa8a2112c64a5c208966912761b8220fc3610f76002c32a8c07063a2c4c3938bd101da07f40c187bb143e28842df8643040a2ff4408855b1156252c31183eb0dfe06d48d9830d077e113c22684070ba619b4295841e8e4f2c4c0c1870583e61d3c270870504122ff44068b6f21e6303a1b0c31d00161ee43dd920712be0d8460e8b150ee61c9c03b436192be0c743dd87b9240e002c1b084f70e4f33d44b183ac8bc71eec1d644f78e861c8403b85450e0e167c38088bb0d16246c48b865b115e23042798bd907d60dac227886d03062c24a018ae886c3481c1b0807728322ad41d68b130e7e2ff40428df5143e04844a44361962609060da85a10306154c50f85ab0b7e0eb40fe83bf1e6a0c3455a80e7040a204490788ab2a4613dc4a58b9b0dfe0fac1ba82750482101c4a88bad06c10d8e40888171156178a18ec00b0f721eec1b1831d0e4e30745b28c0903da10ac55b87512abe304440888ab10e62b2460b48738e0e5b54b6c83eb2d4a2ffa393c31d0e4e15742fb47278e4e1574121817b0e0218f2393c55d143e2d8c60381ed08562ad43a8955f181e20443668243115605ec0c9818f031230544398d9f17f90c7618e8c1d16ca2c5460481ed0ee62b2403b431d896a1d0c393831d16b6169c4b3c0ed12a732c41968caa863b12d439385a906721d0c2d381ed273a2c2c2a9968f17260dcc18e817b14651c9e03b89550d462b6225ac7211442287c5898b63180e254c2a981ed00ee23ac2aa85a921e224cc4068811226e52dc90793ef075e) (q (ReplayFast.packedGroup 6 0x2034453891109e61dc423e954280fb0fb42ce807c82430ddc0d6818f01560792083c3ed098a3eaa00dd6bd003503ae0f0824280ff03b410294490cf9019e0f6832080a31d240f988848037002c0338107003601fc2d683ab00a22adc4f7812117a65cbc9238c1703e62c541098bfe80a301fc1d585ad00ce041c00d80512e5e03ac13180ed0b5a491cb97800b09de085c58483ed0c8e1bbc2628b0c842f03b40c1800b266e190c4ce870b178d03ae2d6972f00162c2c51f80ea80a30eac005810700362ab44d580f9070207cc96b899b02422ac41f682131da229bc02894010149084e1f6818313aa252a03fc21300fe002c083801b13de30740908c17042e238c58a42178d36254a109c07f020e006c10b821311c6006c13142138e86195400584ef0a8a1c0448987072a2a1a2c0c1836b0072246c32d88af09e60fac1208233042655741d04241875e002c585897d16125ccc2ad8983283e112a10bc00b0036085c4908c14842f01fc00d800b11c62c4c51a895480ff002c03381070036195455b8aad00fe2ac4090c01b124101fe0058ab50e86250c49f84e109de1c04a8a89130e0e23e40c1891112360dac1d78a6f237e22bcbb3941b2db2267c3578aab03da540c5b78aae80fb105c486406780ce006c09c800b00fa01fc98781ba80ff006c03f8921182d01fe60e8707020e30240748c1d020e302403f8b6503da0d6c878407d80ce01f4281812083c3074ca3b412180ce006c03e800b0272041c1d580f90aba4c3c09c83070702228c96b812103da557c4068565179a2f1c1f68643035a0ddc768817b28020792090c625042d01f600d892100f902962ae824280fb0eb4083813900160e0400d806701f20784120807d014a07b431e955f1022205c43d891d0e522ff446a967280fb01f427a83af1da204844e84241980e16d43a182130565078612083ac80ff006c083807f045e0784aee8e688483002c033810702720e0400d80f91cd208bc31e82b3014a1d440f6955f102e24743948c0f12fe540c175919a814b041c00d8b63014a0902159cc0711b62d6a120c69b1dbe3b74b1f9162842f3b4402894010485019e0058067042e2be458a81f3020e2c2c07485a50e9e04e400d955f101a46fc2b2940d15b20ebc07c8c8916de1c9a033c00b042e04e4083801b00ce08d4075813918a903ae3e989ee80cf002c10b82410036019c0758263924201da075cbd3020e3024a0e92d717fd019e00582170482006c03389210036041c09c80f901d632242dd855300ee1674131874f030622640f9881711ca15cc2378ed884c7060c56f92d7178d019e083813901f2002c00d838100ce01dc67683251d720f1c1b9861e80cf002c0838217179207cc09c838101f2006c0c192ff1cae2034408832f064646fc90780672a46098a120c3ad042f002c09c8107003609045858b1501d20eac58980f91cd208d44368216848309040058139020e006c07c82b305963022159c107027203e4005824100360acc165c0eb1cd208d4490821685671d0c083813901f2006c3b9838100ee3364676832512463ae49e7837304c70ebc30f4241801604e4083801b0756301c07c80e91cd208d412095df05fd090600d8107180e03a42648ed8820f006c083855d21dd041e120801b020e43bc2939563046224842d5826323ae006c083892121de01dc27082412ac616ac118852704c60eac0058af915b216842928b1513061d3c39081ed0b7a002c49085ab26ee50344698565124603fc406884d110643dc105838708ae2c3406e82cb092e12948a48fee84c7002c56c826300162c4c15986a284c720241d642418482006c083892100ee475c00583ab0036558c1188263038624ec03a836b06e60e9a131c5a1001616ac5a58b6503e616ec3a786a906c50906120801b124222d2120c01b020e558c11890ef124201dc120852704c60eb217fc00b181d09b60058b6284c7006c40442418016255460e41cf836a0d820e2c96d1f25070e0f6819d0389041e08385ab00364ddcb0a86a90aaa315c00d81072c2a155429386a90b564ddc005807709c216848dc81c312de29bc5868af90b7207cc4568b1517ba1d3c406888508ae14320e1c6a90306070c458881725fe08140f980dd178e2f2c24c83eb153a105c04284cd2009070e354894b0c460fac51b4107875a006cab18235124243bc08385ab26ee07f42948527252e0efca9c830d2c920da419882dd12c20ea42c58163175a143208ed44d2825019e604940d1791019603390f68037002c00d406383124bb200dc01b0f76019408e81c30b52506403183390cda178a0e1c11d00361eec03287b9183a0c7403a8077039e301c1208bd101da3cd45898183156a190c1028bfd1022156c90788ab2a46070c4a583bf061a2e6c1b583eb252a4a4a120cb130306168438241cf80ca01dc08e801b0f7601945898a210481047600d87bb00ca2c4c3dc8c1d12b212d2032c01b0f76019450f8a21054d01962ae801b0f721eec60e872114420c745b1842b156a04742d59217129e01940ed81cf17a2168460a90fb19ea053e4998262823b006c3dd8b6308562ad40f687b9183a0c7403a8c070ea203a4aaf8c0f101a204c36683770aca1fc45e883bd2d420c3494a8b9b09820becb87406583da15743dc87bb183a0c7403a9217129e076c5e880e70416) (ReplayFast.packedGroup 6 0x7140ab801b060e2d6c3df8ad8838b07cc2cd8009075611b435481c50a0600ec86a81d5919245d4105820901ba05ec3ea8499227a1a5416641c580121aa40f981570b360eac00d8239038a23248ba820b01ba1f5489e81d484c7055c00483ab00360d1a11bd1a31131071639d899282af002419683ab04c626ac07382370a062f340d4859b21aa232446891750fea082c10281eb0ade15c40bd81c51792135465183ed178e157c9708b8105f629840ab41c580120eac4d5832300121aa42d9850307562f3486a88c7237e224c0d4872128161e6c1d786af26f608ac07f833117963d9c230936f294601340e243318012140c1d58bcd0a82133ca0286b9178e0bec9708b80865b098c0f98009046e140c2cd8cb921aa23248ba8bdd065a4c7c55b432d84c600242cd81f3046e140c65c90d5119245d45ee8899155a1aa42d9820b01ba231c27085b70e9e221422b849a84c7422c11bc0090756098c11b8323a63e2f4a11bc0090756098c57c87210e7623248ba859b00360c8c5e480ed21e2081411b81eb02f6060c1d78bcd243a1c5c2d8852923f10c8e00483ab04c62be439d88cb119244348ba859b0d52146c5e6873f178e277c5c080090e2e006c185c1b50fde0d842938ba48513166c4d68a6e84c707cc2cd80090036095c39d88c9119645d444c820b04120d6c06e817b0e2e16c48aa91f90a4e14a4131800900361fbc1b0858d0faa277c5c9426397ea1aa43e587ee84af07cc2cd88cf11921fbc8ba858d1132082cbbd8b0a821b22641ad408382f632545e440098036002419b800b0616020c0048c1c8107002c041800904ae288450f8b630b3607b413189c90a9656ac4648377061a0ef48ba9649119a082c878817b01ba039c603810d1569098e004825717a24c9c5b14257810600240d483ad03fa46d44e488812f060f0c5108a1f291a2ad417f80ff0b36063c07384cf2b565df446388c905f6224c8ba8b9b04164b842b7940517f908de46388c9237e45d4bc9879c8107002c004801b162615342cd87212b56232c907852316c623ac0ce83072d425b740e58ab501062e6a095d4af17b90026005812b00120c2c00d8c1a825704ac00d800900162d8412b8ab3047608dc9aa88db182508de00d80090616002c0958b6104ae2acc11d87bd0e862c444aa952d18262f3c11b96a10e7e24945fd42578036002c42e81710e860c1c0dc83b9179e13f411b412b80120eb400d885d06161ef43a1800b0b4e15cc55980e704c627241448c132f06095c0958c04851327240d4800b00362acc07381fd10ba05c43a188bb0e02244c383891102f60dac01c8893075e1d1407f850f0ade22041448c0d280a4cbc5fd42638016006c559823d16221dcc7348c1301f21cfc5fd83d92cbd095e0d4801b065a58ec606424586720f7211bcc35180905c60058a1c8013002c185939f02e2002407082370b322f4c5118a25139207b42a597170596232455b9175221a469c42988cd041630240bd80dd0646305c2ac91fb0662043211bc00b061605c400480e1003607b418382cb156d03860058b64801305c400483ad01c21d0c2cc81ed23924e741d781ed00360ddc1869649046e08ec69d935502f6546465c4237861a06b41bb92550dfe1c1c01d8193249e47ec86387f6821b2ecc92c81e515e20592070c00b00121d0c0b885990566495434d82628013002c1d6800902e2006c11b8743273e16642db830b0f7a334c12b854d0e76107c1c388c711920e3c89b91bf22ea469c4298f892b520914375861d0d2e0d740f68821119a4fbc422820b110a25040be8181108e0384a0d810d0ff90d761d6800902e2006c12b873b1192214c8ba8237096a0c2c3de8a8316b61cfc4d896a11249095e5378ad903da0b2a004c74302e21664185801b075a08e43de899319a6335c66a854d2dfa23248d395a90d261a6c004824b07220e4c51c83a91f6244348ba85b704ae01dc39f85af0b82164422b888303da0d745ac43a9860e2d6a1a3c2390cf5095e367851b16b505c6185801b075a148c3de89c9035207f41bb9297077e0c340b893692c925dd498c872d2d420f9ca4682eb05ba313c0c781210752095c2bd834709b23c6431886de8ae748241d6452380364ae41d644b58e86006c03b954d0969146e0c1894b040a0fac50b450d94621b8227ac4cf18010f764c4965307b912d63838386894b21c44618e7a890b194c372446f8d9a23b49f9441f8b321cec00490ba87730edc00583b909de146a1e8c00b16c10ee697d8c12874f002c60e43a1ae0e5bf219dc54b070e1bfc19d8592871b46d455b438b8a82589a1c3c59910f90d762658b5c86b700ec0f98e288677064c2ac924f23f60fac6518bc8866f002c60c432d8326156400d85af1bc247ec2808bfb0dfe0cc41f5854f099a105c3b681e5123601d443f843a8643064c2ac924f23f60faca088bc884c70cb45ad41318dfe098a095c0e70036002c50e85a70d360c842b885231962132426983eb181a2fec098812b0abe1084b7f844c865b1bfc1e880bc864b1a6c07685a70b96232444491a729425562191c5450e0e4d9c27943218b4e002c00d80ed0d3643c49ce8813102e15b4446891d090a1dac1f586ff0e0e493c609431d83260902185d28f07590c1e108979e8597169c51442b390de5c5a131c55718ed09062d787ce842f))) (q (ReplayFast.packedGroup 6 0x166c1c5812b01060ddc005833707ba0e2c00683b903e606a44cd8ab1156e2ab42cb84e10e9e1bfc38395a5078e0f5455a8aaf06224ccc0e343dd80160e2c236803b07ba00343d5859b0b9a232c43d83b90016546c5fe8ab509ae29249c543dd80160e2c236803b2c76166c19b808306ee17344649175077206a432483c707aa0c445d68bdd00160efca8d859b0b9a232c43d88c1118e13840f985b713362adc5578a8f156a1d3c39084170cc616cc44287350872115c1f584f1278e12721dfd42528cd0ee68458082861710444624257a0fa0a6c82840838106171c9d84083810607f42e387ee821b166c9eb83ed09a2165c20c841b02fe1204381870908b5020e12b83bf021a002c1dc80770e2e1cec46491750b36020c5e388051702166c2e3830a8773002c4f28337001a17142e380810dfe0f1c3f795710afa16242c79341266603f43528b2c821b0efc12b873b119245d42cd85c703e6043410487170b6205ec8fc85250a4e14a419b800d078e1fbcab8953926820ee499986d726d90efe12b873b1192469c46391bf001600342cd85c70f7a3e9411e8123077e2f4c5d58bd0877f416c78681390e7623248ba859b001607cc086820b0412037416a817b0fca56bc85b86872ca618d4356800f02ca378412c9637128a09dc8588a27201d095e0058af9077e002c2e38256877f002c58a8af90e9e07cc006859b0b8e1ef4589905b2e2e0acc40788c8810745d400583bf00ee47dc0419154877f44348ba800b0306252c10283eb01ba03b49d28bc8877315f490a43b386b2198494b4311862231821d6c6ff06060d121d5c26905be1eca1d4c2df05ba47a2028c5a700a10ace2cc82b283c315640f04393876623ba1c8c01b20f90e3e00686ba80fb131403e4387853a1cba1b1c6152c150d86006869c86bb0a842ba435b801a2c5a1acc00d23a50d2e00d8d988693003491e4347801a0d221a2c00d06890d0e006834a868300341a1433d801a0d0219cc4910e450cde30783e6866300349c2432f801a14ca196c4c9170d0c8e00688e0859b31a42fc428bab7e2602144c37713b1098e0a48358848b13a44ab4237801a22da10cc28b14b10026004946883ab0034b3a41c7a68251f20b8c135002a522a0abc76329bd005eaa896531ce500360ab80090036002c006928b1835003600d80090756055c00580170a06071c559800d01f2301460985a1179e2f7440987f1102222ac43d880d237e039c27081f30b761d3c4428b6f08ae30348c48bfb0e2a134c3f38b9906f6598c7308eb104765afc09a8518801b071c00b800b02ae002400d800d18364c7c11d8236801b002c004801b02ae071c10c8c0d002e140c60985450d5216841d58bcf15662f7440987f1102222ac40691bf226e039c27081f310ba05c42dd874f0e42221422b897903aa2d845fd81a92a42176c1f583ff11b20034988840902f60ebc97084b71732128c25696cc84331aa42d9845d1ece50dc9b741d582ae002c004801b038e005c1d58bcf0a06304c2d08ab317ba204443d880d226e05c44bc92cd16c219245cc41c78012002c0ab801b002e140c60985a109c20eac5e781f3038e301444c880d03aa30345b787410e9e5bec60d41d5979e261c9f98c1b08ae16ec51641c78012002c0ab801b002e140c60985a109c20eac5e781f310ba05c4991938d16c2306c2de874f2b821594491880d0f6e220a00bc009251600241d581570036002c5e781f3183616ec3a78017038e2acc11e80e703aa301407c85a5113231c4406888516de115c8c48c0c838f005c00483ab02ae006c0058bcf18361d3c2dd8b1103e61ffc60681d5180a169444c8459101a2044442920f09c214542848c130b62455419c817b065e549c0e3807506e658b45cc41d5802e00241d581570036002c5e78c1b0e9e16ec58881f30b661aa439f84f71825005e005800902ae006c60d8b1107562f3c5fd81d5156608f400b82192a5a2d8200bc01b02ae00240058b1117f62acc04280e7047a0eac5e781f3180a03e41098db11826005c2d882448433006c0ab800900162c441d58bcf2c763034bb484cd082e039cbd487eb0fda224c8ba84b30ac22f720eac00b02ae006c0ea830716c1075600d81570016075460280090016055c00d8b1107562f3c44c880d1126204409183c708de3034a4889df0d5e4e645cc41d580120eac0ab801b10ba05c42d986a90246171400d87ef078e16242c781f90f96247c138821905dd055e00581568243157c09041c583524b840c4818f29162a120abc0090756166c0ab81c5169607b40ea89ab01ce082c4069175226e23241318af90a0643545e64263abfe2f1c0f690d12c7a4fbc5e490f9179507560e280090756098c2818bcd0a82055c5a581ed0b3607545e494af21e1075600483ab038a098c2818157169607b42cd86a903aa233a131c263038b002494581c4846f00243da875324ea210419e92df250d071600482370a0607140f981570b3632e486a88c922ea2f744cf9327156d08de004928b038a07cc2cd82370702082c8ba88c90e760a2211bc1570012071411b82cd28664c9c1448ab711ea2ffa166c46d0076542414442378d5216cc23681f30b3616dc5418ad916ca29143a784d706c62674a19803a838b055c00481c5059a140c19193272516305c11b8c0886472d6c11b89ae859b) (q (ReplayFast.packedGroup 6 0xc8a321ca392d8118f651c93d08c3f28e4427461d94721c4a30aca390e19184651c95ca8c1f28e4a77460194725c822fcca392489178e51c953e8ba328e48c845cf947244ba2e5ca392361170651c85c08b9328e4ae645b99472501a2ceca39121d0e3e51c838e8b3328e4a2145979472574a2baca3911cd045e51c81168ae728e4338456b94724d0a2b0ca3924b1150651c92848a6b28e494c4533947248b2291ca392491146e51c91fe8a3328e488c4515947223a2285ca390c2100a651c80288a1309b434d800b16b501a651c85350a5e01a4473912d005113f676f8ed109e2395a27bc00d205913a612582472aa1138e2bd957c897b28e41259510896f056c06494312a260d1a25ac463229e1252187c375061d12ce1de8358876f0edc4c5940c895b0d6416f9318894700347cf4481a87659da0e2c3770326156492791fb06860714697914a88ff0af467c4473801a3afa185c2dd06150e461ba839088df0b2481690310e62409222dc00b180910e600a8a1a883f01c43fc441b8016270a20cc0ef08ca176a208c00b16751026204813d028a3aca204cf05029638ea1f3c9c70f7608ea1eec15d097a159a0c8c55903210f5e739916d1acd0efe89f81be83230644b65417582f645da047d10d22ea081c239894a804f00440138175011d0ee60938be486bf1d6c92d434b975e0d2a187c30f06bd0eb637d9186871b0dcca208d9086771c1c3a54337868605d41a04331875a4e82196c30f067909e61999264848b09e4122900307ad0c867168e1f09e2373213cc2451bca09e46f742459c06400c7eb41c5868607141a241c78a9a0674405847e838b0c9caca415387aa142a0a8c2d520a104ae2af8242821b232c90788c922ea231c89b81ed030606749f79689040d020e00687c0804700347d24015802a020c2818153257e008a012c5590f46138cad840238256002c00a80830a06054c012802317950096095800b002a020c2818bd102a60094b8b88cb10f623044648889099e0c8437f8150802b043498f810d001604ac00a92b117a504360868083257e054e00a800b14460ee2086c0150256020c0058bd3004604ac0058bd1021a2a74b8b88cb10f623042c9801517a6020c5e584cf02a327a44f281c721ae2f1c9138b80821b04ac005801517a64c2c041402593ca26dc54e4015802a0cec2818082802b020c0868881004a020c0a9855f021a166c0058015181600ec267967101d25e0c46388c911a203fc44988890fea18040a882fb00ea07145cb4015804a435408683310eb20914041815303fa166c0059783078603fcaaa80e7066e135430087c505f601d400a41c58ce60cb200ac1fd07865554bc180ff119222244638893002a157c00681c50746055c5ca831529de0cb219bc0151802133c0e2977d05f62e4a198c79700160ee450a90d5119244341984245821a020c440846d0076009486a88c9221a0cc408685b31c421d640a981fd010606a42e283372f060f0c07f81292aaa039c3e280750d52091469084630abe27244e696770c965b0219bc5b31c42020c267800b141e071a198c5410f2e020c2cd83b9049a091c1984153821a020c44080830676140c012813900160efc19d859b0b9e23248ba88c71126005408680832f0603fc19b83dd08120e342cd85cf11a21fd407380832f0603fc0a982fb025e0f0c0fe83e68813002c5fb8c0107da328a1eec0250016043409c83bf0676166c2e788d10fea039c041978301fe054c17d88c7112604bc1e188c922ea00540fe83dd07ce4904af143e78eb255540058b91001a27243fd83a505ba2ea21eec0250016043409c83bf0676166c2e780e701065e0c07f88c711260cdc3e28bf70e42273c3a3438d9746578a19dc10d0f2e0ee41e18325801a3e0a012c10d010622040868083035200541928759004a0e32192c10d0f2e020c0058325236a24fa012c013004a3282086c12b001604344f289e9038e020a086c12b001627943cb833b0106140c1ee812b00162f1c26b859b2b56232c43d88c9221a222409c89e713c6020c5e683e72c762f2446a80e90b2e4f5c1f68b810dfe05ec0c2837b021a0d0c07c96bf28ea3ac21f3c12b0016020c2cd83dd2b5627a4465887b178e2f2c966864917010f76095800b13ca0e363cb838d25620ee619285c70f7a0cec09c8083110200540e3800d00160efc856433b864a04ac041800b17a259ec19d43378016302c01d93b917f10c9604183370ab206a4005838d110246d400a8aaf156a152c4e4856307822ab42638324866f04ac041800b066e020c005838d236a2ad478f8ab0871b04ac041908b13550e2e2cd8ca6866f0e345e94289af36314c2b5412b866e04ac1dc81f30106002c0c98de1051224fc7b58a0a866f152c041859b00160a241268247142a233c464910d06630ddc11b4289810604ac19b81c78242197c0d483c7051205c42048537013e3d42095c3b90106166c005812b049a091c49f8a070a9257fc464910d06ee0cc411b8193142904ae0958083032615641bb838b0dfe493c8fd81c687170ee40418503119e232c43d88c100160cdc277936326ca2ff432484d7244e2e6a0e3d14b068504ae09583dd00160e2c1dc859b263e071c2e688cb10f60f9c4bb8c1517fa23544d943e7801600eca8d8c06838f002c4cd8ab1155a361455a412b8016) (ReplayFast.packedGroup 6 0x449c3668055246e225437387bb004e08c4119800b010e2c545858b1318662b62043d1270d9a015491b84c10a4a12fc2bc88950dce1eec0138231046605946f5842908d2021c00584a106e6050c1f080e104da13fc94f8076810f08cc118800b1abe021c125817504da2b6448580770a6a181a0bac1ed02862c5458595c71625050e32a80dd0aa628bc03b81750c0d021e1b5962d06cd009e36680550dce1eec44a84bf08d216342bc84c1085248dc6f591270496009c043836b05e2002c5478b91172603dc2a78789010a2ba4117947902862cec0bd8581172e07b4a2e42f186de0dac125865526ea08d41789479028605ec866813b156e2ad455887210cc60cea043c0270d9a015437387bb097e163491b8deb224e006c005937505e2021c1b3cb9d17362e4c6198b3a85e326745fa8bff18662ff2043c08713de2d6c60387430cc6153c4b283af03160ec2043c08715062adc6198ab4810f021c4fa418b861a227a0a1c53928f206440c540278d9a015425f8469098210a429b852504960bc413283792d8a009cb16804f005104ee09d878902861b0c6e242f18d9a015444a84bf0b1a4dd411a413b82761662099ce131bf20b4c6ef40f79722134c5c940558d9a03dc16e82e1024e034c12582f10d0e594c02a93bb0b56118435385390a6e172c1cd836880ab049c07b813505ba04cc02a823501f2006c1ed405581f2034c17896530d0e006c4e484bd175201549198df50d5a18c454a800b2e92160202ac18f01f206ec35686310c660d0c0ed805485e3006c73983d701f201349ad41e58e225f0207bc6cd01a603dcb2986e103de0b7417082f10bfa119ca1086750a7214dc155836682ef05dc1a240f78d9a07bc17081270266034c00d82bf01ee109c0f286ad0f765ef43ac85ad0f1e14941948c2c83cb1b340f7801b049607942bc857d0d8a14ca0f2c6cd0dc258dc099812701ee0afc0f782e10036092c0f2858b113e0ca425c8083097912e600d804f00a6567427880051561079609a812702661b3436291890976172c33a85250a7215d415585d9009e079411a41ef8c6a07ba213c24b277616ac25c84610a56109c31a84970d72014c34540f78496012c07b85750b5617042e891490bf11b9e26086e7097d01ae064806b00511bee02c882d29011b0e44e89388d7b0c341bb833c823b005455940b985ca059a032c065023a02e2032c06100c91a8e37d87648cbb2ac455583ed155917162e286de8caf16d455884d5099230ea0a1c145027e36da09dc14302751666ac1814d126900ee005803b18250d461a882f48a471cac1b444199eee398c09e8ee687c32d743ff8b5887bf148ca53435186a20bca0c5c18b00510a2622c865d0d260a2209dc89d2b0604ec751436d80162f3a177c2c303fa1a8a04cc5fd08c6166200cc12300321aa404c816509321f8c89f835b0e45026600c82470d52048c1f08267013218ec17787550ad619a4518836c85df006404c86a902460f841338489048e106431e85b30e120d6c212914881330064354812307c2099c12384190c7a02640af85b3092a138c2318223048e0cd432186690e260db2133c5b3227e096400684e32a91088e00687928133048c1f082470132088c89f95bb0fd10066177801902460f8412382df07be18f417486a30a2a15f42c68267227e56ec24a43df81de07eca5c42ef848e048c1f082ef003e07ec32b42ef80321b041ef812305860f1c17743df82460f8412381fd07862ecc351401982460f841ef80190d7a059415087ac8d7b048c12383e107be026400c8231045a03bc31e86bc8133059c07780988033091c09183e107be006436180ef013208c4392916912991c963de86e28d87048c00c816502ce58dc11887bd0dc90f86025804502c90f7eadd825903df18bc3704099835e2aea00cc12307be006436586e107c2321200cc0f101de048c12385c50c6a124cadd848b01321b5c36181ef0c96146c27587090b22006410e8aba8133091c31a86a10a4656ec31e81230e4a1c9c04c87a70b721b9204cc123048e1c2400c809900e651ec55d47278246091c2e282a1054605a4372821d0f4e1c242c8826f09d619b2392d3dd0d450f7e0918165008a58dc36583df0dc20a84add47238166452238fc6590a151c56005801518311c4e33496648e1b1ef43f247098b8a3dd412380290ce21c22385c58b0af6012c384c053092d1c1630c843504311c0eb3486ac8dd7059cb1a81648663240c2b2885102f6244419846df836a4dca367c6ff0c210bc6afd82f088df334401442c5808634fc1628cea88a311440668d6687c70f8ca1c846f21021cc485743e3a8720f8c82141df867e18e468881de822f03c408b44f19e561e2c16a8f3d214213c485a43b7a1523f84169905083ef07dc1db423f9ae608fa35dcfa31e9a0b4c7b9447f947211fa096ca390259054e51c8152804b28e401243ab94720eaa35cca390eb91a8e51c87b0824b28e4092419f9472067a071ca3901c51a7651c8cc08d2f28e44a842cd94720b3228eca390a391a5651c8962829f28e40a7469194721a42345ca3919750a9e51c82a680f728e403d467d9472318a33dca3925e919c651c891e8cdb28e45d6466194722ed232bca390cad194e51c948c8ac728e42b1464b94721c92324ca392665159e51c85668c8f28e4a4743239472))))) (q (q (q (ReplayFast.packedGroup 6 0x7b44b785ab00360ebc4c1835917660c340a196a100aa1bfc383840700ee33d4308811f0599015657485a70e86143c3b680dd1236126c24b8815227e0824ad7817b0db60cf4ae1836b0cc6244c58483fb00ed004e00296bd0b560d2c00d95e5133e2adc49f8ab503da06b41bb833113560c34009850f007203741d7839f02860c4498c849b04e619b2009c6ff0e0e07145584005800a37d41a596bd00b6481c0058013161e2c4c2cf8707162a1c843a193791612485c29f8527190e198c0e78ae88027002c00293791bea0d2cb5e805b240e01dc009842723422ffa009cdf500ee4de409c801b010a3e7c6e984cd00ca0bfc8d08c108023002c5fb40058022001402d9207003604e441883d90edd0046002805b0b56006c2ad937700aa0794007801300220ffc288817f2cee112c2c6848b008a14e4bad801683cb001402d801b03ca04e4079883083cb07ec9ba417f801e05fa09dc0431a7e0b246c54055a6ee001402d85ab003619cc36d8139027632141eb80550a2104ee224813a82ff004c0088480800b016c1109207027216ac00d817f2952001413d812103ca156c9bb955101a6087c0f882c2843f092c2fe86050d0e0a2a0f8d4a92aa2034c125817107ae020c35386db222a1ae20f2c1392952079409c800b04a507966dd8ddf05a237e2090d13f2b761262002c13900b605fca54821f0436088409092070b56006c2df84e9000a0f5caa886a70d420b7406982e52ca604bc28b84ed03ca175436d82b5288a0c5c44f86df0b9d079600d84e90b564ddc3728f930cd2227c18d866c800b04e402d817f29520884903801b000a51141ae937703ca016c903817f0272006ca54800506ba0184110830f09790796b0e8a0882ff016c10d822102fe0794009800f06965af409c801b0b7e07c418286a10cda13ac0aa801722b61a8c37a84b682ab012c0aa43059412544c6b341f180260e7c1d283150e1619b46b341e5802617fc2f98b2c834b17fc2f983f882ff016c10d8221001e004c10f85ab003606940a1849b0d4e05fcb2941a580b6086c1108013043e16ac00d804d02861254353916902ff14cc186816282ab011400241218aaa0f04273805b027216ac00d85bf295204840aa95512706121c504415589ce16fc2c8801b227a04bcafa8614824304e4a54805b240e16ac00d858b0fc6125c35386a107f6511409080d305860e740b186b882430014aa8405b82aa016c09c8121004e4a0c23086c50b56006c0bf936f092e55448a481e509d219b20bfc4612506009c0bf92370aba43bc2d5801b295210fc026804b092a294c36d87c282ff157487784610d8a16ac00d86bf0dae43ac24d8d672b0218ec8a481e50a15055602d9283133a016c230897300b6009c94196bd00162ffcaf984b3178d048636682351b55019623085ab00c9037e363851880b7016c06f800b02aa04e4b5e812102fe069417e91bb162906961a596bd03da002c0d28c170a8a06b41bb800901ce1392004c3bd061a4b44b808008834b5af400597b517fe133420b854f035a25742ae800b063a064c1bb88f10486053c1f5807517a610eca6a93a082ff002cb5e86ff0e0e305cbe082fc8243016c06f810902aa002c09c834b0e42234c0bf870705fa048437f800b10425f044098bf90b260c143f896a10fce1602090c6ff23ee164c1bb830d02420ef434e8341095a07ba0bfc05b070a055202dc00b2d7a006c2428b5d01c2268c390805b16be5ed418e97c10326267437f871111e2133420b8a3107d605fc32d80e71d7e061624886e082ff153ca67405bad7a1214070800b16ba0d2c0aa89a1134a06e423687070a8a13bc27087210e86169c073886b11760834489850f1222246c48b817b030a05fc1b5856f03e246fc457941b09e61acc358861900b6538437486f10606002202dc8932496501402d845503491216005815502720bf44828ad885fb01dc11a8df481bf0554242800b01be06b446d8c0b05fa25745e58377063a053a06fc00b027208d45868df501be01da242d6bd08d3002c608415586960bfc1a5826d02aa042409c96bd0696109c1d393792be608d40058a1f17a20ef44e4812123360d641388457857a00a2213c00b17f905560aa834b04d90556005810906965af460e95f317a25a845cd82fb02a90c161828bf8883b459c89e85f5122910663278484881316740b1425384a61b421f0c2e30dc10ec66758d8b05a634fa1bcc5b509a62fe21b4cc0709a62ff21b3ce671f5e052c7be418b88123a7477c813f2089049688f85a90aba064c26c8377024a062a19dc419067638c40a58ee286770514ba342f18c563ddc77381411ba907462eb81d125b5062e0c981912ca905d6926841d231d009e005802680ab16349ba40278d9a015425f858d26ea1b3402a8895246e12fc234802710321b9c3dd868f0af213042928deb224e006c0ba80e116b609b43a180ed0a1223ec76187030c4905d63668055246e12fc44a86e70f7611a401388190b1a13042148deb049605d45fe854f180e03b40c58535128d062e6038bfd03da2744a008c1511ca3b2c0bd818309a606c45898561156905d60f691270d9a015491b84bf0dce1eec6f5817513de2ffc07690f10d3620442d188ab12fa305a0bac1ed0caa115c00d8087075e050e0c5913c810f1c843a185bd279e438cb578922804f) (q (ReplayFast.packedGroup 6 0x5474bce83af0dfe0dac4ba96dc824b04ec1be808700371eec00d408782762acc08e8a83010e54245584087953a2acc09d811d1506166c9928ab7010e1d4c0f9893f06b61cec46491752ae2180487886ab1559021e5598a9d023a08ec09d8553156a0034b8b9101119245d4aa182d51ee5019e54e8ab503e6019c559811d0476546c9aa8cb880cf2a7410b8345150606b455a85a703e624fc0028aad1bea04940338aaf1006116455b8985010d0d1649f80e3845e038a10bcab5153a2ac42a28707042e2adc97d870106ee117c1c94217956213843a485a703e600148938aad155e2dbc10b4331919e2aca193c5a501d226e41f4817b110e2eda191c04519350c764c6840b082104b609687ae8637012ca2b407399f601cc326973086331d64346431597ea13245fb430f90b6116a17ec6cd026a1302163c24b057e0f7a135c00501f1099e63e8d111b7503de07b8a8e84a7012c13342258476088600a8b98842702fc1298788836f5d2c26b9454832f002c50f413b801629ba075c0610051006e09d86a5000a0e0407c92d7003603acb63865d1d7903ae96b800501d504ee0028aad25ae266c2d6801b0f1a1e443ac89ab03e6084c38b8ab0808702740144037801a00dc1358220806f00dc09d852b0a42114c11084e728ea16142bb913f036e02d4021880109361dec8778224827700dc11084e70c7613ac38d4037844200dc2f48221006e14ac290913f0552114a01bc19709ce0884193813b082600da09dc4ed032e0c3411080530a5a14bc26f813b227e26a421282e1287d09ae339913e8087139c021813b082609aa0dbc52b0a4259ba0cbc22100a6091c276852d227e065c09d82c7036e32020cbc221068a44fc02984e709da14ac290841304d6010c26d866b08a602d40cb41b7819a06dc01442cd99020b1e2f58d3e8517003469f4037801a00da13dc00d0f3d09d6021826b99020b1c69f4225847a331a110c52b0a42113410fd6370895082e27b82c720a5082600695ae840700341ed4177a056217c82840d18aea03442cb8177040507c6346859083cb18d40efc04f04b107660ec961683ab1a1c43041cf925a562c6b340998bea02620e5c3bd09590726125847e834b180c0d241c580661c120d0c33503bd01ae124806a83330ef47c185190746055c18c850a83231d4c3da8348831b020c191417f8992144a0b8c35f0341053e1de82cc82875b1ca3a949b1ce5004e09a8012822f18d431786dc81d71c5c3224067832616a42ae80ea80cb13640d683770322053a02dc55d045e06a46fd83af02e901560ba83af26f500e62fd82470c121ab46b340138d9a1b9a002c0050072004c02a805b23422ac467a81b905fa019434a89aa80cb001401c85ab0026002c02a805b23422ac42aa83c1127e06e417e96db18d646fc555941b09fe0f1c3578a8f04ca4e64187817080b700e4005800506962ad201cc0550016004c0dc85ab0696006c01c806500b601dca968bd1061a0674b6e83bd145e12bc44f94f680b70d2c00580650026015401c8a1f0aaa54b45e88bb319ea0c3449983c100b5019602a8013037201948d0807680cb015401c8013033a1c842d580950e8607b487183af12421554950821100165af41e08cf500ce01941ba9775022e14e42ce89970d421b5c36d944f0a160eb492d411786ea5dd467a85ab062209d4285866d08c6265c24d80dd02be143c37f915f0c2209ac8ed4065883601944c6406787820dcc27f9229140e01945e3403980aa1c842d5800b002606e41a585bf00ce01dc2738555283209b44d18cf500722cec1b984ff133a48a41fd91f70c8e066425a871126e6142a01cd4190016004c2a987430b4e1c8408b817b22be45e437f8917007223041d78876822f15541e089a32d422d2cb6d88fd237e1bfca0d93cf22be1abc1d7818d07724e62033c00b069625ac02a91a10025019618689331766016e204869080ab0154b5e834b074d0156005801303725af42d5805500b62e742d3837300ca2d94890941917fe072403b406586e6154c0dc85ab22ee24ec0bd80771bc2155427f8bfe80b7002c00296bd156d015600580052d7a2adc0098553001606e4b5e8a230b4e015402d80e1033a02540f6926f00ee019437f915f02f60634a9388f300ce01d41d780ff23b60594135867080cb002cb5e806511fa5a845e940658aaa0f0449084e7002607b41b585a72d7a002c2d58a2302f607048af88f10e22045c3b585471236206c40a956104160ebc06e80650dae1b6c336944f0a7209d208bd6bd001616ac511834b003616fc349806501ba057c24484e5026637e41c782c9073237ca032c9970f9606c42b385e280ab5af42d380130aa606e402d80e122ee24ec02a817b2c0201da02dc0130372006ca0c801900ee060c4a9820d0d2603747394055ad7a16ac00585a70026154c0dc819d012a45dc49d817b00ee37845ff80551182483c39b81cb086e0e4202ac1ed0b4e288c40e8811122e4fbcab0820b27421dac3b680ff075e03745e986930e8205944cb808307b9004e00580052d7a0d2c009920714de2c54589896f0462506400c9217161e14a43838701122600e40bd836b075e075411281170f95004eb5e834b00262b6458a8b130e8607b42d38055279e00e4491870722ea469c255807680ab00140098ad906962c4cb5e8b1514de) (ReplayFast.packedGroup 6 0x24e00681210dc2024cb1b8e728243003401782df0fe62822017c00d201a00bc70987f3001a0484850802d227e39ca090c00d201a048400690af005e384c82a823f1e1605640ae80b9141108fe00682850c32190421e8837117e199421890a882430034806802f1c26022c0908d670dfa39ca090c00d201a00bcb1b8e12805f0034017828320a900be006802d024200bc216823f2142061c85784372151061e006808b2296061c739423f801a10cc8544121801a00cc01890a1227e3f92017c00d027200bcb3c90ae805f003409c90550df60b1a016c00d011604e413b802d1fca39cc01790af0cde19cca2d90a92142189c01f81211c2610cc12d815b1e16015c11f425b801a3e8a090c00d005a0482017c00d005a39cc3f9800d0cb600bc785802d1ce6359c06690550116384c15a82df21660e1c85081c5809a03ea017c00d005a07d4739402d801a022c09c81c51c2600b485783a5053e096c806402d801a0714709802f14123b0c82a8277011604e433982a32296403485090a902ca10cc172802d21660a1c3eb43a5801a07140178a090cb60dd415b41c5801a00bc504905502720a84156900d215e002c53b8f0b05ca1b82049c00d0fe500be006802f0fe6384a017c00d077642bc09c802f2142071421a900c805f003422a83bb011604e48a5842d0dc200bc0498f0a805f0034857905504ee29dc806829f05be0a0401783a4886b003401983bb215e10d422a905504ee04e4370828105d63c2a22ac00d07764154045813904b6403414f9081079e465c84c425b801a01d4857827704b619040e2857f056e428441b914b117e10b419a86650c2e42d21ddc00d20aa09dc04581390ce658dc15181871c2640348508059006642dc36c90b321525204219882c858f42cc36c90b685030c046b5825c8127003404580931412359c02593fa8127003482a8277011604e417290b305ba40344038e130dfa057473982ad0171022e0068139000a42dc85480931fca0b1c70980310776115414081b920aa359c14782190db2022c0fac15b1f45022e00690b31e16015c254800781161f5c3ee87c70fc222f441f81f5000e179c180900d076a117e16d909888ab00340498e72877700340498e73001a08440498fe5058e384c01890a9216e04e482a8d6726620a3c0ad8f0b04321b6485984a90bc2001a10cc00d006242a485786e1086e186c10c83ba858f003404981218fe639ca049c00d0032001423681390242384c049913f214212646428281215e06e44bd829d20a9024e00681211c2600648548005216e11b409c827720aa0b1c14081b908924284219897b012642bc3eb86d905461f1c85994812019112612380f101de1f6c21dc6731a6e450497081891c350b1e0068121000a362c6c78a0909321f2c3f1866702ca014c31d86e12cfe034cbaa85af06b607c41638724824300640028121015e0a02090c00d008a1fcc0904427801a0a0c2124281801a20920c0c00d00b60604414425f8502097a212c2dd20190eee16f900c874b0f8c19f8f3c8303003400287b90702567a0bec00d074a42d2082c00503a904062a6800b1f0e218c97b817d03020404082845510aa0eea208c00d2b69102e006885687b7003411d83da881300345234407865e27c21afc52d06bd10160068d948803003485643ff809652a21fdc00d1f410fe6006840487bf003452543dd801a225a1a6c00d1ace00341e580f9000a0334a1880f3068e0d0c026834d09c64abc3f483dd078208f43e482e50dc6592c3de43dd801a08ec35d43d9801a359a1e5c00d1ce50f0600686ba8643003439e40eb808203240754295852a0c840a384fc876708e400c823c8573149ca52418d856e09a415c82550a32063201cc24b00710eb61548d1083e344f40f84113873207c2003c113000e04521d2d05905aa3b1a1d1cd67141231f4642863907c50e76164902d05364092105c20b1d810e4e51e8f7287233e8c7b982d51cbd0e16a3a937922910df63af868c817302e4370437585ba05921afc52b09d61c7a1aec6af09610d6617286ea86970054588434583e6263a198c3cb036a148a01ac035151d072600681fd0786020c0e483a4864f1324193421781ae44ca09dc00b173104c69ec894a824b091c1258d66823b5ae42c8406580ca2ac4004805b04764d5400d40818c921e4a032c01b00122acc2ca8ab700ca2a74992805b150501960048ab306ee272449f8015047601940c7939708ae12ca032c30d06ee34ec1de96488013016c54181ed023a2ad40928a9d00ca2ac400d81ad01022aac2a183770011047602d81ba8103016c54181ed035a0ddc0328ab10a8a4b5c55a806700131c1c00440658036140c2d4801b0aba019c0c980648037006c02dc11d00b624fc153405b80b62a74098811d0102049202dd2b1023a085c5588131156e2ad402d813b03064a7c8c7836b075e0eca10bc21702622ada10bc11d042e2a74900813b0aaa16a434a87192d4233dc54784011231085e3cb811d2c460492098d6bd0239049655a81f3156e1d3c002939d155902063dd812502762ad49f289211561006e5418ab70e4204eca958a9d0aa6006c55983310b36218c46580ff1182483cb508081151e2ac41b9880512664bc4a76899b029e05ec098401b83da2adc0028aad0036571c55a4081830606742778b410102))) (q (ReplayFast.packedGroup 6 0x20aac2d300010546398818a8283000400681511d7d04f600682cc824300348414115801a416cbdb8ec88223003482d410f801a429a075c01517f5036e35483d8818f00346cb40c5849a0d1a049cb9d00ee2ba42d086230306511a045c00b170101f6006884880e30034128405d801a3e2a024c00d198d010e00680430d2656bc52380cd0092017402b80fb22e61bf4026824500e223c401386e5089e1abc0058b9117262e5c03e8b9480e3003402e95af0086291c37e824500ae012437284010d9a01c2036c35f0b21015e0068043148e1a1c31486ad0daa017402495af22d2033407c917300da1e1c02b9233248e056c548814e80af00340218a470d0e18a4ad791690092017420080f9019a1bf4122824b00ae193446b8071801657aa036c00d068e0e5438e82f680bb0034ad78a4722d21a1c12580cd00860174314864f00ad01760068a4705be1b92024c00d2b5e291c8b4868704960334021804905be09a402b86290dc9015e356850b22e61be2024d1690d0e092cacc86fd056206cc1bd86ad0a16352402486f88087015c00695af148e45a4249848b0d4200346cb8a47000a10141cc800d2b5e010452380cd039a010c7d24057801a56bc523916909160cbc2498005080a0e6424886a70d42015c078805d00460b74bd64057801a0cbc5238005080a0e6412595af019a01b40ff8057077203ca036c00d148e092c23685cf0d8e10648568feb1c2e429485c83f5201d017600280f10046466c11e4057801a291cad780cd01e605a4021c00d148e092cad780cd02b60bbc3308238800f5af400340318ad6146c3de402d801a036c82d401b801a09f2004c9c90085001e005800880030004016800b00e1000e006804b00050006006800120aa42a40a58ec3028a3c2c0a68e13000a5772000c00d000242cc82a90a9028a3c2c0a68e131f460bb484c802d216e1d3411e823b21020f3c36c90af0536088405a806d05fa06da001c2e51acd000600680012152006c01886af005a1b84371963705463214709913f1d86553c13190a08003003400d80310d5e403482a80010116015c7098807000642641e7908105561b82001c00d000600c401682e107fe2822001c00d00ae384c806808b2152006c7858d150fb219fc00180c5205e001c7614057801a4034045800120aa00c43579637055242bc84080932132017478582f30576015a02ec00d00ba0b845044093879e097a02ec05d0061022e0069055215200c4016814b028a055476194a91e15000600690552152006c018802d227e4284045814b028a05347618f0b1c26099c18d91cf190a184c236842d000242ba045c00d006244fc85090a920aa006c35786e103de58dc12c8e13005610cc37d407183020192035c00b100d017601680452951015e006863f003600c41278d891b1a10f402e882f106620dc3e38843117e216441d8731216a0cfc79e832920ea05b442283090bca17bc376960b0be21ad4399841703ee015c4598875107224a416c8d4d027a0c0202bc1bd0fa1006e018801b005a20040068057210201ac357835080af0034018801b20aa09dc14d80928037003482a80310036384c03890810536015a038c00d0062006c709806b1e164154761813d001a0cd47618277005a3444199913f09e22ac41208380803700340358f0b20aa3b0c09e8a0904ee00c4357802d05320a741419081215e4034317864f05b65cec17c86b92c960ddc00d406b801a00c40388e1300d641542138a0880d7003482a800d0096032413b802d1b16363c14c829d05064204857900d0c5e01ac327833306ae0d540d8867522361fa407a4071801a00c413b807120aa032412380eb0116024e64290ae811700340168277008a590c03080bb0abe362c6c7829b050a420480682e703b64f843fc84211a9501c6018800d20aa282416e900d050a015eb1b90ae80630034018808b1c2500c60069055001a015c6b38425001a015c7398fe5051e42a40a68031005a1bec21994372141015e0068fe5079641546b380931c2600c41478007801a41548548f0b028203343578d8b1b1e001c063908100ae403437d8d15086e10cc33b90af21420b0c038848f091220aa02bc00d20aa42a478584a902821abc0168057246e03e202bc2a51525001e00690a90952050402b8006818f003401681c128623cf2049c00d01170f2c020802d07ad01c6006878280df0a0c02c85ec805f0a0c37d402d801a415400680931c2601bc85090a9086600cc017802d027201c47858165018e022c85b40c7801a384c02b90a1215210cc01990af089e1b8414e825d05d20b7c36587d7213240bc5d387e1018e0a041da810e8117003402b86d9216612a412d825d0fae1f7c3ee87e1117a229441f81150222179c26e8301018e5bac1e7845f205d01c60068093005e07d4090406f801a061c857823f009a024c709802f049200b482a829d00de0a1c37082eb05d20b7c3658355069e426428a839f277a5812037c00d0126384c0c3823f005e00b404581391b1e0b1c038806f065a3f9410c8d66865b452ca3a82b91a850b1e006804d049244fc6b380cd00520cdc47b832c830f0034045823f009a362c6c7802f030e110c223802d050e1fe412491fd001a00a406683a2850f09c4017425b801a0a64147908114823f9211fc093005e048600683751411) (q (ReplayFast.packedGroup 6 0x17540808bc72d4212cc94b8695006a0efc05f830a82032aac0f987b917fe16ec3a783c7000a1eec55c8bf5062a19545fe801108b210f4bcc409381162d64bd7808116121eec5558bfd1bea24145fc408b8102022c5e3809301ee4a3c5ff40f797fa07b43a18005273a2fd2049c0810f7602040458bc70eb216b458484170dfe024c1a48bf8812749f41b996d281172c24a968bff2d7a020603c80eb0b362674040808b178e4c949458bfe81172c24075899d033a08e403c873b1196483c04a8aab2d42364401a408181d608e45848bfd01d6267403c873b119245d404a8821155501e60058bfa80a3292401ac00b00f200d457480510276233c46491a701022e6c049808b2a364e84b7d8b970dfe042a049d28f00f10206945807980a2088459d813b0b362e749928b81006a2ba40f6841b119e23248ba80791736587c1d784b313920c3415e88210a822a3a03cc03515d201441108b3b02762e740d688cf119244342a5859b264a2e0420d875900f22e5c1bb830d2ae208dc1de867b02c6111c11281a1010101e601a850315d100d60288221167604ec0dc854d0e764bdc18388c9151e45d40868b97006a0c7407388212bee2e6c0bd87170a0e44fc5f040358a9a2a3c4318109172a03fc4e089c50f2e066c5cd845d172600d44bb810080ab0674267937d29b5014602a800b01ee2e5c0c18051172a143c3cb817517360fb400280350372160439093e5253e463c0498b8106d60ebc357830d094201e207bc00b00a22e541f68055037237d411a90f301ee0fb402a81b9001601445ca8df5046a43cc109405180160fb40028b93151e01540dc84c90426002c00283ed02ea01540dc841b0ab608145cb85a91bea566c11a805103fa07241e181570ec2183c38186e119fa28c2028c00b040a2e5c0028b9307da2a3c264845902ea2e6c28785bb011610f402896da840b002c0028b9307da2a3c264845902ea2e6c02a818300fd068e0c1880d040905d600583ed25ae03dc02a81b9017e2a3c114878881ef001407b405580162ba42ae805518422e6a02ac00b000a2e4c28787430a22002c574822f00aa2e440028b930a1e106c27b8b97035208bc2ae872102ea29941d7836b03450156005800515d2157428792d7173611c4b828df50afa2e5c2898b3b03520152289c50f0e86002c61a8b9288e3002c28792d717361d0c0028b9315d208bc28843ed801611c42d683ed15d21eecb9743ed801600145c984710b5a144c59d81ed25ae1eec2eb8b91124214fc5cb818307da03b44724513a66e11c6002800b0a1e2e4c290851300162e5c5cd87430b7616044ca87211b4e2e5423881f31e6a2e02238c54509c2169c005847116de240445387392db2188c1b58b91191a2ba2290cdf50a27143c0058b9b0e8608c4288cc351675143e00596bd173913f61f6839e89ef16a4b8244f58db60da2279c281048a10cc1dc44f1808201141e5447b8afa07f407e43d78472080a1c7c75f0eb21ef418d43798796459c1ec436987ae061c2198400861f0c3c26a84f481730f2c05c849283ef124c15d83cb000a1ee43dd8369028211ec4f7800b180e07dc2848231017305acb1b80b883ef1d0c390809503da07dc21585d30baa2f245858773033a01dc87183bf075e0e3a1b4c005070107be00387bb000a124c22a81ef0d5a119c8a593832c7e117c00583690e0e0de2125c2390725036e123824b01b50c6e02181558222055418d44eba27e0ccc19a84da89d331641fc439d8a7214ec32c400d801a0e7201cc00d00710e8e00683a2872700341c94391801a0e421f9c00d07e509d60068274841700341054125801a04921d8c00d07610b0600682c082ef00340bb411d801a0472040c00d010113960068a10833300340cc41cf801a073a0a1c00d0285137e006876e826700340994305801a0c12162c00d05891146006845089bb00344f643e3801a0f8a1dbc00d076d136e00684f089830034ab544b9801a1c3225ac00d09d1005e0068016896300349574257801a095a130c00d04c1055e0068156895f003441844ad801a1e5214bc00d052d12ae00693408943003444f449b801a1f9224bc00d147512560068a9489270034504437f801a0dfa245c00d0c2912160068c78890300346bc447f801a219a231c00d18b9118600695c288bf00345154455801a5542223c00d24ed10f60068d80886f003463f4435801a3a0a213c00d1d8110960068fe2883300347634417801a1e3a1ffc00d1d790fd6006907a87af003485243cf801a35f21ddc00d1c190ee6006904e876b00347ce43a5801a40221cfc00d21390e56006878c870f00343c84375801a428a1afc00d21550d460069056868f003470a4337801a3b12196c00d19d50c6e0068fea861300347f342fd801a3f7a177c00d1e990bb60068dde85d700347ec42db801a350216cc00d212d0b360068f3a858f003462f42b1801a414a155c00d20fd0a960068ffa850f00347e64281801a414213ec00d2015099e0068dba84c7003472f425f801a3f8212ec00d1eb1096e0068de884a300347b9424f801a374a126c00d20f909260068e9e848b00346fc4241801a3bb211fc00d073d0866006902a83eb00346e341c1801a3b920dec00d208506de0068e068367003477d41b1801a42c20c5c00d201d061e0068e1683030034786416d85aa) (ReplayFast.packedGroup 6 0x7601286d50af212ec21485ad0db601a4a8186e71242057400e807303a65052039c2ad055e01cc1a1401d804a1b6c36a86e7000a5774034815d0af212ec21495030176011400e4073855e0ab4898833c8027009436d85d70a4a004c46b81d080d3177c96d852513c100c646282b50069009601291a9002200140348031003901a68a5840a806300948d480110672102a012c0252a0a1b5c135815902be2252012c0252a0a1b5c3dd85d50ba6007425a80050b7e18d402283ad020a1ab413a868508ce50848a784bf163610a410d81d901a100960029233004a177c29294210d5a18d40214025804a18d400e40258dae00940039233000a37d40ec83670d5a1a1c22a820b075a07bc398824c804b00146d386ef0dae1eec00e86350d5a34441d681050d0a119caf484bf270605740ec845f012a002c05e401d804e115200cc09300210036002806900321244354800d0f7a0822006c053227e00643548491006201a4006858f0b0616242be80050f7a12e406b847b01fa07fc2ba839707e602741bd8025031a19cc8a44019801a1f2c0068005009a01f41ec80b9003a01cc06386e1003207f40fc8379135217f4ba6812302d2087413882f6818f0f64065939103fa0062039c00d0172007401a807d07b200c406382e500e5031e03e80b9006201344db80c712da0f02039c57d0b1e013430e83d901964e4416f81ff0aea158403988c4818f01f400680b9003a00c42be858f009a1874063803507b2032c2c18589000a1b8431680df02e65c942b0839b02d2075c6b1827f06821dfc88d86f30d21037e37083d90b06162406f81ff0aea0e6c2b0833d02d201cc0ee841e81bf160c2c4837905ae0bdc2fe973d0679031e1ec80cb0b1a160c2c4857d05c60e6437083792e4a0b5c2fe833d06a6459200ec00d017201f41ec80cb000a031c0ad80df0212057c16f801c821301f405c80c7000a003403480cb0b1a056c06f822d0afa1b84392967f08a22c641c1820e81bf0f6411c81fd27224eb2063c07d078102e600680cb259501f600680cb009a03cc89f800d0196013401880690b1e16342be800500fa1b0405c916705ca07fc2ba8abb076618740129243229102e689f800507f2057c22483b280fb001437087252cfe0d6c58c4069a35e0032018c125092212d2012c1ab0049006611c83c0801b00140848163001a18cc35086a900321b5c25a806900fa00c43de87a7034a1d7c3d387a5075657ea034c109001a006425a86d70d521a843198163000a04d422a8031071e1ef413487a72bf50066006801900d201f6085832f090d01a600c8109018d00660068043001a1aa4319816302120014123807d003201a437282ad0cd216e425c816501a61ae2034c24700d20d6425c407d801a18cc0b18109000a02e48a480df06f601f206fc673048e1aa400286e500d212e416f82b7016a037c35480050d42591c0864175904e445205cc00d091a02e40b1410d847a2c9205cc24701721c44acc866c81730014953807c80d31ea4325400d821a0cbc0858053048e058c08480050fc6003400c80b9092608e437580af01a610ec8a485af254e064c3d181f106524bb4034400d801a0424190400d82120014006809984760e42006c1090fc60434197810b00a6091c0b1800d0962176c04c864306b60cd419f832908ca19a48a480e50c7a00a4050826f05720d92006c163000a1ef4365967f0019043608483ca818f031c0864163821244fc03d813589020f2c2568486821b1294202848680f704d4084913f000a043422a80d30fc61aa400280430f7a1e9c03d83da826b042489f81350fc604ee36d8056826b44fc08487e3026a046409d86d7008504ee25a87e30d5218cc00286e50f7a00c43d39218826b44fc0848005021b0e3c00b410982121244002810d048e18ec09a813b0ad6146c3de83dc82771b1c086913f0cd2061209ac0cd06fa1ae418c86c70e4904360848491000a0f64066838f0d19042624881090762042e273803722910426244848f065e1642080c0b1002103de20580eb889e0042062c5fb048e183438d80c4817f002c5e540939f663ec42188fac810302d40084051877a458433e819919921a9c96387bd0ce20c5c260400dad7a29240068081085d003600680510c9e226c1d483d880a3003401a80510562109414682ab01030ddc9d8400d9a1e0204045800d00025bec13986350a35022e98a8a910c9e18bc285400d810200d402882b127620ea41bb800c810310bc18f833080a30044331805080f71f241134079a22200d2008c00b00f6004404581bb00f1004603c8a07054e01ec00892b1178d0046049808117fe004403d408b80f601e4045933716b1022e03c842b0115020603c91d700f701e403d8b59010228d44c88092810301ec5ac80791556039c00280f9095e11cc09a831480f701e4b5e807901ee2ffa03cc0790b3603ac4ce807b178e4c945ff872b140e020494396fb079206b41bb8bfd07aa546c0b88bf880f7020403c80eb133a166cad588c922ea281c03d8bfd104212cc15e8661133501ee0d6830d140e12cc1de82bf02c6111c03d40118102022c00285ad16b22fd42ee80130b4a2aac00880e908b21d3c2dd81f317ba03e440684371109024e0458b5901022c240498231155602fc5fc89050f762ff205fc08b16b2020404982310ba6)))) (q (q (ReplayFast.packedGroup 6 0x3fc34c82fe80df002cb5e8c190b3600442a485cd119245d40398007251e2f745e8406b8326083a033c233000d016617c803480af157c008404f85523162026d73b2ca500fe1e583d9009a04cc066803f0399013603a8002807f057c1e0402f801a1bda015c5390a5244fc10f401b822e0962004c0a90011000e01580030036013424883390c66104c273855701f2008453a80fb27f6032c067802f199e14e429884230886052404889f10b5213ec35686810dca00fc19582390f7a0f3428a402f8056000c00d849101f20ce4209855722120fbc642803f0085006e00d80030056022c008804f027603da00dc0030056001c26f80f70192544c09d4003805e001c000802b09be032402b951329520c14099804d000605341dc8351120e0b74434801b12d20a9202bc057085a00ac017800709be032400082810f120edc17d82c92862086416682e506be0b7413e8059290220d441b87dd117e373c1b1824d1482043a02bc02b005e001c26f80c90022015ca8983b680af00bc02b80070056137c064814d2a2604ca02bc00709be00aca1b84f2806f0d2c56c403380020a041db82c91abe0862017c02b0066003401783690636013c008402f80660034015803f2aae00ba019c02b006600dc37186e10ce600fa01bc02b006e0f6401982df0036015caab803480af03340e24037806600ac0258037009e51d489f863b0aae09dc35b8673065e442403386e1222a14e414f82df0f46015c2ab91090a724ff49fd80fb0472032c174822a80af049440187bb0b5203ec86783e30d121464b23404f81ee555c6424033805600cc017831b1abe0f72019c04d2296031a017c011005600fc13b800101ee13cc36c82d3005e0004169801104ee04e4027843300660d7c1db8a410546093413e880706e201ba027c27702720dd417e82a300d60e92017c2ed0546037c0ad824e805700ac00880c100ae0004086814109e610cc16a83fe8057030402b8001021a0f2c2498103027210b40b280f705ca18bc371867304b20b74015804f03ee092419b802f0869013e02b83cb018203dc317810302ca19cc12c804f02d6048c09582388183030402b83cb227e040c0b286730049030602b83cb001a452a02bc0c100ae1b6c24d40c18206059402b84550c6a09d427284b501ee014c084914b28ea0ae42ab9115018205240a591550b2e14d406a84068297015c22a8635021203dc89f82770d5a1a04372826500cd05262bd86830ad61c0a0a1c4b5090e00c4029857480af015c0818143028f059417286e48287015c08180f702ca003416e810480af015c36d818680af015c008810302ca0b7436d86730222062c141803480af022c216800d0db6452c02b413f8b660c6411141038206001a09ac13901f1043612282d504cd042e11e839080cf03dc033810b021a05ac0b2800d020a11548a59475227e155c15b837b08a603d41678539049615f490e410582ca009431986d70d0e1ab43bd810502ca009406996530d0e12d415c817512c2142a096c4810b210436a7f803e821703dc00384df02065684084c00d01ed040e0818109050205241244109829a051c2394105a29600c2081c2450f12052c1334067800a03dc01a8031056e019ca3a85d301eb0cd413c40df84b60d1c3c4867903e903460b3833b000d030e0b083e5000d023627483de807f00fc068815f011a44fc07b408d990a00fe01a80d102be040c0ad803f052e006c32780f500020044b988133051e022412f8241011a0bf201fc03501a2057c081846302b603d41ec801b052e037c16f864f06aa000409c842d020a0b1c0fa82ed0f120d1c31084a906ae45941dd8477007e030a082c64f06aa00d4147825f04820cb4184816f2e7a0bf2081c0d102b600d40af80f507b2006c14b80df05be193c1aa800105b60a2c140824503660d440b7973d077103d662c86db052d037e06f80f5048a0a4c14340f585320a3417640df836e0bac14781bc81a300d412880d118b21b6c05e40d184a200d406886e107f60a1412e82df07f1034664283c0812b02544d740c7a72a0f6205ec2ef05220fea05cc4a3076a10c41fd409387ea093421882aa811713d42054087835e11ba033cdf507090196050801080b710840084007800e016c005806480b7002c02d928f010d016e02d928b251e019a02dc05b0476267c94583d280b7002c02d407b8ab60042039d28f00f65af403982ff0e2a2d8c049808b08da02e45b18c190c6e256c05e855906ee064c8a58243068613e40f040bd92b615640c98ce3048615e40ae93c08173306400884d108da27440a1839e80e701ecb5e872b126e024c0398c0c80f71b2cb7d83c92d7a4a2c23c874118321c545b18307068a06b403d83771dae0f540b88c1481271cac049938d2ade0bfa049cc01126e301a03dc1ad0d965bec1e4928b21ae11e41bb858f0eb6301c1ea866d00f6138a045c6c9294610842c28103060d01ce2cd854b05fe4a2405f892727bd01a6acd8010804f002c585401d9896007409f814b1e0500766b78f148027009c00e801307b1009637082e50925007600e80132d15007600980050d9a009c249801d223a10842ad87ff2e6d007601386cd048e007417982a3011500760028013004e124c3668247009604b400f812701e9004e00980250db6007436a95030022001449096c706d1) (q (ReplayFast.packedGroup 6 0x1a1c331803500060eb4acc864304c100ae0088043003e1dec31a802b08be000c1d6804f0e62024a027c01f001a30e2015c01f0eee12d400c801d0f7600aa021c7bb003e082c3bb84b500320074015c0030d0e18d40228073128a0cbc11c802b03920b0a015c1fb004b18d434380d90dae01b200fc02b0796007c31c8043009e0094191816501660962027c02b01220f2a021c02b0796010c008914b016a021c048804c803f010c01584930796049400e82230632003c02780b5003e0044043804d0c5e15ac3348258810f10c40a0401f8056124c00e82230632003c3aa87570796049400f862f0ae6096200fc0190056124c2558395003a088c3ab87550632003c00f8087024a0f2c021804f0f76112c29c849301a6007c007812502ca02c411c86e105c6194a043c1250a52156c2af82390ca6183c1f0404f8eaa1d5c00e863b28ea103c89f856b01ea15cc0599618808700ac00684988057023c00cc01907f20064021802b1abe0f02015c003003200fc02180f101de0494b1b82530ace02cc15083f909da00fc1298255065e049400e8319027e0d6c194870f067e00ac20e87e901061a5c0bc82e307390066354801880430cbc27681ff0226020a00cc0430006010407d9395014a18d462c80b32c6e013caf4832f00e6032c0678a7513fe10fc010801d00321ddc3bd90cf080e14bc89a808704f60252052c01d08fe0b1486787770811008606d80208087010c1c8404981663442021c32f0092010c1c94073815e3442021c04304061d6400182bd0c6a12d40228d11222e159c2ba8313090a059a021c2030c6a12d400e80fd2ca61ddc3bc800f003e01cc2e44033800e1334269801300163002015c7172291007600e85b10b66010ca3a8033014a02a40158011009a10c405ac3ff02da0ee2026c2b102da109a015c043003a0294001804d0b5a02a41c8815d092615f405980b1005608e41f0822a815300742d98043000601346af815f07f102960218091ac6e000a026c01d0b6216cc0219475006616b400380f901160044190810b0efa157c02696370c5e113421086570ce6077c26d404d800e022c00880f928ea042c2af844f089602d42108035061e195c275836f092d00762d885b3008600cc2d685790f021e1c026800701f2022c008800728ea007437294a32c6e19cc0f282950cad007624d82e50039022e26b84d308b5013602187870f0215f4048804d011618d424d8165028e034c33481992ca501360218781012218d424d857d1a2201340b282e125b1024602187870f023164001808bac6e0aa41304043808605543be834d01160f2c047c15f0005022e1e080438f02010a039d637075a0982019c073006603740a0406f9abe0fe2019c4010b6600cc03740738f021002037ced90f02050201ec31f06663a6c01e8e4c80671e04019405180e6002c0288c19147e002c03783a70e42014460c807301162c4c136819d2a562f441de96a1011e00d48b88010811f002c0288c190ab601bc1d3872100e6022c589826d2a562f440028c0701224584054808f0e825b74186808301da111c2458a2f2b363052047c07322c2002c03783a70e42014460c808b162654ac5e881ed000a301c2dd81970f360294491808f182a33f4499814e8153002c03783a70e42014460c807301162c4ca958bd1000a301c2dd81970d5e1e6405296d105ea00d407682bf06e60c345178447182a0efc381803e814b07b42a9800b000a301c07f811927de206c40e808f11825b7460a86cf0e710246005806f074e1c840288c1900260bfc039808b162609b40ce81ed0aa616ec9a990e3104615a4495851f0f42129c16c408b8466264431b40738016014460c80070122022c84780070016014460c8005180e004c17f80e90caa01cc05283eb2d6a224440b955e814b01bc1d387210016014460c8005180e001c04580731626154c2d4855511e233dc0bd86ff25222044460920f0e6a53b41c6865b06d600d40df94ea80e7002c0288c19000a004c003809103e62f440f583c302ae022c2d4855509ce16fc0cb9375025201ccac3811d0b8a1d8428c860f2cd20092045c0070122002c0288c19000a301c00982ff099203a422c865503ce022a048c00b00a230640028c0701d2004c17f826d03da0fa44dc915d064e20340bd8075182a081c0528b1281172c4c04584830d2603e40a0408b801630540c180511832001460380e91116224490788172a46081c01a81f32d422f42042c0e902625ad2039c00b00a230640378005180e00440038b13042a305432a80e900260bfc2a9808512120fac67b86ff11e2155426483a70e4213fc01a80730cb6022ca76836b16360654a32408b8992116447f890111262224a488403090501ce89292fc80a301bc2e387bd002a01c4005806f074e171c3de801504da166cad588c70e42152c03988cb118246fc449932517a2065c183819f006a022c35786c70d9a1e6c17f856d1a7a00440588051180e131c3c49069053a046a045c08b02321982045c2f5057a1982039c00b00de0e9c00a826d0b364c941de8bd080df002c03983770e560f240d68311032e054c1ea806f0abe5af438a826d03da3064b7d857b0b0e1d042c5817126d6305417f8ed7180e0ff428e4073801601bcb5e871504722c4c31b80072d7a002c38a826d03da30642cd886300aa) (ReplayFast.packedGroup 6 0xb7c370404984a2097414283fa807b00f41284047849e0a6402e403385ce00ca01ec05d05360fea019c37f047e004200cc02f2df50046005801106da00640dc859b002a012411c834510c603fc01980cf017e0154058807500fa071c1b9803480670064008836d002a06e411c803309ae128a019c01900220db400a804910c603fc39d88c922ea0d140dc82390b3647d40034031808e022a00fc0a90139004601996bd0f76014401e8005009e007c00883eb11f500460088013017e00140278031099200cc3dd805108b223c40bd807e80672484008c013017e0014027803109921164b5e803d003e006406a800b009a085404280e900f60facbde81a31126004432d808680231b941ae80108063004c05f8005009e5af401e801f0032002c2d2803301aa13840c1804d006201ec2ef97bd015201441a28b6f114e49ca026c01901aa060cb5e803d0f761c040284033ad7a00f40058005009e007c4908df50f7602a402883452739006600c836d00665af401e403380320db400580050026007c02780bf006603542708079009a169402c8049068a05fa043c0d50a8a1c84028859311b900ce026801906da00cc02c832701c62d2a03cc04d00320db401982a68033013400c800280e301c428b4019802a152c03a80590092035c00c804f00f20354b3888cb10f6231c26a83e901d202fc3e296f10da6032c07f8d0080f3006402780d700b21564945838b00a10066024854b003205ec220401981ae1cac2e185c700b202ec0d6808701aa435446588c110f6006469d805709ae489c03c4087835a139c2ac820f0b5e2574043850081af171c0248059017600f49aa80d5001e236c0284087a1ca14f4047808681ab002c5e640d38ab217da067c05b290902760558dac80b3000c0108035015e028403a8059019e019c04e81db06da1524b0188c9119621ec069804f01aa140c429805081ab13445e6808b09f9034e069845d017d034e26582571ef1033e05780cf00b20db49aa80a101aa034c5e640d5819e0db405784a3099602fc056845c81a7013c0459224819f016405780a12e0a37d42d58bcd009e022c0838013017d0166010805906ee00d41b781bc819710549b8805a811f04e404740c7827203ca05bc139016d030609c8136817704e411d40b5827208f2059c1390469001e0b38006816305a4003407d80fa001a057c101000d02b609380068157048c00340a98462001a053c11f000d02960af8006812f025c00340a3845a001a050c0a3000d027e08c8006813b057400340858b4a021204dc4eb079502660078702811b02341c94095801e0762012c0150049024e00786ac8073003c01c408f885a02ea045c42d081900462258010810f111400840838ce6004203ec0b3002101ce056801080e3027c008406d81560042027c00b179101360058af88093002c5a5404380162c3201ec00b17a500ce00589e4806313141444025801e00940f685c7077a0c94001928f0f7a22841f9802300e203740ed819f014608240e5801a804b4a3c2a5800f0b36173446491a701c20144ad485090b8e16bc01287bd07e50096070859b0b9a23248d380512f724fb2010c0af000d007e3a1801d801e014200cc6ff0e0e49d4028400f8006003c01083cb2c6e013400c863b075a125c00e94750e2e1cc40be401d801a0066007802109260f2c00184f1024a006400e801f0f9a1274a598223227a18e40e48259001208d41c8401f801e00841e58003004a0eb424b84f1065e0964b1b804d027a124c00f8125003200743dd810b013a1cc40be8775067e0ca410b8009189a039404c4025801e0084249801d079618e41118319016a000cb1b804d0032001c12a80352e8a0bec0dc817d07023a94398803d092d008601080cd000600640e640218006003c278801907b203e4079807d08ca548200fc00f003a0e1c3ac801f09ba0f7200fc321001f0064003801f004200cc34382c301a6045401980210d0e0b0c06b913d0062007c25a8003003a1ddc0128635001d0096256812c801f035c007825905420cbc0124033803e126c00f817708aa18d4001804504b2006435487bb000e022c04080428043012431a8003008a096400f84b500321aa401081770066013c0048042809f008400f801909361dec22f80030062082c13a80490c6a0cbc1d68759000e0074100859101aa0542010c2bd0042012431a8003008a09643ac801f096a006400494450392006400383e70675008634f86a90006012431a804504b21d6400f84b5003a0284010802b057a37ac2354049803e104422a801d057a1204256875900321aa4019804908f60f0caef811c80674b5c01980108093007c00c83da803f1aa400f4043847a0e4a00fc0f90033006400f80318db6024418d4021857a0084014402b8d0e034c25e82e101060b0a00cc019011e007c01584550902007425682090eee03f4018801108c2104421880490086059416e811f02860412024c3ff05fa0b441dc40438056007c02182090ef6125423080490e620b02024c01f08aa120400e84ad04121ddc07e801903b64ae41eb404380561eec1044031808600ac22a816505ba00c2021c02b08aa007400f8481095a08243bb80fd057a12d400c815d014e026c2ba85910d5237ac0e7402b803e18d40158049000500ae0158011003e18d425a849b0362))) (q (q (ReplayFast.packedGroup 5 0x130c047801100c25e0a00dc00f0046002c1a58239006600d400a8b1100a2546cb508010802b008c0058015162200dc1a58b0f03da08e40128011003601443a4825105660b54450401b802a002c0118b11006e2c3c0128011264e064458a401580160054609801b093e01aa00dc00b002a304c00d83d10016286c0158503006a00cc05187bd05f6044200dc0350066084405d800b002a304c016801b005f27241e2875f0006025c050848a8037003c3de81930d7a034c1bb81cb008a006a016c00b002a304c0118011005a306cb3685652b8220344888923109a0fdc2818050805b002c50d802b835a5bec1e4817106ee0f5200ac02b0ab2015c005801516be07b401d97bf158100ae00a800b0a96233c46388c9109645d40078051005600441a2881f07421d24aa191010dfe05ec06e8693005a141424983cb0576014c31d838906060d8412c402d8d2603742cd85b7007611b423e847507962214a3a83ce8057014446788c9004a214c01d4023804606e400a82390e762324007805110a600ac00880250ee600ea015c00f00a21cec46491750a9a550c88082d504a1008e0168023005e00ac1e8811104ee002c180883d0ca202ac0c082652c0e062a017c02d00560f44055800f27d21ef2011c02d001e00ac1e881b9016a008c52487bc805b06e401a802d016a00ca016c03506e6003c028802b07a2002c50d81b9013a1dcc60983c727621fbc02f87bd0afa0484017818b005a0ecc07a402f836a0f1c13882730a2e01a433180890362061c432862909e100ae0dc8211047200361288049007a015400683df04060f04066802b05ca00bc001806500fa01cc027402f80b6237a015c00d07be080c01e8049009a01f40398058801b015401e8049009600341c9800300fa10fc251814503810036041800d01d60194022807d00b20344017802a80b30334063404b807a01241c883f90096033402c82e5009a031c03e405981061b8202ac03d0092015402c806f07210166024803d00aa003c0ea8393010604d403e804d01d603240f4405587be080c06680030082582403e403d8092015402c83df07821a1c049866f0079016602a804900ba0e4402c804b04aa1e1202ec055001e075431a839300961e1402c405580aa003402cc0910171015610183c1092204ec05c4049806600d201ec633017100ce01e824f006609741418250807b00f4024404f8c3e0302023c189034e078a01ed637007900ce01e80492c6e094402782dd00660d3c023404f809200f413b8c850185013617880b0809300f409d83c0807b094405e803d04ee01240268c590c6a023416e83ad018501360248277011a) (ReplayFast.packedGroup 4 0x1c1c00080950831007603e80488037002c5ad8027038616d200cc00b1616041c0214015a4660022008c0050011003600e83c7001a06d400a80190022006c03b80090b5204940028003007e4e0c07a863b2c6e0c4428640198012007c00692972d4204bc00184f1016d005600496bd003e003400a801900ee1c1c00d801123664a5c18680e7096e106200dc70709c2169c00480050026002c0f993e50e924e840218bd51615006634985a70012002c2aa85a92cd21a548af80112cf60fc200ac009000a025431886ff0012007c34a860b002100360f38009801a006c0048003015e020405d8048801b006c004800b087206a400a80111392158c0c7800c802b006c0078009001610e4028801521c205ec006c1a900ae090c32f83c700da01c2004c00f00a2000c00a87070036002c0158a1b0032039c2618011004200240068129087e02ec131400d80365e0c05d800c80430064073800f00a2000c00a8707006a00cc17d80bb0046092200cc00b002a003c028802b0006006c01080350066198c05280a310d60f4460d81ed005e00443a4939d00323012015c00f00a2000c00a8707003613bc86a979d2a364954464817b002215c48d380c5059622843b580970042028406e86931392026c22b83a2804b00840244023801e014400d80dd0082)) (q (ReplayFast.packedGroup 3 0x4400a8009000e019c006800b001e000c32a8075014a00645ad8027003607b40ce85510aaa16a487d952702f623c426c8784803303b42628472802b00240038067001600540098b0c802b00240098015001a002c5ae81ed0012002c234800f00a21d0c9ce8017800a300200ac009000e019c9458051002a07b400b926f00ed005e6898008802b00340058b5d015a4f043699692800f000c003801500a2004401280dd001237d403b820d030600740048df50062004c00c4007802a014400880091bea00340018039000e029c04f80010aba5c14050857d0052018c4e48047063e005a000c00300ea006c03b80ed0d36) (ReplayFast.packedGroup 2 0x9000a000409a80e708e6000c00084d3099a001a001c0030002039c0068011026a092417d803504c6020405940078012002c00980168003002400a807b0022001c033800d001e000c02880a500fa00042d483bf007e11543438098802b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42954 : (runProg 6 (evenMask 217) (s42954,get4 s42954 0) p42954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 39] [40] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6665 := (m.poolC false [39, 57] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h60 h64 h78 h87 h88 h90 h91 h96 h104 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s42954 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,(R Z7508 u88 88),(R u1 Z3 1)⟩,⟨(R u109 Z664 109),Z4549,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1771,(R Z5761 u96 96),Z1771,Z1771⟩,⟨(R u113 Z2513 113),(R Z6826 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z156,Z3661,(R Z7737 u30 30),Z156⟩,⟨Z994,Z4773,Z994,Z994⟩,⟨Z1965,(R Z6066 u30 30),Z1965,Z1965⟩,⟨(R u113 Z2708 113),Z6949,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z302,Z3859,Z302,Z302⟩,⟨(R (R Z1226 u23 23) u56 56),Z5006,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2203,Z6340,Z2203,Z2203⟩,⟨(R u60 Z2947 60),(R Z7114 u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u14 Z470 14),Z4098,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R Z1487 u30 30),(R Z5363 u96 96),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2320 109),(R (R Z6577 u30 30) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3198,(R (R Z7344 u16 16) u30 30),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,(R Z7574 u88 88),(R u65 Z29 65)⟩,⟨Z758,(R Z4584 u96 96),Z758,Z758⟩,⟨(R u107 Z1815 107),Z5795,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2529 49),(R Z6869 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z177,Z3691,(R Z7778 u30 30),Z177⟩,⟨Z1018,Z4851,Z1018,Z1018⟩,⟨Z1996,Z6156,Z1996,Z1996⟩,⟨(R u120 Z2763 120),(R Z6975 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z333,Z3881,Z333,Z333⟩,⟨(R u90 Z1338 90),Z5030,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u107 Z2226 107),(R Z6404 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7187 u16 16) u64 64),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4213 u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1514,Z5383,Z1514,Z1514⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6665 u104 104),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3236 u64 64),(R (R Z7365 u16 16) u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3553,(R Z7639 u88 88),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4647,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1863,Z5852,Z1863,Z1863⟩,⟨(R u49 Z2579 49),(R Z6895 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z193,Z3739,(R Z7819 u104 104),Z193⟩,⟨(R u87 Z1084 87),Z4876,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R Z2047 u104 104),(R (R Z6248 u16 16) u88 88),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z7004 u30 30),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z359,(R Z4011 u96 96),Z359,Z359⟩,⟨(R u90 Z1354 90),Z5201,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u43 Z2243 43),(R (R Z6460 u30 30) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3105,(R Z7279 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z579,(R Z4273 u96 96),Z579,Z579⟩,⟨(R u91 Z1611 91),Z5410,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6728,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3318,Z7407,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,(R Z7670 u88 88),(R u65 Z115 65)⟩,⟨(R Z960 u27 27),Z4729,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 Z1918 109),(R Z5996 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 Z2642 60),(R Z6925 u16 16),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u22 (R u14 Z255 14) 22),Z3800,(R u22 (R u14 Z255 14) 22),(R u22 (R u14 Z255 14) 22)⟩,⟨(R u87 Z1188 87),Z4932,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6301 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z7049,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z400 u88 88),Z4054,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u91 Z1408 91),(R Z5272 u96 96),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u45 Z2299 45),Z6540,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3150 109),(R Z7322 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z613,Z4312,Z613,Z613⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5730,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2490 49),(R Z6787 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3382,(R (R Z7455 u30 30) u104 104),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3437,(R Z7532 u30 30),(R u1 Z9 1)⟩,⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R Z4556 u96 96),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1777,(R Z5767 u96 96),Z1777,Z1777⟩,⟨(R u113 Z2517 113),(R Z6842 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z161,Z3672,Z7752,Z161⟩,⟨Z998,Z4782,Z998,Z998⟩,⟨Z1976,(R Z6097 u64 64),Z1976,Z1976⟩,⟨(R u113 Z2718 113),Z6955,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z309,Z3863,Z309,Z309⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5012 u96 96),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u43 Z2210 43),(R Z6353 u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u60 Z2960 60),(R (R Z7139 u30 30) u104 104),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u90 Z488 90),Z4104,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1491 u30 30),Z5367,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2324 109),(R Z6585 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3202,(R (R Z7352 u16 16) u64 64),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,(R Z7596 u64 64),(R u65 Z34 65)⟩,⟨Z775,Z4596,Z775,Z775⟩,⟨(R u107 Z1828 107),Z5810,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2549 113),(R Z6877 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z181,Z3708,(R (R Z7783 u30 30) u104 104),Z181⟩,⟨Z1029,Z4858,Z1029,Z1029⟩,⟨Z2006,Z6178,Z2006,Z2006⟩,⟨(R u120 Z2774 120),(R Z6980 u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u87 Z340 87),Z3885,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 Z1342 90),Z5040,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2230 107),(R Z6416 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3042 107),(R Z7228 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z545 107),Z4220,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1518,Z5390,Z1518,Z1518⟩,⟨(R u109 Z2356 109),Z6694,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3252,(R (R Z7376 u16 16) u64 64),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3561,(R Z7648 u88 88),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4668,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1879,Z5868,Z1879,Z1879⟩,⟨(R u113 Z2602 113),Z6903,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,Z7827,(R u65 Z221 65)⟩,⟨(R u22 Z1099 22),Z4889,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2053,(R (R Z6260 u16 16) u30 30),Z2053,Z2053⟩,⟨(R u120 Z2821 120),(R (R Z7008 u30 30) u64 64),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z366,Z4024,Z366,Z366⟩,⟨(R u90 Z1358 90),Z5207,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u43 Z2247 43),(R (R Z6472 u88 88) u104 104),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3115 45),(R (R Z7295 u16 16) u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z589,Z4278,Z589,Z589⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5709 u96 96),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R Z2456 u64 64),Z6744,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3323,Z7419,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R (R (R Z7677 u64 64) u88 88) u104 104),(R u65 Z125 65)⟩,⟨(R u87 Z969 87),Z4734,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u109 Z1931 109),Z6010,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2661 120),(R (R Z6931 u16 16) u64 64),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u14 Z262 14),Z3818,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u87 Z1192 87),(R Z4942 u96 96),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6312,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2893,(R (R Z7067 u16 16) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4060,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u91 Z1412 91),Z5280,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u45 Z2307 45),Z6550,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3179 u64 64),(R Z7328 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z617,(R Z4516 u96 96),Z617,Z617⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5738,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2496 49),(R Z6797 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3390,(R Z7459 u30 30),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,Z7548,(R u65 Z21 65)⟩,⟨Z724,(R Z4564 u96 96),Z724,Z724⟩,⟨Z1781,(R Z5773 u96 96),Z1781,Z1781⟩,⟨(R u113 Z2521 113),(R Z6851 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z165,Z3679,(R (R Z7758 u64 64) u104 104),Z165⟩,⟨Z1002,Z4791,Z1002,Z1002⟩,⟨Z1988,Z6112,Z1988,Z1988⟩,⟨Z2731,(R Z6962 u30 30),Z2731,Z2731⟩⟩,⟨⟨(R Z323 u23 23),Z3873,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u91 (R u90 Z1284 90) 91),(R Z5016 u96 96),(R u91 (R u90 Z1284 90) 91),(R u91 (R u90 Z1284 90) 91)⟩,⟨(R u43 Z2216 43),Z6364,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u90 Z2982 90),(R Z7159 u104 104),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z500,Z4116,Z500,Z500⟩,⟨Z1500,(R Z5373 u96 96),Z1500,Z1500⟩,⟨(R u109 Z2328 109),(R Z6592 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3208,(R (R Z7356 u16 16) u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,(R Z7603 u30 30),(R u1 Z38 1)⟩,⟨Z812,Z4620,Z812,Z812⟩,⟨Z1849,Z5823,Z1849,Z1849⟩,⟨(R u113 Z2553 113),(R Z6885 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z185,Z3715,(R (R Z7790 u30 30) u64 64),Z185⟩,⟨(R Z1036 u88 88),(R Z4862 u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2017,Z6196,Z2017,Z2017⟩,⟨Z2801,Z6994,Z2801,Z2801⟩⟩,⟨⟨Z344,Z3970,Z344,Z344⟩,⟨(R u90 Z1346 90),Z5046,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u107 Z2235 107),Z6430,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u60 Z3067 60),(R Z7235 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4232,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1575,Z5396,Z1575,Z1575⟩,⟨(R u109 Z2361 109),(R Z6715 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3262,(R (R (R Z7387 u16 16) u64 64) u104 104),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,(R (R (R Z7654 u30 30) u88 88) u104 104),(R u65 Z70 65)⟩,⟨(R Z907 u26 26),Z4676,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1887,Z5972,Z1887,Z1887⟩,⟨(R u113 Z2613 113),(R Z6911 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3764,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u22 Z1107 22),Z4897,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2060,(R Z6280 u16 16),Z2060,Z2060⟩,⟨(R u87 Z2831 87),(R Z7021 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z375 u16 16),Z4028,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u91 Z1391 91),Z5262,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u43 Z2251 43),(R (R Z6492 u64 64) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3124 45),(R Z7305 u16 16),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z597,Z4284,Z597,Z597⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5715 u96 96),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6767 u16 16) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3327,(R Z7429 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,Z7689,(R u65 Z130 65)⟩,⟨(R u91 (R u87 Z979 87) 91),Z4742,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1949,(R Z6037 u16 16),Z1949,Z1949⟩,⟨Z2670,Z6936,Z2670,Z2670⟩⟩,⟨⟨Z286,Z3825,Z286,Z286⟩,⟨(R (R u87 Z1196 87) u88 88),Z4946,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2175,Z6322,Z2175,Z2175⟩,⟨Z2916,(R Z7083 u88 88),Z2916,Z2916⟩⟩,⟨⟨(R u1 Z420 1),(R Z4084 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u60 Z1432 60),Z5290,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2311 45),Z6562,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3183 u30 30),(R (R Z7333 u16 16) u88 88),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4528,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1744,Z5746,Z1744,Z1744⟩,⟨(R u49 Z2505 49),(R Z6806 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3395,Z7483,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R Z7568 u88 88),(R u65 Z25 65)⟩,⟨(R Z749 u16 16),(R Z4568 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1792 43),(R Z5781 u96 96),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2525 49),(R Z6857 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z173,Z3684,(R Z7772 u30 30),Z173⟩,⟨Z1006,Z4797,Z1006,Z1006⟩,⟨(R Z1992 u104 104),Z6130,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u22 Z2752 22),Z6968,(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨(R u87 Z329 87),Z3877,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u91 Z1293 91),Z5023,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u43 Z2222 43),Z6394,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u90 Z2992 90),(R Z7175 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z512,Z4190,Z512,Z512⟩,⟨Z1507,(R Z5377 u96 96),Z1507,Z1507⟩,⟨(R u45 Z2332 45),Z6616,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3226,(R (R Z7361 u16 16) u64 64),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3527,(R Z7619 u104 104),(R u1 Z42 1)⟩,⟨(R (R Z826 u78 78) u96 96),Z4632,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1858,Z5837,Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R Z6889 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z189,Z3724,(R (R Z7795 u30 30) u64 64),Z189⟩,⟨(R Z1041 u88 88),Z4868,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2041,(R Z6236 u16 16),Z2041,Z2041⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z7000 u64 64),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z353,Z3988,Z353,Z353⟩,⟨(R u90 Z1350 90),Z5197,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2239 107),Z6442,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7252,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z565,Z4250,Z565,Z565⟩,⟨(R (R Z1593 u23 23) u27 27),Z5402,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6721,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u120 Z3298 120),(R Z7399 u88 88),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R (R Z7658 u30 30) u88 88),(R u1 Z91 1)⟩,⟨(R Z932 u86 86),Z4704,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u45 Z1892 45),(R Z5984 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2626,(R Z6917 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z239 65),Z3774,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u22 Z1120 22) u30 30),(R Z4927 u96 96),(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,⟨(R Z2072 u56 56),Z6294,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 Z2871 120),(R (R Z7026 u64 64) u104 104),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z380,Z4043,Z380,Z380⟩,⟨(R u91 Z1397 91),(R Z5268 u96 96),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u107 Z2272 107),Z6518,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3141 109),(R (R Z7311 u16 16) u30 30),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z606,Z4292,Z606,Z606⟩,⟨(R (R Z1650 u16 16) u64 64),Z5723,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2483 u104 104),(R (R Z6778 u16 16) u64 64),(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3352,(R Z7444 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z147,Z3653,Z7727,Z147⟩,⟨Z990,Z4746,Z990,Z990⟩,⟨Z1956,Z6052,Z1956,Z1956⟩,⟨(R u49 Z2682 49),Z6943,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3847,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u22 Z1212 22),(R Z5002 u96 96),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2198,Z6330,Z2198,Z2198⟩,⟨(R u113 Z2934 113),(R Z7108 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z455,Z4089,Z455,Z455⟩,⟨(R u91 Z1447 91),Z5302,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 Z2315 109),(R Z6568 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3189,(R (R Z7338 u16 16) u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u109 Z657 109),Z4532,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1756,(R Z5755 u96 96),Z1756,Z1756⟩,⟨(R u113 Z2509 113),(R (R Z6820 u30 30) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3417,(R Z7502 u88 88),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3433,(R (R Z7511 u64 64) u88 88),(R u1 Z4 1)⟩,⟨(R Z665 u78 78),Z4550,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1772,(R Z5762 u96 96),Z1772,Z1772⟩,⟨(R u113 Z2514 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z158,Z3663,(R (R Z7740 u30 30) u64 64),Z158⟩,⟨Z995,(R Z4774 u96 96),Z995,Z995⟩,⟨Z1967,(R Z6068 u30 30),Z1967,Z1967⟩,⟨(R u113 Z2712 113),(R Z6950 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z304,Z3860,Z304,Z304⟩,⟨Z1254,Z5007,Z1254,Z1254⟩,⟨Z2204,Z6342,Z2204,Z2204⟩,⟨(R u60 Z2949 60),(R (R Z7117 u64 64) u88 88),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u14 Z472 14),Z4099,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1488 u30 30),Z5364,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2321 109),(R (R Z6578 u30 30) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3199,(R Z7345 u16 16),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,(R Z7575 u88 88),(R u65 Z30 65)⟩,⟨Z772,(R Z4586 u96 96),Z772,Z772⟩,⟨(R u107 Z1818 107),Z5801,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),(R Z6870 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z178,Z3694,(R Z7779 u30 30),Z178⟩,⟨Z1019,Z4853,Z1019,Z1019⟩,⟨Z1999,(R Z6168 u64 64),Z1999,Z1999⟩,⟨Z2768,(R (R Z6976 u88 88) u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u87 Z334 87),Z3882,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u90 Z1339 90),Z5034,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u107 Z2227 107),Z6406,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7211,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4214 u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1515,Z5384,Z1515,Z1515⟩,⟨(R u45 Z2337 45),Z6674,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3237,(R (R Z7366 u16 16) u30 30),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3555,(R (R Z7643 u30 30) u88 88),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4648,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1866,Z5855,Z1866,Z1866⟩,⟨(R u49 Z2586 49),Z6897,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z194,Z3741,(R Z7821 u104 104),Z194⟩,⟨(R Z1093 u86 86),Z4877,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2048,(R Z6253 u16 16),Z2048,Z2048⟩,⟨(R u120 Z2818 120),(R Z7005 u30 30),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z360,(R Z4012 u96 96),Z360,Z360⟩,⟨(R u90 Z1355 90),Z5202,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u43 Z2244 43),(R Z6464 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3108 45),(R Z7281 u104 104),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4274 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u87 Z1612 87),Z5411,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3319,(R Z7410 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R (R Z7672 u64 64) u88 88),(R u65 Z116 65)⟩,⟨(R (R Z962 u23 23) u27 27),Z4730,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R u109 Z1924 109),Z6000,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u60 Z2648 60),(R (R Z6926 u16 16) u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u14 Z256 14),Z3810,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u87 Z1189 87),Z4935,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6304 u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R (R Z7056 u16 16) u88 88),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z401 u104 104),Z4056,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u91 Z1409 91),(R Z5275 u96 96),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u45 Z2300 45),Z6544,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3151 109),(R (R Z7323 u16 16) u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z614,(R Z4513 u96 96),Z614,Z614⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5731,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2491 49),Z6788,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3384,(R Z7456 u30 30),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3439,(R (R Z7533 u30 30) u104 104),(R u1 Z18 1)⟩,⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R Z4558 u96 96),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1778,(R Z5768 u96 96),Z1778,Z1778⟩,⟨(R u113 Z2518 113),(R Z6847 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z162,Z3674,(R Z7753 u64 64),Z162⟩,⟨Z999,Z4783,Z999,Z999⟩,⟨Z1979,(R Z6100 u64 64),Z1979,Z1979⟩,⟨(R u113 Z2720 113),Z6956,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z315,Z3864,Z315,Z315⟩,⟨(R Z1279 u26 26),(R Z5013 u96 96),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2212 43),(R Z6356 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2971 u26 26),(R Z7141 u30 30),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z489,Z4113,Z489,Z489⟩,⟨Z1494,Z5368,Z1494,Z1494⟩,⟨(R u109 Z2325 109),(R Z6586 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3205,(R (R Z7353 u16 16) u30 30),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z35,Z3495,(R (R Z7599 u30 30) u104 104),Z35⟩,⟨Z776,Z4600,Z776,Z776⟩,⟨Z1833,Z5816,Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z6878,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z182,Z3710,(R (R Z7784 u30 30) u104 104),Z182⟩,⟨Z1030,(R Z4859 u96 96),Z1030,Z1030⟩,⟨Z2008,Z6182,Z2008,Z2008⟩,⟨Z2777,(R (R Z6981 u64 64) u88 88),Z2777,Z2777⟩⟩,⟨⟨Z341,Z3886,Z341,Z341⟩,⟨(R u90 Z1343 90),Z5041,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2232 107),Z6422,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R Z7229 u30 30) u88 88),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨(R u107 Z547 107),Z4224,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1552 90),Z5391,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u109 Z2357 109),Z6696,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3258,(R (R Z7377 u16 16) u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,(R Z7649 u88 88),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4672,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1884 u104 104),Z5962,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u113 Z2603 113),Z6904,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3760,(R Z7837 u104 104),(R u65 Z225 65)⟩,⟨(R u22 Z1101 22),Z4892,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2054,(R Z6261 u16 16),Z2054,Z2054⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z7016 u104 104),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z369,Z4025,Z369,Z369⟩,⟨(R u90 Z1359 90),(R Z5258 u96 96),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6476 u88 88),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u45 Z3117 45),(R Z7297 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z590 u16 16),Z4280,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u91 Z1617 91),(R Z5710 u96 96),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R Z2457 u16 16),(R Z6758 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3324,(R Z7424 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R Z7682 u88 88),(R u65 Z126 65)⟩,⟨(R u91 Z970 91),Z4735,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1939,Z6014,Z1939,Z1939⟩,⟨Z2664,Z6932,Z2664,Z2664⟩⟩,⟨⟨(R u22 Z263 22),Z3821,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u87 Z1193 87),Z4943,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6314 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2902 49),(R Z7070 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4078,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1413,Z5283,Z1413,Z1413⟩,⟨(R u45 Z2308 45),Z6552,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7330 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z618,Z4517,Z618,Z618⟩,⟨Z1731,Z5741,Z1731,Z1731⟩,⟨(R u49 Z2497 49),Z6801,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3392,(R (R Z7460 u30 30) u64 64),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,(R Z7553 u104 104),(R u65 Z22 65)⟩,⟨(R Z746 u16 16),(R Z4565 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1782,(R Z5774 u96 96),Z1782,Z1782⟩,⟨Z2522,(R Z6852 u30 30),Z2522,Z2522⟩⟩,⟨⟨Z166,Z3680,(R Z7762 u64 64),Z166⟩,⟨Z1003,Z4792,Z1003,Z1003⟩,⟨Z1989,Z6118,Z1989,Z1989⟩,⟨Z2734,Z6964,Z2734,Z2734⟩⟩,⟨⟨(R Z324 u23 23),Z3874,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u90 Z1286 90),(R Z5019 u96 96),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2217 43),(R Z6366 u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2989,(R Z7161 u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u90 Z501 90),Z4117,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1501,(R Z5374 u96 96),Z1501,Z1501⟩,⟨Z2329,(R Z6594 u30 30),Z2329,Z2329⟩,⟨Z3209,(R Z7357 u16 16),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3503,(R (R Z7604 u30 30) u64 64),(R u1 Z39 1)⟩,⟨Z821,Z4624,Z821,Z821⟩,⟨Z1850,Z5826,Z1850,Z1850⟩,⟨(R u113 Z2554 113),Z6886,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z186,Z3716,(R Z7791 u30 30),Z186⟩,⟨(R Z1037 u88 88),(R Z4863 u96 96),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2018,(R Z6198 u30 30),Z2018,Z2018⟩,⟨Z2804,(R Z6995 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u87 Z345 87),Z3974,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1347 90),Z5049,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2236 107),Z6434,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u60 Z3072 60),(R (R Z7237 u64 64) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u107 Z556 107),Z4234,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1576,Z5397,Z1576,Z1576⟩,⟨(R u109 Z2363 109),Z6717,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3263,(R (R Z7391 u16 16) u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,(R (R Z7655 u30 30) u88 88),(R u65 Z71 65)⟩,⟨(R u90 Z923 90),Z4688,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R Z1888 u104 104),Z5976,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u113 Z2614 113),Z6913,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1108 22),Z4903,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2062,(R (R Z6289 u16 16) u64 64),Z2062,Z2062⟩,⟨(R u87 Z2833 87),(R Z7023 u104 104),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z377 u16 16),Z4032,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u91 Z1393 91),Z5263,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6494,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u109 Z3134 109),(R (R Z7306 u16 16) u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z602,Z4288,Z602,Z602⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5716 u96 96),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2477,(R (R Z6770 u16 16) u30 30),Z2477,Z2477⟩,⟨Z3328,(R Z7430 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z139,Z3641,(R Z7696 u64 64),Z139⟩,⟨(R u91 (R u87 Z980 87) 91),Z4743,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1950,(R Z6040 u16 16),Z1950,Z1950⟩,⟨(R u120 Z2673 120),(R Z6937 u30 30),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3830,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R u87 Z1197 87) u88 88),Z4947,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2176,Z6324,Z2176,Z2176⟩,⟨(R u113 Z2921 113),Z7091,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4085,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u60 Z1433 60),Z5291,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2312 45),Z6564,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R (R Z7334 u16 16) u30 30) u88 88),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4529,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1746,Z5752,Z1746,Z1746⟩,⟨(R u113 Z2506 113),(R Z6809 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3397,(R Z7485 u64 64),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,(R (R Z7569 u30 30) u88 88),(R u65 Z26 65)⟩,⟨Z752,(R Z4570 u96 96),Z752,Z752⟩,⟨(R u43 Z1793 43),(R Z5782 u96 96),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2526 49),(R Z6863 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z174,Z3688,(R (R Z7775 u30 30) u64 64),Z174⟩,⟨Z1007,Z4798,Z1007,Z1007⟩,⟨(R Z1993 u104 104),(R Z6134 u30 30),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u22 Z2754 22),(R Z6971 u88 88),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z330,Z3878,Z330,Z330⟩,⟨Z1299,Z5024,Z1299,Z1299⟩,⟨(R u43 Z2223 43),(R Z6400 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2993 u124 124),(R (R Z7176 u16 16) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u43 Z516 43),Z4192,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1509,(R Z5380 u96 96),Z1509,Z1509⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6628 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3232 u64 64),(R (R Z7362 u16 16) u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,Z7627,(R u1 Z43 1)⟩,⟨(R (R Z827 u78 78) u96 96),Z4644,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1859,Z5838,Z1859,Z1859⟩,⟨(R u113 Z2558 113),Z6891,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z190,Z3733,(R (R Z7796 u30 30) u64 64),Z190⟩,⟨Z1042,Z4869,Z1042,Z1042⟩,⟨(R Z2043 u104 104),(R Z6240 u16 16),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R (R Z2812 u23 23) u56 56),(R Z7001 u30 30),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z354,Z4006,Z354,Z354⟩,⟨(R u90 Z1351 90),(R Z5198 u96 96),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2240 107),(R Z6448 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u60 Z3076 60),(R (R Z7259 u30 30) u104 104),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z567,Z4252,Z567,Z567⟩,⟨(R (R Z1594 u23 23) u27 27),Z5403,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6722 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u120 Z3304 120),Z7401,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,(R (R (R Z7659 u30 30) u64 64) u88 88),(R u1 Z99 1)⟩,⟨Z936,Z4706,Z936,Z936⟩,⟨(R u45 Z1898 45),Z5990,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2628,(R Z6919 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z244,Z3793,Z244,Z244⟩,⟨(R u87 Z1185 87),Z4928,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2073 u56 56),Z6296,(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨(R u120 Z2877 120),Z7031,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z381,Z4044,Z381,Z381⟩,⟨(R u91 Z1403 91),(R Z5269 u96 96),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u107 Z2273 107),(R Z6532 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3143 109),(R (R Z7319 u16 16) u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z608,Z4294,Z608,Z608⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5724,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2484,Z6779,Z2484,Z2484⟩,⟨Z3353,Z7448,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z149,Z3654,(R Z7734 u30 30),Z149⟩,⟨Z991,Z4749,Z991,Z991⟩,⟨Z1959,(R Z6056 u88 88),Z1959,Z1959⟩,⟨(R u49 Z2687 49),(R Z6945 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3848,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u22 Z1213 22),Z5003,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2199,Z6332,Z2199,Z2199⟩,⟨(R u113 Z2937 113),(R (R Z7109 u30 30) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z459,Z4092,Z459,Z459⟩,⟨(R u90 Z1453 90),Z5305,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 Z2316 109),(R Z6572 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3195,(R (R Z7339 u16 16) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u109 Z659 109),Z4536,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1768,(R Z5756 u96 96),Z1768,Z1768⟩,⟨(R u113 Z2510 113),(R (R Z6823 u88 88) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3418,(R (R Z7503 u30 30) u88 88),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3434,Z7526,(R u1 Z5 1)⟩,⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z4552,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1774,(R Z5763 u96 96),Z1774,Z1774⟩,⟨(R u113 Z2515 113),(R Z6833 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z159,Z3668,(R Z7747 u64 64),Z159⟩,⟨Z996,Z4778,Z996,Z996⟩,⟨Z1968,Z6072,Z1968,Z1968⟩,⟨(R u113 Z2713 113),Z6952,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z305,Z3861,Z305,Z305⟩,⟨(R (R Z1275 u26 26) u27 27),Z5010,(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,⟨Z2205,(R Z6348 u64 64),Z2205,Z2205⟩,⟨(R u60 Z2957 60),(R Z7131 u104 104),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u14 Z477 14),Z4100,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1489 u30 30),Z5365,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2322 109),(R (R Z6580 u30 30) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3200,(R (R Z7347 u16 16) u104 104),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R Z7588 u30 30),(R u65 Z31 65)⟩,⟨Z773,(R Z4588 u96 96),Z773,Z773⟩,⟨(R u107 Z1819 107),Z5802,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2531 49),(R Z6872 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z179,Z3696,(R (R Z7781 u30 30) u64 64),Z179⟩,⟨Z1024,Z4854,Z1024,Z1024⟩,⟨Z2000,(R Z6172 u16 16),Z2000,Z2000⟩,⟨(R u120 Z2771 120),(R Z6978 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z335,Z3883,Z335,Z335⟩,⟨(R u90 Z1340 90),Z5035,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u107 Z2228 107),Z6410,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3037 107),(R Z7215 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z533 u27 27),(R Z4215 u96 96),(R Z533 u27 27),(R Z533 u27 27)⟩,⟨Z1516,Z5385,Z1516,Z1516⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6685 u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3238,(R (R (R Z7369 u16 16) u30 30) u64 64),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3559,(R (R Z7646 u88 88) u104 104),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4652,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1867,Z5856,Z1867,Z1867⟩,⟨(R u49 Z2587 49),Z6898,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3756,(R (R Z7822 u64 64) u104 104),(R u1 Z195 1)⟩,⟨(R u22 Z1096 22),Z4882,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2050,(R Z6256 u16 16),Z2050,Z2050⟩,⟨(R u120 Z2819 120),(R Z7006 u30 30),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z363,Z4016,Z363,Z363⟩,⟨(R u90 Z1356 90),Z5203,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6466 u88 88),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u45 Z3111 45),Z7287,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4275 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1613 87),Z5417,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6736 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3321,(R Z7411 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R (R Z7674 u88 88) u104 104),(R u65 Z117 65)⟩,⟨(R u91 (R u87 Z967 87) 91),Z4731,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨(R u109 Z1925 109),(R Z6006 u104 104),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2651 u56 56),(R Z6928 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u14 Z258 14),Z3811,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u87 Z1190 87),Z4936,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6306,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R (R Z7059 u16 16) u30 30),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4057,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u91 Z1410 91),(R Z5276 u96 96),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u45 Z2301 45),(R Z6545 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3153,(R Z7325 u16 16),Z3153,Z3153⟩⟩,⟨⟨Z615,(R Z4514 u96 96),Z615,Z615⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5732,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2492 49),(R Z6792 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3385,(R Z7457 u30 30),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,(R Z7535 u30 30),(R u65 Z19 65)⟩,⟨(R (R u14 Z696 14) u30 30),(R Z4560 u96 96),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z1779,(R Z5769 u96 96),Z1779,Z1779⟩,⟨(R u113 Z2519 113),(R Z6849 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z163,Z3675,(R Z7755 u104 104),Z163⟩,⟨Z1000,Z4788,Z1000,Z1000⟩,⟨Z1986,(R Z6108 u16 16),Z1986,Z1986⟩,⟨(R u113 Z2725 113),(R Z6959 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z318,Z3866,Z318,Z318⟩,⟨(R u91 (R u90 Z1281 90) 91),(R Z5014 u96 96),(R u91 (R u90 Z1281 90) 91),(R u91 (R u90 Z1281 90) 91)⟩,⟨(R u43 Z2213 43),Z6358,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2978,(R (R Z7144 u30 30) u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u90 Z495 90),Z4114,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1496,Z5371,Z1496,Z1496⟩,⟨(R u109 Z2326 109),(R Z6587 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3206,(R Z7354 u16 16),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,(R Z7600 u30 30),(R u1 Z36 1)⟩,⟨Z808,Z4604,Z808,Z808⟩,⟨Z1837,Z5817,Z1837,Z1837⟩,⟨(R u113 Z2551 113),(R Z6883 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z183,Z3712,(R (R (R Z7786 u30 30) u64 64) u104 104),Z183⟩,⟨Z1031,(R Z4860 u96 96),Z1031,Z1031⟩,⟨Z2012,(R Z6188 u88 88),Z2012,Z2012⟩,⟨(R Z2785 u86 86),Z6988,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u87 Z342 87),Z3930,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u90 Z1344 90),Z5042,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u107 Z2233 107),(R Z6426 u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R Z7232 u88 88) u104 104),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4228,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u96 96),Z5392,(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R (R Z1569 u78 78) u86 86) u96 96)⟩,⟨(R u109 Z2358 109),(R Z6712 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3260,(R (R Z7382 u16 16) u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R (R Z7651 u64 64) u88 88),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4673,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1885 u104 104),(R Z5968 u16 16),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u113 Z2604 113),(R Z6905 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1102 22),Z4893,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2056,(R Z6264 u16 16),Z2056,Z2056⟩,⟨(R u120 (R u87 Z2823 87) 120),Z7018,(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z372,Z4026,Z372,Z372⟩,⟨(R u91 Z1387 91),Z5259,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u43 Z2249 43),(R Z6480 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u45 Z3119 45),(R (R Z7298 u16 16) u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z591 u16 16),Z4281,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u87 Z1618 87),(R Z5711 u96 96),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6763 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3325,(R (R Z7425 u30 30) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R (R Z7684 u64 64) u88 88),(R u65 Z127 65)⟩,⟨(R u91 Z971 91),Z4740,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1943,(R Z6028 u64 64),Z1943,Z1943⟩,⟨(R u120 Z2666 120),Z6933,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z3823,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨(R u87 Z1194 87),Z4944,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6316 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u49 Z2908 49),(R Z7073 u30 30),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4080,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1430,Z5284,Z1430,Z1430⟩,⟨(R u45 Z2309 45),Z6554,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7331 u16 16) u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4520,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1742,Z5742,Z1742,Z1742⟩,⟨(R u49 Z2498 49),Z6802,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3393,(R Z7475 u104 104),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,Z7561,(R u65 Z23 65)⟩,⟨(R Z747 u16 16),(R Z4566 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1784,(R Z5777 u96 96),Z1784,Z1784⟩,⟨(R u49 Z2523 49),(R Z6853 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z167,Z3682,Z7763,Z167⟩,⟨Z1004,Z4793,Z1004,Z1004⟩,⟨(R Z1990 u104 104),Z6120,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2742,(R Z6965 u104 104),Z2742,Z2742⟩⟩,⟨⟨(R Z325 u23 23),Z3875,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u90 Z1287 90),(R Z5020 u96 96),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2218 43),Z6374,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u90 Z2990 90),(R (R Z7162 u64 64) u104 104),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u90 Z505 90),Z4118,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1503,(R Z5375 u96 96),Z1503,Z1503⟩,⟨(R u45 Z2330 45),(R (R Z6598 u30 30) u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3210,(R Z7358 u16 16),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,(R Z7611 u64 64),(R u1 Z40 1)⟩,⟨(R (R Z824 u78 78) u96 96),Z4626,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1853,Z5827,Z1853,Z1853⟩,⟨(R u113 Z2555 113),Z6887,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z187,Z3719,(R Z7792 u30 30),Z187⟩,⟨(R Z1038 u88 88),(R Z4866 u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2020,Z6218,Z2020,Z2020⟩,⟨(R (R Z2809 u23 23) u56 56),Z6997,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z346 87),Z3976,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1348 90),Z5050,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2237 107),Z6438,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7248 u30 30),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4236,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1582,Z5398,Z1582,Z1582⟩,⟨(R Z2381 u78 78),Z6718,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u120 Z3292 120),(R Z7393 u16 16),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨Z87,Z3608,(R (R Z7656 u30 30) u88 88),Z87⟩,⟨(R u90 Z924 90),Z4690,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R Z1889 u104 104),Z5978,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u113 Z2616 113),Z6914,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3771,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1111 22),Z4921,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2064,(R (R Z6290 u16 16) u64 64),Z2064,Z2064⟩,⟨(R u120 Z2867 120),(R Z7024 u104 104),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z378 u16 16),Z4041,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u91 Z1394 91),Z5266,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u107 Z2269 107),(R Z6498 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3137 109),(R Z7307 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z603,Z4289,Z603,Z603⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5719,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2480,(R (R Z6773 u16 16) u104 104),Z2480,Z2480⟩,⟨Z3339,(R Z7431 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z141,Z3649,(R Z7701 u30 30),Z141⟩,⟨(R u91 Z982 91),Z4744,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1953,Z6044,Z1953,Z1953⟩,⟨(R Z2678 u124 124),(R Z6940 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z295 u78 78),Z3837,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R u87 Z1198 87) u88 88),Z4950,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2177,(R Z6326 u104 104),Z2177,Z2177⟩,⟨(R u113 Z2924 113),(R Z7095 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4087,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 (R u90 Z1441 90) 91),Z5298,(R u91 (R u90 Z1441 90) 91),(R u91 (R u90 Z1441 90) 91)⟩,⟨(R u109 Z2313 109),(R Z6565 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3185,(R (R Z7336 u16 16) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u45 Z631 45),Z4530,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1754,(R Z5753 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2507 113),(R Z6812 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3399,(R Z7489 u88 88),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3463,(R Z7571 u88 88),(R u65 Z27 65)⟩,⟨Z753,(R Z4572 u96 96),Z753,Z753⟩,⟨(R u43 Z1801 43),(R Z5788 u96 96),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2527 49),Z6865,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z175,Z3689,(R (R Z7776 u30 30) u104 104),Z175⟩,⟨Z1008,(R Z4849 u96 96),Z1008,Z1008⟩,⟨Z1994,(R Z6136 u30 30),Z1994,Z1994⟩,⟨(R Z2755 u56 56),(R Z6972 u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z331,Z3879,Z331,Z331⟩,⟨(R u90 Z1334 90),Z5027,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u43 Z2224 43),(R Z6401 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2999,(R Z7178 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u43 Z519 43),Z4210,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1510,(R Z5381 u96 96),Z1510,Z1510⟩,⟨(R u45 Z2334 45),Z6638,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3234 u64 64),(R (R Z7363 u16 16) u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3547,(R Z7633 u88 88),(R u1 Z44 1)⟩,⟨(R (R Z829 u78 78) u96 96),Z4645,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1861,Z5841,Z1861,Z1861⟩,⟨Z2574,(R Z6892 u30 30),Z2574,Z2574⟩⟩,⟨⟨Z191,Z3735,(R Z7804 u104 104),Z191⟩,⟨(R u87 Z1082 87),Z4870,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z2044 u104 104),(R Z6242 u16 16),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u120 Z2815 120),(R Z7002 u30 30),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z356,Z4008,Z356,Z356⟩,⟨(R u90 Z1352 90),Z5199,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2241 107),(R Z6456 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7261 u30 30),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z568,Z4270,Z568,Z568⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5406,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6725 u104 104),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7402 u30 30),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R (R Z7667 u88 88) u104 104),(R u1 Z100 1)⟩,⟨(R (R Z957 u23 23) u27 27),Z4707,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u45 Z1899 45),Z5992,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u60 Z2636 60),(R (R Z6920 u16 16) u88 88),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z247,Z3794,Z247,Z247⟩,⟨(R u87 Z1186 87),Z4929,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2074 u56 56),Z6298,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u120 (R Z2887 u104 104) 120),(R Z7033 u64 64),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨Z384,Z4046,Z384,Z384⟩,⟨(R u91 Z1404 91),(R Z5270 u96 96),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u107 Z2275 107),(R Z6534 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3145 109),(R (R Z7320 u16 16) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z610,Z4296,Z610,Z610⟩,⟨Z1678,Z5726,Z1678,Z1678⟩,⟨(R Z2485 u104 104),(R Z6781 u88 88),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3357,(R Z7452 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z150,Z3656,(R (R Z7735 u30 30) u104 104),Z150⟩,⟨Z992,Z4750,Z992,Z992⟩,⟨Z1962,Z6064,Z1962,Z1962⟩,⟨(R u49 Z2692 49),Z6946,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3854,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u22 Z1215 22),Z5004,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2201,Z6334,Z2201,Z2201⟩,⟨Z2942,(R Z7111 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u14 Z460 14),Z4096,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1466,Z5306,Z1466,Z1466⟩,⟨(R u109 Z2317 109),(R Z6573 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3196,(R (R Z7341 u16 16) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u109 Z660 109),Z4545,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1769,(R Z5759 u96 96),Z1769,Z1769⟩,⟨(R u113 Z2511 113),(R Z6824 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3424,(R (R Z7506 u88 88) u104 104),Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3436,Z7527,(R u1 Z8 1)⟩,⟨(R (R u14 Z693 14) u16 16),(R Z4554 u96 96),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1775,(R Z5766 u96 96),Z1775,Z1775⟩,⟨(R u113 Z2516 113),(R Z6839 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z160,Z3671,Z7749,Z160⟩,⟨Z997,Z4779,Z997,Z997⟩,⟨Z1975,Z6073,Z1975,Z1975⟩,⟨(R u113 Z2714 113),(R Z6953 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z307,Z3862,Z307,Z307⟩,⟨(R (R Z1276 u26 26) u27 27),Z5011,(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,⟨Z2206,Z6350,Z2206,Z2206⟩,⟨(R u60 Z2958 60),Z7133,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z483 u26 26),Z4102,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1490 u30 30),Z5366,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2323 109),(R Z6582 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3201,(R Z7349 u16 16),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,Z7593,(R u65 Z32 65)⟩,⟨Z774,Z4592,Z774,Z774⟩,⟨(R u107 Z1827 107),Z5806,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2532 49),(R (R Z6873 u64 64) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z180,Z3707,(R (R Z7782 u30 30) u104 104),Z180⟩,⟨Z1025,Z4857,Z1025,Z1025⟩,⟨Z2002,Z6174,Z2002,Z2002⟩,⟨(R u120 Z2772 120),(R Z6979 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u87 Z336 87),Z3884,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u90 Z1341 90),Z5036,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2229 107),(R Z6414 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 (R u91 Z3041 91) 107),Z7223,(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4216 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1517,Z5389,Z1517,Z1517⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6688 u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3241,(R Z7375 u16 16),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3560,(R Z7647 u88 88),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4656,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1877,Z5862,Z1877,Z1877⟩,⟨(R u49 Z2588 49),(R Z6900 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3758,(R Z7826 u64 64),(R u1 Z206 1)⟩,⟨(R u22 Z1098 22),Z4887,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2051,(R (R Z6258 u16 16) u30 30),Z2051,Z2051⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z7007 u30 30),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z365,Z4020,Z365,Z365⟩,⟨(R u90 Z1357 90),Z5206,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u43 Z2246 43),(R Z6468 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3113 45),(R Z7294 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4276 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5708 u96 96),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨Z2435,(R Z6739 u30 30),Z2435,Z2435⟩,⟨Z3322,(R Z7414 u30 30),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R (R Z7675 u88 88) u104 104),(R u65 Z118 65)⟩,⟨(R u87 Z968 87),Z4732,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u109 Z1930 109),(R Z6008 u104 104),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2660 120),(R Z6930 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z3813,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,⟨(R u87 Z1191 87),Z4941,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6310,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R (R Z7062 u16 16) u104 104),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4059,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u91 Z1411 91),Z5279,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u45 Z2306 45),(R Z6548 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3158,(R Z7327 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z616,(R Z4515 u96 96),Z616,Z616⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5736,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2495 49),(R Z6794 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3388,(R Z7458 u30 30),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R (R Z7538 u30 30) u64 64),(R u65 Z20 65)⟩,⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R Z4562 u96 96),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1780,(R Z5772 u96 96),Z1780,Z1780⟩,⟨(R u113 Z2520 113),(R (R Z6850 u30 30) u104 104),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z164,Z3677,(R Z7757 u104 104),Z164⟩,⟨Z1001,(R Z4789 u96 96),Z1001,Z1001⟩,⟨Z1987,Z6110,Z1987,Z1987⟩,⟨(R u113 Z2726 113),Z6961,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3868,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u91 (R u90 Z1283 90) 91),(R Z5015 u96 96),(R u91 (R u90 Z1283 90) 91),(R u91 (R u90 Z1283 90) 91)⟩,⟨(R u43 Z2214 43),Z6362,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u90 Z2979 90),Z7154,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u90 Z499 90),Z4115,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1497,Z5372,Z1497,Z1497⟩,⟨(R u109 Z2327 109),(R Z6588 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3207,(R Z7355 u16 16),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,(R Z7601 u30 30),(R u1 Z37 1)⟩,⟨Z810,Z4616,Z810,Z810⟩,⟨Z1847,Z5822,Z1847,Z1847⟩,⟨(R u113 Z2552 113),Z6884,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z184,Z3713,(R Z7787 u30 30),Z184⟩,⟨Z1035,(R Z4861 u96 96),Z1035,Z1035⟩,⟨Z2015,Z6194,Z2015,Z2015⟩,⟨Z2787,(R Z6992 u30 30),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z343 87),(R Z3934 u96 96),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u90 Z1345 90),Z5045,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u107 Z2234 107),(R Z6428 u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u60 Z3054 60),(R Z7234 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u107 Z551 107),Z4230,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1572,Z5395,Z1572,Z1572⟩,⟨(R u109 Z2360 109),Z6713,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3261,(R (R Z7386 u16 16) u104 104),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3594,(R (R Z7653 u30 30) u88 88),(R u65 Z69 65)⟩,⟨Z883,Z4675,Z883,Z883⟩,⟨(R Z1886 u104 104),Z5970,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u113 Z2605 113),(R Z6908 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1105 22),Z4896,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2058,(R (R Z6269 u16 16) u104 104),Z2058,Z2058⟩,⟨(R u87 Z2828 87),Z7019,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z374 u16 16),Z4027,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u91 Z1388 91),Z5260,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6488 u88 88),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u45 Z3121 45),(R Z7303 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z596,Z4283,Z596,Z596⟩,⟨Z1630,(R Z5712 u96 96),Z1630,Z1630⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6766 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3326,(R (R Z7428 u88 88) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,(R (R Z7687 u64 64) u88 88),(R u65 Z128 65)⟩,⟨Z972,(R Z4741 u96 96),Z972,Z972⟩,⟨Z1944,Z6032,Z1944,Z1944⟩,⟨(R u120 Z2667 120),(R Z6934 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z277,Z3824,Z277,Z277⟩,⟨(R (R u87 Z1195 87) u88 88),Z4945,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2155,Z6320,Z2155,Z2155⟩,⟨(R u49 Z2911 49),Z7078,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4082 u96 96),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u60 Z1431 60),Z5286,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2310 45),Z6556,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7332 u16 16) u88 88),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4524,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1743,Z5745,Z1743,Z1743⟩,⟨(R u49 Z2499 49),(R Z6805 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3394,(R (R Z7478 u64 64) u104 104),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,(R Z7567 u88 88),(R u65 Z24 65)⟩,⟨(R Z748 u16 16),(R Z4567 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1789 43),(R Z5778 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),(R (R Z6855 u30 30) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z172,Z3683,(R (R Z7770 u30 30) u104 104),Z172⟩,⟨Z1005,Z4794,Z1005,Z1005⟩,⟨(R Z1991 u104 104),(R Z6124 u88 88),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u22 Z2743 22),Z6967,(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨Z328,Z3876,Z328,Z328⟩,⟨(R u91 Z1292 91),Z5021,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u43 Z2221 43),Z6386,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u90 Z2991 90),Z7167,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z507 u78 78),Z4120,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1506,(R Z5376 u96 96),Z1506,Z1506⟩,⟨(R u45 Z2331 45),(R (R Z6600 u30 30) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3211,(R Z7360 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,Z7614,(R u1 Z41 1)⟩,⟨(R Z825 u78 78),Z4628,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1856,Z5831,Z1856,Z1856⟩,⟨(R u113 Z2556 113),Z6888,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z188,Z3722,(R (R Z7793 u30 30) u64 64),Z188⟩,⟨(R Z1040 u88 88),(R Z4867 u96 96),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2021,(R Z6232 u64 64),Z2021,Z2021⟩,⟨(R (R Z2810 u23 23) u56 56),Z6998,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z348,Z3984,Z348,Z348⟩,⟨(R u90 Z1349 90),Z5056,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2238 107),Z6440,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7251 u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4248,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1588,Z5401,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6719 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3293,(R (R Z7397 u16 16) u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3609,(R (R Z7657 u30 30) u88 88),(R u1 Z89 1)⟩,⟨(R u90 Z929 90),Z4692,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1890,(R Z5981 u88 88),Z1890,Z1890⟩,⟨(R u113 Z2617 113),(R Z6916 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3773,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1114 22),Z4926,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2067,(R (R Z6292 u16 16) u64 64),Z2067,Z2067⟩,⟨(R u120 Z2868 120),(R Z7025 u104 104),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4042,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u91 Z1395 91),Z5267,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u107 Z2270 107),(R Z6509 u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3139 109),(R (R Z7308 u16 16) u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z604,Z4291,Z604,Z604⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5720,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2482 u104 104),(R Z6774 u16 16),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3351,(R (R Z7433 u64 64) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z146,Z3652,(R Z7719 u104 104),Z146⟩,⟨Z989,Z4745,Z989,Z989⟩,⟨Z1955,Z6050,Z1955,Z1955⟩,⟨Z2681,Z6942,Z2681,Z2681⟩⟩,⟨⟨(R Z296 u86 86),Z3845,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R u87 Z1199 87) u88 88),Z4951,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2178,(R Z6328 u104 104),Z2178,Z2178⟩,⟨(R u113 Z2928 113),Z7103,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4088,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u91 (R u90 Z1442 90) 91),Z5301,(R u91 (R u90 Z1442 90) 91),(R u91 (R u90 Z1442 90) 91)⟩,⟨(R u109 Z2314 109),(R Z6566 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3186,(R (R (R Z7337 u16 16) u88 88) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u45 Z634 45),Z4531,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1755,(R Z5754 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2508 113),Z6814,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3412,Z7497,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3464,(R (R Z7572 u88 88) u104 104),(R u65 Z28 65)⟩,⟨Z755,(R Z4582 u96 96),Z755,Z755⟩,⟨Z1807,Z5790,Z1807,Z1807⟩,⟨(R u49 Z2528 49),(R Z6868 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z176,Z3690,(R Z7777 u30 30),Z176⟩,⟨Z1017,Z4850,Z1017,Z1017⟩,⟨(R Z1995 u104 104),Z6140,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u120 Z2762 120),(R (R Z6973 u30 30) u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u87 Z332 87),Z3880,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u90 Z1335 90),Z5028,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2225 43),(R Z6402 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R Z7179 u16 16) u30 30),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u43 Z521 43),Z4212,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1513,Z5382,Z1513,Z1513⟩,⟨(R u45 Z2335 45),Z6648,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3235 u64 64),(R (R (R Z7364 u16 16) u30 30) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3550,(R (R Z7634 u30 30) u88 88),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4646,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1862,Z5842,Z1862,Z1862⟩,⟨(R u49 Z2576 49),Z6894,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z192,Z3737,(R (R Z7807 u64 64) u104 104),Z192⟩,⟨(R u87 Z1083 87),Z4875,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z2046 u104 104),(R Z6244 u16 16),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u120 Z2816 120),(R (R Z7003 u30 30) u104 104),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z357,(R Z4010 u96 96),Z357,Z357⟩,⟨(R u90 Z1353 90),Z5200,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2242,(R (R Z6458 u30 30) u88 88),Z2242,Z2242⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7277 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z573,Z4272,Z573,Z573⟩,⟨(R u91 Z1610 91),Z5407,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6727,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3317,Z7406,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,(R Z7669 u88 88),(R u1 Z101 1)⟩,⟨(R (R Z958 u23 23) u27 27),Z4708,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1913,(R Z5994 u30 30),Z1913,Z1913⟩,⟨(R u60 Z2637 60),(R (R Z6923 u16 16) u30 30),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u14 Z249 14),Z3799,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u87 Z1187 87),Z4931,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2075 u56 56),Z6300,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7036 u64 64),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z390,Z4048,Z390,Z390⟩,⟨(R u91 Z1407 91),(R Z5271 u96 96),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u107 Z2277 107),(R Z6536 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3147 109),(R Z7321 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z612,Z4308,Z612,Z612⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5727,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2486 u104 104),(R Z6784 u30 30),(R Z2486 u104 104),(R Z2486 u104 104)⟩,⟨Z3359,(R Z7454 u30 30),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z152,Z3658,(R Z7736 u30 30),Z152⟩,⟨Z993,Z4768,Z993,Z993⟩,⟨Z1964,(R Z6065 u30 30),Z1964,Z1964⟩,⟨(R u49 Z2694 49),(R Z6947 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z300,Z3858,Z300,Z300⟩,⟨Z1218,Z5005,Z1218,Z1218⟩,⟨Z2202,Z6338,Z2202,Z2202⟩,⟨Z2946,(R (R Z7112 u88 88) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z466 14),Z4097,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1477,Z5312,Z1477,Z1477⟩,⟨(R u109 Z2319 109),(R Z6574 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3197,(R (R (R Z7342 u16 16) u64 64) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u109 Z663 109),Z4548,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1770,(R Z5760 u96 96),Z1770,Z1770⟩,⟨(R u113 Z2512 113),(R Z6825 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3427,(R Z7507 u88 88),Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42954 ok42954)
