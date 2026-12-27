import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s24875 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 129205167038635) (lf 105563719843870) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125297862) (lf 855761998686830604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192058063)) (node (node (lf 110512261111941) (lf 105565331415094) (lf 110512261111941) (lf 110512261111941)) (node (lf 7852154917) (lf 954863182198259758) (lf 7852154917) (lf 7852154917)) (node (lf 1827015) (lf 8781587005880947834894) (lf 1827015) (lf 1827015)) (lf 136355885498580)) (node (node (lf 12282224791) (lf 918821195066474526) (lf 12282224791) (lf 12282224791)) (node (lf 1126004372998078618) (lf 1144050657679884408) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401457348688) (lf 8560118003799113007142) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 17114800369)) (node (node (lf 1368103) (lf 1117004867438575692) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 8781289765007005958152) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803303) (lf 7674728344649111994430) (lf 136905372803303) (lf 136905372803303)) (lf 3162431))) (node (node (node (lf 1335443) (lf 113262785069134) (lf 1335443) (lf 1335443)) (node (lf 26941189349415) (lf 105563720253470) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858317001) (lf 1044931877552914444) (lf 114912858317001) (lf 114912858317001)) (lf 62129856716849)) (node (node (lf 1207006482449645572) (lf 12886237280) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 93696104730989123407757334) (lf 927847088569040950) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901657) (lf 9002839851673342902292) (lf 8120901657) (lf 8120901657)) (lf 16577880247)) (node (node (lf 14564139161) (lf 12886311056) (lf 14564139161) (lf 14564139161)) (node (lf 140200551833759) (lf 116009482878988) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990851) (lf 8560090987698906873904) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 26940786663461) (lf 6715326495137909162008) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769540) (lf 6272640657369000624136) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150634525732254580904) (lf 8781695128555888640080) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3539285))) (node (node (node (lf 11074183301) (lf 954870333587488792) (lf 11074183301) (lf 11074183301)) (node (lf 61026049777679) (lf 105565599891496) (lf 61026049777679) (lf 61026049777679)) (node (lf 1745107) (lf 1062977062656868364) (lf 1745107) (lf 1745107)) (lf 16175194321)) (node (node (lf 9731956873) (lf 112163273048140) (lf 9731956873) (lf 9731956873)) (node (lf 9076626847213796245654) (lf 116561118969940) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 8560081973902582349860) (lf 2056413) (lf 2056413)) (lf 16712114409)) (node (node (lf 1302559) (lf 105565331259446) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 1044957720237375526) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241477) (lf 9002893910262034235440) (lf 15638241477) (lf 15638241477)) (lf 3473689)) (node (node (lf 31339370061833) (lf 102264782307352) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928820162629) (lf 7674638242969750470664) (lf 59928820162629) (lf 59928820162629)) (lf 9224444023324234301610) (lf 3211625))) (node (node (node (lf 13356032135) (lf 1144021518340046878) (lf 13356032135) (lf 13356032135)) (node (lf 7717969971) (lf 131952938975278) (lf 7717969971) (lf 7717969971)) (node (lf 9003002017000365523092) (lf 7674638246268285353998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16443662515)) (node (node (lf 1220629) (lf 105563317993496) (lf 1220629) (lf 1220629)) (node (lf 101717107875993) (lf 954875284074168396) (lf 101717107875993) (lf 101717107875993)) (node (lf 6241820749) (lf 8707745998485074772004) (lf 6241820749) (lf 6241820749)) (lf 16846250171)) (node (node (lf 319523) (lf 136351925272696) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 1062965523690389572) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 8707718987882426777656) (lf 16577847527) (lf 16577847527)) (lf 3227943)) (node (node (lf 128105521160357) (lf 1080969473886650392) (lf 128105521160357) (lf 128105521160357)) (node (lf 1062970472298815690) (lf 7674701293364533772296) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 8855504637150434525356) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83572547674136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053936882281627786) (lf 819742000042917918) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092016033906830) (lf 792723697592205324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9372026984762366017742)) (node (node (lf 7379454317793297612932) (lf 12886425763) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3825508373) (lf 113262583201838) (lf 3825508373) (lf 3825508373)) (node (lf 1630359) (lf 8781713106670514438158) (lf 1630359) (lf 1630359)) (lf 2023543)) (node (node (lf 31337759285257) (lf 1116979578671136798) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 1144030862041153620) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 8707745999584586399782) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17047683312)) (node (node (lf 88859811084653856798556166) (lf 1117005966950203470) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99135164195684672269221896) (lf 7674512142180183867400) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108608430249) (lf 9002947961154144174142) (lf 128108608430249) (lf 128108608430249)) (lf 3227973))) (node (node (node (lf 872488965) (lf 136349106503715) (lf 872488965) (lf 872488965)) (node (lf 34637904994343) (lf 9150503881753393463326) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858284177) (lf 882806686598234124) (lf 114912858284177) (lf 114912858284177)) (lf 62129454063665)) (node (node (lf 1171471) (lf 136352328081528) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 1116998272918945846) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711885001) (lf 6494001601647080685604) (lf 16711885001) (lf 16711885001)) (lf 9372063017957968363702)) (node (node (lf 2080595979) (lf 11543904352) (lf 2080595979) (lf 2080595979)) (node (lf 12953575609) (lf 129756532932620) (lf 12953575609) (lf 12953575609)) (node (lf 7315726437) (lf 8560118009296671146032) (lf 7315726437) (lf 7315726437)) (lf 3227913)) (node (node (lf 31339370061863) (lf 711652310450946072) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560262142083443769480) (lf 7674593206973476683784) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 8781713156148537688168) (lf 7449976939) (lf 7449976939)) (lf 3408225))) (node (node (node (lf 1006706695) (lf 107212987285534) (lf 1006706695) (lf 1006706695)) (node (lf 167129056133160) (lf 954868685393788968) (lf 167129056133160) (lf 167129056133160)) (node (lf 1744981) (lf 6125057700878335901710) (lf 1744981) (lf 1744981)) (lf 16175177937)) (node (node (lf 14026940559) (lf 1144027568137027662) (lf 14026940559) (lf 14026940559)) (node (lf 3825655849) (lf 139650863153278) (lf 3825655849) (lf 3825655849)) (node (lf 1826971) (lf 8707664933691781955620) (lf 1826971) (lf 1826971)) (lf 136905641107641)) (node (node (lf 10551960982613777367054) (lf 954863186225037366) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115941660810297348) (lf 950367285326413872) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 9002947953457562779696) (lf 15906676901) (lf 15906676901)) (lf 3408159)) (node (node (lf 97318121824421) (lf 1116976278525034520) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344827939109294114947140) (lf 9002803816279254106120) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7584194637) (lf 3309933))) (node (node (node (lf 40133852209157) (lf 12886311075) (lf 40133852209157) (lf 40133852209157)) (node (lf 133603213598867) (lf 12886425772) (lf 133603213598867) (lf 133603213598867)) (node (lf 974919) (lf 9002812826777043746830) (lf 974919) (lf 974919)) (lf 9224480056519836713138)) (node (node (lf 14295441557) (lf 954846693550620696) (lf 14295441557) (lf 14295441557)) (node (lf 1116998273120780456) (lf 954876383585796174) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1810645) (lf 8781587017975575740452) (lf 1810645) (lf 1810645)) (lf 2089087)) (node (node (lf 1368227) (lf 113262583742542) (lf 1368227) (lf 1368227)) (node (lf 6912860231) (lf 792708304429219848) (lf 6912860231) (lf 6912860231)) (node (lf 15503777959) (lf 8781532985775163473976) (lf 15503777959) (lf 15503777959)) (lf 3244331)) (node (node (lf 6789194545579406164104) (lf 918817893310365720) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 61028331806735) (lf 8560172030501967134728) (lf 61028331806735) (lf 61028331806735)) (lf 1957999) (lf 3506553)))) (node (node (node (node (lf 1597573) (lf 11544060048) (lf 1597573) (lf 1597573)) (node (lf 130304007577771) (lf 954865386187816990) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843434573) (lf 1062939679260966924) (lf 62127843434573) (lf 62127843434573)) (lf 1144046262788341966)) (node (node (lf 2885804043) (lf 109964250579016) (lf 2885804043) (lf 2885804043)) (node (lf 958501) (lf 139650862661678) (lf 958501) (lf 958501)) (node (lf 5973385289) (lf 6789140490831622602772) (lf 5973385289) (lf 5973385289)) (lf 8523800679)) (node (node (lf 10330573028832560988168) (lf 105564391735336) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823216607263) (lf 950356287525617672) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876163) (lf 8781695105466144456742) (lf 1876163) (lf 1876163)) (lf 139654621692096)) (node (node (lf 127005875314855) (lf 1144030863249358932) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614661) (lf 6789140484234552836104) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108474212521) (lf 9003074061943710777406) (lf 128108474212521) (lf 128108474212521)) (lf 3457353))) (node (node (node (lf 1409392645) (lf 878288798956634136) (lf 1409392645) (lf 1409392645)) (node (lf 61027123601455) (lf 9371900839435329765406) (lf 61027123601455) (lf 61027123601455)) (node (lf 132505178579089) (lf 1071957873766367244) (lf 132505178579089) (lf 132505178579089)) (lf 13577312605488242360368)) (node (node (lf 43433863667727) (lf 918844288233209928) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107859607) (lf 8855392018564662329398) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007709) (lf 8560036937906308562980) (lf 1007709) (lf 1007709)) (lf 13872496543863466164312)) (node (node (lf 1532059) (lf 100065222246446) (lf 1532059) (lf 1532059)) (node (lf 1581233) (lf 950356289404665892) (lf 1581233) (lf 1581233)) (node (lf 7852630117) (lf 7231979457584931782704) (lf 7852630117) (lf 7852630117)) (lf 3244301)) (node (node (lf 57728185999399) (lf 864783497632743448) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893214411) (lf 6494019600652427411464) (lf 13893214411) (lf 13893214411)) (lf 16846266603) (lf 3514795))) (node (node (node (lf 9597689991) (lf 105564056305694) (lf 9597689991) (lf 9597689991)) (node (lf 106114751766697) (lf 1144019869743693864) (lf 106114751766697) (lf 106114751766697)) (node (lf 102762974726248130400632852) (lf 7231862345302922264590) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16174948529)) (node (node (lf 14027202705) (lf 136352529055840) (lf 14027202705) (lf 14027202705)) (node (lf 66524279136281) (lf 918844288031883336) (lf 66524279136281) (lf 66524279136281)) (node (lf 2056395) (lf 8560118002699601379364) (lf 2056395) (lf 2056395)) (lf 2056315)) (node (node (lf 1581215) (lf 1144014370574942262) (lf 1581215) (lf 1581215)) (node (lf 112713432342661) (lf 1044957720908464176) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 8781713125362212110384) (lf 1892455) (lf 1892455)) (lf 3522847)) (node (node (lf 97318121824393) (lf 105565599760408) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306155323595) (lf 9002812823478508863496) (lf 130306155323595) (lf 130306155323595)) (lf 132507057873069) (lf 3375473))) (node (node (node (lf 9740205152083657170948) (lf 112163273670732) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1089973376418857106) (lf 116561118855252) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1777875) (lf 8707691943194918322190) (lf 1777875) (lf 1777875)) (lf 991349)) (node (node (lf 2080579607) (lf 1143997877900525592) (lf 2080579607) (lf 2080579607)) (node (lf 105015911276715) (lf 116561118232660) (lf 105015911276715) (lf 105015911276715)) (node (lf 1040479) (lf 8781713118765142343716) (lf 1040479) (lf 1040479)) (lf 14093884494345342271550)) (node (node (lf 10773348921001831055364) (lf 136352327925880) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503843527) (lf 936823494652559368) (lf 15503843527) (lf 15503843527)) (node (lf 66527500755017) (lf 8781587028970692018232) (lf 66527500755017) (lf 66527500755017)) (lf 3211569)) (node (node (lf 8560118009301034107016) (lf 1116976278525444120) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100949364644900102929432590) (lf 8781587002582412951560) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 69826572574767) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 13087752336) (lf 1597575) (lf 1597575)) (node (lf 1062946280693907620) (lf 900825489194156062) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750395977) (lf 1062940778772611084) (lf 53331750395977) (lf 53331750395977)) (lf 62129856946257)) (node (node (lf 13624500363) (lf 116561118134307) (lf 13624500363) (lf 13624500363)) (node (lf 34638441930791) (lf 139646433230894) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120967257) (lf 6789203541226405904404) (lf 8120967257) (lf 8120967257)) (lf 17114800375)) (node (node (lf 12416393365) (lf 1116985076229275688) (lf 12416393365) (lf 12416393365)) (node (lf 140200686117047) (lf 1004407179635572744) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892515) (lf 7674674290458467172394) (lf 1892515) (lf 1892515)) (lf 3219847)) (node (node (lf 1035927981128999074) (lf 1117024658647875696) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 114912455598217) (lf 8560027915313891016712) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835670185) (lf 8707908145663846449220) (lf 136904835670185) (lf 136904835670185)) (lf 3375445))) (node (node (node (lf 4630814725) (lf 900827138058944536) (lf 4630814725) (lf 4630814725)) (node (lf 61026049810471) (lf 105564660367400) (lf 61026049810471) (lf 61026049810471)) (node (lf 1080978823360118928) (lf 1098986069003108364) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 132507192107217)) (node (node (lf 113810124972175) (lf 1080973874818842696) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802505322675) (lf 1144014369366736950) (lf 135802505322675) (lf 135802505322675)) (node (lf 1007643) (lf 7231889378995314442276) (lf 1007643) (lf 1007643)) (lf 13872496542763149099064)) (node (node (lf 12550627467) (lf 9664462894) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 1044951123033391140) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 7674728336952530599984) (lf 7852564517) (lf 7852564517)) (lf 3293455)) (node (node (lf 57727649128485) (lf 954857689203769368) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893197963) (lf 6567833598545164107784) (lf 13893197963) (lf 13893197963)) (lf 16040943819) (lf 3228003))) (node (node (node (lf 10134610055) (lf 954870333990141982) (lf 10134610055) (lf 10134610055)) (node (lf 132503030833297) (lf 1116985074618466344) (lf 132503030833297) (lf 132503030833297)) (node (lf 134704470204565) (lf 7674593210272011567118) (lf 134704470204565) (lf 134704470204565)) (lf 7852679219)) (node (node (lf 12013707411) (lf 94568201715736) (lf 12013707411) (lf 12013707411)) (node (lf 66524279021593) (lf 1080973874617516104) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810525) (lf 7231979450987862016036) (lf 1810525) (lf 1810525)) (lf 17114816755)) (node (node (lf 1581201) (lf 113262181089358) (lf 1581201) (lf 1581201)) (node (lf 117111747289221) (lf 1004407182856798264) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 8707908135768241799218) (lf 16040927463) (lf 16040927463)) (lf 3309861)) (node (node (lf 101716705222821) (lf 918839887301017624) (lf 101716705222821) (lf 101716705222821)) (node (lf 130306960629957) (lf 8560117987306438590472) (lf 130306960629957) (lf 130306960629957)) (lf 132507057627309) (lf 3359091))) (node (node (node (lf 110512261111943) (lf 112163272884270) (lf 110512261111943) (lf 110512261111943)) (node (lf 417829) (lf 139650863038590) (lf 417829) (lf 417829)) (node (lf 1777815) (lf 8707745986390446866446) (lf 1777815) (lf 1777815)) (lf 136905641320661)) (node (node (lf 12282175639) (lf 819742003264143390) (lf 12282175639) (lf 12282175639)) (node (lf 102816351084699) (lf 131954281152608) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826975) (lf 8707655927592038826022) (lf 1826975) (lf 1826975)) (lf 17114816703)) (node (node (lf 1026915284316102818) (lf 1144024266179592264) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1646665) (lf 6493893499862860808200) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 9003056044246666379320) (lf 62129453998121) (lf 62129453998121)) (lf 3359031)) (node (node (lf 10994736874783047434250) (lf 7527028273677414498334) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405532717255) (lf 8781713103371979554824) (lf 131405532717255) (lf 131405532717255)) (lf 110620845065368920025317422) (lf 3506557))))) (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 129204227498123) (lf 86867861422110) (lf 129204227498123) (lf 129204227498123)) (node (lf 8191291231262545068174) (lf 1071934784021839884) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140203907735759)) (node (node (lf 110511187435657) (lf 107215270101046) (lf 110511187435657) (lf 110511187435657)) (node (lf 466981) (lf 12886425646) (lf 466981) (lf 466981)) (node (lf 2023647) (lf 9002947934765865107470) (lf 2023647) (lf 2023647)) (lf 1117027414004498644)) (node (node (lf 12282159239) (lf 954849992085504030) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998013082) (lf 954875277631717452) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1585320401457315920) (lf 8707691956389057855526) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 17114800321)) (node (node (lf 30239724216359) (lf 1144026465202847820) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 9002650693891923230728) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404841) (lf 8560172060188781084734) (lf 132506789404841) (lf 132506789404841)) (lf 3350935))) (node (node (node (lf 1597587) (lf 10939924576) (lf 1597587) (lf 1597587)) (node (lf 34637904994347) (lf 1080969474289303582) (lf 34637904994347) (lf 34637904994347)) (node (lf 132505178595533) (lf 1062946276330831884) (lf 132505178595533) (lf 132505178595533)) (lf 62129722695761)) (node (node (lf 147339658502154) (lf 13087801440) (lf 147339658502154) (lf 147339658502154)) (node (lf 105015777091763) (lf 954868686333313078) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564368585) (lf 9002866873271107174420) (lf 14564368585) (lf 14564368585)) (lf 17114783975)) (node (node (lf 7969822186296669536392) (lf 112161729937484) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 864796144299327646) (lf 116010422517772) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990819) (lf 9002812845468741419056) (lf 1990819) (lf 1990819)) (lf 3547567)) (node (node (lf 31338833174565) (lf 837756402310299672) (lf 31338833174565) (lf 31338833174565)) (node (lf 7969930299079227113608) (lf 6494001586253917896712) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579047833768) (lf 9003056057440805912656) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3359063))) (node (node (node (lf 13221666949) (lf 107212585041944) (lf 13221666949) (lf 13221666949)) (node (lf 61027123585039) (lf 102265856458792) (lf 61027123585039) (lf 61027123585039)) (node (lf 1728707) (lf 1071986461069115404) (lf 1728707) (lf 1728707)) (lf 16175194289)) (node (node (lf 97316511015049) (lf 1080976073842098252) (lf 97316511015049) (lf 97316511015049)) (node (lf 9076653869361651826838) (lf 12886425696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 9002803831672416895012) (lf 1810587) (lf 1810587)) (lf 16712114393)) (node (node (lf 10551960965571011592206) (lf 900819990696493110) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 55531042086981) (lf 1062965521677123622) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241445) (lf 8560226095687728234544) (lf 15638241445) (lf 15638241445)) (lf 3490073)) (node (node (lf 57728186064937) (lf 105563317190680) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535388872717) (lf 8560081958509419560968) (lf 44535388872717) (lf 44535388872717)) (lf 1941613) (lf 3228009))) (node (node (node (lf 7305658333200028598407) (lf 105564391890984) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816619585683) (lf 105565331488822) (lf 102816619585683) (lf 102816619585683)) (node (lf 729159) (lf 8560081961807954444302) (lf 729159) (lf 729159)) (lf 16846348531)) (node (node (lf 46730922074131) (lf 900803498022076440) (lf 46730922074131) (lf 46730922074131)) (node (lf 136901614297257) (lf 112163071721548) (lf 136901614297257) (lf 136901614297257)) (node (lf 761941) (lf 8781532974780047196196) (lf 761941) (lf 761941)) (lf 1144052310303654074)) (node (node (lf 352291) (lf 139650460156030) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 1071972722945146948) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 9002866893062316474424) (lf 16040911047) (lf 16040911047)) (lf 3309863)) (node (node (lf 128104447385737) (lf 1116998270905679896) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062970472097464516) (lf 8560145008904202862600) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1080994218401956012) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 83572547936280) (lf 1106053) (lf 1106053)) (node (lf 8633913990596238000266) (lf 9150404802561591132190) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1712209) (lf 882795691481792524) (lf 1712209) (lf 1712209)) (lf 1144046262788374758)) (node (node (lf 1138699) (lf 13087801530) (lf 1138699) (lf 1138699)) (node (lf 7852204069) (lf 116561118134318) (lf 7852204069) (lf 7852204069)) (node (lf 2023575) (lf 9003074035555431710734) (lf 2023575) (lf 2023575)) (lf 8523817079)) (node (node (lf 10330428896601853558792) (lf 1144001176435408926) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638307647519) (lf 9372062998708729348180) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892581) (lf 8560226090190170095654) (lf 1892581) (lf 1892581)) (lf 139654621692096)) (node (node (lf 88859811120682653817520134) (lf 116557897007188) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527523827993837576) (lf 6125057697579801018376) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136905372803301) (lf 8707908142365311565886) (lf 136905372803301) (lf 136905372803301)) (lf 3293509))) (node (node (node (lf 1409359877) (lf 136349106503747) (lf 1409359877) (lf 1409359877)) (node (lf 26941189316623) (lf 954849988864278558) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178595473) (lf 936849882931986444) (lf 132505178595473) (lf 132505178595473)) (lf 13577312605488510992464)) (node (node (lf 43432789794827) (lf 136352529645688) (lf 43432789794827) (lf 43432789794827)) (node (lf 105015777091751) (lf 1144019870683217974) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564270233) (lf 6789149506826970382372) (lf 14564270233) (lf 14564270233)) (lf 2039929)) (node (node (lf 1302683) (lf 131952939237488) (lf 1302683) (lf 1302683)) (node (lf 1581247) (lf 950350790370050062) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 8707691961886615994416) (lf 7852597349) (lf 7852597349)) (lf 3293449)) (node (node (lf 26940786663433) (lf 8855148807692109463576) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443753096) (lf 8560036922513145774088) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742763) (lf 9003083092232709718120) (lf 7315742763) (lf 7315742763)) (lf 3440993))) (node (node (node (lf 2617319431) (lf 819744752982736926) (lf 2617319431) (lf 2617319431)) (node (lf 1369155862660497448) (lf 105564391342120) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 64327135043605) (lf 6493992582353198022670) (lf 64327135043605) (lf 64327135043605)) (lf 16175177905)) (node (node (lf 114910844559503) (lf 116561319559252) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825655833) (lf 116560715579476) (lf 3825655833) (lf 3825655833)) (node (lf 1728715) (lf 9002812838871671652388) (lf 1728715) (lf 1728715)) (lf 16712016057)) (node (node (lf 8191210140077751713934) (lf 100065222590518) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115943859833552900) (lf 1004410480854859824) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 8707908134668730171440) (lf 16443547845) (lf 16443547845)) (lf 3440927)) (node (node (lf 101716168335525) (lf 864791194214252568) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939109294114947084) (lf 6789203534629336137736) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315693645) (lf 3342701))) (node (node (node (lf 40134926082057) (lf 12886310979) (lf 40134926082057) (lf 40134926082057)) (node (lf 837769598262853778) (lf 109964049088584) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 581655) (lf 7231952417295469838350) (lf 581655) (lf 581655)) (lf 2007157)) (node (node (lf 14295408773) (lf 83572548173848) (lf 14295408773) (lf 14295408773)) (node (lf 1116998273120780440) (lf 113262583349326) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1810637) (lf 9002947946860493013028) (lf 1810637) (lf 1810637)) (lf 14093884496544902529118)) (node (node (lf 1400995) (lf 116561118625876) (lf 1400995) (lf 1400995)) (node (lf 13893181639) (lf 828737101985054728) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 9002893914660080746552) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309867)) (node (node (lf 8560118009301034123428) (lf 9150512885654113337368) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100949364644900102929465414) (lf 8707745983091911983112) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129856929871) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 13087408174) (lf 1138823) (lf 1138823)) (node (lf 130303739125925) (lf 1080966175754420254) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412361) (lf 1071946878649925644) (lf 53331750412361) (lf 53331750412361)) (lf 1144045712696983758)) (node (node (lf 11476787339) (lf 112163072270412) (lf 11476787339) (lf 11476787339)) (node (lf 958485) (lf 112156629106734) (lf 958485) (lf 958485)) (node (lf 8120901717) (lf 8707601874500905631764) (lf 8120901717) (lf 8120901717)) (lf 8523800631)) (node (node (lf 10330573028832560971784) (lf 918826692624613416) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1432213954964668462) (lf 1004399483054063624) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1925351) (lf 8781713119864653971494) (lf 1925351) (lf 1925351)) (lf 16644964544)) (node (node (lf 127004935774343) (lf 131951059927136) (lf 127004935774343) (lf 127004935774343)) (node (lf 128106595147973) (lf 7010501413119470108680) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 8707800059272789360708) (lf 136905372803273) (lf 136905372803273)) (lf 3391821))) (node (node (node (lf 2483134469) (lf 107212584632344) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060943) (lf 1080950779504492574) (lf 61026184060943) (lf 61026184060943)) (node (lf 132505178546321) (lf 1044939574134423564) (lf 132505178546321) (lf 132505178546321)) (lf 13577312604388730732592)) (node (node (lf 9961593105863866925062) (lf 927851487487967304) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135802102669479) (lf 9150539923744552026166) (lf 135802102669479) (lf 135802102669479)) (node (lf 761883) (lf 8707610890496253411364) (lf 761883) (lf 761883)) (lf 13872496543863466164280)) (node (node (lf 10671579283) (lf 12483428398) (lf 10671579283) (lf 10671579283)) (node (lf 565315) (lf 1004399484933111844) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 8560145030894435418160) (lf 7315693637) (lf 7315693637)) (lf 3293453)) (node (node (lf 57727112241161) (lf 756688306724732952) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 6789167505832317108232) (lf 15772262603) (lf 15772262603)) (lf 15906726091) (lf 3539297))) (node (node (node (lf 10134560903) (lf 107215269904414) (lf 10134560903) (lf 10134560903)) (node (lf 97318390276241) (lf 918826689403387944) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311307415701) (lf 7674584203072756809742) (lf 119311307415701) (lf 119311307415701)) (lf 8892402629997261095088)) (node (node (lf 936845489248256136) (lf 1144046259834699888) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3825541145) (lf 927851487286640712) (lf 3825541145) (lf 3825541145)) (node (lf 1663131) (lf 8707691955289546227748) (lf 1663131) (lf 1663131)) (lf 1040507)) (node (node (lf 12953313433) (lf 12886425744) (lf 12953313433) (lf 12953313433)) (node (lf 125908377215173) (lf 1071972721602969648) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 8707691962986127622194) (lf 7449944167) (lf 7449944167)) (lf 3178789)) (node (node (lf 128104984289447) (lf 102264782716952) (lf 128104984289447) (lf 128104984289447)) (node (lf 130305886871749) (lf 7010591485112017682440) (lf 130305886871749) (lf 130305886871749)) (lf 130307900154029) (lf 3457393))) (node (node (node (lf 92918464454791) (lf 131954482970736) (lf 92918464454791) (lf 92918464454791)) (node (lf 8929061901273685835922) (lf 12886311008) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827033) (lf 8781478919489890746382) (lf 1827033) (lf 1827033)) (lf 66528306045013)) (node (node (lf 3691192343) (lf 756691608480841758) (lf 3691192343) (lf 3691192343)) (node (lf 138001528610995) (lf 1080980471687282772) (lf 138001528610995) (lf 138001528610995)) (node (lf 778271) (lf 9003074047650059616292) (lf 778271) (lf 778271)) (lf 115457101795695841518534718)) (node (node (lf 95119098552453) (lf 139650862809214) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893165191) (lf 1044909887320064008) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642341) (lf 9002947957855609290808) (lf 66528037642341) (lf 66528037642341)) (lf 3244337)) (node (node (lf 1400875) (lf 1143997876692320280) (lf 1400875) (lf 1400875)) (node (lf 100949364644899552838074382) (lf 9002947931467330224136) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 62129856700463) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 12886237328) (lf 1204363) (lf 1204363)) (node (lf 129754184655018) (lf 918839887703670814) (lf 129754184655018) (lf 129754184655018)) (node (lf 62127843418185) (lf 828759092217905164) (lf 62127843418185) (lf 62127843418185)) (lf 62129856946225)) (node (node (lf 909820593553129611) (lf 116561118781524) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 65425170178103) (lf 105565600006198) (lf 65425170178103) (lf 65425170178103)) (node (lf 6510288921) (lf 9002812830075578630164) (lf 6510288921) (lf 6510288921)) (lf 16712130791)) (node (node (lf 101715094446217) (lf 1144006673993547816) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911309471) (lf 950373879711924232) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990891) (lf 8560118005998136262698) (lf 1990891) (lf 1990891)) (lf 3227907)) (node (node (lf 1035920284480454790) (lf 1144046256412147824) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107668906181) (lf 8707601867903835865096) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579048063176) (lf 8781695121958818873412) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391829))) (node (node (node (lf 10000343173) (lf 918841536568459288) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810447) (lf 105564390932520) (lf 61026049810447) (lf 61026049810447)) (node (lf 1080978823225868432) (lf 1062963868517138444) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 132507192107185)) (node (node (lf 711647915559436422) (lf 1144024269602144328) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7010591510958326464662) (lf 109964049203272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 6789194542823244169252) (lf 1827037) (lf 1827037)) (lf 16712130805)) (node (node (lf 1269909) (lf 136349106503726) (lf 1269909) (lf 1269909)) (node (lf 1613893) (lf 1044957720103157796) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 8560172052492199690288) (lf 6778560549) (lf 6778560549)) (lf 3375385)) (node (node (lf 31338833158153) (lf 94568201322520) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772246155) (lf 6789194527430081380360) (lf 15772246155) (lf 15772246155)) (lf 16040943787) (lf 3260771))) (node (node (node (lf 11208351879) (lf 107212987695134) (lf 11208351879) (lf 11208351879)) (node (lf 132504104607913) (lf 12886310958) (lf 132504104607913) (lf 132504104607913)) (node (lf 9003002018649834406084) (lf 8707610878401625505806) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 111830139851395719213236274)) (node (node (lf 12013723795) (lf 83572547764248) (lf 12013723795) (lf 12013723795)) (node (lf 11511308765289750265880) (lf 1117002671636545608) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510321749) (lf 8560145024297365651492) (lf 6510321749) (lf 6510321749)) (lf 17114816747)) (node (node (lf 12953264273) (lf 116560715972692) (lf 12953264273) (lf 12953264273)) (node (lf 8412670172896167502018) (lf 1098994319904112696) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577798375) (lf 8781695112063214223410) (lf 16577798375) (lf 16577798375)) (lf 3326245)) (node (node (lf 97318121808009) (lf 927847086555775000) (lf 97318121808009) (lf 97318121808009)) (node (lf 8707854109071898132676) (lf 8707691939896383438856) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 130307497500845) (lf 3252619))) (node (node (node (lf 92918464454789) (lf 113262784528430) (lf 92918464454789) (lf 92918464454789)) (node (lf 417813) (lf 1080977171810222158) (lf 417813) (lf 417813)) (node (lf 1728711) (lf 8781532962685419290638) (lf 1728711) (lf 1728711)) (lf 136905641205973)) (node (node (lf 10671546515) (lf 102265185763358) (lf 10671546515) (lf 10671546515)) (node (lf 138001260109995) (lf 136352327729248) (lf 138001260109995) (lf 138001260109995)) (node (lf 12986944728738600517712) (lf 9002803832771928522790) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17114718399)) (node (node (lf 8412490009117514285188) (lf 954875280852942924) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 40136939708425) (lf 6789041405042750504968) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 8781713129760258621496) (lf 66527500509225) (lf 66527500509225)) (lf 3424567)) (node (node (lf 1342130965958639626) (lf 756691605259616286) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 113813078204559) (lf 738668406630367244) (lf 113813078204559) (lf 113813078204559)) (lf 140203907735787) (lf 3359103))))) (node (node (node (node (node (lf 90119) (lf 3506559) (lf 90119) (lf 90119)) (node (lf 837764100167843978) (lf 864791194616905758) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8781650092566125297806) (lf 882786895388639244) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203773485263)) (node (node (lf 110512261177481) (lf 900827140072210486) (lf 110512261177481) (lf 110512261177481)) (node (lf 466965) (lf 109964048269358) (lf 466965) (lf 466965)) (node (lf 1826967) (lf 8707908115977032499214) (lf 1826967) (lf 1826967)) (lf 134706416615636)) (node (node (lf 6715326495144419672198) (lf 86871083057182) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1126002723126591642) (lf 1144026463994642508) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 843877) (lf 8781478932684030279718) (lf 843877) (lf 843877)) (lf 17114734785)) (node (node (lf 88858040197222780681601030) (lf 954876380364570702) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874249) (lf 6493920521460625080328) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 8781532989073698357310) (lf 136904835915977) (lf 136904835915977)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 13087408224) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189349391) (lf 1116998271308333086) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858316945) (lf 1071953475719790604) (lf 114912858316945) (lf 114912858316945)) (lf 62129722695729)) (node (node (lf 1207006482449645572) (lf 131954281570416) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 101717107957927) (lf 105565330866230) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885013) (lf 8781713109969049321492) (lf 16711885013) (lf 16711885013)) (lf 17114783927)) (node (node (lf 1269787) (lf 113261241565262) (lf 1269787) (lf 1269787)) (node (lf 1144019871287689374) (lf 116011630624780) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 8929278100447367282850) (lf 7231952435987167510576) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178761)) (node (node (lf 22542605918217) (lf 864778000074522648) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560226109437932765320) (lf 6789149491433807593480) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052578913616040) (lf 8781713142954398154832) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 1116982327987077144) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 918839888374759464) (lf 1450033) (lf 1450033)) (node (lf 1990867) (lf 1099009158747635724) (lf 1990867) (lf 1990867)) (lf 16175177961)) (node (node (lf 114908697059465) (lf 1117004870861127756) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653868811560468630) (lf 131954281758832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 6789203550022498926628) (lf 1827019) (lf 1827019)) (lf 16712114361)) (node (node (lf 10551960982613777399830) (lf 918834389206007862) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412128261) (lf 950360688256548912) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443613413) (lf 8707800048277673082928) (lf 16443613413) (lf 16443613413)) (lf 3522841)) (node (node (lf 57727649128457) (lf 954846689523777560) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162573) (lf 8707655911099364409352) (lf 59928820162573) (lf 59928820162573)) (lf 62129722712141) (lf 3178861))) (node (node (node (lf 1122313) (lf 918841537642201128) (lf 1122313) (lf 1122313)) (node (lf 133603213631667) (lf 1116992774689718326) (lf 133603213631667) (lf 133603213631667)) (node (lf 974937) (lf 8707655914397899292686) (lf 974937) (lf 974937)) (lf 16577880243)) (node (node (lf 5704458261) (lf 918817896531591192) (lf 5704458261) (lf 5704458261)) (node (lf 136901614297241) (lf 1117004870659801164) (lf 136901614297241) (lf 136901614297241)) (node (lf 761933) (lf 8560226089090658467876) (lf 761933) (lf 761933)) (lf 958573)) (node (node (lf 417827) (lf 109964048859208) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 1062965524495695952) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 7674728341350577111096) (lf 16040911015) (lf 16040911015)) (lf 3162411)) (node (node (lf 128105521225897) (lf 1144019868669952024) (lf 128105521225897) (lf 128105521225897)) (node (lf 1062970472298815684) (lf 8781505937789120135176) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 1067481769849749676) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 107212585435160) (lf 1138821) (lf 1138821)) (node (lf 1053944578863022218) (lf 9371765731446508404766) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535523156041) (lf 936838887815544844) (lf 44535523156041) (lf 44535523156041)) (lf 1080995317913796814)) (node (node (lf 1006739467) (lf 112163273785420) (lf 1006739467) (lf 1006739467)) (node (lf 7852204053) (lf 12885688366) (lf 7852204053) (lf 7852204053)) (node (lf 9076798002143725928598) (lf 6493992585651732906004) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8121147447)) (node (node (lf 10330573011789929414664) (lf 94569275457576) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216672815) (lf 1004392885984198664) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925349) (lf 8707800042780114944038) (lf 1925349) (lf 1925349)) (lf 17047683264)) (node (node (lf 88859811120685952352403462) (lf 1080980468466057300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99135754527527676485877768) (lf 6493992579054663139336) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835899593) (lf 8781695118660283990078) (lf 136904835899593) (lf 136904835899593)) (lf 3342661))) (node (node (node (lf 2483101701) (lf 136352529252472) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060967) (lf 8855392005370522796062) (lf 61026184060967) (lf 61026184060967)) (node (lf 132505178579145) (lf 1044936275599491084) (lf 132505178579145) (lf 132505178579145)) (lf 13577312605488510992432)) (node (node (lf 25840603750407) (lf 139650862964862) (lf 25840603750407) (lf 25840603750407)) (node (lf 105015777091735) (lf 918834385984782390) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711884953) (lf 7231871364596804927524) (lf 16711884953) (lf 16711884953)) (lf 66528440393785)) (node (node (lf 1269907) (lf 136350985748600) (lf 1269907) (lf 1269907)) (node (lf 12953526449) (lf 950363984509779982) (lf 12953526449) (lf 12953526449)) (node (lf 7047258181) (lf 8781478938181588418608) (lf 7047258181) (lf 7047258181)) (lf 3178765)) (node (node (lf 57727649128487) (lf 9150296712871999160344) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 8707610875103090622472) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 9003083094431732973676) (lf 7449960491) (lf 7449960491)) (lf 3473761))) (node (node (node (lf 4764803079) (lf 878301993499017246) (lf 4764803079) (lf 4764803079)) (node (lf 1369155862660497448) (lf 1080969474960392232) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 102762974726248130400632900) (lf 6789140487533087719438) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16175145169)) (node (node (lf 11879456905) (lf 1080980471888609364) (lf 11879456905) (lf 11879456905)) (node (lf 8120639543) (lf 136351925076064) (lf 8120639543) (lf 8120639543)) (node (lf 2056403) (lf 7010591500505180471332) (lf 2056403) (lf 2056403)) (lf 16711884985)) (node (node (lf 1302681) (lf 1080963975791640630) (lf 1302681) (lf 1302681)) (node (lf 117111747322053) (lf 950373882396278832) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 8781695110963702595632) (lf 16443547813) (lf 16443547813)) (lf 3473695)) (node (node (lf 92919941079177) (lf 819738701508034584) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114897932) (lf 7674647250169005228040) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13429734148749317144652) (lf 3162479))) (node (node (node (lf 9740205152082650513412) (lf 13087801516) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1089973376620322978) (lf 112163072344140) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 974871) (lf 7674674275065304383502) (lf 974871) (lf 974871)) (lf 66528306159701)) (node (node (lf 954846693886673028) (lf 1080947483117223960) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9150449853405433495704) (lf 1117005970171428942) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 794719) (lf 8707908128071660404772) (lf 794719) (lf 794719)) (lf 14093884496544902398014)) (node (node (lf 1466531) (lf 12886081632) (lf 1466531) (lf 1466531)) (node (lf 15503794375) (lf 855758700151930888) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 8560226100085774745656) (lf 1908841) (lf 1908841)) (lf 3326251)) (node (node (lf 8560081976655523119240) (lf 954846690329395224) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100948774286038799349235726) (lf 8560226073697495678984) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 62129856897103) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 12483428387) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 1116994972773449758) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843434569) (lf 828753594659684364) (lf 62127843434569) (lf 62127843434569)) (lf 1974385)) (node (node (lf 13624270987) (lf 112163273834572) (lf 13624270987) (lf 13624270987)) (node (lf 7852040213) (lf 113256140750894) (lf 7852040213) (lf 7852040213)) (node (lf 5973385241) (lf 9002749779680795328532) (lf 5973385241) (lf 5973385241)) (lf 113039213253971786519593014)) (node (node (lf 10268893333) (lf 92368641196072) (lf 10268893333) (lf 10268893333)) (node (lf 106115691405495) (lf 950360685572194312) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990887) (lf 9003074048749571244070) (lf 1990887) (lf 1990887)) (lf 3187075)) (node (node (lf 127005875298439) (lf 136349106503776) (lf 127005875298439) (lf 127005875298439)) (node (lf 110514274869385) (lf 7231862342004387381256) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803241) (lf 8781587035567761784900) (lf 136905372803241) (lf 136905372803241)) (lf 3359055))) (node (node (node (lf 4630618117) (lf 105564056256536) (lf 4630618117) (lf 4630618117)) (node (lf 34637770743847) (lf 1144001175227203614) (lf 34637770743847) (lf 34637770743847)) (node (lf 1080978823360118984) (lf 1098982770468175884) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 132507192107241)) (node (node (lf 113809185431691) (lf 954873085252239432) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015642841255) (lf 9371900852629469298742) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007691) (lf 8781397866791225835556) (lf 1007691) (lf 1007691)) (lf 13872496543863466033208)) (node (node (lf 12550660251) (lf 12886081582) (lf 12550660251) (lf 12550660251)) (node (lf 1614019) (lf 1004403882979688484) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 8707718983484380266544) (lf 7315693605) (lf 7315693605)) (lf 3326221)) (node (node (lf 31339370061861) (lf 94568200912920) (lf 31339370061861) (lf 31339370061861)) (node (lf 13758980235) (lf 7010528434717234380808) (lf 13758980235) (lf 13758980235)) (lf 15906726059) (lf 3162467))) (node (node (node (lf 11208302727) (lf 900827138461597726) (lf 11208302727) (lf 11208302727)) (node (lf 132503030833321) (lf 9150503887250951602216) (lf 132503030833321) (lf 132503030833321)) (node (lf 134704738771093) (lf 8707601871202370748430) (lf 134704738771093) (lf 134704738771093)) (lf 1990771)) (node (node (lf 1204243) (lf 711652313672171544) (lf 1204243) (lf 1204243)) (node (lf 8120639529) (lf 954873085050912840) (lf 8120639529) (lf 8120639529)) (node (lf 2056347) (lf 8781478931584518651940) (lf 2056347) (lf 2056347)) (lf 1007731)) (node (node (lf 1253521) (lf 109963646206024) (lf 1253521) (lf 1253521)) (node (lf 117111478853765) (lf 1098994319367241776) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 9002839868166017318962) (lf 7047274535) (lf 7047274535)) (lf 3195173)) (node (node (lf 101716168335497) (lf 1144016570135068696) (lf 101716168335497) (lf 101716168335497)) (node (lf 130306155323589) (lf 7231952413996934955016) (lf 130306155323589) (lf 130306155323589)) (lf 132507057823949) (lf 3482023))) (node (node (node (lf 110510650499207) (lf 13087801390) (lf 110510650499207) (lf 110510650499207)) (node (lf 466995) (lf 131954281644144) (lf 466995) (lf 466995)) (node (lf 1777863) (lf 7674701296663068655630) (lf 1777863) (lf 1777863)) (lf 8121131093)) (node (node (lf 3691241495) (lf 94568604368926) (lf 3691241495) (lf 3691241495)) (node (lf 105015911211163) (lf 1117009268706312276) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827023) (lf 6789194543922755797030) (lf 1827023) (lf 1827023)) (lf 17114816759)) (node (node (lf 125905692598437) (lf 109960827240520) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503777927) (lf 1062924286097981448) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642313) (lf 8707908139066776682552) (lf 66528037642313) (lf 66528037642313)) (lf 3309873)) (node (node (lf 1342097980609806346) (lf 9372062965723380514840) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 131405666967755) (lf 8707908112678497615880) (lf 131405666967755) (lf 131405666967755)) (lf 69826438094895) (lf 3441021)))) (node (node (node (node (lf 1335435) (lf 13087801488) (lf 1335435) (lf 1335435)) (node (lf 129753983303844) (lf 927847086958428190) (lf 129753983303844) (lf 129753983303844)) (node (lf 62128917192781) (lf 882802288551657484) (lf 62128917192781) (lf 62128917192781)) (lf 62129856913489)) (node (node (lf 147335430619140) (lf 116561118134339) (lf 147335430619140) (lf 147335430619140)) (node (lf 34638307680295) (lf 102266795982902) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901705) (lf 7010591491709087449108) (lf 8120901705) (lf 8120901705)) (lf 16712130743)) (node (node (lf 119309428007061) (lf 11543904302) (lf 119309428007061) (lf 119309428007061)) (node (lf 140200551866551) (lf 1004417075240370184) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925315) (lf 7231925414389403238448) (lf 1925315) (lf 1925315)) (lf 3252619)) (node (node (lf 1035927981061849222) (lf 1144050654458658936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502109321) (lf 8781388844198808289288) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150666052579048063144) (lf 8781713136357328388164) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3473749))) (node (node (node (lf 11074084997) (lf 954846689523687448) (lf 11074084997) (lf 11074084997)) (node (lf 34637770711055) (lf 918826688060964904) (lf 34637770711055) (lf 34637770711055)) (node (lf 696403) (lf 1071971067906097164) (lf 696403) (lf 696403)) (lf 16175194345)) (node (node (lf 927820697673220230) (lf 927853686511222860) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9076653869361651925158) (lf 112163072458828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 7231916400593078714404) (lf 1810643) (lf 1810643)) (lf 136905775554745)) (node (node (lf 1810581) (lf 139647641436206) (lf 1810581) (lf 1810581)) (node (lf 46734412161093) (lf 1004399485067329574) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 8707746005082144538672) (lf 15906709733) (lf 15906709733)) (lf 3408153)) (node (node (lf 57728185999397) (lf 1116987275789402136) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634004080183119200394) (lf 7010555456314998652936) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846250155) (lf 3309923))) (node (node (node (lf 13355835527) (lf 1080971123556745246) (lf 13355835527) (lf 13355835527)) (node (lf 132503030800529) (lf 112161729380398) (lf 132503030800529) (lf 132503030800529)) (node (lf 8117540287063797563540) (lf 6789194530728616263694) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577896691)) (node (node (lf 12013756563) (lf 819738704729260056) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719529) (lf 1144024269400817736) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321741) (lf 9002866882067200196644) (lf 6510321741) (lf 6510321741)) (lf 17114816699)) (node (node (lf 105563720712336) (lf 12483428448) (lf 105563720712336) (lf 105563720712336)) (node (lf 7822338331541218279556) (lf 950373883738456132) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257863) (lf 8781713126461723738162) (lf 15638257863) (lf 15638257863)) (lf 3162407)) (node (node (lf 128104984289445) (lf 954868684320047128) (lf 128104984289445) (lf 128104984289445)) (node (lf 990906280989769924) (lf 8781478916191355863048) (lf 990906280989769924) (lf 990906280989769924)) (lf 1080994218402152652) (lf 3277175))) (node (node (node (lf 110510650499205) (lf 131954482479150) (lf 110510650499205) (lf 110510650499205)) (node (lf 958515) (lf 116559776055380) (lf 958515) (lf 958515)) (node (lf 2023635) (lf 9002893891570336563214) (lf 2023635) (lf 2023635)) (lf 1117027414004498644)) (node (node (lf 12282159251) (lf 105563720646686) (lf 12282159251) (lf 12282159251)) (node (lf 855786745484361882) (lf 139650862661728) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12986944728738600517712) (lf 8707664934791293583398) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 140204578889967)) (node (node (lf 1026913085091496068) (lf 112159850496076) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259986953) (lf 7674485120582419595272) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487820840) (lf 9003074058645175894072) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3522871)) (node (node (lf 10994736874783047434250) (lf 105564660285470) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405532717199) (lf 747675606019325964) (lf 131405532717199) (lf 131405532717199)) (lf 132507192090831) (lf 3383707))))) (node (node (node (node (node (lf 548871) (lf 3539327) (lf 548871) (lf 548871)) (node (lf 1053944578930204834) (lf 7822239229252087496734) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8781650092566125265038) (lf 747687700647411724) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140203773452495)) (node (node (lf 110512261243017) (lf 918841538581725238) (lf 110512261243017) (lf 110512261243017)) (node (lf 958521) (lf 112163071557678) (lf 958521) (lf 958521)) (node (lf 2023623) (lf 8781695092272004923406) (lf 2023623) (lf 2023623)) (lf 136355885383892)) (node (node (lf 1253401) (lf 1080950781652107294) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 1117009263874277460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 9002839861568947552294) (lf 876647) (lf 876647)) (lf 16712081601)) (node (node (lf 88859811120685952419553314) (lf 113259362123854) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 99135754527527676485877828) (lf 6789068426640514777096) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835915945) (lf 8707800055974254477374) (lf 136904835915945) (lf 136904835915945)) (lf 3178821))) (node (node (node (lf 1089541) (lf 131954482741360) (lf 1089541) (lf 1089541)) (node (lf 61026184060971) (lf 1144019869072605214) (lf 61026184060971) (lf 61026184060971)) (node (lf 132505178595529) (lf 1098975073886666764) (lf 132505178595529) (lf 132505178595529)) (lf 62129722499121)) (node (node (lf 147339658502148) (lf 131954483134576) (lf 147339658502148) (lf 147339658502148)) (node (lf 101717107957911) (lf 1080969475899916342) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368537) (lf 9003074038853966594068) (lf 14564368537) (lf 14564368537)) (lf 16577781943)) (node (node (lf 2080595987) (lf 116559776448596) (lf 2080595987) (lf 2080595987)) (node (lf 1144019871287656606) (lf 116012436029452) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876069) (lf 7674674293757002055728) (lf 1876069) (lf 1876069)) (lf 3211529)) (node (node (lf 57727112241189) (lf 7822131139562495524888) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 7010510420318724866056) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 9003074071839315427408) (lf 1925227) (lf 1925227)) (lf 3375457))) (node (node (node (lf 1105927) (lf 1116999920173121560) (lf 1105927) (lf 1105927)) (node (lf 62125695688745) (lf 927847087629516840) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728659) (lf 8707529813608332689422) (lf 1728659) (lf 1728659)) (lf 132507057856689)) (node (node (lf 11879456911) (lf 1144026468625399884) (lf 11879456911) (lf 11879456911)) (node (lf 1515577) (lf 136352328269944) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 7010564478907416199204) (lf 2056415) (lf 2056415)) (lf 136905641238713)) (node (node (lf 10551960982613777399822) (lf 927841588460765238) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681079912863791333380) (lf 1004403883784994864) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 8781587024572645507120) (lf 15906676933) (lf 15906676933)) (lf 3359007)) (node (node (lf 57728185999369) (lf 1080947480969199640) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551661581) (lf 8781442887394336833544) (lf 59928551661581) (lf 59928551661581)) (lf 7315742797) (lf 3244397))) (node (node (node (lf 40133852209159) (lf 12886310947) (lf 40133852209159) (lf 40133852209159)) (node (lf 133602945163411) (lf 1144014372453990454) (lf 133602945163411) (lf 133602945163411)) (node (lf 729111) (lf 9002803819577788989454) (lf 729111) (lf 729111)) (lf 16846315699)) (node (node (lf 14295408787) (lf 927825095786348568) (lf 14295408787) (lf 14295408787)) (node (lf 864792845495894168) (lf 1144026468424073292) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14832804045) (lf 8707800041680603316260) (lf 14832804045) (lf 14832804045)) (lf 1711434936395595868)) (node (node (lf 1351843) (lf 112163072114764) (lf 1351843) (lf 1351843)) (node (lf 5302198343) (lf 738665108095467528) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 8707746009480191049784) (lf 16577781927) (lf 16577781927)) (lf 3195179)) (node (node (lf 128104984289417) (lf 900803494800850968) (lf 128104984289417) (lf 128104984289417)) (node (lf 1695823) (lf 7674728314962298044424) (lf 1695823) (lf 1695823)) (lf 1080994217999302828) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 107212988088350) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 105565599809566) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412365) (lf 1044925280483049484) (lf 53331750412365) (lf 53331750412365)) (lf 1144046262788374734)) (node (node (lf 2885787659) (lf 109964049014856) (lf 2885787659) (lf 2885787659)) (node (lf 303125) (lf 136352327729198) (lf 303125) (lf 303125)) (node (lf 6510288981) (lf 6567779561946705330196) (lf 6510288981) (lf 6510288981)) (lf 8523800691)) (node (node (lf 10330573028832560988180) (lf 92368640786472) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823216672799) (lf 950350789967396872) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990885) (lf 8707908129171172032550) (lf 1990885) (lf 1990885)) (lf 17047617728)) (node (node (lf 100616656707719) (lf 1117009265485086804) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485861384) (lf 6567779555349635563528) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835899561) (lf 8781713133058793504830) (lf 136904835899561) (lf 136904835899561)) (lf 3424585))) (node (node (node (lf 4630585349) (lf 139651064135806) (lf 4630585349) (lf 4630585349)) (node (lf 34637904994319) (lf 9150539910550412492830) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724066449) (lf 1062950674377408524) (lf 114912724066449) (lf 114912724066449)) (lf 13577312605488510795824)) (node (node (lf 43432789794823) (lf 139651064529022) (lf 43432789794823) (lf 43432789794823)) (node (lf 135802505339063) (lf 954863183003811894) (lf 135802505339063) (lf 135802505339063)) (node (lf 761931) (lf 7674593222366639472676) (lf 761931) (lf 761931)) (lf 66528306077753)) (node (node (lf 1269899) (lf 139649520631934) (lf 1269899) (lf 1269899)) (node (lf 1581241) (lf 1004393987374891044) (lf 1581241) (lf 1581241)) (node (lf 7047258149) (lf 9002839867066505691184) (lf 7047258149) (lf 7047258149)) (lf 3195149)) (node (node (lf 31338833174537) (lf 756688303369289752) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302231115) (lf 8781397851398063046664) (lf 5302231115) (lf 5302231115)) (lf 16040960235) (lf 3490145))) (node (node (node (lf 2617368583) (lf 107214867251230) (lf 2617368583) (lf 2617368583)) (node (lf 167133284016168) (lf 1116998271979421736) (lf 167133284016168) (lf 167133284016168)) (node (lf 102762089264516544363790356) (lf 7010501416418004992014) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16175145137)) (node (node (lf 14026940553) (lf 131954482479200) (lf 14026940553) (lf 14026940553)) (node (lf 31339772715033) (lf 139650460008544) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728667) (lf 7674674287159932289060) (lf 1728667) (lf 1728667)) (lf 9187586568371679461560)) (node (node (lf 1302673) (lf 1116992772810670134) (lf 1302673) (lf 1302673)) (node (lf 125907840344261) (lf 1044951123838697520) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 9003056039848619868208) (lf 15369543845) (lf 15369543845)) (lf 3490079)) (node (node (lf 128104447402149) (lf 9150404799263056248856) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082885) (lf 8707664918298619166728) (lf 114912724082885) (lf 114912724082885)) (lf 132507057873101) (lf 3285391))) (node (node (node (lf 9740205152083657170950) (lf 112161730093132) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1089971177395601554) (lf 113262583971918) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 103367511432038938879508502) (lf 8560117990604973473806) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8121131093)) (node (node (lf 1237015) (lf 1116976280136253464) (lf 1237015) (lf 1237015)) (node (lf 1116998273120665752) (lf 1144027567935701070) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 778319) (lf 8781695104366632828964) (lf 778319) (lf 778319)) (lf 14093884496544365527102)) (node (node (lf 1351717) (lf 131954281414768) (lf 1351717) (lf 1351717)) (node (lf 13490512007) (lf 882780298318807048) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642343) (lf 8707800052675719594040) (lf 66528037642343) (lf 66528037642343)) (lf 3178801)) (node (node (lf 8560118009301034123400) (lf 9150539907251877609496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100949364644900102929465358) (lf 8707800026287440527368) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 69826572574799) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 12483428419) (lf 1335431) (lf 1335431)) (node (lf 96768634470564) (lf 1144016570537721886) (lf 96768634470564) (lf 96768634470564)) (node (lf 62128917192783) (lf 855775192826560524) (lf 62128917192783) (lf 62128917192783)) (lf 62129856946281)) (node (node (lf 11476885643) (lf 113262785462350) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 1080980466318344238) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 9002803822876323872788) (lf 6510288969) (lf 6510288969)) (lf 16712130803)) (node (node (lf 10268876937) (lf 1080956279210246184) (lf 10268876937) (lf 10268876937)) (node (lf 140200686117051) (lf 1004403881100640264) (lf 140200686117051) (lf 140200686117051)) (node (lf 1892547) (lf 7231952432688632627242) (lf 1892547) (lf 1892547)) (lf 3195139)) (node (node (lf 819747502366670982) (lf 139647641436256) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128107132035269) (lf 7674584199774221926408) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 9002947964452679057476) (lf 132506789159081) (lf 132506789159081)) (lf 3457359))) (node (node (node (lf 4630683653) (lf 107215269855256) (lf 4630683653) (lf 4630683653)) (node (lf 25841409253391) (lf 94569274654760) (lf 25841409253391) (lf 25841409253391)) (node (lf 941365585509941392) (lf 1062957271447273484) (lf 941365585509941392) (lf 941365585509941392)) (lf 16175194349)) (node (node (lf 113809185431687) (lf 109964249792584) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015642841239) (lf 1116992771199860790) (lf 105015642841239) (lf 105015642841239)) (node (lf 614427) (lf 6789167521225479897124) (lf 614427) (lf 614427)) (lf 13872496543862660726840)) (node (node (lf 12550627475) (lf 116557896908846) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 1004407181514620964) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 8781505959779352690736) (lf 7852564549) (lf 7852564549)) (lf 3162383)) (node (node (lf 26940786647049) (lf 105564660236312) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772278987) (lf 7674611221371986198536) (lf 15772278987) (lf 15772278987)) (lf 16846282987) (lf 3195235))) (node (node (node (lf 13355786375) (lf 918841536971112478) (lf 13355786375) (lf 13355786375)) (node (lf 132504104607917) (lf 954855486422417448) (lf 132504104607917) (lf 132504104607917)) (node (lf 134705007206549) (lf 8781388847497343172622) (lf 134705007206549) (lf 134705007206549)) (lf 7986913395)) (node (node (lf 10134659219) (lf 756688309945958424) (lf 10134659219) (lf 10134659219)) (node (lf 8120639513) (lf 109964048465992) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956932425629850) (lf 9002839860469435924516) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1007723)) (node (node (lf 1581209) (lf 112162669461580) (lf 1581209) (lf 1581209)) (node (lf 125908377247941) (lf 1004417078058942514) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927719) (lf 9002866889763781591090) (lf 7449927719) (lf 7449927719)) (lf 3227941)) (node (node (lf 128105521160359) (lf 900825488791502872) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306960662733) (lf 7674674271766769500168) (lf 130306960662733) (lf 130306960662733)) (lf 132507057823917) (lf 3506545))) (node (node (node (lf 110511187370119) (lf 109964249595950) (lf 110511187370119) (lf 110511187370119)) (node (lf 3825623077) (lf 136352328155256) (lf 3825623077) (lf 3825623077)) (node (lf 2023641) (lf 8707718964792682594318) (lf 2023641) (lf 2023641)) (lf 958549)) (node (node (lf 10268893331) (lf 86871082647582) (lf 10268893331) (lf 10268893331)) (node (lf 138001528610987) (lf 1144030866470584404) (lf 138001528610987) (lf 138001528610987)) (node (lf 2089183) (lf 8560081975002093977638) (lf 2089183) (lf 2089183)) (lf 17114816751)) (node (node (lf 774711505958748292) (lf 1117002668415320136) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8486430125394151096454) (lf 6051171642093026263048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642281) (lf 8781695115361749106744) (lf 66528037642281) (lf 66528037642281)) (lf 3326257)) (node (node (lf 1342130966160039970) (lf 864783498035396638) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 131405666967695) (lf 8781695088973470040072) (lf 131405666967695) (lf 131405666967695)) (lf 110621361578709332567834670) (lf 3473789)))) (node (node (node (node (lf 1597579) (lf 112163273441356) (lf 1597579) (lf 1597579)) (node (lf 129754184655012) (lf 954868684722700318) (lf 129754184655012) (lf 129754184655012)) (node (lf 62128917192777) (lf 936845484885409804) (lf 62128917192777) (lf 62128917192777)) (lf 62129856913457)) (node (node (lf 1207006482449645572) (lf 116561320345684) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 93696104730989123407855638) (lf 918839889314283574) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973286937) (lf 8707691946493453205524) (lf 5973286937) (lf 5973286937)) (lf 17114783987)) (node (node (lf 12416393353) (lf 12483657872) (lf 12416393353) (lf 12416393353)) (node (lf 140200551866527) (lf 1044957718224109576) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925283) (lf 7674647272159237783600) (lf 1925283) (lf 1925283)) (lf 3293443)) (node (node (lf 1384489) (lf 774706007527112728) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 9002749773083725561864) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855486620552901755048) (lf 8707908152260916215888) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490133))) (node (node (node (lf 13221568645) (lf 954846689523949592) (lf 13221568645) (lf 13221568645)) (node (lf 61027123585063) (lf 864791195287994408) (lf 61027123585063) (lf 61027123585063)) (node (lf 942163) (lf 1098992666072973324) (lf 942163) (lf 942163)) (lf 132507192074449)) (node (node (lf 927828394254614662) (lf 954875284275494988) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9076653869361651925142) (lf 113262584086606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 7674638258362913259556) (lf 1810635) (lf 1810635)) (lf 16712130745)) (node (node (lf 14765211796) (lf 102266796376118) (lf 14765211796) (lf 14765211796)) (node (lf 42336097181701) (lf 1004403883113906214) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443580645) (lf 8781532981377116962864) (lf 16443580645) (lf 16443580645)) (lf 3424537)) (node (node (lf 57727112224777) (lf 1144008873553674264) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 7231916385199915925512) (lf 1679437) (lf 1679437)) (lf 15772246187) (lf 3342691))) (node (node (node (lf 11208417415) (lf 1116999920575774750) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 113261241024558) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 7231916388498450808846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846332147)) (node (node (lf 7748434236364146507923) (lf 102264783110168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 927853686309896268) (lf 136902151184567) (lf 136902151184567)) (node (lf 794717) (lf 7674728330355460833316) (lf 794717) (lf 794717)) (lf 16846315707)) (node (node (lf 303139) (lf 131953878761584) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 1044951125180874820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 9003083062545895768114) (lf 15638257831) (lf 15638257831)) (lf 3211559)) (node (node (lf 101716168319113) (lf 105563317600280) (lf 101716168319113) (lf 101716168319113)) (node (lf 1062963875027697860) (lf 9002839845076273135624) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1080994218402152620) (lf 3375481))) (node (node (node (lf 110511187370117) (lf 139651063988270) (lf 110511187370117) (lf 110511187370117)) (node (lf 3422855189) (lf 105565330522158) (lf 3422855189) (lf 3422855189)) (node (lf 1728663) (lf 8707800029585975410702) (lf 1728663) (lf 1728663)) (lf 136355885498596)) (node (node (lf 10671546503) (lf 900806796556959774) (lf 10671546503) (lf 10671546503)) (node (lf 1126004372998078634) (lf 1117024661869101168) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401457348696) (lf 7674674288259443916838) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9408965512754617893054)) (node (node (lf 1026915284114751620) (lf 1080976070419546188) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 8707502788712033533960) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 9003083065844430651448) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178809)) (node (node (lf 102815948431499) (lf 1144008873956327454) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532684431) (lf 792711602964119564) (lf 131405532684431) (lf 131405532684431)) (lf 140203907735783) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p24875 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f340b3817f0a4e15242a7854d17de2f9c5f983330cb20ffc2f38bb68ec31c743b045e782ce05fc2a78be70a922fbc0fd8bc116e20f7c1e3886f0bcd0ffe3bf85ab0eda0dde28487210f7d0abe1468bcd1bf62f8413a8bd704f609f45c48bf3055e0ca619486c51b7d0abe2a68dfb17c207ec5e08b1b163a09d413d8bd71712072c0f082e3055a0abc5d4822d04562fc45be868708aa116424683a5066e01741ff856306ed37ee0fd8bc104522ea40e582db84ea2f5a146c167051a2e2402082db02fe15242a68e0717dd1dfe2d581f685b70a345c480d90082067c0fd8bc102ce389c5db8e2d05b62f5c0e581e11c4a2ea42d28bed052e388c2aa8db10eca1d9c3b485150a36148432a86610dbe1c5438c871d17e61dbc3af87b90a56062400380470a1200942d6813917e20c0c3bf824a9b7f0464175477f8c2a115e37d860a85b70a345c4816705b636c43308dfa85b738b47138bb702ea0a345c480d90082067c0fd8bc116362c7414b82650446388c3b287150e5a1dbc3bf8dbf16e20a1c0478bf30496185433f86ab05b6041c076845908ae04c45f38035014a0efc718c5dd1c5f16c42d984d69b7f389c5db81fb0446388c3b387190ebe1d9438a87870ede0a5c1468b8917de05d40cf81fb17820a1c5f9824b0c2a18946da8bed0ab2073c3608ba91b7e2fa40c2818706f2112422c8001000e14141a48be684472edc1118bc09c5b389c1468b8901b2059c701826b17e60a5c712828717ad088e2d28223056a2f82712ce25176d389e1468b8901b2059c1098bef1c4e380c7034e2784262fbc0ba80d90082067c0fd8bc102ce0bc417d82f903fe08045f08e270a4219840128bf3008e0a1c5eb81cb03c22ea45f682290aaa18940c48e2b849638a63ae87eb0edd389e5f78e0705bb059c6d88be101b2010458d8b1d05ba37fc19c84d708ae1a126ffc525004a06546ff4e1596e22fbc19a8be707be0f1c43c4dff8a4a0094353877382060b0a16ec1671b62036402081fb17822c6c58e81cb05ba0a9c15482e1175203b4114845510ea1234292837500490a360cf81fb17820a345db820b042605d45f7828505262f5c5f981cb03c219845d48bed0aaa14a43128dff05e22f84114824b0ee61c743e1857d0d5619fa6ffc66102ce09b4171867e841737fc0b3817f001a003c70a82710a36082a70ac28517ae038417c829317e638a41718be91bf313a409f428d9c2a0a5c7138e2917e60a345eb81e117da07cc0fd81cb0b4a067c5e08df90a922fbc2d5862503ee1d9438a876f049937e60b3817f001e009c022826f16e22f9c28d8df9077e0f1c2f28bee9c53059c2a6866102fe003c1374e2782ea0a145eb829317e61984362867e9c2b38540f98e25833e07ec0e581e1175216945f68555030e1d7c38c87671c472dc4710c08f03e937de0c385510aae37dc2928bf1078e16bc5f74e1f8ebe38763f687669beb08d46fa8bb69c3704c41804df5847e08f46fa4a3782ce05fa12dca5b04b628da70cc335008a153c1af4e17866a01142a783609c0b0bc43084dfd8fd61d920fdc1fb02ce37f21f2c17f0a9a37ea1efc3e5097e0f7a0fdc167042a083c5f78b71176e38140fd8be7066a153c0be81d903ba2f5c70a8b891c32386c1b084ab1c2d386e22c8dfa9c2f0cd470b83629c33036413a8bcc9c2f009427583b507c112ae00a836f01da12ac1d44e15850a2f5a709cdd5027d1f2605287c91c231e943994e0f89463836274845e9c171cc4704c7db0f11381e3728bf283f72dc401a821517de0f1c1078bb7011e07ec38a8df683f72fbc5b8808f0b56058c0fd4e05811e16ac0b18027008a2f9c1e380a50e5a1c540fdc76503f5380e330827082ef059c0bb417b82ce01142a7817a9c031f6c3ab4dfd9bfa2e241428bd703b205e46ffc54d05262fca6fec04102ee05fc0ec854d17ae37ee1438bf290df024c437817f0a1a08226fcc08f1bee1c543b281f49bef1cb40524df596fa2fc46f9c0931be316ec10447c58b9a1d943f587c48bcf091406989228bc7178c28685e69bdf058c0278237031137b63fe874697d319843414bb5972e0a3c5c44bb182da04b4098827096e72fa45fa83c716e52e9e025855503112e865d38ba1176208a45da4ba79bda2e9c1118ba29bdb08d41108bbc9bd704bc6f4c09909ad379e04985b5041937963ea87908b4b2ea45e08221176d168e2d2850b0b45378e0d681a11731372e27a8dca9bc30e6c1c9848c969716ec3064b4996962d2424646a98d5218a43138d748d5334a43118d2a8cc7123426b86630a4a1b6c3544ddf860a377637086df0a49305660d822b18290eae2aa818a874b0eac23a83a49bb70cd422c854b06c537660b3854f02fd16de2dc85b709ad375e1db84d70b6e10226eac12d025e00926e9c7a91ba31fcc3cd4dcf8fe61ea237ac4f7091a1bd426b4dcd89ea0dac1d884210805372e1b584069b930ec41ed4dc78dba199c1384dc597462eec0d88bc28c2316ec106460f8c22144c3074dc38d4a0c926e0c6ed05ff1d3c3d88804840b081410481310b7a16fc26b42fd85fe135417e413381f604cc0a54dbf8a7e166a6dec4a105a21ad26ddc4ed091e136c27f4db993c60b2c5544db781ea05126dacbf117de186c5e04db3893613ea6d8c0d904dd36be0af817096df36bc019802d16dd36be60580291729) (q (ReplayFast.packedGroup 6 0x2945f383df078e2a1a052c007172e057c0218025008e02940c685410aaa2fb2189c007172e00cc5f7853508920d2c5f381d788b2149a08ec007172e0c4c0038b970a6a14e40c38265030a057c58d8b1d02e2075c148819f17da2fcc363853f023a193c341859d0b4611542ae83a286970ccc1e3834a87571e94399809c85b705b4330826e851b05b4333826e847f1e943c541d7800e2e5c297815f02e21e240c5c1a71751061e0c2832d02da001c5cb815f0ece0a5c15182a517c22ea432381d717da14bc2aa81a702e21d4c3f5875d0316061c0278235047e2df45db82db17e1075e3b382a9054e06140b68b1b163a07940eb8bf30cc2380c363853f01b21a0c17784e9094e0a3422e40a5800e2e5c0af8b1b163a0d8c1b083bf1bc22fb40d383ab000a02945b8476782da001c5cb826d04d6198406c8bf3052a2e220fbc23503ee07d4283800503191d7e2ad85248e330dbc01242238666112c1a441859782001c5cb818503422ea40cf82a502da06e411141858f1206122d2c16d002a09ba139c16d0a26146c0ce801504e509fe0b680130036067428a8272830b2f040b68ba9030a08ac2d2822d04522df45f88be1012638120c2c007172e057c0c287eb0ea60a445f9827f17de14d4189817084ff05b4330827f000e2e5c0af8b1b163a15143238171176a14ec2978db117ce2fb41548335008611646f083608c8f001c5cb831380662dc20c2cba91782061429c4299811a02720c2c7810eca1d740038b9702be0a5c14c82a3030a154428285070aae2f84000800517e205c40fc8755176e1fb42dd877104960c4c30a86e90c1514e60b6853904de19840eb8bf28b43001c5da4539800e03645da429d8c2a177214cc007172e057c14b82a5175206840c34179811e001c5cb815f02f207d213fc2a701b609ba0bcc17917521d9c38c875f0ea607cc0038b9700662f8413f821c823b150417482ef054e0aa408e828d9bc212342ae85a084ff001c5cb815f03ae2fcc2a2827f1b5e1414297818717da0a7414c8bcd17ae1984363867e84ff15140038b9716362c740cf81a10346069c5e08bd717da191c3638bb50b3a168c13c85150a3215742ad8bcd1b621a0c1538277894612320ebc00705222e5a0bcc7870ea6001c5cb80330f862fb42af81d7179a09fc6d7819f04ee2f9c0bc8bef051a149e1488bf2851b14f45f3819f000e2e5c330828d0c8e2f0433f81b50d8e2f5a146c53d0666167c1bc834908921a120bcc333000e2e5c3a980331b5e067c3c38179078e0a3430a834717e60de429f859e850337842cf42778abe05a40038b9704ee2fcc1458bd7054a066213bc541000e09dc5cb427f800e2e5c29385390a762fcc5f382778cc219fc34286c708b22f5c1448b8883af1f0c5f6855f0f0e001c5cb827704fe0a045eb8b8917e61b1c0eb853f0b420de43e28be70f8f116434347c5800e2e5c01983330a760d2422486868f871d4c0038b97006614bc6d781bd0f122f5a3dfc56909191ee60218dda8f1305a40038b97176a09e41488bcd17e60a943308db08eff1f6c3e1476d8b5e177a09bc139026e0092397c7ed0e5d1da63fe87de88af156431e84568e8b1d743f5876f04911c5e38b80088e4715242ef47218b7a135a1ecc3d907a6135a38ec1110e2b1c8c3a2465989a20f820bec1670a8605f22f3c5490b57059c0be45a780ba1232298c33506c50ffe2ac859e87cb0f7c1e38a5c82f316ac0b1808f078e05e2194c05b03350b7639787ed0ee10b6e0498610844706642af8bec82f31f140fc400782f2001a105c0d91c0507ee39087ca82ff1fac3ae417982ce05840b1816517522edc5e6817903962f5c0bf8175050a0a1c5c48bf301b2380c33081ff04020bc417d82f905b905fe0b08ba902f2072c5eb8165179a058c5db816704162e2402083e482f3058c5db816702fe15241098178800f001c1578be703f62f040b382db0a9205e40be8213001e0044013804116e22edc5c4808f05260a1413d8bf317ae2f34330826f052e088c1528e2317521d943b387150e321d7c6fb867f035a1b1c5f642db800e05fa157c167008a153c0be428d8a620ccc01a83c70cee0d2a0bfc17f17e62fbc0fd8bc102ce2dc4143827d05262f5c5e68b89008205f428785430a9e36c45f68be707be0a9415183c717520abc5f0417f97de07ec5e081670a9a05f40078011004e01140208b7117ce0f7c5c483c7051a05fc2d385a90b562fc45db828504f62f5c5e686611c0609bc29282f1054a15645f08ba917da0abe0d6822914790a365f78bc10c2a18946da8bed04c31564360859c82ff2fbc29983c7066615342e687c70e3a1e241a58449050a09ec5eb8bcd0d8a2fa2003c28d179a0b6c157828d179a05fc003821304f609f45c48bf303f62f040f08bed17de18940e58ba90aaa067c1308e2b030d09860e58ba9052e0a741948be0800f07845f681cb17521554157828d179a067c5db8e251c4609843b387190ebe062400385e717de14a41ff45e783962ea40f08bed0aaa067c157817f176e388c3b387190ebe0624003800500021da438e87b90eca1c54396828d179a3894130817302ea2dc413d827d17122fcc2f38be71bb60efc05245e78e5a14b428485a70b5a2fc431b80a5077e17720bfc28d179a05fc020827b171105fe0f08bed03962ea42aa82af051a) (ReplayFast.packedGroup 6 0x248427484410936137c27684ff0f561f9439f82c71ce21b1422f4e7181c2043c737c0f11cdb053c4fe4e6594da0cec734841d1cc939ae0a184b707d939667348a6f07520e9c217833b1cb229b2734c36b08520ea2733ca6d1ccb29bc72cc5c9075e0f2272bc01501d9394e0798db3893613b40888be71b65391e24d871d1b7538161d883e08f67129453889b7058e1e4238ec71d0f651e4624d8dbb01ca1eac3f2873f021e03c44fe814f12411de63bc80f30d261e420bdc2ef02f50d2e3d186b482f71d944db8a7714e605ec1a58a6b09be116a1a5c4a314e229dc53989b70eca3814389417b8eca26dc53b8a7306961c4c26f8e0514e213a433884410eca0b6424d84ed09fe1ebc3d587b10fca1fa439f86b50d7211b42b6810f0222038403281bf095611744908a6d02f610cc66783a9081e394a702c43d09be126c6dd87a90f5e1eac3f987b10fca1e6c3f4873f1c091fc63cd87f09c0b0b64337844d0d6a1ae419d846d0ada04440328e6507490e2e0728e5886971d944db8a7714e629ac2bd838b14e213a41a5438b94d629dc4db8765071636ea3eac1111c0a1cfa3cfc66b0d9d1e467238a5a8f0303cc53147438616296a3a0c79f0ff1116e276878107171ebc3d587b10fca1fa439f8e568697110403584a105b20d2c236846902221d043a187d50f621e443f4838b0d720cec335845a9ccb10cc4904e5789420b64035857b1cad398e0e086328fcf13b427f434b8882128416c857b06961adc23587e70fd21f543d887910e860e2c085833b01c211721a5c4a105b201ac2bd811106961ada730c4f301e2051272ac4131ca91e3e3f2878e9cbf2f9c0854e579cae044251cc62b07d6170c51c4b7d89f20dac2148b7c9cbb1a3435b4e5b887a113a72cc6750e79395e23686b69cab0d9c1c64e5386d629ba728c41d083e105c5368a6b1b9a29ba38fc0090f4a1c7a3a8c4f30ea137c60b58df09c9f14f42924e4d81e2043a6dbc4f3061e36da725c0b114b53926279830b1b6d1f161b587c48f3f1ec43cf479597ee2e740d38bae82271ff43ca410b8226119c0854e47861a390a52ec44114b9391622084aa8fa71f543e94ddb8d4a376c5c44dc599ee071c6e24e4383060a826e5c4271b95376e36e831d026a376c71e4dc189e23702720c671057b128415e4e3f9c4e1ad271ec4f9020204d40a54e3b8762135a70ace150d6937ce27684df0da637ca71cc4a105ae03c433882bd821e0d2c35a42bb8576122c15e4e3781e21cf26e0cdc1028938d626084c3060138ce21e866f08a138b630b86e69c4f37443f04e0f8882383a3b4c769053d38963fe87789c471f8435a47698ed21de23d1c78b0fbd11be3fe87a308dd1a8e34f86a30a493856149810e9c1b11047064e0789721e1a702c7e50f5613fa6fdc6750d6937de40187978faa1e5a6fac6710d6937ce37687bf09fd376e6f983029b9f15d435b4dbf81ca04323e3c4f106221f1a27dc497083e13ea6dac44509ad2fce223844101d92fc602080248f0b11ac08647518f0203c43d981450f0a1d423bdc7e50ef52fa60878be78f562f863f2873e976f1a6c34b85248f8b180c20047478f8a1d1a5dac6db0db214925d4c4450db219a25c4c4f70dba0c7c37f4b7d8172100a5b8c44109ce117a58ec6770ead2c6e220845e94bb0d3422d4a3d89d610941d883dc94730eb41f1490d81c2043a437c44108b51fee3d887ae8fe3039422847cb8bf617fc29247c78be21bba3e2c7fd0f4d1cf624a843d0e791df63c2877c8f871b4c6dd87870f7f1e9c3c5c7fd0ff51d963b28a388f130444142810c8f0f13c4349830f0dd91e0624d84fe8ecf1fcc3f84757892a10f426d87568ecb0564486475781ca1d5a3aec43d091e1d5e228874f9ba636ea39ec451021e1cce3cd87f30e791a0e6e787f08c8f110433d85b70a49169e3d8874e8b431ad42b3c7af0f621fa229cc3bb09ad05c601c81708a4f128c274845c8957139c1a6845c87cb01b43ae87eb0e490d8e2b4856709190ba62dd860a82f305a417482b3091a15a40bc42e982d20664174869b0f7d037628d851f01ba09c21a5c7e906271ec43a142a38a961f1a11ec09709ad08de254848c814b02945eb800705062e5a11ac5b5040d082e0b6820a83f316bc10e41f78b5a08ec04881f883af0164246418d8ab2182a0c3c091046e07e20c2c4a90b321b3a0bcc061033504760498208814b061419685a10a720a945d482a317c20a5c0c28007172e057c052811d04222edc5b88235030e1fac0bc41878eba1d940fb411d82da14e41528ba905462f846fa8a5a814b14e41528ba905462f840c3826302da2fbc5b880a51bea04741f28be6823b010c08e8119823203b208ec00703ae2e5a052c007172e05b40c38539054e0a8c13182a517522fbc08e87530fd61d745b8803302be0a5c3b28be103ee2edc3ac87a50f1614d41548b1b163a07fc052823d16fa0634224834b17ce0cd402184530b4e00920c6c007172e057c29c8297023a1d4c3f58765054a2ea41518be10eba07dc5db818703fe05b41318b710eae1f6c398818d077e0f1c5f3833500860d8c1ae80250a8212aa0c6c007172e00cc05340a5800e2e5c0af8539052e2fbc08e87530fd61d941528ba905462f843ae81f7176e061c0ff816d054e098c5b880330eb21e943c587570fb61cc41548e150626))) (q (ReplayFast.packedGroup 6 0x1ea43d58dd117c20d0453684ef01562e5c53540ab822637b421e89b701e213cc355817b033e21ac4338379086610a42548599074e29d45378365075e1f1423783eb009202ac0718e5b08a2043c1a183450cae0a6a277ca71136e0cec51c4341936e136c52e87ad0fa61eac5f087a91ba21e9c0898ded087a126c07884f30d5621ac43384eb085e10942188a6b14de29d4033806906ce1f1423780ab0e2e396c228810f06760d041c1865709de0a6e2f685ef0bd6142434a87b705361c7c144c1271cc102be4db8a730936053c4fe80f102f602bc3ec84e9094a1d0c53684dd14ba36cc3d58be1021a03841448b1b08ba1e4433d803f010a0d7a3a1c9b714e612945e684e9093605ec434886d0e860304039807b010a1f6c22e83dd01ce0ed40124bcd89361e3c3f2c7ab09d91f6e19d8a6b0fca0e241f08367076229ba3a1ca73029e27f40bd87db0b2a09743a147d9936e29cc24d814f13fa03c453887cd89b629743d58be11b7d02be4db8a730936053c4fe817b00ca1f342ca825d015e29c427484a50e8629b426e8a5d0f4e1eac0898be10fb22f34437845d0cf603ac7388a37058e07c25e6c4a509d205ec12e8595136e38645d3c1f1058e39c43628b1a8fb312943ec870114f11d0e25284e902f621a4436874310de11741ee86790cf603ac07383b3076a28dc2928025032607b23a1c0d3136e126c078817b06b20d5c51b81f105c6298c3a187fd8f4e13b23a1c0a91bda1d0c0a440af936e126c05747cd80ca26dc539849b029e27f453a87fd09d212943e684ed0f521eac3c6876717c21f6c5368ba710de117433d80eb1ce2178c51b85c90506339a5d3ca6d09ba29d419d8e19174d2ea634e86ce974f17242f183c919ce12d414886e68fb729cc4db849b14ea13b43d387cd14d6053c4fe80f10fb62e9c51e8a6e8fb729cc53a87cd14d626dc0a789fd01e221a443687a7174e29bc27483b107c213d41ab83590882177c3ed85b101a60f6405b8dd4974f044c6f683670fe51f36252817b136e16641d2834d14da137452e87a90f1a1f323fec9b7093629c4057c4db14ba1e9c3d48ded022637440578a6b0ffa29b45cbc33d1473039472d47fd936e02bc53580f10e2e396c19d837b147a29bc3f9ce4b0f891c5e07289b6815f01944db80f102f6067c435886706f212a42cc8e6907520e94537836506761f1472d80ab015e038e01580e300da1c5c39347ed86d60e823f5c2cf1ca51f96535833b007e151c1c4835f06ca0d9c1e9840314dd1f8e01d803f08b9015e02b848c8fbb0d5c43747db89ce0ec406383e107ba10141ab876c8fb30ea41d28e6906ca0d345378a6d075e103c1f585f514b51f3e07e80248f9b0e94734833b069a399a277c4ef1471191e33c86468f8b13bc735420582d608123aec4db0eb91ef627a8dd68f4b109c3e241718a7605c211ac16b0469061e0b081868ddb06ac6f1450383662e9a0b1c1631c41051e279814689db13b4281418982c206220fac16303e907f60b181fc868f0ccc1a3434986660d221f6c4ef07d9114621e8450889b10f4226450189da1402278c4f10dd9050e2798142829313cc0a446ef89e21bba375c4f10dd51bce27886f287e713bc1f943f189de0fc21f5c4ef07d50fbe27783ee80131f6c00447298fb61ca238dc7ed0e351c5e3f687168eab1fb43aa47938fca1f8a3c6c7f30f25196e3fe865a8f071e0c3c647398f4a1ce2395c7a50e551a563e786948f6b1fac3da47bb8fd61f3239bc7eb0e6d1a563ee86948cb71f6432d45098f7614223dac7b50a111ede3de85088e371edc28440098e36002227dc4ed09f50516279814494bb126c27ec4ed09f91fc633080db054e09ba3eac4a309ce2972378c4f10de11ece3468dbc8a4f110429341f782c607da08ec16b02390ca60b483288f6305ac6f347af82da380a3cfc56516951e6e0b68dc68c2305ac308435b866a0d6a1b0c33506c119a6222866881bf111c06f419d82d206720cdc169033506660b48198832f05a40cb44618882118222ec44108b90ef619c83bc86bb0cd41ae435f866a0d7a201c4f5080508360b5820c840f05ac103420982d60822202c4f50809100627a8400880f13d4203440989ea102237fc4f70dfd1e460038b968f0302945e6427182da09c2137c16d04dd09ae0b6826a84db05b4136473f82da36c227fc31b1c7912ae34f8ba8826713e4099444f807e0f720bdc7b302f626dc2278920829713e40a5444f94e6126c2768765089e29ac03582d309be39bc3ea444f889e164c539849b09da1d943808a7909be13fc3d587e50e7e12ac53884e905a639c45348779826204fa255ca730eca0b4c21e849b09da137c27f87a90fe61e9c3fe84a90ef2298c34e879f0fe1117e3c0810e889f29d45398765089e29c41698e6f093613b426f84ff0f521eac3f987e50f261cfc26f84e9088212a424d81111ce2019422f852709561b04732444f9cda29d4539870f09ee113c2058417083a29bc536836b076213ac1f0840107ba151c30285de889f03c43b2844f05a6391a227ca75089e1d946dd87af0f621f5c53a842f14da17243c881c71cc5113e3b28dbb0f5e1ec43eb87a90fe61e6c26d843d09361e4408481c70382113c319833b0b8617241ef8a6c9ceb03940874e7386da12323d9ca7302f60b1c4db879114e229cc4db87b314e6) (q (ReplayFast.packedGroup 6 0x19ca538c0b7004929be2758a3d07620d842a383e094db016c0ce4a6b88463722534c31d0dfd298e132866894b7163c2924a398a9e14c24fec7970f5924862078656809b013449049b78bde0fc41f7846b096e050a026c155009921b616b86b48f0b38fc22847418cce1cfa225c7410dcd0e3e1c7838d08961e12435c3cb10d312d437347d989c603943ec48678676038422e47fd88d604423f9c4d107c51f960c886a70ad51f6e251867b06a621ba3ecc67708a11f3e2cc858f06bd10f624d80e508791f3636986ea8f6b0b5c087846d0d691e8e399810a8f4337b43c587779c0e36da3b9c3b70bfa1002026c04d12411db6369868b0dd51d0e3c387a30f6505ee187817b0f0d1c7e34584f087fb16dc1fe83bc8e370b4472e471786d6100a38ac3b507b91abe1b383ec8d5b1c6c3e046958676038429346878766135a14dc1030f9d05ee40280af8b4e0522026c04d14e602bc536841914d6102c0bd80850536165c2078a6f136e126c1d2833b1cd2128c5388a6d09ba1f9c3d48dd1147102be0268a730d0e29ac2098a6f053602bc53b89b708160ec424d886910da13ac51e83e10676170c26f85090fce29c43d483590ece1a5420286030ce229e436986e68d2b02dc05a802501ce384a343c17b053602bc53b8a73009a102c4db80850b2e0e9419d834d14e2126c284c4db0cde36ec22fcdd308990a6e539804d081629d420f841d082e29ac5368a6f06d60ec420084eb147a0f841a7876c815f29cc26f89b709360134205817b015e29bc14d868714ea16542848a6b083229b41d8845f00ca030420285e90c0629e436987e70f4e1eac3c58be10dd611b4086445f94e6137c0578a6f009a05ec3438a750b2a1424535841914da0a6c4db849b076205ec2ca850904ba013420589b7029e13ac51e89fd01a60f8407880a90baa296c34a8a7106b228dc0f882e308be298c39d830b1bda052234ac33b02f6112472d83610f42011438a845f03e11a1e728841f018229ac25485991cd10a6e27a804d081605ec434886d01c20a6c53a85950a1229ac20c8a6d076213ac51e868707c20304039807b0baa100c2028dd506c211d41b8864716e11a1e1d8817b0b2a0974070804d081613ac51e83e10baa1c5c53884a516e20d6451b86c503e1142604284a91cd10a6e026841f083a29ac2848a6c815f26dc24d804d081605ec209840f14d629b404280af05360cec53885091cb637443d487e68a1305ec042804d08160a6c284434186820922340c3f509ad19ce72d8dd10f5213f207dc0fb004919b634585ed8da613c22f5c3b108011716343850f0d0113ce24a866f09c6114439e8dd108da388a237c52f1b5d10f626d866f070f13f46e9845086fb16dc306437b8e3e1eda1b4c54106bd0a560c7877282130e1c35840ab8b9218aa026c9b7015629dc16b804d14e229cc4db80ab14ee128426f87e70f4e1eac08987930ce20df2026c9b7029e27f40788a73015629dc26d804d05ae36ca026c9b7015629dc2508a7309b613f43d687d30f5237443d3843d052a053c4fe80f109e605ec0cf886b10ce17b40848e5b08a200bc356866d0ce61abc237804d06f629ac0368433085210bc3928a7514de29b41b487b50b8a17ac31545ed936e02ac53b84a114e6136c27e87ab17c2053c4fe80f11ce90dde33787b2852b26dc0558a7705ae0a521a0c3770eed0a561a085ed14e626dc0558a7709420a54276866b136e02ac3d587930f4e044c53b84a106fb1ecc389869514c50a564db814f13fa03c453980ab14ee12841be8d7309d239c40878461052a333c0228dd8868326dc0a789fd01e229cc0558a7709420b1c3a181110682043a3a1c9b714ee12841becbe10fc90d062f68a730156038417584df06fa19ac4db8065068229ac1638a73015629dc25084fd0f4e1eac08987930d6e1a5453a438788d20e1a34ac4e908821ad4534868908d21a2c0988a7909ee1a5235bc5750d710df6032834114d60b1c2748441136e053c4fe80f114e602ac53b84a102f62c6c230847308ee0cec1be84b30e8629d435b87e48e87097406980a9028637b43fe437d94d60b1c4db8a73015629dc25084fd0f4e1eac089879306f91ade3c787930aea0e1c23486b686fb29dc33886b906fa29a4389870d02621a5636e831d09ae1bfc1d685e90c060fac5374341858e13a425185271c8a2c6c19d8353136e02ac53b84a114e629b426e84fd0f561e4c3d381130cd6053c4fe80f102f619fc1a0851b0d6a1ae453a85e508d215b412e86531cd217a45378657875e0faa2f6c9b714e602ac53b84a114e2136c27e87a91ba238cc284c71714e1117e0bd89b7058e0b8c22f44ef80860d7a1a2c5f1061a1bc214dc34d015d038e1e884d6815f16641d240ab936e053c4fe8a7301e2126c05780cf01c629c405587cc81c702bc06880cf136e29cc24d814f13fa03c40bd84e9094a038c53684dd14ba1eac5f0829b10de117433d80eb1ce228dc16386c103e10d0e36987c6853726dc53684dd14ba1eac5f087a90f1a1294274849b02f60cec14d8e19068229d42ca8ba68683137452e87ab17c21ea43b3878d093617241e484b50dce0a4c143810e853712940bd84330b320e4472c8a7481c702bc4db8a730936053c4fe80f1085e10945358a6f06ce13b43d38ded02261fca055c9b7093629c426d8a5d0f4e) (ReplayFast.packedGroup 6 0x10fc32d47d98a96296a38ac4eb0e291e9624a87d882e313dc3d2415f82be05c2332c6650a36145430686670dfd3a46203840506e63a4213bc44104ed3c9e209836707d53c9622084e907fb135c04a83fc9e370cd4290851109d23c6a21ac40908693c8e79182870522334a791cd7d050633ca790c335067213ac21883dc90e71294750487190e217244394eb982620c5c6df48bd89d23ae23cac8bd0f2a06cc0df8cb49e3719fc437444b8cde112a6d0c33506720f8a677cd9f1a86186c6d04bf78c16102245ecbf71a22069467746ed97463c6c3768cb1036e2eaa0a2c46d02890bd617a84d6916722f42078419116522f645e841311613ae62538eb89e3f10ac78ec339066e378a78dcba3178633040d28cf69c970cd419b8e4a9e33129478bc4e908b93c56252845c9e2712b422183370d3a03e42464f11946e09442d54f0f912a0cf444f444b89c6112c22847ed884e1fb252dc45906c124962c38a5a923b2494058891c966b12c425c87508017002c00680be96032c042fa8aec8a0705b40b5830482c305842814b0d961a2cd2786c4c9098e13dc27c83011e170aac1934f098abe06625a3c4f70e1a2cfe2ca870e967701b458fc72b0eb1192e27b864b0e1d2c365868b1f036e2cea586c1b9161917be1d786d30bdd2cf601a8298966b2ccc58981bf16a12cbe5978b471666068c59e4b2f966a2cbc0da8b3e966b06a40d08b349e0f13e47838311141d3c1e27b8ac8961b07145864f058aca0662728c5ad04723942781c311159117362d485cc9e030c3c53f4eff80aa065a77ec0551df7157c0cd4b419df63bf459781b916813bf60d681a116753bee5998b51034e2cf277cc37908690eae1d587589def125c7104ef5833600642924ef3864a0afa778c04b0aad07460e880551ddf15940cd4eed89ee13e41924eeb89ea13dc3074ee98b5a07f2773c04f0482155a772c0550049155e2ab81889dc7174c2924ee18b763b823a3c74702913b862b286129dbf292c523840f14893b7627a84f70c2a183a76dc56506513b6666b8d79037234ba76bc1b9037e2eea76ac4a9095a0222705cbc317ee186c5fa4347806a0d1c705809e8bcb152410985e49c3b023c70e4ed3806636ba70ec5ad044e093470e81fc9c53013c2aa822b049a38a40c445058a0a141c2e64c999da632641478cc49da709ec13c8c909da317d43774ecf86ce104c1f64ecd8be6105c1f74ecb8b5e1772764c60106e21002763c4e70762108c2ea835707b53b161cf8541007e0d82761c49709d93b064eb87d513b13afe275813e94f312742ba8a788bdf105c2f788030dd6119423484fd13fa0faa401c803100a1e5c3fd83eb08c613f22c7c58f0d9d3af66b78d270c4a35b22f0c5b50a92084c2f04ebb859a0b5c4e64eb981d2117275bc20d042d3ad675a8cd1196206bc5cc4eb59d6a068c0dd8baa9d6b2f640d28d009d631f4c3d64ba3974606e40d681c517152e8e75881bf034e2e8a758ceb117193ace09d84d69ccb107c20c88c290bf399442f4387891e0e1a758c1b3195129b62b28a6c9d5f23b420e88e49d5b0fbc755c4af09f93aa626e84fc8d5b137420e84fc8aff1ab42bf4ea782d2059c0f64ea58a2e14743064ea38a1a1832750c4e910dd3a7e18580b1029139f61a68e7c9c4338843f34e9d8942043a74dc6611d33151433f4e978cfe152c22e4e958982130c1814e9386c60672748c3b9004939162518e448e830c0c3a082fc9d1f126c3f34e7d810a39f2746c74714b938563f387ab0f262f8470a4e8b8d2637ca744c6770eb93a1e13e829e8eb71d6c1a34e8582b223aa2d0c5a10fcd3a0e2078a0b875e0fba39ec0e50e7903fe0798a0a81f703fc07d422581ca089239ec4e30e793a0636d86fe9cff380439847b1842e1ec410f4e7d8b2e10cc1d24e7b81ae041272bc00b1cad39e6006801b01d938de26d8e369ceb126473a4e778f7e13f273ac493094227b2738c4e108a139be2ae855b091939b626d84509cd727bc24d8b069beb1f9c3d587931be939a626f87e69ccf19d427087849cb70cf472d47438da619c43a1434b8ce21b4c1a584f09ccb1ad42b384fc9cc71a2c3468ab8937312844dc4e3d8cc21cfa505c0f1141508962718e3c83eb024411281f49cbb094410f4807840214923bec77d100d387670e87709cb304c46df49b989be19c44dc87e69ca70d5407585269ca337f40fe4e4b8952164c1d04e3d81e619dc71e4e478126009271fc6710f691c8e2da87229c7b0b2c39e4e238596043a710c7a10f4d381e19c84d69c0736ec3d487ab1ba21e4c22882850d6921b6338886c9bcf0ddc2b38dba9bc7180c2004dd985fe1bc23c1c7830099375e2df80990411374e40087769b930b5c6e3c68b0d6916462c485910a4926e62b387b2924f01344dc89269b7b00346de4dbf8dba0c026dec4eb1c2536de369868b0dce1ac430b86ea9b67382c1a342d985b215dc35c4a7d89d6135a4dcc04d13721e0c6dd87a91ba21f640ac88d8937705640a888f4937326ec4dc849b14f926ee24a848f13751e0e0ac89288eb71e0c3ad492782b2249a302c6070c0a14926d8c33b07c52f3628a867e974f0ed41f1465f8cbe19fa5cbc6dd0dfd2dc616686b496370dac2004a798f261e3c08448698b9221a41e44a778d2e19a253ac4d307c129ce1b386568ce7136c2478419067a)))) (q (q (ReplayFast.packedGroup 6 0x14342a48eb688732a7441989d28693096c07380eb09d2110412585c90c2a1aac384815902760cac19884391d76325c352829510060d24251868090073aec3528c97052a039c07584e908821aac22a86819e36200c72c8f4502da009221cc4f709d211042e48615077e10e46be865f094621bc1a98e308cbf18541df843b107910e627484410b9218541df87b90ae211546b38c2f1e360f0c6b784390cbe087c494465f92ea13dc0b3854d0d46197c34086fe869318541df86ab08760d242ba841b1b4e374c6d1434985ae279a11fc0390a760d2411f875902bd20f641e8d729beb16d42ee4dd38a7a166c6bac5130bb9329e2da820c956b0104076424b8282092a4bac50d0a3619fa2f0c51b041915c62878e9888c335d466981bf17b5096e197897502b2050412b846104b60efc19585710b9219c46be8285194d15c63558709156a04c436e83030bc219c42b88ca11b930a3c66b4ab58ae22ad264bc2d705aa26ca5b8c2bb058603f41384ab58ce2328447580e515952a666958d750c3e35ea4e2c1eb1e6e07c24bac6ab08c2171241ec41b12e90ae635585c4856f0ae415b848c88c30cbc355825b0e12050412b832b09d21de4230880385ae274a230c6ab077e11842e48c9f0d5619c413d828f1afa354c66986611459118627484610bba1b6c40144618a8a151c23048038a1e19fc7658e0d08ee1bfa287c50f0a3617722b8c2d711d5096e0a086150497092c12b825b0ae117e61d7840f0bea200c378425b907a038426e86711e79095e12b825b0bf126d62078ea8935f0c3c166834a907f03d479882d117ce3a72419c2d101ea1a347204257849617e412b8a99107d095e12585f915322ad44d58c9704ae1a2c1638b7084af26ac64b86d30d160c5424c84dd0ce226d412b87e71c0637cc3d487ab06221d9c3c986e70d6a170c16a821f02ce27144198a17135d26d664b868b093237cc18889b4992f1c140ac88f0942f039c075821f043605d410081ff142e37ea55aca9915692dc624c84dd1be92ad60ac88de94e302d45384a998932038479887ab17c23d1a518c1ff060517e62fc8e84942f37fc35082948bf326ac382824b01c217e43458e3893ab06440f749c18a9a16aa1a5c68b06951dbe7078f068e970c2c54c45f982b2265a2a9c74b1ba5092e12585530ae1168627484d68ae30564482455384963a1412589ab02b21c144cb82d70d16128449c8311069510fe2748e971c1910de707852706a6154a125c24b04b7126426e86710fce1eac3c9868d09322dc2125c24b107a092c4d5843f0e0a056424c84dd11fe106427e87ab0f260b5c33886b50d16242a125c159135610fc2d0883f11be126426e89ab11c6106427e87ab0f261ea43b387a70f1619c41df86ab02620c544e0868b1be61b4c35a86b106221b9c3758283050a0b542b685710b86171c125825704b5092e2f48653086e0f9c2fc87bb0ede092c64b8c8d0a9a3cd24e0c70511e120fe0ac88dc8b4305644d58ef509d2126479887ab05ae1e4c33886b50d161c143bc8962887f10fc2d0883d82b223522d0c43f107a1aac41f8e0f0a4e0d4c2a9866b0932137438282d70b42285a41fc7050ce20b5c24c84dd0fce3cec3d58a310f26371a41ec15911f110fe0ac843e8aff039433a8e70887f13743558ab5087e383c29383530aa615fc38284990fce1e9c3c589d50cda0c444e0457f8cd61c144b18dc91e61154e09883151e6910fe77a87050ce20de424c84dd0fce1e9c3d487ab0f161d9c3c988f10d161b4c70186b50d621b9c375883f107a0b5413a85c70b96154c21f857e9deb19c479887051b923cc43d48dd11de937263d587930932372277ac7a513212ad655a852706a6383c26e84990fce1e9c3c586ab0cfe197c330893f02621c1418083091de92ad646e84dd09321f9c33887ab0f261ea46e884991b921e943828ab49e9b17442924e038cde380a4d5c9ab02a2053c4b74f3d89321f9c3d5879317c21ed2701c68b093213747014f2b8f26284a1e6c4dd08320f324d5c9ab14671aac38949ab82ae26aa509c68d16e1117e20c833d08be13f24d5cf3d135628ca2d0c68b0b4126ae50989aa945b153433f4a1385ae19c425084e50fce3cac3d58a2d0f262f843da8a1301c23cfa79ecf3d02b2264a7a5c5451e933b2c74085dc9e7b126427287e70f562f8479e8f4301c23d1e16b8e4c9e8b13dc36e8de906053cf679e8f4382b223b27a0c6711b913cf60ac8f3d12be3cfe27487789e7b139424c87e70f5237443d2898c9e770b5c7954f3982b2253279bc05503393cd632f867f04ca0c02783ce1908c1129e2538f06879b0e0c1e64f33966a13c2798c4dd1d1d3cbe7268f2d97ce3a3a795ce6708da0e2a794c5f314150e2e270838a9bf7039c07580248e3f1c7c25c8e60909b0cdc221848c81ef03dc06f46b982da05a4160407187520e8c2a0853080df124c6fd400180de000403846b38d66119435c444b8926112a425c84b109a0092783c0e91c193c0621487169ccf12840728e669deb19b44a84e5b89c2396a75ec1691de938a60d68e288d531aa475e473d8cee1cf216cc4a105b1373e24b8dce82f703d40bd46b7892e1ada76bc3111e0139ae7838a8284c314fc1304a5b837a3b5a1a2c69306890e1e26d83868bcb16d42f2471b9cea39aa284c48f0a11196e250871a887f) (q (ReplayFast.packedGroup 6 0x56416c82b90ae2126473487ab17c21e4c3d487671ba21e343d38e25062e396412f86710f66251420e886906761e9416b87b5053e1adc0708527128515c62b889b9129915c624c8e690f562f843c987a91ba21e9c71283171cb2097c33887b30f4a0b5c3da829f0d6e03847228942853f03c44a4868d05a20a7c18589368573126473487ab05b2055c0ac8141065e0cc432d834109320c5c73487ab0cb62f843c981310dba0c0c355867105ae1ed435980e10ada197c79a85710b8a152c15c86a88cbf197c2f28dc88cb72f843c986710f6a18c607083ee8a1311047a28dfa87df04c475f42d982ae056446f815702b205041f782d90683095c4bf42d987de056424c8e690f561e4c4ab82d9127e0ddc3d9865b107e256c335857501c2383c4aa42d992ae205440b867106321a942e4841d093239a43d687d30f561e4c3d487670f4e37b426f80f105b21b9c25c86d10dae2cd436a81430dfe17a4315862f0ade15cc117834087df126473487ad0fa605644af83ef015231d44ac83b11b9a25542ba841f0d622cd44998243045e18c21f7c4eb093239a43d487670f4e37b426f80f102b2050c25c83ef12b20ec4358895508423a744ad866f0a121b9c19d8f288d6313ac24c8e690f561ea43b384df083e19c43738a790b8636c21f7c4991cd21e9c6f68143097212dc3d587930f521d9c08984df082e1f1476783ef08d22554358866b0cde1f544ad444f889e04fa358ce2d0d610fb63a68ded0f2e1e9c75583ec9d8f02c449e4d7589aa13447ac813e94d73b1c6ba477388460ec476484f506d61dcc6da85d5069e29aa6dac5251bba36d274ec4eb1d393ab63a68ded0f2e1e9c7564de38856378a7b6c4eb089a114419d80e11ed71f7c1ee4e3781ca38da1c5c2d70715342e13180de97db2fb467281a51a153da61b8848c8bf313742fc4f678ada18aa7b2c4db01ca19d479e4f63883e10745684f619e42229a7afc5470a613d7609885029eb70b5c16a89b094d31a945344f5987c61f6602187d89eaf063c0314f55883e13b2490c3671d861e9c089892094a708fc5294a6f884a29ba7a9c16d02d20b12758ceb10c613d465f08de89e9f06ac7784f4782da05ac17e49c180822702795c6711e5535ce6b989e49c8703d41858e429e77151c2a2886e9e6f272c799c67114253cbe72b80be9e53170c1ed4f0795ba0c445424ef58d160c447994ed993b6282e20780b114151f2e352831d0f962e5a2bdc2d50af53aee3018ade90d7137c24c814104ae172420e84fd10d61ea2227c4eb09a6113c6ea4e9d869a0f7274bc0e11d0b0b5c73341d780ba075a739c40f13b51d4626f87508c9f193c3894e6789be3cba084c66f021121a627288689c8307fc1824a73881a29ca125c4e3049515ee2bd86b29c7311ec26b42779ca609dc6fd4e278bb20f8235ac6b50e2513ce07284f29c0703c439e4de981c239326f2c0f10285019e033837a8213106c0844dd38c6e2e5a2bbc6030939138616a85768213138419e8575021136466be84d68fc31a9c73946b58e1a190424ec6a5063a2e5a11fc23f0d6a25b2084c49d02111ad60aa86b480e30dac21480708f3b1d843984109889a1e746e88de50fc204222bbc5770d6535f636e8f45060635e62df83bc9aeb377426b4d738cda0c444e14d6b81c204fa153c2a70919335e23486568e330cdc38c486b8f1a1d9c4354c7783fe086a63ac0b1126530d60f282ee98031cbc3934bf786760f225e6c6d3159108166f4820487cb058402583e493db130452147df89a604fa35ac6b5047e277a35ac9ed1d7603c4250823f154a1a3433886b50fbe3894546830b053e09ec15e49ed847e27b44ef4ab986ea15aa4f6c23f146608fc4f68bcd15711c7e6f6878b0e3d2f362508131047e1aac3388bcd06962bf427b831d0d4a1b745cb86370c82180c5468aeb01622fdc2e28d911b120f1461a4bf7877e3c9463b8c75078a30025e6c23f06122f343528b970bd217ec3018a8d15d60ebc0588bf715e2399c3d284690f32044c1f94bf78dba13dc1848131077e110427484d71e8a0ef25e6cafd06222a325adc41101623ca2565c12f09ad2ae611f8ac29487135409f4a398a162f3213bc29b04ed27b616b89de93cf142c6ba47858a2e0cdc28e833917ed124e24987848e971d2c55c423f82ae08fa4bac045147124a606c8270924f065c0cc805f06c51fd60cd805f057d197e6be8d2f0c4a35e22f1c61b1ae1112e04c820c84ef0dbc13b436982ce05ac10b434984f2335a195c16d04c637fa15cc527087508fe338823e84b70e5c1b4424b892638ca11fc34904b6092c195832f09ca03842e4844b0fea1b4409d813d02b218541df82b9087213dc18b8303192e35f45ad83310bc6084c2da84d70bba200c29e865f19ae35ac76c8379047d10e635587088657096c1a4824b0b921854355832f057210e46be87090656249c72e80411d7603b435280d70d03036415f443984b6092c1a4832f027618541df86ab0bc60944384832b08721b7472c830302da036410985b503fe1774288853d03d607c401d8ee488730efc30a8438847f08fc27988ea8873038473c84390bc61a943408f488feb39d456589d3148638cc71382d88897112c37389ed14ae1fd43c982d8907b04c436e8302906734ac6bd86211add200e2a385b30bb90d2619783488d03) (ReplayFast.packedGroup 6 0x23940a480a901a60974431843f148d23961848f47087e2bbc1888a88919310c446480d304ba28ec2338a5091930f9c0a080a90292050c25b8ecf119239e479748c991920c4456e8e7d14a1232651d8e7d1509196e0a0815d093639a43d48dd10f4a196c18a8f470e0e232246bc99108ce24da464c13109d603dc4648989105a10fc4c748c992762674233c31108cd196e0a0815d01ee1c1c32d486b888e1114137483f89ee1b741ac83e107ba151c6da481795020d0c55844678da63b44057880508ce1fec73440af9da2201405880ae8eef1cec5f08ded0f561dda40ac37108051f5614a8bf10fa9202e51d80b1148d202653f80b115411f56492825303e11ed618885f1166a1bbc40287b38ff6169c3bbce8f0966398238fc6931b811b5e24d8e668dab1e1446446b78eee25341a189308d67152c1ed46b18f1637b435880f50eee3a7c49e46b192a224c436986a986223b422fec4df0a01142637085fd0a1119b607881488cb723bc4ce856f129d15ee24d8e688adf137c24d8e208a1313d41d884231c7217aa270c40f19ad0e2e16b82cd1395049624482c281ef03dc26f8499024a038473487a91ba238cc000838b01d22b021c5c4991cd21eac07086d681ef137c24c812501c239a43d48dd11c661eac3c987a70f1604ec09e80f700021aac1c5857b02aa277479b84411ae613dc36e831d14d2135c38986031af90e2e24c8e96824b126400080f71cd21eac3c987a7022637b42bd81550a120e2c2708abd0d4a196c4e8812509d215ba092c1251cc1196e35583090ade19b42748a428717142424c800101ee39a43d381131bda1eac2bd81550d561b7432d86a90d660c7435a8a690d621c4c2f485c50ce2180c6c4838b1ce51ace3c984991e6e3cfc33887b31eca2a8a354c6dd0d562a1c4ec89b901e22a7c0a48a6901623aec389465b8a121b7424c800101ee39a43d587930f4e044c2bd81550d560c2432d86a914d21c4c2f486030d620e2c76c89c2871703c41c58a0b1eca2ba21c5c38b15151ac636e8a690d561c4c301813109ee11042748d908d53126479b86a906161de47b284e915451aa653f868d0d61196e36e813109ee126400080f71cd21eac5f081550d562a1c4ec830b05ae3d940788a9f02222b8435a8a6900ca1c4c3218f2501a5142624c80011cd21eac3c987a70f1615ec0aa85091ae604c46fc865b0d161acc38f466d8dfe1c4c2f486031506282c55f4509959214244e8457b81ee000433884991cd21eac3c987a70f16044c3558967126a284c4a989410af625cc36e8a690e2617a43018a0b12d115ee188866c8ae70ed404d45718bb20f841ef83b30896087410d8255055d0d662218e0685c303843bc40f7893203dc73442578ac6183207bc0f70d520554000895281ef04c42b982570d5203e43d587930f4e044c3d484eb00021aac35b86a5063a1ad43898b971ea617a4301863707be0f8419a83ad076a3c9c2b886710af62ba452380e906b20b8414a80f700491ade00086b681ef098c07b457380021aac38980010f521aa40aa86d50f6a2aec2b98ac08f6b04c400087a90d52055436a84df1ba2126475f80e11c6625aa36ac8bd069a2592354c0010d56197c000814102ba1eac5f087930f521264355871308621b542b8867113ba1ed407086a88dab0504000815d0d56095c35b871308623d843d584990daa038409d86d70f6f1b7418e8f4714d218dc18085ff0bf60f7c13283570a491b5e5f087931c7e274236ac4310d5313ac35487df07c10496092813e8d6f1aac38646b386221ac643689c28d531764026465f8c2a1c4a32dc7ab17c21e4c71f80e515ed15ce216857189b6374424c866f1ed915be5608f6513a1113626d844c886f0ec471c840884af000412b843702aa126473487ab0f263cda270cf33153510de24c8e690f561e4c79980011281095e000843704ae1a3454d4257826213ac6b58256800305640ab800109c21a2c24c8df30622236a284c0f105ae1a2c24c84df1c291386000868b086f126473487ab0f2621b2000c00102ae056421b88f0887f110427a83b108463b2453542b989ea38ea12bc4991d0900060ac81570282000430a8257086e260c275849909be39a43d3878b127a0ae409886711ad63cf221bc7050003055c0ac843711da03c421b800102b2126426f899b0d160b5c70a44218762108474e4437886e00040ab8159093223c426f8e690ce21e9c3d487ab0f161d9c3c98db6886f00040ac84991cd21eac3c987a90ece1e9c3c584df086e26e43388db712a110de24c8e690f561e4c3d487671ba21e9c3c584df0d5619c43d282d71e7a36dc35b896301c2264421b8978868313ac26983e285b3121c03142b99dea258a14fce5904ca1b7453486a509d604c4181850309ee11047a284d706720ec43cf82c308f2040c6fd843e8003055c0ac829f00022374040c4991cd23cac3d5400182b2055c14f88ed1012202c40684991cd21eb43e987ab0f261ea43b38dd10f1a137c16c81310dba0c5c1818e590a061aac0a086a514d2098c19785e90ce2138446b82950572239475785c910d621a4373862b006a236436b86d50aea15bc2b981ff11c61edc05d80251c221cac7298081053200042e28b8285731a9414a86dd101a04c428184eb07de0384719850911d10a7e16c815702b2050415c85710682))) (q (q (ReplayFast.packedGroup 6 0x9ec1498cca923b323c13e8c949237186c2e64827805e209c036490f81661ce43b548e78162239607a814891c704ac0a547a381ca1e8c3d248c986da0e9a43dc015003602f2423ca2b047e2c0a413cb1f02bd202615785ab0a860e9a0bbc5e7043605da401c4eb0762108c71347f5809200a403647dd812608323eac31f026a1bae36e84f71b210d261a48ccb050635521a4c275069113863c581130bea138437547d18b6a16c418144ed807a05f2018c031013912be0dc8ed28313013c115818888c732ec66881ad19550a8634982a087d71f443eb81130ff6140427684af08c60faa3e2c441088a1a12379c6a50dfd12de13182a5004a05cc0f6446b8292051c235846d096e12e41f98df70de509b615a8a6c84d709ac13680150a2a06723e1cca10522324208ec5b502391ede15d85150d421fd23d0c103057d1dce33b838687e31d34756879708c60fc238fc67b094a1f72175c32f05d51bc62478e6c889b123c22646b38d42298a2dfc3d31005112e2488e5a84c318f4130427f8b7e112a139c2b505e209fc139820c871f127c1c746b18dca2f22318c6610d0917ae26f849b0f562f843d487670dce196c1498e4c887f1594174443781ea1c7a12ec43f04ba05540ab86b10e261a6436e813109d610dc07c831d14d20b9416185eb057211044b586311d1117ae098879f060510de12e81570d6205544b784df087e1c4c34c84eb02621b744a080f50bd625a415c84370df621ac72c44378dba13dc5cb8309086d17ae26f84170a021e9c4138934886f0ae423d84370bd602a420587470a011ac621f870104ba055c0aa80f712e110fe12e8157087e1c3a2c5c7a1108d1426762803f06c2152c367443f84ba055c38686b10de210fc172869d01f21ae4256813109d621ec44f8ae909ea0ec421185091d9236d42c585d50d661b3a378c25d02aa055c4b9825d02aa055c23389348d6309740ab8155026213ac21f86b112e6137c3db89410f86226c44f87730de11ac612e815502ae10fc35847b78f6e2ba2358c7c50d621e9a3e2cdbb12d51ede3e18aa08de32a8c77b8ad4887f04c40748ebe87db03941c3429f8f4e0fb408987c484ef199439f425d89d60a7c3788159087e097436e84eb026213dc22084d707620ed41d687b70d321f543788159053e137c1ac883513b6278420b85010f4e044c1f7880914d209dc2f48f2713ad20264e580f5104e270a3eac25d0e021ede3788159053e03dc4f146f1853e097407b814102ba1c0c477429f84ba03dc275829f02b21bc43db871309be3a3c3d48dd10f4a226c34c87ab17c2126c07881310dba13dc1ac813f01c239e4733810d058e0b2c16980651546292418e8a691cb20c0c2dd80d904ca1f546f847b789be3a3c3d48dd10f4a1c0457a46f1853e056412e86f10dba13ac09884f70882135c1d883b3076a0eb426f8e8f0f4e044c24d83590a0604fc0708dfb1cce0b1c16582d30e261a643db86dd10120c74534810305861594306480990122a847668a7e8f6f2a9c526831d05291bc614f815904ba03dc218849b09d604c436e84f706b204fc3db80e11cce1c046dc429f89be3a3c3d48dd10f4a097407b814102ba1c0c18b8705131e126c09884eb01ee04fc0708e67058e0b2c14f894e828b37b43c586ef0de212e40a248458a9a1a12210c2e30d9d097612e884513ca13ac210843f93ba0b84744442189be10fc4f089c30686119c40289db0ff6108427d89d6887f04c421f89dd10f73a240708ebe887f20d441b813109d610fc4ed84671385211612e8159108a0fbc46480e110f5235e10d85e7042d23260ac88f109be05647a188c90f4e1e2c1a188da9193140427d841711c61084473484584ba1c1c422487b9d1223a2423c7a70a01211607b89f507de03844228e8913dd21164228847026213ac21f89eb08ce272240bc0d915691d9649281f08dab2f9c08646b78a8a1a1212ec25d0d6e056438746b7893639a43d48dd10f4a1d9c3d3878b04ba13ac0a0815d07de038473382cb0d6e1c244c882c709be1b4c40b83150d3a3d1c46b89850762232473c8da107c6010c076829b04c60afa35bc49b01c2399c16982cb028205743b28709050e1adc36a831512a11b5607380eb0936038473382c701e239a43d487670f4e37b426f81311e8e21ec2e185db0ba61b9c25c86d102860c0c18080a903fe3b1c4a882650daa37fa43dc4eb12a2368448d8f47121d209e0898ded0162050c25b8ecc8d6f126c73487a90ece1e9c3c58ded09be1b4c37385c3104e0c5435b48278936038473382c71cd21e9c3c58ded1e8e239443d8343104e1adc48b890f84a2285a43dc90f1e8e1294220813109d6094472e817510f613d41d8842109ae0f8c6ba8335126d21ee7a3887b142e251a472c467121e3d1c1288813142e1ada3b2c0eb0936038473382d3058e126c73487a90ece1e9c3c581131bda03dc143827505061d94496892f094a110426f813109d61b4c47286e70b86247427a83b10842135c1f18d75066a0d5c51b893702da332a49bc6df0dc224946ee869b0d9d247652f834314f523961f38467123a298420b89b69193170c32dc2870dcd0cae132832a84bb196c0ac849b1cd21ea46e887a50f562f843d381131bda3c84078813109d604fc0708e67021a0b4c03288c904ba226c5748773147a010c537425d8862) (ReplayFast.packedGroup 6 0x36fa38fc4df093239dc3b643eb87d621d2384c38317dd1ace2e485ea87d70564409403980720faa22fc4dd08bd007600f801c8cfb084c391465780ca2632304c7850001026604c8d788bdf139c38f45359e3a0002298cf1f000113f62838dfe89231284436447382723d1200ec01d1b79119e24b8f5488c7126c726443d8dbe1aca1f8c4eb09d214c21f5c53b0eb6057a050c0a11cfe14d2050c033078a02821bbccd1036632aa1acca97138e08944db41a9835606a442641a183420d646e281c303822eaa1acc1a1174a33d40e28d00834306841ac81ab035a2f621acc1a1177606cc69441a1835206c40d78bc282a706840a98463035206c466041a1834212440da81bd19ed06866558ca9038632c20a9c1a1034e285a05ec0bd1a2608cc62d40bd845a08ac64440af99f235441208c6480df1b4c18880ae800302f4037815302b2000441240bd9146054c07b806f80de0544451806f02a202f20a5c335066e0e8406283a6817b01bc05e814f103102f60a986ab0e1a1b741ac84e914f214840a986ab0a2219f436e835909b212643f388970f561e4c4108335066e05341f5840f017a11e42458b890e2617a4320863d12420e8442088b506ee221205ec31f026a007c00c814b029e02f21f5c8871076379c45f406f90a6055c4108153109e01bc42d883109be126442f84fd0f561e4c1f888570f4e044c1f581310d560ce42218f1b09d211cc25184d710aa1b744178a7287e3126453c8f4110c10fae21e885880df054c355806f02ae1c4a037c84f1042216c42e841702a61aac41883eb0e121aac0088023003e006424e884b0d1a0b4403743eb9042216c42e84170a3a054c42786ab0a2e17a43048a7910ae0fc416b806e82a7054c45181591049054e0a9814f07d50fc620784dd08ca11a427e89fd0cad0fae0a9846714de21dc1f585ef10f220844618417111a17cc53d8ea5118e02c434c849d172e221c18483f08bdf29bc233815310ee203c2f783eb0e06207c41043f187e2239a40fc40f09ba14043d3811316b621d2407c5ef0e06229a2f7c821081e0fac2f788d314f621f22f7c821081e13741f585ef0a021e9c0898b5b10fd17be2f7882087d7217442b8821101e21841f585f31091203e2f7885c87d7203c410885710ba13dc34c881f081e0cd419b892107d6215431584a90ada041404183a6901f147428b885d1042215c427860d093a203a43bc15308ce29bc4108a6b116621dc52e8701105f20bc4304a5d904229bc233815314d622cc0ac870114b929f60e181bd171929764578a7b10e921de54088771242297453e487794d61c0445d8a7b10ed2a0653588571242215253ec701118d255e24b8a730226255a0a9c46702a629ba52eca7b10f120be2fa8848903f172442b480f8bde2182406c4a9074d054e410881f09ba103c40e8703105e203c0a9880d14ba1e9c36984e11025203e40f881d1042103c381882f101e204c53dc0b10bea0c441f8846a8bdf13742f7446794f62a244078a7d1042204c2338a80951329ec0a8881c950329e44174a7d903229ee0ac888b029e29ea0a3c0b1028d29ee0ac825d10a528c61868a3094f31b7427b8339088604c453e4a6f905a05644554841866a20ec41c8841081a19bc19e8d9690bf103c4078f2110ad01be42e849909be13f43d58793066a217c6e7806f0cd6215442c84a31d4129b642d823f1181238e08088e2936b128c78d445f891e117a4abc7a713690d261a48957050e0d22535c4331c9529a619a833909d60f6a44bc321003e0064080889694c72fa47344897829e02f447148219042225a1acc4f9026a0d62276c1e309d929861868e8a9043056441044c7899a131c2464a5f892e3952388c5d71e9914ae34e86a50e2100de2958383006d29362a686309487038451bc0f31c4517b673484650bd928c624d8e8a8ccb199413745f9861a17e250bc1a31a5127be3508265057d27ae0ab804c93931294706445189c61142426cbbb174a06845c841058032008c082884c921f0c6416144919a0206e467a445189221142399c30b11cd08ee399844a8447024411d83e9121e07f201bc037044507960f286c705dd03ee07d848c937311b42f641478622051a4dbcf39154d0ef62dc83bc932325643d4450782da05a415d418782fe37f46f78507030d05be0b78caf03662fb20b7c16f037e2fb24c7cc8718f60e0c5c0498d805e2dba4c5c0f7047d261629e85dc92f72cfc36746759cbe1f9a249c67505ae124a138c44504e125e604a80bc92d719c433b8a2e92b734cc69b86171a6916de1e3834684af12342db825692b337443d245a38ab639bc6f08361094a168a11bc59f0b3a1a7411b47c38f860a4c6e449578522331203fc27d069101de03b807f1207009409b8a3082f305e449345358a6a3b4a16fc2df0d3a0afa2bdc57b131e25ac0a8890301ee262a474c41d0a0115ee4b5857b11d12556285855f129b1a14367493f8592390a2bdc96b127e15ec4c5896b12b61c0c4c886d30bd609744bd85c90e0e26322bdc57b1315252634b873e91d3055c47449478d0e14924a2c0610335250e30a870e8faf125c20f86330fae1fec7aa493f82a2240a08ac11501ae03b22eac5d50a4924de7a386dd0d4a0c0c14a8136923b1bec30743298abe0ca20bcc2b102f109ee13d828f052209e464d427b923a)) (q (ReplayFast.packedGroup 6 0x21f601482988207040c7ab41a9848a06a2370c4f50dc1170608085c08d0f11f434342df85be29723b2c69b0ec904d627c81348ff3148443e43fb89020fea1f2c1b307c906a60c081a88fdf19140a945ed8fde17b43fc430782da05ac183888898b701ac20f8579071d2a9e2758aa691c70c844714c1b9c9224d235cc6b91dca028a600c2d715d9138e1658aa087170e2c6dc41fd97b235dc6168d1b19a207f468043fd89c60ff207ac4e501e92fc63ba824897d31e942bd457f894215fa580cb01151d2f9e50e8a270bea28025d5c97700d623ba5b7c385070635925b2c3831b2d088e024822296c3249c15982b112892cee01681bf070a2cec42e411d8426047253ac1150919285e01e85aa8fe713ac7b547c9866e0ce450b444f89d6113a1afc13f0256057211bc1cf0a860186784855f1df6018411b42d9837e0d7a02bc48b05b1014e02980568cb312942548e168983130432c471789821fca2dcc4c314e9060e5438183153d08de02f823687ff1564307860b0f8616e438b83fe8b9b1f242e64b5d9eb60b4c4f14859888221621a3c08d068d2cfe33b857a965700741f7820c963f2a941128af08f3b250411288e081f713e407d40a781761712051c29b0581027e046809e8007028c00180a68c772bcc11289e08bbf395c76a4557845a155a1afc383007108d61bc835e840f16bc31d8211046a081c36e87c30bbd027e0148ee70f3a027a42fc029011a217c3fa45b7805a0eac42e45338a6616da1cbc3971c312c0e14c8af598021ce2570c00500d92ab601a83c31b66029a328c08d0312013c3284a599e0e28621fbc3f71695294e5258af9048e2a323eec5bd0fb927a65298a5891ff2ab411f8ab68aeb23fc4848575120d125607284951ce108f62da827f047a08324c5c98b12f924fe57088e08e4309fc390477d93d226a411f89f08dc716f437146938622051c2fa8dd8868b1a4c1a2877d127d10de187843695c324440358964926f377449b4a8188822a02161c6a705852ac60ba821e89fb07fc10084fc92f3000405c85ad0c11255604089a0926f201c181464f88023a422e6c5290b990cb6196864e81430234050490f8d4a243a183c6dd060d2176016885c895f14bc257401d802600722fdc5ff0bf6180c0008524896f3a9c25b40779e8e01da3b2c51512a9168e28585a289ff0c7449b449392f21d920b7c06502dd0ff60728492826b04d436e84ff07fa1272206c4f50d4e3da21d7c3af0819102619b833908112a9e15c837c952f040c0c782c09513000421584008d5f125c3f3440d881a1aba099c87b0265170609a84f90d3a1702540c363088217bc27389479bba251a343c69b176e37743434a7b8ac61232370c2b90dc237745db8f6894bb1a74252844114ba0afa4bdc69d094a0b8c4bd4a7388823cec7184a5d858a0b8c0bc4a1788060002489c5c9122527f62e98eb6938f1a6c34b87108fdb164c25487ec8b83170427f498d858225162468363128925e60b4816703d12486081829b026e39020f5c19103d5245e2ed8ee2889737442254307863e04d4183451b8a2a146c3064913883a18ba316c5c90c5917061fd848c876f0edc2e045198a32147c30645f98d2617e2473c4d109a60c02121c22f048618ba3dfc4c109a20f722eac7bf0bf9173e2e785d491a70a141498dc68813102400048c78d321bfa45fcae1116705642bd48a7834e2e923c3c21f042e3cec6fa40f58da61a4c07a830f0f0e1ffc40087670ef61b9c32d8e8687f7017423d84d707f625e244bc03d0bcd223620c8ec2910f28fc16589b0910b0f141744675893619d243cc47508ee15aa2d6c33910f1100619b833908020002111c5ad044521e619b8879000121fe62e808d183521f629186a1004a099c33448798856100a0c6c5af0c6a0632339c0e50ce51e86098830285770aec2b287a090ef1b6432e86fe85fb245c2e48912851b0bf414683028f4306640cd86a50f4121d627384a510dd1fee3fd81bb038233023fdcd29036e3342055c41d015517b63c587fb0bd9081e1048dd7040e04e426b486d95062a6c1858a0e8ffb127c3c78be10ffa0e22391c31f0e45173630b85cc90bf1c9c397809e90bb14bc0df8dae83fb023c0d281fc87cb00a41f2459b8a823784246859b10b712941b04859894a12320bdc6d302f5213e25483a29097073c76d471b8e3639d4247849513e10b0e0c882c290933cec2ee46838d061b9a420c5410a7e21ba41dc04102f9203e2a485450ed909c622382708b4316844078b64906308b41198b2a904305ac2228443104120be2658441097a25d470b839707c120862da8e4e835b0a947824189835a062240fc1ad0f3a062240cc1870e5916861e185a08e8b18e47654227844e3ba20d5c819045a06ac3a241178882111c01e81168aab07840be41898aaa062240cc22d1e9d193e365864e902718ec3b1c5af0c191ce6024806c822f045c07643e987d23b9c328c7630e7202ca21dc6510875203e1e38b5c8f87142c286860a8b430f145b040bb8882168200cc019003e02ea1fdc4f508f60fec26b42e998560ba4617434989d60f82174c3c1185101fe03f834883f3182c17481f88f0b133c25e813e8edb1f0c1428283050e325211ccdc3064507f62d6823903f91d7e2d68239011e07f67788e1f03f90bd617b82f48eb71a843af4723826a) (ReplayFast.packedGroup 6 0x3ac037866d07621b84054829b03fe026a0c0c0ad01ea1c0c4ca4127815a23aa07fc9911d1d02b60568181024e137c07f8e8f0f4e1e2c4b186d312661f1c383895e824f1c1c12e84df01fe3a3c0a88019024e1b4c2f583310b8603cc26f8e8f0f5237443d2857b065e0c5428387070d3a07a414a8f3f18ee37ea0f4c4df1d1e1ea46e887a50af613a412e82fd05a60b8436b412789be3a3c3d687d30f4e37b4078899b127a260c168841d0b92326a07fc0ff02ae237a07fc70704ba055c47888ed1d5e094446d40ad81fe060407a899d12c209744c0893b09be3a3c36985eb0b9226642e385cb105620a43d58be10f4e37b424d80f106221384730866d1be605144c48127025202a405686910d1e17a41bd8dcb0f1201a44bb41818e0603fc07a84df1d1e1ea46e8832f01e60c6438286a5105a26643d2857b0302246414a896109d20cbc18c8507141237ec3bc418189be3a3c3d48dd10f4a15ec3b3878d020e0b4c36b871d01c22eac72285271c1e260419d866b12a903fe07a815711dd03d60a880ff01ea262a07fc4991cd21eac3c980f7030203d40a8898b02a203dc47d84991cd21ea46e880f701e61c1427b80f502ae054409886dd093a17a446a80ff01760eb424c8e690f5a1f4c3d4878d09be1aac4bf8901083a172405586711e7a0f2434a857481ff24042bf857a81eb03d40a8890501fe03d412580f103d2200c037c997127201bc4c341e9887203fe07981e901fe03d44ae424b81ea23aa0f4c0f301ea257419783190a0e055c75c83ef093a29e4198826504c603b401d8041043e245c2b28559121e07a40d080ef192e26cc39e8a5681eb03d424c8e690f561e4c07b818182a20b5c345890a81eb03dc07980f501fe054447d40ff88821c1418c84f7065e04c475c86dd141220f41f7849d14f208040758aa70a160caa07ac0f702ae054407f84991cd21ea46e884df07de038407a40ff81ee055c35581511346284207ac24b0ce23cf44d340f382a203cc4a580f301fe03d40c082770e0e26da13bc4df09361f9c3d3878b0da623e43e3893084a31b4c2ea87c68303055c46e40f581e609dc4a840f382a203fc38382b901e603d415c8277132d03ce13b82b9061a0c3c4cb83bf01e60cbc482893913260d141658343122a2574400880504a20fbc5f0877b0b4e0384087810b054219b424f885f0302305207ac905132603d44be430d91d60ae615c8313093605441868e8a857309dc15c815112150c4e15c82d782ae054446a42d189be3a3c4cd86b313050ae615c827705a215bc4b142d184ba0ae413b80ff0e0e137c24d81410ade28547348a031306172415ecb350bd50ae613b80ff02ae23c426f88df0b1609743838eae84ef1c0c07fc15101fd097e15e8ebe81ff097c4ca815704be0ae44b088ef093603fc73487ab17c2253c27482cb1219097e0a88277129609dc12f82d7062628d418784a105a20d2a189c2d704ee097c0ab8743047e12841688f33135e1fa41898b0485af23ac13bc49904be020416b80f70ace283212fc3fd12960ff4482870502ae0ff424880f309420b444ae823f02623ae418b825f04ee1da454944918efa274c0988eb90e0a0c5c13b43fd810203dc47c42d782ae03dc4d042bd8bb216e215cc2b902a2055c38d82bd05ae2adc583822513e10b5e0ab871b02a20ae415e8e6305ae28ac1fe89a885af398c24a849105ae13cc3c989fb0aa62c2224ac9cd135e27ca15ec2bd09be1f9c3d48dd1092a16944b0449589be1f9c3d48dd10c1225ac51489ad092a28ba304c7e70f5237444e787a51616388455945a587de0974070896b0de228ba15ec0f70c123d940408a0685730ae40a8815712ba258407b86091eca284215cc15702623ae4382831704ee054438d82b90efa23fc07985a501e619c434682d1057a039442342b982a226ac3f387a90f5637443c982b917d223ba15cc0f712d6284c30487a5140d09de43586dd09d60fbc15c82768b4b0b2c2d246838b921a0c356494d8a2a161c34d894c8e431c841064ab191ce0f7254ec13904d3377409b8025060209a449b44518cee1142186ca9d11ee0c346544a0392a2242c185893c8e972ac4648430f8e960c341878a028e971d2c51a4a9d861e32a2504c3170dba32824d5c4dd09b622fa4bfc9ab12fd23fe47f8a089317262c482474393a62b3c54e8743159927ee4fd80f1141133163568900955f036c1374345927224144a5834513250a361ea821e827304e400d828c93f71cf455745a58e7a2c1a0cbc199032e14542d248eb82ae23aa4f4c9e913f5235e3bc88d70082085a2b3ce690ace1a2a660c0e10dad118e7968462996325643ff4a63893604c475f80e114c532a6498831111f11a2e34584909943007c009800d0036240a07ac5c901e92c160988b051bd23afa486c90d0ef11da63468f3306161da264dc4b9166a090c0a14955883a21a2304c9551359006600c86088f6f09943db4c9584de01fa648cf470436087c0ff820102e6149414d82c292073d1c481471d893603c438e8e8e8dab126c07886d51d1d145e30480c90a2d27d633586e51ece1b3a4e7c9cf1c4227d250ac9b71c42266a4d1c9a31eca285263ac7650335145e28b851d0c1610025aec6cb0dd9297627d841f0af23ac2332c6171a8d0a360ff828c826704cc33244f385ae13ca444c19f16b9))))) (q (q (q (ReplayFast.packedGroup 6 0x429240258002009219ac6fb0f850b56697829119750b2616482d515510c36141828719d50c1e44382c905a6272a162c3790b3d0aee1a282870506337213dc3630581092e2a2863084373d6c52742198d321c4a104c4ad0d9d074e2b2881283930e0c1f2410f83a60182084c019021221440ad8219106a0824454816702da07240878307050a052c64c41c980320424428815b043220d410488a901c2043e24d8e690f4e1eac3c58be1021e28dc440410f82d205b434e81c9020222b41608f53058e0c244dc810e8213000400c8219106a056c26f82091152148c28f81670212038436b86d5058e0b4c032886309260134129881a82130424078873d1136129470686c502ce05b464c4109858e042210cc01902aa206a104c01902b61aac07b8851060e1c320e4c6a502d205b41908101058905c636e8f5c82b70064450414b84f61b14386410982ce05b4093410586d2013205cc219009901c62858ea2803f00040b58e4680232ebc68281bb196900061bd8071002226d40828a890bd20cdc00083391bc625e405c814b003e03dc42a88610e3e1064084414b802229ba038c01100020ce400c8071017222ac44f88950cde117c448810502e21c32084c011118a03dc42b40b98002041421180b914d1041600880ff80321c4a038c8cb00e2209205cc01900221c34324853480e3004446880010672092c00f88c101722df42d688b70212233a00fc01114da2342008c01f00e200440a5837b0496056c45f88cd116a125c10d401f86f603fc068833510e622f4288837b0496056c28e85dd0412000407f801909ea148400f87c901721c3c37b86bb0d8a041437d8f2502622ec41068b7105760724102414b81fe0dec000833506720cdc2148f010186213a038c011041217a407f824500320dec125815b119e230446584e5094a17241e487f70fa618bc316840b083615b43e4814b116d004607f837b0496056c19a851d0a2211240088071116e233c460841b067a17742e4830d1b2501c62248011041217a41bd80ff048a092c0ad84db00e222c44618e6509f629743d688650fa6094c438862e80e3123c224801102b6086c10e88b8802303fc1bd824b0002004419c8070843708242f480ff048a1ab43d687d31225082607f837b0802032c204407189523c04061807081ff03fc1bd815b0496147428885dc81ff147400f820904360834098800109ea110c19c837b02b6145c36e84d709b202ec0aa8019114620dc07f889e8413147400f820887d72f141c18d3c82b7104c0ad83fd06f60fac2d680a90a6225e412580191146214c44a831109ca1064746866c88270dec2988019115d056e1bd84131086056c451441387fa00041bd83eb0a6225e421584f5066a092c2098f13117a056c1938883112a3c3c20c8d810616214a209c707106d0ff61bd83eb151217a4298897914d6224445b885511760c4436986ef100a056c3d988388793000427a8335067221cc33586e70da202ec098888a86f7207400cc0190099041600084f50d861aec082420984120d0e10d804c843b19dc22f4205843a01320abcd63050a328a0a8ca831e06283a026c15102ae1c0c026415793d6055c46c8783029e267c07b89bc82a30544497815702aa26fa0abc3fd02ae041c0a8820506f62044497892d1bb61c0c0ae420582a21e0c1e480f7029e27fc3c183fd0262055c27b831d0dba20f47b28343088213a410243c987fa055c0a88783102224bc6ed83c887fb0ff40264157809a055c1fec159123d0f2607b88f482af26ec3c1849b1cd21ea46e887a5068613a409880f702ae0b2c6b586d682af0544533870314c905460a8815706f623d20abc3c9009a055c3c184df0da60dec48f88d904ba3a3c49185eb0b921c1c49543c98f0603dc496837b82b201321b3cbe10f5639a20a8c15100990d2e24784db0d050d1666682911ac50bfe35482ff08d50d0e459804c853f0d9c209849701e20a7c761430f848a0c3c189432f872a0e74246431982d6201a18bc61d0c3233b468781a517e90c5618a8d431a9618646a64315862a188c30e8d50862b19946a2431399de18843138da8861f187c3148da4861b034421d418b82de2fb40c5879085fb286c07b8ae485af0ecc1f042d180d61c7215cc4df0da617b437342a189be1b54142871c84ef112c3a440238cf210f2007c00f00460364051425193fa087a125c335147a000200cc159003107a62c389d48303161c0f7412799320a0c1428275191d03d65e58279172103ce0ba8173065502b6258843680df31dc14d401980321c1c07a401980de05444828127030203d403780190936137c079869d02a20cbc48388f71202242c662841d0b921b4c2f887a90f5a37443b387d30dce27d42528be88033049c0c080f500de054400c890712161b4c079815111ee17c424d84df0d3a0cbc3f387a70f521e2c6e887670dde1f343d2830908da23ec2bd8a6307de17bc07582d30cb6039c2e180ad1e22397447940ad815a0a543a586df1205060603782d6824f1c0c07ac06f01ea054448440ad89d61edc27e88d680df02b44ae80ad024e060407980f5132a0cbc18a8707132604c44cb86d312720d0c18887ff100a37443b385a70f4a15ec27484a500de25f427285c90cb62d645398d6080df12942748441132e24e4188813101e2209441183ef0bde) (q (ReplayFast.packedGroup 6 0x5ac05c42c385f6135a099c2c302ba25b44a08133010225c2099c2c302661e742bd413392a60a84380869917120c7c095896d05860e6424d894109ee206c2748e690f562f8451b80e10a12181c09987228587254c371897112820a840c2896d029a23f412e89670e0225b426f896f0d5a17243d387a91bda1d9c37384b918350a864b6844d0732126c1af80e1054225041b38a36854325b4226839909360d2c2bd844912e6206c36984df1cd21e9c3d4878b0ece123c4bd866b0cf619e437389530b8604c4150806505860da419b84fd06320c2418d89350dde23f435485e9076e25a2161c2e30322060412a870e854325b4226839909360d2c2bd844909be123c4bd8953026219e433d82e31cd21eac5f0835f01c20a8408688fd01de0b0a247c48f06be0384226839912da244449f82d30ce9123e4a9834b0af61124226839912da126c1af80e11cd21eac5f08a37128213a43ed84a50882206c24788fd0a4e0da42e0448f869615ec224844d073225b424d835f01c239a43d58be1146e2504011813109d21f6c07580e7094a110440d82a10dae0194169891112f6166422c880d1192120429c871886bf11341a5857b09d20d7a226c34b0af613a4074877912a511264b886e309410d2e4b6848f12a604c46dd87ab0f261ea46e887a7089225cc3698e890cee0384469844d12e23afc19d865b12ce0d2c4b787ed12d2138449a468b85c62ea217fc31105fd12864b88399094225b473487ab0f260e6434589728dc7053447e80f712d9168617e8ae288fb27b470d44138dc63252166c1bf034e2eb2164c2c9149e0b3451f41b18362071c5c541b3996633b40d98b9a844b2b041128a9a87e72c8413c8b2287831e5c1f94399803223820edc4cf00a60dea0c2c66b094e2cfa08cc441088e2ad208bc5a1164a2ca41e08b26810f045c08c8117055e045c22089750a9e111423d847d08e2006404381dd03b60ea42168184810f021c3818117088225d41cc882f03dd0e6626584bd0731021e3818117008a11044ba8167099e11142238575082607bc04380ed1d7d1c0e00c8441022e25d423d8471039e07341d4842d0a9e111423e81858d0a06143894119808a11044ba84cf088e046475f439987320f82378c09b0049045e3c2847b08e2010408b83a71012165c2cc80fe8dc71db406c807e8dc321cc07641258d4e04942b546bb838e29f2316c3850c5a359235ccc2d0c2e30c2347c47f08f6111c34746b388ea11e403142c386360b0c27e440189d210021abc3570cfd1ab626e88e8862b042418a451d8902147228fc1090a3d003e00d800e82ef05dc10b41eb8b0e07aa330c6211c391946115865085f7199c17d40f382d603ca0b6c16d0cc20cda27fc16909fd1a8e7758aa689fb3d1c27e44b1890612c217fc0b10bea0bfa1b8c60106e114e61b48539066d1a5619387408d1f018c012467f8aa60f7a32ec65d0cfd0bee17d86e280a3014400f468d82e6087a1b8c3710b061f92343c8451e3228b2341cb131622135a1facb4f16a2135a079c55901e5082634e8208877b0fd41de421b9112086a338cd290c2e34b20f5c2e303d519be1fe8dd28ccb006c00a80bf029e21ea0cbc2b5032d02261bc80888cc7338c1c18b9c8cb715ec4b2833d12cd191e2b5846c8c630f9437f411b833e054c376811b05cd149e27c852682f307540bc462d87060dfc5eb41b5836a2f0a1ebc10909e60f5a304c4ad01d90eae1d58dae8c0b0a940cb45f187ca135a2edc7fb0bb606fc65d43d78cba3a62071c3d701c517be15582e68bdb03240ae45db838a1fea2a5c96d083a25ba284c4a50802383210cc219172d0cbe2a585090f8a0cba2ecc50b1299037e06f80248baf1bec21f45d589b20f8a290cb1f13bd0c5623884450a410c4e18a830f0c4a0c4a2e9c49310b1174632985950e19173e3a7844c8b5b1294539404d9e862782000c00100990c6618c804c80df01bc026425184a20132134c2690099145e28b804c84bf097c02645a58f6201322cfc8d700990a36146804c827304e4026459199420132288c511009913f627e804c89e713cc02644d989b2013225bc4b7009907e60fc804c88db11b4026407780ee0132221c443009915fe401804c8ae315c402645758ba6013210ac215009905ce0b9804c8427084c026420f841e0132108c21100990806100804c8407080c02645678ba2013212cc2590099095612a804c8aa71764026421f843e013229ac5db009905d60ba804c8a63175c0264217842e0132129c253009907fe0ff804c8a4f04043f045258f0e01320acc99302b22be2291c4371c191486211851f89261b3a28ec4750912121c4c640f38b760cda000c00101e50c66000831880df00040374269800209a228bc0011539144600089028a0f000435c444f8002113a051c001014503ee00080fa89ff000454044fd800224da27dc001128d13ce00089c689b3000448b44b780022482258c0010d0d125600085ce892700045db449180021d6a236c0010e2111ae0008a7080ef000403b444b800213fa221c001096d10ee0008db4887300043e5432b80020caa21bc0011bf50a6e000829a884700044924137800204da209c0010b21102600086048803000432343fd80021a8a1f2c00117690f260008e1286f700046ea4369800237721a2c0010cc50ce60008dde866f) (ReplayFast.packedGroup 6 0x196a09ac89b01c204d40748185070e15ea09ac15d020318b4450814d0732226c24d82a1064239a43d48dd10d4a238c080812b09f21e942bd844109d204d4252885905be0fec3cd86db10f6162c206867b02d904d60a683991136126c15083211cd21ea46e887a50af6206c09a889e86af0dac0a4413589d2110427c81310d6a127472c813501fe17fc132835709f518b614b81328a97152c44a45c1840207fc19544b78c5a35b2174c5c105d10ab615684b70076049a08bc3c1022d1e063c882790f01006600c8eec8e3f006438f412180320482381c0190e0518ee00c863a8943006425041838032060a2b7c0190add0d7e00c835e844b006411242a180320a822d0c0190b4104ce00c8132889b006422648d9803228ca32dc0190cb5086e00c821a8237006408d469580321a520bcc01902f1174600c85d08bdb00642f64219803208622a5c0190a9517be00c85ee82a300640a842fd80320bf21c5c0190715138e00c84e291af006460048d580322f9a469c0191601234600c8ede919f006478548cd8032294a465c01912f521b600c886c919300647794239803208e2405c0191015079600c81e48d6b006435a48c580322f32461c019168d192e00c864a9183006476b48bb80323c3245cc0191cd522de00c8ec0914b0064452489d8032227244cc019113122d600c8a4a9037006440d48b380322aaa458c01915cd22be00c8a44915b006456f48ab8032286a454c019153d229e00c8ae29127006444948a3803225c2450c0191281227e00c8952913700644b648958032259a448c01911f9223e00c896e91170064576488980322ba2443c01915dd221600c89da91070064523488180322afa438c019143921ae00c896890cb0064550486380322baa430c01915ed216e00c8ac090af00644ee485580322a8a429c01915e1214600c89f6909f0064524484780322942422c01913b1210e00c89e2907300644ef48378032272a41ac01913c920be00c89b0905b0064563482b80322902414c0191535209600c8abc904700644e8481d80322b0a177c01905dd1c2e00c870a8e1f0064387432580320c9240ac0191505204e00c8a869023006451d480980322a2a403c0191519200e00c8a7e8fff006449a47f98032270a3fbc01914491fb600c8a208fd3006451147e5803228123f0c019143d1f7600c8a0e8fb7006450047d98032289a3e6c01913490bb600c82ec864f006419347cb80322aa23e4c01915fd1f1e00c8afa8f87006457947b380322a423d8c01915f91e7600c8ac88f2f0064562479580322a923c5c019060a0c0c13283268f1317143fc474d8e021712386c29b13191a4e254885a82d305a4493829b128911a600c870c878311040438e168107020c0a442ff874a05220a3c2ff097202c417f81470d2612d43a6846907811e1e58d81488f07006454745dd8a92177232fc0190cbd1df600c8942829300640a4814f12c9052600c896500322aec00c8a190f0e2964542801915ba00643c480190f06097456884dd0f6a03c47478b3515b21e9c17f8ded028a1df40a485e9085602a42028407097e0ee41b980190f06097456884dd1d1e1ea46e8888f0f4a2b5421b87788f0f006450c878301ee2b6c3808a8500322b6400c87830f0e097455d478982aa275a3c3c0190f062b447b185c90d5a1e9c3d68ded0fa605544eb85eb01e2326a3c1c01915ad1df600c8ad28a3b11ec28e477b807a087a3b4c01903260654176414b8032052c093429382da0ce20abc157050e0a4c64e40df86f6037a0aec01902b91d6e09883388a43006429041818cf619e40ff8319086e064c0c0474f8d8201fa183c019060d0b2600c82c885cf0064173474b9a662ef41c18d30878f0424009800d1cf20f22191c01906450ba66b28d6f078e0ba23a1cc270dca308a3a0c3b5159515ce1d88814862f04bc2b9418b8f2a0c5c0c5473d86ea123402f856a8c87190c48e4285851e0a14667434186823afa38fc3e50e191c6e36e87dc8e330a6c15f43e986f21f62120c72f0139013e027824107d114fe29f816c8e2732fc13c8d1e8bbf042419b45db8076177a1bbc1b7035232aa0d8c1b106ed149e2ed852686ef3ad41bb88a717210dde0df83768d932f6c5ea83c716d514ee29d80dc8243048436482ee89df0de4277471187b23d7a383c1df142d0eae04680dd80660eaa04bc09701b91c1602085548e071bec387463b8c7626da2efc4a50bbd15be4d889f714a2292c2b78a3e815f02f405746ff8b76115a24ac6450c6e2ae424a46f38d8a3a6a284c95b0a12189430d8d8c8a1314246c54421894a1082371c6790cf610dc1018336858708343088e8084e309c416146a98c46185c6b845c185d20f0c4428d668b17039c4e441b19d6a06f40d8452b8f4a22fa293cbd914b62e42104c2e50411142630f8d8e896712cc311861d19e112ce673861719d102b62c584b3015913860d28bdc8503150414040dd81ba0832017c3fd0dfd00ae015802f1809128629582c086630cc43658c34891f13ac1f140f3863a127421e80f31079060e0c18a44889b1b1438944498d8e2d021dbc5bb0632124c53d4367821219e433d85d306ea0cda1afc3090de621b21a5c217047a087a18fc005104d0c6e18d8cdd04fa331a18dc29104f2355a17dc2fb173e09f45c742fb84f20a445e8416b82ce))) (q (ReplayFast.packedGroup 6 0x205420f8242812720ac1298217043e329c4158253043e085c2da83f90cb6041c04983c7028213ac17181f10b2a2612049c82b04a6085c04980d3001a004c10f85b502120fe427484a502820f2417181eb0dc607c4437859509c112b640e83f9034612a425a84ad0cd61a2c0a044b5810a094c1fc81a3095212d40a082e3175207bc0f8854d0322063c42d810909d219e409f85df08b210dc37182ff0776032404d4141828220a225ac08504a604241fc84a90282130c26784c909aa0d2c0b9837b06de20a434e81d7020512b63ab865a852f163402642258b0a12b20a0c65b103a126c0a0879d14c220520acc3870aa6194a0a0c1410e020fe20a0c671103a01343538141104a172420e865b09360a5c1fc8e690f562f843d4878d09be08942f584e9094a056425a8bf68283196c24d8297028239a41d884250692170c2f5886d16691a9e32d881d093639a43d38ded11021ccc40a415982b2196a340c4bf0fbd19c60a787dc8cdf0abc78b89c11d410fe640e882d029e03dc3ee435d87620fe201fc03f06b9196e0aa8822896f01342c684b6880f0d5c21484068c93009414d86808bb71c040a84239884a08e406945c182460bfa2cbc123009913861468984897b1c0402644b7884e0d5c1d044ad86da0e8224ac357080d11ce22083fa88bb12a41ab8148885f00ec407877a85c30db41f2404d829e01320acca4308b901363f4842f02aa056426f804d1d1e1ea46e882e10f4a1f0a1fcc35708050b860ac84df009a3a3c3d58be1093613a41fc89b7146e0b843cb43f989d2129422087e902b21c3c34c88a509ee1e5c36e8131063a127405d847304ba1bac3bc83f901d60a6c246442f89c21f2203bc42f00ed10a6214807680fb01f403b4123824601da042c08500ed01d603a80768107020c03b4431886201da212c42500ed10ae21580768193032403b40d181a201da065c0cb00ed03360668076818b031403b40cf819e01da03dc07b00ed094e129807680e701cc03b40b7816e01da05ac0b500ed030606080768187030c03b414f829e01da12cc25900ed104617885c082df10440b74421896e0bfa043c4cb010d005e00b849483b713240ed43778dbe1e2a0e0c1c106ed0ea67a3866e874b12b42ed437989d61d02010c69d0841003e010800e85f312f41d2409785f2025a015c02900550d6e1bc835a86c30de41b0435d86f20d720a4c3a902910e861d0814887470e8c0a4435586aa0522213c42702910d361a6814886a30d440a4442f885e0522214c42902910e6e1cd814880fb01f40a44395872a05221c9c39302910e461c881488b27165c0a4458d8b260522042c085029116262c4814886a70d4c0a4434f869e05222c2c585029113fe2c68148873f0e7c0a4439d873a052203ac0750291128e251814886df0dbc0a4436d86da0522254c4a902910df625284fe82d73bac1be406f82d601ba2ccce351561138607b8158856720f4182831d0e7d0ac646782b10566131c70d41af89a2134c04c830281fb03f468541a38b320522008c01103462e740d78cd48347068c27041478bea051a0aac15500ed18ee3c88cff1a3235c43af8c2a882f189c30c8d2c881b2a64338861b0c4a35da069c0d300ed0f6e264813e855333941488da2854f0aa415343a589960f041ed4381874a05241c08417081a2f0220bc37f070a2efa1c0c3a50292350c5e183811a7510462088caf035e1b2c6674411837606943658cfe84cf105c20888a6846308cc118866c807b31641168c6080371a8401e801b04ce1c1c051462d97c21ff4433810a86bf0d7c0a84609981e2fec0c48c068bff27a44fc80f714a917f629588448bf322fc430885310aa22242fc88088a4f036421a86cf1752252221ac4a50c1109a67a38268836b149c35d87fb036a2e62043c47b010e10d22e6c7ed081e10644388dcb02910c1609883048b17367c2bdc7091b2515de18588c10f65155e40681488a9735341c18d3e84d7064c0c7886d064609ac2a583430f3e14243cb454b89b21d8c07f887714ed14de19b83e50cf229da27dcd031af631c45ed809f185d13e638780e389ee038a1f5c3eb1a950d661ac863b0c4a186c6d5827d1ab50d66057835909f2187c6878e0b190a027c62044f99aba09f46d6449987062f92235c3e50e1d10ce04685cc84f71a9c13d442d82ce1fcc38a84eb07ba132c26283df01fe15241d9870f07fa0fec797440d9a720e0c6a143fb894a075c21b43c382ce1b042118873102e19a21d3c3a702910e6636080fe81c71b7409880e2870f10b40a4436b8dee1c3a1a3c22d1c56155a190c2af043d031e06380768243048436387c50dda2c345b042e593820b7e10f854501f10a86428882f0dae22d211cc46b00ed0616324870e82bb0c8c11c80a2829b231c387413589ee1c3a099c3fd08d1048e2198148820335fc6398d6918620f0c29b834681f3087c6fa821680f301e40a4407780ee0404448889b04ba227a03bc10111220a8403b80f911461c042a540f9912a0a8411f840f0a9621ac0998577113d01de44a8101112201dc451823f1146040444882a10932236475481330f4e044c44f849d0aee1ffc2f48a0b10d501de080815d112a0a84380888f0b9204d431688a11136139407c8185095a0b9409185fd0f521e343b388690dce0cec44f86d1117a04c4685831d00ee) (q (ReplayFast.packedGroup 6 0x2dac06985af08ae14f42ac872d1bfa058c1bacb9105222f7c0b680f482c7212c1098bb31742058a1b3c6270c7a01321afcb7b176607dc5ee43558f42006219ec11d01a601547778efd0426041a08ecedb023a0ca4083432b8eb60062190c53d01fe161c235814c85f318dc32284f30c8d05360a680fe840f1634213845c83b303fc38784a90de9065638d870e8327187c02640e984aa05d410f40db80a6075c069401781b603a407584e701ae042443a871510de10dc0c9847701ae145400b80fe832714540c98769032a179c20940db81ae145474c86c108b21c5408480eb0a26139c1ee84c501ae145474c843706ce036c220869b08aa014c23987bf0e7a034c1038169860a006206bc5150a16035c34284e70b720f7c22c813e81af0f7c06b81690ab2145402f81090a26108c2c48355009a142c17c81dd03c205cc1988361094e16e41a4838b1d7e13141da8453053639ba0b4c0d700be05cc17c84eb07c23814262816906aa03fa0b4c5130a161a6c349851f03b2077c1a180d30cca075c00f40d780be094c10f405f86aa0f7c1578205064216e427583491c0a3afc02183b5098a132c15785130a1604240aa820d01fe1c3c34d869302d2035c02f849d05e20b9c3a780430a1615ac39e833c81af131426585150a1604241db86430536035c13788e680bf010c1da84c509961454289850b0212239c39f80d905360cac01285a300be0bba1aac25901f50cf61b6843706c1017e28586930d3614541ba856b00aa181402f88bb06fa0d840a440fb8a2a142c084833d020e17ec2b0856308d20f7c10f83210cb2011417c835506c2139c1f08571098a0ed424680fb05360c9c55788e686ab12a40a483a103be0d342ec433d8b060c8619083de866320cc20b85e31a4d0c6e18d8cc904ea334a18dc28304f2354a189ce0b0c4a2f1a135c109039e09aa170c32310da184428442bb9a9e09f469040db8212036c14d82da856f161412f4271910a17cc3fc425f86da0522105c4a901fd079e31c854907aa3b2a0f2c47909120e820f1c14905fe07b4251897483b720f400c416b8dd211a20a8c36f00a605220a1c21303c6041a0a0c49d003104be0298088825b10ac0264107862603be329804c812710c412f4019903a006426d8093029e196c3ee80e508c5026e1ab84290745006600c885a812f12ec1ed403f80ca00fc22f8419067a0e3c0e18d388127024c169865a8033025c1fc8093033e1294337865b020e026c0a180d101de120400c88b916322cdc0a481bb06622d62077c14301a2026c1fc8141012e12942748093033e0544096813f01de21bc1d1820b0a3903be274809b02a204b409f80eb07f2024c0cf84a50cde025c07781410d3a0424220814f08b21b3c2c2839305020a6c0978929056e199c26b83b902d60d7c15d412f87f2024c0cf84a50cde01fa096c3f902821a7408484a50882024c0cf812f025a04ec4e48f190f5e0d5438641518286034404d83f902821a7404b8109094a13a432d810703b60d540a8812f06f60a6c1b7885882a3026c32d810709d20fe42528097028603440ed834d0126067c33780ef0b5a05420edc86f03ca0bfa0a8c3f90126067c252814301a219bc04b809b01de0424102827f0176054417f814906a60b84387415189d20fe4049819f094a19bc102827f0176026c084814f10821b1c2c283e5064a0544138831a82870fe4049819f094a19bc04b809b01de13a42d280d300ee1492077c25902461694069409b812e0fe4049819f094a19bc220814f0cb601ac04d804d04b21c042ed82d3064a2f4c58c8b6116b9026e049865b00d620741fc84a509d2107c23387ab05a618b204bc3f9094a13a43f180650212024c0cf866f0cb6041c06780cd103a085c10f85b51e76124c0ed813f01c2025c439809b01120e7c36782c709be19d204dc3f90126067c252866f019a087c10b8013194d025e0848493094a11040cf867908b2177c112808900aa014c2248b2e8127053c1fc865b105612b424f881d0212050434e82e30126019403d8073013613a404b83c90cf2082c07080cd028607345b882c1061203bc08687770fb9050e10b81eb0dc5026e04980cd1056024c039807b0212050c1e4882b012601ec084807306f60fe40a082e30d3a053c32d81071cf203b40a1829b088e003c06c88c9039a13dc3908216812f20ac049807b07f20504171869d0212110427484a5004221cc2c7858703c6079c3e78217043e16d426c88cb118614dc333823c81270fe441581410212196c0838253012605cc0ba80970026050c1e383c9088207a404d83b5077600842ca870f11860f941bc43bb8cf211642ea409b87f220ac0a0825303d2024c0b98097002604240a183c901c2196c08383c7094a11040978175103a12b40a7823510de19e410587dd104a1b5c20c82750bbe1b8c1dd8343013638bc0648b5683d30b8c0f44097812e050e27484eb0969025e415809302e604240a0814304a60d0c1fc82e30d3a196c08380970232130c00a812d0c92006439044c3821205041fc882b05c61a740128a970bc224a204bc82b04a6050c1a1809302e60fe40a082e30d3a042409f83c9012e2a5a25ac82b103a12b432d88250ce6216a0a1c5c31056207432d84ad093e053c1fc87dd01e239a43d387ad0bd637b43e984b9118a2cd40a18701009a) (ReplayFast.packedGroup 6 0x7c3b783c907ae048c0a840218902021408e401f8276014400982150bca059c022854f07e225d402c823509460abc00f812304be0084236814f0e02015e1bb8018804301142a783c102ce052412f80d306de009404a871f09ad007e11a808480270abc129834300ae059c022854f07e201444ba8059046a004c00f836f00b60084049c7cf0b2603fa010c0c903c5004e2a7804500a208d402b82af04a6034c091804d08520e441cb8343029e059c1f8897500b20f04387805d0026009408182e08027059c1e0854f008a0abc1f8805112ea08d42518057029e094c1a180d3072e0e44091870f09ee055400982031bd60f241fe84c70f7239ec01080fe80bb13dc04c813105ea1baa02cc01501ce0f2202bc0510a9e011411a819280a30abc0b6807300ae3afc269805102da00542a78045055e059c02c805d069201dc129823906c2024c4e480fe81273afc09589ed07de03fc360870f089a09ac0f7405d842a0f54069405982da015c75f809700a2153c1e08167019216e42ba80590cb203fa02cc0cb03ad015e0b681551cae014400a854f008a0fc415781670276094c039823900ae034c02e805901fe024c2ba81350ba5024e2a7804507e20f041a480d702c6061c26286970b35015e15781551cae114c22c854f07820f541e780c9026a01cc129834300ae135c2de80930a2a03ec1b5873c81f7059c21180fe8127059c235405782ce122c241848700ae135c08181cf03960d8c2de851f068901460b681550126395c1a6854f008a0d842a982af04aa0d0c2bf816d002a0fc40aa83c108a606c4028814f0bda03ec1a484c5076605ac30985d083630abc12a816d00e610c4069416d8a9e01141f88167079205b41b08437076a06c42a98431069106c6022854f07e2059c1e4816d06c210dc1e0870f026a0de40d0c6dd0031063e07f870f03d20f920b6c077008a153c1f8816707920d3408a815506f605b40c782150326034c1e980ed078219941ab81d883270214157418f808a153c1f8816707920d3408a816d02aa0f1c15780d702c63814260804d031e07740d1855506861e245a5838b0661063e129818786862d2c083416d82aa0d3440b854f008a0fc4157816704aa154c2bf83870b260d0c083834902c613042dd84c5019619a4151874d0d261b14770832f03dd05ae0b180d30d3e075a0b1c0d707c20ecc2ef4133831e064409b831906720ad427e411d82460522087c723003103d612c804c8197124c09940b989260ff4385409d8d622f12008c1b100221bec1ff408f863a0062013c02717662dac019804d01222eec0478bdb04262e4404e8bd9036a18a429780dd17ae03240468b7a813b009c5d9808f17b6084c5c8803307320a445ef408f81222eec019808f0099024604e8027176608445ed820f0066013430c862317ba096c5ec408f8c3618945ee816317b100ce5b580271766185412c803304262f6c04780030dca1cc439a8bdf0efe07ec282809101722f640d081ef0a5215f44e086ab029e024c2ff40b981222e9430a808f004e2ecc019821317b62dac001873503f6141439687bb0dca2f7c12c8bbb02c61b045ee85a9045a05ac2fb4091804e2ecc0198259012219340e7811d01a502465b5808f000638443ba873503f6009c5d9803304262f6c30a825917762f64294891b17ba1904069811d033e093a047c027176600cc1098bdb16d60efc1e286c917ae153c0228235024500ce047803301e9023e12c821f17222eec30a8b6b174a2134322863717b22f742978347000a0372019c0271766096410f85b516d62e440198bbb0c2a023c3ac87551c221dc414c824f16f6067c19481b4811f2dac257829117b22f7c2af853e804f023c0f98091004e085c0b38b15068616bc2a4814f0172159419b80190eb60da43d0843d04da0c9c06980e30e8902e60f9809106862dac0138163042e2f645dd81a1174a18dc026862917ae079c0648bd516f6206459e408f83e602440138163042e059c2a6808f03de15941a185af02da0caa047c0270122058c5ec8bbb13822dac5c3808f00621cb47088dfd0eea02e40d08ba5030e08840a7815516f609342f6862917ad02e676d81f516f50246013825301722f64130809117b61b945ef40b981222f6c12c804d0c4602760688bd68123094c01385af042a2dac5c8808f006602743988e0105222f7c2a2826117b211bc0d8856506e9009e5ee809117ae009c12c804d0c3218745ed8bd9042a02e2013c09117ae2f740f98bbb16d61984047819f044e1dac708809d004e05da048cbdd01222eec0f98b6b042e0d0c0478549044e1dac708809d0006009c01a83bf17aa0e5c11a8bd90246064a048cbdd03e60964065804d16f60d7c5b580910ed6384404e8003006600d41df8b9117aa08541cb8bdb0c2e2f6205cc37d03e62c5c58a80b904b22dac102808f0a7a0274087872d1ca22e9205cc1f301710df65c8803316d502e65dd80b90c420d9e322804c84b715642dd8b91052203d429f8bde82c72eec5b5816317b60d0c10f825b06ce2f5a12dc5430ab218fc1fb8b7b011a1bfc5e9822f06fa096c1cb8e1117aa1dd42998249033e0b121bec3bf00ee000c1628e11033e2fc20b1c1630c6a16bc2ac837d084a18321bec53d0c6a3b2a12dcb3d05322f54013825a82c718d429e8b6b02c6000c1df8eca82c7)))) (q (q (ReplayFast.packedGroup 6 0x2c12c84eb07ba031c09b8211062e01641f4804302760d8422981090a460064325810909d60f74229844108761cf425880fe80b30fbc00c4053819a002a008c00b00220d3c1ef853d0073033417f4011802213ac1f083df069a002c340815501ae395c129819b00220f7c009800b04a616e426084eb07c20d3406686810072140c1a883b3098a132c00e8259009a014c0c583930736016453a40538022002c12984eb07c200e40aa801d04b2014c173849d0e1d014e00883df0026002c12985b9098213ac1f0834d019a1a0401c8503018e05541a883b3098a132c00e8259077e017c076811501b2013406584a105020c1c27d86a90d72334463780a11ad900e61ef827f00260812008c01900160964275805307ba132c26984c504a6033417f80610422085406381550f7e00741df830305fe094c12c870f01fe1b04196849d00f20044183802700fa00e40d282911a0d01f665b8ccf04463132008c011060e00e4080863a80f3094c03c83071ad101e61298079060e024203cc07919be32e41118c5080f301e41838c2880f3000c3968dfd00f231ac1458c7c80f3217c0fb81bb1a2d014e275800b04b20f4c00c8131019a014c09b80ff0e1e05c415b883e80a711c423a847903b10076005801d00a6031c2b9405380160964275801d1c0a0ec41ee85470b5e004c77581f90bbe111436c804f07b1007600582590a36183c03884eb003a1bdc027813f00f20f4c0b1404f8262006200ec00b07be1efc108864306a9002e0a784eb009e061c00e80530fe60f743df813b099613141d886a30ac2002c03e8665017e036c21a80fe80fb014c3f984eb07ba0ec40278187027602dc48e807d04261efc1818018816f034c0a780530fe613ac1ee83b10016013c0c384cb02761efc35185650ab21584262801d04a202dc2cc80d901fe144403980db0d9a054c05cc85104ba22d205bc04f030e13ac02983dd07622472005c00b0076034a029c04f00fa16bc00982171656013c03e805302d90076027807d0a6a1c541da801d00f2014e266805280fb06341ef40598926156c2ce404f82aa053c275804f0686085c2a980130fe60f7438a87bf0762016421680d280b30d0c2a9814d042e010438780ff0a6a055408284ed0e0e016424e830501b20b6c29340598082053c2f38073039a10dc40b815c809f04dc2758b2b00b20f741ef87bf0cfe09fc109814d05e2041409b805907be14d433f80ff0e1e01f424e84eb07ba0ec438a8155029e395c05f80d30076013c28a8685016e12a411240b789d60f741d88715017e19fc02680ff098a132c044819f0b0e01fc3668179017203ec05b811d06fe105420f8d11190e08ac54a411d990233a461e808d0a7503ee30f8621055102e615d80b90c3a1c4a05cc0b71a9a0dfc6a340b79b3634fc3148d94809f055408284d909561134360804f138a022203ec0170a6d016609d813701f6010c009821f0aa60f4c07f870f00b20d84220805280b313dc082814f09d6013c2c2816b02560472027c1070aa602e403e8107016e04bc02c804d01fe1c3c2548699009d04be03e810509d60f240aa8bf2817301d41b781590416052203ec07d06a20bfa05bc4f70aa61c3a02cc10509d60f24083805900a61efa02cc10506f6041c2758e2f0792053c1ec82ff03ca02142f380590a6a154c06580ff0e1e2334254849d04ba251408d8850809f13dc083810509d602dc027815104be0bfc1a8834f07a60dec2f8404f820e055408280c100ea113c03e80850032127477f85e705ce046c1838cf510fe349c696804f18b902de5a68b4f0c3a2d4a02cc4eb047a05da029c013042e04dc021813b0aa6151c0aa810509d603fc38780b90d2613dc1ec81950dba034c128805300b20f1c097834c80b70dcc05b840280b303041e98105089e00ec27580850a8e0d8402c805b036310dc0c9c1ff003105b60c683d30a8e01e609d8043030e05b47758078830f10c412c81870aa60636009821e830f18dc1ef416d80ee13ac0b687f307ba1efc09d84cb0d460db42ac820b074105b60aa8351069a05b422380ed0f0905b60c985af069a0d44775807704160634388816d030e183c305835d0182097a0c3c193069a3bac1a8818d0e220d3c75f820b030e13ac36c86fd0812045412b418d826206320c9c07709d60f8426085b90996064a0c6c1871dd601dc1a884eb031a0dec26a85b900ea004c1a580c706ba1d8c0e985590d66097a0c6c077031a13040c9c0d70d450636775834d06a20dac388418780ee041428c80c706b905b637b818c82d711142c285de826f13ac2ba82d6826b0a44641412b89ae10ec37c8324824704dc378411d87fa18c207dc5470a82041a04ac2a70fe2123435e82ea808b04fc3de87b90a3d0036006812300ee004c022400d81a2004c146821f042e151c2da823506b6003402184e90ef20832049c013043e1de42a384ee80f302ec1b040518dba0aca022c0d1043e151c07c4021889607fc208831d0e31007e16e824e8027153c0228051046a0abc049801300a217940b380450a9e0fc44ba8059046a128c15783c1003e143c76588490b7e16c4010805b06de01e4081826f060a053c191814c80b70dec378402180420dec718848509020762010c4a306de01e40648148803f004c02889750a9e011411a84a307e20abc1e081670042) (q (ReplayFast.packedGroup 6 0x3ae09680f101ea038407580a9018219b413b81f881d70384103823b080d02d627480ff01ce02d4075864e816b110427a80b507f50516232812d0da6013c07880f50dde0514402873b0f32169c33680a90f4a214c274813f040f0384086806501a5080e25484b6840308fc3e341ff852e07b20fecba9074a1db208fc11f05d904ce27b877c80a30dbc1d3401980a20062049c09300310086010801880bb017400c404d82660062019c033009907ee30a8ef883f3081c02641f785f201320d7c1af003107d6159801881d303a402641f3856200620f6c5c10099079e156801883cb185417241e38c2a0b7a0eec411003107663f7804c83af173402640f98c2a03e2043c615010d06060c0801883a718542ee40f381e600620e5c47d0031070630a844c83770dc402641b7809a0ea400c40fd81fa00620d4c5390031069634a8018833718542d641998c2a1d8a011c0230031065e279804c832b18542eb418f8c2a0cd20b8c1710031062e4f780188003000400c418786320062037c06f003105e6134801882ef145c00c416f8b3e00620b6c7b7003104e609c801882d7164400c41678a2200620b1c615087d057630a823682b3185446641538c2a29ca0a6c8e7003104de30a8524826318547a5412f8c2a38c2095c43d0031048e236804c823b18544c241198c2a247208ac7d50031040e221801882031f4400c40ff8ef2006207dc01908720132071c6b50031036e30a89e681af18547a440bf8c2a143a05ccec9009902de74a8018814b396400c40a397120062050c3690031027e30a879e813b1b7c00c409185ee006203ec567009901e631b804c80ef180c02640718b2a0132031c601009901862c1804c80bf160402640598c2a1832029c5310099010e180801880830bc400c402f84ca0062014c2f300310076131801880232de462f838318c5003e3d2880880171f1418a40038052002c0688011043e14d42ba8217003a003408280cf001e10c4026807700061d2c0c280cb04320b0c045802f00822f8c6198cdb036e14ea020c61f093100be6c1861f1b09000e00580d10022087c2ba8217165604ec014853507a200340a784eb020a033c0078431009a01dc1df802f033e07b40f882ab04e6233c19183fd01c61b74226804107e60bec00187311c02010c5b1861f16bd010e1c1815f1671010623d847f08e22d2434183f505b22cc2017c00b01a200440aa80cf001e00bc0da85ef0dd900be00c800b005e10c418e870e805f053c05c83228053002c21284310c1e1bec005800f019e0074218842501a2004410f8575042e2cac09d8eeb0f3e1bb40f683d1029e13ac064836b09ae2cb4405885080230074005800d02aa13ac06881050192033c0078431009a10940218341091e0d0c5d38041076600bc13f80110a12396428d80710c1a158c40b873f0b56040c21b4011801610c4381802f001603440218343001a123c218800f019e05541a0827f063a041407f8011089a1b0c4e081ef03021d9472b819c8023002c218804301a2003c07f802f068600342478077019e03240aa834104fe0c7417884c50996010402683bf10ea395c08a8011081a1b341738e93033e0d641f580290a960c4a014c61719ee382c610809f18c5004600580d1001e010c1a1800d091e01dc06780c9029e09fc17883bf00520a1c13a80111abe08cc634402987d6027437287430052152c63384331a9d010e005815500320fbc017811901c500be00584310e1d00760058431003a1c3c021800b08621094068800d0e1e00bc184848f068609fc3cf821880870c2433e81da805f010c00e8309001600340a780d1020a033c0078425086205d40f7805304260d0438b848f076609fc0178e590a36183439f81e901fd014e184883d10da0b8c07f40438612076c00e830900160034212843104260d04247804104fe086403885aa803b002c0a780d1019e003c2128431043e085c2ba8535003a010c3768019029e02e2021c79f0e1e0c2410c8018803b0c2408281ed0f3e1c3c10c802f031e21b2007c4eb00160034218801d02aa003c1f183410e2e0ecc021854302ce03fc06583c280a310440514043803a003c005800d10760d02008c80704ba1f6a007c00b0192033c0aa801d029e13ac21284310cfa0c5c027813f002220ec275813f0e0a010418b857507a2150c0b381cf0d1e038c1bb869509b21244007829b0aba018c091401180221c140208167001a20ec0e780430082059c06c87af102e00943598ea080870574190401d801603440058217043e16d429e843101fe1b2c1cc801d062a087c00582171042157c06480cf0b8615b4218804d00ee102c02187d71d861eb43e9862b106220440e081a9161d010e4668b45050e2d5200ec00b0862087c27c8018802f080400c40118ab21d8a005c4eb002e0f841ef800b04b2013400e80110026081413f8253019a053c387849d0172062c06b81988023005c1ef8011001609642a080d704a60b1200bc00b04b2004400b84eb003214d412982c50a2a0844098813f00a21c3a013c16f0149005e00c804307a6014c00584d30a6a096410884d106aa08541298681018e05541d983b5002200742818305002e092c1828355032e016419b843d05ce0c1c0138b6f03f9016628a82b30e1d005e2758017086e065c14986b310dd010e29a8011003a) (ReplayFast.packedGroup 6 0x1fda010c0f710861e0c3e58f3101e20c2c3a3401b8006165c022840b1d861eac3c987a7022604b400a814f0b42006c1d780210fee02c43c14021892e03dc79987e4803328c43ed40158006002c022814f02aa00540098019004200942d0821b006600a42cb81ed06ce0ba2014c21b0026106410e801f09d203fc41d80e308410096001801302aa053c02281ff016a125c4d587e70f523744012821d109e215c169801e804b000c2fe40218006004c0aa814f008a0b1c17781ff016a125c4d587e70f52374400f821d0bf9007e00189ab109e1f84168885680330054009804f029e002c07a807d020a01140ba801903c20b8c0f68097003e02740178042803f000c2d0833701f606ec00d895711aa03dc469401b90e203dc4454019802a05cc0ba80f5020a00643528020803300540b98175009e053c00580f500fa0414022801b068601bc0c981dd003e009400c8186804b000c0b9817501ea0d0c0ee819300de004c0aa814f001604140228655031604ac35083090cd6029c54b81ed004a037c24b80d501c2039c3ae89ab117e21843f08857113222742e585c71be61d4436a8691025201a4033401f88d2032c0f48a97057e177c06f83090256008c070866b00b5006e0b981750426015c0918019809a01840f7401582aa053c00580f500fa011410f85c300a600fc00c801b003e07c4038801480370d9c0da401981ea01f410f8053007e170c0aa814f0016011400c82ef003e04840958b5d00363af200fc003115e214441788471e621b4c2f5401b85de15a415286cd03e50066171801581ea01f410f8053007e11a2005c0150032006c00582e303be01fa005c01500a603d403e8019007e11a4001801500a6006c03d8085046a011424b8073033e03d403e8019007e013c0aa814f0b86019408286ab032e002c038801f06120174091804d0aa206ec0f580fd00f207dc26e8419111a21e4244836509021ea43d586cf0bb209ec3c6878f0d0e13a4014838d071210dc26b852d067e022c1d6857d079609043e0405d8b86015c0958023005e084c335814b01c2016e3ae82b910c1007e029801f014205ac0bc401f80e2064403c8124803703d403e801500a6006401f8105003e006c44b816d0246016c03f86b700be07f200dc0f500fa00540298019007e007c0aa814f0b860194082804500b6006c10d8197112e041410b80910082079c09382c11cae0e9463a405b81ea01f400a8053003200fc00f810509d203fc0b7803b01ce064c10981dd053601fc0cb8506807f023c0db401f80060b1c0aa814f002a014c2e1806501ea041402282ef0e0e085c0c9801b09d203ac07f809300ea10da00dc01b0f9a1e8c3f0401b800626ac38e87f910ae20d41888677057100660aa814f002a03d400c801b1dfe15bc44b82e703b1006e0aa8015008a053c00c8053019e03d4039807b010a125c73487a91ba2007c0018053046a0c9c0278105027205dc00d8213034a02dc07f401b8a2a104c00d8a3904961b0c71e8f16803f000c24b8e690f52374411a8327020a077c10b8193004a05e4175801b01b21a0478c80b901fa08742fc401b8006052c0a680e1086e02e422885f88033055425e82eb000601140a784bd0b4200540aa8019010a1064029807b046a067c1c580c1019e03d46b28d27185631b400f8b3c803303040678065008a3bfc164811f003201e4207841909ba075c24a871d1109006607a8d2719fe31b471483671ad900560aa801900ba03d410f80130ef603040678105029e006c044801500b6193c340807713821b84234401b803203d41a181930ef6087c067807d020a01cc07481cd0286009403b80630bbe05e400d83268033017407a83430326087c009877b019e0414022814f02aa03f401f81df01d207340a182e90bd2255c44284e311ae1a7400c403f808a03f401f87ab111900fe001804501fa137424b80c1019e019407a878f17c203bc442888310e2116c078871d1116081c78c803f111103be4ab8a5f0bd215b407740fd800621144558813115a02c414f405d81ea0d0c0c9877b043e0304067806500fa0414022808300ea02141bd8025028a042c0a7833d00ba00f6001803d030622ac40988ad0162316201ec4dd0a021e9c6f68113007a051c44188510e66204202ec003088e03f40be85ab027a041c285805d0c25051e28087a71bda1fac3e688850e661fe201ec7e510062194058803d1d050516042808301ea087c00980cf0406000c0a782ef0b42086c174410b8006019402288d1029e042c2d088ab102622b425e81471161042e26e840f110a21c436a871d01c20b3c07e8864814f150c34681cf0031025e047846880ff014c07a8105009e055410b819300fe0bbc039807b004a03f407385c5025603ec234407f809e01fc01d809713da1a04053876c80ff064c029829b03ba01fc093865d0b8a039c28340eb8d8a21ca05ac4a50cdd01f600b807d068501160a787ed008a000c10088a6808b01140aa8838808b011425e87b0808b000c027880701e203d418881470da6218c09680b509e220044028be10b4e19b405480eb10a6110427484a51bf2038410380d3093e019414b835704060d4c08582c7008903ae40383110da6051c43180b5196213c205ac003025a229c0ad868908ca05142f480b510a603ac07f84bf080a02a433689590e91))) (q (q (ReplayFast.packedGroup 6 0x12e2a28076808f02dc04486b680630394008c155005100160168011000a084c1088107009600c40068046806300c41088213000a004401681070a5e06e41d58291187d012e29781b9075601ec1488c44808f08441098107002214bc00281b9005a0eac2da80470096057c3a9875502fe1dc40c4803700b6305a023c2110426041c008852f000a06e401683ab00fa032c21486fb008e012e1488c38808f14bc0dc83ab02be0e0c3aa8771006e033c5b64037845e0922016c037019e00dc006801104260844064802d020e011c1c1829118f9011e01b82110192084c083804b002100b6002807b002206e401b800d0192011c1098211085201f4016810700970a445c1402d8a5e217401687590e560474036804b17f9011e2b68b8118f6263c601831f0b6d00de2da856d008e00dc0088211042600c402a81070f020a445b240558b6a047a023c0110426084401880c1020e04d2008c5b50022047c002807b042600c402c8ce9181a337c02a8caf00ba011c629405d8182004202dc0e300ed01561098211020e015477781d5061a333a02cc0cf0023001403d82130022010c02c800d0cc6032402d807d01960f9c02e83830cae302c62882990df60234024872d19b21cdc11780b280bb2ddc5ca8b670df62cf45c98e11045e2fc202dc00307ce016c1c18b7716ce19445c5405b995a302c3288c5080b3004410985b500621e441c1811f19bd00462da856d002200de08f82fe802300141098211001a10a4064801100fa2e8c01b8b77172a2d9c5c58047806a207c14c40378ada195c01b8bfb1892011c0e48c50808f08a404f8c4e806f1ce4392872702fe1cbc14c8608802301ec6718b9d18ae304c01a81c51605001610982110062001465f800d197a00445c6838308520264064800d197a2e340838cc318122cc45998c4b10fa1cc47048037191a011c09e8eb2808f06840c24011842200141098031019e32fa002c005042200c460f8011019e2da2008c211000a00c460f800d183a0e0c0df8827009203245ff40058b6a08442b68059008e01641098211000a14bc2b685b701ba1bb452d828f04f20a445c28bb91792036415282da800b084402c800d011a004400280c918bd004610881bf00b5001604680050ada084402c800d00ba0324008405d8422209c02dc0c916f101661088213020e14bc109821100b2023406e819f0086069c0de808305aa0b9c148827919f60a9469140598062084402c80cf18c1016610880c505223522018c05d01d200c410885b50426047c65e8291050609e46a08d250de63472023c11f070100c602e80e900b600c40c68d3c806303a4107805900b600c461b8ce10a5e011c06181d118f2342404681a701b9011e02d840b0ada04845f5403184a603a4107805900b600c460880cd16ea2cec023804b1dde3062018c25301d2083c02c80ad00b603ec04680310a5e16dc06e8043034e06f4148827901ce07441ca839d01062d0c6818d15012a33f2073c1bd059a2f6c0d68bce806303ec046825301d2083c02c805b0ada048c64980310e621ca40668b9b070a1fd40e38461036606b407381ca8247083c02d80fb04a601fc67980cd01d2083c02c805b0ada2e6c1c2887d0e621ca43fa81c708c206cc0d6827d199103ee107805b01f6031c62a40fb80b60a3c14880c7188e01fc645405980b2016c2058d9d01f60a3c1488ca500fe36b2090c38505fd03a62b6833b08160dfc17f80cd01d2016c02e852d06fe2ab461140e986fe14b402e805904222ab4612856d0676102c1bf809301d20d5c1d084a90065047e2a38076823b2b8406e400b8266002a001c00b000607ea08cc2710015045600181ae8217002c00181e4820f002c00181e281f3002c00180f8810f000c043800a820b000c133800a81fb002c00181d281f712cc00540f7800614aa07ac1c1001503be356800a81d7002c001819a81d3066400540e7832a002a071c18f0015037e187800a81b7000c17e40d78f6a002a06acc5b0015032e0b1800a817f057400540b982b2002a05bc00b0006054a05ac243001502c60058003026d02ae055800a815b3b7400540a98016000c09840a78016000c09740a180060474005409f8232002a04cc0030131027600183bc812f000c08a40938016000c06d409196b6002a045c00b0006035a044c003017e002a040c40d001501fe00187b880fb027c005407b8c3e002a03cc5c9001501de001829d001501d600188b080e7000c4574071800622b2037c003117d01a600188aa80cf000c45440638006229a030c0031125017e20d800a80bb18a4005405b8c46002a02cc61d0015015e20e800a80a70164005404d8c56002a022c62f0015010e2bc800a807f107c00540338cbe002a014c00310890096123800a80431df4005401b8c66002a00cc0031025005671e81688017011400a801b097a053c0aa800b0fca1f6400c87cc8017000c022801b01ea12f400a81550016008406980a9004a05ec41a88b11e621e9c6f6857711c9009600180f50016008406980a902aa006c25e8015008a22a441b88b31e621e9c6f688c10cd900860018045003612f400a812d0b2e008445488651166255c2fa88028043165c022840b1d861e9c6f6812d003612f405688870e661eca00dc00301ea002c00d80d301520054022814f02aa168401087e50102) (ReplayFast.packedGroup 6 0x3c8c009886e8003001c00887b1000605540008109000e013c01984f703421a643ca85211072201c03c801f088213a425280b705961b3c33d867900b21fb41858d61027e1bec0fa8e3d0102083c18d400182aa000c003804f00020084047883903b601e400f8211041e3c8c002813f09d2214c0728c930506327a002c00300fe002c06880cd00be162a000c00700221ec400180330d3a06840478141014a076c0b585bb00f2007c00e802f000a000414a81eb03e2059c2178186800b023c0ed8007107222d405c82d31a56001469440078006013c01980070042068434c8009001a003c0478141014a076c045810102d600c406c82130a7a151c10488731cae03b401d80151dde1bb4427821d0069005608181f0801f001c01080330d32002400680890342003c07e80a100ee00c439f810f0066151c439809301c2055472b819d0236005400f89c4802b0c1c150400f800e022400480210342005c0fa400d8342012c0548017011e0052004c003009e001c09f84e909ba002435787ad0fa600840d085c300ae00cc0078809001a0c2405a88c703b600b42f480aa801b013c003813f09d20554004800f029e170c006400f843a000a006c00309ba1abc3f082bd10ad00260038009014200cc25480210d32012c007400b81a200e2004c003006612a400380210d32068427b85c300ae013c28685af002e04042d98141014605a418480bb001601543c2800902aa0034077848906de1e9c3d68e931bda1f4c00c824501a208541298045004e0464428880b0cd9006634c80f9149a003e00f86ce8017000c01981a30ada008434c80070b5e028c2d985c300ae01540aa80ef0f4e1eb46f687d30036013408c800b10a208c4408400b800603bc3d48dd10042068402784f7000e16cc05d8025001d00260018155029e015c03280cd0182033c0428eff0079001e0018007019e03240108029043e004c07787ad0fa6015c01980790012308c0228bc5003634f463285e90ada0e0c43e81410952155c028873106da06743b080af02c233e2004c00300f2001c06780c90042013c014821f00260d0c00b81930342002c0aa8033001215b400c86fb013a029405d8817149a00d4015804316fe2dd45f58023167900ae00180330042013c0148343002e087c0098007019e01e4004856d0192006401a81a10016064c04e80bb0df602945268155102e03bc3d4878d038a00ac1e6838318f2008c14c40358952014a011ce110eea00dc00f8156803301ec6ce8c4319122fe401a8299038a0e0c57a40098006001c06780c9004200a410f8013068606840aa814f01de1eb43e987a71bda015c019804d0bd2231c1848041003236645b98c41190a3564199803500920a64046823302ca1cc43ed87f90512002200cc003004200a41a180330342231c02080070192087c0438013002e1a640b8800b02aa03bc3d58be10f1e1b042a180bf10e619a405e8187084620243fc88110b0a035422f400780060084014821f0026002c07787ad0fa6015c08b80791a8a00640038023009a367c0d580bf1a19008e2b680228033000c03c8c3b0026364c01a80330d32030463f82991c221dd400f84ed1ade037c6cf81c3050e1bec01b80188053000c02b824501a2031c066802900f230ea014c00301de1eb43e9805700f2006c5f78c7f0ada02342db8ce70026008e2bd82fe8033361c0548d8880231ba4010400d829200341d340038006019c0aa80630052137c24d8e8f0f521eac6e88be1146e03dc07084e901fd000e0088023019e0064011800309ea018c26f814f1d1e1ea46e88061003e03dc00684e901b603442528f1510e604ec023810b03020d0a011c06309be053c74787ab17c21ea46e8801900c2036c34e803f00ca01ac039804f01ee094c22084e9094a02c401180d303d203fc0ba800b035211ca01fc14f093e01a40788111021a0b1c0708063029e00fc06d80f7050a004c78c4019829e01a4078806309be126c74787ab17c20064032808502220b4c039401980c6137c0a780691d1e1ea46e880db00b60064027806109ee050402e860708ba03dc20084ff01e5016e03184df1d1e1ea46e8842900b6017627b804f0342023c08a80bb01ed016e031814f00d2006603a80d7003100c6044821103e9007e0a780330d9603d4163801f00b6018c034806d00de0174006803080db129c4e48cc1116d00c60a7806900c619dc71b803100521dcc041810508ba01c202ec14f00d221cc03786771c6e00c401487730106102c17f405b89ca007c0a780330d9a1b2c163815500ba19dc04a80570a020fb42e787a70f9a1fe419d81130122016c442405d8066007c036805d10a501b635f86cd0d96002c08480f5088213a443989c906a604ec053800d002605440d8820480bb05540a78033001603d402b805d00ae139428087ad0fa61e9c6f680790fc2215c2f584b9166a379405a8808803f053c019800b058e055403e8079012e01b43f0885310ae223400f85eb0f4e0b8c25c8ded10aa3924404406d80be03d402ec4e900da017204bc21d012b1fb4701883880fb018c03e8b1d005101f607a82c700c601a403784df0d5e125c25389c90f563d44014406d801a21ca02ec07901ea21cc4e4813b01d6369c009829119cd016e1ab84290741016604b840901450156214878680a7026c1d3836d00a5)) (q (ReplayFast.packedGroup 1 0x400287b1000600cc04781410d821b2c0ed85bb00f203cc05085431e4500160aa80030002001c0278033004213dc2908079003e13a425280b70d82) (ReplayFast.packedGroup 0 0x70022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24875 : (runProg 6 (evenMask 217) (s24875,get4 s24875 0) p24875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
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
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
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
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h62 h64 h70 h78 h80 h87 h90 h112 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u94 := (R u30 Z1519 30)
  have u29 := (R u62 (R u30 (R u26 Z1526 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1532 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1537 26) 30) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24875 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1077,(R (R Z5225 u32 32) u87 87),Z1077,Z1077⟩,⟨Z2043,(R Z6893 u70 70),Z2043,Z2043⟩,Z2819⟩,⟨⟨Z183,(R Z4474 u32 32),Z183,Z183⟩,⟨(R u26 Z1316 26),(R Z5526 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2235 107),Z7160,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z2995 u90 90) u126 126)⟩,⟨⟨(R u107 Z557 107),(R Z4776 u8 8),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1515 u94 94),(R Z5787 u32 32),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7526,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u128 Z3295 128)⟩,⟨⟨Z936,(R Z4880 u8 8),Z936,Z936⟩,⟨Z1850,Z6745,Z1850,Z1850⟩,⟨Z2659,Z7797,Z2659,Z2659⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4024 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1149,(R (R Z5272 u32 32) u112 112),Z1149,Z1149⟩,⟨Z2076,(R Z6977 u70 70),Z2076,Z2076⟩,Z2850⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R Z4570 u32 32) u112 112),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1385,(R Z5665 u32 32),Z1385,Z1385⟩,⟨(R u43 Z2252 43),Z7255,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u80 Z610 80),(R (R (R Z4803 u8 8) u22 22) u32 32),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1617,(R Z6042 u70 70),Z1617,Z1617⟩,⟨(R u113 Z2518 113),Z7638,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3328⟩,⟨⟨Z990,Z4925,Z990,Z990⟩,⟨Z1884,Z6793,Z1884,Z1884⟩,⟨Z2678,Z7834,Z2678,Z2678⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4100,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1167,(R (R Z5363 u29 29) u32 32),Z1167,Z1167⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7027 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u128 Z2874 128)⟩,⟨⟨(R u80 Z384 80),(R Z4632 u112 112),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1410,(R (R Z5711 u29 29) u32 32),Z1410,Z1410⟩,⟨(R u109 Z2316 109),Z7429,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3089 128)⟩,⟨⟨Z724,(R (R Z4839 u8 8) u32 32),Z724,Z724⟩,⟨Z1745,Z6384,Z1745,Z1745⟩,⟨(R u113 Z2551 113),Z7671,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3436⟩,⟨⟨Z1006,(R (R Z4968 u29 29) u87 87),Z1006,Z1006⟩,⟨Z1955,Z6823,Z1955,Z1955⟩,Z2731,Z3794⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4252,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1258 26),(R (R Z5427 u22 22) u87 87),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2206,Z7112,Z2206,Z2206⟩,(R u113 Z2928 113)⟩,⟨⟨Z459,(R (R Z4741 u8 8) u32 32),Z459,Z459⟩,⟨Z1447,(R Z5762 u32 32),Z1447,Z1447⟩,⟨(R u45 Z2334 45),Z7470,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4856 u8 8) u29 29),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1781,Z6638,Z1781,Z1781⟩,⟨(R u113 Z2612 113),Z7744,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3501⟩,⟨⟨Z1030,(R Z5017 u32 32),Z1030,Z1030⟩,⟨(R Z1993 u70 70),Z6857,(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z2783,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3973 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1091 u87 87),(R Z5253 u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2048,(R Z6934 u70 70),Z2048,Z2048⟩,Z2834⟩,⟨⟨Z191,(R (R Z4514 u29 29) u32 32),Z191,Z191⟩,⟨(R u26 Z1321 26),(R (R Z5544 u32 32) u87 87),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2239 107),Z7167,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2999⟩,⟨⟨Z579,(R Z4781 u8 8),Z579,Z579⟩,⟨Z1572,(R Z5856 u112 112),Z1572,Z1572⟩,⟨(R u49 Z2505 49),Z7548,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u128 (R (R Z3311 u112 112) u126 126) 128)⟩,⟨⟨Z959,(R Z4886 u8 8),Z959,Z959⟩,⟨Z1859,Z6758,Z1859,Z1859⟩,⟨Z2664,Z7806,Z2664,Z2664⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4037 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1153,Z5289,Z1153,Z1153⟩,⟨Z2082,(R Z6994 u70 70),Z2082,Z2082⟩,Z2859⟩,⟨⟨Z300,(R Z4578 u32 32),Z300,Z300⟩,⟨Z1390,(R Z5669 u32 32),Z1390,Z1390⟩,⟨(R u107 Z2276 107),Z7399,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3047⟩,⟨⟨(R u45 Z633 45),(R (R (R Z4808 u8 8) u22 22) u112 112),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u80 Z1657 80),(R Z6086 u70 70),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2523 49),Z7647,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3353⟩,⟨⟨Z994,(R Z4932 u112 112),Z994,Z994⟩,⟨Z1888,Z6800,Z1888,Z1888⟩,⟨(R u49 Z2682 49),Z7843,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4200 u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u32 32),(R Z5376 u32 32),(R (R (R Z1222 u8 8) u22 22) u32 32),(R (R (R Z1222 u8 8) u22 22) u32 32)⟩,⟨Z2155,Z7068,Z2155,Z2155⟩,(R u128 Z2880 128)⟩,⟨⟨(R u80 Z388 80),Z4672,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u26 Z1415 26),(R (R Z5716 u29 29) u32 32),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u109 Z2321 109),Z7440,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3094⟩,⟨⟨(R Z749 u16 16),(R Z4843 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1755,Z6466,Z1755,Z1755⟩,⟨(R u113 Z2555 113),Z7676,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3462⟩,⟨⟨Z1016,(R Z4976 u87 87),Z1016,Z1016⟩,⟨Z1964,Z6827,Z1964,Z1964⟩,(R u62 Z2748 62),Z3816⟩⟩,⟨⟨⟨Z156,(R (R Z4330 u22 22) u32 32),Z156,Z156⟩,⟨Z1299,(R (R (R Z5454 u22 22) u29 29) u32 32),Z1299,Z1299⟩,⟨(R u43 Z2222 43),Z7126,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2942⟩,⟨⟨(R u78 Z498 78),(R Z4745 u8 8),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1461 u90 90),(R Z5768 u32 32),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7476,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3211⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4861 u8 8) u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1801 43),(R Z6719 u70 70),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2617 113),Z7751,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3521⟩,⟨⟨Z1036,(R Z5031 u112 112),Z1036,Z1036⟩,⟨Z2006,Z6864,Z2006,Z2006⟩,Z2787,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3990 u8 8) u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1125,(R Z5262 u29 29),Z1125,Z1125⟩,⟨Z2052,(R Z6942 u70 70),Z2052,Z2052⟩,(R Z2838 u87 87)⟩,⟨⟨(R u1 Z206 1),(R Z4556 u32 32),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 (R u26 Z1325 26) 30),(R (R Z5550 u32 32) u87 87),(R u30 (R u26 Z1325 26) 30),(R u30 (R u26 Z1325 26) 30)⟩,⟨(R u43 Z2244 43),Z7192,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u43 Z3016 43)⟩,⟨⟨(R Z590 u16 16),(R (R Z4789 u8 8) u32 32),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1592,Z5982,Z1592,Z1592⟩,⟨(R u113 Z2509 113),Z7558,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u128 (R Z3315 u112 112) 128)⟩,⟨⟨Z971,(R Z4893 u8 8),Z971,Z971⟩,⟨Z1864,Z6783,Z1864,Z1864⟩,⟨Z2670,Z7813,Z2670,Z2670⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4056,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1157,Z5302,Z1157,Z1157⟩,⟨Z2091,(R Z6998 u70 70),Z2091,Z2091⟩,(R Z2865 u64 64)⟩,⟨⟨Z320,Z4592,Z320,Z320⟩,⟨Z1394,Z5694,Z1394,Z1394⟩,⟨(R u45 Z2300 45),Z7406,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4814 u8 8) u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u128 (R u80 Z1671 80) 128),Z6302,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u49 Z2527 49),Z7660,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3375⟩,⟨⟨Z998,(R Z4942 u32 32),Z998,Z998⟩,⟨(R u109 Z1918 109),Z6806,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2712 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4214 u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1238,(R Z5381 u32 32),Z1238,Z1238⟩,⟨Z2178,Z7075,Z2178,Z2178⟩,(R u128 Z2886 128)⟩,⟨⟨(R u80 Z399 80),(R Z4700 u112 112),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1423,(R Z5753 u32 32),Z1423,Z1423⟩,⟨(R u109 Z2325 109),Z7448,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3105⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4848 u8 8),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1770,Z6476,Z1770,Z1770⟩,⟨Z2575,Z7682,Z2575,Z2575⟩,Z3467⟩,⟨⟨Z1021,(R (R Z5002 u29 29) u32 32),Z1021,Z1021⟩,⟨Z1972,Z6837,Z1972,Z1972⟩,Z2764,Z3826⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4340 u22 22),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1305 u90 90),(R (R Z5467 u22 22) u32 32),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2226 107),Z7133,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u62 (R u26 Z2959 26) 62)⟩,⟨⟨(R u43 Z519 43),(R Z4750 u8 8),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1503,(R (R Z5774 u32 32) u112 112),Z1503,Z1503⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7483,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z906 u22 22),(R (R Z4865 u8 8) u32 32),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u107 Z1827 107),(R Z6725 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2636,Z7756,Z2636,Z2636⟩,Z3546⟩,⟨⟨Z1041,(R Z5048 u112 112),Z1041,Z1041⟩,⟨Z2021,Z6871,Z2021,Z2021⟩,Z2796,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4008 u8 8) u29 29),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1143 u94 94),(R Z5268 u32 32),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2060,(R Z6955 u70 70),Z2060,Z2060⟩,Z2843⟩,⟨⟨(R u65 Z239 65),(R Z4565 u32 32),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1365,(R (R Z5580 u87 87) u112 112),Z1365,Z1365⟩,⟨(R u43 Z2248 43),Z7238,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u80 Z603 80),(R Z4796 u8 8),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1605,Z6000,Z1605,Z1605⟩,⟨(R u113 Z2514 113),Z7591,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3320⟩,⟨⟨(R Z984 u87 87),(R Z4898 u8 8),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1876,Z6788,Z1876,Z1876⟩,⟨Z2674,Z7823,Z2674,Z2674⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4088,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1161,(R (R Z5317 u22 22) u32 32),Z1161,Z1161⟩,⟨(R Z2099 u112 112),(R Z7020 u70 70),(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z2869⟩,⟨⟨Z335,Z4608,Z335,Z335⟩,⟨Z1399,(R Z5701 u112 112),Z1399,Z1399⟩,⟨(R u45 Z2311 45),Z7416,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4821 u8 8) u87 87) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6330,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2531 49),Z7667,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3388⟩,⟨⟨Z1002,(R Z4960 u22 22),Z1002,Z1002⟩,⟨(R u109 Z1931 109),Z6818,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2719 113),Z3769⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4232,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1243,(R Z5409 u112 112),Z1243,Z1243⟩,⟨Z2201,Z7089,Z2201,Z2201⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z440 65),(R (R Z4736 u8 8) u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1433,(R Z5757 u32 32),Z1433,Z1433⟩,⟨Z2329,Z7461,Z2329,Z2329⟩,(R u109 Z3143 109)⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R (R Z4852 u8 8) u29 29),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1775,Z6540,Z1775,Z1775⟩,⟨(R u113 Z2602 113),Z7723,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3495⟩,⟨⟨Z1026,(R Z5013 u32 32),Z1026,Z1026⟩,⟨Z1986,Z6843,Z1986,Z1986⟩,Z2776,Z3833⟩⟩,⟨⟨⟨Z177,(R Z4392 u87 87),Z177,Z177⟩,⟨(R u30 (R u26 Z1312 26) 30),(R (R Z5472 u22 22) u32 32),(R u30 (R u26 Z1312 26) 30),(R u30 (R u26 Z1312 26) 30)⟩,⟨(R u107 Z2230 107),Z7154,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2975⟩,⟨⟨(R u107 Z548 107),(R Z4772 u8 8),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1509,(R (R Z5779 u32 32) u112 112),Z1509,Z1509⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7508,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u128 Z3241 128)⟩,⟨⟨(R Z931 u90 90),(R Z4875 u8 8),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1837,Z6736,Z1837,Z1837⟩,⟨Z2647,Z7761,Z2647,Z2647⟩,Z3572⟩,⟨⟨(R Z1065 u22 22),Z5200,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2034,Z6878,Z2034,Z2034⟩,Z2810,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1078,(R (R Z5230 u87 87) u112 112),Z1078,Z1078⟩,⟨Z2044,(R Z6898 u70 70),Z2044,Z2044⟩,Z2821⟩,⟨⟨Z185,(R Z4476 u32 32),Z185,Z185⟩,⟨(R u30 (R u26 Z1318 26) 30),(R (R (R Z5532 u29 29) u32 32) u87 87),(R u30 (R u26 Z1318 26) 30),(R u30 (R u26 Z1318 26) 30)⟩,⟨(R u107 Z2236 107),Z7161,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z2996 u90 90)⟩,⟨⟨(R u107 Z558 107),(R Z4778 u8 8),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1516 u94 94),(R Z5823 u112 112),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7527,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u128 Z3297 128)⟩,⟨⟨Z941,(R Z4882 u8 8),Z941,Z941⟩,⟨Z1853,Z6746,Z1853,Z1853⟩,⟨Z2661,Z7798,Z2661,Z2661⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4030 u8 8) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1150,(R Z5273 u32 32),Z1150,Z1150⟩,⟨Z2078,(R Z6978 u70 70),Z2078,Z2078⟩,Z2852⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),(R (R Z4572 u32 32) u112 112),(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1387,(R Z5666 u32 32),Z1387,Z1387⟩,⟨(R u107 Z2270 107),Z7270,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z615,(R (R Z4805 u8 8) u22 22),Z615,Z615⟩,⟨(R Z1619 u87 87),(R Z6058 u70 70),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2519 113),Z7641,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3339⟩,⟨⟨Z991,(R Z4926 u29 29),Z991,Z991⟩,⟨Z1885,Z6794,Z1885,Z1885⟩,⟨Z2679,Z7835,Z2679,Z2679⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4104 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1168,(R (R Z5368 u29 29) u112 112),Z1168,Z1168⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7031 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u128 Z2875 128)⟩,⟨⟨Z385,Z4636,Z385,Z385⟩,⟨Z1411,(R (R (R Z5712 u29 29) u32 32) u112 112),Z1411,Z1411⟩,⟨(R u109 Z2317 109),Z7432,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 Z3090 128)⟩,⟨⟨(R Z746 u16 16),(R Z4840 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1748,Z6386,Z1748,Z1748⟩,⟨(R u113 Z2552 113),Z7673,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3437⟩,⟨⟨Z1007,(R (R Z4969 u32 32) u87 87),Z1007,Z1007⟩,⟨Z1956,Z6824,Z1956,Z1956⟩,Z2734,Z3795⟩⟩,⟨⟨⟨Z139,(R Z4274 u32 32),Z139,Z139⟩,⟨Z1292,(R (R Z5444 u22 22) u32 32),Z1292,Z1292⟩,⟨(R u43 Z2212 43),Z7113,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2930 113)⟩,⟨⟨Z463,(R Z4742 u8 8),Z463,Z463⟩,⟨Z1448,(R (R Z5763 u32 32) u112 112),Z1448,Z1448⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7471,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4858 u8 8) u29 29),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1782,Z6642,Z1782,Z1782⟩,⟨(R u113 Z2613 113),Z7746,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3505⟩,⟨⟨Z1031,(R Z5018 u32 32),Z1031,Z1031⟩,⟨(R Z1994 u70 70),Z6858,(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R Z2784 u126 126),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3975 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1093,Z5255,Z1093,Z1093⟩,⟨Z2049,(R Z6939 u70 70),Z2049,Z2049⟩,(R Z2835 u87 87)⟩,⟨⟨Z194,(R (R Z4516 u29 29) u32 32),Z194,Z194⟩,⟨(R u26 Z1322 26),(R (R Z5545 u32 32) u87 87),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2240 107),Z7168,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z586 u16 16),(R Z4783 u8 8),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1589,Z5861,Z1589,Z1589⟩,⟨(R u113 Z2506 113),Z7552,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u128 (R Z3312 u126 126) 128)⟩,⟨⟨Z960,(R (R Z4889 u8 8) u112 112),Z960,Z960⟩,⟨Z1861,Z6779,Z1861,Z1861⟩,⟨Z2665,Z7808,Z2665,Z2665⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4039 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1154,(R Z5298 u112 112),Z1154,Z1154⟩,⟨Z2085,(R Z6995 u70 70),Z2085,Z2085⟩,(R Z2861 u64 64)⟩,⟨⟨Z315,(R Z4580 u32 32),Z315,Z315⟩,⟨Z1391,(R Z5671 u32 32),Z1391,Z1391⟩,⟨(R u107 Z2277 107),Z7401,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3052⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4809 u8 8) u22 22),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u128 (R u80 Z1661 80) 128),Z6114,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u49 Z2524 49),Z7648,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3357⟩,⟨⟨Z995,Z4933,Z995,Z995⟩,⟨Z1889,Z6801,Z1889,Z1889⟩,⟨(R u49 Z2688 49),Z7846,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4206,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1223 u22 22) u32 32),(R (R Z5377 u32 32) u112 112),(R (R Z1223 u22 22) u32 32),(R (R Z1223 u22 22) u32 32)⟩,⟨Z2175,Z7070,Z2175,Z2175⟩,(R u128 Z2881 128)⟩,⟨⟨Z389,(R Z4676 u112 112),Z389,Z389⟩,⟨(R u26 Z1416 26),(R (R Z5738 u29 29) u112 112),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u109 Z2322 109),Z7442,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3096 128)⟩,⟨⟨Z776,(R (R Z4844 u8 8) u112 112),Z776,Z776⟩,⟨Z1756,Z6468,Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z7678,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3463⟩,⟨⟨Z1017,(R Z4992 u32 32),Z1017,Z1017⟩,⟨Z1967,Z6829,Z1967,Z1967⟩,(R u62 Z2751 62),Z3817⟩⟩,⟨⟨⟨Z161,(R (R Z4331 u22 22) u32 32),Z161,Z161⟩,⟨(R Z1301 u90 90),(R (R Z5464 u22 22) u32 32),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2223 43),Z7130,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2946⟩,⟨⟨(R u78 Z503 78),(R (R Z4746 u8 8) u112 112),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1462 u90 90),(R (R Z5769 u32 32) u112 112),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7477,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4862 u8 8) u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1815 107),(R Z6721 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,Z7752,Z2626,Z2626⟩,Z3524⟩,⟨⟨Z1037,Z5039,Z1037,Z1037⟩,⟨Z2017,Z6865,Z2017,Z2017⟩,Z2790,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3996 u8 8) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1128,(R Z5264 u29 29),Z1128,Z1128⟩,⟨Z2054,(R Z6943 u70 70),Z2054,Z2054⟩,(R Z2839 u87 87)⟩,⟨⟨(R u65 Z232 65),(R Z4558 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 (R u26 Z1326 26) 30),(R (R Z5561 u87 87) u112 112),(R u30 (R u26 Z1326 26) 30),(R u30 (R u26 Z1326 26) 30)⟩,⟨(R u43 Z2245 43),Z7198,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z591 u16 16),(R Z4791 u8 8),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1594 u29 29) u32 32),Z5984,(R (R Z1594 u29 29) u32 32),(R (R Z1594 u29 29) u32 32)⟩,⟨(R u113 Z2511 113),Z7561,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u128 (R (R Z3316 u112 112) u126 126) 128)⟩,⟨⟨Z972,(R (R Z4894 u8 8) u112 112),Z972,Z972⟩,⟨Z1866,Z6785,Z1866,Z1866⟩,⟨Z2671,Z7819,Z2671,Z2671⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4068 u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1158,(R Z5303 u112 112),Z1158,Z1158⟩,⟨Z2094,(R Z7011 u70 70),Z2094,Z2094⟩,(R Z2866 u64 64)⟩,⟨⟨(R Z323 u8 8),Z4596,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1395,Z5695,Z1395,Z1395⟩,⟨(R u45 Z2301 45),Z7407,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4815 u8 8) u29 29) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6304,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2528 49),Z7662,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3378⟩,⟨⟨Z999,(R Z4947 u112 112),Z999,Z999⟩,⟨(R u109 Z1924 109),Z6808,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2713 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4216 u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1239,(R Z5392 u112 112),Z1239,Z1239⟩,⟨Z2196,Z7076,Z2196,Z2196⟩,Z2889⟩,⟨⟨(R Z402 u70 70),Z4720,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u26 Z1427 26),(R Z5754 u32 32),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 Z2326 109),Z7449,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u80 Z809 80),(R (R (R Z4849 u8 8) u29 29) u32 32),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1771,Z6482,Z1771,Z1771⟩,⟨(R u49 Z2576 49),Z7693,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3488⟩,⟨⟨Z1022,(R (R Z5007 u29 29) u112 112),Z1022,Z1022⟩,⟨Z1975,Z6840,Z1975,Z1975⟩,Z2770,Z3829⟩⟩,⟨⟨⟨Z173,(R Z4356 u22 22),Z173,Z173⟩,⟨Z1306,(R (R (R Z5468 u22 22) u32 32) u112 112),Z1306,Z1306⟩,⟨(R u107 Z2227 107),Z7134,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2960⟩,⟨⟨(R u43 Z522 43),(R Z4768 u8 8),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1505,(R Z5775 u32 32),Z1505,Z1505⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7484,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3237⟩,⟨⟨Z921,(R (R Z4867 u8 8) u32 32),Z921,Z921⟩,⟨(R u107 Z1828 107),(R Z6726 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2639,Z7757,Z2639,Z2639⟩,Z3547⟩,⟨⟨Z1042,(R Z5050 u112 112),Z1042,Z1042⟩,⟨Z2022,Z6872,Z2022,Z2022⟩,Z2797,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4010 u8 8) u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z5269 u32 32),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2061,(R Z6972 u70 70),Z2061,Z2061⟩,Z2844⟩,⟨⟨(R Z244 u70 70),(R Z4566 u32 32),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1367,(R (R Z5653 u29 29) u32 32),Z1367,Z1367⟩,⟨(R u43 Z2249 43),Z7246,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u107 Z3033 107)⟩,⟨⟨Z605,(R Z4798 u8 8),Z605,Z605⟩,⟨Z1610,Z6006,Z1610,Z1610⟩,⟨(R u113 Z2515 113),Z7592,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3321⟩,⟨⟨(R Z985 u87 87),(R Z4900 u8 8),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1877,Z6789,Z1877,Z1877⟩,⟨Z2675,Z7824,Z2675,Z2675⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4092,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1164,(R (R Z5330 u32 32) u87 87),Z1164,Z1164⟩,⟨(R Z2101 u112 112),(R Z7023 u70 70),(R Z2101 u112 112),(R Z2101 u112 112)⟩,Z2870⟩,⟨⟨(R Z347 u87 87),Z4620,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1407,(R (R Z5708 u29 29) u32 32),Z1407,Z1407⟩,⟨(R u109 Z2313 109),Z7424,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 Z3079 128)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z4823 u8 8) u87 87),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1731,Z6332,Z1731,Z1731⟩,⟨(R u49 Z2532 49),Z7668,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3432⟩,⟨⟨Z1003,(R (R Z4961 u22 22) u112 112),Z1003,Z1003⟩,⟨(R u109 Z1936 109),Z6819,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u113 Z2720 113),Z3771⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4236 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1245,(R (R (R Z5421 u22 22) u32 32) u87 87),Z1245,Z1245⟩,⟨Z2202,Z7091,Z2202,Z2202⟩,Z2916⟩,⟨⟨(R u65 Z446 65),(R (R Z4737 u8 8) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1438 u32 32),(R Z5758 u32 32),(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨(R u45 Z2330 45),Z7463,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u80 Z820 80),(R (R Z4853 u8 8) u29 29),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1778,Z6562,Z1778,Z1778⟩,⟨(R u113 Z2603 113),Z7724,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3496⟩,⟨⟨Z1027,(R Z5014 u32 32),Z1027,Z1027⟩,⟨Z1990,Z6844,Z1990,Z1990⟩,Z2779,Z3854⟩⟩,⟨⟨⟨Z179,(R Z4396 u87 87),Z179,Z179⟩,⟨(R u30 (R u26 Z1313 26) 30),(R Z5490 u22 22),(R u30 (R u26 Z1313 26) 30),(R u30 (R u26 Z1313 26) 30)⟩,⟨(R u107 Z2232 107),Z7155,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2986⟩,⟨⟨(R u107 Z551 107),(R (R Z4773 u8 8) u29 29),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1510,(R (R Z5780 u32 32) u112 112),Z1510,Z1510⟩,⟨(R Z2456 u64 64),Z7510,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u128 Z3246 128)⟩,⟨⟨Z932,(R Z4877 u8 8),Z932,Z932⟩,⟨Z1841,Z6738,Z1841,Z1841⟩,⟨Z2648,Z7763,Z2648,Z2648⟩,Z3575⟩,⟨⟨(R (R Z1067 u22 22) u29 29),(R Z5203 u112 112),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2035,(R Z6886 u70 70),Z2035,Z2035⟩,Z2815,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3885,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1089 u87 87),(R Z5248 u32 32),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2046,(R Z6910 u70 70),Z2046,Z2046⟩,Z2827⟩,⟨⟨Z186,Z4480,Z186,Z186⟩,⟨(R u30 (R u26 Z1319 26) 30),(R (R Z5542 u32 32) u87 87),(R u30 (R u26 Z1319 26) 30),(R u30 (R u26 Z1319 26) 30)⟩,⟨(R u107 Z2237 107),Z7163,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨Z559,(R (R Z4779 u8 8) u112 112),Z559,Z559⟩,⟨(R Z1517 u94 94),(R Z5831 u112 112),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2490 49),Z7528,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u128 Z3299 128)⟩,⟨⟨Z957,(R Z4883 u8 8),Z957,Z957⟩,⟨Z1856,Z6752,Z1856,Z1856⟩,⟨Z2662,Z7800,Z2662,Z2662⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4032 u8 8) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1151,(R Z5274 u32 32),Z1151,Z1151⟩,⟨Z2079,(R Z6979 u70 70),Z2079,Z2079⟩,Z2853⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4574 u32 32),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1388,(R (R Z5667 u32 32) u112 112),Z1388,Z1388⟩,⟨(R u107 Z2271 107),Z7287,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u107 Z3044 107)⟩,⟨⟨Z618,(R (R Z4806 u8 8) u22 22),Z618,Z618⟩,⟨(R Z1622 u87 87),(R Z6074 u70 70),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2521 113),Z7645,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3351⟩,⟨⟨Z992,(R Z4927 u32 32),Z992,Z992⟩,⟨Z1886,Z6796,Z1886,Z1886⟩,⟨Z2680,Z7837,Z2680,Z2680⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4110,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1201,(R Z5374 u32 32),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7034 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u128 Z2877 128)⟩,⟨⟨Z386,Z4640,Z386,Z386⟩,⟨Z1412,(R (R Z5713 u29 29) u32 32),Z1412,Z1412⟩,⟨(R u109 Z2319 109),Z7434,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3091 128)⟩,⟨⟨(R Z747 u16 16),(R Z4841 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1749,Z6454,Z1749,Z1749⟩,⟨(R u113 Z2553 113),Z7674,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3439⟩,⟨⟨Z1008,(R Z4973 u87 87),Z1008,Z1008⟩,⟨Z1959,Z6825,Z1959,Z1959⟩,Z2737,Z3810⟩⟩,⟨⟨⟨Z141,Z4284,Z141,Z141⟩,⟨Z1293,(R Z5451 u22 22),Z1293,Z1293⟩,⟨(R u43 Z2213 43),Z7114,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u26 Z475 26),(R Z4743 u8 8),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1449,(R Z5765 u32 32),Z1449,Z1449⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7474,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,(R u62 (R u30 Z3176 30) 62)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4859 u8 8) u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1784,Z6658,Z1784,Z1784⟩,⟨(R u113 Z2614 113),Z7748,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3517⟩,⟨⟨Z1033,(R Z5020 u32 32),Z1033,Z1033⟩,⟨(R Z1995 u70 70),Z6860,(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R Z2785 u126 126),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3976 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1094 u87 87),Z5257,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2050,(R Z6940 u70 70),Z2050,Z2050⟩,(R Z2836 u87 87)⟩,⟨⟨(R u1 Z195 1),(R Z4524 u29 29),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1323 26),(R (R (R Z5546 u32 32) u87 87) u112 112),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2241 107),Z7190,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z587 u16 16),(R (R Z4784 u8 8) u22 22),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1590,Z5972,Z1590,Z1590⟩,⟨(R u113 Z2507 113),Z7553,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u128 (R (R Z3313 u112 112) u126 126) 128)⟩,⟨⟨Z962,(R Z4890 u8 8),Z962,Z962⟩,⟨Z1862,Z6781,Z1862,Z1862⟩,⟨Z2668,Z7809,Z2668,Z2668⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4040 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1155,Z5299,Z1155,Z1155⟩,⟨Z2087,(R Z6996 u70 70),Z2087,Z2087⟩,(R Z2862 u64 64)⟩,⟨⟨Z317,(R Z4586 u32 32),Z317,Z317⟩,⟨Z1392,(R Z5682 u112 112),Z1392,Z1392⟩,⟨(R u107 Z2278 107),Z7404,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3056⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4810 u8 8) u22 22),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u128 Z1669 128),Z6138,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u49 Z2525 49),Z7649,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3372⟩,⟨⟨Z996,Z4934,Z996,Z996⟩,⟨Z1890,Z6802,Z1890,Z1890⟩,⟨(R u49 Z2694 49),Z7849,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4208,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z5378 u32 32),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2176,Z7072,Z2176,Z2176⟩,(R u128 Z2883 128)⟩,⟨⟨(R u80 Z396 80),Z4680,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u26 Z1417 26),(R (R Z5744 u29 29) u112 112),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u109 Z2323 109),Z7445,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3097 128)⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R Z4845 u8 8),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1768,Z6470,Z1768,Z1768⟩,⟨(R u113 Z2557 113),Z7679,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3464⟩,⟨⟨Z1018,(R Z4997 u112 112),Z1018,Z1018⟩,⟨Z1969,Z6833,Z1969,Z1969⟩,(R Z2757 u22 22),Z3818⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4332 u22 22) u32 32),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1302 u90 90),(R (R Z5465 u22 22) u32 32),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2224 43),Z7131,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2949⟩,⟨⟨(R Z509 u90 90),(R Z4747 u8 8),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1464,(R Z5771 u32 32),Z1464,Z1464⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7479,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4863 u8 8) u32 32) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1818 107),(R Z6723 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,Z7754,Z2628,Z2628⟩,Z3525⟩,⟨⟨Z1038,(R Z5042 u112 112),Z1038,Z1038⟩,⟨Z2018,Z6869,Z2018,Z2018⟩,Z2793,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4005 u8 8) u29 29),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1134,(R Z5265 u29 29),Z1134,Z1134⟩,⟨Z2055,(R Z6949 u70 70),Z2055,Z2055⟩,Z2840⟩,⟨⟨(R u65 Z233 65),(R Z4560 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1327 26),(R (R Z5567 u87 87) u112 112),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2246 43),Z7200,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3021⟩,⟨⟨(R u80 Z592 80),(R (R Z4794 u8 8) u112 112),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1599,Z5990,Z1599,Z1599⟩,⟨(R u113 Z2512 113),Z7562,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3318⟩,⟨⟨Z982,(R (R Z4895 u8 8) u112 112),Z982,Z982⟩,⟨Z1867,Z6786,Z1867,Z1867⟩,⟨Z2672,Z7820,Z2672,Z2672⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4082 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1159,(R Z5306 u112 112),Z1159,Z1159⟩,⟨(R Z2096 u112 112),(R Z7014 u70 70),(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2867⟩,⟨⟨Z330,Z4600,Z330,Z330⟩,⟨Z1397,Z5697,Z1397,Z1397⟩,⟨(R u45 Z2309 45),Z7408,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4816 u8 8) u32 32) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6312,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),Z7663,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3380⟩,⟨⟨Z1000,(R (R Z4952 u22 22) u87 87),Z1000,Z1000⟩,⟨(R u109 Z1925 109),Z6810,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2714 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4220,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1240,Z5394,Z1240,Z1240⟩,⟨Z2197,Z7078,Z2197,Z2197⟩,Z2893⟩,⟨⟨Z406,(R Z4734 u8 8),Z406,Z406⟩,⟨(R u26 Z1428 26),(R Z5755 u32 32),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2327 109),Z7450,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R (R Z4850 u8 8) u29 29),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1772,Z6486,Z1772,Z1772⟩,⟨(R u49 Z2579 49),Z7695,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3489⟩,⟨⟨Z1023,(R Z5011 u29 29),Z1023,Z1023⟩,⟨Z1981,Z6841,Z1981,Z1981⟩,Z2772,Z3830⟩⟩,⟨⟨⟨Z174,(R (R Z4384 u32 32) u87 87),Z174,Z174⟩,⟨(R u30 (R u26 Z1308 26) 30),(R (R Z5469 u22 22) u32 32),(R u30 (R u26 Z1308 26) 30),(R u30 (R u26 Z1308 26) 30)⟩,⟨(R u107 Z2228 107),Z7146,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u26 Z2962 26)⟩,⟨⟨(R u43 Z531 43),(R (R Z4769 u8 8) u22 22),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1506,(R Z5776 u32 32),Z1506,Z1506⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7502,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u128 Z3238 128)⟩,⟨⟨Z922,(R (R Z4871 u8 8) u112 112),Z922,Z922⟩,⟨(R u107 Z1830 107),(R Z6727 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2645,Z7759,Z2645,Z2645⟩,Z3550⟩,⟨⟨(R (R Z1063 u22 22) u29 29),Z5055,(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨Z2025,Z6874,Z2025,Z2025⟩,Z2807,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4012 u8 8) u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z5270 u32 32),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2063,(R Z6975 u70 70),Z2063,Z2063⟩,Z2846⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R Z4567 u32 32),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1371,(R (R Z5658 u29 29) u112 112),Z1371,Z1371⟩,⟨(R u43 Z2250 43),Z7249,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3035 107)⟩,⟨⟨Z607,(R (R (R Z4799 u8 8) u22 22) u87 87),Z607,Z607⟩,⟨Z1611,Z6008,Z1611,Z1611⟩,⟨(R u113 Z2516 113),Z7636,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3322⟩,⟨⟨(R Z988 u87 87),(R Z4902 u8 8),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1878,Z6790,Z1878,Z1878⟩,⟨Z2676,Z7827,Z2676,Z2676⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4097,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1165,(R Z5332 u87 87),Z1165,Z1165⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7024 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u128 Z2871 128)⟩,⟨⟨(R Z349 u87 87),Z4624,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1408,(R (R Z5709 u29 29) u32 32),Z1408,Z1408⟩,⟨(R u109 Z2314 109),Z7427,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3082⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4825 u8 8) u87 87),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1742,Z6356,Z1742,Z1742⟩,⟨(R u113 Z2549 113),Z7669,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3433⟩,⟨⟨Z1004,(R Z4963 u22 22),Z1004,Z1004⟩,⟨Z1939,Z6821,Z1939,Z1939⟩,(R u113 Z2725 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4240,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1246,(R (R Z5423 u22 22) u87 87),Z1246,Z1246⟩,⟨Z2203,Z7108,Z2203,Z2203⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z449 65),(R Z4739 u8 8),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1444,(R Z5760 u32 32),Z1444,Z1444⟩,⟨(R u45 Z2331 45),Z7466,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R (R u80 Z828 80) u112 112),(R (R (R Z4854 u8 8) u29 29) u112 112),(R (R u80 Z828 80) u112 112),(R (R u80 Z828 80) u112 112)⟩,⟨Z1779,Z6630,Z1779,Z1779⟩,⟨(R u113 Z2604 113),Z7727,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3498⟩,⟨⟨Z1028,(R Z5015 u32 32),Z1028,Z1028⟩,⟨(R Z1991 u70 70),Z6845,(R Z1991 u70 70),(R Z1991 u70 70)⟩,(R Z2781 u126 126),Z3855⟩⟩,⟨⟨⟨Z180,(R Z4408 u87 87),Z180,Z180⟩,⟨(R u30 (R u26 Z1314 26) 30),(R (R Z5494 u22 22) u112 112),(R u30 (R u26 Z1314 26) 30),(R u30 (R u26 Z1314 26) 30)⟩,⟨(R u107 Z2233 107),Z7156,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z2993 u126 126)⟩,⟨⟨(R u107 Z554 107),(R (R Z4774 u8 8) u32 32),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1513 u94 94),(R (R Z5782 u32 32) u112 112),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R Z2457 u16 16),Z7518,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3248⟩,⟨⟨(R Z933 u90 90),(R (R Z4878 u8 8) u112 112),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1847,Z6742,Z1847,Z1847⟩,⟨Z2650,Z7764,Z2650,Z2650⟩,Z3579⟩,⟨⟨(R Z1068 u29 29),(R (R Z5212 u22 22) u32 32),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z2038,(R Z6887 u70 70),Z2038,Z2038⟩,Z2816,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3886,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1090 u87 87),Z5252,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2047,(R Z6932 u70 70),Z2047,Z2047⟩,Z2830⟩,⟨⟨Z187,Z4484,Z187,Z187⟩,⟨(R u30 (R u26 Z1320 26) 30),(R (R Z5543 u32 32) u87 87),(R u30 (R u26 Z1320 26) 30),(R u30 (R u26 Z1320 26) 30)⟩,⟨(R u107 Z2238 107),Z7164,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z2998 u90 90) u126 126)⟩,⟨⟨Z565,(R Z4780 u8 8),Z565,Z565⟩,⟨Z1518,(R Z5854 u112 112),Z1518,Z1518⟩,⟨(R u49 Z2495 49),Z7529,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u128 Z3308 128)⟩,⟨⟨Z958,(R (R Z4884 u8 8) u112 112),Z958,Z958⟩,⟨Z1858,Z6754,Z1858,Z1858⟩,⟨Z2663,Z7804,Z2663,Z2663⟩,Z3632⟩⟩,⟨⟨⟨Z35,(R Z4036 u8 8),Z35,Z35⟩,⟨Z1152,(R Z5276 u32 32),Z1152,Z1152⟩,⟨Z2081,(R Z6980 u70 70),Z2081,Z2081⟩,Z2856⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),(R Z4576 u32 32),(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1389,(R Z5668 u32 32),Z1389,Z1389⟩,⟨(R u107 Z2272 107),Z7288,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u45 Z631 45),(R (R Z4807 u8 8) u22 22),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1623 u87 87),(R Z6078 u70 70),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2522,Z7646,Z2522,Z2522⟩,Z3352⟩,⟨⟨Z993,Z4931,Z993,Z993⟩,⟨Z1887,Z6798,Z1887,Z1887⟩,⟨Z2681,Z7838,Z2681,Z2681⟩,Z3758⟩⟩,⟨⟨⟨Z88,Z4112,Z88,Z88⟩,⟨Z1208,(R Z5375 u32 32),Z1208,Z1208⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7049,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2879⟩,⟨⟨(R u80 Z387 80),Z4648,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1413,(R (R Z5714 u29 29) u32 32),Z1413,Z1413⟩,⟨(R u109 Z2320 109),Z7436,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3093⟩,⟨⟨(R Z748 u16 16),(R Z4842 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1754,Z6456,Z1754,Z1754⟩,⟨(R u113 Z2554 113),Z7675,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3460⟩,⟨⟨Z1009,(R Z4975 u87 87),Z1009,Z1009⟩,⟨Z1962,Z6826,Z1962,Z1962⟩,(R u62 Z2742 62),Z3813⟩⟩,⟨⟨⟨Z150,(R (R Z4329 u22 22) u32 32),Z150,Z150⟩,⟨Z1296,(R Z5453 u22 22),Z1296,Z1296⟩,⟨(R u43 Z2214 43),Z7116,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u78 Z492 78),(R Z4744 u8 8),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1460 u90 90),(R Z5767 u32 32),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 Z2360 109),Z7475,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4860 u8 8) u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1789 43),(R Z6716 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),Z7750,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3519⟩,⟨⟨Z1034,(R Z5024 u112 112),Z1034,Z1034⟩,⟨Z1996,Z6863,Z1996,Z1996⟩,(R Z2786 u126 126),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3984 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1122,(R (R Z5258 u29 29) u32 32),Z1122,Z1122⟩,⟨Z2051,(R Z6941 u70 70),Z2051,Z2051⟩,(R Z2837 u87 87)⟩,⟨⟨(R u1 Z200 1),(R Z4554 u32 32),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 (R u26 Z1324 26) 30),(R (R Z5548 u32 32) u87 87),(R u30 (R u26 Z1324 26) 30),(R u30 (R u26 Z1324 26) 30)⟩,⟨(R u43 Z2243 43),Z7191,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R Z588 u16 16),(R (R Z4785 u8 8) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1591,Z5974,Z1591,Z1591⟩,⟨(R u113 Z2508 113),Z7557,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u128 (R (R Z3314 u112 112) u126 126) 128)⟩,⟨⟨Z970,(R Z4891 u8 8),Z970,Z970⟩,⟨Z1863,Z6782,Z1863,Z1863⟩,⟨Z2669,Z7812,Z2669,Z2669⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4048 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1156,Z5300,Z1156,Z1156⟩,⟨Z2088,(R Z6997 u70 70),Z2088,Z2088⟩,(R Z2864 u64 64)⟩,⟨⟨Z318,(R Z4588 u32 32),Z318,Z318⟩,⟨Z1393,(R Z5693 u112 112),Z1393,Z1393⟩,⟨(R u45 Z2299 45),Z7405,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3067⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4812 u8 8) u22 22),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u128 (R u80 Z1670 80) 128),Z6296,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u49 Z2526 49),Z7650,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3373⟩,⟨⟨Z997,(R Z4938 u87 87),Z997,Z997⟩,⟨(R u45 Z1892 45),Z6803,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2708 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4212 u29 29),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u32 32),(R Z5379 u32 32),(R (R (R Z1227 u8 8) u22 22) u32 32),(R (R (R Z1227 u8 8) u22 22) u32 32)⟩,⟨Z2177,Z7074,Z2177,Z2177⟩,(R u128 Z2884 128)⟩,⟨⟨(R u80 Z397 80),(R Z4696 u112 112),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1421,(R (R Z5746 u29 29) u112 112),Z1421,Z1421⟩,⟨(R u109 Z2324 109),Z7447,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3102⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R Z4846 u8 8),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1769,Z6474,Z1769,Z1769⟩,⟨(R u113 Z2558 113),Z7680,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3465⟩,⟨⟨Z1019,Z4999,Z1019,Z1019⟩,⟨Z1970,Z6835,Z1970,Z1970⟩,Z2763,Z3823⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4338 u22 22),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1304 u90 90),(R (R Z5466 u22 22) u32 32),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2225 43),Z7132,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u62 Z2958 62)⟩,⟨⟨Z512,(R Z4748 u8 8),Z512,Z512⟩,⟨(R Z1465 u90 90),(R Z5773 u32 32),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7480,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z883,(R (R Z4864 u8 8) u32 32),Z883,Z883⟩,⟨(R u107 Z1819 107),(R Z6724 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2633,Z7755,Z2633,Z2633⟩,Z3545⟩,⟨⟨Z1040,Z5044,Z1040,Z1040⟩,⟨Z2020,Z6870,Z2020,Z2020⟩,Z2795,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4007 u8 8) u29 29),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z5267 u29 29),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2057,(R Z6951 u70 70),Z2057,Z2057⟩,Z2841⟩,⟨⟨(R u65 Z237 65),(R Z4564 u32 32),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1360,(R Z5573 u87 87),Z1360,Z1360⟩,⟨(R u43 Z2247 43),Z7236,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u80 Z602 80),(R Z4795 u8 8),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1602,Z5992,Z1602,Z1602⟩,⟨(R u113 Z2513 113),Z7590,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3319⟩,⟨⟨(R Z983 u87 87),(R (R Z4897 u8 8) u112 112),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1875,Z6787,Z1875,Z1875⟩,⟨Z2673,Z7821,Z2673,Z2673⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4084 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1160,(R (R Z5313 u22 22) u87 87),Z1160,Z1160⟩,⟨(R Z2097 u112 112),(R Z7018 u70 70),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R u128 Z2868 128)⟩,⟨⟨Z333,(R Z4604 u112 112),Z333,Z333⟩,⟨Z1398,(R Z5699 u112 112),Z1398,Z1398⟩,⟨(R u45 Z2310 45),Z7413,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u109 Z663 109),(R (R Z4820 u8 8) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6320,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),Z7664,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3382⟩,⟨⟨Z1001,(R (R Z4956 u22 22) u32 32),Z1001,Z1001⟩,⟨(R u109 Z1930 109),Z6812,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2718 113),Z3767⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4224,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1242,(R Z5403 u112 112),Z1242,Z1242⟩,⟨Z2200,Z7079,Z2200,Z2200⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z434 65),(R Z4735 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1429 26),(R (R Z5756 u32 32) u112 112),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u109 Z2328 109),Z7451,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R Z4851 u8 8) u29 29),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1774,Z6512,Z1774,Z1774⟩,⟨(R u49 Z2588 49),Z7710,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3491⟩,⟨⟨Z1024,(R Z5012 u32 32),Z1024,Z1024⟩,⟨Z1983,Z6842,Z1983,Z1983⟩,Z2773,Z3831⟩⟩,⟨⟨⟨Z176,(R Z4388 u87 87),Z176,Z176⟩,⟨(R u26 Z1309 26),(R (R Z5470 u22 22) u32 32),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2229 107),Z7148,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u62 (R u26 Z2965 26) 62)⟩,⟨⟨(R u107 Z542 107),(R (R Z4770 u8 8) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1507,(R Z5778 u32 32),Z1507,Z1507⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7507,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u128 Z3239 128)⟩,⟨⟨(R Z930 u90 90),(R Z4873 u8 8),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1833,Z6733,Z1833,Z1833⟩,⟨Z2646,Z7760,Z2646,Z2646⟩,Z3551⟩,⟨⟨(R (R Z1064 u22 22) u29 29),(R Z5198 u32 32),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨Z2032,Z6875,Z2032,Z2032⟩,Z2809,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4020 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z5271 u32 32),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2066,(R Z6976 u70 70),Z2066,Z2066⟩,Z2847⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4568 u32 32),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1383,(R Z5664 u32 32),Z1383,Z1383⟩,⟨(R u43 Z2251 43),Z7253,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u80 Z608 80),(R (R (R Z4802 u8 8) u22 22) u29 29),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1614,Z6012,Z1614,Z1614⟩,⟨(R u113 Z2517 113),Z7637,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3325⟩,⟨⟨Z989,(R Z4922 u22 22),Z989,Z989⟩,⟨Z1879,Z6791,Z1879,Z1879⟩,⟨Z2677,Z7833,Z2677,Z2677⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4099,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1166,(R Z5353 u32 32),Z1166,Z1166⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7025 u70 70),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2872⟩,⟨⟨(R Z352 u87 87),Z4628,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1409,(R (R Z5710 u29 29) u32 32),Z1409,Z1409⟩,⟨(R u109 Z2315 109),Z7428,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3085 128)⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R Z4838 u8 8) u29 29),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1744,Z6364,Z1744,Z1744⟩,⟨(R u113 Z2550 113),Z7670,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3434⟩,⟨⟨Z1005,(R Z4965 u22 22),Z1005,Z1005⟩,⟨Z1943,Z6822,Z1943,Z1943⟩,(R u113 Z2726 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4244,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,(R (R Z5424 u22 22) u87 87),Z1254,Z1254⟩,⟨Z2204,Z7111,Z2204,Z2204⟩,(R u113 Z2924 113)⟩,⟨⟨Z455,(R (R Z4740 u8 8) u29 29),Z455,Z455⟩,⟨Z1446,(R Z5761 u32 32),Z1446,Z1446⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7468,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4855 u8 8) u29 29),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1780,Z6634,Z1780,Z1780⟩,⟨(R u113 Z2605 113),Z7730,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3500⟩,⟨⟨Z1029,(R (R Z5016 u32 32) u112 112),Z1029,Z1029⟩,⟨(R Z1992 u70 70),Z6846,(R Z1992 u70 70),(R Z1992 u70 70)⟩,(R Z2782 u126 126),Z3858⟩⟩,⟨⟨⟨Z182,(R Z4420 u87 87),Z182,Z182⟩,⟨(R u26 Z1315 26),(R (R Z5522 u32 32) u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2234 107),Z7159,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z2994 u90 90) u126 126)⟩,⟨⟨(R u107 Z556 107),(R Z4775 u8 8),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1514 u94 94),(R Z5783 u32 32),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7525,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3263⟩,⟨⟨(R Z934 u90 90),(R Z4879 u8 8),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1849,Z6744,Z1849,Z1849⟩,⟨Z2651,Z7766,Z2651,Z2651⟩,Z3581⟩,⟨⟨Z1076,(R Z5221 u22 22),Z1076,Z1076⟩,⟨Z2041,(R Z6889 u70 70),Z2041,Z2041⟩,Z2818,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24875 ok24875)
