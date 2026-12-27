import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s31266 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136352529055790) (lf 57349) (lf 57349)) (node (lf 61027123585063) (lf 8322285614) (lf 61027123585063) (lf 61027123585063)) (node (lf 1745107) (lf 140753327775852) (lf 1745107) (lf 1745107)) (node (lf 9445818464107210014928) (lf 140751448457266) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10403029131) (lf 13087244384) (lf 10403029131) (lf 10403029131)) (node (lf 8120639543) (lf 1116994970223116346) (lf 8120639543) (lf 8120639543)) (node (lf 2056415) (lf 6567806579146423091212) (lf 2056415) (lf 2056415)) (lf 141303956185273)) (node (node (lf 1515669) (lf 113256140750878) (lf 1515669) (lf 1515669)) (node (lf 17047216310) (lf 1144026463994642508) (lf 17047216310) (lf 17047216310)) (node (lf 9003074085041038983332) (lf 792727002838024212) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522833)) (node (node (lf 57727112241161) (lf 918828887084367916) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772278987) (lf 950352990869733412) (lf 15772278987) (lf 15772278987)) (node (lf 62129722466349) (lf 140749300875302) (lf 62129722466349) (lf 62129722466349)) (lf 3211625))) (node (node (node (lf 1089541) (lf 107214866481210) (lf 1089541) (lf 1089541)) (node (lf 1089973376620322978) (lf 1080963973643763766) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 729159) (lf 936838891573641224) (lf 729159) (lf 729159)) (node (lf 68727597867093) (lf 1044949475510779966) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11610988677) (lf 92365419511838) (lf 11610988677) (lf 11610988677)) (node (lf 3959840811) (lf 1080976068271767616) (lf 3959840811) (lf 3959840811)) (node (lf 14832804045) (lf 8781505939988143390732) (lf 14832804045) (lf 14832804045)) (lf 16846315707)) (node (node (lf 12550627467) (lf 927833887449923624) (lf 12550627467) (lf 12550627467)) (node (lf 125908377215173) (lf 1117009263874277460) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642343) (lf 1153051256911921172) (lf 66528037642343) (lf 66528037642343)) (lf 3195179)) (node (node (lf 128104447385737) (lf 9371873825534146887724) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871749) (lf 950357389318963242) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 1071953479746830378) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3424633))) (node (node (node (lf 11074183301) (lf 131952334995520) (lf 11074183301) (lf 11074183301)) (node (lf 958521) (lf 1116992771199860790) (lf 958521) (lf 958521)) (node (lf 1827015) (lf 1153019370268934152) (lf 1827015) (lf 1827015)) (node (lf 8121147495) (lf 1099008065410072684) (lf 8121147495) (lf 8121147495))) (node (node (lf 1006739465) (lf 837769590141796382) (lf 1006739465) (lf 1006739465)) (node (lf 8389140539) (lf 136347495694400) (lf 8389140539) (lf 8389140539)) (node (lf 1925349) (lf 936839991487938574) (lf 1925349) (lf 1925349)) (lf 141304358887615)) (node (node (lf 352291) (lf 92365419708456) (lf 352291) (lf 352291)) (node (lf 15503777927) (lf 122607358771208) (lf 15503777927) (lf 15503777927)) (node (lf 132506789388489) (lf 1098975077108449316) (lf 132506789388489) (lf 132506789388489)) (lf 3227973)) (node (node (lf 1053944578930204834) (lf 918836583665713198) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8707854109071898132620) (lf 127557510234216) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773452495) (lf 828760199782662194) (lf 140203773452495) (lf 140203773452495)) (lf 107213926793246))) (node (node (node (lf 7305658333200028598407) (lf 1080976073842098252) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135802505339063) (lf 7600959380553625829434) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711885001) (lf 1153052355618258952) (lf 16711885001) (lf 16711885001)) (lf 13872496543863466164312)) (node (node (lf 14295408773) (lf 116553870213150) (lf 14295408773) (lf 14295408773)) (node (lf 35738356146207) (lf 9371873840927309676616) (lf 35738356146207) (lf 35738356146207)) (node (lf 7047258181) (lf 1153029266276384782) (lf 7047258181) (lf 7047258181)) (lf 3187075)) (node (node (lf 88859811084653856798556166) (lf 1116985074887098408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668906181) (lf 140751649472524) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742763) (lf 936856485638996004) (lf 7315742763) (lf 7315742763)) (lf 3539285)) (node (node (lf 97318390292621) (lf 1117002666804314158) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405532717199) (lf 116012436930622) (lf 131405532717199) (lf 131405532717199)) (node (lf 141303419363561) (lf 127557308907624) (lf 141303419363561) (lf 141303419363561)) (lf 107213658521640)))) (node (node (node (node (lf 1204357) (lf 100059853537315) (lf 1204357) (lf 1204357)) (node (lf 11142328842320922066958) (lf 1144050653250650158) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1744981) (lf 140753864646772) (lf 1744981) (lf 1744981)) (node (lf 9445818464106941382832) (lf 1153025970560024632) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 11476787339) (lf 136350381604984) (lf 11476787339) (lf 11476787339)) (node (lf 4362543145) (lf 1116994970491748410) (lf 4362543145) (lf 4362543145)) (node (lf 1728667) (lf 828759097855115276) (lf 1728667) (lf 1728667)) (lf 9445854497302812360888)) (node (node (lf 1515657) (lf 116556554731550) (lf 1515657) (lf 1515657)) (node (lf 565315) (lf 1144026463994871884) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 6789203541226405904404) (lf 7449927719) (lf 7449927719)) (lf 3440927)) (node (node (lf 57728185999369) (lf 1080958476085624876) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551710789) (lf 950360687451242532) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016382146554406048989228) (lf 1044949473900167206) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3244397))) (node (node (node (lf 4630585349) (lf 1080971125435793466) (lf 4630585349) (lf 4630585349)) (node (lf 466995) (lf 9150485880549023481910) (lf 466995) (lf 466995)) (node (lf 974919) (lf 936839991085285384) (lf 974919) (lf 974919)) (node (lf 8389566549) (lf 1153049060707205182) (lf 8389566549) (lf 8389566549))) (node (node (lf 1171471) (lf 94562295316510) (lf 1171471) (lf 1171471)) (node (lf 105015911211163) (lf 954876376337989696) (lf 105015911211163) (lf 105015911211163)) (node (lf 778319) (lf 1044949472155336716) (lf 778319) (lf 778319)) (lf 14020088513050675347548)) (node (node (lf 1220749) (lf 92367298609192) (lf 1220749) (lf 1220749)) (node (lf 8412670172896167502018) (lf 1117009264142909524) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129453998121) (lf 936839992964333604) (lf 62129453998121) (lf 62129453998121)) (lf 3457327)) (node (node (lf 6789194545579406164104) (lf 94566322274348) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130306155323589) (lf 1044951123436044330) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856897071) (lf 8707664936990316838954) (lf 62129856897071) (lf 62129856897071)) (lf 3187075))) (node (node (node (lf 1105927) (lf 10939760704) (lf 1105927) (lf 1105927)) (node (lf 303125) (lf 1116992771468492854) (lf 303125) (lf 303125)) (node (lf 1630359) (lf 936853185225015304) (lf 1630359) (lf 1630359)) (node (lf 17114800375) (lf 140753864622196) (lf 17114800375) (lf 17114800375))) (node (node (lf 18253709320) (lf 100063880069150) (lf 18253709320) (lf 18253709320)) (node (lf 532525) (lf 131949717749824) (lf 532525) (lf 532525)) (node (lf 1925351) (lf 855780695753605134) (lf 1925351) (lf 1925351)) (lf 9445881521099734106334)) (node (node (lf 1466531) (lf 1144006672785080360) (lf 1466531) (lf 1466531)) (node (lf 12101532535098123534404) (lf 1004392886252634124) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 128108474212521) (lf 936846590034198564) (lf 128108474212521) (lf 128108474212521)) (lf 3391821)) (node (node (lf 1417261) (lf 102262903357486) (lf 1417261) (lf 1417261)) (node (lf 12322920488879339946054) (lf 130856045117550) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1144046262788374734) (lf 114361558761528) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 107214866432030))) (node (node (node (lf 9740205152082650513412) (lf 113262784905294) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015642841239) (lf 9371846811632964010042) (lf 105015642841239) (lf 105015642841239)) (node (lf 1007709) (lf 792714907673067532) (lf 1007709) (lf 1007709)) (lf 13872496542763149099064)) (node (node (lf 3691241495) (lf 8322023454) (lf 3691241495) (lf 3691241495)) (node (lf 34638576148511) (lf 9371900862525073948744) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852564517) (lf 1098992667818098702) (lf 7852564517) (lf 7852564517)) (lf 3350935)) (node (node (lf 127004935774343) (lf 94562295332908) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035209) (lf 950363984509779982) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 1071971071530221604) (lf 15906726091) (lf 15906726091)) (lf 3318163)) (node (node (lf 130303739125901) (lf 1117004865827602478) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297806) (lf 1044951125180874820) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419363505) (lf 17181573296) (lf 141303419363505) (lf 141303419363505)) (lf 107213659013160)))) (node (node (node (node (lf 1335431) (lf 900827140072210486) (lf 1335431) (lf 1335431)) (node (lf 16107577516) (lf 837769592691966006) (lf 16107577516) (lf 16107577516)) (node (lf 102762974726248130400632852) (lf 792711608869699592) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846332147) (lf 1062963873617641528) (lf 16846332147) (lf 16846332147))) (node (node (lf 7453250302387237781643) (lf 139648916504700) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416639145) (lf 109957605818432) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956932425629850) (lf 1098975075497836556) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445854496202495295672)) (node (node (lf 1269787) (lf 131949717749790) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 9371900865823608832078) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 1153019371074240532) (lf 15638257831) (lf 15638257831)) (lf 3178789)) (node (node (lf 101716705222823) (lf 7822320301741961707564) (lf 101716705222823) (lf 101716705222823)) (node (lf 12249124504285601153092) (lf 140751649669156) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 130307900154029) (lf 1153052357631524902) (lf 130307900154029) (lf 130307900154029)) (lf 3375473))) (node (node (node (lf 4630814725) (lf 1144021520219095098) (lf 4630814725) (lf 4630814725)) (node (lf 417829) (lf 7822347328837284118582) (lf 417829) (lf 417829)) (node (lf 1777875) (lf 1153014972222357512) (lf 1777875) (lf 1777875)) (node (lf 136355885498596) (lf 1098992671441977412) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5301985295) (lf 100059182383134) (lf 5301985295) (lf 5301985295)) (node (lf 855786745484361882) (lf 113258019799104) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2089183) (lf 1153049057351761932) (lf 2089183) (lf 2089183)) (lf 14093884496544365527102)) (node (node (lf 120956615032972) (lf 819747499480105000) (lf 120956615032972) (lf 120956615032972)) (node (lf 8412670172895966150788) (lf 136347764326496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751456828358694338600) (lf 936842191987621924) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3506487)) (node (node (lf 8560118009301034107016) (lf 837769590141796398) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130306155323533) (lf 140751649718314) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438094895) (lf 936856486041649194) (lf 69826438094895) (lf 69826438094895)) (lf 3506557))) (node (node (node (lf 9597689991) (lf 139651063988288) (lf 9597689991) (lf 9597689991)) (node (lf 1499191) (lf 918836583665762362) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 936856483759947784) (lf 5973385289) (lf 5973385289)) (node (lf 16577880247) (lf 1153052362329145452) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 954865381221548062) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 139646433460288) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 140749300678670) (lf 1990891) (lf 1990891)) (lf 9408965512754617893054)) (node (node (lf 125905692598437) (lf 9150503887250951602216) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455614661) (lf 122607358803980) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835670185) (lf 936849888569131044) (lf 136904835670185) (lf 136904835670185)) (lf 3440975)) (node (node (lf 3020251149) (lf 113254932676654) (lf 3020251149) (lf 3020251149)) (node (lf 100949364644899552838074382) (lf 950367285460631602) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657386792662171752) (lf 140749837828152) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 112163272884254))) (node (node (node (lf 11342520453) (lf 1117009268907638868) (lf 11342520453) (lf 11342520453)) (node (lf 135802505322663) (lf 9150512904345811009594) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007643) (lf 6567779557548658819084) (lf 1007643) (lf 1007643)) (lf 141303956300009)) (node (node (lf 12282159251) (lf 1117002666804314142) (lf 12282159251) (lf 12282159251)) (node (lf 69823216705567) (lf 1117002667073142856) (lf 69823216705567) (lf 69823216705567)) (node (lf 15638241477) (lf 1153052356020912142) (lf 15638241477) (lf 15638241477)) (lf 3178765)) (node (node (lf 8486322021408760414342) (lf 819749694476828716) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560262138234951729288) (lf 1062972117136277518) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 9003074047650059616292) (lf 16040943787) (lf 16040943787)) (lf 3473761)) (node (node (lf 130303739076749) (lf 113258019799086) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178595533) (lf 140752455237700) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057856689) (lf 140753327489132) (lf 132507057856689) (lf 132507057856689)) (lf 107213926957100)))) (node (node (node (node (lf 1597579) (lf 100063880069155) (lf 1597579) (lf 1597579)) (node (lf 3959873587) (lf 918834384642506806) (lf 3959873587) (lf 3959873587)) (node (lf 8117540287063797563540) (lf 936830095480487944) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846315699) (lf 9003074058645175894072) (lf 16846315699) (lf 16846315699))) (node (node (lf 5167751181) (lf 92363272028190) (lf 5167751181) (lf 5167751181)) (node (lf 136351858475176) (lf 1144024264971190336) (lf 136351858475176) (lf 136351858475176)) (node (lf 8389402717) (lf 936849886958518284) (lf 8389402717) (lf 8389402717)) (lf 8523833403)) (node (node (lf 1269907) (lf 774711499179786280) (lf 1269907) (lf 1269907)) (node (lf 97926681115943859833552900) (lf 9372026966613175435342) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 936853186030321684) (lf 16577781927) (lf 16577781927)) (lf 3326245)) (node (node (lf 97318121808009) (lf 918828890305691692) (lf 97318121808009) (lf 97318121808009)) (node (lf 12249124504285601103884) (lf 950367284655325222) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 130307497500845) (lf 882802295396925482) (lf 130307497500845) (lf 130307497500845)) (lf 3539313))) (node (node (node (lf 13221568645) (lf 116559171977280) (lf 13221568645) (lf 13221568645)) (node (lf 7852154917) (lf 954863183003811894) (lf 7852154917) (lf 7852154917)) (node (lf 1777815) (lf 1062946278210371592) (lf 1777815) (lf 1777815)) (node (lf 136355885383892) (lf 1153055658179723332) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 113259295359110) (lf 6442827806) (lf 113259295359110) (lf 113259295359110)) (node (lf 1126002723126591642) (lf 1117009263874179136) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 193520556818520) (lf 936830095883141134) (lf 193520556818520) (lf 193520556818520)) (lf 141304358985967)) (node (node (lf 10551960982613777367054) (lf 9371783751342576058408) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15503794375) (lf 1144046255204171888) (lf 15503794375) (lf 15503794375)) (node (lf 136904835915977) (lf 855780697230000164) (lf 136904835915977) (lf 136904835915977)) (lf 3473729)) (node (node (lf 102815948431499) (lf 100062001020974) (lf 102815948431499) (lf 102815948431499)) (node (lf 130306960629901) (lf 116011631509572) (lf 130306960629901) (lf 130306960629901)) (node (lf 140203907735783) (lf 140751448391722) (lf 140203907735783) (lf 140203907735783)) (lf 3441023))) (node (node (node (lf 11208351879) (lf 109962102538312) (lf 11208351879) (lf 11208351879)) (node (lf 105015777091763) (lf 1080966172667019322) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901705) (lf 1098992667415445512) (lf 8120901705) (lf 8120901705)) (lf 9372063017957968363702)) (node (node (lf 14295408787) (lf 1144016568389681182) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956091) (lf 918844283468480584) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990819) (lf 936853185627668494) (lf 1990819) (lf 1990819)) (lf 17249059056)) (node (node (lf 1026913085091496068) (lf 9150539916047970631720) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128106595147913) (lf 116012436520972) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579047833768) (lf 936853187104063524) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375445)) (node (node (lf 7315234853) (lf 136347495432238) (lf 7315234853) (lf 7315234853)) (node (lf 114912858267791) (lf 116012436881464) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192107241) (lf 114362364067908) (lf 132507192107241) (lf 132507192107241)) (lf 136352529055774))) (node (node (node (lf 1138699) (lf 1144030866671910996) (lf 1138699) (lf 1138699)) (node (lf 9076653868811560468630) (lf 9150539925943575281722) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 1153011673955860492) (lf 1810635) (lf 1810635)) (lf 141303956283577)) (node (node (lf 1237129) (lf 1080976068271767582) (lf 1237129) (lf 1237129)) (node (lf 69823216607263) (lf 9150539935839179931724) (lf 69823216607263) (lf 69823216607263)) (node (lf 15906676901) (lf 7010501419716539875348) (lf 15906676901) (lf 15906676901)) (lf 3375377)) (node (node (lf 22542605918217) (lf 9371765739143089799212) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302231115) (lf 950352989795991572) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 792727004045983782) (lf 1941613) (lf 1941613)) (lf 3162467)) (node (node (lf 1062944631225090188) (lf 116556554731566) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131955422773452) (lf 17181696208) (lf 131955422773452) (lf 131955422773452)) (node (lf 141303419314385) (lf 9002839868166017318962) (lf 141303419314385) (lf 141303419314385)) (lf 10939269166))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 10939760686) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049777679) (lf 139646433230894) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728707) (lf 140753327874156) (lf 1728707) (lf 1728707)) (node (lf 9445818464107210014896) (lf 1153052358436831282) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11476770955) (lf 1117024662070427760) (lf 11476770955) (lf 11476770955)) (node (lf 35737953558569) (lf 102262903668794) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826971) (lf 936842190377009164) (lf 1826971) (lf 1826971)) (lf 141303956054201)) (node (node (lf 1777813) (lf 113258019799070) (lf 1777813) (lf 1777813)) (node (lf 139650796044470) (lf 1080976069077368908) (lf 139650796044470) (lf 139650796044470)) (node (lf 1892455) (lf 114361021661204) (lf 1892455) (lf 1892455)) (lf 3178773)) (node (node (lf 31338833158153) (lf 927836086473326636) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893197963) (lf 116010289233956) (lf 13893197963) (lf 13893197963)) (node (lf 68726792429645) (lf 936849888703348774) (lf 68726792429645) (lf 68726792429645)) (lf 3309929))) (node (node (node (lf 872488965) (lf 900827140340645946) (lf 872488965) (lf 872488965)) (node (lf 1089971177395601554) (lf 1116992771199598646) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974937) (lf 1153011673687425032) (lf 974937) (lf 974937)) (node (lf 8389599349) (lf 1062963874020294718) (lf 8389599349) (lf 8389599349))) (node (node (lf 13758472325) (lf 1116985074618007582) (lf 13758472325) (lf 13758472325)) (node (lf 8254873643) (lf 1117004865827602496) (lf 8254873643) (lf 8254873643)) (node (lf 1810645) (lf 1153025967607234572) (lf 1810645) (lf 1810645)) (lf 16846250171)) (node (node (lf 1269909) (lf 954855485616799784) (lf 1269909) (lf 1269909)) (node (lf 117111478853765) (lf 116556554829908) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129454227529) (lf 1153055654958497812) (lf 62129454227529) (lf 62129454227529)) (lf 3244331)) (node (node (lf 101716705222793) (lf 954857687324721196) (lf 101716705222793) (lf 101716705222793)) (node (lf 112713566560397) (lf 950360687853895722) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994217999302828) (lf 1098975077511102506) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3449251))) (node (node (node (lf 13221666949) (lf 131954482479168) (lf 13221666949) (lf 13221666949)) (node (lf 3825508373) (lf 100063880413238) (lf 3825508373) (lf 3825508373)) (node (lf 2023647) (lf 936849886690082824) (lf 2023647) (lf 2023647)) (node (lf 8121147447) (lf 140753327751276) (lf 8121147447) (lf 8121147447))) (node (node (lf 149534520999944) (lf 100059853537310) (lf 149534520999944) (lf 149534520999944)) (node (lf 483373) (lf 8322285632) (lf 483373) (lf 483373)) (node (lf 1990885) (lf 1153012773601722382) (lf 1990885) (lf 1990885)) (lf 140204578889919)) (node (node (lf 1351843) (lf 1080956277062369320) (lf 1351843) (lf 1351843)) (node (lf 8486430125394151096454) (lf 1098994316682887176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388457) (lf 140749300858916) (lf 132506789388457) (lf 132506789388457)) (lf 3342661)) (node (node (lf 1053936882281627786) (lf 954865381221548078) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8707854107422429315212) (lf 127558315540584) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9372026984762366017742) (lf 114361156108338) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 13086605342))) (node (node (node (lf 1122313) (lf 1117004870861127756) (lf 1122313) (lf 1122313)) (node (lf 101717107859607) (lf 900822186498523194) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777865) (lf 1153055654153191432) (lf 1777865) (lf 1777865)) (lf 13872496543863466164280)) (node (node (lf 1237015) (lf 6442975262) (lf 1237015) (lf 1237015)) (node (lf 69823350956079) (lf 954873078608461896) (lf 69823350956079) (lf 69823350956079)) (node (lf 7047258149) (lf 1044949472289554446) (lf 7047258149) (lf 7047258149)) (lf 3227907)) (node (node (lf 88859811120682653817520134) (lf 9372062974519473537064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502109321) (lf 140752454778892) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960491) (lf 1153029267752779812) (lf 7449960491) (lf 7449960491)) (lf 3359063)) (node (node (lf 130304007577771) (lf 109959484866606) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405532684431) (lf 1099000917376532542) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192074449) (lf 129756332163180) (lf 132507192074449) (lf 132507192074449)) (lf 900827139132686376)))) (node (node (node (node (lf 1597573) (lf 100066497396790) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594819598) (lf 139646433460270) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327135043605) (lf 140753864745076) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818463007429755056) (lf 936856486981173304) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 13624270987) (lf 136352529088632) (lf 13624270987) (lf 13624270987)) (node (lf 8120705081) (lf 918844280247222336) (lf 8120705081) (lf 8120705081)) (node (lf 2056395) (lf 882802293383659532) (lf 2056395) (lf 2056395)) (lf 9445854497302812229816)) (node (node (lf 1777801) (lf 136347495694366) (lf 1777801) (lf 1777801)) (node (lf 1614019) (lf 8855392031758801862734) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 7010564470111323176980) (lf 16040927463) (lf 16040927463)) (lf 3473695)) (node (node (lf 97318121824421) (lf 1116987273641459756) (lf 97318121824421) (lf 97318121824421)) (node (lf 42336231399437) (lf 1004407181514620964) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824868412175078228012) (lf 140751448358950) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3309933))) (node (node (node (lf 2483134469) (lf 1116999922454822970) (lf 2483134469) (lf 2483134469)) (node (lf 3825623077) (lf 900819989354315830) (lf 3825623077) (lf 3825623077)) (node (lf 581655) (lf 1153012773199069192) (lf 581655) (lf 581655)) (node (lf 136905641320661) (lf 1153051259730493502) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 2080497671) (lf 94564442800158) (lf 2080497671) (lf 2080497671)) (node (lf 138001528610987) (lf 113256140750912) (lf 138001528610987) (lf 138001528610987)) (node (lf 1040479) (lf 1062963870664851468) (lf 1040479) (lf 1040479)) (lf 2089087)) (node (node (lf 1810581) (lf 1144006672784932904) (lf 1810581) (lf 1810581)) (node (lf 7822338331541218279556) (lf 9372062998708729348180) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500509225) (lf 1153012775078117412) (lf 66527500509225) (lf 66527500509225)) (lf 3522863)) (node (node (lf 8560081976655523119240) (lf 1116987273910353964) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912724033677) (lf 1062965521945559082) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574799) (lf 1153019372550635562) (lf 69826572574799) (lf 69826572574799)) (lf 3219847))) (node (node (node (lf 1006706695) (lf 13087244352) (lf 1006706695) (lf 1006706695)) (node (lf 958501) (lf 9372062982216054931510) (lf 958501) (lf 958501)) (node (lf 2023575) (lf 8560145008904202862600) (lf 2023575) (lf 2023575)) (node (lf 16712130791) (lf 1153051262549065832) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 1144014369366392862) (lf 12013707411) (lf 12013707411)) (node (lf 1024065) (lf 1144046255204073536) (lf 1024065) (lf 1024065)) (node (lf 1990887) (lf 114361021612046) (lf 1990887) (lf 1990887)) (lf 9445881521099733975230)) (node (node (lf 1351717) (lf 900812290893873192) (lf 1351717) (lf 1351717)) (node (lf 12101460469257547055112) (lf 950350790235832332) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136905372803273) (lf 8707664933691781955620) (lf 136905372803273) (lf 136905372803273)) (lf 3539277)) (node (node (lf 3020251173) (lf 1144016568389681198) (lf 3020251173) (lf 3020251173)) (node (lf 12322848423038629232654) (lf 134154580000884) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1144046262788341966) (lf 1044936280431722552) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 10939269150))) (node (node (node (lf 11342520455) (lf 116561319559252) (lf 11342520455) (lf 11342520455)) (node (lf 135802505322675) (lf 918836585008037946) (lf 135802505322675) (lf 135802505322675)) (node (lf 761883) (lf 8707529812508821061644) (lf 761883) (lf 761883)) (lf 141303956300021)) (node (node (lf 1237139) (lf 139646432968734) (lf 1237139) (lf 1237139)) (node (lf 69823216705591) (lf 1117002666804510792) (lf 69823216705591) (lf 69823216705591)) (node (lf 6778560549) (lf 140751448162318) (lf 6778560549) (lf 6778560549)) (lf 3514795)) (node (node (lf 819747502366670982) (lf 94564442816556) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8560262142083443769540) (lf 114358739427342) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726059) (lf 1098992669294493732) (lf 15906726059) (lf 15906726059)) (lf 3375457)) (node (node (lf 97318390243469) (lf 112158508154926) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125265038) (lf 1062965523690389572) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507191877809) (lf 1062977067220303976) (lf 132507191877809) (lf 132507191877809)) (lf 1144021519011135528)))) (node (node (node (node (lf 1597575) (lf 918841538581725238) (lf 1597575) (lf 1597575)) (node (lf 16107577512) (lf 837769594571014198) (lf 16107577512) (lf 16107577512)) (node (lf 134704738771141) (lf 936826796945555464) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662515) (lf 1098992670636671032) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 139651063988348) (lf 1155085) (lf 1155085)) (node (lf 136901614297257) (lf 1080973869248479296) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810525) (lf 140749300662284) (lf 1810525) (lf 1810525)) (lf 2056315)) (node (node (lf 2080595987) (lf 136347764326430) (lf 2080595987) (lf 2080595987)) (node (lf 46734412161093) (lf 113258019946574) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 936849887495389204) (lf 16577847527) (lf 16577847527)) (lf 3195173)) (node (node (lf 97318121824393) (lf 900814491796176940) (lf 97318121824393) (lf 97318121824393)) (node (lf 12249052438445024641036) (lf 140752454975524) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132507057823949) (lf 1153055656166457382) (lf 132507057823949) (lf 132507057823949)) (lf 3457393))) (node (node (node (lf 9463472261) (lf 109964249595968) (lf 9463472261) (lf 9463472261)) (node (lf 417813) (lf 927841585239539766) (lf 417813) (lf 417813)) (node (lf 1827033) (lf 828759097586679816) (lf 1827033) (lf 1827033)) (node (lf 136355885498580) (lf 140751448604740) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 43433863667727) (lf 102258474074142) (lf 43433863667727) (lf 43433863667727)) (node (lf 1126004372998078634) (lf 1144027563506122816) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401457348696) (lf 1153051256375050252) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14093884494345342271550)) (node (node (lf 10551960965571011592206) (lf 9371765736944066543656) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630279) (lf 1144050653250650208) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 8707628904894762926116) (lf 136905372803303) (lf 136905372803303)) (lf 3350935)) (node (node (lf 1400875) (lf 100059853537326) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 140752455024682) (lf 130306960629957) (lf 130306960629957)) (node (lf 110621361578709332567834702) (lf 1153029268155433002) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3359103))) (node (node (node (lf 11208302727) (lf 109964249792584) (lf 11208302727) (lf 11208302727)) (node (lf 31339772796967) (lf 927843783054721082) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901717) (lf 1153029265873731592) (lf 8120901717) (lf 8120901717)) (node (lf 17114783975) (lf 1153055660864077932) (lf 17114783975) (lf 17114783975))) (node (node (lf 1243039678052057092) (lf 102261024309278) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35738356244535) (lf 7822338331533634011208) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925315) (lf 936846588557803534) (lf 1925315) (lf 1925315)) (lf 141304358969585)) (node (node (lf 774711505958748292) (lf 918826691282436136) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128106595147973) (lf 950357387305697292) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063176) (lf 8707691955289546227748) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457359)) (node (node (lf 7315234859) (lf 116553870213166) (lf 7315234859) (lf 7315234859)) (node (lf 131405666967755) (lf 1098994319501459506) (lf 131405666967755) (lf 131405666967755)) (node (lf 202317723713644) (lf 114361961414718) (lf 202317723713644) (lf 202317723713644)) (lf 116561319460894))) (node (node (node (lf 13490004101) (lf 116559172304980) (lf 13490004101) (lf 13490004101)) (node (lf 9076653869361651925142) (lf 927843786141843514) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608356753915930) (lf 7010501415318493364236) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141303956299961)) (node (node (lf 12282159239) (lf 109959484866590) (lf 12282159239) (lf 12282159239)) (node (lf 34638307647519) (lf 9372062992111659581512) (lf 34638307647519) (lf 34638307647519)) (node (lf 15638241445) (lf 1153055654555844622) (lf 15638241445) (lf 15638241445)) (lf 3244301)) (node (node (lf 1035927981061849222) (lf 7600878308063751618604) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262142083443769480) (lf 140751649488910) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846250155) (lf 1153051257985663012) (lf 16846250155) (lf 16846250155)) (lf 3490145)) (node (node (lf 792728653582860428) (lf 1144027563506122798) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178595529) (lf 129756533751916) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419347153) (lf 140753461706862) (lf 141303419347153) (lf 141303419347153)) (lf 1116987276527599660)))) (node (node (node (node (lf 1335443) (lf 100066497888310) (lf 1335443) (lf 1335443)) (node (lf 102816619585683) (lf 927841584031465526) (lf 102816619585683) (lf 102816619585683)) (node (lf 9003002018649834406036) (lf 792723703497785352) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 1153051259327840312) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887797121270128132100) (lf 918826688060915742) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1531963) (lf 927853678659469376) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 1153022669072302092) (lf 6241820749) (lf 6241820749)) (lf 17114816755)) (node (node (lf 1269899) (lf 774711503206318120) (lf 1269899) (lf 1269899)) (node (lf 117111747322053) (lf 1117005965608026190) (lf 117111747322053) (lf 117111747322053)) (node (lf 15503777959) (lf 1153025968144105492) (lf 15503777959) (lf 15503777959)) (lf 3162407)) (node (node (lf 128104984289445) (lf 7822347323339725979692) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912724082885) (lf 140751649685542) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080994218402152652) (lf 114361021841450) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 116561319460928) (lf 10000375941) (lf 10000375941)) (node (lf 7852154901) (lf 954863184882860086) (lf 7852154901) (lf 7852154901)) (node (lf 1728711) (lf 1098975075229401096) (lf 1728711) (lf 1728711)) (node (lf 2023543) (lf 1062977069367787624) (lf 2023543) (lf 2023543))) (node (node (lf 13825597578) (lf 136347495284766) (lf 13825597578) (lf 13825597578)) (node (lf 9224227823600260169882) (lf 116556554731584) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 936838891976294414) (lf 876647) (lf 876647)) (lf 141304358985919)) (node (node (lf 86441664369572064459407374) (lf 918826688061112360) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13490512007) (lf 1144050653250683000) (lf 13490512007) (lf 13490512007)) (node (lf 136904835915945) (lf 114361021792292) (lf 136904835915945) (lf 136904835915945)) (lf 3506497)) (node (node (lf 129205167038635) (lf 100063880069166) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898132676) (lf 13960085587) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192058063) (lf 1153049059365027882) (lf 132507192058063) (lf 132507192058063)) (lf 3473791))) (node (node (node (lf 13355835527) (lf 109964250021960) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957911) (lf 1116994970222854202) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368585) (lf 140751448113160) (lf 14564368585) (lf 14564368585)) (lf 2039929)) (node (node (lf 1220741) (lf 109955995140126) (lf 1220741) (lf 1220741)) (node (lf 35738356211759) (lf 9371864833728054919240) (lf 35738356211759) (lf 35738356211759)) (node (lf 8929278100447367282850) (lf 8781505941087655018510) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 141304291852528)) (node (node (lf 1026915284114751620) (lf 1080956277062631464) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013061) (lf 1062965519932293132) (lf 119311039013061) (lf 119311039013061)) (node (lf 9150666052578913616040) (lf 8560145024297365651492) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3391829)) (node (node (lf 59926403915789) (lf 8322023470) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967695) (lf 1062972119954849848) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419363565) (lf 1062957276011003972) (lf 141303419363565) (lf 141303419363565)) (lf 10939760670))) (node (node (node (lf 2885787659) (lf 131954482479200) (lf 2885787659) (lf 2885787659)) (node (lf 1515577) (lf 954865383906115642) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 936839991353720844) (lf 2056413) (lf 2056413)) (lf 136905641238713)) (node (node (lf 1515671) (lf 1117004865827602462) (lf 1515671) (lf 1515671)) (node (lf 140200551866551) (lf 954875279510765644) (lf 140200551866551) (lf 140200551866551)) (node (lf 16443547845) (lf 936838892378947604) (lf 16443547845) (lf 16443547845)) (lf 3408145)) (node (node (lf 57727112241189) (lf 837764092986343468) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893214411) (lf 950357387842568212) (lf 13893214411) (lf 13893214411)) (node (lf 68726792478797) (lf 828759099599945766) (lf 68726792478797) (lf 68726792478797)) (lf 3228003)) (node (node (lf 1062946280693858444) (lf 1144030862041055278) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131955422773448) (lf 140753059340392) (lf 131955422773448) (lf 131955422773448)) (node (lf 141303419314353) (lf 1153022671622438962) (lf 141303419314353) (lf 141303419314353)) (lf 13086752814))))) (node (node (node (node (node (lf 1106053) (lf 13087244334) (lf 1106053) (lf 1106053)) (node (lf 11142112669538808283150) (lf 131949717749806) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1990867) (lf 140753461993582) (lf 1990867) (lf 1990867)) (node (lf 8892402629997261095088) (lf 1153055656971763762) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13624254603) (lf 131952335093872) (lf 13624254603) (lf 13624254603)) (node (lf 66524816023607) (lf 1080966173472718906) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728715) (lf 8707628891700623392780) (lf 1728715) (lf 1728715)) (lf 136904835801273)) (node (node (lf 12416360585) (lf 116554675683358) (lf 12416360585) (lf 12416360585)) (node (lf 4362592313) (lf 1117004866096398412) (lf 4362592313) (lf 4362592313)) (node (lf 7449944167) (lf 1062946279015677972) (lf 7449944167) (lf 7449944167)) (lf 3359007)) (node (node (lf 57728185999397) (lf 954857684640202796) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634004080183119200394) (lf 122607359000612) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792233005) (lf 8560145025396877279270) (lf 68726792233005) (lf 68726792233005)) (lf 3342697))) (node (node (node (lf 1409359877) (lf 918841538850160698) (lf 1409359877) (lf 1409359877)) (node (lf 1089973376418857106) (lf 100063880151094) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 729111) (lf 792724803009429512) (lf 729111) (lf 729111)) (node (lf 8121131093) (lf 1098992671039324222) (lf 8121131093) (lf 8121131093))) (node (node (lf 13758734477) (lf 92367298560030) (lf 13758734477) (lf 13758734477)) (node (lf 105015911276715) (lf 112158508154944) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810637) (lf 936856484028383244) (lf 1810637) (lf 1810637)) (lf 1144052310303654074)) (node (node (lf 1269901) (lf 92365419561000) (lf 1269901) (lf 1269901)) (node (lf 125908377247941) (lf 1080980467123880020) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642313) (lf 792724804888477732) (lf 66528037642313) (lf 66528037642313)) (lf 3309867)) (node (node (lf 128105521225897) (lf 9371900847131911159852) (lf 128105521225897) (lf 128105521225897)) (node (lf 130305886871693) (lf 950367284923760682) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 140749300908074) (lf 1957999) (lf 1957999)) (lf 3473785))) (node (node (node (lf 13221798021) (lf 136350381572160) (lf 13221798021) (lf 13221798021)) (node (lf 7852204069) (lf 1144014369366736950) (lf 7852204069) (lf 7852204069)) (node (lf 1826967) (lf 8560117987306438590472) (lf 1826967) (lf 1826967)) (node (lf 8523800631) (lf 1099009164921700462) (lf 8523800631) (lf 8523800631))) (node (node (lf 18253725708) (lf 100062001020958) (lf 18253725708) (lf 18253725708)) (node (lf 1024059) (lf 139646433230912) (lf 1024059) (lf 1024059)) (node (lf 1876163) (lf 936842190511226894) (lf 1876163) (lf 1876163)) (lf 140204578824383)) (node (node (lf 1368227) (lf 1116985074618204200) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 140751649439752) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 6789203550022498926628) (lf 136904835899593) (lf 136904835899593)) (lf 3424585)) (node (node (lf 8633913990596238000266) (lf 102261024309294) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898083468) (lf 129756533489772) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144046262788374758) (lf 1098976177425383474) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 100066497314846))) (node (node (node (lf 4899020805) (lf 112163273277516) (lf 4899020805) (lf 4899020805)) (node (lf 135802102669479) (lf 9150485882748046737466) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040025) (lf 936826797213990924) (lf 2040025) (lf 2040025)) (lf 13872496543863466033208)) (node (node (lf 2080563219) (lf 131948912050206) (lf 2080563219) (lf 2080563219)) (node (lf 69823350956063) (lf 9150539933640156676168) (lf 69823350956063) (lf 69823350956063)) (node (lf 7315693637) (lf 1062963870799069198) (lf 7315693637) (lf 7315693637)) (lf 3252619)) (node (node (lf 100616656707719) (lf 1144006672785571880) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595131529) (lf 1004392886386851854) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 1044949473765949476) (lf 16040960235) (lf 16040960235)) (lf 3359067)) (node (node (lf 95119232770189) (lf 1144024264971190318) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 140752455188542) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192074417) (lf 130855843790958) (lf 132507192074417) (lf 132507192074417)) (lf 107213658783784)))) (node (node (node (node (lf 1138823) (lf 100060054945846) (lf 1138823) (lf 1138823)) (node (lf 132503030833321) (lf 837769590544482358) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762974726248130400632900) (lf 936825697433911304) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1990771) (lf 1153029269094957112) (lf 1990771) (lf 1990771))) (node (node (lf 11476885643) (lf 1144050655733727352) (lf 11476885643) (lf 11476885643)) (node (lf 8120639529) (lf 927851479636181056) (lf 8120639529) (lf 8120639529)) (node (lf 1663131) (lf 114361021595660) (lf 1663131) (lf 1663131)) (lf 9187586568371679461560)) (node (node (lf 1777849) (lf 8322285598) (lf 1777849) (lf 1777849)) (node (lf 1630403) (lf 9150539936938691559502) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 936846588960456724) (lf 16577798375) (lf 16577798375)) (lf 3490079)) (node (node (lf 92919941079177) (lf 94566322012204) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132458639373) (lf 1062965521542905892) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057873101) (lf 1153049059096592422) (lf 132507057873101) (lf 132507057873101)) (lf 3342701))) (node (node (node (lf 4630618117) (lf 102265521143866) (lf 4630618117) (lf 4630618117)) (node (lf 3825623061) (lf 918834385984782390) (lf 3825623061) (lf 3825623061)) (node (lf 974871) (lf 792727002032717832) (lf 974871) (lf 974871)) (node (lf 136905641205973) (lf 1153055657777070142) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3154370575) (lf 1116987273641295902) (lf 3154370575) (lf 3154370575)) (node (lf 102816351084699) (lf 1080977167783411776) (lf 102816351084699) (lf 102816351084699)) (node (lf 778271) (lf 1071971069919608844) (lf 778271) (lf 778271)) (lf 14093884496544902529118)) (node (node (lf 1810573) (lf 819747495453573160) (lf 1810573) (lf 1810573)) (node (lf 8412634141899923931268) (lf 1144030862041382996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205487820840) (lf 792727003911766052) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359031)) (node (node (lf 8560118005452542083208) (lf 9372062976718496792620) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306960662733) (lf 1071972721200316458) (lf 130306960662733) (lf 130306960662733)) (node (lf 69826572574767) (lf 936853187506716714) (lf 69826572574767) (lf 69826572574767)) (lf 3391869))) (node (node (node (lf 2617319431) (lf 139646432968739) (lf 2617319431) (lf 2617319431)) (node (lf 958485) (lf 1144014369366966326) (lf 958485) (lf 958485)) (node (lf 9076798002143725928598) (lf 8781505937789120135176) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130743) (lf 1153052362060709992) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 102258876825630) (lf 12013723795) (lf 12013723795)) (node (lf 8389140525) (lf 136347764326464) (lf 8389140525) (lf 8389140525)) (node (lf 1892547) (lf 1044931880103510030) (lf 1892547) (lf 1892547)) (lf 9445881521099197104318)) (node (node (lf 88255274378863047984037892) (lf 9150485872852442087464) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12101532535098123534344) (lf 950352989259120652) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136905372803241) (lf 9002812838871671652388) (lf 136905372803241) (lf 136905372803241)) (lf 3359055)) (node (node (lf 24741897609229) (lf 109955995140142) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920488879339945998) (lf 17181597872) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974385) (lf 1062950678941237304) (lf 1974385) (lf 1974385)) (lf 13086752798))) (node (node (node (lf 13490004103) (lf 1080980471888609364) (lf 13490004103) (lf 13490004103)) (node (lf 135801968418983) (lf 918836586887086138) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007691) (lf 6272631652368769122316) (lf 1007691) (lf 1007691)) (lf 136905775554793)) (node (node (lf 1237127) (lf 918844280247222302) (lf 1237127) (lf 1237127)) (node (lf 34638576082975) (lf 109959485063240) (lf 34638576082975) (lf 34638576082975)) (node (lf 15906709733) (lf 1153049057485979662) (lf 15906709733) (lf 15906709733)) (lf 3178761)) (node (node (lf 1035927981128999074) (lf 94566321864748) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 7969930299079227113608) (lf 116012436537358) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846282987) (lf 140751448342564) (lf 16846282987) (lf 16846282987)) (lf 3408225)) (node (node (lf 130304007577765) (lf 954876376337989678) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092016033906830) (lf 1098994320709419076) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419347177) (lf 140753059053672) (lf 141303419347177) (lf 141303419347177)) (lf 107213926809644)))) (node (node (node (node (lf 1204363) (lf 954870335600754742) (lf 1204363) (lf 1204363)) (node (lf 131953275011240) (lf 9371783759039157452854) (lf 131953275011240) (lf 131953275011240)) (node (lf 134704470204565) (lf 1152999579059339272) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846348531) (lf 140751448506424) (lf 16846348531) (lf 16846348531))) (node (node (lf 5167489035) (lf 92362064068638) (lf 5167489035) (lf 5167489035)) (node (lf 16711622839) (lf 1117002666804314176) (lf 16711622839) (lf 16711622839)) (node (lf 6510321749) (lf 8707664920497642422284) (lf 6510321749) (lf 6510321749)) (lf 8523849851)) (node (node (lf 2080595979) (lf 1144050653250650142) (lf 2080595979) (lf 2080595979)) (node (lf 46734143692805) (lf 1144027563506270286) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040911047) (lf 9002839851673342902292) (lf 16040911047) (lf 16040911047)) (lf 3227941)) (node (node (lf 128104984289447) (lf 9371846803936382615596) (lf 128104984289447) (lf 128104984289447)) (node (lf 12249124496039062568972) (lf 950352991003951142) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057823917) (lf 828759099868381226) (lf 132507057823917) (lf 132507057823917)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 112163272884288) (lf 10000343173) (lf 10000343173)) (node (lf 958515) (lf 927841587118587958) (lf 958515) (lf 958515)) (node (lf 1777863) (lf 114361021562888) (lf 1777863) (lf 1777863)) (node (lf 1117027414004498644) (lf 1153051260133146692) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9597698182) (lf 4295344158) (lf 9597698182) (lf 9597698182)) (node (lf 1126004372998078618) (lf 116554675683392) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401457348696) (lf 1153052355886694412) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 115457101795695841518534718)) (node (node (lf 10551960982613777399830) (lf 837761893963087912) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5302198343) (lf 139646433460320) (lf 5302198343) (lf 5302198343)) (node (lf 132506789404873) (lf 1153014974101405732) (lf 132506789404873) (lf 132506789404873)) (lf 3375425)) (node (node (lf 90068884478223274941366282) (lf 927841584031383598) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793800333) (lf 116010423550002) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203907735787) (lf 1044949474168602666) (lf 140203907735787) (lf 140203907735787)) (lf 3383707))) (node (node (node (lf 13355786375) (lf 1080973874818842696) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123407855638) (lf 954865381221597242) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288969) (lf 1044949471886901256) (lf 6510288969) (lf 6510288969)) (node (lf 17114783927) (lf 1153055660998295662) (lf 17114783927) (lf 17114783927))) (node (node (lf 1220755) (lf 1116994970222805022) (lf 1220755) (lf 1220755)) (node (lf 35738356244527) (lf 918844281589432392) (lf 35738356244527) (lf 35738356244527)) (node (lf 1925283) (lf 1153019370671587342) (lf 1925283) (lf 1925283)) (lf 141304291852528)) (node (node (lf 1026915284316102818) (lf 927833890537193512) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 110514274869385) (lf 950360685840629772) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579048063144) (lf 9002839860469435924516) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3490127)) (node (node (lf 59926403964941) (lf 6442975278) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858300559) (lf 950363987328352312) (lf 114912858300559) (lf 114912858300559)) (node (lf 202317723713640) (lf 1062953977476120638) (lf 202317723713640) (lf 202317723713640)) (lf 13087014942))) (node (node (node (lf 13490266249) (lf 116561319788628) (lf 13490266249) (lf 13490266249)) (node (lf 9076626847213796245654) (lf 9371873833230728282170) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 936838891842076684) (lf 1827037) (lf 1827037)) (lf 141303956283625)) (node (node (lf 1237141) (lf 1144024264971190302) (lf 1237141) (lf 1237141)) (node (lf 69823216672815) (lf 1144024264971616328) (lf 69823216672815) (lf 69823216672815)) (node (lf 16443613413) (lf 6567779561946705330196) (lf 16443613413) (lf 16443613413)) (lf 3293453)) (node (node (lf 1384489) (lf 819749696624312364) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443753096) (lf 140752454795278) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15772246187) (lf 1153052357497307172) (lf 15772246187) (lf 15772246187)) (lf 3514795)) (node (node (lf 1062946280693907620) (lf 116554675683374) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132505178579145) (lf 134154580263028) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347121) (lf 140753864360052) (lf 141303419347121) (lf 141303419347121)) (lf 94568939749420)))) (node (node (node (node (lf 1597587) (lf 100063880175670) (lf 1597587) (lf 1597587)) (node (lf 133603213631667) (lf 954863182198341686) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002017000365523092) (lf 6789140484234552836104) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 1153055657374416952) (lf 2007157) (lf 2007157))) (node (node (lf 11610988683) (lf 927833887449874462) (lf 11610988683) (lf 11610988683)) (node (lf 4228341811) (lf 954875276826345536) (lf 4228341811) (lf 4228341811)) (node (lf 8389369941) (lf 936853185493450764) (lf 8389369941) (lf 8389369941)) (lf 17114816747)) (node (node (lf 1532059) (lf 819747494782418984) (lf 1532059) (lf 1532059)) (node (lf 125907840344261) (lf 9372062995410194464846) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266164902) (lf 1098992668220751892) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211559)) (node (node (lf 101716168319113) (lf 9150512896649229615148) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306155323595) (lf 116010289283114) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080994218402152620) (lf 1044931881982558250) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3375481))) (node (node (node (lf 11074117765) (lf 10939531328) (lf 11074117765) (lf 11074117765)) (node (lf 466981) (lf 9371900852629469298742) (lf 466981) (lf 466981)) (node (lf 2023635) (lf 140749300629512) (lf 2023635) (lf 2023635)) (node (lf 8121147507) (lf 1099005866386817128) (lf 8121147507) (lf 8121147507))) (node (node (lf 13825597574) (lf 8321875998) (lf 13825597574) (lf 13825597574)) (node (lf 532539) (lf 1144030862041055296) (lf 532539) (lf 532539)) (node (lf 106994141370981130044981282) (lf 1153011674090078222) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304358953199)) (node (node (lf 303139) (lf 927833887450071080) (lf 303139) (lf 303139)) (node (lf 15503843527) (lf 950352988990685192) (lf 15503843527) (lf 15503843527)) (node (lf 128108608430249) (lf 1044931881579905060) (lf 128108608430249) (lf 128108608430249)) (lf 3522881)) (node (node (lf 129204227498123) (lf 1144014369366392878) (lf 129204227498123) (lf 129204227498123)) (node (lf 8117504253868195217548) (lf 14161674416) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203907735759) (lf 1153051258388316202) (lf 140203907735759) (lf 140203907735759)) (lf 3506559))) (node (node (node (lf 11208417415) (lf 1144024269602144328) (lf 11208417415) (lf 11208417415)) (node (lf 135802102669491) (lf 102262903406650) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711885013) (lf 1153049057083326472) (lf 16711885013) (lf 16711885013)) (lf 66528440295481)) (node (node (lf 1745045) (lf 112155286831134) (lf 1745045) (lf 1745045)) (node (lf 35738356211743) (lf 7822347338732888768584) (lf 35738356211743) (lf 35738356211743)) (node (lf 7315726437) (lf 1153025967741452302) (lf 7315726437) (lf 7315726437)) (lf 17249009904)) (node (node (lf 1368103) (lf 1116985074618466344) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 1062972117002059788) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 8707718976887310499876) (lf 1925227) (lf 1925227)) (lf 3473749)) (node (node (lf 7315234829) (lf 139646432968750) (lf 7315234829) (lf 7315234829)) (node (lf 131405532717255) (lf 140751649833016) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192107217) (lf 1098986073030033476) (lf 132507192107217) (lf 132507192107217)) (lf 13087244318))) (node (node (node (lf 2885804043) (lf 136352529055840) (lf 2885804043) (lf 2885804043)) (node (lf 4362543159) (lf 9371900854828492554298) (lf 4362543159) (lf 4362543159)) (node (lf 1810587) (lf 1153012773467504652) (lf 1810587) (lf 1810587)) (lf 136905641107641)) (node (node (lf 12416376969) (lf 112158508154910) (lf 12416376969) (lf 12416376969)) (node (lf 12819316918) (lf 1117004865827766348) (lf 12819316918) (lf 12819316918)) (node (lf 16443547813) (lf 9002749779680795328532) (lf 16443547813) (lf 16443547813)) (lf 3457297)) (node (node (lf 31338833174537) (lf 837764097012875308) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772262603) (lf 1062965520469164052) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 114361021808678) (lf 68727060930637) (lf 68727060930637)) (lf 3309923)) (node (node (lf 25841409253391) (lf 131948912312366) (lf 25841409253391) (lf 25841409253391)) (node (lf 131955422757064) (lf 140753059438696) (lf 131955422757064) (lf 131955422757064)) (node (lf 132506789224625) (lf 936853188043587634) (lf 132506789224625) (lf 132506789224625)) (lf 10939531310))))) (node (node (node (node (node (lf 1138821) (lf 139651063988270) (lf 1138821) (lf 1138821)) (node (lf 11142328850567594852390) (lf 136347764326446) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1728659) (lf 140753462091886) (lf 1728659) (lf 1728659)) (node (lf 9445818464107209818288) (lf 936853188446240824) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10403045515) (lf 131954482577520) (lf 10403045515) (lf 10403045515)) (node (lf 66524279136297) (lf 9372026955618059157562) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056403) (lf 1153014972490792972) (lf 2056403) (lf 2056403)) (lf 9445854497302812360920)) (node (node (lf 14564139157) (lf 1117009263874179102) (lf 14564139157) (lf 14564139157)) (node (lf 175926223028280) (lf 9372062994310682837068) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047274535) (lf 140749300727828) (lf 7047274535) (lf 7047274535)) (lf 3408159)) (node (node (lf 57727112224777) (lf 94564442964012) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 950357388916310052) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623630630956) (lf 1153029267886997542) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3178861))) (node (node (node (lf 2483101701) (lf 954870335869190202) (lf 2483101701) (lf 2483101701)) (node (lf 8929061901273685835922) (lf 1144014369366474806) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778263) (lf 7010510420318724866056) (lf 778263) (lf 778263)) (node (lf 68727329300565) (lf 140751448555582) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 918828891447050372) (lf 1144006672784883742) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 138001528610995) (lf 1144026463994478656) (lf 138001528610995) (lf 138001528610995)) (node (lf 794719) (lf 1153029266142167052) (lf 794719) (lf 794719)) (lf 8389566573)) (node (node (lf 10403094669) (lf 1116985074618056744) (lf 10403094669) (lf 10403094669)) (node (lf 117111747289221) (lf 9372026969911710318676) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642281) (lf 7010510435711887654948) (lf 66528037642281) (lf 66528037642281)) (lf 3359023)) (node (node (lf 128104984289417) (lf 1116987273641721900) (lf 128104984289417) (lf 128104984289417)) (node (lf 121510062301381) (lf 116012436766762) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856929839) (lf 8560090984400371990570) (lf 62129856929839) (lf 62129856929839)) (lf 3506553))) (node (node (node (lf 7231862348606289805445) (lf 136352529055808) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7852204053) (lf 1080963974449463350) (lf 7852204053) (lf 7852204053)) (node (lf 2023623) (lf 1153022668803866632) (lf 2023623) (lf 2023623)) (node (lf 16712130803) (lf 140753461969006) (lf 16712130803) (lf 16712130803))) (node (node (lf 18253725704) (lf 1116992771199516702) (lf 18253725704) (lf 18253725704)) (node (lf 8389091373) (lf 1117024657037197376) (lf 8389091373) (lf 8389091373)) (node (lf 1876131) (lf 828759097989333006) (lf 1876131) (lf 1876131)) (lf 140204310388927)) (node (node (lf 1400995) (lf 92367298756648) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 140752454746120) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899561) (lf 7010564478907416199204) (lf 136904835899561) (lf 136904835899561)) (lf 3457353)) (node (node (lf 1053944578863022218) (lf 1116994970222805038) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1695823) (lf 129757338796140) (lf 1695823) (lf 1695823)) (node (lf 1080995317913796814) (lf 882806693846089784) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 107214597963806))) (node (node (node (lf 4899282953) (lf 1144026468625399884) (lf 4899282953) (lf 4899282953)) (node (lf 105015642841255) (lf 900822188377571386) (lf 105015642841255) (lf 105015642841255)) (node (lf 761931) (lf 1152999579327774732) (lf 761931) (lf 761931)) (lf 13872496543862660726840)) (node (node (lf 2080563207) (lf 136347495432222) (lf 2080563207) (lf 2080563207)) (node (lf 34638576148527) (lf 954873080487510088) (lf 34638576148527) (lf 34638576148527)) (node (lf 7315693605) (lf 1071971070053826574) (lf 7315693605) (lf 7315693605)) (lf 3293443)) (node (node (lf 127005875314855) (lf 837764092583591980) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107668971721) (lf 950352989393338382) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846266603) (lf 1062963872275464228) (lf 16846266603) (lf 16846266603)) (lf 3391835)) (node (node (lf 130303739125925) (lf 112156629106734) (lf 130303739125925) (lf 130303739125925)) (node (lf 8191291231262545068174) (lf 116012436979780) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419363537) (lf 134154378674292) (lf 141303419363537) (lf 141303419363537)) (lf 1080971124227833896)))) (node (node (node (node (lf 1204359) (lf 107214598045750) (lf 1204359) (lf 1204359)) (node (lf 11879678120) (lf 7379535399074901999670) (lf 11879678120) (lf 11879678120)) (node (lf 102762089264516544363790356) (lf 1152998479547695112) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 1044949475108126776) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624500363) (lf 1144050657881211000) (lf 13624500363) (lf 13624500363)) (node (lf 66524816023593) (lf 954873077803057216) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056347) (lf 1062946278478807052) (lf 2056347) (lf 2056347)) (lf 9445854497302006923448)) (node (node (lf 972878684649324680) (lf 1117024657037197342) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1663171) (lf 954876379022393422) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 9002812830075578630164) (lf 15638257863) (lf 15638257863)) (lf 3522847)) (node (node (lf 128104447402149) (lf 1144008871808335916) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551661581) (lf 1062972118612672548) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 1153051258119880742) (lf 132507057873069) (lf 132507057873069)) (lf 3244399))) (node (node (node (lf 4630683653) (lf 107214866972730) (lf 4630683653) (lf 4630683653)) (node (lf 7852204083) (lf 918834387863830582) (lf 7852204083) (lf 7852204083)) (node (lf 103367511432038938879508502) (lf 936842190108573704) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1117027414004498644) (lf 1062963874422947908) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5301854223) (lf 94566321848350) (lf 5301854223) (lf 5301854223)) (node (lf 138001260109995) (lf 1117005965339246656) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 140751448145932) (lf 1827023) (lf 1827023)) (lf 14093884496544902398014)) (node (node (lf 14832279693) (lf 9150404808059149271080) (lf 14832279693) (lf 14832279693)) (node (lf 8412670170696942895236) (lf 131949717749856) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807456308923179341512744) (lf 6567806592340562624548) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424567)) (node (node (lf 8560118009301034123400) (lf 1144008871808827436) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 121510062301325) (lf 1098994318964588586) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856700463) (lf 1153025969620500522) (lf 62129856700463) (lf 62129856700463)) (lf 3416479))) (node (node (node (lf 2617368583) (lf 139646432993344) (lf 2617368583) (lf 2617368583)) (node (lf 7852040213) (lf 900822184887844922) (lf 7852040213) (lf 7852040213)) (node (lf 6510288981) (lf 1153025967338799112) (lf 6510288981) (lf 6510288981)) (node (lf 17114783987) (lf 1153055660595642472) (lf 17114783987) (lf 17114783987))) (node (node (lf 7748434236364146507923) (lf 918836583665713182) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1024045) (lf 1144050653250650176) (lf 1024045) (lf 1024045)) (node (lf 1892515) (lf 1098975075632054286) (lf 1892515) (lf 1892515)) (lf 9445881518900173848766)) (node (node (lf 95119098552453) (lf 918826689403387944) (lf 95119098552453) (lf 95119098552453)) (node (lf 12101532535098123517960) (lf 116010289037324) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 132506789159081) (lf 1153019372147982372) (lf 132506789159081) (lf 132506789159081)) (lf 3408207)) (node (node (lf 59926403964965) (lf 112155286831150) (lf 59926403964965) (lf 59926403964965)) (node (lf 12322920488879339913230) (lf 17181696176) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129856946281) (lf 1098979475960266808) (lf 62129856946281) (lf 62129856946281)) (lf 109964249595934))) (node (node (node (lf 110512261111943) (lf 1117009266760155220) (lf 110512261111943) (lf 110512261111943)) (node (lf 105015642742935) (lf 7822347331036307374138) (lf 105015642742935) (lf 105015642742935)) (node (lf 614427) (lf 792723703766220812) (lf 614427) (lf 614427)) (lf 136905775554745)) (node (node (lf 1499287) (lf 109957605818398) (lf 1499287) (lf 1499287)) (node (lf 69823216705583) (lf 1080973870054113352) (lf 69823216705583) (lf 69823216705583)) (node (lf 16443580645) (lf 1153051256509267982) (lf 16443580645) (lf 16443580645)) (lf 3293449)) (node (node (lf 1035920284480454790) (lf 1144008871808188460) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560226109437932765320) (lf 122609506304014) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 1153049058962374692) (lf 16040943819) (lf 16040943819)) (lf 3440993)) (node (node (lf 130304007577741) (lf 113256140750894) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858317001) (lf 140751649931332) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057856721) (lf 1099008063262589036) (lf 132507057856721) (lf 132507057856721)) (lf 94568939257900)))) (node (node (node (node (lf 1335435) (lf 1116999922186387510) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 900819985864589366) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 792714907404632072) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880243) (lf 1153049060304551992) (lf 16577880243) (lf 16577880243))) (node (node (lf 5167489029) (lf 819747494782369822) (lf 5167489029) (lf 5167489029)) (node (lf 16711622825) (lf 109959484866624) (lf 16711622825) (lf 16711622825)) (node (lf 6510321741) (lf 1153019370537369612) (lf 6510321741) (lf 6510321741)) (lf 8389615675)) (node (node (lf 3959676955) (lf 139646433460254) (lf 3959676955) (lf 3959676955)) (node (lf 97926681079912863791333380) (lf 1080977168588996686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 1153022669609173012) (lf 16040911015) (lf 16040911015)) (lf 3309861)) (node (node (lf 101716705222821) (lf 9150503889449974857772) (lf 101716705222821) (lf 101716705222821)) (node (lf 12249124504285601153036) (lf 116010289250342) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057627309) (lf 855780697632653354) (lf 132507057627309) (lf 132507057627309)) (lf 3506545))) (node (node (node (lf 11074084997) (lf 113262784528448) (lf 11074084997) (lf 11074084997)) (node (lf 3422855189) (lf 9371873831031705026614) (lf 3422855189) (lf 3422855189)) (node (lf 2023641) (lf 1044931879700856840) (lf 2023641) (lf 2023641)) (node (lf 134706416615636) (lf 1153052359644790852) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 113259295359110) (lf 109955994992670) (lf 113259295359110) (lf 113259295359110)) (node (lf 1126004372998013082) (lf 1080980466318344256) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 193520556818524) (lf 1153055654421626892) (lf 193520556818524) (lf 193520556818524)) (lf 141304358985975)) (node (node (lf 10551960982613777399822) (lf 837761896110571560) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13893181639) (lf 1117024657305698416) (lf 13893181639) (lf 13893181639)) (node (lf 132506789404841) (lf 828759099465728036) (lf 132506789404841) (lf 132506789404841)) (lf 3440961)) (node (node (lf 90068884532266470469812234) (lf 954863182198259758) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130305886822541) (lf 116010826203192) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192090831) (lf 1062963872678117418) (lf 132507192090831) (lf 132507192090831)) (lf 3408255))) (node (node (node (lf 10134610055) (lf 1117002671837872200) (lf 10134610055) (lf 10134610055)) (node (lf 93696104730989123407757334) (lf 102261024358458) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967257) (lf 1062963870396416008) (lf 8120967257) (lf 8120967257)) (lf 16577781943)) (node (node (lf 14295408787) (lf 102262903357470) (lf 14295408787) (lf 14295408787)) (node (lf 35738356244511) (lf 9150503904843137646664) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990851) (lf 936849887092736014) (lf 1990851) (lf 1990851)) (lf 17249059064)) (node (node (lf 8412490009117514285188) (lf 954855486422417448) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455614601) (lf 950367282910494732) (lf 114912455614601) (lf 114912455614601)) (node (lf 8855486620552901755048) (lf 1153022670682914852) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3539279)) (node (node (lf 3020201997) (lf 131948912050222) (lf 3020201997) (lf 3020201997)) (node (lf 131405666967751) (lf 950367285863284792) (lf 131405666967751) (lf 131405666967751)) (node (lf 202317723697256) (lf 140750240481342) (lf 202317723697256) (lf 202317723697256)) (lf 131954482479134))) (node (node (node (lf 900812293645844612) (lf 1144030864524427348) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9076653869361651826838) (lf 954865382027067450) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 8707601870102859120652) (lf 1810643) (lf 1810643)) (lf 141303956283609)) (node (node (lf 12416376981) (lf 112156629106718) (lf 12416376981) (lf 12416376981)) (node (lf 69823216672799) (lf 927853681746493516) (lf 69823216672799) (lf 69823216672799)) (node (lf 15906676933) (lf 6789140490831622602772) (lf 15906676933) (lf 15906676933)) (lf 3326221)) (node (node (lf 31338833174565) (lf 819749698503360556) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 950349691261059092) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 1153055656032239652) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539297)) (node (node (lf 1062946280693907596) (lf 1080980466318344238) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912791199944) (lf 17181597904) (lf 114912791199944) (lf 114912791199944)) (node (lf 132507057660081) (lf 936849889508655154) (lf 132507057660081) (lf 132507057660081)) (lf 107213927448620)))) (node (node (node (node (lf 7158066364012550996100) (lf 102265520652346) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837769598262853778) (lf 100062001102902) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 729171) (lf 7010501413119470108680) (lf 729171) (lf 729171)) (node (lf 68727329415253) (lf 936856487383826494) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13758472331) (lf 954855485616750622) (lf 13758472331) (lf 13758472331)) (node (lf 4228341803) (lf 112156629106752) (lf 4228341803) (lf 4228341803)) (node (lf 8389369933) (lf 8707718963693170966540) (lf 8389369933) (lf 8389369933)) (lf 17114816699)) (node (node (lf 12550627475) (lf 92363272077352) (lf 12550627475) (lf 12550627475)) (node (lf 112713432342661) (lf 1144027563506499662) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 140751448211476) (lf 1908841) (lf 1908841)) (lf 3162411)) (node (node (lf 128105521160357) (lf 927836089560449068) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724082829) (lf 122607359049770) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994218401956012) (lf 1062946280492073002) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3408249))) (node (node (node (lf 13221601413) (lf 13087014976) (lf 13221601413) (lf 13221601413)) (node (lf 466965) (lf 1080963973644025910) (lf 466965) (lf 466965)) (node (lf 1728663) (lf 936846588155150344) (lf 1728663) (lf 1728663)) (node (lf 8523817079) (lf 140753059315816) (lf 8523817079) (lf 8523817079))) (node (node (lf 113259295359110) (lf 139646432821278) (lf 113259295359110) (lf 113259295359110)) (node (lf 4362559533) (lf 131948912312384) (lf 4362559533) (lf 4362559533)) (node (lf 1892581) (lf 792724803412082702) (lf 1892581) (lf 1892581)) (lf 141304358953151)) (node (node (lf 319523) (lf 954855485616947240) (lf 319523) (lf 319523)) (node (lf 13893165191) (lf 116010289004552) (lf 13893165191) (lf 13893165191)) (node (lf 136905372803301) (lf 1062946280089419812) (lf 136905372803301) (lf 136905372803301)) (lf 3547567)) (node (node (lf 837764100167843978) (lf 102258876825646) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707800064226900869260) (lf 14966980784) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773485263) (lf 1153055656434892842) (lf 140203773485263) (lf 140203773485263)) (lf 107213658325022))) (node (node (node (lf 13356032135) (lf 112163273048140) (lf 13356032135) (lf 13356032135)) (node (lf 105015777091735) (lf 1144016568389730362) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777877) (lf 1153051256106614792) (lf 1777877) (lf 1777877)) (lf 66528306077753)) (node (node (lf 14295408773) (lf 113254932676638) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956087) (lf 927851482723237960) (lf 69823350956087) (lf 69823350956087)) (node (lf 7852597349) (lf 936856484162600974) (lf 7852597349) (lf 7852597349)) (lf 3162371)) (node (node (lf 30239724216359) (lf 92367299018792) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455598217) (lf 1098994316951322636) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 1153025969217847332) (lf 7449976939) (lf 7449976939)) (lf 3490133)) (node (node (lf 97318390292645) (lf 109957605818414) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813078204559) (lf 140752455139384) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192107185) (lf 140750643134532) (lf 132507192107185) (lf 132507192107185)) (lf 139651063988254))) (node (node (node (lf 9597722763) (lf 10939760736) (lf 9597722763) (lf 9597722763)) (node (lf 3825655849) (lf 1080966172667281466) (lf 3825655849) (lf 3825655849)) (node (lf 1827019) (lf 792727002301153292) (lf 1827019) (lf 1827019)) (lf 141303956185305)) (node (node (lf 1220745) (lf 1144026463994478622) (lf 1220745) (lf 1220745)) (node (lf 17047216314) (lf 112158508318796) (lf 17047216314) (lf 17047216314)) (node (lf 15369543845) (lf 1153011674492731412) (lf 15369543845) (lf 15369543845)) (lf 3490065)) (node (node (lf 57728185999399) (lf 900814488306450476) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758980235) (lf 140751649538068) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930605) (lf 1044931881714122790) (lf 68727060930605) (lf 68727060930605)) (lf 3178857)) (node (node (lf 61026049810471) (lf 136347495694382) (lf 61026049810471) (lf 61026049810471)) (node (lf 696403) (lf 1099008065611399276) (lf 696403) (lf 696403)) (node (lf 141303419117745) (lf 1153025970157371442) (lf 141303419117745) (lf 141303419117745)) (lf 13087014958))))))
set_option maxRecDepth 524288 in
private def p31266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cba7bec57d1ca53dee325864709b5246e3da891a9ef31cd439d87b50eea1c143b9813508d612d27bbc5bd07c93d667ac87049eeb1a7434d84da9ee7101434d861a8837100420d4f718666113220dc4a108353dbe200841a882f0c6c20b4f658802128c7b24f6d89da16727b5c37707853da620084169ecf1dd43b94f6581ba106a7b1c33b08993ce629f8f389ec316942ea4f5f884a12d27aec5b50b72136a7adc5ad0d613cfe2558f3e9eb31ed43b5491b8956246a79fc4b50ed61ed448dc7050f663cfa48cc9190596246a7abc7730eea1cea7aac4610a961a3a7a9c6951cc63d2c7a8c76b1e9f1ed43d94f4d8ed6398a7a5c4ab0c8a0bdc3574f4981b6035400f4f47866e0dca3d6c7af0f593d1625682d7022e04d27a1c3ff089e10447a0ce831cc53cfe09a842d0d5d3cf63ad87af0e0d3cee28586c89e731924258853309b61a742da86c89e6f02bc063470d8eea1c3279ac063018d3cce3b987750f4d3cc638287b50e693cbe077865504e53cb619a834a829b00c40a64f2b88b6128c20c4f2989420c6c20c451b8106168a28cc51b0a321132793c5710b893bfe34f86550d953a2e0a28e8b04ca113428d8efe9d1705140b682990c963a2a792c4ed0aa93b762888edc811b02342484f238a1606b2790c46108993a8e7518c431e3f0c6411e8c209e3b159c1dc4f1b8ad6070278cc4d10b393c5e2f884ed0a2206542aa4f1588ca19243464f138292099c288819502d91e360a4878c9e2315940fc4f0f8a2206547624f0d81160f7c785c0b51e13015c2264f078a1617120fec07d03fa06d2782c5e904253c0e0a4826702d93c0623085510d193bfe02f816e9dfb02240e14ea382020c647514efb8b9a3be60d282129def052430982229deb1c6c38843b9874a0ee42484ef386720dca614c17b1851162e2b0858a9de3143426d4eef83c20712776c33b003d3bae03d809a9dd3052400782229dcf17342cd4ee58b9a1552771c45b08993b862e682129d17146c226469180863a2a344c689086e1a4276fc5650b39047e090811f003d3b7602c81729d8f13442e246df8dbe000a2f0c50b0bc23b1a76dc4f90b393b662b9849086630c2c1db83309cb7050c72d4ed787660e842484ed589160f020acc14309e60562769c4f91da3050c0ac4ecf8a2205c42aa805d00be19fc338844c9d9b016c2264ecb86160cc2764c05f08993b1e36085c49d8b01640b74ec389fa05560a181548f1b032c75b46e98dd21e3238dc7a90e353b060a1804509fe056275fc59b1d7b159c2b484909d7303cc13b4ead802a06e41124319863230d20adc14309fa184c0ad800904453aae30986308e4319d4318471d8e3a1eac39043c58316050c7558157097e13041e24eab800a001c0b784c903853aa62b581c298b3047415a4c518286056a61fc30b008a13fc1964c198616011427f832e8ef3050c27981548e3f1ea438f43198632050c75643c582de00340e143bf878a11e41df4319828607b40f581df18ae30346178eb90632314418584ff02b2065c0cd8c430ef2306461f8c59065e1e243c54c59882a3aaa3c5c30b0f160cc261fc0cb045230fa3c5c01f094a0dfc1e0478986761e1e23183728ef308fc62147419d0a04c237ac09b0f161da437a46e588b61b86251841a8c1b1bcc3cd8740863307ac606802d03da315c1c784e50612077c6178eb900f615840a081c9028618340ac84c309fa3164353858b0f0e1e2437086e50e3e1d040db831905360a842058c3f1d523062306c1eb181a00b40f68c57071e077c617807b0392050c0ba818b033630a462a85070c1a1b84753460d98ae3034272830900f615840a0871b0e3e1de402781b7097a304c14d82a10c1a30fc1128ebb801e005405a4eb980f615840a081c90286002401080450082314460c830909ca0e3c04d86f10de61b84372871f0e8206dc18c829b0542102c61f8c591d6f184c1124eb580f6075404d41538286054a759c143008a13fc0ab4eb18f121c563cd87149d5f15d404781c49d5b3ab460c823f1886065c0aa84fd049a3162756c04102a6056c0cb84fd18863aae1208c589d53032c1124ea78de2026a3bdc6e50ef612f22d1c5710385167e2cf84c10b45013e0a0804f03fa0582752c6f9017b1ed438240bb8176003405e4ea39842092460c4ea18292046408e82249d3f154c0cd84ed03f13a7608d8e9b811e124274cc0890ad6071a74bc3070f421e8c39b47478f2a1d1a2adc013000a13ec19745598ab612fc2ac4e958bfe084a73dc4af1cf53a4e1b0835308993a462b885c69d1f15cc0e14e8d85720dd635186a109b50dbe1ba843506dd3a2e185841509f60cc2744c14309fe056a2b7c6bf0db515b62b7856d09213a1e231810e9d0b046408d801e9d071db4740c7af0eb539fe1bc83928eab12c422686b709211bae3758754884f10b421386ae9cfb12bc19b837b07de0f9a73dc33707d539e634f86cc9cef0dec1dd4e758d3e18641124e73984a30cc0bf8c368b9715c40e345c98b9613242e44e718caa0bfa737c6af1cdb1c343ba87bc9cd7195c26d42b3837e070c08e85730aea1242158c2b3091e0ac2734c4ef0aa5086610c82549ccf01d41b84e6585ba3982731c4a7089e125425a4e6181d204d272fc4970725020604080850921397626a84c11cb701040ad4e598196088a72bc13d0299) (ReplayFast.packedGroup 6 0x12aa81bc311077d40d62b683e1070940ce13d8276a0630cdc1f3502f8626403a816c63b0c9240b2813c333066e409a816cf8f131d406630e9018a0570dfc1de5029866a0f2a813cffd1305409601c832aa04718842928f82a0430ef41df837d0b3a151c80fc4f50d1940761088c34a03713d42ce50198622103280bc37d092103c607980f0a02b1ef4809c70d0271404605e876b0969403e24a86211d07398c741840c9fef12547fb500d879e3e4c358500b881e3a043b684b48dd71bac3cb50098c7e401e34a84aaa00b15f42e95003822204744bd88a905d204d2800c51f0d193ffe27d832c9f4b3e94206463986f60f92319c639098618ca7fec37907953fee23783ca9ff3138c72b4ff7896a1db47408eee9feb12543108ff3896a3a0c2084ff18a2e05ca7f7c56d0b8d3fb633c8f6e9d73059475c4f799ef21982381c6df0e053a260228e889fd73ccc25c4f7988520d2279cc4a308020b14332897b0c7610a431f811d131e12c479c4f5f817a3d0e3b584b89e731a7c17d84910da20ddc2d285bd0792260a78dc37907913bbe31284109d5b010c196439d873a124274fc64d0d191ed62be859f0722359c236824b0d511ebe19b836a8f570f9c4c147a9866610a419a86ad130616941f54035806a00e420c47a380aa11323d0c3251ed103c6078801e8f17010c3c5479b9d3e15623b1c4a90ec51e562538f788f0b129c7af42b3828e0aca3bec6d31e711dd624a8f428e7f0fcc39f414d89d605323b4c1471e351d9e0a38eee83fb04fc0fe46af802e3ab209bc4ad026d12e625384b882c304fc0b041b5828206d20dbc141036d0c5e1848316879712a41e5441187fe1042206c3ff081912de25384b6895712ac357413b895a04ea099c4ad026504e625681388d6312ac35846ad89561ab235ac4ab0d690f4625483d0879f12a41e743c989520f221e6c4a907991bfe3ba86fe80071e6c00147138f561c4a37ec7950df91d963d187a08dc71ebc37147498f5e1d22239c7b508e51c9e3da87268e671ccc3c247438e661d0a377c7690ddd1b7e3d486de897b1df425e44738eca11ca371c76708e5000e371800282c704fc0b144b3894e12ca390c4ef0e413fa60748135895a04d27f3c2a5038213440df801504491ace25586b29ccb12b47324f3b89623cea7eac4651fa93cae2008f2a9dbb051476e4efd828e3bf2762c1451d89146e0a3851a9d33051c74c4eb782923ada7f2c5171d213a3e0a38e8e9cf312c473c4e75829239d22e5c1470b950ca61858328865f0c2c197461b880a186a067c407019d055e0a1815682e305140b84173828a05ca0dfc147037d05be0a2816e82db05140b6416b828a05aa20ec401083910662008418870b0c3c1c2432b86160caa196c30b06590f9e25783e686870c341a141c7828e071a0e0c147038107160a381c48387051c0e143e9895e0fa21f2c4af07c90fae25783ea87db12bc1f646d189621b42364c4b10d911b3625886cc98430c64610422582920892113c149044d088e0a48222843f052410f42218292088272cc1491cb11b2e25886ca8d9f12c43674f738c9e3dca787c1451e1d3abe0a38eae878b077c1e24fbb80720ef2767c007016d105e4c689891bce18a44c284171302167c2be8de29b0715e41888093071e3eec4c04bd997b2384c767840b1b06382c0bc8eb31aa13f8e189834a9fbb15f47214763826611bc1e5475b86f20e42217c76d0f5e1d6c3b587b50ec60ffc206842f0c3a19147ee86869fc30dec1e04f9d9f3a199279dc6531e753f7e257833708990d661ac844c9fbb1b4c4c74fdb862626027ecc0ef021d12d625384b4850f0a1c32186648e8b1e8c3a247b38f6a12ac3d986ae9e7f3cfc7ebc425084639ba7eac64d1fa70a543474fd1880e11324b4c5af12d13dae2bc8f6a9f83024c1cb440f87fe103a382cfc10e093ea62568fa88e531c2c0af80ad0f2a1ca41054fcf815e260a7e6c283060d3f2e324868a9cfb39f44c146e780061da437345a3828e168a730c4ad05ee398277fc4b11dfd3f260c48c229f8f02b44b44fc58c76190c2268f7781de25c239fc3371eed1c0639f87008e9b1ed43a64fc38a16170a7e0c7b50f213aa60a38ea89f7f3d3c3c84fbd8d0e3dcc79c4fbb87ea0efa20bc401082d3ca62008f288f271e543c94fb98872112c3454fb78c9614cc343472d84ae1cb43da8735060d39ce6bf81891ce51cae39f872a9f6b1cf41834e6f895639ba7d9cfa50cc93ec61bd84909f5f024c061477388ae1dca7c7c4a709321a547c7475f893a1a5431f83ff08a618843af4f839f061982737ce6f02693eb623d847d05693eae1ff862108213bfe17d8efe9f5304d4798cf31060d3e9e1ed80ba8ebf10443ad875f0f5e1dd43cf87b70f62198435685cf0d513e96740879e8dcb10043724fa387fe0c4c2064fa18066029a7cfc7b50e593e767a7879c9f37193c32984da9eaf3d5c18346e188021b827ccc4711e953e5e24a86251e851cf639f873c8ee7398c3b987750f4e3e5631286649f271eec3a9c7950ea53e4631186648433190c14082189f1f1abc7a884b49f1b116429286669eb712ac17c8f5a9f1710142484f898102007a7c3c64d1f0b11943454f8388520d327c0c6951e9512ce22a84b29ebf1cd439d87b50eea1c143b98f5f02691c3e39f870e9eff092c6a7472f8f46)) (q (ReplayFast.packedGroup 6 0x1924364501d843a186a80cc4350892043a801c645200d0d364c38985089e125425a876d1d020d34832898c9f5f151c26d4f6181523d841f64d838c8625c21a6c8a9130e105c4bf8989130a113c24a84b50ee21e4c3bb87010ede1d144c68d8300c6042c07c8109200624640388faf13160d344c0859f07fa0cac2be83131c5d3ebe3a2876520450d3625287ef0fe2360c4c28987089e105c4bf8989092a12d43b787450eee1c043b88793131a018c801891900d601c4742902d1f5e0fec25790190a3e0d34199901ca0330dec25784a50fde1fc4742898d0d1e1b6480c901d889a101c00f809f02614066257843b09223f1e34f90589f5f261c4c2844f094a105c4bf8989092a12d43b787450eee1c043b88793200624644c3844f131a40b424a84b50eee1c043b68e81203210341888fc71f5e4082801c529069e0d3406385d506260ccc19a80a90b4a26044c18e7d86f60fb26c1c9871312263420b897f130a113c24a84b50ede1d143b687490ed602f46c18e7d13020ff4817857d062640744c5839907223f3c060846f01c604ca73ec985130e113c20b897f1312125425a876f0e8a26346c187651cfa3f3c4c586dd0a4a1884330863f0c86263c4b88eff20b13f3e2328297021d39f62528987082e25fc4c48985089e125425a876b0e9a02f4071843f088a03bc7fb897112f63d4c801898f0d3e12441bd896993063f1c19a89689b07246410a852900ce0d3c60b8c3d186e102c36e86751875129e27f8eca885f024c05380c3010a01fc2534417930e105c21789851cfa26044c6807500c6118c24a844f021212d4454876b0eda1dbc3bb80bd0e9a1eb43b28701204e3f3c4c58621201e0c44843836b07e6260c1bc80af0796030c2158d832079421e4c689851316188448c851f210b0a343344fcf889e125425a87770e021db43d68e8100c6118c2a5902d1eaa1a34369861d131e103434a83110d520dac6c183f31f9e030a841c4b1131d39f64548e7d00c6125422784b520eb1ddc38080c6a05b1934324902d12e20bdc4c74bd98ea61dc23d5c42b0795129e05787aa885f26144c68463092a113c25388a917b2260425a876b0eda1dbc3a68e810eca4194217898b0c42403c188902706da0dc41f9851f13061984057837908520f2a813c3371f9e409a217c76d1d021dac3a684630a9610bc1f98983015e18a4813840d06220dc25ecc8a91cfa0fd42318495089e129c25a876b0eda1dbc05e874d1d021d94832842f13161884807831106da0cdc8418982885f1db474084630a962f641b9836f052a111c199831112e203a42174ff781de25c44548f3585d2045c7f44417930e26144c4841713163fdc2278495096a1ddc380876f0eca1dac3a680bd131a1b74310900f06223cd44c0859f0afa18cc7294f35915239f479a88a91cfa118c83a83ef1306420c1b8851f0cc210b42148762a10711241998e870ec609ec8295075894a41d467550738b563dc61e783cd08562f2e2378132882f261c4c4844f092a12d43b687ad1d021d24231898d20ca105c4c0859f0afa4064354846d0d2a1a5c1cb898f12f6024c2588649023a04c423b8bcb01f201d4226821506ae378a5e5c9871312113c24a84b50eda3a0423187710f26263420b89810afa2f2c80c840d06223dc41b8902b866e0fe280cc62913193dc64c4898d082e26042be859f130e113c24a84b50ee21e4c3b5874d1152118c81580a9204e0dcc5e5c51f0bad105e4c3844f092a12d43bb8701115239f479a8987115239f42278495096a1db4740898d20ca118c5e5898307de0cdc20b836d0622103a5e5c987131226342278495096a1db4740876b0e9a02f423187ef0fe23dc4314840d062240644c78649179641cc743868f01c6151429c81391eea0b44365507388c60a5433d897106e203a41998762a0333d3c3a686950b561ab421483ce9ee3261c2278495096a1db474086d920322f2e3248987131226342278495096a1dc43c9876b0e9a02f423187ef0fe22f2c8398e870a3e151429c80e31eea04e42ea82d10b4a1b425e5c64909620a5c14a80fb042a25c4074862917963dc43b14417930e22a473e84a5089e125425a876d1d0226348328463082e33ac314840d062241d61b6901506760cdc05b4417930e12542278417203319e433a8bd9a0323a1a20bd01d08c61fbc5ec8297042a105a5ecc6d90962118c83990751d0e151429c8919042a03bc076817117b205f46be421985d208627fbc44f01a23fda832c0d120c925a64b483cea1033ecc208507f807e0cb283ec6191cb141ee1e48f930d5941e610881b0a0630fcc81850778e8a0d2a83ac4610aa241ce344868d20e3192436c506f872e41b623686a8a0331184224844b06e24064346506b89160f0a834c1670cae1472833c64d0d1d41963148410a0a31a5431f9050a0c702bc3b150618d3e1b2a82fc6cb0d920b442d28139079a41763a9870a9ec7015c7b1505b87b61b4282cc2c512f5415e2d686b0a0ab1a543565053885a1992828c5ab0d59413e223868ea09b0df426d504b88e212aa824c081014d3e6605e8f4f1cc33e647304e7d815202bc73e504789b641161c085b707c9410e34a863f0d5941061578490a07f3a04206503d826611c4354502b9f8e339280ac09f20551d4638487510ec53d2e17b90151e9540ee34c90398c7e) (ReplayFast.packedGroup 6 0x439634e86d08e2b06fc87046f38e2a1bca871c1f31d3207ea870d0e10396075c63f50e198de074469650df992207446d150dd8082436e27e8c509473189451c50d980863b2a86bc469096943567a884b4a1a7126c20850d18a1e143422650cf892a1042866c3ef077942e60e58da49eff42e411a8f7ea17342e46bb47b38f6612d2865c4f903e23142864ca3b12120bdc59650c788a64316312849b2101430e189840e9f3b188c34a8f9d095543063328f33096942fe3098e58a17b07a475450bb88d611a473750b98462381285bc1bb09b542d619b83f306e53dde08e8f76a1670c8c0708f2a8f671ecc3b5509b9eb2426a858c4610a960daa857c21d0c6d42b62d685d4a157022400f43978afa0e5a76dc56b1db542a682e83cea14f020c0e150a59f321daa851c3f107d142861878490a13f019c063509d86220ef2842c2f92109426e24a84b4a13316f41f25097817a1dac25950959cda1aca849c0ad018d42462858f74a11f142c27784daa0af0bbc82b508d85e642160568138a1073dd4364507f9cc60ba408b876b017a3fa283cc575011e070a836c2ed026d40fe398872f0e1a1ee47304f3f822e0bc434c8f3ea05b00f462850278c7e19927fbc53d0a92136a7e3c56509b53f160038ea69eef1a7c15a4ea7894a027c3a046618d2a18fc35486610b9e1ab236fc6df1d4d2f2e0578bcb07993ce605780c29e3b12942484d8386fa12941de83bb024a3c723a1c7430e31263e6ef840b1a0d26362e085bf09b5262e27b832c92f71b2436585a505a225ec1e74987868611324c1c0af205125fe34b847292f71d5c387813692e30c441e147ab8f5604ca454d03f0e0d1fc62778e690f53132c318442f86fe0f0a1a6c6110c610d2634f86d0850f26343d4898b130e1264217897f08aa12d43b787450eca0a1c1a6845f0802188c6c18349088a112479c47efa0fe04c21a4c34d01ba117c2518f6f083213ec188898712fe11541a484010fde1fc4087806300e201ac1a58e85065a0ccc19a8983095e0fc41bd844d07ca124430785bd0ada144c1ba86a48f530d24143854d052e0d3422f903d131e1a544c38499085e25fc22a84b50eee1c043b787450ed63d3c06e84a308323dbc454831109f63e044b882c501de25ec7e7811d00c601c4098834b065a024c1d580c301521ea2217c287130e1264217898b08ae12d43b78765130e115c03a834d08be100406e86231b06406408784451e7303bc7e2897113030a043324287930e12641a4834d08be100448c80dd094610647b788a906221874143897f08aa12cc033876b0ede3d3c3b287451f060d2c1a7898b06660cd428f8fc7205a260c81e84af131e11347c08f76850f0d34251845f01ba3dbc30e8919130e12641a484b70ed61dbc3a68765085e262c22b828712e20a3479c442f869a117c06e8f29130222a44c38499096e1dac3a690270eee1c047a784a308320c8c1a4854b1f8e40f44c78f8112e20b14077897b021e0474031835f085e04c27e3c8a90946117c06e8f6f080203ec14a866f12e211347c090829b0709ec1488d830cc9262619b83e48f6b149c8424349869a03741a4441b8942106c20c861d06223de21a4c9871312263424c834d08be128c20c8f6f062218741a4898b08ae1ed44c08f2912fe12cc292876f1a0b1d943a28f788f6b126425a876d0e921eb41c8c57d20da0e421a4c34d08be128c7b7862b083213ec18887b5130e26244c684990fde1fc445484b70ed61dbc3b880bd0e8a1e4c7e382971a0a25fc22a902d0d1e147c29d8349069e136c199842b066a018c4c18fcf07023d840778ff7027225c44bd82d105ee0dd4365898e9a0b0a5c2a88d049f8f3acc10a8d070492350a3dac34d01ba1ed24b4cf67096d1ed636c898d1f8e1b744c4834d08be128c20c83111ede19e433a8d0512fe261c22a898d093212cc3b7874520f2246484586d91312261c24c897f09661db43d687490ed61d341888969130230fc1fe87b492d322a41a684a3096210043f787f1064e25a47428fb0a11701ac0768fce92d326244b4897ea0f314a4033834e9a0b0d3422f84a31ede106427d898d13123ca419189810b3e31442be8d0500ea41e2682c2151a7e34141218dcca113191c30d5065807e0caa82cc48d0781408e01f84fb065d3fd605781368cbb11942a682970d1d0d364c3834d0cba26327edc495089e0c4c8054e778a9a0a5c3444985865e13dc1e0465d930a398c3b68e81130a12542279064882f0fc473b434d930e2614227841712fe398c3b78765069a26347ed898b0c42408c7fa90590c660b144bd823f0cca387436b869f0c76190c32e89711c3a384c17d85e70da1421e17d86d0a0b31dbc3b2823f0cd13e0e033852b1f05408e13d86690cca14ac3218919052225c27edc987082e25fc1a6898520463f6a81ec6d30c921a3a811c54d2046119473187770e021db47408495089e1fbc3f888a9205a1a34347861d0da610344c783131ea626044b884a501de3f3c031806b00e240f43a04fdb930e261420b897f1cc61ddc380876d1d0212542278629081a3f6c252897f1232019c162897b023a04c481ec0930191408e2328e630eda3a043b5874d017a12542278297021203ec14a891912e2019c31488a9081a40b40748f530626263c4c084b10da6316c5a283f1089a260c1999062a043))) (q (q (ReplayFast.packedGroup 6 0x36e41508e009f2b114c7ca46638cc6108c3344fa58d663e4c854497f9f4a19a23e3c11712fd1f163e287c7003d485e3ed87dd003d3ece22c849b062618947d950f3898243ca8d5c6550c9e088a873c49f0626439a861c49b2185232e16982d91195464e0a29192a2c3076c8b0502f88aa40ba81ac47920693d2e0748f4a85d70b7c17551a385f2468a8c8d1ab2321459e0c29166a11b03a4846500f889e403a904c4b12411475627d91d4a25f142c897515780ba455a638c03718e1405604481be8e7f129480a414d89621cfa09ec13d029948560f18768a017113c24a900aa4271a6416c9038a20f0fac1f4833f220d484625987710f26175a329c6530c9e3dd47ae86cc9dc71004771520f866a0f22906c491206b022c81a520b80aa0d541a151fb8616135c26284a323f540a61bc9028a413100c18684651ae319242264d539ae209041258d529c3310dc13a4d719c3208f46b852078c4a188c43a520588ba4462901c6211ca548063db87ad0d5144f6251913ca3ff02bc67451fd8616135c262845f23f718c47b451f980ea44c28fbc2471a2a08ac67e51f58b8a0fb20abc19902ad44ae895887aa2630c2c186846306e134ce8988d32a3e70bc48f8c4ab23df10b409a51ed8296076464242a9855212428f5c4b108060c348eec65523b93fd61788ff4a3d3119c1e6513d88be44f284cc30f061a4262640cc81186e34f40bc8d7ea1630c2c18690b0a3cf066c8e04d4b822e352a8f2c45d23c7128c20c51e188ba10628efc46508060c3432691dd81de11326a5cd4b0269476e433885d062621e23b3c0830ecd47663699020a3af45542cd85670d911ebe1f987aea3ab10541974faf8a763eba8e9c57f0ba52e165c281cb173d47465c281d9178d473e4a4889905ee24b2198c03f09ee0cc25d9c1cb1765473603180c89d9f001476751cb9006201426d51c5815e27ba8dac1bf0382001c8e24b5d8162240a5a4d1b5169207645ae4c03980607645c951c98292051c15c50bd810642f28e3c61b09b53cfe24b8f3ea38b13040ab51c3810606fa8e0c4f3237f00f40ab51bd8a2205b25a8cb5103ae2e128ddc4f3034246e601b8156a36b075c8da51b1a3622f928dbc6ef0e2d46d60ee8b8ea367110c25884330dae1b642fd868ca3630c145ef4bc3970a2d040c38bc2a35f12c4410885105e21f328c6d18d11d546b61788a0ca357461c8d582f905de23328d5c4b111d60bb452f51a98b5627c28d0c5b1162d461e8c391a0a34f0be452f51a5815e27422c4c55f0b11468e17282f71365468625891a113960b9445951a189620b5c16c88bea32714448c9519f80a605ba8cec51102dd45d68ce9174914f467c45382f31265467e17c82f5112d4676257919b816202b444e519985ca0b7c16c88c0a32f12c4180519588aa445a8c9c16f0026136a175c2f705d623328c8c4b1137e22d417889dca31f0bfc139517f809a45fa8c6c2e914bd462e26081c6a31312c417f518789620b8c17082d511b146160268162a30712bc05d45c9895e12c42e451818a0a14ba49cc2e5127145fe2848160a2fb17348aa517b8b22136a8bcc0890b953ce60318f38a2ef3d6409c5175895e45ce44a80af124145c625784b122df17342e4516d8112016405f516b85da045c8ae516988ca1a3a8b3c187186545960138e56a2c715ac0f18efca2c3139c8af8eb10b1143ee28284e321f6457e0158e569a13457c68482491a89457e119823119ed45760578f5f026d456e2d886b0a2b316bc1e6515788961b24365851704de05ca8aac5650b35454e1fe83e4a2a3347c6b682431c2916ee2dd833d07c9453e250837b07e2164c19283baa29b0d942788039065d452e27684f50d0d452622a9112a28f115425c50578d32415a8a2c4a5014a04c28a1c4590a4a34123ddc7bb0f7a1d4c7b383c9084212d28a0c1c1038e020c0fd513f807213c41b2832ca27b037420c513b838e07ca88ac457222a12e289cc7930ee1445688a8770a26f0d142a94c819902061c0bd8c249903320460d51359a86075c6495133a26634d40eb8c86a26707440e58c78a26307440e58c749a67320c0eb8d30990b32140e881d71a65321664281cb18ed44be2ec8f24a25b021c05a512b90fa1494429509b8022004c7cd4d399a7207646ea4daf854236ba6d4c7010eed352e227909a9a5f00f40a94c958ae20702640c1811a4931c60cc8152839f320463881cf039a3252638cd4b03aa31c2640cda91a5e076c640512989f2396a123d129225635341238cf4a25709141218d0ea25337e4684824f1a89055627c8154a24f115c25a5125879a448e23384b4a2431b3436786531ee9447e24b84b4a23b01040228418a23713042e3511989463da288bd0a5096944563c985d2a227126425a511186220d3a887c4f50c61443631884fb0831442e2a78372a2130fec79483f8a20f0e0c00f4f2988b63ca2882c5690709440e067801ea20300ec01f8418a0fb0adc83e82b0a1ff3e6c36750cb807a432a87ec4c3044143ee29790f98e661c623d9c6990f6543de24583baa1eb10e42248370a1e7134431a50f18c521dd27f9c4951fe543be32282548e871d0c18b50ed87b60fe2854c3790799086610c90a91e69342e1188d0aa1d718cc69150e9962216bc4fd50e78c423ece7d9840c843303a410c50a98e1a1cc209dd0a90275) (ReplayFast.packedGroup 6 0x27542f385bd015a02ec674475f9d162ad4229865b0c661d7456184ad158a1b5c3af8941051a4b64933475f8c464c94068875f059e2afc143820d1be93a2e3ae846301de444452b8ac30cb6100489e80dd1eca13ec992834d0c622504309860f051a3f7c555907b158a12c417d8f2f1d1609e283dc379023a18fc34a9339084241ec2d889d4a673499c16882b4a2230b1456150e78946117c91787a5806a043a3aeca9108b22b0c1c386230f4a25043ae8a1f0c860a0416290e714ae2ad408e8c3f8946117c06e922f220204c23d2c459051a019c29592570cd22ad43a3c7a5227a1d1c888475d9586188c548849f070e196c14882c514ae4ccc55a863306261d742928abf059e0a1c1068c3f1c7238c499bc6d70bce4cd632a82fb06914cce251845f01ba48bc01a932aa6631e747cf932f84660952996c4f706513ece32182851f651d7622c875ca65703bc148810ea653146c15b532785fa1b2a992c0ef00ea0a4474353238c4618945914f31822e0b5c79881369f8307d40f985791f814c867369038a63f0b940568307247e1cd27bcc13920ba0f2a3aec40d0eba3a043a3879f1ef14c7629386629d2f3a5c332531b8aea0e1298cc37509214c5e14280e924854c563b2931385161992988c5a506914c3e05780c493070de44c1425b84b61132986c46b24a7494c37d4eed861a3bb2985c2e1060d4c2604c80c8a0df1d243d6906e8e971c043a553078df2031a982c2f313b94c0e5139301a11a277297fc09919654bf627b84ed06d54bee1898a7aa5f3490c4e452f78dfa031a97ac2e505c2272a979c09d01e14bc675280c4a5df195436452ed8dc61c1a975c2ed13b94ba62d789bea5cf1a5434b8a5e9d373a6c15952e58c860a1433252d185ae4b42971d24313714b3e23d92ce8e5b290c500895f0c86057c39652e1891a04c296fc2e105ba26e296ec2cb16694b6e1a0851ca5b30be44ea52d78a4a175296ac5cb25564b4e08d8490a5a30b7450852cf891e04c2966d2cd05c20b5c4e252cd94ae0bb44ea52cb807a49a23d4c4bf0f514b2624283eca58f188c3128b24a58b05cc19e851707d94a5625f9294a587131c2678552a58313142668552a57f0c3c1c18f489dbb06a476e81b0a3eb133418684d3061e47d2931c3ed0bce0f9a522c07f25710e661cc926314894af60778276a57707ac63852b980a202d2253c045094d30fe1958329187e00e427881b0a56f13042648554a56b16042eb5279819608923f7c4a3083a1b9493c87eea5670d3424852b18c1e18c425f865882d705ac0b6805d0a314abe1af80350659049e0938490a55b160404c8c8ea557023c0e352a98286051c0f952a7846235521ccc2f905ee26e21cac39508ce0e62952d0cb0261396e27f8e5aa547114c7d552a1823a1a7c15b529f815a031294ec4f70ad2166a94dc4fd03ca0d3415c52999eee11cc0a4801ea52f15ac2cd52958992166a949c56b038d4a463538e4aa51f1844352528d867601bc1b8528b898213443185289815e0f2a943d277221d480634a9200a50b07b42cf528384923552940c1e124d949fe01f8eca84d309ac134844ca4034804804527d83de167a93dc433092149e627a84f7083949de26184d10b351f1e25687c695c7114c22c8ae2a4eb0de42d887bb0d6549ce2d880b1215149c619d8372a4df13e4628526d8106029a935c1b9056d49a627e8ed0a4cf18fc7ce5265817a4232931c2f31405498619f83eca4bf128c248493794c614ac49b525d895e0cdc771525b8946443688686e0a4af14ac24d831312fd49561bb8379029a28ca4c0c64308ae2602929c749072540ee1248d6c9287115c24b8942a057163c26d4d05892216d42de838492f70bc481d49438c4a3a0a1c4c389159121061b8902b06dd0e2655f8457092e23941c3865b0dba495c92a8a2101de0e245498e83096a2adc3b7913d0946117c06e922f062200d4682810f0a560a444a1438987122b2c31f845724a63e3a1c4c46301de210c42084b10caa3bfc52c81170712100489e8f651dc63f7c27d833306722ab47ba80af12f50e2677f8a5907122ada92ad25524af188492b845f156d49663b2924ca4af18743108f65156d49563218abf08ae125c14090c0a4a70be44eb525183660ada927c4f721b1493632189809d070c4c741524b89fa18c2924c4f5248f4554872859a88e712c434f8e9b056d0e2624f8457096a0ffc80786210eda1eb43b584ad093e045c34b847307121aa28ccc3771cbd3e3622f8f64942b02b409b48cb88e204da39cc2dd05ae2852290d19911962362102c0ad05c2490c1838425085a03a407387350e6e1ce405e87270eca1bf409b86671f1a031406381150a4e148404c809700d21bb438d871f230a082c10285a7036d1bae2d792470dd6174a7b1c3831ec602d2923c5af2151491600280070169490e05682e11e6204e2920c11705ae3ea2070c0d901c2007a91fc0bd1e9e04dc2389038a47b0e3c6ec523b8a6e150c7ba52399a7e072c6cf52378c8618fc51352358c46189455d523388e61e42918c30d080611324bfc45312fd48be89e845f1ffe3d92916ce0d1c360e3c64d4c699922102c634522b81d6033a914c0ed00c1489e08d8383012148960a4814504e9488e21e84052443089413a521f86760182465c2d7119548762788ecaa43701440198076a433)) (q (ReplayFast.packedGroup 6 0x453e8a79318a5e30fc41bd85bb095e0cdc8228f8b0b260c7420b4f8b89b60dd47c552e386f202bc3d551258e1602f43a9876b224941b6056906ca5bf12942068411062203446c4d2e10779315662a8d6502f23622735c0ef08be0c9422686511cd54b7629292109f1310fc0768f88a5b316c44eb52d1867a1132966c61d249949d624b9274a5373e5c50e4e8b9d162872329c6530d954a6627b8ecaa4cf0e2455051c9823a4722843c655210d49661e192578086475292ac16500c131de39d8f67228d1e9e3ce8c770f4d48063b5914692730b5c49c4fff88323ffc7b7494f839e253a8d6d20b0899431e0208152a18b03a416e813898ef3d3c7b38c76a18305240a2827893630b744d8473985ca1ce24bfd1390ba91cc6145845705ba25fc11a8730a16b149c2ea50b38292051c1585081808249a283dc31d1f6941de3119258a0cb01640b8505389ee13d47b450498c4649323abc7570e1e04ca7faca9905f227327f4c5bd0da13eee05990a89f6b195417d8f5d06913ea6264859c9f3f0b3c14349df851a277a7cac2c514193de67cd844c9ecb12942468fbb1d093cc626a859c9e13016c7844f2f8bf61b72745c2f313a50e4624f83909cf7299c97d8a6c98ef435c81c4c6b851e0a144984985930a0ef25eac3ab20c92f2e16e80e91f5129de05689ba94c702bc4f84a3fa5e204da51cc4c5003d26c617089b09467045c7fa49fb8b4a4cd21c2c2e113f5020604083849423016405a49fd88ae444a4fac49d2545277e2958662938b0c6c89e49b9887612424b5d0770edd1cc632180e904aa1cc47b3870d12d525fe972879d0f4e02f47b3896b9cca256e23584b4929718cc245847b069a0c944a549578b2e02941e0494b89ea0eea49bc45721811ffe77f93370db91ff617082dd13751e7e21290528ec30f5c226474785c2282a39bc11705ae4572396c5bd266919a6146931c8ccf0bdc8d64453851a252215dc3130575095e3808760840b0a0451241cfa09208140e7838708a6190c14282dd01d2490c12b86670cd21164332879d13fa02f47f48111187d19a615e8a628ccf0e1c08e8c3f13e9095e16e828504ad114e22981cf05161cda229c1cf0516114c10281cf070e199c3968453040a073c15e8a6306260aec9668fb50ec1199e10281cf02ea0af4531893708b2495c03386690e8e29da229c1cf05163a2c17d8655040a073c1c384530cce1cb6396933315c61e7c4fa472d9296249422c879e8ccf3a2c33384091d16195417d84531dfe0a444ad46678812195417d83491dfe196c36e86330bd2373a229ce8b0692047410281cf070e25ac1708453187e25fa229d25713bd08160e7828b04090aee229849b08190816102895684af03a43218453093642049988664840b0aec0e782050c3a3e3412b80e9248618944fa42578c3a3e3451c42059d161a7c08e8205057612c40e7872d25be199c39b80e9248624944fa8075080242cc25180dd092203a492187ff0ffa0c1c74b8735084202f47cf8c6b0272095c12a89ef0152057410b8337070648a4915801e8e6f199c96f8f6525c51cb615d81cf08a64b7c74b8667885a190c97142058576073c10292d1060e1cd405e8667015a42347988a108ccf26e479a89c4840b073c15d84631d160a6c39680ad05c2490c1028307084a10ac21680e9147e1cd439b92550e9a1d941e586671466147c2de814d07060fcc85a92b91cf51cb60e7817505764b7c4dc80e905961cb24fec2bd14ed0aee15d89578dca073a3cfc2e11ef2490a372c2bd05962a0a15dce8b0caa03bc23184b1039e0e1c32d811d0d3e0bec1a4828b0f3e100489e84a301ba1b947ef84910ada0c841c2808f0c62184c15d479fa6463a2c17d86550692047423191eb039e1e7c4bf8957264a0a4475c80db01aa04ac4fa929905c22f524bfc96b05c227d24b5c30712fe1cdc212842112d525fe1838e970e6e10b4214896b8eca490c63586630a4e27f23cfc4531d160bec77f869f023a195423191eb01de073c32d879f244a3cbc10d897f12b64c9475c80d101b604a40958f49218a0adc94c842d03722d54921809912d525fe1a481751e0a18cc6e7479f8936114c74582fb0caa0d242d28eff039e0a444ad8c77062210344bf87590ec23a0429380bd0e9a1cf43cf83071f2a0b842168bcb13f9256e74583490536073c4ad82e11249256e32d907b12b60814492507b8bce18cc7124c77839e41ec1708c7693fb27f42de89eea0f7073c22983071d2e1cdc21684290eca490c1658c6b0f6a198c28f907b0bce27f283dc46306d60cdc58950498c3a3e349914f9d992630f40608cd09ef310b474b4f65884a3a5a745c1cf25ba073c145931f18ef0b2c5004c6b815e0de47bc475f83ca49b23aec0ad05f248fa0e7c75f143e03a4321875d158620fc41e865b05020b1452b8e8b039e2ad47ca90c70f3a3e7c4ea82f3265d073e34f84b1023a118c200913d094603747b290b309f64a2c3188f9b0c2648ac0e78131013a3bb400f80ed1dc5073e1c3828718a241242d08e9b013216140e78c6b046e31da745c75f143e2b0c1628a57023a0a0431180e90c861d74231849f0cb62b1436b82f71f023e7490087b908a616143978ab5050e095425180dd1eca085c119823102624a6c67f475f9586196c311911114ae3a2c319875f0caa3bfc17d86dd0692) (ReplayFast.packedGroup 6 0x40e4332847104f604d4087842b00c60d2a3a8c4570c7e0b947c78f8d0c3a27143a8885905ca18fc2528f4f247e484c35980af14ce169456f811d26894456068935884f3115c13c84b89d7344f418d8a968a2b14542e349498862101c794801e87ff0f0c1df837b07f509e675c83ff0ede1d943b68e810ed61d3405e8205094a115c32d934d129209e4319923520f612549a890cf06224b7c8c780d102621b742f99338a0f7445455d42798caa12c407784a50cb610047c6845f227a03748fe8325064e18743d4925b089a0d3426c861320f60444742805f04f209d283dc3330caa12c4077849124560ddc1bf837b003e41ec905805f022e406413cc27904f60b443cf813492933ae41ff876f0eca1db4740876b1e9e081422b865b0dae2524319923525464d44867918f847e277e3318e1d068e042463149498cb63e3422f80dd0c3a496c4ef86510c26463c49a897b1291463e0778291231d4d3605282871d724d349afc2c314b9483e26284d70c693ca6035932a9d7304741ff820501de1dbc3b2876b0e9a1db4252865b26be195477f82fb0ffe1a7c36e8349218216942de85db26520efc1e0830b06ee0dfc9078ab11e52188c4ef8aa9127a037419382911d7219a400f535f823a1dbc3b2876d1d021dac252935f26c204c4966d23508ae034486792cd15794d962528130a6c3047425280dd02614d7e32d86d708ae04a49af8633246a348c9b08ad1047e409a9afc11d1fd51a5e34b8a548f6b1ed452c52a3957a25ec52a507ba512294a839c4fb078519a610d922a87ff1dbc3b2876d1d021dac3a680bd040a115c9af923507fe2a5c55d8463092a4d44208831101a24c944a3828d0cd21dcc3cf8663159210a428f87af20c62ac21ffc2050eda4d7c91a865b0ede1d9474084a508ae126483d86dd20e63bfc9a6911525460ffc0688a4f14b24c943dac7b5126941ce3b687ad26be48d424c8e81094a41cc973934d0d5215e488a92a3201e03441889339026144561628a54a0e7196c3b5876d0f5a4d7c319923520f61b746048c0b09323a04252811d26c241cc1bd84910d261aa42bc83c102620fbc9b3507389321d3405e8457026203447d58abd156e41cc554507b840a1db49af865b0c6603bc9b291150caa196c34f8eff05f61ffc843901d2182176c9948f29077e20ec83d8a8ea65304740529328a6cb1db49af9365222b0b3c14380a5058a293c88a8a54a6cb04749b2536792e22a3a9b0c11d26c14d9632d876d26be18cc91a86d709323a0422b935701a23eac547936387ea39229b0c12926ad4d7e89e80dd06362a5c1628a4f26bb04749ab535b8b7a1b729abc2cf228a0a1a96ec5971f3d106e3a2876508be106a753cea7003d3dae83689dc8f8f1d744df4697a0da274a1ffc69709321db43d6876b07fe188480787c70d520c447b552cd8eba274a88ac3f51e513e561bd83e89e53125474084570c424b7a102c2050e62115c25c820508ae1dbc3b292cc9ddf18949264e05892a3bba507c287141a0b1c5124205a22a196c10286dd1f2a115c9ad9145023a046496e821f09721dbc507863326ae38141198d22941f44f47c68f29062218748a182bd141d4b761658a46a22b196c10286dd1f2a115c25c876f0eca4d6c88a848f023a046410f92dd264e10dc31d864f24b618cc9ab8e05045219929adc65b01ba040431993570516387288ac65b0dba445415e933b8596284a88ac4a50262115c25c876b1e9e129432d8feb0c664d5c99d86930d3e44541729038a6af188c3128a3aa677302c604933b1c913fae2528401227a3e3419283ab07460d345fc84909f2b08149ab84a5144a3fac7ca9359823a04c29abc0d101ba4a6a9a8c495081926c616b89b0a69f0dec4dc83eca60308446fa52dd88ae1ce488a863f1f1e25dc15f8a129fd7024c0528feaa22b293416689789fd7115c5128a21050e1264889857f0eee4b7488a8701142e16940629333015e286a3ced3150edd1d463ce93128433398c3b580bd260108169a782050e6208141458219085a490c4dd421988ae1dcc51d8f8d0c3a3fac3324205894a115c5128849040a086442580e90c861dcc08e8abb1f1a0374794914f0c3a2a5c558924d015e0cd43b28750a69f0b2c9a74f9185163e429a7c45722261dbc3b2876d1d0212642529355023a4d44321934d026203449a75355a0923e529a8c45722261dbc3b2811d26a24b369a992cd1f194d4e91a924ca6a3115c889876f0eca1db47408499094a188c332934d047e04c49a7d2a301ba28729a6c0a51f3d4d2e83689b2a69342344e9534780c6043a10cca250432297283fca25157641fc52e534587e2453c1868638a68702a4851c37b2145453e20084af06f60fc42dd914e9f6312bc7d847ab815e1d3405e847108da1eaa9a0c32708314cfe257837b07e216ec20b85930b1a3e2a839c0af20e54cf68468a0aa673129499c533b873e124299cc48d024a0f0a4b8c4a501a204a44b8900aa13b12940688129213a103a99bc0af1ee141de22b911320ee1dba7b2cf65026141b608b906ca6670dec1f78988a6630dec2e08f8aa2471c2c05e87530ed6448c1e5532f895e16ec7c55265a4ca1daa92cc48b07820fd4247848b24b204c298fc6c90d9616941689125026e11ac23784b526332f641e652fba11a26fa971c497096a1dac05e874d25c5)))) (q (q (q (ReplayFast.packedGroup 6 0x125c57d477b8eee1cf414583068ebb196c319828b1c3a382431282e516591cc60608c4e8dbf03442bdc457150e2a943b68e8101ba15ec8698aba8d5f0b2c357849908ae114c06891130eda3a047d580dd20f51abe16584530932115c06891130eda3a047d5876f0eca048c09582050cb603742bd863326a60b3c50e82870dbe12c434f86551dfe0bec3ff8f77210e0adc80e86dd17ea1abc68246df88a6037422b91130eda3a04966876a8cc70bb4506463d8d3e047425882b71d36146c21e834888a7081422984570cb618f4320873105c202b436f875d0cc60af453646df85c2115c33186de8ebb1a7c77f82fb210e1b742f485bd01763322398c4530c7a190422b865b13d6125c14584b50eda0af43a489c90e62282c34f8eff0ffe3dac84386dd0c6627e42de8625017647fc4f8473188ae125c25a87770e7a0b9418346df88ae2c243ae8f428ccb125c808906c8c831ff422b8641262e28bc331c49705163d5c25a46418e6226ea31ec2cb08a5160e06280c700461b7a229c4570cb62a1c3b5876f017a1d343b2857b08a62a944ed924d0eba41b40568a2515a2297434f8eff210e1b742d285bd21522ac2229c57b08ae2a1c3b787650eda1eb43a4876b0e9a02f422993551f221f1c2c1906d015a18f434b900f12860c445278463264a24d43da828d0cca1e7c331842920c6147c3d78a528c7b195425880ef0af6196c200845f227a259422683110d360ccc1c892670c7a1e7c09c906305a23fa4529463d81de09ec14690e7264a24d22c1c2c5137d114e2bd8457150e1db43a4876b0e9a02f432d897b08a61a7c77f87ff210e1b742d285bd0176160c7b5863319d216ce05691a48b07273c54d80ad1ee115ee30e8f8d2469114e22b8a870ed63e3c32d86d701de047424c876f0eca1db43d68f4f0e9a02f4735875d015a213c42684530cca1e7c31d84290c8218f4099906308e22acc354857d0af6160c3bd878f0b663ed43198e4919e60f6c72a4fb58802117c7ef8c3e88a703bc13d8453264a2a648738943157939ae32d86d70932115c4ee863f201224dc168823f1cd643aa7c7caa70eba273a4bdc457150e1dbc3b2904908ae2a1c3b580bd12f63e3c34f876f0eca1db43a4874d0cb626cc31180ad1ed64a6c7cb900f12860c4450b8463047e19943cf86630c7610a409c851f20c60b4450d86cb0f5e1b727b5c69f0962047420084a3227a3dac9ac4f359f6a3cd49a54fb5a5f628327cbd34914393dae2488311012646624bdc9cf211a28623e3cf4f017a1f1c4bd8f6a8f8f1f1c52f4f91939e41b45284f8f88ae48dc98191a31f1d39ae077865b1f1a259430e8651043a199413d8272963314d426d4a87a22612d43a8c4971549106e076810e84f30dfc048420584f20af422b84b9040a106c32a8279094a115c32d876b0eda1ddc05e8e810e7a1d4436e8eff16322a1c09880d101ba38147c84a878222123c36582d1026e02b47354967894a02942cc83c107860c741fd47518eee1cf410280ef0836195413c865b0ea2034409480dd0202048c0818633244a47ac4b38a871f2e3e461658a7a950f165c32a8eff05f61a7c3ff901d06920efc7da85e909fe07ea4b3c65b150e195425884a51dfe0bec34f87ff06920adc2ed8e9b090a0f023a8c7770e7a106c13c8205094a2c64098876f0eca1dac05e84a508ae0444246811d12ce165c1e083f11cd60b8409a8137085a3e443a84e6b859627224b3c76b017a259c50ac2e114292c6605289df150f259c145930a92cf0b244b349df8caa0bec34f93290691259622f925a9273100c85047b9a0da25b23cec1d11b49106e20d8279040a115c32d86d712721e7458c876f0eca18cc1658b2d16720a2c3128e1d0f720a444b247b9851e4c723cec4a508ae18fc1728f8f09721dac7a7923f2072484c35980a90d2616943ce92c70b561ee4257837b07da10ec248811d0c4a29ea3cec4570c7e1e7425c4939883609e449c8e6b150e115c20d82790cb61b5c49c8b190ede1d943b68e810c660b2c59693510516277a543c41b04f224e45438e6b8c4618945964b19a226398c5964a8784f2106c32d86d71272196c3199363132b0b2c57a493988ae12e417284570c7e3e3c3b5876f1e9e48fc3b286b3015216948519313015e1ee63128b0e8ea302bc539441b840a09e432d841b0db6115c49c84b908be03744e28f8d0c3a44f418887b909f61004252865b0ed61dbc05e874d0ea2450c59c8b19058a12bc1bd8a87023a4aca49cc45f01ba27147c6861d227a0c443dc84a50cb62bd41628a69023a3fac9ac47b988ae12e422b863f05ca3e3c077876b0ede02f47a787650e8a40e4359866508e209ec09a810f0856018c1a58aef0b5a278a3a8c7450eca117c0778457066a0d2c031810f04f61e7c831441b88ae12e413c80dd138a3e3489e830b040a1d443dc832708be1004252865b132a4a8c20d918f095e0dec1f883c10b1a4a3c248811b0232496c26c801f067e39aa20dc76f0e8a44f418880dd08be129422b833508360d2c295806302624cac088893922b94a8e32d86d7024a3faa8c7c2bd14e9265606e84a5023a04c408e865b0dae3faa3dccaf5058a29a408e82cd228a26523a8d13d06223e3430e80dd08be03bc22b863f05ca1d448c784b508d212ac98a87b8a31f115c31f876b0ede02f47a787650e8a) (ReplayFast.packedGroup 6 0x26d40808e04884f0b9434a84271cc6444c212842308aa12ac3de870d027202a44cd442785ca1a543b580bd1e9e3e6435884270b4a04e416680a9214625ca41cc6951071169e1c287f30596169a426ce63222621c44378b0d08aa21323f9c11d094a102406e91fd15d23984166899d0fe6453a1c2d0e71285030e08e84a50dae1194061881b01de193414a92251462224c5688747070a2c7a3a3c0ef12d62cb424a874722b925ae89e80dd138a0c440878af500c6115419a896b228d28c614a864d01de4894232811d094a246c5188a77229a2c6408790bb0eee398c58792f11e6e4cfa58cc4a5023a1194068812901b63a9c8ea854b25e21a3458c8b0e9d4f4cfc58787750c3a3a9a8ead1d5065e48c629f868ca1771194077864d229a0a54912811d094a2ba408790bb25e20b244cf50bb80c619348a68f372175453691884af10d142ee3809225023a129499f909313e13cde8a68039065e13ec3464a7790960e145584a31923628c47318abb05ca12e425b8425084642ea518c76b14621dac3d58fe913b5246e14a864d01de4894232811d094a44f406e89c506160c44574810f229e018c48d899f05922ac248dca771e5a0b948ae846b08d2246c37c8f3692370b9448d4f2da28e2a5a53bc76b0ede1d145188a9708aa3cb240dc11d094a206c53b8b2d149a4846731876b017a4cf253bcfab14ee1dac731887310ea2c3c97891ffa28e2b9a53bc0bd1e9e3e645128a7705ca432609b813908e2109a7d5d07b0ed6398c51d90c91f5541ee7cc8a2514630b943cf481b823a129489e80dd138a0c2c57491ff1462206c7cc876b2402451c83d5201a28e2b7a40dc81b229e28d28ffcad123df0b244d74a3194620b943cf876b234b457423480af1e9634168a38a2a9463289454b8f992401268614a864d01de4894232811d094a2ba44d0837b07e21f1c3da8a3093430b344d04a8f90f20e145884a31a65e14fc2c9868d09f6105a061c2cb0185266e4cd837b151d259617286950ed602f47a784270d62341409c85a52685030e36b8a310186439c14a864d01de4894232811d094a46544b2503781a243c24b2c83b15520e16257837b07e21f1c2dd8f8b0a7e164c4b2868c8187439c14a864d0932119406191a523de03440948385089e398c7f9876d0c3a3a04346840f0bf217b481b438589320e148ae51ef852a03bc24c8465021e018c0579075096d469624c919985ca4572061d0e7023a030c55e9195a1e22a1e06890a08187126425b87770e021dbc3a2876d1d021dac3a682950c9a119454389d3089e030c06881291fe6103c30e83111d4f1a341a5c5f90bda0efa061ca87052a1934077922508ca0474334810f01860fd4858806d00e63a9a061c063094a273419a80af01860d2c1e5809306220ddc96e83c2a1eb12645468ab313a212cc34a8fe90ed528c608e84a514621a4c87390f5059608624d2c11d094a21dc43c8b1107e24cbc2c983c1059a02944d250eb9f323e42547c99b20620b344c8499b859a266a10cc839144e086455e4839893243ac8ca8f53107220ec9788a8ea32b287473191438ed63fa44d950f5859628f27a6c59707ea0f02574c11d228928f624c91429463439c180918f017643d44de89b5146e2c443d38f4c936b1a545188e631ea61dac7f489b4946328c44f680ad1e9526f61808499128628f4731876b0f3e0b7417089bc947b28f457480af05ba0fd466c49438d2a468c5438943136f456c7314943928626da87ac499228643d28c7c11d094a0dec1f8875f0bb64ca41e050eba1d62aa28a1d14322bb12dc8adc79f0ed5450e8d19305144d418e55e8f9914392b7622a844f15b92ba651e906315d143d65548ab321d73d4c50d4a8f943a465454750e7823a434e06e90a185964d5a20cc4a502620eac20c507b90b2216c8a7506381d21d8e057845509660cd43b591230e9a1d8a81cc0bd1e9e1ac4359847123dd404e27e86368f2b0b9439a873b0f2a3d3c7b390d7084d403e29492109ff707dc76981f29fd33d3c05e82f9084e42127ddc64b0d1d3ed6033852918b93eae0578f4b0f3e11a47c8c76b096d3e3e8468f6b9eb212da7a1c4f50c6d39ae187830b078539864228ab9229e2aba702d0b312f534164f6908516212a1e17c8a869993101c2028222989f12c434f893907820ef427b8f8a97eb1b4c77f4b198c3a1dd2543c69522b62a1c3de84251ece444a543d15b0f7a02cc80949f397b20f2a4dcd2651cc5189e1bd92608c3f126424a8b288b53191473745a794462b3c5668f53157112f62bf91d30d5216a42d3861f0c4e12f24bdc4af06f60fc42dd87c70f6a3e2c29f85930d12259627d83ba928702bc7a5484f85f2456a426d2f1229e2b923e3c6a30b6e1d7a3dac01300320c3405a83e68f4f3d3c05e8e61211a27ca3cfc74d017a02bc3c7c139026e10ac7fd477b9e9e02f4730908d14111d7e257837b07e226e431c445380ea114a3aec4570f4d1b7e1148e008d5f150458c4641a53e26ca2bdc03d0ebd114e23190f5021d0816102845708a6034435786410af603743c7876d1d020af47028a7a8af71abc22980d1040a15ea320c6af08a6034410284570cb61b7c06e81010c821e3c3b5876d0e9a3a043ae869f1dfe421c36e85a50b7a381457d89f91f762c3a3aec4570f1e196c36b875d05a21dea3c7c4b51cc6)) (q (ReplayFast.packedGroup 6 0x12543249087144a03a432045a78c921a7c05786450b4a0f1c2d3846726311916324834905a2456c2d346418d3e12c41a482d10c89187e2ea85d30a3e15e4839868c84170b84056820a884f0b2c21344bd84fa490a213c4990186081409d83250c92047434f84bd01de0bec84382952182169413b815d0c3e12dc3b58727084e02b49288208884f129408e869f1f6210044e9842713ad187e34f811d0b773f9415b44bd89323dac061813b040a0c9432484bd0c82129408e84b10d3e1264074861f0c8a3ec4200908d0b763e5a322d34f015245dc25b46418d3e12641e384b70ed602f484689d08c3f12f4061869f040a04ec192864909320f1c08e84a505a20bcc36889d11f62100474585bb93ae1fe421344bd81861a7c102813b064a192424c83c709620474252838714362884405880d10123ec420084b7143a1dac3b687770ee202f43d687010f26109c1a4934f05a202a409b8641136604e423881150226039c063858300461b9c25e4427893212dc3b88793094a047434f8fb1080a0dec25889390b4a26348e9828715d216644b843c7815e457425b82d10ed61b4405e874d070b16947b843258dba3bfc1928a49078e1dac05e908d140d0c9624c82cb0dba3bfc511815f864a12da09dc0c30d3e047425282050432057c21386490da6408432e8eff0b4a1b2c168813b146a27c41c28954884f129408e869f04322c6c566861f05c2281a1c2c729211904ee36582d1015e4c7c212842120be11bc09d415f89320b2c0af42198b7a1d7a0afc0c30d3e086432486d32042418432e8eff0b7216f40b680bb05a245744e8893d143602b40af8cc28433030c34f82050432288c17d8eff210e1ffc8c785e913b202ec55780b31995086610284a5023a030c258869f127203a410c8ab91cc60c963b580bd211a276210cc11d094a10244e28e610ec62a52061c11d094a081406186d904320c94232838511262b442138a4d01de193414a8fd50d1613bc3228b2d215e18dc7318273080a1a843b582d11f621e7c58f4427884e4844596442781ba2ba48f74385840a030c10c82cb059e0a1c57480d101ba43c455e432584322cec1658ace84331b6408e84a504320c9423283850e8e109c077864d052a3f548a6868b09de1914857863704ea132c20284d10d4216ec2e28fb11be62c5c2d689f08c8b03bc912811d094a100489e80dd15d2043c1088bcf089a434490583751f61109e32282e5084e1a4e7cc873504fa0c1a213c2e51476113c3ca8427060d191608e84a5080203744e28ae90ef63ec434982e50fe6341407486451cde206e23584b68fe71dac7cc82c912ed1dee51a90a524011d1e56485a70ed61dc47cc8793144a3f5428f90ad13b5169e7318f2d138a2aea1c2c2cb08ca1b641c2864d052a1a2c7ea84ef01de169c85782750a2216ec232864d052a1a2c30e8fd509de03bc912811d094a1d1c2278a871fe51d1e554883b06ea2f347d845a781de489408e84a5080244f44e2830b21ea12bc7d890d106e90e1616583850d2a12642d38e631ea6450a2d3d0631f210e1606e935c864b08641c28acd16360b941e387770e7a0c1c1928b290ab7113c213c23f04823fca1e3ce63228e2ca44e28af0870b0864165811d155e109c192c11d094a10047c6913d1f620c941a642198db20f1c10c8465070a156c077864d052a3f5434584ef0b4e42bc13a80bb0b7602bc66845bb832a084a2d3c3c70db203748848ae9042237a22add07b1f561dac4e28f2d05ca46921c2c3850db23f5414a84650c9a1a2c27780ef0932169c7ea829508ca193434584ef078e44f406e832722122ba46289150870b12648cc811d21a6126425b8f9f0ed62ba481b906284331b641c2877a8187081406182190ab622444498b3b0b761d1c58f47c7866a448a3a3cb3b08ca2b4440d82950e8d156e3f9855b0432030c08e84a5040a222c4448b1b06f60fc43e3914f267e4cbc594831109fe40ec80547f3843208143bd855b88ca0864061811d094a206c48d80ef0c9a0a547ea865d0d1648947aa85330a7e42bc13a816f001a004c029805f0ab60dd40878129057218dc20284d1089a070c23f87a78b2e0f0a3bdcacd05ca187e8ae879f0c3e1dac4e2914715e116ee08e84a506f60fc43e3933f265e14fc2c984fb0782182c34480a5052e083a10cc0c3023a1294102821901de1e9c3bd85bb08ca193414a90e71eaa1a2c912861d151e113c7f980d112f6268487a45bb823a1294447888d163a12bc1bd83f10f8e16ec8a7933f1f162cac27d86291c911dee07784990ef61264567915d05c228223d3c21901de030c08e84a5040a1e9c3f984650c9a0a547ea90e70cba3d54912868b0a6614fc30e90af04ea05bc4bd805315ba43d4087911312ca03443ba47f3840a030c10c87a7023a1fcc16584268f4f03bc24c83850ef7119432682951faa439c345853f0b4f42bc13982d122b90e1624c811d070a4664213d19515710e1608e84a501ba3fac0984219818604742528205070a109c2d390e7043220e43b5877b15d20c0408090b312f61e9c51b4839823a12947318b1106f61f1c4d2477b8ed602f41668979211a25ba10ccab307e208643498bf71f61169e447888d14962c748a7884d0ef61daa213c11d078e28f486980bb13790e16061811d094a08141c285a721ce20e42138ae90602) (ReplayFast.packedGroup 6 0xcba530c4f124fd15862b081b6949b003400380769497292c124824b0462343a525ca4b046609346a64a4b99ea08d467e4a3d990a07740e98c6c946f16f47cd90828487096410f422b8456090c11b8dfa8457345c1158d10908328dc42083fc947328e467f82331a9d28e612482311a2128de23083fc8cdb13bc336863094670e041f64a31a52a3c9250ec76d096d286e7608ed109e60dc2507c0991413119c4efcda90189271e0a18a391da126f6309822092af12941bd83f112ad25c604481c692df25c44b749b58ae607124d2c9a51a9a08f46fc49a584524a9a4d0c0e91a9526764cd8f512425266e22b84b892f70f941f4833f016925e631b91e10c6125ce01b8158847733dc11d8d5492e307640eb8c8e92df34fc0ee8c6e8e0715cc0e040d38e06034a233c497096d0f263c887970e9a3d9c25b84b908ce10841e4496b8802259e202863692cb0b6c183495ba022423248dc6550da1206e77f8655038e15cc364413b90de1dac40d813a8d6b04e409b842b085a11bc23883d11f261ad2465c79f109a1dac439488d8d3e1b220b8c009000a088c265817091130a942e5480b83ce49ba39ccd15049633da32ec6490da61972394c11705ae04da1a1c2e51111059e0b3876b017a0d0c34bd06d058a276a1e6c80b079703bc32683ca8687030c52e80c3068611943bb8701079a1a5c0778295021e018c84989be8d2f1dac05e80c31e690f3606880dd21e229521a1c76b017a030c1028a5b05db41b44ec413382660bb43228e630e510bb6176834302661dac05e906d058227c21e5c29524490d0e176813306861dac731891a868702f483689d085db030c39c813382660bb4193c2d710390bb640e80c305da398c25b91470932299c4e28a7a85db0bb419382d102660b7432484b108ca030c252876b0eee21bc1c287010b4a1b44243848b091e0f2c509882f105a0d0a1e5c2cb02650d0e077829504ee1d5428c805f261e3dd41a180930a8a0c7480f83c28267207409981679cc612dc8a384991d722aea099c2ed064e0b4444682e9022e02bc3248465018612943b5876d017a1d3443783851d0204cc2d286d301c6109421586d124120f2c243848b091e119c3aa81670d2e232c19c895b052a489413983cd1eea1a3418e878d09ea043c1ab83ba92b7122c4058a0f12ce3dd2465c2d101860fec84e88cb058a41fa465c6490962119414a8277021e014c28c834282cf059c1628a24911b030c4468e6314aa271452e9149149d223606182ed064e19243b5886f070a1b4c9748a58879b151429c8f74864f030c19383cd111a398c46589431622271458f914915c1250e08b86991fae12e248dcaa9138a2ac48a48a8c919729bc4e2914714c12236193876b111a232c2d482c1163d232e2d48ab2911b030c19387398e7229ca444cf4f017a432239cc0c30596294a1e6c3cd05e20b5c55943cd94a60b9453a432785da030c1938e630e720f3417882d705d22af40b38a268e730c9c73182ed01861ce41e6816714fa0b9452a473981861ce41e64873827204dc212895a864f1dac05e879f064e41b451982d713b90c9e061876b064e1e7a437c74d017a4cda193d2f514be04d44df4167852a193416880ef04ee09cc2328401227a3e344e280dd064e18ac112810f001e01dc0b3875723591ce639c866714bd213638591250ea610841e7413b896e12e4233813a8c8b126425b4385815e02f43a6879f05a20e1436742ed8c8a08141768aaf05822c6a176c81d0c8a081416b82ed13b11916061820514b629c4057884d0f3e1dac7318a79138a2994259864508d604da426c2e1138d20e6172881d8f3e1dac1e647a18c5a11743d045218e72148240cc48d2069203622790ce9013113c9a847f38ca240723e3c45715c51dee1d0929c8ec711448614757a30e46422bac5752555116622c8f828e8f18241d486028c8b115405787c68c3f184c31b413585f204d22ddc435209d16a608b8f4f017a1a648f945a789624cc22c1c27b060d109e07485a8826b02f409a8fe8879b02bc8ae84b908d6119c210813720ba4a22192c089142104ee21283cc826b02b446540c38b4e109c09d81350186081419285bb0b8216fc2d284a5023a1a7c7d88405080210fc1bd864908ca12c449c858305f60a544ef90c1189e26341ed8645140a27e473187710f26187a322c2e1015a2da22c1c4a5023a1a7c7d88405080210ec1bd8465096224e42c18e63228e21cc573898d07de0c7497e83ba8b071ff43bb85830e7a02b4183827d137516ee252811d0d3e3ec420086490962421c1a49333269e0b4405485831cc647fa2c1c3870ed61ddc05e8701026e04e408a811301ce03a440c881d0592160a09ac0c30276081419284270b4e04d4324811d0d3e191407782fb052a16ec13b4645826a169434f8645096e12e4731846b08ce109439483cd815e1d5c1e646458b4a19243b5874d0e8e28d416e86448e8f02bc8f483c6826b192434f908706920b44322876b096e12e4731846b08ce109421081350e161d4c9448729a40227145874645817a1e7c51a908d13e1190650284bd81d212f22d3c427040a030c09d832508ca1a7c08e84a51592169c558837b1f6210fc2008abb1cc61dac3bb8771017a1c043c986410b4a276c84680ad144a031c14a8063021e174c2bc89708c831a7c7d884011576))) (q (q (ReplayFast.packedGroup 6 0x44c219ac7c10f9e115416987c30b620cd43a6876b2226277a169c0af05a51f9e12381330f911f66322882e8f830fd4858479f81663c8239bc4a123c1170e34f84b1061e100c08e8f1c8a57091c415858706161f6443e913d10e2398c3b5886f0f3e14ac40b82f3100114ae2d29335111e16c440045278c4221aa193c3270a4a14ac3f3432790aa149c3f142e990f2188444942d381621f0a123c97305d2091c2c3800b003a00640098457064e12e43b587770e7a170c16987c5050a0c1a2e1c2d70f3d0b4e005801d0032004c16987c4864f0ba42e182470b0e118c8f5899d064e1f7a34cc4631a890ba617482470b0e170c434887110fa113c39b87d88b870ba42e182c51115170e26b84c505d2091c2e186dd0d321f0431792c10fda216c29288c11c9d1fb616082468f830b04443469989460ba48fe45c3848e170c160885a8b8725cc2e1858708aa447c3b5874d20520b1434c45c38b860b1443245c392e6091c2e182bf0b0e11543f6916b0f812696201830d08be3512434c45b23f51e9e185913c8b871294185830f014a1e9a123c2c5109508ee05880c68473113c74142378b0e134c26685cd0b56170c1fc8e46845f08dc123822f047208ea3a7d1ed14791a6605888048953269458e841f84822692174c41f10d2161c3e6883f05d2207220fc8690536161c41f880f01de477c6a691af0f9a1a6420f81671069107e24b83790952045c057874f25c6107c37149df8016007400c8013242d26be324932692e70b14440486990d20b04440486985821f7416085a9112648240718f45017a1dac731830b227a21d22d4c2d70b5120de185830f094a0eea2c3c869059620da11bc24723ee08b411b8d54834306844b9455f890e120422644e78abe139c2c38eb122c926ae4ef84b493532acc2d789dc93471654815499f8c9a195436d49999d7a3db24c9c4fd0c3d25f60ce926892ef398c3b787651ddd25b69348686901b18a440648afa226108c80347f7a1fa3b423fac1771b951ee61898dde8e1f12341dd445988b222ba139c651043a09ca22cc4591352398c3b580bd20821ee44be84591352398c3bb876b20961c3c4b647b988b226a473187b90ed511664d489a30802117c45787f51332119c3b580bd0e9a11644cf879f015e0de49448333050e431417289771a8a26ba22cc9a9115e1fd44cc84670ed6268c22c899308be10043fb89af1f3225dc0778fdf0c9a194448cc45f01ba496a3fbc8af13521fd44cc84670ed602f44d1845f08b2264c19b84011a8a41023fac9a308b227144c947b9817a1ee222cc9a9228e22bc82789ab0946117c7c690390ede1d943a287770e7a1874457828708b20374380876b017a18ac48c908b1f9a1fdc3fa81111d0a3994038932b12ed3f3606e8777115e128c380813101264a7c4b649199232019c14480c91a12024c750813088b311644d58297052a24644bb82dd1f9911664d4845508b24b9448c829112ed41068208976a09f08144d4504b935e04d44b6503388ba1b82387c72b0e7a1c3c143865505f64cd42d288af015a0b841058139060e05740719032a08342344b65039a23a436a81ac4470c8e411a24ec64d0899104624e8410a03f372469d81771af9407684b906c92b7125c4ad441188a21042808c64914e2424436541078c9229dc8b440f7820e03dc226500d87e62622043c08712f602ea7dec1c91f793fce22f8f689fd717fc36e4fe9807a07240a94fd783923a227dec4f320593eae0e4803702a53ea60e48c708f071e0c377806882af00dc0ab4f9f888e1a1a7cbc4d10c6d3e4e94585a09f23065c3444b018c32089247fcb01040a23fa7c4c2e520711e3e917832a8e9f1d3c383878e879f037422f810e866b0cd41e74f838b6240327b8c6491f7936a66d4909e98ef119432486d314ee1a1a5dbcc77060d2ed65db8bb504a62e5a79ac2ad20813cb60568f2185f204da6d8d0d10aad34a64ef84b699c709ec9a34a47942a3a9494f4a21948e0b2c51044bb897e142c31b868683fb11847ef404f8e361c7c02784bb03f9052e0a58d29030231520a5c14b030e3152609cce318260d1c66f4c2f9b620d1c6174ef5868e3582543c5ad150e4c2a75cc205039d3a9e276859a9d1729dc3004e6f895e12949a74e618c9a0a542328fd50d1613bc30f4e059992396430c84909bf3029492c4d4da41221426a5c6bb0921341615e82cb11ad26c620282249183481c68246258c4a244c31489068c4b188c31289088c1b134411342db93620b6c46082d511610b6e16982db1165026e306809a9a8b12c48ee47a381da1e8a68ac4bf1f51343e91a8acd0c522ae2682c8710c52222a67bc9bf116a0ba44d94515889a15b428a4cd181de0bf2661c0eb1f1132162ff821098df14348688e93065e11742ac4c6d8aae15543268f2096d3179453b4b2ba522393a39cc739049a4a0a58ec24b1a892c6e11a89a49633066c3bc411f803e047c9354b178b6e2622588c5e314ed2c3e08680fb08992c3601391851dea395a0edc4e703b6457a571c74d1e9e3c6c21486ac95c312fc2888add8c6e1a32547c6471cb12a1e81c873494fb405c26d4a7980be05ba53bc77d0d36476253ac4050899250e202898c8f2b0a5c78047858e6a1e543c28f4f0846412a2d4c9430b521daa2c9c59309b529ce276868894e319243674a6f89e2) (ReplayFast.packedGroup 6 0x1f3c180441f8426066c0d282111e1e02ec25787f1025204ac091841f05fa25dc0fc84ed131e12141bd8ebe931f13b42b182ff05fa12bc091812b020603d43ee91eb244a12448688f7492ef048c09584af0112071c2ba857312871f74248441f8fe2048c0958213034a084478780bb095e250c180841f028e022415582a5037602d449c805704ea263c4a4441f92860c0420f87f1024604ac0948213033606940d382111e1e02ec25781f909da267407a89a509223afc1538977088e09d24d2c43d0876100c202922507ca26944ef85511f5e16441fe49df8db62ec403d8b60934b05d40e486d9168a30145d881b5173526761808123017612bc242848b07be0ae4081826892871fc409181290426066c10880bb05f61a7c4a181f9057225cc1bd83811d4d25ce091812b095e38124a1c41f0fe204ac09482130422491405d81e3011202d402d89730a7a2674200848514de250c1f2499d80ae02ec257810321a125ce04480b500ae016c10881bb054a078c34f91c9017612bc3f8812b024624e420f8129042625cc24281031ef2263e0cd81a509de12a658d84a892e712bc34f893907ca3e2c278854912870f0c1fe441f8fe2048c09581290426066c0d28211017612bc7d383e10a161ed44a189730d8a16fc24891c91f1613b427781f90112222420f84a904622e224b9c5c51e4e3c424a1cfa70f6a02ec1f087f1024604ac09482130336069410884af05fa0bfc2b1917901de1b140fc9225092213b44a147f1842606940d387f1086210fc08747f18426066c0d2898f12e60c0499287f10e71263e10981a5034e40640cd82110176151c2a8908b225a02d48a2807f0112022c1fe81f922aa0f924b9c213033606940d3821112e61524743844b19a2015c57480b500fe02240fc8f2f23ad25ce109819b12e61fc4525497392e61a7c1088ae9023a02ec25782a5131e142c906812d0f35263e1088ae907fa491434f92c32582084c0d281a7203202ec25783e508f24d64661810f086e3cbc446498b931e2be247bc9e7153e23dc57e9317145925ce10981a5034e406405d898b12e611e4252915292e7262c9228563017625f44b98211228a0ff44bd848b1e5e1b224c7c4951a51262e10880bb095e142c8bc86c50f360294092812d24191ce639c823f047a090467e497d801a005c00c807f0e8125de9998211095e040c07a844d21a21c743cd4973817612bc247912d023a016c02b89728a131424586497385fa0bfc32a92ef089a19fc7974969868a262a2b1ce7105f906d62b181ff03691c763268649060106d68bf871d03690aa615582a89293194477848cb98d2322a449c0ad14c521be1728a8690d304d4056930690c3126422b90d52085214631082ba902f004c00c80b5102d20161a38c568ff71fec1658804909b17c493e48318bd643b23c2c2e50f091d0e16d8cf6806300c43a1482b81124ae211cc49704711f7620387dc8fb300643ec481d83ce3b6a40cc381162d19b6307866c8f6b0c3c3da4817a3ea02ba403c4851031200601b897c8feb07ac8f3408f811e4c6a3d0c4a10f411fce84c80ae8b4f16fc2d347ed8ae24b523f3c40312911f7e23d92588dd702c43754473824211ca3eec43f24451f6600b8fc48f6b1ed4057466785ca199a3eac6f90dfa02f43b888728fa736a425947d197960c1c23589690e751f3e35087f28f9312942518eca8f8b01ec04d474389d61d0c09e47c188ca1b723b9c4a126811ab64c78df48b87170c7398d7b0b87170c61981811b95170e0bf817d186d161e2e185871a6e05fc69e45c39a4a35ec0c28d7e8b0f05ec3fa452b89823e5a293c905121a188448543c991d2238431088e6848f149c44042379c7e390c2e78e46815f02bc41f83c9015f02bc10280af003a002c0098019046e1f143ea8457061644f44bb87d2846f1f5405787cd0b0e02bc12387c9046e14ac32d87ff1dfe4cd44d285e90c4a379a2c3c7df0c7e0c2c89e828b0ee61f4a295c65b061644f490742378a56161c3ea87d7015e115c12387c9046e1f7c3ee849921aa414211bc7d70cb60c2c26984d7098a44f42e187d30b3608dc3ee862f240514ae057865b0db902be057883f015e0f261658880870b02646554335892e108c21484b517b23c6a169c185183504ee8a38f890ed502be19a852b048e161c05782d3070a16941e4813b0f910f262d2858707921924369906105a2232c3e887dd21522f6432243c98b4a161c09d87d10fba1f7c34a86ac870b134c26b84cd098a0e143ee882f0f86224c1e491ca870b1f041c287c90f861f7a1c2c3850f86201c42882e110391f0e32486d311190e1641886490da60e143b587d88f831f0440e83c905ca1fea3e0c6950fa21ab42d887c28d5b125c1bc87bb15c61ab43b58423096902be1fc8013003202dc2c3824709a613142cd87cf015e192434f82d319ca1f043eb8861092e0f1a3e0c237103a04ec1689310846f1f442be87dc815f1314269859b07f2004c00c80b70b0e1f0411b86d91fba33ac05787d68f9f1314269859b104a20bc3e48829015e15f4672423791261b6411b88868f83218436c823710cd174e2308370879302cc2d882f9109a1ad219ac52b0fce030c3f385c30b0e1f7c19a87d70b56161c3eb83c906160c3c252913d0baa174c3e9851f0af2398c41b83c30eee0fec0498701239a)) (q (ReplayFast.packedGroup 6 0x1a64081825506861e3c54a434386862cc41608a8086871f540628093259d095646a88e70582244a10bc32501760f841ea83d91f4e12bc16880a9086e112c21e863b0e3a158c32a86c3023a1244252812b0946241c15c821704aa231c473890b11f60d0c13d8283141e043c45188ad00ea08348a942559176243c52090c501d21c24385872f0dfa095467180c6921f1f5448787770e7a031c6718306921f19147318b28920f0b44054882b021e09ec1a1890711772a8c55c89d9158222ec51149078686124c25548bb889e256a434c4511f4512ae18387350e7602f47b390c5096e29021a1c8e71216244c7ab8644864b0b4419283430c761c7448a89130d2a12ac3de8f670c8a242a1a1c343064a0c0417f80bb07c20f541ec8fa7002212bc7ea80ef1216245445d8869089a11dc2008c05120e16b4731890f0eda0fc41f987f11d0223ec47880d10ec521a6485811d017612bc218846308be12444788907094a23ec312823886870c0417f80bb07c20f642578487054e03bc5878a3d0abd0c9617f811d060202ec1f083d507b212bc192840109460d0c24847d384be09842af4343894603bc06e845f0abe09844be432586020f8400880bb0152253424984a51faa0d0c19283fc86871f4c1f983428fa72ae44ec8acf16362b021a1c97706862bcc57289e116362baa1a1c3431666283c3e989ad041a258a1a1c869140e27fc32283430ed521a6434813500ce1be43b580c5228e02644ae820d134d25de47f8ad715fa27a458b9146929b0c0405d83e107b23e9c008924517362c741f883f30bee0cac7ea87f101a204a408080ff0c662b8c4bb894d11fe2b5c4f4895100ce21a24a6c94d0512386c1c78e0c929b25644ae8fdb129925de17f830102ea083483489770316397477e8997012a2f641c78c531b66361c71b81d303692f666de8c5f1ca2363c5e5c1d10369265e58282cd132d25de0d68501142200644bb47f1860202ec1f080ef00223f5417f85f7248a0fcc1f8832b07aa0f647d384af021a083c83482910fe23ca499580b503320064319850112ed1fc608e87f0821b0c0407782ff023a02ec257820d26b2486c086810f0fe310c421b8a2d0921043618080ef05fe0964130810d0fe12c7617f8b9b06020f840088fd5064a0ff406182cb16610c961098291042202ec1ec8fa7002249149998075264a118c1b88129094e4a640fc832516392e6e18080bb07c20f647d3801117960fcc99982131faa118c03a932513b22b3c56083710d222e6a5e5c30107c2004405d8bcb1faa0ff40b38ac097970fc47ea8ab9152a2a8c687823915812e6e7c68ab91637398c58bc1350ed52a1e46e88e1205e23a24d2ca5711c62754561906d1e7a48bc54f885115691e3e56088e713b22b3452d849920391b1e5488a95040a236a2dfc6c713110f8600880bb07c216fc4c484630d8f3d1c1c192b88b7f00444d283e10b7e3aec92280bb0d8e111c2b186550d862c3431c811d07060e04917878f016a426c3198a870422084c0a88b9b0a012a1e4d286c70ac63aec8d5801107c20474361860122c60ae2363c011134a0f842df87b51d7602ec364888d09161a6c73a82fd19a20f944bd833d002e3dd43638601134613e427a820f052212a2363c21104260a440a8827503260f3c31984a88b7f1c744468fd505f90f864d28011017616f4363821307c60f8414b916887c7118c03a8f4687c302ec4d285bd04220f8c92283e1080248bc06e845f15d2351417e43e1817626942de821107c249142df80a5130916fe4d28b1705f602ec2de821104261b1c2df86c50b820f8c1f087b500224914257878f163611dc5878a869737458c93b8b8984460ae258ec213042200440fc882b03592c6e8e4811d09223e2c6648151057218cc8b18500930b12944c24b17817626942de821305fa0a4454347e780fe04a4092812d0fce1242586c4470d8e0f92516d245054e28b2531ca631c652be6257843b07be1242522c4af04d212141f249a5860203bc4d280bb05fe00447ea8af9029208741358a45079e2a1a522c7b5248a0144522810b01fe1d0492d84770c663f7c03b81990e712c1e07f935895f30bfc18089a5147a277c07780111faa25f406e8a8695c7326c1208cb6950f18cc537ce1504823922531ce43071e32ba47fc8ff160d25f6922810f12fa4ae251ec9df01de491421b8103145b09d44f3c97d1421277e08e80ef08f604ac15c80891056284470c810e934b0c0417f80bb095e096412f8261023a04341488101041e1fc423b847b161e0ae402d899d811202d23f8cae9023a49149ac897d250202d415c805b0abd150e3198a4a883f0bf497782fe802302ec20f85e50bfa17c4008837b12f601fc29bc4a50781004605d841f0be217f42fd85e50fe2150c29b853f0a661c7400882fd052a3e1229bc0bb083e17f42fd85e50be21fc42a18537041e49140ac899d025207e40808089095225ec1528574933b292c39c82590531263e09487388a87107c2fe87b509de18cc31b84d916d20bfc2a183008fe349142578401245e3e34231900d0cda3d8a2a1c41f0bca17ec2fe85f11e1e02ec29f85330e3a0044857867b01de09d229bc7b50a9a14dc2a1863300220bf417f92ef091648ec00b897a80231ed44bb80b512f600441c087f092ef005c044808b06ea15dc3f8ca3709b6) (q (ReplayFast.packedGroup 6 0x7e4192834308760f7c1ff80870bd21b621ffc5ff07f90f7e36086d322a50d0e226849100b644b2192c43f01de3344180811d1a950a3e25784851e1909c61c78be6842f043436b92450432085c91781f9021a02ec25782d101521afc36086bb04e217fc0438485091a0e0c1ef80b500ae113408181310126029c106828f05f60d0c1028d0506490a3e1a18205064a0a3c183873b1ece266a147c28f050a225a1a1ca0913150c961028a870d8d09c636e810c810f0f940438af8843307e408680bb04e21b5c36e86bb0d820dec2ff8087043109c638e80bb06f607e40868011095e119413882fd05fe334414a86bb0da61a341088213014a0c947e78f29032644b44a143258246495c24883ff057713d44b5427188ca1c740fc810d002209c414a83cb01de0bec34682bb145a1b6409485f50fbd0aee08e80bb06f6043492284af04aa0aec7d38f050fce261215dc2fb023a02ec0fc810d0ebe1b62138c11d08ca1c7405d837b03f2043400883010d761b4c108821315d2029414b89730d1a0ae492b916307fd085e0fc810d017612bc10b830105fa1afc36086bb023a2be413882bb0da611941fe83e5090a0e0c78542bb9482242c4ff84bd158109c610b84390cb623dc1388eb9118a24147d988e284af12fc26085c4842f085c08e82fb03f204340089245245e03bc36c86d70bfe17d42f4871d08ca0a5434682bb0252095c15586a10c6e13f4143425781762be412b8a4504e90aee07781f912f909c615d8aea842f0bfc21c810d0d761b042b180110152085c1928b23093609c41a14439a48a48ba10bc10d05fe1aec360856300220c94138849f042d09c630e844b23b209c421c444b84261b743e082910d19085e086832505fe085c2288eb90afa10e43698a7f05822afa10bd2450656085a12bc059142244b40458af907c908be03f8a10842f043417f86bb0d82158c0fc801101760b44054832501de114475c844b0872018c3698465052a0f2c3468841021e1e34091827515f2016495f83e483f3043400882d10152124c09684a50256128c10b82570422084c4cf86d90dba1f04992932b03320a4417d868d00c620ac0fc861d0af208bc2298342864b0c9454f44538896114646982c111c5112e225813708e21aa43d886ff018d112e97b870a86872a0c591890d15862bfc57684510e520c4c454422f845e41d473184b315a5095e10b84a3025a11e40868011248a02ec05485ff0bea17a41f2897b131210d4223808904ae1b4c14a868d05fe277c4c9828783f21d3c137c2870596116212bc435094a0b4436b82fb04de10e412b869885773ae44774257887212944d2832502560aec1a18257018d10e65408b3105822b021a1c4a31d72149c1a142bb80c6019c995895d1d722282137c4a302561294249826f08aa12d43b687771d021c0421a80c700c6019c80c932b04f62edc687878f127e0aec49d426f82561294229421782561294096849308fa11ec23c810d00223aec92280bb05a202a418082fd0d7e1b0410b83e512f6262421a8089057210e43e1826f0896114e363845315ae08144764453845e119c031877720321cf42c1444b88aa12d43bb8701018e018c80c827b176e112c1078287032e34ca225c20d053109be251812b094a04b424988f70896018c80c827b08a6231448585270c8609ba229c4931d7212ac560444b9d46031c52686f9041a066405e8d33050e25d486288aa8873084c36e82971dee1a321f0cea5212508be83a8466842f04ac2528477095e0f642ff8e95161e0ff436e84531e0213ec3e4410d9d760f847d3810d06020bf434f888d0c9e085c89680b501122e2210bc10d06020f847d382fd111a193c31d843d089610dc34f821701760f5425782d100a2047412a849109261294095810f04f608bc1f987c70cb609bc21c8205096a3d5c1e444398cb623dc138ceb90a4d09be3e3865b126e3a5c47b8eb911c508be32d8ebb0426065c1118542821b0f847d3810d083e02ec1ea84af023a08bc12ac40124bd08be10b825504de08ba12ac3e11f4e043497780bb07b212bc13082910202084c58784770fe108be10b83e11f4e043420f811d0cb602ec1ea84af04aa277c1338633045d09562488633181108be1f08fa7021a107c08e80bb07aa0f6400884af1812124409689df04d20a9408587d304a9043610b865b01760f841ea83d91f4e004492284af08f6121c117820f04260fc41f985f7245e03bc21c82a905f61a840868129020203fc08181f9249609bc2af82710e121f4e6c98e4f0302318a21cc0bb07c208bc10980ef248a121c23d83d91f4e1cbc00884af05fe158c6a2869d0d362c3c0819225087228dc4f3851c887303bc75d84bf1d8a4882117cebb045e065c0c587d3086e10e413a82a716011f4e1f080bb07b2121c3e98d4505fd1f4e117818b032e06641f08fa7017605d4243847b042e0f5425782a901de1c22397c013003202d2384c65b079e25f4094863304aa09be32d9323040a189212accb71caa36fc6c98c6300f62f2a117c0bb07c20f640088255045e1f4c0d6826f04e2157a117c2550022085c32d829108be040c0d682670c6608ba34cc8ef1d722b521a1ceb905762412192caff058229aa12ac10b01fe03bc084847b12f9085e05d83e107b23e9c00882d101520c9410b86c9111a0bf42438fd51a8a) (ReplayFast.packedGroup 6 0x9d24c8c97b077e0f0418e904c9317113428c8a78930f40042eb49859e9e41524bec6291661082e0ae820a92f716648bd49798caa1a7c17d87b08d9f1b743674975852a02bc23286d30c9212c42a5867b0efa3dc42028975043d25de1cf83af092105660fa815903ed25d600780eb130d18d6187863492c7132c4b149739eea40824b2c0b122b1258e26885c6850b0a144b2495b870215da4acc95b12b22c2c2d689ec92b743a459349598b6216ac4fb494d8c92452c8eb49438916123415a46998d12191c31b46538d32194a49cc2951f0d21e623d848b077921de43c8877003d24ae7a88644923b3d7c84645938b1a164a48acf3325c9243e27984fd0d19242e89a8907a17a22da391c3ed015d000e00187230ac123ee32486d091ef0eac0fd48af915e2a72477ca6f1c2a08f411f8d6d2102347a457c2cb15f5109609a876b115e444c3de84250e1a4212476d1c312dd235646a8b1f0b5e282a46ac5ad2351170e1118a4a8b0f161c2e180371da5056601e815891a702bc2578938918f366c0e58d3a918b08a411f8d10917710d421b851c8f3b1e7464948b7a172350a456c30d061e0f9405748ab915634fc0e98d2c9157076491c48a9833e4702453c083038921a621a8f9e8937126c434475d8eba409a116c5650bb23c1a115c22b045a33fa451c4fd20590886110821f09a200540e24897823a0ada444c69b0c1e1b423f8c5ad0fe121062658ec69057192436547f19f7e401225ec8a7097a24723f3c48b0d8a0fb23efc4a108ba3da23a1cdcb030634f2331c0b11f050bce3b5846685cf070c83c81c10242124216dc2db0e86198c17382f31199198e33188c288e7070423981c28b13173c2c447d389ca00b418b45e58bca17ac1b947c78f8e0b8c17288b68f8f279417088f48f631b442f486ca8f2b138c0c38e568f1f01ec0bc81cd03691e0e4b586868ebf13c4749844d0aa61d3e22e832e8e3b051c44491c68e2f12947f0470989423ec2377c45d08991bb634a8f4a8d7f097c226469d8e7249e425446998d361a747ae90fe845b355c1168d4e8a5b4204296463b8afa2afa2eec5dd095118d618680af0e5e16f41f645dd8202292a2dfc457089e2ca22c1c00900ed15be34681a10e71150e22f910c8a6304047f6452d9d8213f44bc452780820562274c2e105aa235a26fc407136109c61388bf2897b24ac17b88948957101420382a504b2089a22cc29b1d31114e1af902488072df45ff840b17d50c96242840108ee129c60c835d07810a3e2028403211d09462ee915482fb05f40da4215880a10048094163887e10c40adc129021d01360cf81588053100421d843106e20dcc1d584a6804b2e741928b81080a101c0148197174600941128229174100962298b3d064a2e0401281eb169a1224243828f056d00a62448487080a101c014804d044a088c12c82b6809b2e841928b81046608d45bc9081175d00a65d1802904822eba014c325170200940f5848908ee42040984025864a2e040148ec308a62cf41928b81005243745bc802502ea062c0cb819b172a2e8c5d4804d0a0e08545d2834700d21bb438d816304a2094c0ad8ba0842b0c947448b808053114c1928b81175e085422c81750316065c0cd8b9517462ea426f865f1cb62ea42838b3d009a2e9401483470f0614c222cc325218e2e0210ac3251702122423b84591746065c10a8ba9238204c210acb79064a2e0422c8ba3032e3acc5d2840b08a62cf421d84310a3e0d1c1b882151a5e2d3210ac4011322121423b809301322b4c1de83c30bee085222cc453087e10c413d810e88a70c945c0819908a642045d7845904822e8a229c3251702122423b845316f211645d1832517020664200843d0862055c8dd8eb3097e13f45d48ba5175e1a34205865f12b205fc8cf8b9488b30c945c08c71064a2e04082848908ee114e0f5813088a317cc2cd4325847a2e8c084832487bf138c0bd85070a5d0c965d38325173a17f411e8ef917450c965ce8b3d004e08f45d18ba909c6061c22987190e660f7c1a28325174e2d340608459051e2d9c5d58451097a140c28384ab172912f6243843d0a5a2ec432d85ff0db6416c1fd44518b9a173c1fd83db17590f7e5d48b3d004e061c22987190e66138c5ce8451090e10f45d383df175a141429785310b9a173c32d8bb1175607bc36d8b4d051e1b42255c1911d890f7e5ce85eb17522cf4013818708a61c5c377823d1746084c0c883df172911662008345068e2e941d4932c88a711440e4823d1746395c27484e3175e10e45d443d58a160f52192c401064911465d38bb1190a2e72225c6811e5d10e6202840109de19ec31a43e3891211dc09843df809a01a21eac405080613b47e343cb8bbe0d0e2b285c6864b0d141a38ba517aa2e9a147c0c116ce00445ce4217842e2e340e98b80842f07640e58baa83f310c493d410d821a07740e98c7e821b323c0e88d9e810f06148b04011821a004405d808703f20fbc10b41f98176021c19b81f9021a004492284af08c6085c1ea85ff1d2a0c9403a837104323b8c76584fb0f2a1b7210cc71d0add085e23183e31e0a16fa043c1f9021a1cbc00880bb095e085c38e8465051e0c9404384870d76157c17f8301067a016c154829507960dd405a868d09ea13f403f8286810f043410b871d0432119405d828f095e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d41f685a50bd6178c64087e10fca1efc3f5813b0fc522ce46c88b313960b944df48d991b20b848d348d991b20b8c46642d585ae0b5248ac457122a27f2671c44f092a331625a87770e7a330e2ad8306995b33cc3538cee86070a6c18149878c3a1a9c4c3484fa6b61b5a35ac84f1cda1ad264dc27d0fa10d8e1aa83630899323e6478d7303a634d2647c1cb03b236f2645c147216d315662e81791b1930a65c98bfd030e2d1a384cde10e12378a0a5c14b18aa30a46104c8391ba08145514c7f83a234042058d9887830df41e0498583ba37c206fc45f01bd23b647688aa8f4b108c4c240df81be1e923e7c62b0f9d26b64d681fa98e3342411e823f045233d2397c0ad23891c8e397872298df117c760911d24d23fca213c469084d31b611a8dc098d3128c05081291ffd315e05092f28fe31fc482b47d5815a1f5406343e187c24232629c5ad200924ae34a892b1eb52c860528b21228930ae10288c89643165c5c0497da64625f45904add899614ec3258adc95c72b8c0e34bef8a763eea34cc6990d1d2dfe6048bef08162dfa602c23f1a45250e4a1878d05612ffe037927097d735bc70b818318b90d661ac8db0926f125c49b4ba7892e125445747f7974e1fda5f3cdaf1bfd2f66246847d077a07c41dd494f819a088a3c1c16d237a05ac25f864b0f0523de1d488f6839f243457f81cf166122864a788a094ff02948a28ffb008207ca179ccb30d4e32da08fc13505e5003600c800d000e005408f4a3d89e6464a08fd0b3023d1e361dd90bd0779160e3c68eb7021e003c2c1497f92fe12d2507c9ed02dd279630e80d10ade043a1acc67106b125d601b89c68e13173c6f246a388021c22333c5cd0ccd00060bd800088a74abc229431789ba0c5a079c0f324a916de35185b68f8b10f44f245338a6625d238ec5710e39048600b812083ab07543e249ed8c9629fa2c3c1750b0d14c622e85308a1305e428448d591aa27b459c478585ca1e12177c8eb040a2b3a16cc2d905dd1e1639a8785017a3d3c235846923e127262528a0e9353068c34744e989d2272247ccc9311f237c24d2cbef18020e3c5b0474b81321604062874b072923e61c78dde8a4305ec61542f78a420bda2c2c57f0b0a23e245fc2e51349199e51e89a885ef0bac8c68a2685e323a417b8a2485df0bc417742eb8cce0bac46146bf852a3f6216ac2d5117d098613086be870b16041c2479586421e52177c2ef11692f566ee838f19212f2e67380c119592ede64180c11989170e004803b0b852ec604e8e850252440a132c4bf1761098e1318264976313242d04baf886a111c8a54bad89621b144db4bab894a36224d8c30d061e26c25d4d1630e4615ac0a38f9b111a48525d3c009043d2e962528f6494ef020c7d046358c6a29da586c3e5161a0cf48414a7389ea29ca5d1c18f09e62df65be91bc9743183c9254b7d8a22467402f8b7c838707240e14b9d868a0ff25cdc03724d11c3e23e870e972b11742308c18971b11ec76a4b8988f641aa5c0c47d20b12df602e8c6c96f3129409887d909120aca37ac4ff008a3b441068c508b131bd42c44b6787da0fda5a6ce790e061b3259ec89311791bbe20086ee966704942b68080964f3cac734841c963f185432c4b1d821603e422644bb8996144c25d41c18392070258dc7d915d2071a4dbc2a90fd9020609680810e3524961499066924300f402283c2912b00f4052815280af02dc02b8ecc8f0310f424386c880af015c05b477f912a249449089b712450cb61a2832c8e3704b409284908de71c6c379915e8e3700ac775471383c2429a283c4a5056505860f2851a8003138c28383df0efe1e0438d871302c2000472b4b17a272447a132c26508992c5625f816e862f173c8c041db82f60f7c87c81da813700b404d831696170724937459f8392167a580cff511b5280e1a283f6814f0724053495d8ae625c22d5c95d0b5a16aa4aecb150b5e280a2d9c5b311be02c445a494f929e257257eca9f039e2b0257dc56b15f315d404681c695d70c4c4844ae38aea3b6231dc63b153d27be2618f188d4b15cc3524211839208422d5c5ab13dd0bd617a900295c30be43cf85b121292b562bf858115492b4e54983131541290622f8a411edd109e17b8426953b04d44ed4a3d947a2a562d685ab13a128f696c8aac8f2b0fcc51e925c80d316c40588fa4804f009c03491b70f292a1e8ab81ac94df1b4c5374a6b8b2e29aa541c8ad220d162626e85888f2b009c3ca47d3871e1f4a3ecc00d0fb11dce22f877290330fcc40c480788fe201a540c5b90b6a16f405784da94ff132c5704a7d897e31ba53cc64b2069041e369810694df22b47454a6b88f637e2526c6d31ee111162228cc2948b13d47c9414b80c6052a32bc657147929063098542947b111c328904691631ff44588916824304841bf8f8a946f03b4226495b8c9e4c9a2dbc5b70376256a516c4af0cae4b42508c3d908991c8e186830f0e45283e7d88fee93ff0b9450547d185ba1f424fbc45d0c5a48c23b9c0df0ee527b68d08a0493d316f48ec49e786ea29f24f2c64b1ef60dd480b49df8802414c75f40d781ae48aa4d8c3e7015d26b62c8913a934f3af42ce4961850625824d2c2e305b222ca4d1c64b0c8e268a4c5c98b04ed22c617188b09337152c3d748b185be468c45849979316) (ReplayFast.packedGroup 6 0x10042518f8d01be0b0c3d1862d0266154c516857f0d4520b624c82c514b2047434f83c7155a275c84680bd0ed6398c2338ab70d462a82414c0d101ba43c455b466391ca0b2c488406980d210a433148278e461f1c3464825804a072c5c1482383a6365a40bc8171bd5208686f8c7f1195145e28b81d31b46365432f8d9c902f074c6ce4815886a11242238996824f04bc09348138ae2136a408c0f104ed002e0058c56901f002c64547fb801626423cac00b0f291fe60058bb08fe7002c58647eb80162e923f4c00b22411f9600589728fc7002c4f346578016195a3ebc00b13451f36005897a8f8b002c3e245938016164a3e3c00b1ef51c76005871c8ca7002c32947b9801625223dac00b14f11e9e0059010820f002c083479b801631da3bec00b14991d760058b68888b002c222474180162c42357c00b0d5d169e00585a68e6f002c7c540e180160382078c00b01e11c8e0058fae8c5f002c7fb4621801626322f3c00b1e911776005877c8b0b002c7cd457f80163dd22abc00b0e81154e0058e8486eb002c1ba452580163a3226dc00b09b5007e005801e8a2f37ac3e68dcc89c3131c798430d861a07640ee8c74830b2fac2708185030e311a270cfc91aad0a360e98d9884ff09fc1468a2289b3092c70e44d7847a09046b541218016129409044d3868a155a16cc2d925d623aa266c4f50c3d09161228bde898b39e432486dc848b2e4c1228c0a883b350c6e882451be91046232868c879b10f422183b88797128439b910f08390d5628b83ca864f1f1c580430f861e31e40ee8d72861f07640eb8cb2861b359c0eb8caa83ef16140fb430b89a24a2c8f28636858711748f28fff06aa1bba0fbc9110b0223f20a9c1530f96054c0fb82c3108a21241e684991f1e1fe2161c1530f9608140fb415389b2050c263814902a6037431b85dc82a70b0c26c8143098e05240a98a4b147207d4369863085d3115c172875c85870b2c15e882d0fb6221426c84d5099e131c0a491cb050a1b6444885c510de16b41148e02850b1a7c8e442478bee0a1a0fbc83d059621fa0faca39149619e436b415382860524638414d828e050c95490e104dd04ee0fa88ab04dd02be16782c31059026e25f911a803b11ec87b40198016051c855401382aa054c01e810c80171e9c09d80af061e091c04d800b1096211c41d88350c4208e44198013029a403436b85a50821004e005884b0276211c41d8621013620d426b84c50c5e134c2cd86dd1efa210a005c7fb013602bc185830f061a0a14005887510ca004c1f689b124c640c42f587b910b5004e09d8247001621d41428e630eda3a0404d88650afe02a469488c1048e07dc404838f0fd5002e14283270136091c00588af0c42115c0579113122a1dac4098f4f09c20b04433872d1049002e1428247064e115c2bf813b015e0c3c266900d096a1dac7a784e100162304123857f08ae12d43b7876505824b940098239104e4cd440a401390464cd4408400b848e002c00e8019002621dc174823910b913861719008899b0a141938247027602bc2d2884f0b7a104443082e88823026c123813b09ae131431780af061638e4724886107e6476a142c41109a6133439185c50b4a04ec36e809b048e0c9c10282850fad105e58b9004850b115c88987770ee21cf43c982c1050a40144128eff1025104639185a5048e0c9c22b809b110e219488f87710f2642d42ea92d70fd2147c8fc885a864f026c123813b10e2222c431844f064e220c88f87710f2640142d28722864f091c09d8871089e026c431888b015e0c3c889876b1e9e0c9c8068857118208e2193c13b015e16942de888f0d2a0b8c358409b815e026c1f88837027623040fb409b89a6131420b859d070e04ec25280a50f6a1f8c04d888b0596211a04dc4d70276131431784cd0aa61b747278cb7048e15fc22b8327096a05d43b68e810136210c443886d10aa0b0420891151051026e1858e3909c20724292809b006201ec6bb8df503be36fa2bfc495093221d220bc13b118204ec36e84d7098a18bc2f39300848f04ec26b84c50c5e21f444082470fca105c43d86dd0f36179c729857f04dd1e6e09d841710fa091c26b84c50c5e1b746fa87e509a613342ce81ef03c61ed43cd912b1c9d105e3f284a5027621f412380af061607dc20b47e5827621ac43e824709ae131431780af06160c3c42f87e5101e1b5c0a687f310a60ffc1898ddc901f02bc1858e39062639241f9885283ef04ec26b84c50c5e203c0fb8df4901f04ec36b85f30fe51fae09d84d7098a18bc7298def0dae17fc3f947e590be04ec43e82471102135c262862f09a621ec2cd86dd1ef91f8e09d88c08f9b197c6f745e7814a179a3dac0af06160c3c25280a52199179e2528e6a8bc307646a141f78bee177c456413b83ee0c2c89e84c509ae18dc2f08465015e12bc8ef830b00160c3c00e830d003213340098173016a1ed440b83ed1336179c73b813a8bc3047426284d7061644f431b80af095e477c00e822308ca0c3c269830d0032004c90486490d3e03ec7dc868d11a602d47d685e107d907de05784af23be0b6c185913d015e12bc8ef87cd057a0b2c417410d821a07dc13747e19b4a074c6f847cd907e1f34407883b134220823dfc6290471178e5d384b68277271c009800b00ee02bc187830d0032)) (q (ReplayFast.packedGroup 6 0x10ec218857b06e20db450d854f09e618bc0c7886703ca15dc876809d14b515ee0aa857b028600f4203809d00da007a2bdc57b0f2905560a18407086223640aa803d1fd2219c279928d1171055646c8b1907ea121421d847708620f0c5858155006e0dc44368b278aa22c6a590c02503a22d3a58dc6dd179923660a1848508ee02941e181e70b2207b42448405087610c446c862f1ccd2c66242843b08ee10c41dd83bd06da0dac42481f0962f066c3474b1197222e4c2484b0d83ae34ea2d4c739019612a2169cb0b0b5106260c482d29203028c45cc09f003d1cbe39788b901622402580cd5d03ae327a4d0c9a11c15160e42f880b0b051f160fc87c50d192ba6260886695bb218c2484a5b887e10ec2038a5a94df29bc0e981d91a6129be6db81cb1acd27ce187887d191d261642f82a90119091e12381f290e7074c659408d90be1c0c04681be905b005400480a69017221c003880a9053261464945ef8bfa17bc0fd446985f211a240cc0f11fa2007a40ac187172111a609a876b224e11ac23488288fe70c146e947af8106070a316c62d1f19023e047910502751e5641290cb14f10f964f4848b0da616f453783e5175e1fca215c37905c202cc210813910e610ac4f946af9032100422d925d145a19443ca86af0f5d18ae0a9862a8de7067441641cd839a1bca220c441102925ee052897a820f2fd4083430b89820c2a2e1c03d0b8525be251896e95a7450409d4a3d831e28f2352c6190d49204e0a388128b6f163c2db41f3a1c207ca55fc1490c26136a3c5c1530f1527262e489c8955b04b4599453382a614ca3fcc0a10ff125be8f28b268fe71fcc3f447c588861f1235ac0b30b621ad20fdc96f03f529fe180907c94f300940e98bc482f705ec6134a77a1c217d4143489391262cf2535c09f0121224e4498b5c94b7018400f4a4d814a165c1df46a5855e1a92522cb8303b22f124fecc630d4e317a00cc051003127be4c8831893cf378c0ec8d3a9397069c10949c7a026479492549bf96822cfc24848138a16204a0cec19d1f5526d652d8a57040a2332208c64d082126c64618eff1199108605e876b0e161d4c88f84211ff926b683b88e69037172c40d49a7852e10424d1c585111926861a38c42921f037431947d782a61f5c487499b8da6194a4ccc47508991d5e258875705fe2f924cbc743030e34da487c60f221d1d86257876089bf3dcc3e6439d875a0e72127ce2d1abe093c68d413381ba04ca1acc4df08ca3adc11283591f0920b601b890f10590d6620884c306b1131675e84f70b410d26262834886c713ec79b896b06c5189625f8adc8b073f5c1e140cf819e007a147c61d1f1a1892083c655096203bc0a9865d08ca0a5408386d3207a16d449c8f55051e160c4cb499199960304646498d89e621b4433810c914f13e42ce4823904637522c5c7cd07851396272858a904f0efc1de84f906fa167225cc5d7227212e2315c431080a209a2d4cfd707750e267a0880885d311744ef422b8d4608ac59282cb156d08ae3558f8d0c3a1b6422f80dd227a03bc1158ac905d22cdc7ea8295021e244489f80c30b522a12174c28b05d22442115c6ab0db208ac16282cb14b20e2406188e484573e3422f80dd227a03bc7ea82950c56043c89f81a104563a84850438995420e2456341c98392229a476c1c91dbd13860e484e0802707240094715839223b2137c1c90e29002e005826e901f203c13747fb8ff609ba4bdcc6904dd25ce4d6826e92af3d34137494997b209ba48acb2104dd23de871826e91b329fc13748d391ee09ba006c00d04dd09960e482649197072468a47f98ff209ba460c1c9169922b60e48a76915707248dc48a9839246fa451c1c916f122460e489ee8a0f0724283488f963609ba2dbc5b704dd1f5e3eb826e8f9b1f34137488b8392269a443c1c91d5105660ac826e910b072445448838392228a173c1c905cd08860e4822088e70724239488183923db243ec1c9238521ee0e4899890ef0724863477983921de243ac1c91489055e0e4815690e329ac137486f9f8209ba436c1c9163121ae0e48ec290cf0724816486583923212431c1c913691c0e0e4870290c3255c137485f839241e242ec1c921b5216e0e4901a8c7b072431e485795d209ba42ac1c91d35214e0e491288ed307243b4484b839249b2424c1c92375211e0e491c0908b07248da48438392325241fd14504dd168e0e485a282ab07240aa483d8392405241dc1c921b920de0e48fe68a37072428d483583923aca419c1c91d5d20be0e48e8e8b23164413741f183e209ba0f6c1ed04dd053e0a7826e905b072462841e583ca09ba0f5c1eb04dd07be0f7826e83d307a413740a5814a09ba050c0a104dd079e0f3826e83bf077c13741e383c609ba0f0c1e104dd06ee0dd826e837b06f4137409d813a09ba107c1c9041d06fe0e481be8b1f163c137420d841a09ba2cbc59704dd16860e485a0838b07240e241fb83f609ba2ccc59904dd05460a8826e8b2b165413741f383e609ba2cec1c90b390ace0e482b2837306e41374829a6423cb2351cabf05962cba16fc2df21dd103655f86630db22b2424c864902a61194414882d144203bc14a810f02662adc2278e630c520b143b68a591d020bec061840d04ee2b4c4f68053264a05ba099c465052a03bc08786490962) (ReplayFast.packedGroup 6 0xa9411384d103891e562a688470276020c3ca48738276020c53841d183a236f40ee8c8683a30744439499797aa37ba46bc99711ad2d7e1a38dba96bb0d1475645438a8618ca5accb591bd92d2e0038b4a96b712942c14a81950218847f24b599be2173c6f94b57808201325aac4c709aa166c2074b538022339a425c3ab007e212a5a7c2c9059e2aea5a6c4f516852d2e29581c2968715ac2ce4b3d9c3a093468b4b3b85a20b6c34f87b09667066c7c84b2f9dea3082296c47b0c2214b258dc0b71f392c660608cea962f001c1954b1589f618da586c10122d12c06329821095bb312470f83471c412a76041850695130aa456e4a71a3a229142834a49978a2f042e78bc88a2f043409d803d10ba263428b4a1b83a6366a508cd9b03a232324f2c4a50f1922a658a88a88bb717b42ed92db0b2526a64d48dee90c71a7c43149a983b235023caca4523a21e524b3c4af1421255e0e385cb21c925164528629113d00ae0158588925f3ba40b9491fa28e2a743b548d7988a459c60e4411852a104246ac1a3041d22e66b385cf1ad121de48f820d13ad109e875846b084d21b608e84a50fc520f641e8ec08e43184c390483d8aa230620b1c4a502c51fee6e38dcb068e30ca3e9c7d31a1a09246a447d3846608c467d4795825a0aca3bcc6790db91d9e0cf87788ea7119414b8bee8e3f0b4448d82da893b1a9c46a405f80be017424e816a8def0904636440f8286051c09d417982f2103a378cb0d19191ad617c86b487731b4c5384081825a3af41dc80808dd317fc2fa830c8d5f320c54f42f185e22b4232fcb9103b23002317c8e9159a0814561456191ae081454444e59676081448b443f9856292218ac5850d9105ee164831482f305ec6c28179189505ee0c3817a881f356c6938181183d0ffe58081dd03b231ca1fec69f055e1b5c64742898dae0c3a140c1d716c109fe13f8289051609f4497427f84fe2514140892c87a3032437e877108cd0f166b78d2b0302308a177c2ef15890c96261925a862b0b3c9af42bb832e2c5a15ac2b516f609245c342b5846608c45bb4275834e26a2138c1a110021a3a133c2cb057a299a129cb4f03ae2e0a0eac1d515a508563a983d083ab15c42b2813a82c702941e1415791260b2c2d9415581de1abc917402d8c9a0a540778465092a113c731876d1d0220244f2840e8047008c0f58fa9004605540b140238052100460c802d0046121423b83c3115e02441fe8401090a11dc1e188af012217fc4d2409184e22d62016c48908ee00b49524023880200a460c802301220aec0ab8023012207b421e843102aa21b415d868d080200a460c86dd16fd055e2fa8b7e8123008c016c85303d9008e0aa8143080a101c21e843f004600b40209279044604a407f8091078a0a9413b40918912121c242889704ce00440488a5a805b00b41f181eb10ce13040e98713004900b60118401005230640168993080500b620080291832121423b81290059008e0118157080200a460c848508ee00b61e18c0107fe2fca011c48508ee10040148c1902ae0f0c0aa8489090e008c0c583c5004a0ae43e983e3210207540168bd104522f5a016c18b21020f14016802483ab10040148c1904e9008e0ea848508ee10040148c1902ae0f0c244848704a6077c01282b9042a008c13acb5716a618bc1508e7a8047121c24481df0572009421e843f02aa09d420080291832008c0168b2f17ad00b6016838f09c9008e0ef84010052306401288b91436008c272879484a71fec21e843f02aa09d42428477080200a460c815707860ad419287671076094c0ee8401005230645ab862f145e0c4c51541d58ff6121423b8401005230640ab83c3033221dc0aa81990cbe420420080291832122424381df004a0ae40ea8315062613945a9862f054229b2272c07b1d6a1bc437b871f0dd2158427282a10d4e2f4a32fd081080200a460c81a10cbd1fee23b8157091204c23b3c1dd16a90c960ee8b52856b07745a5415782861224243803d02ae4aec15c82b5078a020c0088a5a82af04a40ab802503d600f4200802918320c9442e8402864b074c0f5415783d600f40a183c501061d9c41e84c102ae296a0aac15503d6065c107415582020f8a014c0290802055427f8966805305547eb8155005210042538489020220fa014c40102aa129c242843d08ee10c43fd868d16322ccc014832512ae077c58d43258ff610f4218868d167a2c6421d802906e604341928feb168309046044b3d887610c43fd81550802129c1d48373166701d476081548ff705541ae8401094e050c20284771fae3b0429e80a50ff52c9e5ff801e864b10040aa84a7090a10f423b8431064a255c34686dd17b92c667eb815494371a9c5a141d5887a10fc13a8a1b16321a9c59781d516a62c9c5a54b2f97a22e64593c2a104a6284a58ccbed03aa2d7a50dcb5503aa2f5a32fc43d087e09d4218868d17da2f5c5e88b9917d21a9c129865f1491063e0c788468fa7074c0e88b5a83ab00b41c781d50fa5236604e801e917318bc1c787958d4e2fb2317c6a716bd15de048801e82ab11dc0aa8489026215dc21d8431008203fc1b88a1b0a9e2c9a2bbc57701fe15dc020843b08620dc40cd8a1a8af7066c109457787c6055621d843102aa1fd40f58fa906e10556865803d02aa050c2438485080a))) (q (q (ReplayFast.packedGroup 6 0x236c1fb80c307ee2a5c32287710f26126454983270a5a236c54589cd1f1e40144fd8a16864f2a6446d83f7152e273419384248a5b236c52783f7152e12644e68f6b20d9131624a84c48a4b0fdc16588f313c6047c0618ad8898b0b8c2278cc488431084220c2cb11e5108610283f688333bfc39686dc87ef2bb41658a9087cb092c69d43b9814223621a0cadf05962a3215ac43b0881021604282ad949619e463842718d3e1b5c2f041f58c32184452541c983f6072409d41d583ea31c20c0cb8f047a2f6a0bccabf0a49041e08380be82e33adc51c414b967a090460240cf8aa6033a083c24b0492348a05fcd77049a33fa009c65d02e2052c23286d30c92054c05f879b0d0e1df42de853f0bb2004c3d340bf820e05c40a5815308ca1b4c32484b10cf602fc3e191d90f02180c30489bd08f6123c34d914b1e860d0489e80dd0832131407d87f9259d02fe0b8867b0da6192458685b50b7202fc0b8867b02961194369864902f2452c55f8a3882f316f42da84b102a6182c0ea81fb0276418408e80830a36223c152922b07ee028415a8eed146e007a05fc1710cf6041c0a5815308ca1b4c324896d1d82420443584fd0a5a09c4002800723ca194c81089e91fe202fc16889af10ae055c0bc8cbf199a060460841798f1a1dfc0bc8941113226e449f41718296054c23286d30c9240f434585dd0e8218d42ec861307ca05c4965926904e23b3c4f7417198e2056609481fa802714cc152813b002605620a5c6d30296119432481530eba3f4a0a5c15308ca0ee436986490eba1a3c14b8171055a052c3818420855b1b4c232864902a61d7434782970d0e1bd484084fd03be47944e3861f09960ab43c1c11d0a490ee64f485bd0d3e0bf41dc470388ca1b4c32481530eba1a1c258859710e240844158b0d0e0510863c685cd02f221dc49d8941127a02c4210908d113105e6165895312be24a44aa842b1149052e0a984650da619243ae868f09620a5c3c18109167605e417e888d0bd6052a3cac2e50f291e363c689308f2b1e14183478d859624b238ac0ef129d1c4e44381c30a5600522c1c0ed1d910f2e1e581f3169a07ea1e5c83b1fae0f2c38984a10b051c4e41d8fd707962d2c42e43cb821a22441e58f428e070294252883f0566122424689b7050e04344909269172a0aea374c4b10f021b2475e85848d73382c708838f1931191e00883e68c7b0de44b2460d847209347ed43418c9212c41a087e48bcb3a4414345e19216176e2f08df080ff0df426884c1004a15ac601865f0fc50096012807f09210ebe42f830f0cbe1c4c1d78ed88b87051c89945ab9662030c48945a3996633bc0608c5e8b43020c28ecae90385140661c81d31859133e6f181dd191912ae6388085810a12a221ecc2f1b6910de2d586a288670dfc96944319b6a072c6b243ff83e60ec409d407f89062ecc588402580fe009213cc11b04f109ce17d827287fb0ff467c82331a8d0ff61248d0a86830d04226805d0a390b76124823f1aa10ace99c883e855b1a6c4ad42898d3e2572110c5e72455071635c86d883830a6c75b41bf868a495a042c085107607cc2b5885b226a17cc27a85a104a62d44252885f011a21544f28611082a3d0a093cd3b0462370a042c085107642f42cf885b170a20941d28567024d05a62028825028e15ac26d4085810a20ec4834085907613d42f990bd170a20940e085a1037e0edc26584cf038a19ac33b81690e7e02120e2c83b217a2e1441281c1037e132c8874169899e132c2ed816900bd07062b38569024d06fe41d90bd104a2e1427a85a1074a049c308812f82a6136a042c0e11e8501fe0e58b90807703b43d1810e802b005403f8085037e083c2fd85ff0076027c05184a5025e051c389887d10be20bc260811d0f1a07e436b84b10c7a2a2412a8407164e0cba097c085025e06fa01dc015037e00ec9408085025f17fc537403b802a06fc04285ff007621f4537403b837e005401d8739149602142ff807f07fa1b5c25881c114de12ac09741c1905a07020dfc015025a01fc00a87150276474452280850dae18f4097c11d0106218c1528855025e292a042c015191e020c417885f0cbe300c38d4015850e01fc00a83ff010a210c381871f0511021600a8085050e07ec42f8b4900fe06fc15782ad05121ec421e812b092107068d587b0837f3ddc1444015810a0a1c00a81bf054a0404254401583f6083c1438015052220dc2544015802a0a1c0e084a9020202120e0c2a50c1a0702042c28714961ce404282a504b20882042c07f050e07ec5a4808d05124b3c42f825511461ce446a820f034a051c3d88437088e1ba458088c10a02168c2f28b1680ff01fc0e2808502761e5428d8604838b02144c78171852e083a042c1fb061e1b4c2fd820f052e0212046c47d091204740464085850e217c5a4873909521a94091812b1c0a07e474f407f80fe07ec374830e80ff05c42ff879500fe1a1c21e8443010a129404f82b3191d021634386470c9a170c9408c8e80ff1e540b885ff10d217ac23081c5013e01fc0428b66838b10cc21881710bfe0714647885f0e3507160b885ff105e323a0b8c1290e720a5c525879510e620b409d884b0a02103c39c8083038a266c69c88ad014e48144d4841102e232044a291cf05ba0b9449947958a9a083c3ca41c584b2) (ReplayFast.packedGroup 6 0x8ac3518b37040a2442115c6d90d46198c1198ac916720b943c2822b081212542279117144224e4730861d0eea03444628306845708ac35142338cc61b641658acb0d461e24115840921e23d4c5108233052a39846fd47898d46156c115c22b084e28823c3d2a10cba0bec72c477f81fe155a39acd510452352224ecd771aea12746b945218e6a316a1e2c3c518aa061c290477d8b9a1b722f2c43b259115462a8820a881b1b0436c405f80be05ba059c5b10165081e1a185e4826704cc20686dc82671b6435182070dba198c0a9827d144204cc165855b1649081e36e8663040e1dfc35180c30ef9081e36c8663057a03bc14a864905962a1434f933505f6169413b889702ba06cc50282e1040e0c1a3bfc663144203a492082cb15091df63be82cb16051df635184670eee1cf498582cb14091cc6651873119b91d7666c8c9d01823122241c48302610b7616e875d047a33ea3aec2dd1a2509766b2824b1c79096e12e825a8e9f2e2c1258be28c3f0b5417f882286df0dbc105861f18691d0e2538c1907521e1a3a0c3a9253118260608220886319d4304408d811a217c4f241cb88620dbc1058c2f03962cba39ace3f068e38ca38fc3ab1d951c0e7258c5f068e38d21d9cdb503a638ea110cca5181a32a41b783b2819b286c6f1407581ba128c098897b013a0ee403a8221019a043a37ac71f05a91b6e450889b040a254236acaab0b5e2752369c4650d1a3a7c54746c79016079a35ac883105102be14280ae88c7118c10546b3936a0b1431745098e9221ba275c48908ee2e5c5c18bc9177226fc27585088313235c0c48743186d1ac636e85da8d4b04ec3d781fa8cbb047415c4653985e074c323c8051c5d174e1b78c1304150b6656e844085ab0b5416c88b285ab22fc16a88b28b67174c105421f843e0bf42d987cd06861b7444490888b7b12c42de4635982a33841a38cec8c3f37641a38de081c3117478480e0840f1cd439382068c1717ec10846098cf206b22eec4870902123c44545c385fa1b421b8c37104150b4e23f82d28b7b1a7c08e839c87eb0fd41054473930a11ca2dcc1fb09ea0c7a2dac62107d916ce4ab810c8b5317cc36c453f91f61b62292d0710db912ae2c287c70db511c62c286d6851b0a346ed443785fa0b6c41143b3868e082a1d7d1d10276291442a43a388ca334422643758342149c08743378f0e082a18fc1fb252e07ca173c1ed077d0abe4e2820a855b0cdc10541fd83fa082a140c43720162562138c9a11c1d08762cb86d483af0ae415b821d060102160378085063e165c48a8861014a07ec29b820d090a11fc1bf80bb01aa179c23180f5243e3bb43c4844d0f7205aa042c06f122a010c06e832e80df01bc23e84890906123c0468085076e16347eb82e703e50216046808503a33f5c0fd408d80de04940eb806f17022194241808d03a1075e03783b70b1a17d47eb84830912123c23e82e722650216092806f9fae01bc14081d70bea0abc53b808504e21da2042c1d7010a0a0403785f5055e29dc36986a5052e12aa0ebcfd705020ab403781d6855b0a041d9858d09ee0ea4042806f1fae0e8c48583af08e2170c3e383750262010c1da8275055911c63b49132875f0a0403784f71fae242c2ef83af175244ca1d7c28100de0ea47eb91330d4a252c7bf43a38be20e8a140cfd700de0a1c42f853700de0a1c0fd8b4910ca0eba042c06f106a02141d4820f03f5021641a806f010a0abc238830f03af0a045b181d717250a061d0828088e317d453b885f0a6d0abe5a881fb04a63b5a140c30f07663b5c1408b10810b20d40378b8d010a17d4899806f171a02142fa84f7106a051c4438769000e0dd435082af08e22e342fa8b8d09ee20d41a68f7e88e30ed47db8a39082a18da1dac4610e9d0ab67db8ef324ad02160378b8d106a07cc3b482af04e244d4156810101090e8e5c682178bda242a037cfd7076e005427d806f0756085c20a8470842f0edc00a806f09f6184431b406f876e0e8c1d5803f076a07e4292843b080e10040148a45042e051c0418015041e007c811806f221500a62008029183114961db83a3076a3ec42488fd701760b242d98b7103b22d92238c48112d61f642838a6e88db091c699444186de082a215c66b0ce61f1c27f85a8885337a4713801119d5108e03a820a842b1acc358842321ad02ce35a847101661ad43cf8ae108da1c2c214821488430dec1fbc98904150d060d880ff0e710c9e29181cc84cf13e42cd420b8882099c105842084cf0fdc1338013040a0c9c1a082c115e10d061fb8267068208140098a648683082c1a084218a4a2bba1a0c267064e0fdc08e8421002623c44f080c3187e2b5c572842b1cc60d043b5872d017a42345144267864e099c4ca420b84161106220832684170fdc1058c9b064d082e10585251455082e105826715ea14fc56d83f711ea119c3b88793040a2bcc2be85cd0db2175c28f8fd48a7f082c13383f70a7e29a406188f48a7f099c1058af505820c9a292c2cb064d082e19382cb041623cc05689e2841723cc0778655064e0fdc1028af10a4a0a54731876b017a1c9c3948a67266a0bec2d282770416278a292c85915ce04cc578426784ce1494193426784ce0c9a299c0d110ad14b621d848517c2191c5de44258f9a2e22193c327084a004c36344258a5a)) (q (ReplayFast.packedGroup 6 0x8340a881fa8e8f1d1c30081df07363cd47bf478f8be23cbc2ce837303da078c0d38d8b18b636e46578e470f1e35b2389c1fb0d62029232fc6dd020d194e1b9836101ea4342325c0150149182e62180c119ad177e21181808b27084c0fd454f88c6117c19745478b060ecc0d785f907f514ee08183b30bcd14ae80c8370899301cc26444fd889203e410544c980da007a1e6c551134d0ece076882a874b13e44554355824a3afa13ac48f09120474132c1f50db21b7432483a30da107d637a841f0e610766106834306aa3c8a075c0ed01d5072e8458fcf01d703ac1dc41c388820b64405843c802b005401281c3039608442ff81d914de3f5c0a5844083b34aec53741cb8c1600920e1c0250bea08420a5c653076500960968125025200540e181cb0296076464783b1074a252c012414b841e041c0cb814a8397070c0928129002a083c0ec8c8f24fa21342fb88750e721fbc0d1833103950766094820f032e00f442e814a838704b40928129002a083c0a981c303b200f442e8b3283b3323c1328107147213d455f85670ad200920e1c20f002a07640e18015041e14ec32581f5191e0ec446583b70396177c0c988bb04e907d643381d983b213f459941d98a8e323c1d883b714e6068c0e541c3825a049409480150386121c2408867191e222c0fa85928387028c096812502520054107846503864aec13a83cd191d070e2228fce83030ce4105407f8b9a084200ac08303861304433807f217a020c10881c3105e217c43e8015099206040ec811d025a07e458885ff0e26023488080a68993083c295811d099114ae60184312515132638d82550cbe10c48794181841e084400a81910106070c43e885f105e0474295818104a901fe04181c3099221f44178211028e153c08e812d011a17fc03f481f853623da301cb590c0604ca40cc50b09a5202e168829f0fc74a8401a47dd853e00d23d5c33b04151c2615e82c5128d181632e82a1006915be99a80348a931c24302813289070ac401a447588ea120a24ac54902650e2623c92e0842b3b048f190812231059e32a84b1103100d601a87e280ef034403186be80e342b42d687910f2e3d3c7b3821480ab17ec109403580aa00d44058389142501560b384950c9a0a54038805300aa4af43ee83a280e3059c0a9807101fe00cc2a9809300c605ec41f803507a20b2c536407181fe01c424a864d052a03bc0a9846507c615bc5cd82dd18e23adc00480770aae0d5c4cc42cd81fe0f8a038c49502a6018c035842300e2451c2a987770e020b343d5481b814a15823d5c15300c603240498561119e424c4e0456180e201ac252877e89d303743cd42cda28e1ddc380876f0e8a0d3c98482cd052a054c232807514f50b3614a815308ca00d4166807511a2424c4e1434f88aa08e4189861d069e147c208416782ce125601a82cb0ac1059e01a816701ba0e2453d84e919c50e26165803482cf00d440586bf267500d6466881b14ba119c3b88793092e0e1c0b389b508ca00d44668495052e0a5449a8a0d084e297c25880130c9204cc2be900f0bae147c1c48a55227a128c31686ef0a620d448eb8fdc8713119c3b687ad0ed6125c31483890d520c443d58371055a294a24ac167136a119401a83cf021e40dc52a4167919a03bc506816714a21254233416782ce233224ac76b017a4bea01ac8cd021226d407f810b092a44f425180350c5a059c229832d05ba108c6374495919a295452e8629092a01b411c881a892b295452e8629119a125440dc16714a112561c48e630eee1c043b787450eda1eb43b58495089e042c07f80f9136a018c466881f047201cc2a980c901260e3c09883e30d5211d497387ab0c92294c40d844c906b04cc2a487b08d7f119435f482d8b2e04ca415c33b0899206e1998fe30559202e1658d0501d209f497c4543814a0cb20eac54303aa183c2588b0e900b004c09947e38dca295a3e1c06b203203ca3d8c3f30f5f0ab41b5479f841a04ca3cdc4a302611a8e15683ea8cc7010c19740e188020382320c409055a082a157c20b243a0db2135c26b0c2e088a115c2ad07cd04ce11586410cc6275c157876b017a41b4846813314b10abe3518641228e119c7318aa1055e2ada320c2cb0c820af4542464184561904099ca2102663bfa320c2cb0c82198a3c6c49f20dd0e8e8c483a284e309c42204473910e29c2040c125010110ae25884728037006c21541d78d42075a013c187004d1e2677f881a85a711d416945dd88f617723bac51f0ba505a60b48a448eb7051c5404433894a10ca38fc4970eb5156608d8a6a8a9f22b40f04345807e1c7a13cc09f04f101de1a2807687f70d141fd4329868a0ca2197c345065d0cae1a2832a86e70d142ac420b86e6082a1b5c36b04150db61b6820a86470c8c10543ef87de082a1f9c3f304150d761ae820a86bf0d7c105431b8636082a1b0c36104150d5e1ab820a86a70d4c105435186a2082a2a5c54f041515262a5820a8a7b14f410545358a6a082a190c32104150c7618e820a8a83150410545458a92082a29cc539041511862a2820a86cf0d9c105436586ca082a1b4c36904150d6e1ad820a80db01b4105407380e6082a22dc45b04150cee19d820a86730ce4105440988c2082a137c26f12e508ce7d6894284571a8c115823311ca081456342338596) (q (ReplayFast.packedGroup 6 0x5c47fc87190e660f7c0eb84e30a5e141472841d789ba14bc18b850302de36420b8ccbd1846030463c416b93fa0bcc0608cac80cb05ac0eb84af00ca13dc1a28401007e1f241d481251d7a11420b5c0650056075c1f983a909ee00a40b583db02e2004418f4171875205c406e924e82d700ac0eb83f3075213dc1a881f480cb01943a080090752493c198802b03ae0fcc27b835100520614967816b063e49dc1f681e30022120c44b822480cb00ac0eb83f3075213dc1a8806503eb166c0a2c565146501960fa81ef0056075c1f9821303c60c8c200835f095e0ea41ae835106b600a44188145035a13a408d8065023a046405a84831e12185c12d8226828b07bc02c81450aa613a20fac02b03ae0fcc1d484f703ea128c20084af06a907d601581d707e60ea427b8029063d075e1d4802b06be0fe42fb85f303ea1d04200802b06be0ea41fc85f70be607d43a084f706ba0d441ad802901763e740f4858f024a04a43f78247096209143ab81d70c621d4c09742479f3a1f5c226815301d507d60028007007e2c6a0c4c13b066207ca0c2c48d08f243641a2813082d713dc128416580560d741af802902ea05940b54171a59e10920b2c02b06ba0d441af835b00520594014802b06be0d745e1818902ea0d441ad808717822e0c0c38b3e82d7320474a83c482cb05d410985ff030a30a40438bfb102a2d12043c26302d501e620090d907c500e60b8810680570594015808703ea128c01c8079005207ec9ac84f716b907d601481af065216540fd4039810e059401480390a8613042ca8ad28073021c0158165005207ec12384f70b1e17cc196803912e23e72043c02b02ca17dc2f585ff010e10342518f8d09f606fc2098543065a4b3c2298005000e07d2206c029035e13fc1434087810e05942ff802b0052111c19484fb0819111e08e84e8881b0cac0218106810f06bc03cc54309f63e32015c165005202941d483a70736234c43085ef0bd608342ff808700560196247811d083d00ae0528131002203fc052813101a200a414383870622170c2c1824505522b8c03c802b00ca111c033840c888f33c4677858918cd00ae6078c2318be00ac630440d8e5e466c274900b12450916614917516e9021e01480a5050e21841c385cd010e04c402181bf09d2040407f832f0986091434e80bb0b861d1a043c287091e047408d87dd0dea071c0848e2b1c12357c6518e290aba021a0b2c02907f62e741d483a711a600a40528287028e084c223811d03724d640218773081a179c2748101065e130c27881ad00b205943138e591eee095a206c11d06f612bc00882ab055239bc20685c2888f111c10945c396c22d140608b72888f00a405282870ee6111c17f82d50b86001400380b50db21cc22e1c029014a0a1c3b98447028e12bc2e183e3259e223c2ab87ed0982422c313832f0a9e3c247c6932b25611dce0a3881a888f00a40528287088e010c2e1c5c30e87037419745c3837e00a426181010d39111e0a380a5095e0f8c96787d9111e1fb42a584c10e860cbc00280b51cfa10d4223932b0b851d0e7c6845f0ee61de420d4583996233b40608c5c83eb02d40fa4577989a32840608cda8a8700fc2a1454b828e172c3c481c705fa13043f444ff86560ca4003918a835f00fc052832a8317193432a86d682cf154c2bb40d989620bf45d680f302ce41a42bf8e9c801f003c06c85568053011427f81430f92062c01480a50b2e06bc2a9855709d2035419783f50f1506be0a18ec1005202942b0818b09fe01142a781af065e037442b908b04f300d415e86b2835f0fd42a587aa805313fc02287c90a9e3b040148143094e0cb406e8f8d08464cac0d781e5013a03ac0e58a411742033c1d984b1232e1b5c241418b89fe01143e4854f1d8200a40a1818b094e0cb406e8f8d08464cac0d781e5013a03ac0e586dd14822e840678483232e0eca0d7c14308ea155c1d9908b1741062e27f80450f92153c7608029028602942b0818b065e03747c684750aae106c84581970ef22e847848f9c8317050c76080a50ac213fc02287c90a9e0c6c0d781ed03be065c0cd818b083603543a185e70f16160c13c4743867648a4105858387de02ea20dc41b0aad06be18d81431d8202942b0813309fe01143e4854f035e215c2ab80ed0676422c08786dd033e3e743a1882f021906be18d81431d82158427f80450a9e00a4080884d107a1a6442581af0db219ac80984b10d36160c21985e6909b1b747ce8de907520d741f7810d22da06ba425c6891e2a1b62423c3f30265210e05d8f9c8adb15b428984da905f077c8bc8b588fbb02ec0fa44718f8e11c23c1c5291bc114ce29982808c5f0bec01a453f8f0600d221fc1cf0c5e10fc6358960887b110421e82d9112e1f72158c2b10a7e00d22cec59d014a166a3aeca030bf20dc2186c59f06191276109849d07f605d401882811c6d1d56398829d19aa325c0608c40890720bc241429f9d461d7414f8bb68a7f110416c829f053a30bc6d344258a7e1b721dac48b090e1b6434d86dd076a0fec2128754876b121c43c8b8d008613dc3e6832f076a29f40c047558dba1b642048754884b0d4419c842489b308f426c48378a421102417c82f17cd20ae27181cc829305240a390b3006a20ac417c29f053a36aa415c149028e42cc5f3803482a3) (ReplayFast.packedGroup 6 0x33c379844312ed033e207806b019e007c153821b037b208c167801a837706d404f851d037311cc1ff41b5894a2c1c0da81b9021a0e941ff41b9908a1da40fd41b5829a15820d8c96b0c5506b659a82cb158906ae6ef8c3d068e37b20c2c47d104e25220b9c59700f505be01482e682db06ec01a416b8a160d0a079c09b12c6142c409834301e60efa0b2c6f1103a2842090c477090a0ef207dc681043901ee03d83be81e700a414340d99586402c55d40c98f8e14342aa40b983a20efa044c29b1a0a0b1447440878bda0d2c037807b805207ea03cc4050a7204ba02dc4a51f2a18e41bd843b00b60cf405a84db0112046c21981210c321a6c03d803505aa01e203ec4a5014a16441e0407b89221cdc35d82fe80f337f41508dac80cb150c274405d97962edc0258059836a01f403d8c64809733040608c7a805714d4099402789ee13c42a4401b91620bc2009c4f708020cc403c400180260004251802b06360c8c190840100ca05941ae835106be0d6c014831102a63e3406e802101f6009c45086db0532119c00d876d0eee0fcc3a487010096024c0fd800f26b217fc01c404b892e39fc02c889c804f19bc33c8b0f23060912010c0dd09460f3c075841a80270004015835106be0d6c014801280370fe4257825b089a267c32886311efd004e2518f8d01ba4cac00984e926b2046417e82db1dee0ff2009c01302a603ac1e74013852e03747c684a30802075406e84a314810006015835d06be00a40008345097e130c009802103ae08340d881ab052224ba009c01300020d1426380eb014a024c0b2802b06a20d7c1ad8029062222845d385e30eda1ddc3b887490e7a1c043c981290db6043c1c98e7f04f60ddc00d844f00b222741f989ab019204cc36e82131ec2012c0138d4280b3081494f8926803724fc44f930b1245004e015835d01b210440008345097e01640b684c701d6130404e80a5007e01940b2835106be0d6c0148129021e004c1fc8213095e07d49148a5b0ff2113405c86490ce612f46eb401380020d1426380eb005601641ae80d90822130c260816506a20d6c01481d70026332411184bd06021d3c127801b0899016606c802b06ba00a40108297041a0d02010c001068a131c06c802b06be00a409481cb0cbd000606c806500560d741a8835f06b600a40fd828700020084109817300b212bc1f790d91d9606140028007016a4cac1f692c50ae206b40b58b0f0c9e210202cc02b00ca03640008021005207ec109817306a20d7c18883f90176016425884810b9209941138533180d0166000802107f20e6c1d3802b00ca036401481fb042605cc143835106be0d6c02c8131092203d42b9855f0c2a05aa02cc48f023a1fb411387dc800300a403281fb01b20594015835d06a20d7c1ad84bf00b217341f981d70bd608342ff81db017609140b885a30b8600040b78f03010e05b402e826d13150166015831d098613040148065050e0fe40de84af00b24b3c1f1935915f10166014806503f6084c143802b06ba0d7c0798089016a016408081ac81e7130c014806503f6084c143814701b200ac1a8835f038e06e406a85e7044a03cc11141c7898600ac18e83f9005201940fd821301b249e412341bd898204ac23b802b02d60c741fc84af005201940fd8213097e0a1c1af835b265606f41ed8971011202d400883491e12422c32c41bd81b200a403281fb042600ac1af835b265611e418e83f9050e0d441f68257037a0bf41528224837b0d4423c83ed08f611dc25781fb04260d6c0de871518b2091a0dec44d0d7a041a0b5c02900ca0a1c0a381fb00560d441af835b0042084c0b583f921b23b2c0c28005000e002405a81c7265616d49ac822306023eb20b5c02b00ca0364010802903f6084c0b98287028e0d741af835b074e0fbc44780bb0266089c2c185a302d6173c4498b7519e2048c07a856d0a2905ce1af807907de089c05d85c281b306f406c840516290366014806509f60d14143802100560d7c1888b1509961844307817301b225c40e3800702363b2c1f7883f1392034437a86d1050215da0b9c6130c1e184427d8021005201941a281fb042600ac1a8835f06b6316412882fb096209840b9844c81b3094427d8345004200a403281fb04260984360828700560d741a882fd20d203640e381bd89a22c5206cc575028e00ac1ae835106be0d6c0038089037a1f2406c840509b509860148065050e051c27d802b06ba0d441af835b04c215d42a5800701121f242e180d884c312c40148065050e051c27d802b06ba0d441af835b03760aac4d185851f4e170c2269157161e06b2128c02900ca13ec1a2802103f6084c015835d06b60c0436c89250c6505ce36e8779086201744f68172848f00d41f7835d06a20d7c1ad82870aea0fb42e580071d96095c12387550dba1af41e64247895e158c17e86c10fce170c3b08261150d08960eb8225042600ac0148f7f044f1b7436c864907990896032802903f604a452541f5895e04cc1ed80b514922d642928f0883af0194014802109f6075a0edc5cd0bd617fc6b78b2b1c9631742738e4c83af292c7bf85ff02b102e609d82a515a5000605c8c7d196a319c10180008173076c87d8d90804300ac1f983f50b9a01940b2835d06be00a41a28ecb03f6001400380210bd608342ff80b90b06))))) (q (q (q (ReplayFast.packedGroup 6 0x27e152803480cf173436c406185360bfa02fc29b05f9014e2588d70808f02c405688de808b4344269403782a6011401b80390046118c1f783f500020014003800901b6011c02f80b70566215c96781ed1f3a149436e86d90d7e1fdc02983710672087a029c5390cea137a022c0370072118c0118001227a0fbc1fa8053067603b41b8806100ce0acc0b1848508fe0df4226866d00f2027c064909b1f86030c0cd80448187008c00082b301a20e1c24e8712813f13cc2a282130e2501e623087c680cf00dc231803900a6008c000833b06e201841c385990b22019c3e385510a723b443e68405076611d45a38bf117260404018818317bd019e01b8463007203b4011800106760dc4030913d0c66019c091810101e201e45b18b47181603046878bcf16ea00448d84079804616442cc844d073a43443dc909b163d019e42b827880c3008c000803708c600e419d8371094a118c1fa80230002149436e86d90a7212c41d98405090a162a029c0370072118c0118001227a0fbc1fa84a50aae154c08080f50bce10bc2cc859100a616a436e84b100ce0ed41ce843b00f20dc2029c023000212942ab85e7085e0dfc06a803707de014c0f180bb02cd014e01b83ef008900e6252806d00e6054c3bf4037894a008c000809f07f60dec1e1913d02a616442cc84af006e161401c8123020603fc06d810101aa03d403086dd00ce3b4c02985bd0d3e169c39b8213080a25ac3c387c50da2144427582a51769019e01185910b3206c4312857f0739018601184a500020dec1e185990b2216140308f9d0b86078c3b0862702cd01861ec83db0abe1ba2029c03501b604cc76980530dba0dcc7da870880a7054c2578053067e1134202896b0b6a3c547e5805511ed014e01a8213141e1c240338c33183605dc6124039813e0fec252802300020dec1e18153006e16642c88585095e20fc42b92cf07c6046401c810901f2042c2b08b1d0ec21b2436886dd06b20ad417e4039804620fc08c92cf10ae027c1fd84a500020dec1e18153006e16642c8858500720f5c19e90190d921b443e6877904863dca01cc02310ae00d41f192cf094a00041bd83c30b32054c2c88585095e2c3c01c83db0b82014c02f855708361f0c3e0932680bf053c02340539032084c7ce86dd0f821c2402f858680730f8c01184a500020dec1e1859902a616442c28857259e1b2436883a30db900de04f84a5004600041fd837b078600dc02983db07b202a42d4913d018616442cc837b095e129403081230206040407a80390e6e132c868863701e32d045ee40c3815216442cc837b095e129403081230206036c08086990c6600e439b80c31da6084c20e40c3a0d229fc0f181e71db900e601a82d50112045c01c4061907e215c0888035011200e417b82d70d7e1aca01cc035026e02f43b59147058a1b94561403780a612940118001013e0fec1bd83c30b5203fc028883f10ae054c2ab8119006e00e2029c4a50046000404f83fb06f60f0c2d4813300c2052402980ff0fb2215c9498023013e04cc1fd84a500020dec1e185a900c2052402980ff07c6042c25784830186189c3d185130c2e1f32061c061094a008c000809f07f60dec1e185a90266052402980ff107e04643ec8561042603c2029c4a5004600041bd83c31f3a07b40f18171244e014c06185e7008e155a061c22d0c4d018625280230002027c1fd837b078616a42c88599095e0bfc42b811d0186040c07f80db01aa03d491381530b86007c39b833f0a320182078cf9d07fe15844ba40c383c62f341544053870e160c02985230a5207346538347181d027e01180010b2e2e2404f85ff0bfa17ac15980d107e244f407f80bb0fba18d43978893018643c416588e0813f008c000859702c60df423f8485094a10bc15983f1029a04340fd8575008a17e408180ff0bce040404f86d70ffe03c413f87fa81e305340a884710a8d027e020809f24d219ac2a3409f8da61bdc6e782291b89011607f88428047011410885f70bfe008c035c015061d008e022821100de0fd42fe85ff0bee008c7d4870303a60774029806b013e0d1c5f88a9d194d027e6078b47153901ae5fe8a9d1961014e6d98b5f18610116035805300d60114020803d013e04343ce85f30dba0f2c3ef8821169d027e035803d16b501ae1ff806b07620eb42b58253085616a489a406b87fe07ec04181b880a7014c2d08b5a80a72c2c029810d14f214041d5828d013e03c415f8035023a06340e98b9f00d506360298501021a0eac14680f114f22f1c035c9770d3e01aa04fc10d0756014c280828d01e2027c086839f14f21f8436c84b10e3503c61fa83470fc217e440b409f826604343f086d9038a1a7c35d803510460b1c40589db1b42367c10085cf1af2063c40b406b8db21f82029c1b50762103c0298901013e06e40358fe8819f12c434f871a80a706d404f81b900a604a406783b1037629e4092839f014603c4334818d06021b142588976831b4a840de40f194f2014c207861f086e12c407886550e360674362827680a7063402988a8819f06d41d8809f0372212430181bb073e028c067861f14f2103c258871b0d761adc41182db02122042067c1b50762027c0dc88490c0604a40dd81250146042408580f9112a217406785171e2a0b3c2d540cf813e0ec453c80a30dae) (ReplayFast.packedGroup 6 0x11409b80c902c215ba022c05d006213b4043804504be028c34081490f4d028e0188087008a097c32a912f04c5021e32a84ed0062008c342805d06aa0ae48978361074615bc131877d10f2094202ec2910061011632a84b109da00c40118087008a113402e81a51779011621d850f008a0a4c1ac408789da00c401180870a1e0ab41a9873f01463b94340815302d61f92051c031033e06940b5856f02f6029413740878caa12c42768031089a101402e81a5033e14f40b481530f9901760188ee1179a015e340877c806f37d43538df0806300c40d4805c8063042c0438031006e0b1c129818506fa015c2ac80f1164220940518849031e296a078c087024200c427680370682094c1be80230e36059202bc087024203c402b41218962019a078c0231779015e018808709da00dc16382db094a008c1138119017618e419f890102c900de01884ed094a021c01180a500fa05341d480f103e600a40b9873f024221e41de8bab1f6211fc01b80ff00ae27ba078c03103ce017201bc67f0ef900c6011803702f600c2043c0310046129407881610192021c052806f07760df40c6898d03910586078810b804637a2078c02301b6058c0d48331014a0a1c0e385368063042c018802301e2029409940f1894a042c018802300de03c4064822907760df47de86a481e302c42f084f302ee178401188290fc20584078410b8062008c06d81630352042c0468c8e821700c408583510352008c03e82ff06ca054c042410b8062008c08584f1014a02c415a84e90cc506a601187f50336083c0b741a7842e20b20bbc86710a64d92085c0db0046192c1df40f38a16008c25280a500fa02c4079810b06f60a141064143804600a40f383be8063008c018807f177e2ef40bb88c7019a050c27982a105560cf20bbc03100fe008c0c28177099d0616276832082ef020c018802300fe2ef45df850680630294018405d8046017470a8d51049608c470987211bed0176011823d09ae35b43908734806306140d381e3008200c425280b1004605dc10d80c3016e004478981a9077a0dec02e41a989da16443e381e3016e0e840fc81a90996184c0ee91b30d1506a62c881a882ef16440bb815303531c8c77041a7830a008c6e48041004608f469d4041894a07d405880230286079c0f6802900820ef409088790e7e11fc06180b70342032c4f7801f04d6040c7844031894a02c40c28023034e0ef443c837b0062078c78b80c3002201760118ee1069603cc0ba805d1d4500c601184a5034e0ef423f8121030a13b40d483550566407c01841a98046069c43c821b030a13b40ec83590a2215840d441d982ea00c601183871a7600c46ec41a7894a07d40c2859109da0e841168153034e08440ec422d80861d0a108c0b1094a008c29e8bbf03b9076627680231dca2efc5de8372834f3b8405884a5030a13b40d383ad03b2084411643ad9e2e0e8405884a50b2213b4011878f1e5e14f45fc81dc830b008c5c083bf00f63b841a584a502623f8405d81851e5e32bc58c8c5a830b010c278855107560cba01bc0a500f5008e01180a5006d033e2e68592808b17340224035819e00d20b5c5cd02d505ce2e68184826705cc09942078b9a081a079c5cd01e505962e68164810f021c09941c58b9a07121d5c44700690ea62e684aa874f173442543a58b9a15ea1d1c5cd0b390e7e2368132873b17345ce430d8b9a0c321cdc75d02650e4e2e683f886e71734329435f8b9a10921adc78700690d662e6913686ab17341b943518a8204ca1a5c5cd139509d62e68274811b023409943498f6204ca1a2c65d00690b562e685b885370a6c16a43438b9a1ac21a0c5cd0bb90cf64368034863f173418f4085810a04ca0bcc1790069072614d81c880df01bc09942678b9a099a19cc419006909ce139803486630a6c4f94217842e04ca190c5cd168505ee14d817a862f17345aa409b8b9a026a0aac15502650c3e4d1803485ff293409942e98b9a0ba217ec5cd114d0bee44b803485ef00d42e6834885e71f3c01a42f18b9a167a175c1330b6e00d2142c285006907de2e681f685cf17344b142db8b9a23b2163c5cd09c10ae62e692b6856f203c01a426f853609ba119c23300690ad648a8132801b003401a42b38b9a2df2155c5cd11950aa614d82ea854f17345d142a58b9a25ba150c5cd11210a662e6863a851b17344a6428185362bea13fc657026509e6099872d006909de4fb813284db17344ef4265806a25e409942638b9a1b3a130c5cd0ebd096e14d82da84af173492442538b9a2202128c29b083d093e14d85628433173410c4247853645e2122c5cd1d7d090e2e687c084530d2c09942278b9a21ea112c29b0fed087e3da8132843b1734753421ba39200d2109c5cd146108462d38034841b313c01a420190ae00d20fad3590069077639b803483b7411409941d78ffe00d20e9c5cd252907462e69246839717343bd41c7853615d20dec5cd250906ee2e692768373173494341b58b9a3c920d8ceff006906762e68f26831b0a6c41941838536172a0bbc6a1006905c634f803482cf163409941638bf604ca0a8c5f50265053e2f48132826f1764099411d8a9a04ca088c5cd0b8d042e2e685c481e3181c09940ed8c0204ca06dc5f1026503262f6813281870adc01a40b7857200d2058c11d0069)) (q (ReplayFast.packedGroup 6 0x1744e9802d0c52203418883130d52034401884950a560e3c79c89d080bb44f406e800100520b7202dc047005602b402d805d08ce047c3b580bd211a288c4028a2680bb005c5518a19100a2a943768aa680b7005c023802b02a603bc02d84a300ba2a8c4028295154e037c05981551535017600b802b008e016c89e831108be128c0a9849708ce047c3b5876d017a1d2483680b109d2024c8808e7f02aa2abc4028ab280b7005c5d3805b08ce1dac05e906d00ba201432a833902e20f1c557405d80b6119c3bb87010eda3a0408f8abd159e119414a8ad1005a2034188831301a200c424a852b1566018c11d405b802e22bc5518e63100a1dac09a8aa6808f0814015c8e9014a00ac89e80dd000200a402388c300b6239c14a82dc80b700ac89e8f8d09f60294014800101ba196c75587d2808f028c3b58f4f116a0bd44758805135900ae00b80a30ede1d943b68e8111ba2384227807711ce0f2442889f510120344188805b002e118c05280a30ed61d3446e88b50f9603bc01588df0176011c02e8ffd215223ac19985a51a8a101c1f1878116da0274264839a805712bc1a48847055a0d4401581db04fe023203bc01701461dbc3a2876b1e9e1d3446e88b5100a23ac93982f511be230c0428fdb00ee0d3a042c465108e0212052c2cf11d1028e00b846711b9026e00b84990ea1023653a84da810b03bc15684af092a00c4320864d052a3a7c377836280fb121c24480c280f742fc1a2406f802e25a201cc03911c5017624b83790b620cd43dd905524ea0be4474405ba092230a02bc29501de1194326840105e609dc516812e80832c4c59a80b3140100e600b8afc8063102441a4023802e2bfa00ec8e71582005c3578f3f05dd005e01c802300ae00c400b8133003a053c416816f077e0ad40df810109b235b201cc031002e20b402b8023026605bc143801d0ae2051c1df831d0072021200ec031002e20b402b8023026605bc1438147077e0074076807d056a14dc242847f06fe010418e84710a7501060188017105a015c011813302de0a1c29b81c708fe12141df82b500862e0400e80ed0f3e06fc27480f5065e040c08080d5098612a4111809f0316262a00bc023002e015c77080411996264461a805d1f2a016c04d803880b7466c8b94041802e3b84011805d1bd22efc018805700f616442cc814d00b602ea00bc05d02ea005c02b8031003a008c1c38de9046e32bc71f816f03c635b44158db8802f005c05d8041014601ba020c0670efa048402b801d0046023418e831b081200e40a98297074e177c020896b203215fc19d812301aa3b5c3c5408d8efa023401880170176017402b801d02a6158414b83a7037e09d441f408d8efa11240a98057003a158414b83a7037e3f3a00bc023006201f4252817500ba015c2578f95084218e47f0833f0b3202d400b805b00ae00c400e8023070e37a411b8caf1c7e05bc0f185231ada07346dc405d80ba023477080a380ae054c2b0408d811a019c35e805d22e2015c011814d0486042407f87eb07c600ea04dc01d00461e0a046c0231bd2008c02b805d006205bc77081a31ada08f470a405d8136023402e8057004635b400e8031070e32bc71f8c5b09c6061c0e68db90ae2223a02ec09b011a1df4022805700620074011807d111e08040f984650d7e3b8412d81751f9e017427e409b80ae00c400e80230052050c41b8067008a070a046c023003a023402b809b040e118c0c0409b804600741568336811b015c00e8023011a028c3be809b106d028e04680a3003a008c0528de90d120a5c77040a5811a007401181c5008a02bc05c843d014a279205cc0570046026a057c057004601bc04dc043065e13dc38b809a8147015c018801d004606fc1df8521099a0114158823303c611644c88ea2811b015c01184a1011a028c0df83bd00de02961bd80ba8147054c22e87a1080245c402b8031003a008c03e87c70d0e07140228433075603840c1829e811b0074011877d106e35b420a808784963922037c057003a008c2e9822101823a8a02ec057003a008c1c38e21193a36b41938d5880af00c405240458d82019a020c01d0046108c19b4031806201fc037801d0046023402084410296054429040418062083c0cc8023011a00541cf40318062008c037801d06de03fc08480339a0608fc6e44031804600cc0668033004600742a4851b006100ce01890bd0046231c0188023003a0edc1b7803305fa0b4c5de8d828063008c0b280230171007601180310082007402284cf006200740228041004622144f3401d803a01040188023014a3bec03d401d8062008c00e81010569007602084a50062008c03783bf003a1c3c44283af008b069410740418062010441680db0ece069a020c045008200c407d8efb021501160208031030a019c022820f021501160d2819f116d0106018805d00ae017425884ed094a00c4043850b05b6029477d814d07aa15fc020819f03e60a040794041810e1594276805d05b602940188efb029a1614285857f0d9612c41ea84330f9a01140da867b0c361c740f982250081021e02e84ed0062021c26a83a31df60532043c78100ba12c427684a500621fa4043848f0afe1b0c113883f0a1e03da043c4ed00ba00c479d90211dca0694085405d89da04dc41680c902ce02bc0b0830e808b) (ReplayFast.packedGroup 6 0x67c1069101028604ec04180a7087219b40ed808d0252063c020835317f203ac0bc40af815e081c967838907c611d40d5808d028618cc2518255016204640e0913d02f600a400080d7050e26dc00b42078356243a057c129035602340a180af1106009410340af835618cc04680af008237a40d1883709f63aac1a68214808308a40008040842b37a40f092190689035e713829d1c0102be0d5863301ba023422f8919042a184c51c406b8cfa19e433780af04a601ac06b41ab852e06aa035c1d300d506ae0c680ae81af19e405780f10cf606340d1802d106d02be33c80af03a637a40008bcf09ea035c0a48f4312d60c2c251812302d502be33c80af0bb606ac0008de8835719e46f4867b04ae0894337867d0cf219ec5e6860301fa1d82057c6790d6a00a433c867b1002096c33e860323c612ec18581ab0cf219ec301867d06e20ab4057425b900219ec078883b04af0dbc016c2290059094e15d908084a313d406b4237833206320a6c24b1bcd01c67df813280b713dc0a6811d07ed015e0c68dd0808f0a0c3e840458fe63722016c22500020ab42d9402b855a0892011c023005609f43e8805a8057015c15e802b011a011c01181b100b605bc234802c8057008c15e805b008a019c0158fd505ca147c038802c808b016c14a864d004603bc2b7862f04e61f8c95e875b005a18b41708ce30199007e022801e8243048400f40cf819e007a0e2c1c5003d005e11b801e8027005c0094245802e2982121c017087d08ee1d2801e84670e5c00f407180e2007a116c017065908a600b839d003d089e00f80170619029e00b80a6844b007c00b8392843f18f400f421d802e0caa10cc0170651085e1af801e80ff01fc00f421386b2007a108c017055d083e00b921c841b007c00b82d4840f0d0c00f42018daa007a0fbc01f002e0c7a0f3c01f002e099a0eec8b9003d076e00f8017062d023e00b808e83b312e400f41d7803e005c17441d585ee007a0e9c01705e2007a0e8c01703ee007a0e7c2e7003d073620b801e8397005c0e741c9930e007a0e3c7f1003d070e495801e837f314c00f41bd92fe007a0ddd00f003d06e63a5801e836b0e1400f41ada55a007a0d4c667003d069e00b8aac833b0a9c00f418f854a007a0c6cee1003d062e00b8299003d061e00b828d003d061600f801715a9060e54a801e8303007c00b826c82f3098400f4177803e005c12b41738432007a0b7c01711fd05ae00f8017048905a6121801e82cf005c2534165802e087400f4163803e005c1094161a56a007a0acc0172531055600f801703a50546375801e829f007c00b81d0829b072c00f414b803e005c0de4149802e06ec00f4143803e005c0dc4137802e4832099d005003d04be7ee801e823b007c00b917c822342b400f410b802e4362081c391003d03ee330801e81ef005c40340f59ec2007a079c19d003d03c600b869081db45bc00f40e98b5a007a070c581003d036e2be801e81af005c773801e81ab005c55340cd802e22ba064c01711b9030e00b8aa28173005c50c40b3802e2a7a057c111003d02962e8801e81473b9400f408d8efa007a042c017154901de2d7801e80d3175400f406780ce007a032c5d7003d017600b89ce80b7005c47e4057802e28ba023c0171609010622d91e2806302d4115402d802e27aa015c0171611007e015802d003e00c416582bd0082005c13d828f11fa244c49b863f0c86245c464826504f2075c44980bb1995010600b802b05920af41658031003e0a3c47e8913051624dc02e863f0c8618cc48b88c903ae384a018c805003e00ac16582c9122e22f400b802b003e23f423387770e7a13141718307121209ec02e401f802e00ac0a9801f100a0b2c15e82c90162011c020913d0c5a13a40328001012603ac02b883900b600c457b405b823e109c02e82951375015e00b8b09141602b45044047802e1cec3c28f6708ce2c22020c02b0596007c40280410036011c6618a3a808f0b2c074827d2486109c5054041802e0b2c40280411072011c457811f13f1011e00b82cb098a27ac4f8860d010901061658b2d1416156c9854031895e0ab410f86ee803f005c015801f174e0b2c2df84b50eee1cf41028b290ab64c2c503401f802e054c0158401227a3e3425180dd08be0c943d4928b14820af4058817909d2035c0419101003e029c196806d067600a40ea8020805b00b430e8f8d006225f407784651272104414a811d02c603241ba81590e7100c6015861d1f1a00c44be8805008218a459a8a43207e03a413e823505bd01061658b2280632414314890c805b00b400b805b039d00b6015802d002e00c4402802b008e016c57f82bd059228040208135010a0bac3ac849b00ae2c8a02dc2cb0055011e40281ac80632014015802d035a20141cc86930596290a016c2cb121900ae01588e3007220140168399143e20145628ac320061ef438680e9100a2b1484289d4805b005c015803908ca03bc14a864d005a44f47c684a301ba18b41e780df08a60b0c196847508464b2c16e402d8056238c01c8ab5005a27543db8707100a2b1456182f9200e10b4842402d802e2b0c3148805158a1a5454f8e810936021455589d505f201a2015c0170056011c02d89d9139e2014232849708ce276c4ee876d0eee1a542138e810f5a1c044d982cf052a))) (q (q (ReplayFast.packedGroup 6 0x18c0c980c70406363a01ac0090072026c0008225095e08a4015802302e219248108fa707a6033401a80d701b63002066c009081226945878b1d0d1e3e742a8818c81370024721812f01ae0eac06a8caf14c6059c1c780d880730024233876b0e9a008c01c809b01d203346558ca501b60eac4ed8abb043e0c4c55883d108120ab4031836c819b002401c80cd01bf01fc0d640cd801203a423387770e02037c06640e98012026c01c806702e2119c3b887930eee1c040118099075603a44ed80f9045203b40c6810d01f600b428f853908c219d403482b70b4a3dcc04f88fa81f7018c84988e881db08a401580ec81f30024233876b0e9a276c10f8ab11576008c079818d01f2036418984090aa21eba07cc009031a066411d860d088103ce004923d1bc503a600480990136119c3b8879301b6037c0748de3031a066411d80650c8e1102074c00901b6359c041823d1c21037e01c8023005608a406f81fb01da063206fc2290056026c01180df031a066411d85b281bf002401180db0072026c06f80e881db154403840e9801208a401580670c92265c5e2867500ea03e42d940df8012008c114840900ce192423387710f26020c0e4409b801200e401180670c9205c409084670ee21e4c3b687ad0e9202c4188809b013200a400081fb031a0eac06c8103010605a40e440d98046036406880a3852e0b7204dc0090622119c3b68749072a397c0c280db06ee00a4000825518ea092406c40398012119c3b68749012600e4188839501b6035a01cc009025204b4049806708ce1db43a484970046478401c809b0146035e004809308ce1ddc38080cd93b64a7c47440a3801204a404980db0466100c1bb80348137002423387770e02274c94f88e08073002409681290046478404984670eda18740d586750cee00e411c80a3157500e604980090a56018c1e84023804600e41028009013623a2064c6c5034d00ae114802a80e3118c21180c2803b01c400e82c50199007600e86ab01de0324326829500ce3f5449c855101ae01d447740d788c225aa064c0e90011007600480710d56032400e80390c7e115c24b829b0f65032607680ef052a0324251913d01be18b411640c980121aac11480c900e2035c00b831301e60a6c70f40f38d56018403840ed8d5608a403883030552019c7134017835e005a06bc00900e2274c0e38aba819b2b0c4748427144902167b3846680eb08a40fe822480e3021425780d701621aac03380710452054c07780d517ee03241488e15019a1194326844d067e01d473086de819b002404d80cd0071035e00480d701d3026c0118ac313b611a447440d781ae021635580670109035e355806700e203bc7ea89390c9a11844b581fc80e3035c0388ac281af002406b89db023e23a206bc009092e036c34a80d7136603a43db87bd0f5a3d9c3548e630c3a3e344e940e99f0222d206bc00901d206fc0e687a50f2103560c68de8819b247c47440178052086425f84f109ee0a1c0798067002d03260e9818500ce390a061c20b00020dc200ac009002a06d205cc37110d201042dd40b398ea04f465240718012287c4ea82f501d201c2042c6ab044a060c0768e468047002404d8acc80130024042800900450176231821080130b2c0648009017202cc24c8f8f00b9002605980c3019a019c3248009019219143b58727058a15bc317805d0b4a1f8c95e80ad0366057410440cd8166035422780cd227a03741678001005240ec68f40d581660b1406a80b901ae032206ac0b30362035406481c300b9030e05984990186023422b91270ed61db43b78f4f0f5a1d943118981058a03ec05c81b102dd035e48e805c81370b2c01c81050582041404d80d708ce1dac05e82ec820b026c75c82cb011a041451181b1159e026c233876b026a2762082c2cb0136127c0af40d7840a026e04d82cb1169026e04d82cb11cd026e24f91270ee21e4c3b7808d037e0b2c47580890eca115c82489b0810f05240f1835a81070b2c004c0090082023434086830136062c0418ab50c52041472080d709ee021c08e82011c890416167817a81af18a4059818b1c620c4c3d789d502a22aaa041c09b01660104004808d059e0484041409b8082002404686810242035c167809b0107128c90280010105026e04d8a1d0012023414b80410d02035c06d82cf01361d24082893f037605ec08c8311010e1c7c554417b821200b208cc109088104163d68749059e18a43df810302120c44016844081af3e3420880cd017203244dc805c817f010c10e408782ce00dc27b821900b500de01b8e408107036c02092052066048c0eb82cf1c8200a401bc24b1acd00261678009008200dc0438d771ada188c3148001010602fc1658ab910d2041408c85b2810f002404380010232035a043c041010d04661148109106d035e084846301ad00de0208119006e13e45e78df5179a029c1268d06806f00dc08cc1970319035e015837081074464114845a801301040048579010600da057c0eb0899029e091812b02d5002602080a70012394a053c041014e00260aa814902ca13b42b5856702a60b1429f82fb04b2396411181070012067c76840a7849609346b98b571a41028e06d878c808302bc27781ab008206943d480a2810706940c64041835618cc05784ef0f52084c22d84a30146) (ReplayFast.packedGroup 6 0x28c503402f801a34ec024802f09ee00dc0f481f6806f12bc0c481f30946117c0928180801b003469d804b009e00dc0f9404f9a7600bc0f4820d0299012e0068d3b009307ec01bc1290492340a006c01700120054006852d05a20b5c03e81e103c60242006c015001a00dc0f7818d0092064c027404980060054006803703c601640c6817503de15e4257804b031a068c0244059802e00d416882e505ae1f8c505404f832a06442e982210c16030478f404b9d4600242568bb7009601640278cdf16d631943ba8089071a0e2c0528117054648ca027c0c1009e1c440594037806e358411e824b1c16010471840378116359c01b823d00823842045c009002a0e3c04581e1031a31d411e86b903460694110408b850e04a416e808b049609240208d1c81170b7467d824d008235aa00ac1d30029012607f82dc801b005c001800d060a022c6a88109009209340808cfa8117005c0048035001a0c14054824b0092018c06386fd0ee2119c5004049801201240c681a51c2a0b7470981290cea050c35c40499d46110413880411c620d1c12e400d8022356411e82491c0e040468c4003802e12bc170852d001a022c04c8003009206340088d59047a381c0d281a305b1012600b82e11ba6012404d809303e6027c093409b802e00240178c8d148e4a7c0f4846b08de142437d4049802e0b846e981fb027604a404f87d2805f074c4f34003802e0024170802f0006074c0708de2805f004411d823705b1000e00b80991bb20c2404d8c8d148e027409481f1045e079408a8113016a340c6f18d7d1b360124017813f0005026e00480171bb20c2404c80ad05c2025404b80f30d8e366c0a0809b0e16285409c811301ce1b9c39281b70aba079a04dc00901e61b1c6cd8dd9071e1bf43c980c700c60dbc28f819d014a07fc6be4099802e002405682e1022e41b4523870b0126026437e8793018e018c04d836f103e3764079851f033a1b1c1c780a51afa07fc6cd409b8012004416c8e1f0a3e0e3c032408b802e0034170852d015a12bc0428027011333640448cbb199601fc028824b046209246748cd3217e32e2042cccb047608dc2e9400d802e002405682e1062206e4014800d010a3364044ccbb060208f41188cd704b2334a042c01700120c440448093015a06e4170852d095e021423d848f010613dc0b54089802e0024523929f08d611bc9294085802e0024056831103720b8429684af00de020c049871b148e4a7c1bb930c80df12bc04280b5000a01bc02d4085800e046c045825502b1020e01481fb0022356412582491c4a03c468c400d802e0af40064027857a005a006c009015a0c440dc8029001a32ec125824919d203c465c400d8012005c25782e1015a14b418881b902e202c4006808309220e0c05a8171004e004436688fb0119009e0028de91ba6009c0b9854f1e11020e23c84a307ee075410c8011004d00362148171016212bc3608dd319b200340c68137016a04ac845884e80a305c405881b10ade18bc66c800d026e02d409580510d7e023203dc0f105b900e60c6802b805608a403840358596005a012c40707720b3200bc0250012119c7ac80170d2e0222012d111002d008e27c814e803b00240e980de802f005c00e82cf1585007601280350012008c3268017003a0a540778ac3158a09cc06d81b10c5e15bc33a87e3257a15c40b28a3d1aa500d600480250a3e005c5618a1f11c6036c4ea908d0e0a0192012c009004a005c011801d15862b1450f88e301b6020c78a89d50c3a054484683e115561c1c38580630e921eb43c9802d0c82040c1a38064804b002400b8023003a193414a8ac3158a238c317856f13aa1f8c95e85a5015a06cc0ae813304121cac3cc4017804a005c0118649010a01ec01a81650012119c3b580bd007101ee0b881d304a205dc0b6862f00f5021604280250292005c0b884b10af202c404d856904aa3d0c004849709661dc43c9876b017a034401c409b8012125c04284b30ed602f4012801704a2059401cc0231e2a10440418038810b009400b80230c92102401a825102ca1a34042808301ad0216012803502ca008c20480170c92094434683e30106002401281650046102400b864904a21a340e9857913b6054455882ad03fa03f406140358012005c01285650ade119c3b580bd006a00e64ed8a25211a23a201ac025002e008c01a8171016212c42b482550292020c7a18f14806b002401285790a3e01940428796802f00942bc8023003a00d400b803923ca2af473187770ee21c043c9809b019a02e4068c51f00c902e60338023081202e40318357044a051405480c6819b019c12881e7020d026e00e8035004600e48f28abd002e00940338d1f1c66102c72482510aca15a472383f7035100e60048017004a074c2bc80b1003a0c440008039157a398c3b6805b0e921c7c559403983a6000427b80130946019c5fc816a802f00d401281d3016200e40378001002e02843cd4039801200d4011801d23ca183455e403581620074012857903a603444ee8009003a119c3b887930eee1c043b68e8111d6008c0a89093253e019455980630126147c01684e90c821d8c55e4025801200e401a8185013237c40128cb2806b002401c809b08ce1dc43c987770e02008c00e803515a2277406d80651be204cc28f818d005a)) (q (ReplayFast.packedGroup 6 0xd451a4019806a2c4a00ac2c9002d003601a89f0801700d45004007806a240a002c03511790006005800500060ab40068067002a00040aa8007002e00d400a8ded0056118c06180630212467c6e88d81060a05fc452895f0faa24a2000c0090006002c0068067002a0004002803911f1005600481d301c24bfa006c00b003a001400182ad095e0034016864902a601b40128b1c801b00d400182ad000a002c046802b08c6030c07f810907c6351412180568017001400182ad0126002c0ed800d002a019c0468649005a03ac036802500e900560048017006a00ac23180c300c604241e88dd10396257c1418fd514850036004800b055a074c0708df1178a019c046840900a6002400b81d301c237c403382bf02e202c40ed812d088a00f41d7400b80fe0014156800780e20632002c00306ba0da4002800700160034046867508c206340fb8527002a030461d824d182d0056001800d011a1184340867502a6019c29c857f06d20d741b38005000e002c0c680151f4e085c16886710a3e12bc1f1810f0076038c00c80650af226740864019801200d43c88797017a3d9c09c8467121900566638241199d0036001836906ba0014003800b001a063461e400d801200d400b8003001a118429c836906ba001400e8007001602541b3851f095e06347ce88f903ee2f347d385790d8e061c0538df300ca369435f879920ca006c39e8d8102fa0c1a006c00900060d7400280070016058c0c688f8801700d4004851f0aa202340e58497096e1dc43c980650af20e3c47c81a5033648b411e8d62800f009c001800506ba02c4274800700160234340867500aa0034644400b80060d7400280b109d2001c0c68c92800f00d4004851f0aa202340e585bf192607640d2819b0af248b411e8c78800b005c1648009006a024c001851f055a001400385510a8a3fac0e58497096e28243b8879300d203d42d2848b0702002c3ed88bd062a044448b400b806a00240568eb9140d001e0c68005801200d4049800306ce0d741b4851f055a12bc0ed8005121a125c25b8a090ee21e4c07a8485070244f4075815b12121134020812900f202343564005806a005c0ed80050126000c1b383690a3e0ab400583ed1466001c24585510a8a02340e5831502521394075810f04f61e52005c009006a169403487971ece1bfc233929f1401001e002800306ce0da415684af0bca28cc0038017001200d40498a09015a24a402389bb02523ae435f8a06800f00d40ed81cb00f202ba002c017001200d4049800306ce147c0548fa7018a282437c8701121a072c43f80bd0f324314394855102c2290c005864d0ade259c033818d1799000e00c82ad08c600141b680ff006a000c00c82ad08c600141b6836b00e601b400381530aa6147c89e838902620fdc24985a5121a242422781bc800f0684094810905b9001601a800900320ab40018015000a024c01f805d00c60f444864005802a059c1138019055a0014038805b019d001600c84f1041e042c0028007071200c200ac0190006128c06e8015005200841c492cf03ea0fdc115824700de0a1a010c0350012024c00c83231f1a118c00187db121a01041e880630041006600b800300920af405884e90031012600b80350012000c02482c9005207ac89e8aeb1bb101260018009006a010c046890d0c1a04a409689090a620b72021c0171bd20b240f58d6d047a092c70a80411c9100de00481d301c201fc6f14015802a00da00cc009006a006201bc1d303a2378a00cc9090c1a2432009c3e51bcd00361208c90800700240068013003204a40da8029000600460798c8c800700240068013003204a40da80290006077c00880590085004609480108033005c009800d0032005401481eb03be00dc16b80430023004411d8237010a182418c40438012387c711838f193900de0048389259e0bec0088a63003e0fa200cc0091bc6340c070802901e63234050823f049a37246f3804d10020dba009c0170012003425684af03a607b40f886c700522eec6ec8c8d1b360c2404a8097071a0e2c0a080131a064b3c1c4800f006e045c15180190dc602a4055870704563d1418980e501a500de1c492cf1a0602c412a802f932609346f34019802e12b408b872905464bb2009c00d03a607b45de84f9095e029a007cd9b0c0a370a006c4af001a003c00984f7014e00da007c02f002a0034001800f050e04a402c80190916010c00880488033000c0078059050e04a4049802f002a003402580190152004451f811705f50066351801907d5012e257800f050e000c02c852d0e3600bc0c681250252005400683dd009e086c05b82fb0096117c370826909f6184c310830080970914025404f806a000c00780590a5a00bc0c682870252003401f8015095e0124030824f00be1704401800b02f2113422f804b835e01c2024cd5904923462021c22b07ce00662a181af086a13ec370400f802e00d401b8123005e00540f0800d0006003c00c8083051227fa00cc48b045613a405f400f805e063401b812b001a048c00a81e1028e0064024800f07ba13a402180bf041e01c2007c04315061a8c00780be8093005c01a802f002a00340018011010603dc17287fd1236282a00cc043095e124412a81f90876101c05f83e70032084201bc02f0006063400480351d72) (q (ReplayFast.packedGroup 4 0x1c0128004800f00041148003006e02ec0ab8b6f19962db4675818d00ce023414b8cd7003a336400f8b5300ee001c00c8455123a00ac028801a80030054000800f044a0024014801704761102004c009011a00041128011002619d42208017801e108c0c640138002089400940118012023400082250022004e26b80130012019c046864900020894007824b1c26063422589a680270004112801309ae00240468067001e00546b58d51004e08d422581711a920974043818d0196077414981cf0445004e0098d6b049a33ea009c24b04923472008c67900f500260008225001e00540088d6d0012092c81d8e4901e2347a004c001044a00540078011001235b4125903b047a392468f8e1500d6050a004c001044a010c004401183d6052c0148008801f00440008015044a2efc6f48bbd00ce023400b80230d76004c0f9800f005213e40538d0323ca00ba009c56b0d8e09440094023800208946f4808d00ce19240bb80230025005e5de8bbf03d202046cd86bb1016374a008c001002a08945df8de9177a019c0468011013a00b4047871b038a1aec2a48681002d00b60088129177a2efc0f28d9b1016374c06485490d0200ca008c1fb0052004200bc045002d0026531800880571994004402593060022010c4970011007618280168037) (ReplayFast.packedGroup 0 0x1c0058001000e08a4001800d00020084259876b0e9a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31266 : (runProg 6 (evenMask 217) (s31266,get4 s31266 0) p31266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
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
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h30 h40 h64 h76 h78 h80 h87 h90 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31266 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4412 u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1166,(R (R (R Z5579 u87 87) u112 112) u126 126),Z1166,Z1166⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6698 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2887,(R (R Z7722 u40 40) u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4704 u112 112) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1417 26),(R Z5744 u112 112),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u109 Z2320 109),Z6960,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3096⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5293 u79 79) u112 112),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u96 96),(R Z5831 u112 112),(R (R (R Z1623 u79 79) u87 87) u96 96),(R (R (R Z1623 u79 79) u87 87) u96 96)⟩,⟨Z2574,(R Z7215 u24 24),Z2574,Z2574⟩,Z3399⟩,⟨⟨Z999,(R Z5465 u96 96),Z999,Z999⟩,⟨(R u109 Z1930 109),Z6298,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2750,(R (R Z7511 u24 24) u64 64),Z2750,Z2750⟩,Z3794⟩⟩,⟨⟨⟨Z35,(R Z4516 u96 96),Z35,Z35⟩,⟨(R Z1302 u90 90),(R Z5668 u96 96),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2212 43),(R Z6787 u40 40),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2958,(R Z7803 u40 40),Z2958,Z2958⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z5203 u79 79) u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u30 Z1471 30),(R Z5764 u96 96),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u109 Z2360 109),Z7013,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 Z664 109),(R Z5333 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1771,(R Z5854 u112 112),Z1771,Z1771⟩,⟨Z2633,(R Z7289 u64 64),Z2633,Z2633⟩,Z3519⟩,⟨⟨Z1031,Z5493,Z1031,Z1031⟩,⟨Z1975,Z6406,Z1975,Z1975⟩,⟨(R Z2785 u126 126),(R Z7575 u24 24),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4574 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 (R u26 Z1320 26) 30),(R Z5699 u112 112),(R u30 (R u26 Z1320 26) 30),(R u30 (R u26 Z1320 26) 30)⟩,⟨(R u107 Z2235 107),(R Z6838 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3007 43),(R Z7838 u40 40),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u8 Z354 8),(R Z5247 u79 79),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u30 Z1523 30),(R (R Z5780 u96 96) u112 112),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u113 Z2507 113),(R Z7089 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3246⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5377 u96 96) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1830 107),(R Z5984 u24 24),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2666,(R Z7432 u24 24),Z2666,Z2666⟩,Z3635⟩,⟨⟨(R Z1090 u87 87),(R Z5534 u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1993,(R Z6474 u24 24),Z1993,Z1993⟩,⟨Z2830,(R Z7633 u24 24),Z2830,Z2830⟩,(R Z4196 u79 79)⟩⟩,⟨⟨⟨Z139,Z4636,Z139,Z139⟩,⟨Z1393,Z5718,Z1393,Z1393⟩,⟨(R u107 Z2276 107),(R Z6882 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 Z503 78),(R (R Z5271 u79 79) u96 96),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1580,Z5801,Z1580,Z1580⟩,⟨(R u49 Z2525 49),(R Z7157 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3318⟩,⟨⟨Z959,(R Z5415 u126 126),Z959,Z959⟩,⟨Z1877,(R Z6098 u64 64),Z1877,Z1877⟩,⟨(R u49 Z2688 49),(R Z7468 u40 40),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3715⟩,⟨⟨Z1124,(R Z5556 u87 87),Z1124,Z1124⟩,⟨Z2038,(R Z6606 u40 40),Z2038,Z2038⟩,⟨Z2871,(R (R Z7673 u24 24) u40 40),Z2871,Z2871⟩,(R Z4276 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4473 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1171 u24 24),(R Z5585 u87 87),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2155,(R Z6710 u64 64),Z2155,Z2155⟩,⟨Z2891,(R Z7747 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z232 65),(R Z4722 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1424 26),(R Z5750 u126 126),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2324 109),(R Z6972 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3100⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5301 u79 79) u126 126),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5837 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2588 49),Z7238,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3463⟩,⟨⟨Z1009,(R Z5469 u96 96),Z1009,Z1009⟩,⟨Z1949,Z6310,Z1949,Z1949⟩,⟨Z2757,(R Z7552 u40 40),Z2757,Z2757⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4540,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u30 (R u26 Z1308 26) 30),Z5677,(R u30 (R u26 Z1308 26) 30),(R u30 (R u26 Z1308 26) 30)⟩,⟨(R u43 Z2222 43),(R Z6800 u40 40),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u26 Z2965 26),(R Z7811 u64 64),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z300,(R (R Z5212 u79 79) u96 96),Z300,Z300⟩,⟨Z1506,(R Z5768 u96 96),Z1506,Z1506⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7022 u40 40),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z5338 u87 87) u126 126),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1778,(R Z5860 u126 126),Z1778,Z1778⟩,⟨Z2647,(R Z7405 u40 40),Z2647,Z2647⟩,Z3540⟩,⟨⟨Z1036,(R (R Z5501 u112 112) u126 126),Z1036,Z1036⟩,⟨Z1981,Z6430,Z1981,Z1981⟩,⟨Z2794,Z7584,Z2794,Z2794⟩,Z3866⟩⟩,⟨⟨⟨Z88,(R (R Z4582 u96 96) u126 126),Z88,Z88⟩,⟨(R u30 (R u26 Z1324 26) 30),(R Z5705 u126 126),(R u30 (R u26 Z1324 26) 30),(R u30 (R u26 Z1324 26) 30)⟩,⟨(R u107 Z2239 107),(R Z6857 u40 40),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3031 107),(R (R Z7842 u40 40) u64 64),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R Z5256 u79 79) u126 126),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨(R u30 (R u26 Z1530 26) 30),(R (R Z5784 u96 96) u126 126),(R u30 (R u26 Z1530 26) 30),(R u30 (R u26 Z1530 26) 30)⟩,⟨(R u113 Z2511 113),(R Z7110 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3258⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5381 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1858 u40 40),Z6044,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2670,(R Z7438 u40 40),Z2670,Z2670⟩,Z3672⟩,⟨⟨Z1095,(R (R Z5540 u87 87) u126 126),Z1095,Z1095⟩,⟨(R Z2017 u40 40),(R Z6482 u24 24),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R Z2837 u87 87),(R (R Z7646 u24 24) u40 40),(R Z2837 u87 87),(R Z2837 u87 87)⟩,(R Z4212 u79 79)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4668 u126 126),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1398,Z5724,Z1398,Z1398⟩,⟨(R u45 Z2300 45),(R Z6905 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5275 u79 79) u96 96) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1584,Z5806,Z1584,Z1584⟩,⟨(R u49 Z2531 49),(R Z7161 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3328⟩,⟨⟨Z972,(R (R Z5421 u87 87) u96 96),Z972,Z972⟩,⟨Z1882,Z6138,Z1882,Z1882⟩,⟨(R u113 Z2713 113),(R Z7476 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3756⟩,⟨⟨Z1131,(R Z5563 u87 87),Z1131,Z1131⟩,⟨Z2046,Z6634,Z2046,Z2046⟩,⟨Z2875,(R (R (R Z7677 u24 24) u40 40) u64 64),Z2875,Z2875⟩,(R Z4308 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4480,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(R Z5658 u112 112),(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,⟨Z2178,(R Z6736 u24 24),Z2178,Z2178⟩,⟨(R u113 Z2924 113),(R Z7755 u40 40),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z244,(R Z4730 u126 126),Z244,Z244⟩,⟨(R u76 Z1447 76),(R (R Z5756 u96 96) u112 112),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2328 109),(R Z6980 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3104⟩,⟨⟨Z618,(R (R Z5308 u79 79) u126 126),Z618,Z618⟩,⟨Z1731,Z5842,Z1731,Z1731⟩,⟨(R u113 Z2605 113),(R Z7247 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3488⟩,⟨⟨Z1020,Z5475,Z1020,Z1020⟩,⟨(R Z1964 u40 40),(R Z6346 u64 64),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2770,(R Z7565 u64 64),Z2770,Z2770⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4552,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 (R u26 Z1312 26) 30),Z5687,(R u30 (R u26 Z1312 26) 30),(R u30 (R u26 Z1312 26) 30)⟩,⟨(R u107 Z2226 107),(R Z6817 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2994 u90 90) u126 126),(R Z7821 u40 40),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z5223 u79 79) u87 87),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1513 u94 94),(R (R Z5772 u96 96) u126 126),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7030 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R Z5361 u126 126),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1782,(R (R Z5866 u112 112) u126 126),Z1782,Z1782⟩,⟨Z2652,(R Z7417 u40 40),Z2652,Z2652⟩,Z3578⟩,⟨⟨Z1041,(R Z5521 u87 87),Z1041,Z1041⟩,⟨Z1985,(R Z6446 u64 64),Z1985,Z1985⟩,⟨Z2807,(R Z7612 u40 40),Z2807,Z2807⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4588 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1360,(R Z5709 u96 96),Z1360,Z1360⟩,⟨(R u43 Z2244 43),(R Z6863 u40 40),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3041 107),(R Z7850 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z459,(R Z5262 u79 79),Z459,Z459⟩,⟨Z1572,(R (R Z5788 u96 96) u126 126),Z1572,Z1572⟩,⟨(R u113 Z2515 113),(R (R Z7117 u24 24) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3263⟩,⟨⟨Z922,Z5394,Z922,Z922⟩,⟨Z1864,(R Z6056 u24 24),Z1864,Z1864⟩,⟨Z2674,(R Z7447 u40 40),Z2674,Z2674⟩,Z3683⟩,⟨⟨(R u30 Z1103 30),(R (R Z5544 u87 87) u96 96),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2022,Z6506,Z2022,Z2022⟩,⟨(R (R Z2863 u24 24) u40 40),(R (R Z7651 u24 24) u64 64),(R (R Z2863 u24 24) u40 40),(R (R Z2863 u24 24) u40 40)⟩,(R Z4224 u79 79)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4684,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1404,Z5735,Z1404,Z1404⟩,⟨(R u45 Z2311 45),Z6935,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3083⟩,⟨⟨(R u107 Z554 107),(R Z5282 u79 79),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1588,(R Z5814 u126 126),Z1588,Z1588⟩,⟨(R u113 Z2551 113),(R Z7171 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3372⟩,⟨⟨Z986,(R Z5444 u96 96),Z986,Z986⟩,⟨Z1887,Z6156,Z1887,Z1887⟩,⟨(R u113 Z2720 113),Z7484,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3761⟩,⟨⟨Z1140,(R (R Z5570 u87 87) u126 126),Z1140,Z1140⟩,⟨Z2078,(R Z6652 u64 64),Z2078,Z2078⟩,⟨Z2879,(R (R Z7684 u24 24) u64 64),Z2879,Z2879⟩,(R Z4332 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4505 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z1255 26),(R Z5664 u96 96),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2203,(R Z6758 u40 40),Z2203,Z2203⟩,⟨(R u113 Z2937 113),Z7764,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z5198 u79 79) u96 96),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R (R Z1461 u90 90) u96 96),(R Z5760 u96 96),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u45 Z2332 45),(R Z6995 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5317 u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1756,Z5849,Z1756,Z1756⟩,⟨(R u113 Z2616 113),(R Z7266 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3496⟩,⟨⟨Z1027,(R Z5486 u126 126),Z1027,Z1027⟩,⟨(R Z1969 u40 40),Z6374,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2779,(R Z7571 u24 24),Z2779,Z2779⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4566 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1316 26),(R Z5693 u112 112),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2230 107),(R Z6825 u24 24),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2998 u90 90) u126 126),(R Z7832 u64 64),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R Z5230 u79 79) u87 87) u112 112),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1517 u94 94),(R Z5776 u96 96),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7047 u40 40),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3239⟩,⟨⟨(R Z749 u16 16),Z5372,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1818 107),(R Z5871 u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2662,(R Z7426 u24 24),Z2662,Z2662⟩,Z3617⟩,⟨⟨Z1076,(R (R Z5527 u87 87) u112 112),Z1076,Z1076⟩,⟨Z1989,(R Z6466 u24 24),Z1989,Z1989⟩,⟨Z2818,(R (R Z7622 u40 40) u64 64),Z2818,Z2818⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4614 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1387,(R Z5713 u96 96),Z1387,Z1387⟩,⟨(R u43 Z2250 43),(R Z6872 u40 40),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3047⟩,⟨⟨(R u78 Z492 78),(R Z5267 u79 79),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1576,(R Z5794 u126 126),Z1576,Z1576⟩,⟨(R u113 Z2519 113),(R Z7146 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨⟨(R Z933 u90 90),Z5405,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1873,(R Z6078 u40 40),Z1873,Z1873⟩,⟨Z2679,(R Z7462 u40 40),Z2679,Z2679⟩,Z3707⟩,⟨⟨(R u30 Z1113 30),(R (R Z5548 u87 87) u96 96),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2029,(R Z6546 u40 40),Z2029,Z2029⟩,⟨Z2867,(R (R Z7667 u24 24) u40 40),Z2867,Z2867⟩,(R Z4244 u79 79)⟩⟩,⟨⟨⟨Z194,Z4692,Z194,Z194⟩,⟨Z1412,Z5740,Z1412,Z1412⟩,⟨(R u109 Z2315 109),(R Z6945 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3091⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5288 u79 79),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1592,Z5825,Z1592,Z1592⟩,⟨(R u113 Z2555 113),Z7194,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3392⟩,⟨⟨Z992,Z5453,Z992,Z992⟩,⟨(R u45 Z1892 45),Z6182,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2734,(R Z7489 u24 24),Z2734,Z2734⟩,Z3765⟩,⟨⟨(R Z1146 u94 94),(R (R Z5575 u87 87) u126 126),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R (R Z2099 u72 72) u112 112),(R (R Z6672 u40 40) u64 64),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2883,Z7695,Z2883,Z2883⟩,(R (R Z4382 u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4414 u87 87) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1167,(R (R Z5580 u87 87) u112 112),Z1167,Z1167⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6700 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2888,(R Z7731 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z226 65),Z4712,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1418,(R (R Z5745 u112 112) u126 126),Z1418,Z1418⟩,⟨(R u109 Z2321 109),(R Z6965 u40 40),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3097⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R (R Z5296 u79 79) u126 126),(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R (R Z1624 u79 79) u87 87),(R Z5833 u126 126),(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,⟨Z2575,(R (R Z7232 u24 24) u40 40),Z2575,Z2575⟩,Z3412⟩,⟨⟨Z1003,(R Z5466 u96 96),Z1003,Z1003⟩,⟨(R u109 Z1931 109),(R Z6302 u24 24),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2751,(R Z7525 u40 40),Z2751,Z2751⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4520,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1304 u90 90),(R Z5669 u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2213 43),(R Z6792 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u26 Z2959 26),(R Z7804 u40 40),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u78 Z291 78),(R Z5205 u79 79),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u30 Z1475 30),(R Z5765 u96 96),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7015 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z5334 u87 87),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1772,(R (R Z5855 u112 112) u126 126),Z1772,Z1772⟩,⟨Z2640,(R Z7292 u64 64),Z2640,Z2640⟩,Z3521⟩,⟨⟨Z1032,(R Z5497 u126 126),Z1032,Z1032⟩,⟨Z1976,Z6410,Z1976,Z1976⟩,⟨(R Z2786 u126 126),(R Z7576 u24 24),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4576 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1321 26),(R (R Z5700 u112 112) u126 126),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2236 107),(R Z6842 u40 40),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3009 43),(R (R Z7839 u40 40) u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R (R Z5248 u79 79) u96 96),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u30 (R u26 Z1524 26) 30),(R (R (R Z5781 u96 96) u112 112) u126 126),(R u30 (R u26 Z1524 26) 30),(R u30 (R u26 Z1524 26) 30)⟩,⟨(R u113 Z2508 113),(R Z7094 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3250⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5378 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1833,Z6022,Z1833,Z1833⟩,⟨Z2667,(R (R Z7433 u24 24) u64 64),Z2667,Z2667⟩,Z3641⟩,⟨⟨(R Z1091 u87 87),(R Z5536 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1994,(R Z6476 u24 24),Z1994,Z1994⟩,⟨Z2834,(R (R Z7637 u24 24) u40 40),Z2834,Z2834⟩,(R (R Z4200 u79 79) u87 87)⟩⟩,⟨⟨⟨Z141,Z4640,Z141,Z141⟩,⟨Z1394,(R Z5720 u112 112),Z1394,Z1394⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6883 u64 64),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R Z3074 u64 64)⟩,⟨⟨Z512,(R (R (R Z5272 u79 79) u96 96) u112 112),Z512,Z512⟩,⟨Z1581,(R Z5802 u112 112),Z1581,Z1581⟩,⟨(R u49 Z2526 49),(R Z7158 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3321⟩,⟨⟨Z960,Z5416,Z960,Z960⟩,⟨Z1878,(R Z6100 u64 64),Z1878,Z1878⟩,⟨(R u49 Z2694 49),(R Z7473 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3716⟩,⟨⟨Z1125,(R (R Z5557 u87 87) u126 126),Z1125,Z1125⟩,⟨Z2041,Z6624,Z2041,Z2041⟩,⟨Z2872,(R (R Z7674 u24 24) u40 40),Z2872,Z2872⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4474 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1173 u24 24),(R (R Z5586 u87 87) u126 126),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2175,(R Z6712 u64 64),Z2175,Z2175⟩,⟨Z2892,(R Z7748 u40 40),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z233 65),(R Z4724 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1426 26),(R Z5753 u96 96),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u109 Z2325 109),(R Z6975 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3101⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R (R Z5304 u79 79) u112 112),(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5839,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2602 113),Z7240,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3464⟩,⟨⟨Z1016,(R Z5470 u96 96),Z1016,Z1016⟩,⟨Z1950,Z6320,Z1950,Z1950⟩,⟨Z2759,(R (R Z7556 u40 40) u64 64),Z2759,Z2759⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4544,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1309 26),(R Z5678 u126 126),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2223 43),(R Z6805 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2975,(R Z7814 u64 64),Z2975,Z2975⟩⟩,⟨⟨(R u8 Z305 8),(R (R Z5217 u79 79) u112 112),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1507,(R (R Z5769 u96 96) u112 112),Z1507,Z1507⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7023 u40 40),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3211⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z5339 u87 87),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1779,Z5861,Z1779,Z1779⟩,⟨Z2648,(R Z7410 u64 64),Z2648,Z2648⟩,Z3543⟩,⟨⟨Z1038,(R Z5506 u126 126),Z1038,Z1038⟩,⟨Z1982,Z6434,Z1982,Z1982⟩,⟨Z2795,(R Z7587 u64 64),Z2795,Z2795⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4584 u96 96) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u30 (R u26 Z1325 26) 30),Z5706,(R u30 (R u26 Z1325 26) 30),(R u30 (R u26 Z1325 26) 30)⟩,⟨(R u107 Z2240 107),Z6858,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3033 107),(R Z7845 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5257 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 (R u26 Z1532 26) 30),(R Z5785 u96 96),(R u30 (R u26 Z1532 26) 30),(R u30 (R u26 Z1532 26) 30)⟩,⟨(R u113 Z2512 113),(R (R Z7112 u24 24) u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3260⟩,⟨⟨Z883,(R Z5385 u112 112),Z883,Z883⟩,⟨(R Z1859 u40 40),Z6046,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2671,Z7440,Z2671,Z2671⟩,Z3679⟩,⟨⟨(R u30 Z1100 30),(R Z5541 u87 87),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R Z2018 u40 40),(R Z6486 u24 24),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R Z2838 u87 87),(R Z7647 u24 24),(R Z2838 u87 87),(R Z2838 u87 87)⟩,(R (R Z4214 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4676 u112 112),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1399,(R Z5727 u112 112),Z1399,Z1399⟩,⟨(R u45 Z2301 45),Z6913,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3079⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z5276 u79 79) u96 96),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1585,(R Z5808 u112 112),Z1585,Z1585⟩,⟨(R u49 Z2532 49),(R (R Z7162 u40 40) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3337⟩,⟨⟨(R Z983 u87 87),(R (R Z5426 u87 87) u112 112),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1884,(R Z6145 u40 40),Z1884,Z1884⟩,⟨(R u113 Z2714 113),(R Z7477 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3758⟩,⟨⟨Z1133,(R (R Z5564 u87 87) u126 126),Z1133,Z1133⟩,⟨Z2047,Z6638,Z2047,Z2047⟩,⟨Z2876,(R Z7678 u24 24),Z2876,Z2876⟩,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4484,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u96 96),(R Z5661 u126 126),(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,⟨Z2195,(R Z6742 u40 40),Z2195,Z2195⟩,⟨(R u113 Z2928 113),(R Z7757 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z247,(R Z4732 u126 126),Z247,Z247⟩,⟨Z1448,(R Z5757 u96 96),Z1448,Z1448⟩,⟨Z2329,(R (R Z6981 u24 24) u64 64),Z2329,Z2329⟩,Z3105⟩,⟨⟨(R u45 Z631 45),(R (R Z5310 u79 79) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1742,(R (R Z5845 u112 112) u126 126),Z1742,Z1742⟩,⟨(R u113 Z2612 113),(R Z7251 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3489⟩,⟨⟨Z1021,(R Z5479 u126 126),Z1021,Z1021⟩,⟨(R Z1965 u40 40),(R Z6348 u64 64),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2772,(R Z7566 u64 64),Z2772,Z2772⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4556 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u30 (R u26 Z1313 26) 30),(R Z5688 u112 112),(R u30 (R u26 Z1313 26) 30),(R u30 (R u26 Z1313 26) 30)⟩,⟨(R u107 Z2227 107),(R Z6819 u24 24),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2995 u90 90) u126 126),(R (R Z7822 u40 40) u64 64),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨Z320,(R (R Z5224 u79 79) u87 87),Z320,Z320⟩,⟨(R Z1514 u94 94),(R Z5773 u96 96),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7033 u64 64),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z746 u16 16),Z5362,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1784,(R Z5867 u112 112),Z1784,Z1784⟩,⟨Z2659,Z7419,Z2659,Z2659⟩,Z3613⟩,⟨⟨Z1042,(R (R Z5522 u87 87) u96 96),Z1042,Z1042⟩,⟨Z1986,(R Z6448 u64 64),Z1986,Z1986⟩,⟨Z2808,(R Z7617 u64 64),Z2808,Z2808⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4604 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1362,(R Z5710 u96 96),Z1362,Z1362⟩,⟨(R u43 Z2245 43),(R Z6868 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3042 107),(R Z7851 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z5263 u79 79) u112 112),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1573,Z5790,Z1573,Z1573⟩,⟨(R u113 Z2516 113),(R Z7122 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3295⟩,⟨⟨(R Z930 u90 90),(R Z5395 u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1866,Z6058,Z1866,Z1866⟩,⟨Z2675,Z7449,Z2675,Z2675⟩,Z3684⟩,⟨⟨(R u30 Z1104 30),(R (R Z5545 u87 87) u96 96),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2025,Z6526,Z2025,Z2025⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z7661 u24 24) u40 40),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,(R Z4232 u79 79)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4686 u126 126),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1409,(R Z5736 u126 126),Z1409,Z1409⟩,⟨(R u45 Z2312 45),Z6938,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3085⟩,⟨⟨(R u107 Z558 107),(R (R Z5283 u79 79) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1589,Z5815,Z1589,Z1589⟩,⟨(R u113 Z2552 113),(R Z7172 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3375⟩,⟨⟨(R Z988 u87 87),Z5447,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1888,(R Z6166 u64 64),Z1888,Z1888⟩,⟨(R u113 Z2725 113),(R Z7485 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3762⟩,⟨⟨(R Z1142 u94 94),(R Z5571 u87 87),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2081,(R Z6658 u40 40),Z2081,Z2081⟩,⟨Z2880,(R (R Z7686 u24 24) u64 64),Z2880,Z2880⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4506 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1292,(R Z5665 u96 96),Z1292,Z1292⟩,⟨Z2204,(R Z6781 u24 24),Z2204,Z2204⟩,⟨Z2942,(R Z7765 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z272 u14 14),(R Z5200 u79 79),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1466,(R Z5761 u96 96),Z1466,Z1466⟩,⟨(R u45 Z2334 45),(R Z7000 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5325 u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1768,(R Z5850 u126 126),Z1768,Z1768⟩,⟨(R u113 Z2617 113),(R Z7271 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3498⟩,⟨⟨Z1028,Z5488,Z1028,Z1028⟩,⟨Z1970,(R Z6398 u64 64),Z1970,Z1970⟩,⟨(R Z2781 u126 126),(R (R Z7572 u24 24) u40 40),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4568 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z1317 26),(R Z5696 u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2232 107),(R Z6827 u24 24),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2999,(R Z7833 u40 40),Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R (R Z5232 u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1518,(R (R Z5777 u96 96) u126 126),Z1518,Z1518⟩,⟨(R u49 Z2495 49),(R Z7076 u40 40),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3241⟩,⟨⟨Z750,(R Z5374 u96 96),Z750,Z750⟩,⟨(R u107 Z1819 107),(R Z5872 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2663,(R (R Z7428 u24 24) u40 40),Z2663,Z2663⟩,Z3618⟩,⟨⟨Z1077,(R (R Z5530 u87 87) u126 126),Z1077,Z1077⟩,⟨Z1990,(R (R Z6469 u24 24) u40 40),Z1990,Z1990⟩,⟨Z2819,(R Z7626 u64 64),Z2819,Z2819⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4616 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1389,(R Z5714 u96 96),Z1389,Z1389⟩,⟨(R u107 Z2270 107),(R (R Z6873 u40 40) u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3052⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R (R Z5268 u79 79) u96 96),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1577,Z5795,Z1577,Z1577⟩,⟨(R u113 Z2521 113),Z7149,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R Z934 u90 90),(R Z5408 u112 112),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1874,Z6086,Z1874,Z1874⟩,⟨Z2680,Z7463,Z2680,Z2680⟩,Z3708⟩,⟨⟨Z1114,(R (R (R Z5549 u87 87) u96 96) u126 126),Z1114,Z1114⟩,⟨Z2032,Z6556,Z2032,Z2032⟩,⟨Z2868,(R Z7669 u24 24),Z2868,Z2868⟩,(R (R Z4246 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4696 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1413,(R Z5741 u126 126),Z1413,Z1413⟩,⟨(R u109 Z2316 109),(R Z6953 u40 40),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3093⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z5289 u79 79),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1611,(R Z5826 u126 126),Z1611,Z1611⟩,⟨(R u113 Z2556 113),(R Z7196 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3393⟩,⟨⟨Z993,(R Z5454 u96 96),Z993,Z993⟩,⟨(R u109 Z1918 109),Z6190,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2742,(R Z7502 u24 24),Z2742,Z2742⟩,Z3769⟩,⟨⟨(R Z1147 u94 94),(R Z5576 u87 87),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z6686 u64 64),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2884,(R Z7696 u64 64),Z2884,Z2884⟩,(R (R Z4384 u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4416 u87 87) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1169 u24 24),(R (R Z5582 u87 87) u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6706 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2889,(R Z7732 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u65 Z227 65),(R Z4714 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1420,(R Z5748 u126 126),Z1420,Z1420⟩,⟨(R u109 Z2322 109),Z6967,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3098⟩,⟨⟨(R u76 Z605 76),(R (R Z5298 u79 79) u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u30 Z1626 30),(R Z5835 u126 126),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u49 Z2576 49),(R Z7234 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3460⟩,⟨⟨Z1004,(R Z5467 u96 96),Z1004,Z1004⟩,⟨Z1939,(R Z6304 u24 24),Z1939,Z1939⟩,⟨Z2754,Z7541,Z2754,Z2754⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4524,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1305 u90 90),(R (R Z5670 u96 96) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2214 43),(R Z6794 u24 24),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u26 Z2962 26),(R Z7806 u40 40),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z5206 u79 79) u126 126),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1503,(R (R Z5766 u96 96) u126 126),Z1503,Z1503⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7016 u40 40),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R (R Z5335 u87 87) u112 112),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1774,(R Z5858 u126 126),Z1774,Z1774⟩,⟨Z2645,(R Z7399 u24 24),Z2645,Z2645⟩,Z3524⟩,⟨⟨Z1033,Z5498,Z1033,Z1033⟩,⟨Z1979,Z6422,Z1979,Z1979⟩,⟨Z2787,(R (R Z7577 u24 24) u64 64),Z2787,Z2787⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4578 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z1322 26),(R Z5701 u112 112),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2237 107),Z6843,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3018 43),(R Z7840 u40 40),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R Z5253 u79 79) u112 112),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨(R u30 (R u26 Z1526 26) 30),(R (R Z5782 u96 96) u112 112),(R u30 (R u26 Z1526 26) 30),(R u30 (R u26 Z1526 26) 30)⟩,⟨(R u113 Z2509 113),(R Z7101 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3252⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5379 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1837,(R Z6026 u64 64),Z1837,Z1837⟩,⟨Z2668,Z7434,Z2668,Z2668⟩,Z3654⟩,⟨⟨Z1093,(R (R Z5537 u87 87) u112 112),Z1093,Z1093⟩,⟨Z1995,(R Z6478 u24 24),Z1995,Z1995⟩,⟨(R Z2835 u87 87),(R Z7641 u24 24),(R Z2835 u87 87),(R Z2835 u87 87)⟩,(R Z4206 u79 79)⟩⟩,⟨⟨⟨(R u8 Z154 8),(R Z4644 u126 126),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1395,Z5722,Z1395,Z1395⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z6895 u40 40),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u43 Z525 43),(R (R Z5273 u79 79) u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1582,Z5804,Z1582,Z1582⟩,⟨(R u49 Z2528 49),(R Z7159 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3322⟩,⟨⟨Z970,(R Z5417 u126 126),Z970,Z970⟩,⟨Z1879,Z6112,Z1879,Z1879⟩,⟨(R u113 Z2708 113),(R Z7474 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3733⟩,⟨⟨Z1127,(R Z5558 u87 87),Z1127,Z1127⟩,⟨Z2043,(R Z6628 u64 64),Z2043,Z2043⟩,⟨Z2873,(R (R Z7675 u24 24) u40 40),Z2873,Z2873⟩,(R Z4296 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4475 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1240,(R Z5653 u96 96),Z1240,Z1240⟩,⟨Z2176,(R Z6725 u40 40),Z2176,Z2176⟩,⟨Z2893,(R Z7753 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z237 65),Z4726,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1428 26),(R Z5754 u96 96),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2326 109),(R (R Z6976 u24 24) u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3102⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R (R (R Z5305 u79 79) u112 112) u126 126),(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5840,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2603 113),(R Z7242 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3465⟩,⟨⟨Z1018,(R (R Z5471 u96 96) u126 126),Z1018,Z1018⟩,⟨Z1961,Z6334,Z1961,Z1961⟩,⟨Z2763,(R Z7560 u64 64),Z2763,Z2763⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4546 u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1310 26),(R Z5682 u112 112),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2224 43),(R Z6806 u24 24),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2986,(R Z7817 u64 64),Z2986,Z2986⟩⟩,⟨⟨(R u8 Z308 8),(R Z5219 u79 79),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1509,(R Z5770 u96 96),Z1509,Z1509⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7024 u40 40),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z5353 u96 96),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1780,(R Z5862 u126 126),Z1780,Z1780⟩,⟨Z2650,(R Z7411 u24 24),Z2650,Z2650⟩,Z3572⟩,⟨⟨Z1039,Z5507,Z1039,Z1039⟩,⟨Z1983,Z6438,Z1983,Z1983⟩,⟨Z2796,(R Z7606 u40 40),Z2796,Z2796⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4585 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u30 (R u26 Z1326 26) 30),(R Z5707 u126 126),(R u30 (R u26 Z1326 26) 30),(R u30 (R u26 Z1326 26) 30)⟩,⟨(R u107 Z2241 107),Z6860,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3035 107),(R Z7847 u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5258 u79 79) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1534 30),(R (R Z5786 u96 96) u126 126),(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u113 Z2513 113),(R Z7113 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3261⟩,⟨⟨Z906,Z5387,Z906,Z906⟩,⟨(R Z1862 u40 40),Z6050,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2672,Z7442,Z2672,Z2672⟩,Z3680⟩,⟨⟨Z1101,(R (R Z5542 u87 87) u96 96),Z1101,Z1101⟩,⟨(R Z2020 u40 40),(R (R Z6490 u24 24) u64 64),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2840,(R Z7648 u24 24),Z2840,Z2840⟩,(R (R Z4216 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4680,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1401,(R Z5730 u126 126),Z1401,Z1401⟩,⟨(R u45 Z2309 45),Z6933,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3080⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5277 u79 79),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1586,(R (R Z5809 u112 112) u126 126),Z1586,Z1586⟩,⟨(R u113 Z2549 113),(R Z7166 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3351⟩,⟨⟨(R Z984 u87 87),(R (R Z5429 u87 87) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1885,(R Z6146 u40 40),Z1885,Z1885⟩,⟨(R u113 Z2718 113),(R (R Z7478 u40 40) u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3759⟩,⟨⟨Z1134,(R Z5566 u87 87),Z1134,Z1134⟩,⟨Z2048,Z6646,Z2048,Z2048⟩,⟨Z2877,(R (R Z7681 u24 24) u64 64),Z2877,Z2877⟩,(R Z4316 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4492,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1253 u72 72) u96 96),Z5662,(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨Z2201,(R Z6747 u64 64),Z2201,Z2201⟩,⟨(R u113 Z2930 113),(R (R Z7758 u40 40) u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u8 Z251 8),(R (R Z5194 u79 79) u87 87),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u76 Z1449 76),(R Z5758 u96 96),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2330 45),Z6988,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u45 Z633 45),(R Z5311 u79 79),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1746,(R Z5846 u112 112),Z1746,Z1746⟩,⟨(R u113 Z2613 113),Z7255,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3491⟩,⟨⟨Z1022,Z5480,Z1022,Z1022⟩,⟨(R Z1966 u40 40),Z6350,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2773,(R Z7568 u24 24),Z2773,Z2773⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4560 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u30 (R u26 Z1314 26) 30),(R Z5691 u126 126),(R u30 (R u26 Z1314 26) 30),(R u30 (R u26 Z1314 26) 30)⟩,⟨(R u107 Z2228 107),(R (R Z6823 u24 24) u40 40),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2996 u90 90),(R Z7829 u64 64),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z5225 u79 79) u87 87) u96 96),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R Z1515 u94 94),(R (R Z5774 u96 96) u112 112),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7035 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3237⟩,⟨⟨(R Z747 u16 16),(R Z5363 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1789 43),(R (R Z5868 u112 112) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2660,(R Z7422 u64 64),Z2660,Z2660⟩,Z3614⟩,⟨⟨Z1065,(R Z5525 u87 87),Z1065,Z1065⟩,⟨Z1987,(R Z6450 u24 24),Z1987,Z1987⟩,⟨Z2815,(R Z7618 u40 40),Z2815,Z2815⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4608,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1383,(R Z5711 u96 96),Z1383,Z1383⟩,⟨(R u43 Z2247 43),(R Z6869 u40 40),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3044 107),(R Z7852 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z5265 u79 79),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1574,(R Z5791 u112 112),Z1574,Z1574⟩,⟨(R u113 Z2517 113),(R Z7127 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R Z3312 u96 96) u126 126)⟩,⟨⟨(R Z931 u90 90),(R Z5401 u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1867,Z6062,Z1867,Z1867⟩,⟨Z2676,Z7451,Z2676,Z2676⟩,Z3686⟩,⟨⟨Z1105,(R (R (R Z5546 u87 87) u96 96) u112 112),Z1105,Z1105⟩,⟨Z2026,Z6538,Z2026,Z2026⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z7663 u24 24),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,(R (R Z4236 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z4688 u126 126),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1410,Z5737,Z1410,Z1410⟩,⟨(R u109 Z2313 109),(R Z6940 u40 40),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3089⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5284 u79 79),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1590,(R Z5816 u126 126),Z1590,Z1590⟩,⟨(R u113 Z2553 113),Z7191,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3378⟩,⟨⟨Z989,(R Z5449 u112 112),Z989,Z989⟩,⟨Z1889,(R Z6168 u64 64),Z1889,Z1889⟩,⟨(R u113 Z2726 113),(R Z7487 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3763⟩,⟨⟨(R Z1143 u94 94),(R (R Z5572 u87 87) u112 112),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2087,(R Z6666 u40 40),Z2087,Z2087⟩,⟨Z2881,(R (R Z7687 u24 24) u64 64),Z2881,Z2881⟩,(R Z4362 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4507 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1293,(R Z5666 u96 96),Z1293,Z1293⟩,⟨Z2206,Z6783,Z2206,Z2206⟩,⟨Z2946,(R Z7768 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z281 78),(R Z5201 u79 79),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u30 Z1467 30),(R Z5762 u96 96),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u45 Z2335 45),(R Z7010 u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5328 u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1769,Z5851,Z1769,Z1769⟩,⟨Z2626,(R Z7281 u40 40),Z2626,Z2626⟩,Z3500⟩,⟨⟨Z1029,Z5491,Z1029,Z1029⟩,⟨Z1972,(R Z6402 u24 24),Z1972,Z1972⟩,⟨(R Z2782 u126 126),(R Z7573 u24 24),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4570 u96 96) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 (R u26 Z1318 26) 30),Z5697,(R u30 (R u26 Z1318 26) 30),(R u30 (R u26 Z1318 26) 30)⟩,⟨(R u107 Z2233 107),(R (R Z6828 u24 24) u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3002 43),(R Z7835 u40 40),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z5233 u79 79) u87 87) u126 126),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u30 (R u26 Z1520 26) 30),(R Z5778 u96 96),(R u30 (R u26 Z1520 26) 30),(R u30 (R u26 Z1520 26) 30)⟩,⟨(R u49 Z2505 49),(R Z7081 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3242⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5375 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1827 107),Z5978,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2664,(R Z7429 u24 24),Z2664,Z2664⟩,Z3619⟩,⟨⟨Z1078,(R Z5531 u87 87),Z1078,Z1078⟩,⟨Z1991,(R (R Z6470 u24 24) u40 40),Z1991,Z1991⟩,⟨Z2821,(R Z7629 u64 64),Z2821,Z2821⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4620,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1390,(R (R Z5715 u96 96) u126 126),Z1390,Z1390⟩,⟨(R u107 Z2271 107),(R Z6877 u64 64),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3061⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R (R Z5269 u79 79) u96 96),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1578,Z5796,Z1578,Z1578⟩,⟨(R u49 Z2523 49),(R Z7151 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R (R (R Z3316 u96 96) u112 112) u126 126)⟩,⟨⟨Z936,(R Z5409 u112 112),Z936,Z936⟩,⟨Z1875,Z6088,Z1875,Z1875⟩,⟨Z2681,Z7464,Z2681,Z2681⟩,Z3712⟩,⟨⟨(R u30 Z1115 30),(R (R Z5550 u87 87) u96 96),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2034,(R Z6566 u64 64),Z2034,Z2034⟩,⟨Z2869,(R Z7671 u24 24),Z2869,Z2869⟩,(R (R Z4248 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4700 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1414 26),Z5742,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 Z2317 109),(R Z6958 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3094⟩,⟨⟨(R u76 Z599 76),(R (R Z5290 u79 79) u126 126),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u96 96),(R Z5829 u112 112),(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R (R Z1619 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2557 113),Z7200,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3395⟩,⟨⟨Z997,(R Z5462 u126 126),Z997,Z997⟩,⟨(R u109 Z1924 109),Z6218,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2748,(R (R Z7506 u24 24) u40 40),Z2748,Z2748⟩,Z3773⟩,⟨⟨Z1160,(R (R Z5577 u87 87) u112 112),Z1160,Z1160⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z6688 u64 64),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z2885,(R Z7706 u40 40),Z2885,Z2885⟩,(R (R Z4402 u87 87) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4420 u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1170 u24 24),(R (R Z5584 u87 87) u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6708 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2890,(R Z7742 u40 40),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z231 65),(R Z4716 u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1422,Z5749,Z1422,Z1422⟩,⟨(R u109 Z2323 109),(R Z6970 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3099⟩,⟨⟨(R u76 Z607 76),(R Z5300 u79 79),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5836,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2579 49),(R (R Z7237 u24 24) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3462⟩,⟨⟨Z1005,(R (R Z5468 u96 96) u112 112),Z1005,Z1005⟩,⟨Z1943,Z6306,Z1943,Z1943⟩,⟨Z2756,(R Z7551 u64 64),Z2756,Z2756⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4532,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1306,(R Z5671 u96 96),Z1306,Z1306⟩,⟨(R u43 Z2221 43),Z6798,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2963,(R (R Z7807 u40 40) u64 64),Z2963,Z2963⟩⟩,⟨⟨(R Z296 u72 72),(R Z5207 u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1505,(R Z5767 u96 96),Z1505,Z1505⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7021 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u30 Z3176 30)⟩,⟨⟨(R u78 Z702 78),(R Z5337 u87 87),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1775,Z5859,Z1775,Z1775⟩,⟨Z2646,Z7403,Z2646,Z2646⟩,Z3536⟩,⟨⟨Z1034,(R Z5500 u112 112),Z1034,Z1034⟩,⟨Z1980,(R Z6426 u40 40),Z1980,Z1980⟩,⟨Z2791,Z7583,Z2791,Z2791⟩,Z3863⟩⟩,⟨⟨⟨Z87,(R Z4580 u96 96),Z87,Z87⟩,⟨(R u26 Z1323 26),(R Z5703 u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2238 107),(R Z6847 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3028 107),(R (R Z7841 u40 40) u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R Z5255 u79 79),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨(R u30 Z1528 30),(R Z5783 u96 96),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u113 Z2510 113),(R Z7108 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3255⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5380 u96 96) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1853,(R Z6028 u64 64),Z1853,Z1853⟩,⟨Z2669,Z7436,Z2669,Z2669⟩,Z3656⟩,⟨⟨(R Z1094 u87 87),(R Z5539 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1996,(R Z6480 u24 24),Z1996,Z1996⟩,⟨(R Z2836 u87 87),(R Z7645 u24 24),(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R Z4208 u79 79)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4648,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1397,(R Z5723 u126 126),Z1397,Z1397⟩,⟨(R u45 Z2299 45),(R Z6900 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u43 Z530 43),(R (R Z5274 u79 79) u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1583,(R Z5805 u126 126),Z1583,Z1583⟩,⟨(R u49 Z2529 49),(R Z7160 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3325⟩,⟨⟨Z971,(R Z5420 u87 87),Z971,Z971⟩,⟨Z1880,Z6118,Z1880,Z1880⟩,⟨(R u113 Z2712 113),(R Z7475 u40 40),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3735⟩,⟨⟨Z1128,(R (R Z5561 u87 87) u112 112),Z1128,Z1128⟩,⟨Z2044,(R Z6630 u40 40),Z2044,Z2044⟩,⟨Z2874,(R (R Z7676 u24 24) u40 40),Z2874,Z2874⟩,Z4300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4476 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1248 u72 72) u87 87) u96 96),Z5654,(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96)⟩,⟨Z2177,(R Z6730 u64 64),Z2177,Z2177⟩,⟨(R u113 Z2921 113),(R Z7754 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4728,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1431,(R Z5755 u96 96),Z1431,Z1431⟩,⟨(R u109 Z2327 109),(R Z6978 u24 24),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3103⟩,⟨⟨(R u76 Z615 76),(R Z5307 u79 79),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5841 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2604 113),Z7246,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3467⟩,⟨⟨Z1019,(R Z5472 u96 96),Z1019,Z1019⟩,⟨Z1962,Z6336,Z1962,Z1962⟩,⟨Z2764,(R Z7563 u64 64),Z2764,Z2764⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4548 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1311 26),(R Z5685 u126 126),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2225 43),(R Z6812 u40 40),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2993 u126 126),(R Z7819 u40 40),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z5220 u79 79) u126 126),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1510,(R Z5771 u96 96),Z1510,Z1510⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7026 u40 40) u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z715 78),Z5360,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1781,(R (R Z5864 u112 112) u126 126),Z1781,Z1781⟩,⟨Z2651,Z7412,Z2651,Z2651⟩,Z3575⟩,⟨⟨Z1040,(R Z5508 u126 126),Z1040,Z1040⟩,⟨Z1984,Z6442,Z1984,Z1984⟩,⟨Z2797,(R Z7611 u64 64),Z2797,Z2797⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4587 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1327 26),(R Z5708 u96 96),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2243 43),(R Z6862 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3037 107),(R Z7848 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z455,(R Z5260 u79 79),Z455,Z455⟩,⟨(R u30 (R u26 Z1537 26) 30),(R Z5787 u96 96),(R u30 (R u26 Z1537 26) 30),(R u30 (R u26 Z1537 26) 30)⟩,⟨(R u113 Z2514 113),(R Z7116 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3262⟩,⟨⟨Z921,(R Z5392 u112 112),Z921,Z921⟩,⟨(R Z1863 u40 40),(R Z6054 u24 24),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2673,(R Z7443 u64 64),Z2673,Z2673⟩,Z3682⟩,⟨⟨Z1102,(R (R Z5543 u87 87) u96 96),Z1102,Z1102⟩,⟨(R Z2021 u40 40),(R (R Z6492 u24 24) u64 64),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2841,(R Z7650 u24 24),Z2841,Z2841⟩,(R Z4220 u79 79)⟩⟩,⟨⟨⟨Z177,Z4682,Z177,Z177⟩,⟨Z1403,Z5732,Z1403,Z1403⟩,⟨(R u45 Z2310 45),(R Z6934 u24 24),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3082⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R Z5280 u79 79) u112 112),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1587,(R Z5812 u126 126),Z1587,Z1587⟩,⟨(R u113 Z2550 113),(R Z7169 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3357⟩,⟨⟨(R Z985 u87 87),(R Z5430 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1886,(R Z6148 u40 40),Z1886,Z1886⟩,⟨(R u113 Z2719 113),(R Z7482 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3760⟩,⟨⟨Z1137,(R (R Z5567 u87 87) u112 112),Z1137,Z1137⟩,⟨Z2076,(R Z6650 u64 64),Z2076,Z2076⟩,⟨Z2878,(R Z7683 u24 24),Z2878,Z2878⟩,(R Z4330 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4504,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1254,(R Z5663 u96 96),Z1254,Z1254⟩,⟨Z2202,(R Z6752 u24 24),Z2202,Z2202⟩,⟨(R u113 Z2934 113),(R Z7762 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z260 8),(R Z5196 u79 79),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u76 Z1459 76),(R (R Z5759 u96 96) u126 126),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u45 Z2331 45),(R Z6991 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u45 Z634 45),(R (R Z5312 u79 79) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1754,(R Z5848 u126 126),Z1754,Z1754⟩,⟨(R u113 Z2614 113),(R Z7256 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3495⟩,⟨⟨Z1026,Z5485,Z1026,Z1026⟩,⟨(R Z1967 u40 40),(R Z6354 u24 24),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2776,(R Z7570 u24 24),Z2776,Z2776⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4564 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z1315 26),Z5692,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2229 107),(R Z6824 u24 24),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7831 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R Z5226 u79 79) u87 87),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R Z1516 u94 94),(R Z5775 u96 96),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7036 u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3238⟩,⟨⟨(R Z748 u16 16),(R Z5368 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1815 107),(R Z5869 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2661,(R Z7424 u24 24),Z2661,Z2661⟩,Z3616⟩,⟨⟨Z1067,(R Z5526 u87 87),Z1067,Z1067⟩,⟨Z1988,(R Z6454 u24 24),Z1988,Z1988⟩,⟨Z2816,(R Z7619 u40 40),Z2816,Z2816⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4612,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1385,(R (R Z5712 u96 96) u112 112),Z1385,Z1385⟩,⟨(R u43 Z2248 43),(R Z6870 u40 40),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u76 Z489 76),(R (R Z5266 u79 79) u126 126),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1575,Z5793,Z1575,Z1575⟩,⟨(R u113 Z2518 113),(R Z7131 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R (R (R Z3313 u96 96) u112 112) u126 126)⟩,⟨⟨Z932,(R Z5403 u112 112),Z932,Z932⟩,⟨Z1870,Z6074,Z1870,Z1870⟩,⟨Z2677,(R Z7452 u64 64),Z2677,Z2677⟩,Z3688⟩,⟨⟨(R u30 Z1112 30),(R (R Z5547 u87 87) u96 96),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2028,Z6542,Z2028,Z2028⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z7666 u24 24) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,(R Z4240 u79 79)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4690,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1411,(R Z5738 u112 112),Z1411,Z1411⟩,⟨(R u109 Z2314 109),Z6942,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3090⟩,⟨⟨(R u76 Z594 76),(R (R Z5287 u79 79) u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1591,(R Z5821 u126 126),Z1591,Z1591⟩,⟨(R u113 Z2554 113),Z7192,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3380⟩,⟨⟨Z991,(R Z5452 u126 126),Z991,Z991⟩,⟨Z1890,Z6174,Z1890,Z1890⟩,⟨Z2731,(R Z7488 u64 64),Z2731,Z2731⟩,Z3764⟩,⟨⟨(R Z1145 u94 94),(R Z5573 u87 87),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R (R Z2097 u72 72) u112 112),(R (R Z6670 u40 40) u64 64),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2882,(R Z7691 u40 40),Z2882,Z2882⟩,(R Z4364 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4514 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1301 u90 90),(R (R Z5667 u96 96) u112 112),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2210 43),Z6785,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2952,(R Z7797 u40 40),Z2952,Z2952⟩⟩,⟨⟨(R u78 Z282 78),(R Z5202 u79 79),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u30 Z1468 30),(R (R Z5763 u96 96) u112 112),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2337 45),Z7012,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u109 Z663 109),(R (R Z5330 u87 87) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1770,(R Z5852 u126 126),Z1770,Z1770⟩,⟨Z2628,(R (R Z7282 u40 40) u64 64),Z2628,Z2628⟩,Z3517⟩,⟨⟨Z1030,(R Z5492 u126 126),Z1030,Z1030⟩,⟨Z1973,(R Z6404 u24 24),Z1973,Z1973⟩,⟨(R Z2784 u126 126),(R Z7574 u24 24),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4572 u96 96) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 (R u26 Z1319 26) 30),(R Z5698 u112 112),(R u30 (R u26 Z1319 26) 30),(R u30 (R u26 Z1319 26) 30)⟩,⟨(R u107 Z2234 107),(R Z6833 u40 40),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3005 43),(R (R Z7836 u40 40) u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z5234 u79 79) u87 87),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u30 Z1521 30),(R (R Z5779 u96 96) u112 112),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u113 Z2506 113),(R Z7083 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3244⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5376 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1828 107),(R Z5982 u24 24),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2665,(R Z7430 u24 24),Z2665,Z2665⟩,Z3620⟩,⟨⟨(R Z1089 u87 87),(R (R Z5532 u87 87) u96 96),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1992,(R (R Z6472 u24 24) u40 40),Z1992,Z1992⟩,⟨Z2827,(R Z7632 u64 64),Z2827,Z2827⟩,(R Z4192 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4632 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1392,(R Z5716 u96 96),Z1392,Z1392⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6880 u64 64),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3067⟩,⟨⟨(R u76 Z500 76),(R (R Z5270 u79 79) u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1579,(R Z5800 u126 126),Z1579,Z1579⟩,⟨(R u49 Z2524 49),(R Z7152 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3317⟩,⟨⟨Z941,(R (R Z5410 u112 112) u126 126),Z941,Z941⟩,⟨Z1876,Z6094,Z1876,Z1876⟩,⟨(R u49 Z2682 49),(R Z7467 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3713⟩,⟨⟨Z1122,(R (R Z5554 u87 87) u112 112),Z1122,Z1122⟩,⟨Z2035,(R Z6568 u64 64),Z2035,Z2035⟩,⟨Z2870,(R (R Z7672 u24 24) u64 64),Z2870,Z2870⟩,(R Z4252 u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4702 u112 112) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1415 26),(R Z5743 u112 112),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u109 Z2319 109),(R Z6959 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3095⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5291 u79 79),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u96 96),(R (R Z5830 u112 112) u126 126),(R (R (R Z1622 u79 79) u87 87) u96 96),(R (R (R Z1622 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2558 113),(R Z7201 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3397⟩,⟨⟨Z998,(R Z5464 u96 96),Z998,Z998⟩,⟨(R u109 Z1925 109),(R Z6230 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2749,(R Z7507 u24 24),Z2749,Z2749⟩,Z3793⟩,⟨⟨Z1161,(R (R Z5578 u87 87) u112 112),Z1161,Z1161⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6694,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2886,(R Z7711 u64 64),Z2886,Z2886⟩,(R (R Z4404 u87 87) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31266 ok31266)
