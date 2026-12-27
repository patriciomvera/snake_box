import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s21443 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954846691940007960) (lf 155653) (lf 155653)) (node (lf 12819325099) (lf 17181696012) (lf 12819325099) (lf 12819325099)) (node (lf 12986944728738600517712) (lf 9003074047650059616292) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162419)) (node (node (lf 3288457229) (lf 7084369471799921393704) (lf 3288457229) (lf 3288457229)) (node (lf 125908377215173) (lf 6494019600652427411464) (lf 125908377215173) (lf 125908377215173)) (node (lf 1080992019110461640) (lf 140749837844530) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375481)) (node (node (lf 123158188507288) (lf 954863184614424630) (lf 123158188507288) (lf 123158188507288)) (node (lf 129756332400836) (lf 140748628738060) (lf 129756332400836) (lf 129756332400836)) (lf 132507192107185) (lf 900827140340645946)) (node (node (lf 11879669903) (lf 7822338331533634011208) (lf 11879669903) (lf 11879669903)) (node (lf 778263) (lf 8707908115977032499214) (lf 778263) (lf 778263)) (lf 16846315707) (lf 139651063988344))) (node (node (node (lf 1409359877) (lf 9371702681051725103134) (lf 1409359877) (lf 1409359877)) (node (lf 69823216705567) (lf 116010826154026) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990887) (lf 8560226090190170095654) (lf 1990887) (lf 1990887)) (lf 3522881)) (node (node (lf 5704425491) (lf 8855301938875533361192) (lf 5704425491) (lf 5704425491)) (node (lf 57729796874309) (lf 140749837500424) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584194667) (lf 140753059119208) (lf 7584194667) (lf 7584194667)) (lf 3359103)) (node (node (lf 125355399856260) (lf 7600959380553625829434) (lf 125355399856260) (lf 125355399856260)) (node (lf 53331750412365) (lf 140749299908620) (lf 53331750412365) (lf 53331750412365)) (lf 16846332147) (lf 900827140743299136)) (node (node (lf 401449) (lf 7822347340931912024140) (lf 401449) (lf 401449)) (node (lf 9076798002143725928598) (lf 101166881308692) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141304358985975) (lf 7527028270378879615000))) (node (node (node (lf 10134560903) (lf 7822284265248361283614) (lf 10134560903) (lf 10134560903)) (node (lf 17114325151) (lf 129756533555308) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 1062950678538584106) (lf 16443580645) (lf 16443580645)) (lf 3424597)) (node (node (lf 10671546503) (lf 9371900844932887904296) (lf 10671546503) (lf 10671546503)) (node (lf 8560262142083443753096) (lf 101164599328780) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131957302001868) (lf 1153055660998295662) (lf 131957302001868) (lf 131957302001868)) (lf 89620399194136)) (node (node (lf 57727112224777) (lf 8855446063959214129210) (lf 57727112224777) (lf 57727112224777)) (node (lf 7584096337) (lf 1044949469739221004) (lf 7584096337) (lf 7584096337)) (lf 16443654372) (lf 1144024264971190307)) (node (node (lf 102816619585683) (lf 9371900865823608832078) (lf 102816619585683) (lf 102816619585683)) (node (lf 14564270233) (lf 140753326931988) (lf 14564270233) (lf 14564270233)) (lf 3195139) (lf 7527109335172172431384))) (node (node (node (lf 2885804043) (lf 918821193455861790) (lf 2885804043) (lf 2885804043)) (node (lf 12953526449) (lf 101164196659208) (lf 12953526449) (lf 12953526449)) (node (lf 66528037642341) (lf 1062950678941237296) (lf 66528037642341) (lf 66528037642341)) (lf 3162467)) (node (node (lf 3959676955) (lf 8265006136212335362102) (lf 3959676955) (lf 3959676955)) (node (lf 59928820162573) (lf 792723697592205324) (lf 59928820162573) (lf 59928820162573)) (lf 16175194319) (lf 1008913529518686238)) (node (node (lf 12550758539) (lf 9371864829330008408128) (lf 12550758539) (lf 12550758539)) (node (lf 1728707) (lf 8707601871202370748430) (lf 1728707) (lf 1728707)) (lf 16577781943) (lf 116556286296099)) (node (node (lf 101717107957927) (lf 950352988990685192) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321749) (lf 1153018272636338212) (lf 6510321749) (lf 6510321749)) (lf 3424537) (lf 8265042148516679974936)))) (node (node (node (node (lf 1138821) (lf 9371954879332323426328) (lf 1138821) (lf 1138821)) (node (lf 138001260109995) (lf 17181696020) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272273) (lf 6494019617145101828134) (lf 15101272273) (lf 15101272273)) (lf 3359031)) (node (node (lf 3288440841) (lf 8264961092519480180776) (lf 3288440841) (lf 3288440841)) (node (lf 8412634141899923931268) (lf 6567833598545164107784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 8707908135768241799218) (lf 7449976939) (lf 7449976939)) (lf 3473785)) (node (node (lf 417827) (lf 9371954895824997842998) (lf 417827) (lf 417827)) (node (lf 100949364644900102929465358) (lf 882798990016725004) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 141303419347121) (lf 918841538850160698)) (node (node (lf 12819243151) (lf 9371864833728054919240) (lf 12819243151) (lf 12819243151)) (node (lf 103367511432038938879508502) (lf 101166075904020) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 208915397509228) (lf 7084261376612771282968))) (node (node (node (lf 4630618117) (lf 7600878300367170224158) (lf 4630618117) (lf 4630618117)) (node (lf 12953575607) (lf 1098994318964588586) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 6567833617236861780010) (lf 1925283) (lf 1925283)) (lf 3293509)) (node (node (lf 10182981044251920580612) (lf 7822320299542938452008) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 99135164195684672269221896) (lf 8560226073697495678984) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7584194637) (lf 140753864425588) (lf 7584194637) (lf 7584194637)) (lf 3473791)) (node (node (lf 10847144904496058220550) (lf 7822338323837052616762) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436465225) (lf 1062947375842476044) (lf 5436465225) (lf 5436465225)) (lf 16846315699) (lf 954868685058244672)) (node (node (lf 4362477609) (lf 8265096220299510841420) (lf 4362477609) (lf 4362477609)) (node (lf 8120901717) (lf 1098975073886666772) (lf 8120901717) (lf 8120901717)) (lf 9445881521099197104318) (lf 9371702677753190219800))) (node (node (node (lf 1122313) (lf 9371810767442782191646) (lf 1122313) (lf 1122313)) (node (lf 21475369022) (lf 950373883738456132) (lf 21475369022) (lf 21475369022)) (node (lf 15906676933) (lf 1153035865225297962) (lf 15906676933) (lf 15906676933)) (lf 3408215)) (node (node (lf 1253401) (lf 1144006672785539112) (lf 1253401) (lf 1253401)) (node (lf 5167996939) (lf 1071934784021839884) (lf 5167996939) (lf 5167996939)) (lf 69826572574799) (lf 819744752982736926)) (node (node (lf 128104447402149) (lf 7527172407557188288576) (lf 128104447402149) (lf 128104447402149)) (node (lf 123709085573321) (lf 1062977062656868364) (lf 123709085573321) (lf 123709085573321)) (lf 16443539668) (lf 112163273244748)) (node (node (lf 1089971177395601554) (lf 1080977168320561230) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 680011) (lf 6494019616045590200356) (lf 680011) (lf 680011)) (lf 3293443) (lf 8855274908481676066840))) (node (node (node (lf 5167489035) (lf 8855364983772758523934) (lf 5167489035) (lf 5167489035)) (node (lf 614467) (lf 140746615259144) (lf 614467) (lf 614467)) (node (lf 62129453998121) (lf 9002893910262034235440) (lf 62129453998121) (lf 62129453998121)) (lf 3309923)) (node (node (lf 10551960982613777399822) (lf 8855337975369133785142) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 100344827885064449117683724) (lf 936838887815544844) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 9372026984762366017742) (lf 1144003926154002462)) (node (node (lf 3288686605) (lf 927847084408291392) (lf 3288686605) (lf 3288686605)) (node (lf 64327135043605) (lf 7674638246268285353998) (lf 64327135043605) (lf 64327135043605)) (lf 1693419988264583256) (lf 1144030864524427348)) (node (node (lf 9076653869361651826838) (lf 122606552645644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761941) (lf 1153019372147982372) (lf 761941) (lf 761941)) (lf 3359007) (lf 7600977376260437671960)))) (node (node (node (node (lf 1204359) (lf 6715371534432717832222) (lf 1204359) (lf 1204359)) (node (lf 1564735) (lf 1004399484933111844) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 828759099599880230) (lf 843877) (lf 843877)) (lf 3440955)) (node (node (lf 1225005487863463944) (lf 7600896320263237877800) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 6912860231) (lf 9002803816279254106120) (lf 6912860231) (lf 6912860231)) (node (lf 15906726091) (lf 1062957276547874884) (lf 15906726091) (lf 15906726091)) (lf 3219847)) (node (node (lf 1466531) (lf 7527136375461634375738) (lf 1466531) (lf 1466531)) (node (lf 131405532717199) (lf 1098971775351734284) (lf 131405532717199) (lf 131405532717199)) (lf 141303419117745) (lf 1008908582051905594)) (node (node (lf 16040419495) (lf 8855392028460266979400) (lf 16040419495) (lf 16040419495)) (node (lf 2023641) (lf 140748494503956) (lf 2023641) (lf 2023641)) (lf 208914994790492) (lf 7822131139562495524888))) (node (node (node (lf 11074084997) (lf 819742001653530654) (lf 11074084997) (lf 11074084997)) (node (lf 105015911309471) (lf 122607895969840) (lf 105015911309471) (lf 105015911309471)) (node (lf 8929278100447367282850) (lf 8707655929791062081578) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490125)) (node (node (lf 2080563207) (lf 7600977385056530694184) (lf 2080563207) (lf 2080563207)) (node (lf 110514274869385) (lf 1153035862943596552) (lf 110514274869385) (lf 110514274869385)) (node (lf 893005) (lf 1153055658179723332) (lf 893005) (lf 893005)) (lf 819744752580083736)) (node (node (lf 127005875314855) (lf 7822347331036307374138) (lf 127005875314855) (lf 127005875314855)) (node (lf 53331750395977) (lf 127555697704972) (lf 53331750395977) (lf 53331750395977)) (lf 958579) (lf 1080969474624847936)) (node (node (lf 12953460905) (lf 8855446073854818779212) (lf 12953460905) (lf 12953460905)) (node (lf 6510288921) (lf 140749434142740) (lf 6510288921) (lf 6510288921)) (lf 141304358904001) (lf 7600878297068635340824))) (node (node (node (lf 4899151881) (lf 8265042151815214858270) (lf 4899151881) (lf 4899151881)) (node (lf 12953575609) (lf 140751650029648) (lf 12953575609) (lf 12953575609)) (node (lf 15369543845) (lf 1153052357899960362) (lf 15369543845) (lf 15369543845)) (lf 3318163)) (node (node (lf 10330573011789929414664) (lf 7600896327959819272246) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13758980235) (lf 93461307097100) (lf 13758980235) (lf 13758980235)) (lf 140203907735787) (lf 864780749256523806)) (node (node (lf 101716168319113) (lf 8855337980866691924032) (lf 101716168319113) (lf 101716168319113)) (node (lf 132505178579145) (lf 140753326931980) (lf 132505178579145) (lf 132505178579145)) (lf 8121147495) (lf 1008919579315667022)) (node (node (lf 7852154901) (lf 9371954912317672259668) (lf 7852154901) (lf 7852154901)) (node (lf 1007643) (lf 8707628904894762926116) (lf 1007643) (lf 1007643)) (lf 3408145) (lf 7527136356769936703512))) (node (node (node (lf 5301854223) (lf 954849990474891294) (lf 5301854223) (lf 5301854223)) (node (lf 1613893) (lf 792708304429285384) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 8707908134668730171440) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309929)) (node (node (lf 999903581552427150) (lf 8855355989767643299894) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 114912724082885) (lf 140748494503948) (lf 114912724082885) (lf 114912724082885)) (lf 62129722695761) (lf 837769597188259894)) (node (node (lf 7315218445) (lf 954868682172563520) (lf 7315218445) (lf 7315218445)) (node (lf 118761551708356) (lf 1098979473678565390) (lf 118761551708356) (lf 118761551708356)) (lf 1040507) (lf 1080987068958376032)) (node (node (lf 864792845495894168) (lf 122607358050316) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1040479) (lf 1062950678135930916) (lf 1040479) (lf 1040479)) (lf 3490079) (lf 918817894920978456)))) (node (node (node (node (lf 1597587) (lf 7600815249972386922526) (lf 1597587) (lf 1597587)) (node (lf 35738356211743) (lf 950352991003951142) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990885) (lf 8707664934791293583398) (lf 1990885) (lf 1990885)) (lf 3408193)) (node (node (lf 3422724115) (lf 7379562412976084877352) (lf 3422724115) (lf 3422724115)) (node (lf 13490512007) (lf 855785093397463048) (lf 13490512007) (lf 13490512007)) (node (lf 16846250155) (lf 1098992670636671056) (lf 16846250155) (lf 16846250155)) (lf 3441021)) (node (node (lf 92370051022980) (lf 8855301948771138011194) (lf 92370051022980) (lf 92370051022980)) (node (lf 8781650092566125265038) (lf 882802288551657484) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9445818464106941382832) (lf 107214866939962)) (node (node (lf 1071961176731369614) (lf 9371954905720602493000) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1728663) (lf 101166478606356) (lf 1728663) (lf 1728663)) (lf 14093884496544902398014) (lf 9371657641756916432920))) (node (node (node (lf 1006706695) (lf 837756400163045406) (lf 1006706695) (lf 1006706695)) (node (lf 140200551866527) (lf 116010826219570) (lf 140200551866527) (lf 140200551866527)) (node (lf 7047258181) (lf 8707664936990316838954) (lf 7047258181) (lf 7047258181)) (lf 3440975)) (node (node (lf 10268893319) (lf 7822347321140702724136) (lf 10268893319) (lf 10268893319)) (node (lf 7969930299079227113608) (lf 738668406630367244) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131957302051044) (lf 1153055658985029712) (lf 131957302051044) (lf 131957302051044)) (lf 878304192119652376)) (node (node (lf 57727112241189) (lf 8265096210403906191418) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965261) (lf 17181376524) (lf 7583965261) (lf 7583965261)) (lf 8121131093) (lf 918844288233209928)) (node (node (lf 131954281685160) (lf 9372026965513663807564) (lf 131954281685160) (lf 131954281685160)) (node (lf 15101272277) (lf 17181376532) (lf 15101272277) (lf 15101272277)) (lf 141304291655872) (lf 819738703118647320))) (node (node (node (lf 900803497552822404) (lf 7600977379558972555294) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 17248559289) (lf 74768132964360) (lf 17248559289) (lf 17248559289)) (node (lf 7449927719) (lf 8560090987698906873904) (lf 7449927719) (lf 7449927719)) (lf 3473761)) (node (node (lf 14564139161) (lf 7379562420672666271798) (lf 14564139161) (lf 14564139161)) (node (lf 1679437) (lf 127550328307724) (lf 1679437) (lf 1679437)) (lf 132507192058063) (lf 918841536971112478)) (node (node (lf 128105521160329) (lf 7822338327135587500096) (lf 128105521160329) (lf 128105521160329)) (node (lf 1080987069898670280) (lf 6272631653468280750094) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 17114783987) (lf 113262784872526)) (node (node (lf 1499191) (lf 1080987063925211232) (lf 1499191) (lf 1499191)) (node (lf 1728715) (lf 828759099465662500) (lf 1728715) (lf 1728715)) (lf 3522833) (lf 864774699392434200))) (node (node (node (lf 13892706439) (lf 9371954882630858309662) (lf 13892706439) (lf 13892706439)) (node (lf 97926681115943859833552900) (lf 828752500516749320) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132506789388489) (lf 1153055656837546032) (lf 132506789388489) (lf 132506789388489)) (lf 3375473)) (node (node (lf 15100797081) (lf 8855364996966898057270) (lf 15100797081) (lf 15100797081)) (node (lf 1062963875027697860) (lf 101166210138124) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 13577312605488510795824) (lf 1008913531129298998)) (node (node (lf 7315169293) (lf 9371954901322555981888) (lf 7315169293) (lf 7315169293)) (node (lf 974937) (lf 8707800029585975410702) (lf 974937) (lf 974937)) (lf 8523833403) (lf 1144037463741677664)) (node (node (lf 1531963) (lf 116012436029452) (lf 1531963) (lf 1531963)) (node (lf 2089183) (lf 8707800041680603316260) (lf 2089183) (lf 2089183)) (lf 3260711) (lf 927825094175735832))))) (node (node (node (node (node (lf 548869) (lf 9371900836136794882072) (lf 548869) (lf 548869)) (node (lf 12550824107) (lf 116009885581332) (lf 12550824107) (lf 12550824107)) (node (lf 1585320401457348696) (lf 1153051257985663012) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195187)) (node (node (lf 5435940877) (lf 7379517376979811090472) (lf 5435940877) (lf 5435940877)) (node (lf 117111478853765) (lf 828755799051681800) (lf 117111478853765) (lf 117111478853765)) (node (lf 1049465172316979368) (lf 8707746006181656166450) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408249)) (node (node (lf 303139) (lf 9371900852629469298742) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 792726996127137804) (lf 1695823) (lf 1695823)) (lf 141303419363561) (lf 918836583665713187)) (node (node (lf 16040468651) (lf 8265060189303468556360) (lf 16040468651) (lf 16040468651)) (node (lf 974919) (lf 1153055654555844622) (lf 974919) (lf 974919)) (lf 16846250171) (lf 6198817661073102192664))) (node (node (node (lf 4630585349) (lf 6863008537417445982238) (lf 4630585349) (lf 4630585349)) (node (lf 69823216672799) (lf 950367284923760682) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892547) (lf 1153035864956862502) (lf 1892547) (lf 1892547)) (lf 3547567)) (node (node (lf 1677893637) (lf 864783495485456424) (lf 1677893637) (lf 1677893637)) (node (lf 57729259970569) (lf 7674701293364533772296) (lf 57729259970569) (lf 57729259970569)) (node (lf 893035) (lf 1071986466035187820) (lf 893035) (lf 893035)) (lf 3383707)) (node (node (lf 1368103) (lf 8855337977568157040698) (lf 1368103) (lf 1368103)) (node (lf 5436465229) (lf 101167015542796) (lf 5436465229) (lf 5436465229)) (lf 16443662515) (lf 918839888039215168)) (node (node (lf 532529) (lf 8855365009061525962828) (lf 532529) (lf 532529)) (node (lf 1777753) (lf 882802288551657492) (lf 1777753) (lf 1777753)) (lf 141304358985967) (lf 7822176175558769311768))) (node (node (node (lf 13355786375) (lf 8265006123018195828766) (lf 13355786375) (lf 13355786375)) (node (lf 1581121) (lf 129757338861676) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 1098979475557613610) (lf 15638241477) (lf 15638241477)) (lf 3473749)) (node (node (lf 12282224791) (lf 8855446054063609479208) (lf 12282224791) (lf 12282224791)) (node (lf 1663051) (lf 936826793187459084) (lf 1663051) (lf 1663051)) (lf 1957999) (lf 107212585238552)) (node (node (lf 97318121824421) (lf 9371954898024021098554) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912858317001) (lf 1062963868517138444) (lf 114912858317001) (lf 114912858317001)) (lf 16443654356) (lf 1144024269602144328)) (node (node (lf 133603213631667) (lf 8855446074954330406990) (lf 133603213631667) (lf 133603213631667)) (node (lf 761931) (lf 140753863868436) (lf 761931) (lf 761931)) (lf 3219847) (lf 7600896311467144855576))) (node (node (node (lf 11476787339) (lf 9371864810638310735902) (lf 11476787339) (lf 11476787339)) (node (lf 17248559289) (lf 936823494652559368) (lf 17248559289) (lf 17248559289)) (node (lf 66527500738601) (lf 1098979475960266800) (lf 66527500738601) (lf 66527500738601)) (lf 3195235)) (node (node (lf 1302559) (lf 8855301946572114755638) (lf 1302559) (lf 1302559)) (node (lf 59928551661581) (lf 801730896981164044) (lf 59928551661581) (lf 59928551661581)) (lf 17114718443) (lf 1080971123556745246)) (node (node (lf 15772115115) (lf 7822347334334842257472) (lf 15772115115) (lf 15772115115)) (node (lf 1990867) (lf 1153011674090078222) (lf 1990867) (lf 1990867)) (lf 1144050111280365750) (lf 116559172272212)) (node (node (lf 7010591510958326464662) (lf 116010825875464) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321741) (lf 828760198977306660) (lf 6510321741) (lf 6510321741)) (lf 3473689) (lf 8855337958876459368472)))) (node (node (node (node (lf 1204357) (lf 1080947481506611224) (lf 1204357) (lf 1204357)) (node (lf 1126004372998078634) (lf 950352990869733412) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 17248821465) (lf 828755801064947750) (lf 17248821465) (lf 17248821465)) (lf 3408183)) (node (node (lf 5435924489) (lf 7084387486198430908456) (lf 5435924489) (lf 5435924489)) (node (lf 8412670170696942895236) (lf 7674638242969750470664) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960491) (lf 1153051258925187122) (lf 7449960491) (lf 7449960491)) (lf 3506553)) (node (node (lf 1351843) (lf 1080963974181027894) (lf 1351843) (lf 1351843)) (node (lf 100949364644900102929432590) (lf 936842186350477324) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507057660081) (lf 927848738104918074)) (node (node (lf 16040583345) (lf 8855365006862502707272) (lf 16040583345) (lf 16040583345)) (node (lf 1777875) (lf 882795691481792532) (lf 1777875) (lf 1777875)) (lf 208915397509212) (lf 7379409281792660979736))) (node (node (node (lf 2483200005) (lf 7822239229252087496734) (lf 2483200005) (lf 2483200005)) (node (lf 140200686117047) (lf 140751649718314) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990851) (lf 828759099868315690) (lf 1990851) (lf 1990851)) (lf 3424585)) (node (node (lf 2080579607) (lf 8265042157312772997160) (lf 2080579607) (lf 2080579607)) (node (lf 99135754527527676485877768) (lf 8707800026287440527368) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 925805) (lf 1153035866567475262) (lf 925805) (lf 925805)) (lf 3506559)) (node (node (lf 88859811120682653817520134) (lf 8855355991966666555450) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192783) (lf 140749434142732) (lf 62128917192783) (lf 62128917192783)) (lf 9224480056519836713138) (lf 954870336271843392)) (node (node (lf 62126769446953) (lf 8855392030659290234956) (lf 62126769446953) (lf 62126769446953)) (node (lf 5973385241) (lf 140749299908628) (lf 5973385241) (lf 5973385241)) (lf 9445881518900173848766) (lf 6863008534118911098904))) (node (node (node (lf 1677795335) (lf 7527172388865490616350) (lf 1677795335) (lf 1677795335)) (node (lf 175926223028272) (lf 1062965523690389572) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676901) (lf 8707908131370195288106) (lf 15906676901) (lf 15906676901)) (lf 3359067)) (node (node (lf 1261021641035644936) (lf 7084387493895012302902) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 7181295691) (lf 1098956382188716044) (lf 7181295691) (lf 7181295691)) (lf 13503584177088541573222) (lf 878301993499017246)) (node (node (lf 101716705222821) (lf 7600959383852160712768) (lf 101716705222821) (lf 101716705222821)) (node (lf 132505178595529) (lf 1099005860212703244) (lf 132505178595529) (lf 132505178595529)) (lf 2023543) (lf 1144026466477916236)) (node (node (lf 1089973376418857106) (lf 1144027563506466894) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1007699) (lf 6567806592340562624548) (lf 1007699) (lf 1007699)) (lf 3326211) (lf 837753101628162072))) (node (node (node (lf 5167489029) (lf 927828392710619166) (lf 5167489029) (lf 5167489029)) (node (lf 1614019) (lf 6493893499862860808200) (lf 1614019) (lf 1614019)) (node (lf 66527500509225) (lf 1153029268558086192) (lf 66527500509225) (lf 66527500509225)) (lf 3342691)) (node (node (lf 10551960982613777367054) (lf 900819989085880374) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 100344827939109294114947084) (lf 1044925280483049484) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1974385) (lf 1144021518340046878)) (node (node (lf 7315267627) (lf 9371873836529263165504) (lf 7315267627) (lf 7315267627)) (node (lf 102762974726248130400632900) (lf 9002803819577788989454) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1693419988264484952) (lf 1144030866671910996)) (node (node (lf 9076653868811560468630) (lf 116009885581324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761933) (lf 855785095276511268) (lf 761933) (lf 761933)) (lf 3408159) (lf 7822338305145354944536)))) (node (node (node (node (lf 1597575) (lf 7084306415907579953182) (lf 1597575) (lf 1597575)) (node (lf 35738356244535) (lf 116010826104868) (lf 35738356244535) (lf 35738356244535)) (node (lf 106994141370981130044981282) (lf 8707655927592038826022) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244351)) (node (node (lf 1225023080049508360) (lf 8264979106917989695528) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 5302181895) (lf 1153018270757289992) (lf 5302181895) (lf 5302181895)) (node (lf 15906726059) (lf 140750643200068) (lf 15906726059) (lf 15906726059)) (lf 3375485)) (node (node (lf 1351717) (lf 7600923351756606799930) (lf 1351717) (lf 1351717)) (node (lf 8781650092566125297862) (lf 140748897206284) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9445818464107210014896) (lf 1008913531397734458)) (node (node (lf 16040583339) (lf 954873080219074632) (lf 16040583339) (lf 16040583339)) (node (lf 1777815) (lf 792724797103849492) (lf 1777815) (lf 1777815)) (lf 2089087) (lf 8264852997332330070040))) (node (node (node (lf 13221568645) (lf 7822257243650597011486) (lf 13221568645) (lf 13221568645)) (node (lf 140200551866551) (lf 1098994319367241776) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876069) (lf 9002803834970951778346) (lf 1876069) (lf 1876069)) (lf 3539277)) (node (node (lf 3691241495) (lf 7822338313941447966760) (lf 3691241495) (lf 3691241495)) (node (lf 128107132035269) (lf 9003074032256896827400) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057873101) (lf 8707908152260916215888) (lf 132507057873101) (lf 132507057873101)) (lf 837753097467224088)) (node (node (lf 15503646887) (lf 8855364999165921312826) (lf 15503646887) (lf 15503646887)) (node (lf 5436448841) (lf 129754720993292) (lf 5436448841) (lf 5436448841)) (lf 8121131109) (lf 1080971125838446656)) (node (node (lf 16174686377) (lf 1008918474770874444) (lf 16174686377) (lf 16174686377)) (node (lf 8120901705) (lf 114361557975060) (lf 8120901705) (lf 8120901705)) (lf 141303419248833) (lf 7822239225953552613400))) (node (node (node (lf 4899282953) (lf 8855337962174994251806) (lf 4899282953) (lf 4899282953)) (node (lf 17248559295) (lf 140753327775852) (lf 17248559295) (lf 17248559295)) (node (lf 7449944167) (lf 1153055656434892842) (lf 7449944167) (lf 7449944167)) (lf 3375457)) (node (node (lf 1261056275853262856) (lf 8264979114614571089974) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 15772278987) (lf 96760244633612) (lf 15772278987) (lf 15772278987)) (lf 132507192090831) (lf 878307491057238046)) (node (node (lf 128105521160357) (lf 900825486644019264) (lf 128105521160357) (lf 128105521160357)) (node (lf 132506252353741) (lf 140753461166092) (lf 132506252353741) (lf 132506252353741)) (lf 8121147447) (lf 1080977167783411747)) (node (node (lf 7852040213) (lf 1080980466855444564) (lf 7852040213) (lf 7852040213)) (node (lf 104576584825608356753915930) (lf 9002776810074652622884) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3440913) (lf 7600923333064909127704))) (node (node (node (lf 10671480971) (lf 9371900839435329765406) (lf 10671480971) (lf 10671480971)) (node (lf 46734412161093) (lf 936823494652624904) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807751488355205487591464) (lf 9003056039848619868208) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3342697)) (node (node (lf 1302681) (lf 918834387595395126) (lf 1302681) (lf 1302681)) (node (lf 130306155323595) (lf 765703198936973324) (lf 130306155323595) (lf 130306155323595)) (lf 62129722695729) (lf 900827140072210486)) (node (node (lf 3288637453) (lf 9371900858127027437632) (lf 3288637453) (lf 3288637453)) (node (lf 134154915848402) (lf 140749837549582) (lf 134154915848402) (lf 134154915848402)) (lf 1007731) (lf 123156242038880)) (node (node (lf 105565532897448) (lf 116010422517772) (lf 105565532897448) (lf 105565532897448)) (node (lf 778271) (lf 1098979475154960420) (lf 778271) (lf 778271)) (lf 3522847) (lf 9371864807339775852568)))) (node (node (node (node (lf 7158066364012550996100) (lf 7822176178857304195102) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 69823350956087) (lf 950356289807319082) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876163) (lf 1062950678270148646) (lf 1876163) (lf 1876163)) (lf 3440961)) (node (node (lf 12013723795) (lf 7527136365566029725736) (lf 12013723795) (lf 12013723795)) (node (lf 15503843527) (lf 936849886690279432) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 140751448506448) (lf 15772246187) (lf 15772246187)) (lf 3473789)) (node (node (lf 125355601207458) (lf 864793391090106426) (lf 125355601207458) (lf 125355601207458)) (node (lf 8781650092016033906830) (lf 1044931877552914444) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1990771) (lf 1144016570873266234)) (node (node (lf 1071961176731336846) (lf 1080973869785677896) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 2023623) (lf 1062942977795899412) (lf 2023623) (lf 2023623)) (lf 14093884496544365527102) (lf 6862945483724127797272))) (node (node (node (lf 2617319431) (lf 7379562407478526738462) (lf 2617319431) (lf 2617319431)) (node (lf 12819292319) (lf 140752455090226) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 1153019372550635562) (lf 7047258149) (lf 7047258149)) (lf 3457359)) (node (node (lf 12282175639) (lf 8265069178910537269288) (lf 12282175639) (lf 12282175639)) (node (lf 8560226109437932765320) (lf 747675606019325964) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080994218402152652) (lf 9003074085033454960744) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 864780748853870616)) (node (node (lf 26940786663433) (lf 8855392020763685584954) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192777) (lf 1062957271447273484) (lf 62128917192777) (lf 62128917192777)) (lf 958565) (lf 954873085252239432)) (node (node (lf 1466419) (lf 1144026463994839116) (lf 1466419) (lf 1466419)) (node (lf 14564368585) (lf 1098992666072973332) (lf 14564368585) (lf 14564368585)) (lf 1157564758318907584) (lf 9371765728147973521432))) (node (node (node (lf 900812294652502150) (lf 7822338308443889827870) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1581233) (lf 765686706262343688) (lf 1581233) (lf 1581233)) (node (lf 1908841) (lf 8707664940288851722288) (lf 1908841) (lf 1908841)) (lf 3490145)) (node (node (lf 972878684850667656) (lf 7527136373262611120182) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 59928551710789) (lf 129749619998732) (lf 59928551710789) (lf 59928551710789)) (lf 16175194343) (lf 927848736225869854)) (node (node (lf 8560081976655523119240) (lf 8265060184905422045248) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1080987069898653896) (lf 828752500919402510) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16577880247) (lf 1144027568137027662)) (node (node (lf 34638307680295) (lf 9372026976508780085344) (lf 34638307680295) (lf 34638307680295)) (node (lf 2056403) (lf 7674638258362913259556) (lf 2056403) (lf 2056403)) (lf 3178773) (lf 9371810764144247308312))) (node (node (node (lf 13892837519) (lf 1080950780041494558) (lf 13892837519) (lf 13892837519)) (node (lf 117111747322053) (lf 7674584199774221926408) (lf 117111747322053) (lf 117111747322053)) (node (lf 132506789388457) (lf 936849889508851762) (lf 132506789388457) (lf 132506789388457)) (lf 3408241)) (node (node (lf 1581209) (lf 927841586850152502) (lf 1581209) (lf 1581209)) (node (lf 114362968260804) (lf 936839987327189004) (lf 114362968260804) (lf 114362968260804)) (lf 13577312605488242360368) (lf 100066497855542)) (node (node (lf 1351139265060569100) (lf 1080969471739166784) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 729111) (lf 8781587005880947834894) (lf 729111) (lf 729111)) (lf 17114816755) (lf 131954482544752)) (node (node (lf 34638576115755) (lf 129756532932620) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826975) (lf 9002947946860493013028) (lf 1826975) (lf 1826975)) (lf 3326247) (lf 9371873814539030609944))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8855446045267516456984) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16845856947) (lf 14161477652) (lf 16845856947) (lf 16845856947)) (node (lf 1585320401457348688) (lf 1153052357497307172) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3277107)) (node (node (lf 3288457225) (lf 7527091329569755938856) (lf 3288457225) (lf 3288457225)) (node (lf 125908377247941) (lf 7674611221371986198536) (lf 125908377247941) (lf 125908377247941)) (node (lf 1080992019110232232) (lf 9002947954557074407474) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3424633)) (node (node (lf 319523) (lf 8855446061760190873654) (lf 319523) (lf 319523)) (node (lf 100949364644900102929465414) (lf 801734195516096524) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 141303419363505) (lf 918836589504331834)) (node (node (lf 11879637135) (lf 8855355999663247949896) (lf 11879637135) (lf 11879637135)) (node (lf 581655) (lf 765702099425329172) (lf 581655) (lf 581655)) (lf 1144052310303654074) (lf 6715326495137909162008))) (node (node (node (lf 1409392645) (lf 7084369466302363254814) (lf 1409392645) (lf 1409392645)) (node (lf 11732696719620923932726) (lf 1044951123436044330) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1990891) (lf 9003074048749571244070) (lf 1990891) (lf 1990891)) (lf 3178821)) (node (node (lf 46730922074117) (lf 9371810772940340330536) (lf 46730922074117) (lf 46730922074117)) (node (lf 57729796874249) (lf 7674728314962298044424) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742797) (lf 1099008063799459948) (lf 7315742797) (lf 7315742797)) (lf 3408255)) (node (node (lf 10846928731713944436742) (lf 900822188109135930) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 53331750412361) (lf 882803388063301644) (lf 53331750412361) (lf 53331750412361)) (lf 16846348531) (lf 918841539252813888)) (node (node (lf 7583834161) (lf 927853681478058060) (lf 7583834161) (lf 7583834161)) (node (lf 6510288981) (lf 1044931877552914452) (lf 6510288981) (lf 6510288981)) (lf 9445881521099734106334) (lf 8264898033328603856920))) (node (node (node (lf 10134610055) (lf 8855301933377975222302) (lf 10134610055) (lf 10134610055)) (node (lf 175926223028272) (lf 134154580066420) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241445) (lf 140749837778986) (lf 15638241445) (lf 15638241445)) (lf 3490133)) (node (node (lf 12282159239) (lf 1008898683561574440) (lf 12282159239) (lf 12282159239)) (node (lf 5302231115) (lf 1044913185854963724) (lf 5302231115) (lf 5302231115)) (lf 62129856929871) (lf 1144003925751349272)) (node (node (lf 101716168335525) (lf 1080966173204283450) (lf 101716168335525) (lf 101716168335525)) (node (lf 123709085573325) (lf 1071971067906097164) (lf 123709085573325) (lf 123709085573325)) (lf 134706416615636) (lf 1008918479804039244)) (node (node (lf 837769598262853778) (lf 1008919574282502222) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1007709) (lf 828753601907441700) (lf 1007709) (lf 1007709)) (lf 3252619) (lf 7822257240352062128152))) (node (node (node (lf 13624270987) (lf 7822347315643144585246) (lf 13624270987) (lf 13624270987)) (node (lf 17248559281) (lf 1062924286097981448) (lf 17248559281) (lf 17248559281)) (node (lf 66528037642313) (lf 140749837828144) (lf 66528037642313) (lf 66528037642313)) (lf 3228003)) (node (node (lf 10551960965571011592206) (lf 864791192066850870) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 100344827939109294114947140) (lf 101166075904012) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17114718439) (lf 89620801847326)) (node (node (lf 1053944578863022218) (lf 8265069192104676802624) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728659) (lf 828755799454334990) (lf 1728659) (lf 1728659)) (lf 13872496543863466164312) (lf 116556286296131)) (node (node (lf 9076653869361651925158) (lf 14160134156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794717) (lf 7674647265562168016932) (lf 794717) (lf 794717)) (lf 3490073) (lf 900803496411463704)))) (node (node (node (node (lf 1597573) (lf 9372026936926361485336) (lf 1597573) (lf 1597573)) (node (lf 1581243) (lf 1004396186398179364) (lf 1581243) (lf 1581243)) (node (lf 17248821457) (lf 8707628905994274553894) (lf 17248821457) (lf 17248821457)) (lf 3506487)) (node (node (lf 5436219405) (lf 7379535391378320605224) (lf 5436219405) (lf 5436219405)) (node (lf 1630279) (lf 8560081958509419560968) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 1153055656971763762) (lf 16040960235) (lf 16040960235)) (lf 3539321)) (node (node (lf 1368227) (lf 1144014369366933558) (lf 1368227) (lf 1368227)) (node (lf 100949364644899552838074382) (lf 1044928579017981964) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 141303419314385) (lf 954865386523361338)) (node (node (lf 16040468623) (lf 927851482454802504) (lf 16040468623) (lf 16040468623)) (node (lf 1827033) (lf 936838887815544852) (lf 1827033) (lf 1827033)) (lf 208915397443676) (lf 7526983234382605828120))) (node (node (node (lf 4630683653) (lf 8264961087021922041886) (lf 4630683653) (lf 4630683653)) (node (lf 17114341567) (lf 140752455024682) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 7231916403891613597738) (lf 1990819) (lf 1990819)) (lf 3457353)) (node (node (lf 3691192343) (lf 900812292504485928) (lf 3691192343) (lf 3691192343)) (node (lf 99135754527527676485861384) (lf 8781587002582412951560) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7584194637) (lf 9002947964452679057476) (lf 7584194637) (lf 7584194637)) (lf 3539327)) (node (node (lf 10847144912192639614982) (lf 918836586618650682) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6510223439) (lf 107764488110092) (lf 6510223439) (lf 6510223439)) (lf 2007157) (lf 1008911880586788928)) (node (node (lf 7583703081) (lf 954875279242330188) (lf 7583703081) (lf 7583703081)) (node (lf 6510288969) (lf 101167015542804) (lf 6510288969) (lf 6510288969)) (lf 9408965512754617893054) (lf 7084369463003828371480))) (node (node (node (lf 1677795333) (lf 7600959365160463040542) (lf 1677795333) (lf 1677795333)) (node (lf 175926223028272) (lf 140751649931332) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443547845) (lf 9003074050948594499626) (lf 16443547845) (lf 16443547845)) (lf 3391835)) (node (node (lf 10330573011789929414664) (lf 7379535399074901999670) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13893214411) (lf 90162369560588) (lf 13893214411) (lf 13893214411)) (lf 13503521126143666995278) (lf 837759151492251678)) (node (node (lf 97318121808009) (lf 7822320312737077985344) (lf 97318121808009) (lf 97318121808009)) (node (lf 132506252353743) (lf 140753058463756) (lf 132506252353743) (lf 132506252353743)) (lf 8121147507) (lf 1144026468625399884)) (node (node (lf 3422855189) (lf 8855446078252865290324) (lf 3422855189) (lf 3422855189)) (node (lf 1007691) (lf 828755800930730020) (lf 1007691) (lf 1007691)) (lf 3350935) (lf 9371783742546483036184))) (node (node (node (lf 630797) (lf 8265096195010743402526) (lf 630797) (lf 630797)) (node (lf 1630403) (lf 828740405888663560) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205487820840) (lf 8707800048277673082928) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3178857)) (node (node (lf 10671546511) (lf 7822338321638029361206) (lf 10671546511) (lf 10671546511)) (node (lf 100344827939107644646129676) (lf 1062939679260966924) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 62129856946281) (lf 1008913530189774888)) (node (node (lf 2885984269) (lf 8265096213702441074752) (lf 2885984269) (lf 2885984269)) (node (lf 102762974726248130400632852) (lf 1044936278150021134) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1693419988130267224) (lf 1080987063388209187)) (node (node (lf 106115288719529) (lf 122606955347980) (lf 106115288719529) (lf 106115288719529)) (node (lf 794719) (lf 936849888569327652) (lf 794719) (lf 794719)) (lf 3440927) (lf 8265060162915189489688)))) (node (node (node (node (lf 1204363) (lf 7379454321087469649950) (lf 1204363) (lf 1204363)) (node (lf 35738356244511) (lf 140751649669156) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892581) (lf 9002803832771928522790) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 1225023082331226124) (lf 8855274917277769089064) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 13893181639) (lf 7674647250169005228040) (lf 13893181639) (lf 13893181639)) (node (lf 16846282987) (lf 1044949475108126800) (lf 16846282987) (lf 16846282987)) (lf 3391869)) (node (node (lf 335909) (lf 7822284280641524072506) (lf 335909) (lf 335909)) (node (lf 8191291231262545068174) (lf 801737494051029004) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8892402629997261095088) (lf 1080971125435793466)) (node (node (lf 16040419471) (lf 9371900862525073948744) (lf 16040419471) (lf 16040419471)) (node (lf 1728711) (lf 101166210138132) (lf 1728711) (lf 1728711)) (lf 69826975227967) (lf 8855148807692109463576))) (node (node (node (lf 13221798021) (lf 8264979101420431556638) (lf 13221798021) (lf 13221798021)) (node (lf 12819325087) (lf 140751649767472) (lf 12819325087) (lf 12819325087)) (node (lf 7315726437) (lf 1153018273038991402) (lf 7315726437) (lf 7315726437)) (lf 3359055)) (node (node (lf 10268893331) (lf 8265060171711282511912) (lf 10268893331) (lf 10268893331)) (node (lf 128106595131529) (lf 1153051256106614792) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057823949) (lf 1153051260938453072) (lf 132507057823949) (lf 132507057823949)) (lf 837759151089598488)) (node (node (lf 1384489) (lf 927843785873408058) (lf 1384489) (lf 1384489)) (node (lf 62128917192781) (lf 130854232637452) (lf 62128917192781) (lf 62128917192781)) (lf 8121131093) (lf 105564055994432)) (node (node (lf 16174817457) (lf 9371954907919625748556) (lf 16174817457) (lf 16174817457)) (node (lf 5973286937) (lf 129754720993300) (lf 5973286937) (lf 5973286937)) (lf 141304291786976) (lf 8264961083723387158552))) (node (node (node (lf 110512261243017) (lf 900806794946347038) (lf 110512261243017) (lf 110512261243017)) (node (lf 12953526449) (lf 140753864646772) (lf 12953526449) (lf 12953526449)) (node (lf 7986815079) (lf 828760199782613040) (lf 7986815079) (lf 7986815079)) (lf 3408225)) (node (node (lf 1261056275853246472) (lf 8855274924974350483510) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 13893197963) (lf 12348194828) (lf 13893197963) (lf 13893197963)) (lf 16175194347) (lf 900806791724818462)) (node (node (lf 128104447385737) (lf 9371846814931498893376) (lf 128104447385737) (lf 128104447385737)) (node (lf 132506252353737) (lf 140753863868428) (lf 132506252353737) (lf 132506252353737)) (lf 8523800679) (lf 1080977167783411779)) (node (node (lf 169332575715364) (lf 9372026969911710318676) (lf 169332575715364) (lf 169332575715364)) (node (lf 1827019) (lf 1153014974101405732) (lf 1827019) (lf 1827019)) (lf 3457297) (lf 7822284261949826400280))) (node (node (node (lf 13892706443) (lf 8855446048566051340318) (lf 13892706443) (lf 13892706443)) (node (lf 97926681079912863791333380) (lf 1062924286098046984) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751488355205353373736) (lf 9003074054247129382960) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3244399)) (node (node (lf 1581215) (lf 9371864823832450269238) (lf 1581215) (lf 1581215)) (node (lf 130305886871749) (lf 792724797103849484) (lf 130305886871749) (lf 130305886871749)) (lf 62129454063665) (lf 954870335600754742)) (node (node (lf 7315267621) (lf 8855446067257749012544) (lf 7315267621) (lf 7315267621)) (node (lf 134154714497220) (lf 1153025967741452302) (lf 134154714497220) (lf 134154714497220)) (lf 1007723) (lf 123158389522528)) (node (node (lf 105565532897432) (lf 14161477644) (lf 105565532897432) (lf 105565532897432)) (node (lf 1843423) (lf 140749837729828) (lf 1843423) (lf 1843423)) (lf 3162407) (lf 7822347312344609701912)))) (node (node (node (node (lf 1089541) (lf 8264898036627138740254) (lf 1089541) (lf 1089541)) (node (lf 69823350956063) (lf 1004399485335765034) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876131) (lf 1098979475289178150) (lf 1876131) (lf 1876131)) (lf 3473729)) (node (node (lf 115460667523219) (lf 7822284270745919422504) (lf 115460667523219) (lf 115460667523219)) (node (lf 1646665) (lf 1062950676256882696) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 1062977067757174888) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506557)) (node (node (lf 1026913085091496068) (lf 9371810782835944980538) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1712209) (lf 1062946276330831884) (lf 1712209) (lf 1712209)) (lf 7852679219) (lf 900825483422728227)) (node (node (lf 1450033) (lf 9372026963314640552008) (lf 1450033) (lf 1450033)) (node (lf 1630359) (lf 140748897206292) (lf 1630359) (lf 1630359)) (lf 14093884494345342271550) (lf 7084306412609045069848))) (node (node (node (lf 2617368583) (lf 7527136360068471586846) (lf 2617368583) (lf 2617368583)) (node (lf 17114325175) (lf 116011631575108) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 882806693443436586) (lf 7315693637) (lf 7315693637)) (lf 3539279)) (node (node (lf 10671546515) (lf 927833890268758056) (lf 10671546515) (lf 10671546515)) (node (lf 8560262138234951729288) (lf 765690004797243404) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131957302051020) (lf 1153055660595642472) (lf 131957302051020) (lf 131957302051020)) (lf 927848735823216664)) (node (node (lf 57727649128487) (lf 954865383637680186) (lf 57727649128487) (lf 57727649128487)) (node (lf 6510223433) (lf 1098986069003108364) (lf 6510223433) (lf 6510223433)) (lf 958549) (lf 1008916280780783688)) (node (node (lf 3959873587) (lf 8265096221399022469198) (lf 3959873587) (lf 3959873587)) (node (lf 14564368537) (lf 140751447654420) (lf 14564368537) (lf 14564368537)) (lf 141303352131776) (lf 7084387477402337886232))) (node (node (node (lf 900812294652502148) (lf 8265060166213724373022) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 17248559281) (lf 792708304429219848) (lf 17248559281) (lf 17248559281)) (node (lf 66528037642343) (lf 9002812845468741419056) (lf 66528037642343) (lf 66528037642343)) (lf 3514795)) (node (node (lf 2080595987) (lf 7600923349557583544374) (lf 2080595987) (lf 2080595987)) (node (lf 59928820162629) (lf 17180033036) (lf 59928820162629) (lf 59928820162629)) (lf 140203907735759) (lf 954870333990141982)) (node (node (lf 8560118009301034123400) (lf 8855355995265201438784) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 696403) (lf 7674584203072756809742) (lf 696403) (lf 696403)) (lf 17114783975) (lf 1008922877850550356)) (node (node (lf 11437512784544503578646) (lf 1144037459111116896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056395) (lf 8707655926492527198244) (lf 2056395) (lf 2056395)) (lf 3375385) (lf 7527172385566955733016))) (node (node (node (lf 927828394254614662) (lf 9372026940224896368670) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 125907840344261) (lf 1153011673687425032) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474212521) (lf 1062950679075455026) (lf 128108474212521) (lf 128108474212521)) (lf 3457393)) (node (node (lf 1843353) (lf 8265096208204882935862) (lf 1843353) (lf 1843353)) (node (lf 129756332400842) (lf 1062940778772611084) (lf 129756332400842) (lf 129756332400842)) (lf 13577312604388730732592) (lf 107214598504502)) (node (node (lf 11879669927) (lf 9372026958916594040896) (lf 11879669927) (lf 11879669927)) (node (lf 974931) (lf 9002947934765865107470) (lf 974931) (lf 974931)) (lf 17114816747) (lf 1144046259834699888)) (node (node (lf 11585104751532957909018) (lf 134154579509260) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843297) (lf 1153035864822644772) (lf 1843297) (lf 1843297)) (lf 3162411) (lf 8265096191712208519192))))) (node (node (node (node (node (lf 1106053) (lf 1008889887468552216) (lf 1106053) (lf 1106053)) (node (lf 16845856939) (lf 17181597716) (lf 16845856939) (lf 16845856939)) (node (lf 1585320401457315920) (lf 1153055656032239652) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391797)) (node (node (lf 5435940873) (lf 7822239234749645635624) (lf 5435940873) (lf 5435940873)) (node (lf 117111747289221) (lf 8707628889501600137224) (lf 117111747289221) (lf 117111747289221)) (node (lf 1080992018976014504) (lf 1153035865762168882) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3449251)) (node (node (lf 352291) (lf 1008906380142968886) (lf 352291) (lf 352291)) (node (lf 100948774286038799349235726) (lf 101166478606348) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 141303419347177) (lf 918836583665786938)) (node (node (lf 16040468647) (lf 918844283200045128) (lf 16040468647) (lf 16040468647)) (node (lf 974871) (lf 792723697592205332) (lf 974871) (lf 974871)) (lf 1711434936395595868) (lf 6862900447727854010392))) (node (node (node (lf 2483134469) (lf 7527091324072197799966) (lf 2483134469) (lf 2483134469)) (node (lf 140200686117051) (lf 1062965521945559082) (lf 140200686117051) (lf 140200686117051)) (node (lf 1925315) (lf 1153055656166457382) (lf 1925315) (lf 1925315)) (lf 3195205)) (node (node (lf 5704458261) (lf 7600959370658021179432) (lf 5704458261) (lf 5704458261)) (node (lf 99135754527527676485877828) (lf 1153029265873731592) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7584194661) (lf 140753327554668) (lf 7584194661) (lf 7584194661)) (lf 3441023)) (node (node (lf 10847144912192706764834) (lf 7600977394952135344186) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 62127843434569) (lf 1044932977064558604) (lf 62127843434569) (lf 62127843434569)) (lf 16577880243) (lf 927848738507571264)) (node (node (lf 925745) (lf 9371873843126332932172) (lf 925745) (lf 925745)) (node (lf 5973385289) (lf 1062946276330831892) (lf 5973385289) (lf 5973385289)) (lf 9445881521099733975230) (lf 756688308335345688))) (node (node (node (lf 13355835527) (lf 864777997927317534) (lf 13355835527) (lf 13355835527)) (node (lf 175926223028272) (lf 17181597880) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443613413) (lf 8707746001783609655338) (lf 16443613413) (lf 16443613413)) (lf 3359063)) (node (node (lf 6715326495144419672198) (lf 9371954888128416448552) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7181279307) (lf 1062927584632881164) (lf 7181279307) (lf 7181279307)) (lf 62129856897103) (lf 1144021517937393688)) (node (node (lf 92919941079177) (lf 1144016568390189114) (lf 92919941079177) (lf 92919941079177)) (node (lf 132505178595533) (lf 140751447654412) (lf 132505178595533) (lf 132505178595533)) (lf 134706416615636) (lf 1080976073842098252)) (node (node (lf 1089973376620322978) (lf 9371954909019137376334) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 761883) (lf 7674593222366639472676) (lf 761883) (lf 761883)) (lf 3285391) (lf 8264979098121896673304))) (node (node (node (lf 13624500363) (lf 8265069173412979130398) (lf 13624500363) (lf 13624500363)) (node (lf 565315) (lf 1098953083653816328) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 8707746005082144538672) (lf 66528037642281) (lf 66528037642281)) (lf 3260771)) (node (node (lf 10551960982613777399830) (lf 8265042165009354391606) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 100344237589254090412032012) (lf 882795691481792524) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17114718415) (lf 107212987891742)) (node (node (lf 3288686629) (lf 8855365002464456196160) (lf 3288686629) (lf 3288686629)) (node (lf 1744981) (lf 7674611224670521081870) (lf 1744981) (lf 1744981)) (lf 1693419988264583272) (lf 116561319755860)) (node (node (lf 9076653869361651925142) (lf 116009482878988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820749) (lf 8707664933691781955620) (lf 6241820749) (lf 6241820749)) (lf 3522841) (lf 9371846792941266337816)))) (node (node (node (node (lf 1138823) (lf 1143997876692516888) (lf 1138823) (lf 1138823)) (node (lf 1573050) (lf 950356289404665892) (lf 1573050) (lf 1573050)) (node (lf 1153045214564909264) (lf 6567833615037838524454) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3391803)) (node (node (lf 5436219401) (lf 7527109343968265453608) (lf 5436219401) (lf 5436219401)) (node (lf 5302198343) (lf 8707655911099364409352) (lf 5302198343) (lf 5302198343)) (node (lf 16846266603) (lf 140750240546878) (lf 16846266603) (lf 16846266603)) (lf 3187075)) (node (node (lf 1400995) (lf 7379562422871689527354) (lf 1400995) (lf 1400995)) (node (lf 131405666967755) (lf 1062942977795899404) (lf 131405666967755) (lf 131405666967755)) (lf 141303419314353) (lf 954870335869190202)) (node (node (lf 11476983951) (lf 9371873840927309676616) (lf 11476983951) (lf 11476983951)) (node (lf 1777863) (lf 1062939679260966932) (lf 1777863) (lf 1777863)) (lf 1711434936395595868) (lf 7600770210677578252312))) (node (node (node (lf 4630814725) (lf 8855256897381701435422) (lf 4630814725) (lf 4630814725)) (node (lf 12819325111) (lf 116010826203184) (lf 12819325111) (lf 12819325111)) (node (lf 1597603) (lf 8560081977201117233194) (lf 1597603) (lf 1597603)) (lf 3391821)) (node (node (lf 2080563219) (lf 9371846801737359360040) (lf 2080563219) (lf 2080563219)) (node (lf 114912455614661) (lf 9002947931467330224136) (lf 114912455614661) (lf 114912455614661)) (node (lf 893029) (lf 9003074065242245660740) (lf 893029) (lf 893029)) (lf 878288798956634136)) (node (node (lf 12282306727) (lf 9371864826031473524794) (lf 12282306727) (lf 12282306727)) (node (lf 7583965263) (lf 114361557975052) (lf 7583965263) (lf 7583965263)) (lf 8121131123) (lf 1008913531800387648)) (node (node (lf 7583834161) (lf 9371900864724097204300) (lf 7583834161) (lf 7583834161)) (node (lf 8120967257) (lf 936846584397053972) (lf 8120967257) (lf 8120967257)) (lf 141304358904033) (lf 7379517368183718068248))) (node (node (node (lf 2751668233) (lf 7822320294045380313118) (lf 2751668233) (lf 2751668233)) (node (lf 21475369008) (lf 1062965524495695952) (lf 21475369008) (lf 21475369008)) (node (lf 16443547813) (lf 1153051258388316202) (lf 16443547813) (lf 16443547813)) (lf 3490139)) (node (node (lf 1261056275853262868) (lf 7527109351664846848054) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 15772262603) (lf 91262015406092) (lf 15772262603) (lf 15772262603)) (lf 13503584176538450182222) (lf 878304192522305566)) (node (node (lf 128104984289445) (lf 8265042170506912530496) (lf 128104984289445) (lf 128104984289445)) (node (lf 123709085556937) (lf 1099008059235991564) (lf 123709085556937) (lf 123709085556937)) (lf 8523817079) (lf 954876383787122766)) (node (node (lf 7852154917) (lf 1008922872817385556) (lf 7852154917) (lf 7852154917)) (node (lf 614427) (lf 7674611236765148987428) (lf 614427) (lf 614427)) (lf 3547567) (lf 7379562404179991855128))) (node (node (node (lf 1171471) (lf 8855392005370522796062) (lf 1171471) (lf 1171471)) (node (lf 1663171) (lf 7674485120582419595272) (lf 1663171) (lf 1663171)) (node (lf 108807456308923179341512744) (lf 1153035865627951152) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211625)) (node (node (lf 12819095695) (lf 8265060179407863906358) (lf 12819095695) (lf 12819095695)) (node (lf 100344827939109294114897932) (lf 1098968476816801804) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129856913489) (lf 107213658980392)) (node (node (lf 7315218469) (lf 8855392024062220468288) (lf 7315218469) (lf 7315218469)) (node (lf 1098997070630109380) (lf 1062950676659535886) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2056315) (lf 1080987063388209219)) (node (node (lf 101717107875993) (lf 116010288283660) (lf 101717107875993) (lf 101717107875993)) (node (lf 778319) (lf 1044936279626416164) (lf 778319) (lf 778319)) (lf 3473695) (lf 8855355973274968883224)))) (node (node (node (node (lf 1597579) (lf 7527028273677414498334) (lf 1597579) (lf 1597579)) (node (lf 69823350956091) (lf 140752454975524) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925349) (lf 828760199111524390) (lf 1925349) (lf 1925349)) (lf 3375425)) (node (node (lf 1225023082331226120) (lf 837761897721184296) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 15503794375) (lf 8707664918298619166728) (lf 15503794375) (lf 15503794375)) (node (lf 16040943819) (lf 1062963873617641552) (lf 16040943819) (lf 16040943819)) (lf 3416479)) (node (node (lf 125905424130181) (lf 8265006138411358617658) (lf 125905424130181) (lf 125905424130181)) (node (lf 8781650092566125297806) (lf 101166881308684) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9445818464107209818288) (lf 102265521111098)) (node (node (lf 1071961176731369638) (lf 8855446071655795523656) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 2023635) (lf 792726996127137812) (lf 2023635) (lf 2023635)) (lf 14093884496544902529118) (lf 711652312061558808))) (node (node (node (lf 107763146489989) (lf 8855274911780210950174) (lf 107763146489989) (lf 107763146489989)) (node (lf 17114325179) (lf 140752455073840) (lf 17114325179) (lf 17114325179)) (node (lf 7852597349) (lf 828760199379959850) (lf 7852597349) (lf 7852597349)) (lf 3408207)) (node (node (lf 10671562903) (lf 9371864816135868874792) (lf 10671562903) (lf 10671562903)) (node (lf 8560262142083443769540) (lf 1153055654153191432) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080994218402152652) (lf 1153052360450097232) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 837753098071392280)) (node (node (lf 22542605918217) (lf 9371873833230728282170) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510223437) (lf 134152767569932) (lf 6510223437) (lf 6510223437)) (lf 991349) (lf 107215269593152)) (node (node (lf 132504104607913) (lf 1080976068808933452) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120901657) (lf 134152767569940) (lf 8120901657) (lf 8120901657)) (lf 141304291786944) (lf 8855256894083166552088))) (node (node (node (lf 756688309476966532) (lf 9371846796239801221150) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1581241) (lf 140753864745076) (lf 1581241) (lf 1581241)) (node (lf 7047274535) (lf 7231925414389403238448) (lf 7047274535) (lf 7047274535)) (lf 3440993)) (node (node (lf 12416393353) (lf 837769594302578742) (lf 12416393353) (lf 12416393353)) (node (lf 8634004080183119200394) (lf 107756703088652) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203907735783) (lf 918823944785068062)) (node (node (lf 101716705222793) (lf 7600977398250670227520) (lf 101716705222793) (lf 101716705222793)) (node (lf 1080987069898670284) (lf 6125057700878335901710) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 8523800631) (lf 113260637388878)) (node (node (lf 169332575600660) (lf 1144030862041350228) (lf 169332575600660) (lf 169332575600660)) (node (lf 2056415) (lf 6567833613938326896676) (lf 2056415) (lf 2056415)) (lf 3490065) (lf 8855301930079440338968))) (node (node (node (lf 10671480967) (lf 1008893186003435550) (lf 10671480967) (lf 10671480967)) (node (lf 97926681115941660810297348) (lf 140746615324680) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608430249) (lf 1153051258790969392) (lf 128108608430249) (lf 128108608430249)) (lf 3342703)) (node (node (lf 1843359) (lf 8265069186607118663734) (lf 1843359) (lf 1843359)) (node (lf 130306155323589) (lf 801731996492808204) (lf 130306155323589) (lf 130306155323589)) (lf 13577312605488510992432) (lf 1008906383028650038)) (node (node (lf 7315267597) (lf 1008911877701107776) (lf 7315267597) (lf 7315267597)) (node (lf 729159) (lf 8560226076996030562318) (lf 729159) (lf 729159)) (lf 1007675) (lf 1144037461594194016)) (node (node (lf 105565532782744) (lf 116011630624780) (lf 105565532782744) (lf 105565532782744)) (node (lf 1827023) (lf 8560226089090658467876) (lf 1827023) (lf 1827023)) (lf 3211559) (lf 8855364980474223640600)))) (node (node (node (node (lf 872488965) (lf 756691606870229022) (lf 872488965) (lf 872488965)) (node (lf 34638576148511) (lf 950357389318963242) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925351) (lf 140749837746214) (lf 1925351) (lf 1925351)) (lf 3506497)) (node (node (lf 1677893651) (lf 8265006128515753967656) (lf 1677893651) (lf 1677893651)) (node (lf 57729259987013) (lf 1098979473275912200) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 1099005864776204392) (lf 1941613) (lf 1941613)) (lf 3539325)) (node (node (lf 1026913085091496068) (lf 7527172404258653405242) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535523156041) (lf 1098975073886666764) (lf 44535523156041) (lf 44535523156041)) (lf 16577896691) (lf 900825483422752832)) (node (node (lf 4362477609) (lf 1144024264971583560) (lf 4362477609) (lf 4362477609)) (node (lf 2023575) (lf 801737494051029012) (lf 2023575) (lf 2023575)) (lf 115457101795695841518534718) (lf 7379454317788934766616))) (node (node (node (lf 9597689991) (lf 7600923336363444011038) (lf 9597689991) (lf 9597689991)) (node (lf 140200551833759) (lf 127557510299752) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906709733) (lf 1044936280029069354) (lf 15906709733) (lf 15906709733)) (lf 3391829)) (node (node (lf 12282159251) (lf 8265096200508301541416) (lf 12282159251) (lf 12282159251)) (node (lf 8560262142083443769480) (lf 792711602964119564) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 130307833233612) (lf 1153055660864077932) (lf 130307833233612) (lf 130307833233612)) (lf 1008913529116033048)) (node (node (lf 57727112241161) (lf 9371900854828492554298) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965257) (lf 140750642249740) (lf 7583965257) (lf 7583965257)) (lf 134706416615636) (lf 109964249989192)) (node (node (lf 92487031319406406267060242) (lf 954876378753957966) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 15101272265) (lf 140753058463764) (lf 15101272265) (lf 15101272265)) (lf 3187075) (lf 7379535382582227583000))) (node (node (node (lf 1006739467) (lf 8855355976573503766558) (lf 1006739467) (lf 1006739467)) (node (lf 2105537) (lf 801715503818178568) (lf 2105537) (lf 2105537)) (node (lf 66527500754985) (lf 1153019372953288752) (lf 66527500754985) (lf 66527500754985)) (lf 3539297)) (node (node (lf 2080595979) (lf 7822284278442500816950) (lf 2080595979) (lf 2080595979)) (node (lf 44535388872717) (lf 765702099425329164) (lf 44535388872717) (lf 44535388872717)) (lf 17114734831) (lf 1008895937332641822)) (node (node (lf 10994736881380117200906) (lf 918839885153534016) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1745107) (lf 8560027918612425900046) (lf 1745107) (lf 1745107)) (lf 17114783927) (lf 1080980471888609364)) (node (node (lf 11437512784544503480342) (lf 1144046255204139120) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 137453853360330) (lf 9002803831672416895012) (lf 137453853360330) (lf 137453853360330)) (lf 3408153) (lf 7822320290746845429784))) (node (node (node (lf 1006739465) (lf 1144001175227400222) (lf 1006739465) (lf 1006739465)) (node (lf 112713432342661) (lf 7674593206973476683784) (lf 112713432342661) (lf 112713432342661)) (node (lf 132506789159081) (lf 1098979476094484530) (lf 132506789159081) (lf 132506789159081)) (lf 3482023)) (node (node (lf 1843393) (lf 8855392018564662329398) (lf 1843393) (lf 1843393)) (node (lf 129756131049668) (lf 1098969576328445964) (lf 129756131049668) (lf 129756131049668)) (lf 141303419363565) (lf 864793393975787578)) (node (node (lf 12819243179) (lf 1144019866925072448) (lf 12819243179) (lf 12819243179)) (node (lf 679959) (lf 1153035863346249742) (lf 679959) (lf 679959)) (lf 17114816699) (lf 139648916504696)) (node (node (lf 12819325107) (lf 17181597708) (lf 12819325107) (lf 12819325107)) (node (lf 12986944728738600517712) (lf 1153049058962374692) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457325) (lf 8855392002071987912728))))))
set_option maxRecDepth 524288 in
private def p21443 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11942b543ff875a0cec1ff4d6186c60f7a6afc383055535162b88d308cb70eb419e84008bd3185c30f86a30cba17a432d8d4501cd34b669680ab0cbe039c2f9c6230be5357632b85e18d0e17826adc2490af2038430b8aad8d462ab2331c66301cd356634b86950b19355e30b861f0d4619742f4865b01ce0f1c2014d29843634a42ab46058c0a1a826aac4dd062535066a085e89aa715f42bd84309a6f0d8c2bd852a8be317c469b824a9aa30fe42bf82390b590dce1af837286df09ec1b74d4f887e12e26a6c2c305fd352e1af836e9a93197432d405d99ba033a02dc0ab1a25001e02d800700b9351e2bf820e9a8b0dec20144e589c613942184d438aee162a69fc3f11a7d35063518652955b0fc45564d3f8806194c3518aad8bd21a845564ccd87560d746664d3d999634ee1248d398cb634de32e861e8bbb0d741d580ab014e033c2ee85df0d461a5c2f4863f01ce0f1c1b64d358ca634ce35186a08aaf0fc42ab821b0b3134c61f8855704461662697c3c70b1534b61d884029a571664694c6a10d46185c1244d27843a0fcc1f2860319e21a541bc86970caa100a692c0e10aee0fcc05981bd043e07f430786970bd6039a691c295057d346e551858a9a2f1a5c34a4d1387e6085407080e69a13191432e869d0b1533e62c58aa319951906343864099e30fc42b886030b321a5434b86a4999b0db40678aaf8c7e1a5c2ef4aad81ce0e1c2cc4aab846e169a552c58b08062a8e6788694952b01c404b4a8b843209241f986170c321a8c34b85e90d2a3334542c3d10b1529fe296858a94f719742f84a738092025a531c5690cd7196c32e868a8cc70924314c5e90c0b1a8c30b46038ae2162a300c3bb06e117e613d83708beb0edc06945e78afe157c2d345e58d16095632e85e48003095454a800114f6073453945cf888e12fa12ac2551535173621284b88b830e3c1c88cf884f3099c171827884ab09542e08a628b87194431445c1800229ec0b68d228b7f044420c81c8894b111c2a04255894a0954107451d8532006a260c26706d209da252ca8b000229ec0b98a6288db0eec1d0445189fe12e2128c5c1000907ee22584b883270bd41ef412d8d1e1802093c0d3024b173c2f3412187ba0bf208fc44b0237042c08f4047808e0e8208bc44f00bf042c08d4001800204b4545810b00bd000654d8117000207e40858125089e04840058d09152a049c54281fb1546094410741278216045c00081f9089e04845318009025a2a2c0b284931a4904965578127024a2a52093c1d114e5049608b800103f2049408b800103f207b410741258216130208cc68f0be9045e0828a7f022e051454d411782122a540838a850216344c08c4001825a2a2c085800100bf349c08d400180022a6a00ec4130b9a19aa000c12d151600043028a848003054c554814514fe115c68d8a95026a042c6948001155a007409084170866112c228844f02ca2aac5528aaf0912099c28e84130402198c55185c303b6345a00ecd2902a62aa40a28a7f08ae346c54a8135025a2a2c085811714c629cc0bb81d101322aac557849302ca080455181db0a82049c28d85f90b8e06fa000c14514fe346c54a8135021606540c98a6f154600f40ed81250bea17dc2df85c30c4a19b42e086030cc60004090801d006a298c5528a7300be099c04c80048003054c554814514fe115c68d8a95026a04b45458433089611442278aab154a2abc27982670a3a11b420981bf0a72129400082789a5304b4545810b00120484693ca63089634960bb8aaa9a47080c5424d21891e12441ef4d1b9a362a1468fc10b1a3e105c20c8203039600540b24d1f82160484004800b0406072c21281649a27298c004812d1516042c0bb8aab0406344a68ec5230a81346e0968a8b0c0b05a4531412d825a2a6a2e3c5c70c09346608581209a2f17dc0934d1584d600d4228828a9a27124c0b24d11820a049a687c10b088a046a2fec68f0bf934361c981e89a170eec1b94d098a46072a096c14b021604745528d09023629cc531801d0016099c085841908661114225844f15522aac55782e306d209e431285bf0bea19840968171150904b60c1818102fa2ab45378a7f0912114c01e8105082604b428e81d903922a52684c14b1a0f042c08c411d821600d4228811c8ccb126c03381648b8b17143328412898307140e3800b0832048225ec4bd082e1302682c07112d1340e35185e89a0321ec03889c899ff0a8c6584cfd8076115c0944cfb849a1a14343861a99f30fd420584090b4a0f741894cf78d1218b633f862c890f1e2c3ca84650f2d121624384150909339e1fa835f07720e822b1c3f719cd14961d083df0a4a10c42be85628583160c2c0843085770b041c782ba99eb042c2288120892b125c24a83de99e70f0406d44758caa11ce34b863e882311d4208847299e31a5c32a42e7858a0b9a677c2d5063533b61fc83a10b420f7a1c0c38707021662675c3f7052a0b341a1831499d30fd41a48ce7852a0c62672c57f0b51338e1fa834f081d338616682f899bf034c66ec5e90d46177266dc3f301c215e40748cd98b3217c432e86aa99af02f40784cd58426334e0de81dc99a3015415e4ccf876e15a2666c2191991332e1f683a507c2100a664c0b301cd331e1f683410762101a662c3e307da0cdc661c3b107fd) (ReplayFast.packedGroup 6 0x172422e864a9c6f08846da4e0b8bc2382a71ac1250d3d0c561a583149c6718ac15540cd814e03347144e3185d638be1e685869c530fa40538e289c5b0ed4296837504e2381e70382a89c5700cc02c4e298a7a0db270cc5710a9e3862713c0ab1c4b01c433b4e238afe169a710c63b0bdd387e0538ccc9b070ec46c14e1d819e386e1c385689c3313242cb4aaf955e032a70bc2cf086138561e685969adb0f442cc4cc99a0634cc6b68cc88c1714e4053860a9c270ee420742d385a6134c1894e118ae2383e2a785969c1b19842b4438986ba0afc15d828d04e20e24239836a9c1717b431c86769c13380c2f28dd29bef088c6fb8d309c0f0e140694e058a9e1662188c49506220b5a18ac2950629360e0538d8285cf0b14173807f060d0b4616882fa9c0702b40694e01851e0c1a6ffc5351bfb11946af4dfb8a6a150c65c4df9888e12e233fc2cf07bd0316062867e9bef1aac53d80ea9beb138418b4df38ae2161a6f8c3e10a6a332c23ac47506d537be3298d0301c937b63048cd29b070f846c140bd817a006a6f5c54f1bd315c42cc4de7895213e26f2c3b1080d0a2622682889af335e41b54549859a0c4a2a1c5490832150a6bbc3ab0a6a0fa41b68ccd08e60e1c6bb4de3879e0c1a6c1c4010caa11cc6c14de1817a02726efc5c90c95033655780cc9bbb04bc0cd4dcb825e07a2153c2a70ac90576097815c9b4314d46e94cfd99fa034a67ac03519e933f62f08cfc9aaf19ac20342a787060a9a67ec657080d33e60728cdb9a06194c20346a3858a0c1234bc49f05f91a4609781e28d1f0bcc1ef4687852a0ada342c03306e119fe05f801a8cef0fbc6e545d38652174a339c3e519f10fb61f68d568bd30fb42f4466981c236822eec3f30bb9199e1108cda8c6b0d2c31a465b87da196a13cc43d04f1197609f8cfc81d30fcc074440787da101a0dfc109037d04a6082812882bf041c0af427584ce09d213bc26704ed0c1e1f7830686db0d741b6436b86ba0daa202c3ed080916661f8859881cb0fcc07240eb87e603aa2cdc3f10b35165e1f885968b3f0fc42cf430d87de0c32185c3ef06150c161f7830486130fbc18443d38cba0f4a2ebc65d0bad094634882508c4f1a4431345ff8cfe17fa2eac67f0ba9198634386848b971a5c2e5462f8d2e18ba303c6970c0d192635186488c2b185433b464f8c2a19ca326c68f0c99104e33384128c9b1984209464b8cd2104a1e9c64f07a5192632583d28b9719341e943898c920e22002c5cb0009366e2a7857901c2366a095c10502550ffe1f683fe9bb711042a04dd98166039e1f980e69baf0ec4200c3ed0801375600a81ca86df0eec1b7459d87e216726e9c553199d18061af860099cb0fe46724cef87ee33ba145c26b051514ae1b1852a813b0d9404e440f87ea103a1bac35f06e90dc61af837085af09bc16b428984d60a2218ac3f7062905960878164862f0fdc18b431387ee0c4a18cc3f706310c6e1fb831a8b5b0fe42d645a587f216922d4c3f90b51072e08881ca839304440e441c5822207120e3c111038d169e1fc85a68b570fe42d54d978462365a69bc5591a6d1996087866499c70efc6714cd787f6335a6e8c54f1b11373e061823b01e30fec0784dcd852e0e8265ac335095232d26e5c0e5079e0c1a6e4c0ad19870ec41f680d31aba330a6e3c2cd05f9049e093865e9b8b35d42b44db987ca15c42a78db89afb029c6be4dc38a9e362a6e0c3f7052a0e820f3c2310186079a6dfc271093e0c02555c69d0c631974318463f87f215fc55540d18c7e0e1c34b85df01a1100e1f684029b730ebc6dc4dbd8aa615a26ddc1e50b1536860558da09b731a542c54db78d0615926dac3f30156039a6d9c5e101a518ae343862a9b6336ac0694daf8986065a6d6c3791a5535fe1f885791afd1a8635183f10d42166269fcd3f06f60de466c4d4d893e35322e9c0530ba515ae2a9856a88d311a45464d7d8a723332328c3f31af9174e6d480970c561a1c2e945c9800a19442e44d2d87e634b26c0c0ab019d355602780d299930fcc1118cc88c8b0fe46c04635852a3552311c65d0c89176631185d881ab1a8c31a40cb81aa0dec0654dab8bc2186a1b7c35f06dd17e61af85f89b5311ac1d98053051e0ca41554da78cbe3696310824e8cfb19fc33e4da38c2e09326d0c5770a9e366a331c3f30cc51a562b481e583ca1a526cfc215015609243148d129b3b345c30c4d9b844233661f88cd88c170edc3054d999af215a2695c3f11a55365e1fd80c301e1179e2af83f90bcd365616683de8bcf08cc2f34d918ae236426c9c5771b2314dc55245e78bce15fc6c685ac9b1f0b0c1ef4d8d89be16f26c5c3af199614e45314d898bca15a20f2c6970d05078e0f1839f03c9361e2bb8d858a6e162a6afcd5f0ac9336666c80e69b070d7429a836c9b0308cc2f34d7f8a9e085c6954d7d8be2039a302c605049535ee27685869af311cc3414d0b8a7215a2678c54f19e12a961f683af07ca2a92307c35f1a15182e06785e5199d07760ee81fd0c161a5c30746098d4618226bbc6830ad1138e2718d729aeb34cc34046478d46191c1c44d738ab215742184d718ae234a26b7c537199d35b61e88d309ad70fd41aa83bf081d188631186208d531aa431dc67f0c7535a602880d29acf14dc2b44cd38aa6334a6b2c3b31ac7)) (q (ReplayFast.packedGroup 6 0x5a46234c2d98ce05c461640b5816a02727a5cadb159a05d45694f49846e18fc6c68e5c9a170ea468545678ace0de42b64e6b89c2396a6e5c3e7075211941398d799af215b2677c0e11cd51b2e11e855f017607bc6e5407580ea33ba364c6c90d96006a2a2c4170a89158e27085629e8f157c2ac81c89e8b14dc34a4eb9876e029c75c4f4384e23ce26bac54f1ae9333629e8ccc9dab0fac76a4ecd80c63b32066c3ab019935561db8d549c130edc7044df7816637da339c53d0ce53afe3fe8ebe9be30e946f84e03876e380a2abc5710aad0536018814c9c530eac714463587f218d213cc02904f13d061dc83708be317c407443ff87fe0cec32c8f3f8cfa13f2236c35f08d90c4606180f106be0f7c03283108d2b153c34a86029e6709ac215841b1e650db629e836c9d6f3adc34e4481896212ac3a3402b890200ac65d4f3d8d4a345c2c34f3b9a2e180a79cc3b91a953cde13984b116753cd6135842b08360ef4799c5411a950e9e1d383b30ecd00ae01587709e630884797c59901cf0e1c0734f2d9e5631040ba8c2a9e57059c0b78c60851708841454f29877a0dc2793cb17166605ac5834d419a82039a792c0c303d1379e3a6874304e61daa343c3391bcd16461a5868689f3069c27c45898b120f142c844f9895613e226dc333129d135626d84d508611976451853511390416082865c9e47043c0b28427003528b6516816d14013c86518817714853c7e51b8a0102d228b26dac0e11b69055622281550062046a78ec3f907ea14242dd4f1b832207aa78cc3e51d013c5e01d812a9e2b00f422c81289d170e947454f1382523c46237864f0bf53c3e01f807c99b701c41968cdb01d131ee1478325060d2ece03d8d9689b32ecc5f681cd18f50a6e26c829b06253c361668347096a0a1417c40938646024a785c3ad080d12ee69d8402805f124c22584ba80571dd4232873c804f00ac017802715ad3c262ec865e9a830e946a04f07868a103a782c081011a39240724b9583a22e52781c16916453c065e98c0102d62f7a77fcaef180205dc5ef4c7f839e2f0a5f1cbe115e205dc601414d829a341a5e5cbcb17c6316c0b38be697c705ac0b78bd6979730e4614817517952eb663f8bad03a62f8a77ecefd15c6059c58a4efd82da05a45eb4efb960a30a40b98bca9df3112c02f4ef786123bd61e184009abb0ec419e8051080e35747014035806a0dc26b1c2110986339266cc0b30aa60ebc1118cd9199333242014d57875e0cec6ab8d629de7139c6724ef1879a0c12156c27105593bbe2a0844d06e13bb62a083749aeb15c42b48d750b2d3bae26f85ab0b520e442ae837106e611346a94ee986b20d5c2fcc3bb0bf13b9e24882d69dcb35cc2d544e38b4e138c2d44ee38b0e01b472a464d85d60bbc163864d04ed3b861d884029dbf31bc0448b469dbb0e4c1ce82bc8a8b10942a24edb89623b662b481e50b213b5e10687c69d6b298c2014cd382e605e45d3460d99a618347224ccd814e3332733c3bf1ccd03061ee85a8815b02b475a40bd818202f26ccc5351b313b5625485770b1936666cc836a99a702cc6694ea7814e3a9a769c2d707bd183653d860c9da308b42d54ecf87d63aca684c3e51d6533361f48ccc86db34241b64ecd82ca06542be85ac9d972c7c0b68c329d9312c42c64eb38a6e3aca763c16702e62c42762c44f1a311ff61d787fc80bb02ac02e8db49d870f142014d359a6a1002760c0b3015a1e5a3fec3a9076e1ff23f0cec11d7e0ebc1db83b30fc13b061d283ab074e1f8275fc8010762273a75ec44f0a893aee2258d189d7314e41f38e389b8b14dc2b88dc50b313ade6a484008cd715a433584009d570edc7554eb5815620c2753c3e91d4d33661e383c519b13ace34a8d869d630a541a582be9d5f0d042024ead843202cc1f682489d570f9429b8e7f9cfe100a754c2830c0135066a08e8a9d4f02b429e8ccc9d4b09f425a82f88bd7345c2f54ea3801201620aec1b102b93a8603d831a8c9b19343124e9f892607ea74ec55f1d253a6e26f85a8999333243294e99868e0c5a74bc26f07bd3a5632b86611acd3a4e26f85aa9d2316c4747c2271d1b137c6724e8b87c21002744c4dd06253a1e29e8d429d0b08b427385aa9d070e7c0784e758a6e39d2740c0e1044215e469f447d8a9e15a223bc47708fa10c273fc66b1ba539f60278cc29cf7139c0cd464b8c96170c13a4e7988fa09f415b4e7784aa034a73ac5710a9e161c2b284ed0b2d39060388e410611024e03880929ce701c40724e718456354c2d34e3781c238da6e4c04f1b9131ae6358369175539be2d285a709860844734830a9cdb17cc1bf80e49cd715dc3244e698c7a17cc0744e479c8e0392733c47f06aa0afa732c5f30d19398e6a484029cc314842a04e5f8bb21a7a72ec57f0b59396e14a83129cb3119c2b64e5786e60dc42968271054d39561e682ea9ca7198431582a69c5f12a471782e4851701c407440778516112417e407381e201cc03b801a9ca30d1c1668df49c9f0a3c7124ce1868e3382726c2330b59357e029846b1abd392e00285510a9a0072724cd41080114ae0e1852a9bff18ac3308dfe9c8f0e141834e45843e03846ec4e4386160c241c28e41879e039271fcd3301aa38f62b884c90b2e0e0c1854cd3843e334a71dc39b063538e66cc836c8b93) (q (ReplayFast.packedGroup 6 0x3b5a03cc01d000a0b1c03c437d9c6a034a163c2c706420df4348c3eb076e3d12324c5371b12034a23eceef06e50df605583b713320c5619980510a6e11f2163c20d058e19a4190857701c20fac05583b707e6361c759869306fa340c32480e505860b140378315138d158e1dd860f0c020a04799876c858f02ac1db87130a6e1a8449c860f0c020a043b6854112860b1c291854f1b8a224c10881ed0d2101e629b80ab076e01e4473833300a211f60698ee30bbd01e629b83eb076e0fcc106869511a624240708d871d6615dc03c869d06fa0f4a198c46b07ce09cc6bc42c7876e250c6e88d5480f30b0c162863511ed01d603a831900f2006a00ec01d075e0f8c29b84030cae19842a98e6a844f089c672401d800a0b1c00e85370ac60ebc1f1847d066210047718654905714dc771447d8a6e0ebc1f183370802195432b8d170cc2361c3df890308fa1f9a2b1c7af075e0f8c19884010caa345c72942c78ac60b1c1d7853707c6083419b878708020b9e5518d42858f158c173882b0c1e180413582810eda14b41d783e3058e0ebc1f18337198a195c33085690ace0e1c22d8e7d198611d4410476d8eda1502415c3210a6e0ebc1f184030d42195c43988298cc211f2173c3af07c60cdc6628d830ca6195432b882b01aa18bc33085e10776183c300852d04e215a42b383870706116c06980491d620b9c41449378a6e3dec6a147b38a6e159a2b1c3e30f66158c1dd860f0c0209ac140820d126e14b42a0876d075e100c32a86571a2e198423e8d0d9a861f3249bccc50cae178433086551a2e194c06a8d03015614b41d783e30a821db46868d4301a615a42b380490706116c19b8e271d6224da686cd0d19891db62ad842d084216c473845638f661db46dc434b8696158a6dcce6f075e0f8c20186551a2e361c3e28dc3064236e2737c543120614dc1d783e30806195c330847d07c60ebc20186570cc2194c06a8d030a6e200c19b8e1b0a6e342c1c18e250ff60d2c65c82631931057623f815c8edb1db43d948c188b605723b6c8c10a6e33141908d0d198a195c2f086531a060cdc6c1876c918314dc6628d0d1206150c66286570bc2198432a84730ca6035468180ab075e0cdc6aa8e290ad223041c181ed1c4e32641a589c09cd70ebc2b44d0d8cae198468649038b6219123d9c3af07c6100c32a8d170f66240c729c20d1b0e1eaa481c60f077614b41f183af0806195468b8d43041a02ac1f183af0806195c2f086610ca60354681833701a615a42b380490706116c7588e2711a11ece48187b3066e0f8c1d784031be61952686c3af08f9240e1f183af080614dc32b86610caa11cc1d7847d0a86095c7148ca90b62240a49fc3911a191db6401893f015636d40708d5504220394460806f00e206d4097876d138137ce29a8ee29b733db43e6476d89c2066a23ac04902b90c8611585b11d390c4629a84b11be50b26258806d05d50aa61a58e6a800b0014079800501ea1f5c4ba82c912a20f8c1988051055225bc1d784010cae17843158661198638b470d42a9875e0f8c19884010cae18ac13982a9070a330a164c00501ea25d43eb82c911c6154c1d783e31d7225bc307852d1cfd0b2600280f512ea1f5c1d783e307f60b6420186a10cae25bc330860f0c0214b422685690a96153c4be823f1cc20c442d64297875e100c32b86610bc23872002c2c9000a25d41d783e3108a0b642de876d08ea238c05d829712a20cc4067840112de195c79483bd1ea609c43428e5301b611ac0f788a0852f1db414b8db912f90a5e1e080bb0e661cc41fc855f0c8a24640708eab06be3ca41b9846d1b821134146829712ce354c19080711cdd3aae32289191eda25ba23ac00505921db44ba84751d551db629a876d077a25ba755c3af07c6254419884010edf195c3308dbc88eb0b2400283c108ea1db6296853506e625ba23ac553000a25d41d783e31d690b2600287d7000a25d466286570cc2195468b83af07c616f475588e30a6e361c2b489190a9e19144be400581f60012067c33104e611d42004005800a033c43a42c78a9e3ad2067c01d0f29027e2278540803b0edc1f58f70800b3dcc4028edb120a00141068940800b14dc05583b70eda1dbc1f983eb01c215dc6c38eb30d261a7434c837d0aa2153468182550cc20f4c07280cf01a6159c16382c90072028c04f804908b600140ae801d08c6230a76dc537076e0fac2a98eda9ef71a4c1108d331bd53de629b847c9eef14dc7bac4b10b113dce1f583af1ee3100c32a8f6f8a6e0cdc7714f6d87d60ebc201835d1be214d432a8d170ca60fcc1f580e10aee192416d85869ed7154c6b34ee39a2e18bc1f584b11dc539ee09781b11cf53da61de837282bb07b40ae4f6783ca159a7b2c2490cc618641e88d171b091a8675c83870d41348e1df83491a453d8e162807101ca38841834f618346093a7afc0ab043a09346f586a70d56178453d85f5010a03aa7aec21d0cc60f446954e5581c208543284d7d878a3952350c3e71af909362a7821d049a194430b83d10d413d6e29b8f59895216227abc56503ca161a7aac165082e3462769c01506ca3b4a6bcc3a91af13d4e79483bd1ea30a241b942b382a60acc01b4f4f97ea31940b98b389e033c047a7817502ce31327a7cc7502de30ca7a6cb1f06d22b4a616cc2d02ee) (ReplayFast.packedGroup 6 0x16e2156c5b70533157c1198d0c849b0a3c156417b843a0932049c17b01fa024a05cc0b905310cc6198837b1ca90cc610a833086ff137c27389c2866339541c38590849b153c126837b0b2105ee29b8e9102f50b1e2b08dcc855b01c416285fe844702cc03880ea82f720d415688e10aa605ec397872d012614dc306891704460cc44b682c71a150cc61e08f2906e611346628d731e91088e41a82ad11c214dc1f58979044612c447b42ad812602ec0bd83c1106a0ab448b85e7106a0cc44b683a90a6e0fac34a8978866320d40bd8093078202ec156891706be3ca41b9844d0a82147c6e0896500e20cc47a4897886630c8c162853707d63d141bb83071dc618da156c53707d624dc6a189790d260fe42af80d5055a25b42a1835d0f8e0b0c16289651b8218d42de8a54855b0d7c2368dc1051a0dfc4b2417b906a253c19983b3012614dc156889f02f623842a985691dc61a0a156c3330766014c23583310ada25b43448f290c5a0ab20bdc8350a6e253c1d983eb01260b64679817b12d933ee2af82331cb933ce1de8f530d0a33ca153c3b3054d33ce05d81ef01b529ce2a98ed88edb02ec02a81ef19e51a8e1f58ec88c870fac6a1463381c20854319837b0cc50dfe162807106fd18ce10a80e10492198c188861a8c530d347094093906a024c7324349877e0d2420746238c4218ca2ffc0eb1c420dfa2e8c55f047a3db2153c36b0c8611cc3168683054d172e23385668b2333ec2b4449b8aa61eaa1e9c49b05ad0c7e31480ea84e70b041ef417b84e60dac320817a86230e1c70640938bfe024a176c1a30495024e188804d01261f5c19c804d00da069c1e982ed0ba219ec22d84f909860c7c3e9807101290c7e6748d2300de29ca188c04d01261f5c3e7846505db12a419c81a707a619ec27e4093809a0c7c1df8eef06aa1f6c17687d50a6a0ea42b8854f07d601b425883111eae1a7422d85d70c460dac13882bb0b22012404987d285db0c7c0268eef0fb615c403684b105da1f4c162807106460f4c31b85d1060e024c04a828d00920684733879c85db0efc1f582a905860dcc7a0852d04e2161c55582ec86ff0c8c183431f809a0dfc3de804d11b21f6c3e783b3063d0f4e317806d09623b8c6f982e90a5a3d0c3ea437f809a0fac1f980e10aee172c77787db0a9e08846f58d9b0cce1aac1bf807107a61db43e945cb8aee038402683eb07e61f3c19986a30fb617043e982c500e20a3c18386370c7a39b42e548d98b5e1c7e11b8e8c8e3b0ee41b9451d84da1472326c1a5049d013602685ff8a6e3a4218ac49f0b1109a63178d171c6105ee34c8f74820707d4654404d876e0c54256871d053a02ac1f58f5b0a6e1a7434c869b1db2095431886230cc217fc2a8854d1c5215b4230833900da069c79e80d302f609a402681030c991c7618a853701560ce425683b707d63d6c76c869d0d3215442a682550c62188c3308e290ada1194230871f0e3a034c036804d0c991cc60368b50862b083c1db83f5062a0efc46c857f1dde1ccc77583eb096214dc7ba835f1d523b6434e83df0aa618c416188e305920c8c39848d98a6e1a841db806d11b2153c7c048d987ea25cc1f584b11eea0d7c7a0860f0d3a09c4140863105da39846c74315841e3dfc1db80ab1f06154c18a895111b216bc3224f7f81561a447bf4f838a6e0edc7c0c2c70ad13dfe1db831512a93df62a78f5c9ef7178430d8f609ee7157c11e85ac9ee3157c11e8e92919b23342f288d480eb0a5403a4f6d8b5e3a4a79fc1b3069a138428a4f3d867201b425682ea8b8316bc26e834d0b82103a398ceef0e62259c2d1c55f07ea370414a8349018a103c16a83df0b460c4a777c5af1ad517961db805108ca034c2f285669dd71a844b74edb86aa11fc28a436d814e0db276bc55f047a16aa48ec5710aee2472767c0b30cc5172623085c89d73087410c89089d6b14d42c54eb187d612c4755c2490cc63a7630c83d11ab136362d38d8d0b593a467ba8e7f8d3e39c63108f609cdf08bc0cd4e6b883a10b42a04bc3980e2f0c0e68c8c9ccb20d4729c0e3020138e620d842b0a8138d61d48e38906b03ec41a4a3b942e28240e68a3a9ba3014c3d14dc5882e10642c2428987720dcc1448f409b7312b40d3806d16390a6614c846c9b1319941ef42ef89260592174c2e907860bba6bccdd31cca39126a2cf3f0d3534362738e5c99df14842c24cc5882e10942a04cc380e20c1a4e3c5210b0a105c73048f78ae223da4a1c55f127304bc0f181e9017e072a1abc4e706ad20d607f8834920702ac73948f79e7a37aa473c523013d234e223844906e920d612180e3003a12a441a82d9097a224e12f8257194d20d612180e309d603fc00e47c787e633ba163c2c70d051e4e29b8d0c8d470fac49b42c79a2e3dd203cc44f02350076002801d00f20b1c3c986a30d223a4443c46a3906a0edc2a98ece858f01e400e8005041a0b1a2b1c53719510b1e16385530c1a3ae429b89391ba61a046998d45128616c411687110e263baa163c60d0f8d01e600e800500f220b43c983b7058e20d44818879063f0fac7a242c7876e0fac29b8d871d661a54349869d0a960e0c43c80d50c4608ac2d88e290b5621b426184dd0ac6219c428831f0d4501e600e8079058e1ed23b6c2c305510b1e00282c706422022163c3eb126e)))) (q (q (ReplayFast.packedGroup 6 0x195c3308f56803b117407d801d041a012a253c3f71b291286196849b80e2118606a8d0307a20f34723404b875e363c32a8d1707ca1e4a00ec01d01f616c40258e8f075e0f946c786550cae345c330849a88bb02ac1d78d8f0cae178412b825b04be034c632808916710a4e1fb82cd068e0a6c67084b509663582112c3510575012e190801d81f6012c112801d1b222032148c3af1d2a363a00ec3fd01f6090c0718225003a012c1d78d8f0cae19847bc83af015626e414b826913aa17e44ce4269867a014467e422b8a6e39b2112c3af0363363c32a85371a2e39b2025c20d009502c63e285a8815f01c472140a3875e363c035c6570cc23daa025cd93044a0c0c0d8859301f60ff4051804b075e0d0420386590cfa195c33086551a2e1f041f186b70d66090c1fe84a90a6e09a42c3806900d60f442ba8573015e3c1427e868708ba11842e28675099d02be1c380b1015e17242b2404b87fa03ec0d880a300960892051c24301c60a42025c0ab075e363c32b85e11aaa198407d824307fa012c03785371ba6028c134807f01a5028e467888f045639ea025c34101560ebc6c786570bc2198432a8d170ca6340c1f280e507a2037c06e85370b0e12a425084a70e0e1c0c70e80d30cd6028c0258e4a844b06c407d8243075e0ff4071822501c224cc00e89a30fde0cb403880ab19f1089612183fd01c60894148c01d125508961d78341080e195468b862f0ca60354681859304860f9430986b30d6e1f043e184a91e1a0b141128e251c820f4406f80dd05d60a4c14884c50b0e01ac29785331bbd184e1d78341080e195c1f286610caa345c32980d51a06184c038882b124d184e05580e507a214dc2c384a9124e389c72083831ab9131e0288dfc86df0e1418541b1912a03ec6bd81b109ce396c26387bf08ca0dbc3d585531aad0dbe07d87bf045a157c2d5826304ca0dbc3cd8007090a06b40298a8c898f225407d8d7b0362139c72d83af0682101c32b85e10156355433085371ba6034c46685e50ace0124460888c86df08b4165cf730af6250a0d8c59304860b2c1d78341080e195c2f0862b0cc2195468b865301aa340c1f284c70362248402884651bfe0aac49883831c5a15920d8c3af0682101c32b85e1015635543298d0301aa195468b866107ca131c44881b1045a196433e836f1ba62344097861300de066c3e2c4c309f1184e1f280ab01ca0f44255858686df14b429a836f1261131e05580711c4e3904072838307a214dc6ae42cb875e0d0420386570cc2195468b865301aa340c35986b70f860f94038822501ca393c7128e4107a21efc1c18d5d0a5a14d41b787c4844b01c41f283af0682101c32b86610caa345c32980d5070a0e1c059830706160f3c1e682cb098e336c6ae82250a5e14cc2e286129af724cc44a4d5d9af61592499c3af06823e9244ac895065a0cf46c98933124623e62738e5a91ab37bc6c7489581f60ebc20386570bc223e47d387c9015603ec3e48d55112a08b427381b11cb6248c6ae8ecd11a9396e16683431cb523e61d784070cae178432980d51a0603ec47c855f04563e9c3e48933015635547208895098616ac1328ecd8abe04bc0cd8ecd032d3e9e1d78fa5880e195468b8da187ca361a47cc6570cc2194c68188f90f9223546d08d5d127617e449148f981c239143db890311f13e8e02880969f3f01444ce4ef58bde340c31d86531dea0c1a786c32d07c610043298d0301aa3e7a139cf0d04e50b4e1a382cd05360fdc14a82d31ac212d413e8ce09ac310c41608d609ac701c468180d501d6358c7204fa18abe08ac2d54f9f858a01c47234df580de37d27cec0e51c820f1c06a86531bad3b46744839b1da13bde2f78d030c76194c77b4ed189ba3b42744c2cd068e3a227cbc351057d18d6166863498430cec7cb4aa995522fdc09b8c2087ff11941ff4f9b8656252a2b5c4670ad53e6648a821f11bd0a5e1f080a70a720a5a7cbc32512cd0016002895c9f2b04741ba4f93823204a2737c12f1cdd39362af8e4c8bbb14e42ee46158c2a17ea7a8cf5106e1398e731861e9f2302cc10c80ea9f1f044408681ea9f1b024c3ee4f8b8a5a1c727c4c23719c93e1e22484471a9518f631e85f301c93e1622484b89f07119423588a0883f107c25c4f819b0e232a134c3e5075e038c00e84a9066a100413486549be712ac6f94f7f893e3c9c0b881771855337e0558cdf01c90db61f4836c893714dc6c3849b0ad134b61f28d2c9edb143c2de4dcb8a6a372a717c3eb1c5d2a161e38a849a8b35142c44f6587523d5e29a8dbc80ef01dc17d4f53843202cc3284d8d8abe08f46c64f45850a0dd27a1c5b91e7b15fc2e54eef8c42092a775c1af04953b26070828a9d5b09542fa4e8d9b56093a736c4ab0b11399e2728f72818b03140f54e65875e363a72ac46b0acd38c613d8f289c3706a41274e0d872a0f7a6f9c1e50b111a5e34b85889bd70fa46a14dcd835e01c42f8449d886212cc1678163093936962a183dd1cc20a1422382f89b370f341e18d849b1f0f942014d7d87ca19ae1d7866a8b97137c7b941ab8b9606ac686cda50d1933ce0538d76926f02ac66648f78a6e092430d8661106a3d941e38662906b0dec70d4695896201b46be86a286230dec188463787fa179a2ffc5711a55088e10c82228b230ebc756456d8bce) (ReplayFast.packedGroup 6 0x25a4269c4a7072e18fa1b7c3e507fa16f42bf8071065a250c20282110ca616a406a8d6309860dba23cc3e509a60a4c2bf889101f600142e583e50afe22b423c867711f615ac10c8d3a915b137418b46778afe0d7c7b484a70a5a2a2c47d447987f215fc3d583fd128601c41968219080a1bec329865f1e9203542ec8391072e0e6c0d183df012e0b0c167804918f635cc47584791f2d134e149857f112203ec00284d30b962392269c005112203ec39a829307f215fc3d583fd01663d2449983970ab215744b483df0cee0b3c4a9843106a212d413e83008527224407d80050526134c4ef897f0c1b0d041f2852f0809134e30684d3115a08742b8867307ca274c48cc1af1d5e3bbc32f49118ce626fa456cf690a5a349a269c3e512f625a41a084050caa345c488835f1ed23ca425383f7850a3982149ccb51122001445689190f021dfc4e583f7059a0d1c269829b04e60b4c1498d6113ae267c226833d14c714f465c491987ca0cb420286530caa128468b858b0a5a3da429e89d6915b001444880fb0c1a22b42b586551a2e298c1f280fb122327544b8460d86060f94488860d043a250a306c3e512e22464306491187ca3da4196852d122210122b5cccb1b1e1d9c3b189bf075a15aa456c3671ed23cd42968d27115932d644880fb07fa16e2556c21d155930861968532951b0cf47854a63843a34ea4eac53d0c05250e19684050a66194a306cccb0c1a1012499c4e1062d19de1968071075a196c14786531dea035433b4931846e39722cecd031a66166c2ce83d101cd0fb610e86170c3e0fb46998d491d860e02490c53d1cd9246629e89119e761952454c051115123767628f451a312346137826b05fd2336255858d8ae21632460c341139122b639a897104e625a244acac301122da2448c0e307fa0834080488f84d22632446c0511159222e675818d1cb520ae4158c2112a120ae19d8f9a8e0f16c474d463787960d0440541278156049a309c071065a194c68180ab0c260f1c0724613815639f22b5c2d304e6264a269c58309a60c5a299c0d51a0601c407580e9070a378a22ec0ab01d50fce1d88d8e87970f9420243578ff2272c47d833587ca0ec4664431787ee0b341a38e0d0a91015602a80b085b724bc6cf87f2853f324c1518ca081630f0476e80da80d70e4c0f5400581c60ff400e810100d61acc1d78d8f0caa345c6d083af1b1e196433e86570cc20ff416d85bd000a0cd4058829f06ae1b2c18b8706866b0ff416d8005075e363c32b86610caa345c3298d3307ca0f2c19a882a879739d44b042db87960ebc6c786570c56198432a8d1708e6194c06a83e507e602ec36585cb0abe0f6c2b7857b0afe1f1448883171116245419b85871abe184c16d8d8b121e0e0c1e08dc10c6d0fce1f283af1b1e195c33086551a2e0ff42998f490ab21f147bb845c87970ebc6c786551a2e3dbc4b083e50a6e180a14fc3af1b1e196433e86570cc2195468b862f0ca6340c1fe80050b7a0fcc1f280b1066a12a41ab83171196161c71780b30aa615ac1e883cb04e2222c6ec86471e520a7c7cc435787fa15fc11b84bd0b520d5c65a40b192220d042bf82370161117646d845d12b10bae25882ea8f8f195468b83e51b091f161de847c8c270ebc30947ab86c23a5a035c3af1b1e197c3108f6100d5184e29c86128f370874124406b875e01ac6c7476d865a252a306c32d12c50d7617f8301059a0d620d8cbd5180605c4578406b80d60074107406b80d600741fe85e70362183432b86610caa345c035801d0eda0cf41ae85430a6e1e6c7c1856686bb0ebc7b4835d0a5a11943c9897c8edb00740d8860d0cae198432a8d170ca601ac3b685430a6e39543cd879311491e6e0f783fd0b7232a23c9c3e50c051db67b483bd1e6a14b423e842d04e61e4a383c7ab123118de4898071065a0c1a18ac44d05fd06c600e806b0ca6195468b860d0e0e14dc32b8661075e0ff41f281b10b7a1e6c3228637062a243c48c876d0f57396444546379a8624520d8c3e5003a01ac32986551a2e183438385370f3618dc6a1890f036224523cdc5370f3615bc552479b803a01ac32986551a2e183438385430a6e0ff42dc8a5514ae0f7c166879387ca180c55284a112d51c1e1fe8f691e5214b4226827b1cc20f946a1890f0c062a944aa84a10c8a39344a584dd0b79183600e83fd1ca515962b78d8c86bb18ac33083bd1cad0c5e29685351ed2245218ac57707ca195468b865306ba14d46f887c70b0e09c46a641b186a206c2148c2cd062d06c668b85351be209c418a830080d706c42c88291075e01ac1a0840680d706c41d7806a852306c466c855305220074071897d07f218346c5891912de15fc1af83df059a259c1d783fd02023da4196852d14c6101a14fc28d075e14d46f8856504e20a7c22d890f078233422e4c2cd0b911ade0d786b68e07085447b41b183621ace0d186b28d6f0d046d384068d670ebc33acda71b1d06c600e8291075e06c4471461387c20daa2e4c3df072e28d42d3818b0b4917162bb857389561632148c3af1b1e0a44297ce710cbd0a4600e82910aa614dc29745339ed63e02297c3af1b1e195468b8653154a1624250849f11ba13f6166834705f9133e23f82b6803b364400e44c5859a3a62139c35f07ee0b341a3829b04e511761d78d8f0097)) (q (ReplayFast.packedGroup 6 0x253c19489648b570ed46b4459f818601ec0784579814e2abc714456b9772073464045578a6e35f2299cd171da9025619b806d08d23c2404a452b94fe1c72292c69d1a923a2a269c439020a09d431385f6898b055c06b805689430cb41e5448586f60e14155448389320592145c32d05150c261fd87aa805303546998308804f080c16581cb002a3d52012c027004a2b340168ae6804b00940148b8a88f32e240e88bf288d30f8c19b8404887f0d7c1b18546879f0cf47d1436f8abe16b2184c30b06120e0c70a4357887e120a128c32d015e194c23c836e81d303ac0748385070e0f3c1e8830d0d52167a034c2670bee189c128806904e90b2e00580090406059421281ca835b0a8c13a4127843618142ab4081875e342201fc081007e03ec1498a8d1996049c78c89551c6225ca093c90f1c622452040c12701f6197c2ec86531a0606a4149800507fa246c72288e50102157c27386cb047a396c2d588a312a60cf42de84c500de15e2040c293000a246c040897e824f194c68181a9024e0a4c00283fd01c6040401f84a11c8a08b41ab87b91016157c2738e851cb6099413187e505961e9c0038485035a014c23444a1824e0a4c00287ca87b738c44e040af81aa340c05743c18bde3bdc31d837706150dbe202840707860dba0d4c4a10a4a00140d4832d067a26342bb8e31122106a625080e10ad6149407d8005078225a410a83e50bd2101412586530352340c45e8e450d9623ea1e0c533094215ac29280fb000a0ff410a83e507823a2c32d84d28783085410f88e51b1a0f741ed86cb1146157c05d87350e6e084403883f90ca6197c68180d50bb214ac1c2830b098616ac2de857912a60f0416383511d4a354a2bcc0530342025a250c56b0a4a0a4c002893500e20cb414980fb000a246c1f28943080a0864329865f11ae12842ec86cb112e06a404b8053124a38c4339893c8ad7149407d8293000a18f42bc832d0ad515e6002852501f60a4c31e85c501c225a44e585791a7e2ab41f08653137e2a342e4456b800a03ec2e286370ad518f64a3891b126a087419685338a6615ae329856a8b8b08842e246379a063b2429985c5842a25fa295c0e101ca344c6824525824e00143fc832d05261f2c01f83fd01c6040429585c507ca08b474985248c27101432a8d1704d11716002855f1a4a1ee2295c3e5024e00143fc832d05261f2c01f83fd01c604042d88525880a202c32a8d170b89049e06481268a2f095c0fa4477845a1c1a146c55b0a550a2e1a0833d131505767c282fa824f0ec4055812701c205741458ceb00de2352145c127007e0014145828d08ee18dc19688c088ef001401f812705160a34681865302ba0ec407183fd02020d441f28401065a1d643ab822d0e0e137c0da8e930afa145c25a8d72851b03841d880ab01c639146da80e508ee08440388d01118223ec1f2855f080216ac32c84c30cfa13e2145c12701c202ac01f80e307fa040400285b10516194c32a8d031a2e03941348d0082bb049c01f80e307fa0404002815d0a4a0d5c14686130c6f340c3298de48c270b3407080ab1b6a0394108806f0c25149607083b1015614940728071111d149668186530a4a2a344c645259a06194c1968de488ef038472280e500e23dc447d415d824e02ac01f80e307fa040400285b102ba0a361a0833d133505761e586551a2e0574134c3e50b8905762d883b104d2266a093c3b1007e0a4c00283e5024e057447c8935051a0cb4724428d8e321c5c1d880ab07f224d4038832d01d6100410886530cbe03542ec8e271c820a3426185a90b560f6c1ee857b0afa0e441cf855f0aba149446b827d1b92225c73c847706a20af44a28049034e025a0aec293000a0f94093803f01c60ff408085b102ba195423985f91c5224f2093c3b105260014492863d024e196a309c4e70b9738ec2d543578b623b42173c3e505ce363a145c3b1198e101c19689c882bb1f2c6638944810303846998d030af23cc201fc005007e0f9404086531dc218da040c00502ba0f94149803f0102172c681828b19d601bc1ab87cb127a3b8432a84731c510a2e00283e507fa1f846c786551a2e0a2c74085c513bd0a2e4a388cd128905760028293007e02042e5835f07fa16d4071810104ae096c2538dc51cc20dd414388dd1e9d0206038832d0796194c681828b128e38fc4a2403f852600140ae82cd068e00fc15483e507fa1f8420186531a06184c3e5863d127a02ac066403f852600142fc803f1a06194c546899f1e32249201fc15d0bf20d1c16680e307fa040414980050cee0cf412d825f18de3b7c5a382fb156202041438059007e2dfa33bc99f0fca38dc49246139bea0d5e07080e901ca088433b415d81c60ff40808293000a0d5c2e5832d0796194c681828b0f960ec40938613009218f40ae8896851701c4070828b01ca19de055880e8c7b249402887ca8b9724d478c89ca86af0a4c0028357065a0f2c3298d0307ca172c7408e451219172e3e588d7066a251a2e4ce31131915ae038832d1286101c1e383c306ee03a47108cc286df0dec1b744d392e238c44a94479878e10121b7c0710c7a0c22149c293000a224407d847907ca0ff42de86450afe0dbc2b586770b9202cc10c84d3118226fc6a083d112211726322857f07f2242c47d81af0b9115ae1fe85bd0afe) (q (ReplayFast.packedGroup 6 0xc841b086ce8bdb0c843678f3d0bd90d8637086af07ca0ebc19684010cae1984309826f06c23ccc1c683df0afe3de437546139b061b722f6c6bd07821b84371832b015e0ebc19086cf08ce1bac1f28d351c310f063a880af06421b3c36e853507d21d642bf86eb0a9e342c79d8682866b09ac1378427083612e417c425180da2d0a0d0c41b084e12dc38486cf0e2a01c42548b78815f068405786c30eb215bc3a882810ecd06860d086e7015e1af43618775065a0f946eb865f0c423d8407a8736834302bc35e83210e32005c00980e300fa1b0c3ba82510986038c0d0810084a302ac038832d07823e720d0c2510d86119c3c0807109921dec0da81a11cde0cd437e41a18d86003400986ef00ae013c0d08a6a88cf0fe42bf87aa815f0c8438c86bd04d603cc373807101fa1dd41968f290ece3a2c3298d03015e308423386fd1f22083439b4467898633ec3c0821d01f61cda190c46711ba184c2f6846711f21dd446e86bd01c20f9437686c31d0234b43c0821f06411bb61358f29065a23c22f6c6bd08ce23e43ba85ed0ef5184e07a86e68bdb0cac1f2861286430c8437e44758a6a1d72233c8dd01fe23d447f86bf0e9e237423386690ef21d6c2d880e30d7a005c009807d00e208b45ba446791f2119c6c9877088cf23fc47c874f11ea1afc46e86bd0bda116c23386ed00e211d437c85371af111d60708475076e337a2f6c8f90e9e23d435f86bd0e1617b433087b291ff00143a7476b8a6a1daa47dc5350ebd23e607f88dc91eb03ec46e475b843e0c8437c474f8e9e23746c980ff0dc11d3e07a88dc899f14d43a7435584d600341368013077e133c1aa875a91e314943b348eb81261d12474ce8b0a6a23ac32a48e398062d440b68c4e91bb07e4107475b80ae0ae2307c3b70c1d1d461dc8f328e9f162c68b8db6899f09ac13683bf06aa133a393c0e101563d8a067c3a5019d1c2e070890288f3238c5d681cf08f117a62f482488db709ac13782f88d7b1d4435e80f70db506f610981bc8d7b23a435e88dd0e4e1d3c3ad87511b3e1c2c2bf875987ea1eaa3a7c8e90d7a15c43ac82810e9d1d6613587511c723ce23a8c8f10eb623a435e87510762363c32a8d170ae20f946c2875891e323c447486bd0eb21d441d883e51b1e195468b88f51b0e1c2a47ac57f061123c63ac8751000a1b6a475cd171bd523a647480fd0ea123a63ac800501e61b6a46ec0ff0ea223743ac48e3975a2edc0e68bf291bb007407a86da91af2b94583816f166522de0bc8bd8886f34846a7402d886e0a8c016468984063d52316c15100f114961f285251d0d147658b8ae502ce2c1a15fc2bf057609fc28e45ef851e0c9c2648ef11c1d0a5e0288465067e3594344868b0c5a095414b40e9865e087426485ef00e203a23f9c3a90a6a29ca3a5c07106520a3c0558e0b0b5518ee01a8ec4835b008c0d6460f809e038466f4601822e3e5202ec3ab00b917ce229846f090a19b2260c3bd1a9510f609f84570546008c21e84d3020a12b4788402d805a1302095c03b08ae04fc09541398062341a01ec13908ae00f47894485823204121ddccc5097d0db621284be860f081429481ca852f12142d540c5852e1fcc06289b501e600144314297848603144da82971cc9031607b80c510c50b6e08e8d4a852f195c2f0862b0cc20a5c4d782db1312014419e85ab1c5a20d216dc6570cc20ff4064860f0c0214b42268dd3199e23d42a5838302020eec1af86551a2e194c06a874d0e960fec061823b058e370407889a700de0cb418383c305860f7c1608d43125d0a061d5836c818b03f43f980ab11ee086447a8f7b01921d343a58d550b56333445b8989135e0efc754837106e611f41408e610ab6148c07b886311ee0b6c108820b025e0584062405d842a038402e459d843a16722f7c5f30d5a17bc31d80711c7923560278387119b0de406945cb843a1812174c06d09620ba2185c28f06520c2a164c2c50591030606085ca91830ca470040b7816e08d4078482f89ce0a423dbc2111c450176053805c892f125c3db88cd11c6230448280f7105e02ac66688ff1ec2186c2f085ab11d2242c02685f911e10c7e10e831f0f35230646688e30a5e235224bc0f301fa230441742d7892e0b5a46ac3e51b1e332c234865b076223fc47888e91c621eda2ebc5d70c3d233607a882f01fe23064828005121506b621c81ac87bb0f745e3813f15510f76089814115510e76120807b0b5a0f7418d839d01e1191e1f4853519e118162b886051c09184629c8e3487df086410a88d687930444087820a86230d8c0e542eb9eea01b455582ea83fb33dc6d441dd87de154c0598dbd0d02035432383c9198506f62bb8537037a154c0ee83c71b0a3acc349837b1bd907762a981fd03ba0c4430848bd812625ea450c1a30342069c45048a98a7a26b2447c537111d225e29b853d10e1107e0b88bc8882b105420f45458a8a37e2448c5370a7a25c2447c53d0ecd1f8629b853d13a5125624a830f05ad1d5e2a78d0a829f053c6874707865e02ba365c14b00bd19fe10c88f68cef19fc2184291868a0a42040c55301010fb630b83ed0bd234cc1bc8d6c8b3f08ec2cf46598a9e34aa325ce830b5918f610e859d1b4518de25a84308bb31a147a842898d0a0a22133c2670c9517262e4804f115117266e887de8b8b) (ReplayFast.packedGroup 6 0x16bc7b888ec80730b243f589ad007203744d542c981fa26a42c889ac81bf3d7c2ab4039800a26a401c88d91ebe26ba06ecf610956186468b82c90b1100e66cf8928804302ac10e85710f3614c429d86170c32186c69586631a06167468b85e106f2155406e80df08ba16340698d81091200e40108dde8aaf03f43f540299406084410d821d141623b442d89a1018603c403780f713520cb42508653005216542ab89ac940715c45014a0b842e086c10e892911da2ecc42d4a038cb226b24f5cd3b1b1d27860d08aab0d451a962b88d311ab21a92033c06707bd1146214841d08a1260e0b88a9c93032e5460b4943953e04fc60e48d79742318c0e88c548e271c4c62088d702da2fc249cc1d318b924d65718bd702ee2f9a499cefd1df524be5a781d1165124460b4817118b6074463a48eb84da09bc189801c91bb138400e84d48ebb23745c3473b91d61d745ec46eb8dd61cea487c1691741051e01881471a0d242e5cc8c4303a230da482cb9702ee2b4247fcc33162205dc62646ef8dde05a40b88ba68ddf2b4c0b58ada8ddb1bbc37648f98c76352a47ac16702e62c4a403c80717c11cee39d841f91ea05e420f48f595c205bc58148eb9e5a23aa478caef02d22f4a475cbcd02d62fc246ec75b02d62e3a459cf21116627a22b5c56b17e922ce5188175148522a65ec8ba1039a3152403cc3502da2c823fecc7702f22c823e3caf117c205a45ea47b382ee28ba3d5c25704be105a3bcc5a117b1105e6548bb903a62fd20b2c417083237540b241c798ca31140b48b38829305246874015838e0714212801502c91dae0b78ba68ebb3cac615475b97362e5c0ba8b848eb305a456e474f833a2f8c0ba817316a11d0e02888148b5b15ec28f85ac86830d0475b473d8afe082a39dc6eb17ba30c40b68b1c8e5f0fa42b8854f0a6a36ec68543ef87de20c410988388e27235c0b8817917991bf66318bd9039e31522f4c0e1042a17a237cc0c3047601ca367ce8d01a515f61da862b0bc2381a2a2c5ad0a0a169a1d1c3a308fa0eae75f87fd074a0eac40344cd8af615f42728ee4890f17e42434443821a043c0cb4131826207a20f6c1ed12711106551858686cb3e1c28984430882352a188c3b908f90b8609781ea85bf14dc29e890082bb057425e426186ca0c42073c0e71bd104f609e86cf149d04f616f82e0823f1334505854502aa133450585450062098450d83d906c60d7c1b28a250df2288c4f586fd145228840a88a03023e0da451382ff05c622cc09e81d11432287c0f081c88dfb0d8c1af8ebc8df3133467a8a0a8a8b27841308545143509862668a0b04c2045c26686f9141509861308a288df3052c5104261899a282c5108261144a11143654261940613345058a210296047451183690df227841ca838b08b60a8c15e826113d60d7c1ec806d13020bec17f850b03711be6266814d1415151604489ea899b13340e98a0289a70a8c26944cd8dfa1be42668a290dfa0d7c2a246fd944e05e44f546f9943605cc4f544cd8a1228aa09bc13708b23c5430a84cc8ddf3dfc793816918811bb67bf8c608dd71bac0b9817702d22f42375c6e715da059c58746e782d605d456f46e18346224236ec6b912c11b3e1718a488d93111c21f42e185c2292a363c33d06822612361c35f07bd1afe4a78953000a20ea35ec3390682260a35cc0c513751abe7a68b188a3b14743578bd902d22f32357c17302da30aa2fac8350be909de151827687db08741f644d38046134a344c3e90d5d06861f581a085130ee414440cf87c6033a1aac0fd06a918b616586888b47147c6ed43d3806218b2033c06707a5131e1d984c685670efc2d1415982b20aca357c3a91b311aa61f48e868617165c354830a826704cc0f4428d8b020a32353cb9702da2b4a16dc11705b51a5608a8a7917de04fc5e2466b839a0744603461398d631e22d0cbf102ee2b921cec4930b9d0c8663f8b908613017c683841700120592164c5371151098e62d8bdd039a2e9a0d0c323059102be4208535108d012e12084e700f603041ce85a10c9500760d0804b01c602bc35e842b002e106c00980ff01f60c2403e801d0d7e01c43a5873d0bf214fc29b8b7104c62e0a184c04b015e007407f804b11d602ba0d0c1a10096038c05786bd0856005c20d801306120c8439787590ea215fc29f872b0a6a024c03e872500e22e0c2db835301fa2df41aa83290e410c8618481a1009602bc1908467066a1de2190c309009602bc04980fd03421d642bf87510096038c05786bd002e004c03e83210d8e0cd60d185ca864310ac20d853f04d60034136801300e21d2c7af874d0ed61d0c0d18b71077e0d3c15c84c516d5068619086130096038c05786bd002e004c03e81a1000a1c4a0d0c0e301fa1ae43a5870106aa1c54197840d066a0682309c3210612012c05786bd0e2603f404986b90e12338c3a58700861302bc002804b815e0c24309804b0d7e09ac215841b1dda33cc3ae404b81ee012a31cc6390d4e17ba184c3090095184e079804a861302bc35e83090ade0ebc19687c7080d17b668b86a2878314d439d43618c5e1a52025c6bd015e0f041b08019001a004c00b85ed0d921b841d7826b1e520cb436e804b1d1517b61b083c10dc202bc35e85ed0dd6153c1358f29065a1b741f085390cd50d861e086bd015e))))) (q (q (q (ReplayFast.packedGroup 6 0x14242d98181036603e42058120857f1374530412183ee1c4c08b811d05b60aec44884fb153d03e60d9803d0302062428880fd0122143c284819d0b5e16cc1fe87db0f3a1e242b887f30a9e03f435d806f081637dc333863702420bf43d687bd0fa6082c03285d303820afc3e74091807a144428485af0b6603e407b80fd00de06740c081b307022324407809100da12244dd43818ae20e0412786170c36340c2f0845d043a207c0fb804f012213764c18a8288bb117469588d5103d0e063cb821d0496185c6818d33070203aa07cc5b30b5e06742878511007a06140d980f70a1201bc07e84dd0a0a20843cc804f012201b44318301023a03e2282c5b30b5e06742878511007a06140d980f70a12060407e84dd07fa024c24486dc89bb03f42b88605043a07dc12786190c36345c23584dd0cc2153c6b744dd8f061e44279869489130c0408e81f70e2500f60d9803c88d70fa475a44538a9e0edc21dc5370aad0d961db80ab0d9d00f628885b3007a03f41b243dd933e0ccc4dd414181560874125861b0bc205021b2c1f7153629840418a6c828323347ae41378fa620fc026895681f307dc53c8a9d02f22982043cd170a5500f6288850f0a1206742d785b3007a03e408e82bb0282047415d80fd026e07dc043413781fa04dc1fe846b01ee0c0402789ad0e8504de02780530fc9021e64a808716d903e6288850f01f204dc5bb807f168104de043808b158903e628885090a0a16cc09b80f91435050607e80f70e8605042e5888d0f4d050626e88ae81f303e407e814103ee325c0bc8b2e8283287c5ae40f988a613ac043808b15722b1c21d816f01f205f41b2413787ba16cc0a08511026e2fb21eec5b30282021c5ad813781fa07da01ec5110a1e16bc2d9803d022e047438e82bb07ba04dc45188a5113a22641d983e9099d04de029894d12aa04dc4a943dd87ba197444c82a5054632b21eec053053b25344aa872f12a504de1f483a9099d00f62d985090a1e144435e84eb007a04dc14e8087158a05e45c0429d996605e45a0413796be021c5fb403d88a60f7450c836502fa288421d803d01f22de40bc8ac281f30a94045846f157619b401d8f92807b021c03f8b4315f6122409b803d00e20a7440980f9141528865108b5d01162ae2510c087143f01fc5744a19943205b40b78ac7010e2d0a1eec141027e28641ee808716b205f45ab43dd979e05f41ee4a199432021c55c817116c12866574817117f11af628885051432141428886bc94371af450ccb7b01162b2235ec08700fe2d121b2c3651616021c55e436580fe022c5b3427787220d92011c02304ed0716191833712c9026e04d81c48733003c751407d8732036a031c33f0d79011e329838f1e0d0116031807d008a011a399c1a30e650116022807c941713ec3ce46c7866e1b1a4c2c4ab1309188e7b086230341280e0108603135f36743cd45f3887217ca35cc0ab01263df435c49ad9f1a1f924d5c7cf00a61e723a1c7430f16014c3c149a99afe1e1a3a1c04f0e851f063e580930f8126864a9874b12d122f66cf8944905322f44ae47f38fa2024c3ec45eb8a6a3d9a02dced50bd6016a3b5c3eb0b191d76254883c8b9b12ac25889b88b0b10642e6449989321612267c54f0ae2133a3adc75d0eb6059c3b546e79f0e256231dc57105010db620c836c83af04540eb4561877a33d431d84c0826715840994639895612c43f7461595da073c59445ef895612c44ae45e58ae21c74295852d10521a6224ec3bd093a0dca27dc051009e2262185c297070e17920f3c55b0386079a0fec1fd1ca90aae23283b3067e153c1858639051e0be43158085055504c62b081308997079441a445998be07345f0437f80e20dfa094c48b00761164094861509950dde38387c2861b185c30c861b01aa345c3308d9b061a0ddc1c18d6685f3119427d42a78a6a119419f82a704e20be424f8d448ad3154c2abcd0d0ad113ee26484fb0cf2035469985ee89c71e2c31987be89bb014402987a8892b0f6424a441f883e05dc3734277887209da26bc26d09c513462bf855680d3135c26884dd003a10c200fc01f00d10bae1f582ea898f0cfc263472787d21fca2f9c13f0be501d647580748c230c8c393403d887600f21ddc44707750f7602483dc89ab029c308449d8a461f12160c2c109aa12723e6c7cd042a1e6242dc3b30f1513ce67a8f40817b159c279858880e702f403944e3883610ac42d40dd84da09bc06e44cd899a138a331c0ab0cc501ce11a807289cb34dc2724073879201ca33bc2c10ced256669084b8925321ac4f0886091db27843f848dd89c2194a46cc217043a20e242dc8dd04de3a8400e47eb86020bf413e8e168ca70d142a44637868a371a2ebc55f0afe08cc2a2459d99ae07222cac55f047e3c922abc2390415155668d8d8e89cb139c00e84e4812f014419480968123013c12785d70121144e28a840d0a2514ee30d83871b6514c631f8391081d12ce1c18e328637060c39e430b89920c2a164c4b30c6d037e310864c81bb0c6c00e403984360ec412480df1a5100a601c89a90052256407a80dc81bf0f1473140dd81ba216a01cc2c9007203fc4ac402981be216c01489af0096268429889a9094314bc250453181be0b2607b885a81bf00e44d480dd800a26b201cc9ad01ba26ac06f89af0072) (ReplayFast.packedGroup 6 0x18ac7148385062e0a7401486d70db214dc6cd8d6f1ba6159c263835f1e8216241c1882709da212c14184f105660c1442c4385835e093c30c84731c52345c1fe8d9f070a024c7ac8f8b12790e160d7824f0c36178405585ab1b3e18642398e290cc2345c30b829d00521c24382891f0a6e374c2b3835f1d52162446784ed05661c1c49343179eb63b5441c429180e20cbc30b86190522340c2308d17070a0c5c739441f9f1639b21f8c03d1cda3e2c014429180e2185c30c80d508c2345c1488cc284fb03f413e43c9811e202a174c92b1b3e217a13ec00104fa125c121820f1ec2186468b82ad0b6e07d4206840b0712162424f830119ea1c4c100820308f2150c23e85ad0306068c45442ad8712186468b82ad1eea1fba156c6190c36345c3308f751ba626da13ec243041e000407b82ad04c610342db83891a8e33ec261827b0f2a202c3fb81491ec109ee13d849f1cfe162213dc23307920c047b086190c3611cc33085e11c5209ec43d886f106a17e42d5885284f7186c2f08cfb0986007405585ab05d209ec13e8543051a399a174c99b0292262a131c3f5068a0b346e382fb02ba09ac2148262855b0004121820f05d20ab41b58e91071314b438e87e086d726e442f89a319f601c44db84c3061a3d82156c00104860ab214cc29913710d567cf880c85230f0c2b940eb834615c431e824b0986185c30c861b1a0634cc68b85e11bd2039c1c383c701d61634037829119d21a8c31c85ab13090ce66818d331bd2039c1c383c701d601c43aa875314061fda18bc3c70ae50ba612180010b2616da169c2370e790a764968d9f10c10a6e45e887a84c70b346e382fb0b0a10540ae84490cee123412ac3950a91094629c8802811f1e5404987ee807b0ce42568250804316dc000c0210b66000401e80f7108d00f601085b3000200f407e87d8807b00842d985af000225fc01e82550c7625c41dc895f07d615c438e8f410a5609c434e863109e60eec23e84b100da0ba42918263011e299212ac3530c7625c41af871d0bf2369425389a0800300842d785b30002095407e87da84ab0ff412a80f708b9095612a80f7109109561a9893712e60d7c38e85f912aa3694253874b12d5000607e80f70a9e008401e85b307fa000409080af107a12c43b584890d3102be1fe8121076e153c04980ab070214dc6b78d750d16130c12a871d1aaa16ac1dd889b1db62522000c0210b660a743c485b300421b4c3688353007a102c169883b00a20004194883f059a138427e829b062e0b24290871d015e0d52169c3b70ae217e442080af06d6132c235429d804200f42d785b308160d4c2a783f5041e0b4c14e835f0ea213cc23e871d1e8210b42c0851f032609cc375804507120edc0558d6f0bca1a0434583c71a06095473985ab12950e263e787d300e20ca444a8a6e853b22442a1809106aa014414e435580022a440468a6685a70d4c2a783550bf2224404883b701560dac3948d6f0d021a0c6818d170c060f1c1698e7312c50dae2a783f107d20e2422d84ce81231cbc3ea402181fa16bc0488021007a203c2d7840b01ee21fc0558d9f199a251c4eb84f308fa1c7429181a306d60eec13184b113750dae3c0877f04e617e44e5874b133d021e1408992804315c404885af081a03f407b802106d6107c043886107d639fc295441f8ae21e5c3f889af07d614aa1b5c57104ce0dac055821d0ae20a047588028804303dc07e83f500420d7c3a8871d0bf2107c04386e510aa0144000832910d609cc25386371a4233ba20fc71d0a5a17e42b887970fca08744d7852b0b120f1c1e1849f09fa1fe40388e691181021e10e85710cc61e6c1e380870c31008607b80fd0ae2099c010836b850221c2010c571043a0a04331879b0eca1d841e3861900423cea133c79710020fa44d789d4842f1cbc014415b8ae2056c10b865882b71cbc419409181fa02420a4c0710619024607b8090814b3d8430d85e10cc2186468b8473076e14d41f48d771a1611ac41a85891eea0dac05285510a9a15d42d584af04cd03966bb80a507d214d41db824f06ca155c30c861b0aa215342398d170cc20dac2358f750ace10e4151857504cd0246048806f0816103401e85af0b66039407c815b00de0524072c41f0f3214dc7b086170c32186c6818d170cc220d454280e4883f153c2b881a31ec2172c30c861b1a2e198423586a30f221e341b8827b10b6359a0ccc1990f321f3447b4199866a26a2048c40d081600f42d785b3012203e40a4815b9ec2186430d84731a2e19842f085371c523dd441a887310c616ac1b8827b10ad05261fe86b9076e068c7b083650c32186c02780511a2e198427585370aae15a42c4856708aa127c21a845b0a2a11bc180866d19ea046420f8d11032230440ad81f681f3068c229409187fa03e43cc809303461b7472887fb00e2024453540f981f23d840a486190a26345c24f85370b1105262b88d29034618142e58211042e1e1c3c28ddd033606640fb8203029222a207cc4c31c2239c4356409196d2022c55f403d812216cc2d780f9007a102c07e897f01ee1f64423806f0ae237dc4728189041e0a044b8847d0b02070c0c0820a81f303dc07c44898cc235ba22ec849012625821c0c38110821a8441e4381812602ac305802882431fcc3c440f98a2203f4048803d0a1e)) (q (ReplayFast.packedGroup 6 0x162204ec57912dd011600080f700ea010c12f8049108a211c29b8045108217e4185883a808b0edc1f4804480eb010c12f800100920ff42d780f704aa117411582670292010c12f895f07d61cd41dc80010d0a12c4352876b11ca1a7431881a112d20d3427085d90e3a11f403a8523017e0272133c8470d2220f2115c45d0456057404984c684ab000406480f70b5e010c12f8049025e037c0ae8149098d057631d8970829302ac1db854f0c91037e4b98937109100f6206803c81a30d140ae40678af221ca026c57910e1010e02680670086037a065c537049e186c330856708ca138a033c25f009a03dc07e804300ce11541074067809a03dc02180010092193430d86610bc2032c053806704e2367c05585ab08a6098c1c240678a6e17d2026c04307120004024804301ee03f41fe804d0792019c12a838705d20edc1f5864307863aca033c04301ee03f402682671ec218641568d17092e3dd414c836a809b013407e804301ee019c40587950a6e18cc47b87c9042208642bf8263092e0dbc3fb8f6109860522033c04301ee013407e8001009215e4205838900ce0e1c70484970abe034449d8d9f10dd034634285f900820162033c043009a0e242068001009203dc2bf82631ec209ec30b84971a060ddc43d8d011f21015e72f8316809b0c14021c0fd0086132a022c0a71c52034426a404381ee16bc133825f000201241fe80430dba0114033804d07721a1438e828906e211f41dd82b50a3e010479f8056809b200c439804d13ad019e26785790126203a022c043000201141dc86851ea20fd4021804506be019c1dc80f700021c741b8847d198a0ac42c085230a3e3b4c1d0820b00821222021c00106a604bc02288dd052a010a097c00107721c741b8847d0bf211b4715404581ee16bc1338543025e0114401887313821d2c4ca404581ee16bc133825f00020fd42058044825f150c07b85af04ce097c000804907ea0efc022880310e612bc4eb40458092133c26e8579101e1fec47b81b3099e0864108853d101e1eec1d481a300e23d84097855714662dac186854b008a36ba26ec53d009204e40fb857917e604543d444cf90fe33cc3cc44af83460d921c3c29b10150ce625584b110bd0c6e63088b7162d0c1612f85b685db27bc0b68a0e84cf03f407b8267060a000446c82ed0f96356c3cb42ed8ae22364024831a80870b3417682fb008638aa176c63709fe194a133c59304be099c2db40eb843a15c417686171a6616641c381a501d60ce2256c5ed0c31099e13380f7060a0004024840b02821a1423e871d00b211b628f804084cf03dc182800100920fd41df814106be1a141b8847d0bf21c7415a82b1084a1604291851f077601041d084ad00ad05060d18267028218ec438430581fa0c14265415b843a056a182c25f0b2616dc07b8001081611b41af86850e3a0dc423e8cc50b02148c28f804100b2015c2fc82b5060a0eec256c3f51e7e019c769820b091308bc06340418082010c6734487843a191a236c5710a9e1cbc695821d01f21e42230c56f0415116e1c38e76863736b418d437786ee3d821e1c3871d5a1a721bbcdab1c050cc61d48568860b17e4182431b849214ec6954317865e2a52110c22110790c161fa8f4105120ac4236422b92c218ec01442219076211c6e5884081ab03541984021804221244b5897300e20cbc490828108c21a4a010c021065e122206ac91d095a08842cd86ab14f6035441f8e37122503561bb88410e162452010c571095612b427c86790cf603546998d170b2e16341c183c307d20c144b1400181ee03f412f822b00020ff4010897b0fae2114055809312ba14dc679896f0bf225443a585ab12ce177c1a282cd1a2e1a5a010c40b081a132c12f81a7004203f400083f509560c5c38e847d08e6148c24384af03ea33ec119831a862f08ac12f84ab034e008407e800111220c5c2c481f50d3633ec33e84c309f21a1c27b833f065e116c26782631a462522267c7d312c633cc4b444cb84be083a235c5eb08d5132631d896e895b1324256445d88ba25fa263c63b108112be6368b1d01162a3a256c7d3091318ec4b14487992e2a740458b3288e70d7c373402184be0082198c97306ee1f6a110c33104420dde48e828084432104110891486631ef41108788862f22442a18a9f1932022c59b42a780a2215213ec3e9054d069625581a51dd619441e38e9c814b215442786d5014909564a2892b012620da0aec3f5059a18dc0ae848d04aa3482115c0f701fa08aa033c20700cd08ae13e8243000216dc18b840d045611540d783310f0e1e5c12785370c32186c68b86610d52159c2438790866306bc23985370662093c30b86190c36345c33085890ace127c2768dc706ed11ce0d787cb01c208542f88dcd00de20bc3fc445584c6115421a879688ab10d41f8c3f10ff108ae121822b041d09c643885f91e8221541388051067e15f2229c9250bf224f2115c263045510d629b841f8c9a3674736422b835e093c30c84731a2e38a421a822b083e21c221ac1af049e18642398e290c36178468b80ab0b5608ac1c2c3850bf20a444df43f1852219321c2c29113190c5e000827d01bf103406f429d8f82085447b824b0fe214cc30c40df897a0a7406f869e853b24841f84283835e093c30b86190c3603542398d170cc2) (q (ReplayFast.packedGroup 6 0x3dc07e805300bb07d42a1800107fa016602c8001004200a429c8ca8808300a402087d080b3150c04988971951015e11b8ef280a7174401e40499b2e1672023c1230a96077a022ca4d14a60b8c4ff4041907a01244a4403d81fe03f401e80210082257c3ec897f00da00844af84b1000205745a883bb0e39010601e802107fa010401083fd008a024c07b826708b90116000802107fa1b742a785371ade1a0c07b8d17107a39b441480af029235ac0d984fa807b011c010803d0fe2203c2b886a3135e03dc3cb403d80020084023803d09d612f402286dd09621cc2022c4eb0ae203dc02180eb10c100f6023803d0042000402286dd1396277c1a4834d00da0f745a34045800200842b88043136e26941a6863b0089011e01e8021000210d41fe805700b203144068093008e014a02cc3fd00b203dc1e440598ae2010c3f48629042d015e1fe86b901f20314029804701ee21f2023cd6b069a011a029ce1301ee133c4394047931e14dc7b083331dc61862022c5711c2600a4021c4ad1ec100f6010803d0086188c36e40438ae223b42b8830301ee24a40558071063d00f6010803d018a0b14191853705d500f607c80f70ae2068c2e589e10f19008607e80ff004200f4022804701ee1e2402187d30002338c3e787d908ca0cfc02987bd0aee01d423587d480a7000467187cf051e1f641d986450a6e07743d64047808a00f401087d90fb6000467187cf09d615c415580d10fa5011601e802100021f5c1a980470fa6384c3ea8ce300b21f3a01ec03d0042011407b804300a60fc43cb40538002338c010803d008a03dc0d780cb00021914043854303ea158a022c03d035e13ac010800119c603dc022805300ae03443fc85cb0ff5015e3cb878f068a0b34709827d0f21014e3f3878b0b961f92022c1af0002338c197804500ae03a44078199010e014c20f40578f320be43cb4053912e03a4128880e808b1f9c074878a807b00f401080f70086011402b805310161c0c3e44053800203dc0218ce3008a01741a98e1300a61f0c07082151d9e17443d8405d8fc61efc07082151d9e17443d74057800200f404380bf06a614c2022c00119c61e5c3c587950f1e0d4c1948e131bf61e4201ec0010042011401e83451c26011c406880b090e1ffa01ec03d077201741b883f70e3900f60108045007a1fe43fd84870fe900f6010803c80a70ca4038800119c6019c5bf80531dbe06140c08189031a308c6248cab196e015c094403d807a0ca4022800101ee338c03b835300ce01642e481b31dbd01de075880c80b3150c194800114c5011600080f70f2e1e643ca83531c261cbc3c8403d8002338c3f387e306a61f9470980f70fbe121c3c54033847a1332010c0f7007a0114000805900a20cfc019802100ea150c44880770c8a083a03bc517195100ce0008ce3068a0b347098ab105f600cc03b4021808a00f407b802101aa01744e3871c80430084043c05d0b020c4202cc00119c6254c1db805912aa010c03a809080b3153c29b8df31add00f602c80f7007a011203ac05d0af60c4201ec03d00a201d40558051076a36c43264075809a3d841b382710c3500f602883b50079017600083f51c260ee436182f106e101660008ce301ee01641fa820f1a8e191405e81f5148e10241ef82f1046e0dc464780a50a86086416f8ca880b303dc0008ce307ea083c02c8e1307720c441b88419084210b421282f11e66358202cc059010d01160008ce301ee011403a805d12a22114021874b12cd010e000804280bb0fd402e80cd07720dc438e82f1050a398436140cd808a01d4000820f017f19142a187e10205017603a804501ee0004671840f1c260e4402e80511c260e242a18b55156e32a465c808d000e055c63c40bd800214c202ec99b10a626442ee87b700b9024641d89531296253405585391c3e029c1e38d8119ba240a03ac001008a0d4c298820e80cf01c41948ab116fe0e64787405d93220174491404581ee019c0008ce3008a277c43e897d06aa12ba022c0f700ce000403a8ce312a20114422874b1c260d144b3407581f203ac43d40678002011c1a98ce30002384c2a1807501be021c0288067012214dc1b28cb9011a2d52048c57913ad021e42b8995133e1d040d180e480eb150c03a815d098e22440a48cb901162d5203ac5710a86016402881410e5e196410e8865112e0ca465c40598ae2021c3978659043a213a02bc15b11b1012605580510199011e0008f07071e2372021c4e7008d00f619f864d052e1194259861a800303f4000803d0086097c1fe804181ee0482000c25f041e00f412f804301fa1f6429b8001008201643eb804904c61f4c0d380571cd9016601e804304be16bc07e87d90fb604bc048404181ee1e2201ec04304be00041fe8075008202fc02c8829007a02ac07180c90092257c3928723019a0edc29b8e09061600a406988db12920d7c1dc86850bbe178c09282b31a2e17543468137017a0c5a01ec4bd007902fe02080750086097c0008049017e03dc423883d0eba3d6c29b83b707d61a7422d8ed8817f03dc422405980ea0c12022c4c912f9010603a80c904be00042db804507721a142fc8059008202762ac847c808b0114055804304be0004024809d019a25c204ec25f00ea011402188910002012404e83b70156000402484ab06fa) (ReplayFast.packedGroup 6 0x1c5c065c10f02221cf205fc8f71a7a1d8a015c0bf019600aa05fc10f0222084410e87690e3611843394079802e033c10e8079002e03dc00280be819f005c07b88f7019600ac05fc0bf0e2d032e03a8248817f02fc088810f0e7a08cc00b80130852042c20e8293097e008205fc42d0f8901e6002877e80d3043c08882d280b302ec0f5403d8e3601043784017800204440878017007a016436f84d10e22010437b81bd0ee50166087811100b20b4c3884059842a23dc3b940418abe0434088823f018607aa01ec01300021cb2015c8f70efd005e0008017033a004c216872d0eee00ac108821d04361b7c37b80f301863e3c2a58773074610ea015c777002e0674009872d0ae2091c30b8d331c0a1dca00ec66b06410066087810b022204da00bc0010026043c08585b9011d004e009825304ba043c086801708a2065a00bc01304b20974087810b0e75004e12d810f0216023a006c00d04d638e41ba400d800200741378013002e00ac00c87370e561c9429a80cf0e420aa40064019911e005c0158019017e016400e84e111d60c7406586551a2e18bc13782a907ca01042c383cd0ae20b9401e8de680b31d2400286d88083006400b8013003a138413782a90856106c29f80410b7200f601e8767019e1cfa020c26b19620b8c5aa40198056005c1f280130856106c29f801d04d6109c25b85bd00b21dec3af80190e8e0ebc0028cb1197e0b7420086e30cae010433087570ef901663068016807b005c1f283af11d60c7420086570cc2195468b86431b7a00f4067870f19f61bd201ec70119f61bca015c121001b109c20d84b9111e004c2de842b083614fc65f800d0836048c63c80dd18a605bc68c8c06802f004c215841b0a7e1dd423a80170ee216f401584ab197d00ae00b841b084e12e200bc1210079004e00980170eea11d4215841b0a7e0074213842300b2048425c86db068600aa02cc013007b005c3ba84750856106c29f84270e8a12fc0368b4e802f12ac258877102421d12009c427083600f425c80130b6a005c2408078802f109c20d84b9085614fc36d831d002e01a200cc8fb0ef5005e255877d0ef61d7c47d8e8b0caa345c3c94013884e106c01e84b9003a004c36d8467063a0d0c00b84ab0ef61d7c4748714802f0f9400b877b0ebe1c5447d8e8b0aee110200bc0170ece016438c401787ca0ebc20086551a2e09a406f8700802700f400b800d084e106c25c80190026046c094820d1e45046e01e8427083612e4240825d00f310ac20d853f00d3223c65f403d8856106c29f801d001a109c00c842f04da005c009803d1d1201a42d884bf044e3c8c09481b70236223c03c403d803a09bc1548121007a109c20d84bf02b609ac3b381490e91056e1d383e5067a100432a8d1702b600a43a685350f25056e4478ee2807b10ac20d853f084e1cfc1e08121097e1ce4036803c829301b479b414185c600a209bc75b17960744780412f8b3e0402094c00d08363464375412597ae2f7c0e88b8680b30e9402c4123834e1cca065c0cb0809048600e834709c223aa081c20d01ff02747a440fd875e1dbc732404789be3d2411b8047033503e603a879a81ab035432b40f787ca17a2075c83d000a257a074ca2d142d03960b88c3481c333d447c40dd8306060406e40df834e0ffa03ccc07197e05e45aa4035877a047401a8079098103563308f6480c71b1c0318997066626c2069c943193d034629b853d139d033652a8a4d06d2281a065c3e307c200a2063cab7154e0da453b409d87220272062c35f094d014e0da8052818300042de40bf885e135a05ec8d10fd502be11481ec815b1b2469040ab9d8e23c203bc21d00ed01d610e8074814b2124002897e81231d3c3fe8be2811f201c47a87c6810f2c4c0bc8bd480ef092c03ac61707da340c69983c7078a3cba038cba718ce0da463a40678222043c26886fe80670f942aa400f8066003c00e405d88d22a8c234833706c2195202dc33d066e252202cc3e5068209a2029c4df045a110c2d884df045a3a4c13b84cc80a305a4627404d967231940bb8ca680830904273807b018100f62588b4e800303fc000402183ea1c4a007c4e71dad0006020800101fa00f401083f506be384c1dc80f708fa0dc421285590af616942d383df061e1254769800f00123d441578ce7047a031a020c00101fa00f4010805300820134448897112f6257c3ec83e71c5212a4753864111ca1a64322858f0aee246a026c05301ee010400080fd007a00841fe8059009a191402b8066809b0144026805d1015013602680ab199a274c02d893c80b303dc020800101fa014c2a1803d00420d2402c864503ea01c429e8ca880e321c44e98901137e06bc10c8291048901661fe838700b201763cb81af05390166141829a808303dc0298543000203f401e802107fa017402080710c8a07d402c40418082024c110884480bb03dc00080fd007a01d4322805c80eb00041a480f700a603f401083fd00e204841fe8137070233cc1c180291082184448a407181fa00f401083fd00e210d4047407187fa33cc0148093050621ba029c00101fa00f401085c11ad603dc02985d100ce25a44a988470e961f62033c05100ce1e5c3dc87e50ff23b0410c824c80cf02b40268ccd13261d2c4df404d854e0132028c98700521fc4028857880a7)))) (q (q (ReplayFast.packedGroup 6 0x5ac019802b161a10f452d4211998a37e20f7c117163a2c5c0a98145163607bc57a415182a204e20f7c3d319ea297421e8b1883af081c24141d5904a028c423409b8186026a0dfc029066e0c8c4de41bb9102028c4514125824a06ec5cf81cf175106ee0e6893883572ffc5df81d31979069e5ea8b9d03a6314a0bac26102e903e622c8baa803b00745f480f91919039e0738bfb17ca07445c640e781ce32140e68bba82f72ff45de81cd190d04b65fe8cb903a62ef207cc1d31761039e0e781d3175d038e19b84da817b06bc49840bb80022074001889e815f00040d38003017602bc429832510d102ee00080bb01660c9c42840bb86760cac42640b38002219c00189648153000442e800312b50056101801480ef17bc0018338808f30fc64e81711661000e00181f90165000e03b80b301f2090c0008003008e179c4ee404780ee00040f78003118a067c0718047043a15c40738246808f14b47b480d0800707bc059807701f2090c00081a30006172c2f388c68007045407181a3049e186c33086191a2e181c064804701760d9c7b487c50a5a146c0ea856703ae042404c846308be06fc09685c70b12176c25180a90006104a05dc0b3022a000403b80e301f2068c127861b0cc2186468b8607012602ec12180130a86034414681d5035605ec72a81bb015e23dc2c48211093e084c2dc8219136a266452b8a5501b20b1c05e421399f6157c109873c83df03e405980e303de08641218074843301dc0718243000216e40d28561093a15aa0d2c54301a232a203bc1a3016603e412180010ada02cc07c80770c8a090c149805d0db903e60238001034a086448680f9120d086600080051d7223da0d2c0b3008e090c00081a5120e3d8430d8f490cc2152c04e8d0b11f906960598047000a017414988f281cf185c30c8d031a66345c69780e68167090c10740758002179a02bcd21089212fa023c1a50b22086412180010346091c7a986170c3e0f1c68186091a923e4403a89191842083c02389c90b7a015a023c06f0166000426f871f008e3d24288839b08d20c6414989a480eb038c0d282190346091c30b8d031f2201bc30f8d491ea60f441e3807501662464610865b0452089c4ce8ceb0b9a3aaa114c98f00ba19cc1ed89a6844f0d2c72884691311038e07182430447000408041a58cfe00040d28d7113b9069633f80b3043200040d28eb113650696000867f0486351c10c80b3034a02bc45689c50492185c681822284430fa430142178cca0bfa05ec351017908562968f69112d084e05d8f1a83db0c0417d844b059e12e2086c8ff18ea05c458f40df9852037c0b88b1480e3043403841a1888a14520bccb2b15ba07445aa40fb9756317c0e88c7881eb2f3c574816917b502be0bc825f02f203d443a80fb100a08344a080af13b619a44ec40af82f2068424b822901f620144a0855f0b4e3e842bd837f13b202bc30788c281f703ec0bc41a182f208344a080f5034106de11681b68343349443a417992ea05e40f689db042621d406180f3047603c4402859f00de068c7b089c30c32187431785d5012e265c31d81a1139a17e44d8421393b225d40f6833513b507b60bc8d471b1905e6107817910ea125c4ba80f3100a068c0938ea713b6040c4e64179892e25d410c88f713b1032e01184850c4901e656b8acf14b2134c56c4067839a032c0bc806680d301e40344073817e2e42006c00d00e5014e006805283bf003416041dd801a0b220dec00d0df106de00684cc8363003413941af801a35ca0b7c00d0861006e006801a810f238c0d8816f010d01060208efe834f20ac4a78965064e25d20cdc5bb0ad506662de8ce482eb284c52281cf147104a612f8174824704a44f4403d921600f409140d1800203420bac585094a05d420b4197942e28040b98a3682eb096c74f844b0972123c248817483132d5459f836915b905d60ae8f1f07bd057608f8a3502d227fa0adcc0702da2d520a4cf8708e612e424980e8826f12941ba412982d2284201ec1d10079048e4878ad4824314245fa411b93da28340b98a1c82232e140b48acc821b043447f802b06d22412086c16b02e21aba07bcbb518fa074465240df98b62ca40b48c3881bb12f4449825704b6097c59c817718c9033e3778b9a819724d462d8173165102fe6698f4a808301040bc8c7502e60102055cbd3180205c4577407982e605e463a81cf18b501a60208615039e019e0ba8b1480832d3c0ba8b1e807b3c0c62a4033981205dc579402b985a2c2200ccc1318ce134c638401781563b2c5ef40138032004c39a80130032005c735853707fa00146c986d100ce16e408581111785006600b802b007a010410880691b22006436080f30dc900662b883e50762100c01986550cbe14b468b86210b1a093c24f819d003101a637480f30d8a0ec403485370efd01a6087811105ce00cc230871a808300f400b83e5008227ac1bc85ff074a1da401e842d0f8a1b12020c3b1097500f60158017085a00f403485771b2619cc372804100f21f143b14079849227ac30b837b06f20ec43048cd50d6101a6015807900d21b3203cc017005600f4216810f0222134469e82490e1a187c3e28d4907e61ad201ec5930422032c03c86cd007a028c38b40799b26084c37280410df500ae00b80f700f200ac05f8211000a) (q (ReplayFast.packedGroup 6 0x6cc02f84191df2045c09c814f007200040da801f02fe05f401380d303c6260402186010b720b7c64781db1901010e01c81b3022e053c09c8ef9003e05f40698d070012075c0bf805f000601842a288970722029a003c001036a001c08080070002000c0218879036a137c0228f691e5211342a0820f046e16b2022c0010006001c0218879036a351c43b84df1ee620b42a9819d10da14e41d48556808706d410781b5000600040038039002615c40218e1b0152186468b804510da06c4059810100023da4718852d10a207f443b4007836a06cc04a80c903ee06cc0da803900de02540278061022a01ec11a8097000e086c5f581391531025e11a80011b9e079c0c2893f012d001e06480010ae215e402188fd11de180453c85f9000d02560da81b301e607dc0da820f01e601bc0098001033a08d42b8812700861ed43f680c31b9e079c099818103ba077c3898445003d01be030800100de0252030c1b503660124030409581e62022037c1b50366032403781f7012a06d46e781850476030c000893f03d2156c04bc5b908fa069204ac1b51b9e06140d980490b2901be0da80c9000206cc0f8806f12120186030820e80df03240da81b303e200e402780c9022a00040da81b3041e018475389d10c022b9453c806d000e17e44da4061846a06d426f8d4700c2192c284850f0302007a01cc001036a06cc0ce8039017603cc3d2806f118e137c6a38f73118a222429b83b70ad101be0008039036606d405d80f30f4a06747b08571024e010c140861d111222d445f85d51b9e167c03788bb0bf2025c455407b836a083a01cc1b30072028403d806f033a02547b08d39151a332c1e5832d1162229c2fc88b8814300e403780030366067404a881701421e0c1d8824f0c3a187c2ea8d49079e101c40a832d11162062050c003019500e600181b3014200e40528783019714bc2348ccb151a205c40d8e31102902960d980a10072000c0ce83b1049e187c6a48469080e205c1968e51103100e60798dcf1ec2187c6a4846919962a340528039110e22142fc8882814b1e8c3cf85f90f4102860d98003014a03cc05083b1075e1e9a052c1b50366208426f8d471ee62044051881e8143067433a409b980a31440b68b5280c3351c2d4404989be351c7b981f2808f02944bc403b979e05c4574402381e2012404d401f8e26011c376801f029a0afa00fc01f00461bb4389803b00c205c4605818500fe2d92030caf9160e050c08b805f1a0e2cdc56a8419001607440168185164618940c38ac1039617f459a81f900c100ee00f843d00471c4c011817119ea30f2011c71319ea2cb200fc6ed0e2631045998107029a33d415f8c91054610e40658ca5022e050c5da8c1b007604142fb801f0c4e028401140cb99ea324421c852d0196017c6838bb501ee1064005802d039607bc31281f903b204642fe812b183606140c38b6f00c2328a065c2a3026a050c60d8457019a11c429c80ca819b19bc313806d035901f603e83ef108e087c47240a7883211f203ec3ef1235011629e8220805f05040178265148d00be00080a700fa0d7c1ec802f1a2a0bfc014804506b60332022c35f07b20bfc01480cd0a220112066c13d13ee27ec16e89f8814f050405380c1148d029e000807d06be00bc68a83d9072a1404284850b06260bec0aa407d86be00bc68a807d0d92029c03e825b0d920d7c0178d1501820332053c509019901f60a08a41029a0f641af802f1a2a0bfc0a0807d06be00bc68a814f147a27d44f18a05147e0b8c15180a70fb905060a58ef9022e0d7c0178d1507b20bfc1af8397044e293406689ff0282294a017ccf5005d05560df8a50805f086401780311d7605440f5402f87160e5415e8445057208640aa8d191a1e056423f81eb01ba00bc060815c845327944fe81d113e508661ca838b029a053c15e415582aa0d3c1a883d9072a0e2c17f8ebb1df200c415e814f02b204a4104ce9f0b7a05720aac39507160ae40aa82b68247095c091820d092612fc0b2844b073a11e2091c209041a0db4091844b00a234640058257039600f601e890b043205a46314219807a2cda091c20904ae147208dc11b024605b40b389f08427285450b83de841306d425e41ef9a0e017c00585be80ef037403b41c18466084a007c10f001d04262948108834307040fa415f8a86001c4488a9f021713ec4d5410984121262035cd191d760682030c48b00c2057a028c06b0452027c2918521041e042c10c800100a2082c0fa82330b7101ae114820f022e042c0a282191d8a002467a862d040201ac0e340e1820a17ec327845708720a8c2698db908dd0066036801881bf2e8c5c9843d174901ae03581f4813310f4580405181c201440f780df01ca038467a81ef185a042408b810b02a605147628031019e2a3c6098c7101320a8c01d8439003e0412028c22b02ee0142115cb1302d62d42035c39100d508a612b810b8216097c114410b800208a42dc844f198a083c000810b035e3d22114c0e1009907ae4fa87b3148101f61c5807c838f0dc42a140e184321b247628009089e027c68e851f0a420db42a180e1071a0e4c347822703d60bbc0e341eb841a089c0008101046a03c4105818f03d607d46328b39011a326a113c00104be08762dc8f49041d071e1078257038d08662b085428057) (ReplayFast.packedGroup 6 0x297457a84d300562c6a010ccf500a2008401286ef02d624bc59d86ed02a229940138afd027603845a4802b82a6343a013c1e1028a07ba012c051004233d458788ff15a2074458286ed02a2009468781ef03c200aa012c153028a00aa010c16902ee029a00bc0110002008400b8e9f03f600941048d20804b0fe42dd8f1e8043095c0944017897a0b64008820f0042009c021801700f610dc4ac84330892234c02282050d1e009402f80c117c1017e0e986a6804b00940b9816703a62b42012c025002203d40468acd15ce2bac1b482a104ea13d42e1896f0a6e19c40cf8410808b005c0928933039e07440884043841e004401080c1006f080c00e4027841e00041fc811b0b76080c51d4021897a02842238df912b2124c08d401184b6008401380370022008e0568df88023096c0108027006e083c0218d4700220f7c1cb80b30c7d004612d80c104b600840138037041e0f6421b84bd059a0bcc17a802300861614322825b082e007409681c9015e004400584c50575010e2c284bd082a083c00085bb003a080c10281a702b6010c1ec82f509220bcc1668437026e13a409681ab013613bc3f0404387be084c0e98a06806f0e341ea83d71e3a084c504809503a6295a013c023004212f412d820f000207ec2258ef9029e33d4017814b0b0607b44ac84a706b20154052402380420fec01181fb005e3482011c02104b601840598211041e000407984bd0026105c00e815703ea080c0d0812f037a069c01b828704fe056c17b80d1051604b2010c0230166009c12d820f00423e22013c0b10152096c10780010156080c10380451476007405083df094e009c06c81c70a860bc42fc80af02f5009e12d82228047008c010825b041e00040798235033202ac101804303ea0112011c02104b6083c000814f029a33d4058823500c206640a585bb0046009c76e835d00c60d6c64d402384b601840a5814f003d00860c58183031a008405b809f016602c4011805f00b102c667a814d029e096c00080a900c204041ae814b016102de0c180b3010d02ae2dd80868043060c20c8021029e1b2c00f402184b6083c0c581830b02082c0e180ab01e60082055c18304b6083c0c585810416149c21283630842000405484a71e9213a2054c25b015602a4075800310be10d443040ab897a01dc12d800100da02aa059c25b018102ae2de8b50805b31340168bd0814f3134016cb9b19ea311c0e88c411872054454380a71a1e07bc62581d903c200b4606862508ae04fc08c8f16814f04d40a981450296312c0708c0c814b0fd408040a187b210fc3648314812f075c0ca868f0a31025622385850292151a03dc11f05da059c0b489e680c300140dc405b82b6314a023cce50b4e12340d740458002066a021c0c3004d00fe0e2803b81d6256a01cc10f02c602f201ac2a50be5009e0bf818101e1001e101820e800b00140218027036a001c01c81b30075009e00281b5029e06cc77c8007004e0604022801e804f3be409c811d029e373c013817f061203c405b8edd03e218040af4027803e373c0f940058072001c00081b5036600d40028115113e228c4528dc3113900160138005036a00e400085b900b5001601381b5000e00e40008511000a211c4bb8af100da00fc4af4005806a00e40038001036a018402380050a9e362c4204061806a06d40038039000225b4397897880b700045fe8bf50202035c578808b14f9013e009800101c6013c0d8805b0151013e2e2833d0ed900d60d981b5000e00e40138035007700042dc8bf5022a227c4518d91114900d60da81b303ee3da40d981b503ee07cc01a820f1e521134117849d1cc2082a01ac17d02fe06cc0da81f7077a083c23e82030a3e00ea013c1b5036600d401382db077a07da013c035004e06cc0da80070072000477c8117009e22442dc8b5502e232fa02fc17902e232fc64581d11781013e000804e80b330ec5ce81d118a5013e44885b918a5009e0d9805f0832045c09c811d029e00e40038001036a05fc0be802700760e441cd82db057a1afc44885b9197a33fc55b403b83e601640fb40358366017c20c8ef9022e04e40a78007000206d400f817f02fa009c0f18101006a00ec44880d28073001c0da81b3009200e40308391073e0e6c027814f023a04e415e80db02162982027c1b5009e045401c81b300922b92027c4df036a351c7b98007000206cc01d403989be06d46a38f730366001c0008039022a00ea01cc039036a06cc02484df000e083c11b893119ca0e441cf839b0a12143c02789310ab20e4403d818116b501ee23e8543112202aa01cc4df036a351c7b981b30092001c000820f046e24c46728391073e0e6c28885090a1e00ec08a8039009f047409c8601057a036c0af403b8376227a01cc08317f21364101803a800f06d40d98039022a001c107804f09be012411b8ce515ca14442848bed0e2606040418b5a809f013c0038039022a00040da807b17ea2bc408080d714fa022c03f8bfd16c6142c0c0808680f706d4037c0010b71018626f81b51262083a027c039000e0454021804f0e262b940c08b5b01062fb42888bf4809f001c01c81150241010e07981b5036607da003c1b3027204740a780070072000c30080431c36187c6a48a8d199611a442782250051010e0da81b30086011607981f68087))) (q (ReplayFast.packedGroup 6 0x14467a815d03462c8407d8a930c2601b4183808b1dbe1a3c0144007803200340288009000600440038021003e124c223820f0b9e1b24100820703261a3c2a084210a3e03e42b5817b02e600942a181c70bf23ca41c9835705c207d2012c00d00a2002410782070d92124c2e7819300061a3c1688df9012e020c5b1401f801a014400f4021800e0034028802a800f00240034011800600340288196801b0024006820e8013095c00881230026000c09484b5036e0084008820d05de002475d8493021233bc23c4021802204a410682ef00123aec249800308ee0094364819700410096008820d05de002475d800302ea065c6c44011802208342a18cc506be00940108053001d009602882571165004612b8011004a0102006c033005a33d41018003001a0dd400280fb002a3aec01886e101122ada019c203000605e2016c003006d00ae0018b2b15e2073456e402199de362200fc00301210066002800e8023014400c8d1f0dd9000e12f80110006088a008c20f018200047a18011000607d2008c001002216e200dc19300ad005e0098d211df2112c01940118022083c00081028023083c11c857f0182150c00b80110c9613fc00d4011841e03042a18013002e03b40088d5107220e5c1cd85590aba33b4032801b03ba012c773401b803e080c0028018802313fc0ca801e800703cc00080110b72000c013801b041e068c010882d1e920e442ac8001000621dc23e833110d9008603a820e8037004400d80010b72179c0138001007a0f94001883905ce350c1d283ad0d3a00b442a8d491c6211a4430401b87ca009c00085b90b7a000c00d802100fa20e41248d9d1a8500861d782e701fa208a00dc00300361acc418401b8afe000c013801b115a03f4250886a8037000c051805d10c1004600085b90b7a03cc01380210022006c18e802b108625dc470896d0126154c393803b1b7e1a22015c33d066e0cb435f803b0c6a06a441f401b8002006c01583cb0caa3b8c01d829303a900ae00d857f0002210c4bb88e112da024c1d48f6b07d200ec3408683115a345c4b2849b0b15006e0008038802303cc00085b900360d7c1fc87c50af60f7c161849d1e52009c000820f05d6158400882f10075006e1af80010b720fe43e2857b07be127405a809d0b7a004c107804f1c623aa405c803f05aa006a013c52d1ed2009a010c0f3041e00042dc85bd0bae33ec0e084ff093a080c01580430a860084086403d8aca2a9201cc03d007225b201ec001007a245c4bb88e10d5207947b2403d8a4a3a2c48d80d5119500e64b889150102237a019c13102dd00b6438800312e100ae24e8026802f00cc016802b029e014400b803d11ae05dc07b85071d3d00b612f802d0a0e0302016c0390dd6097c0164039808a097c000820f0b7216f4281803908f60122022c25f0066000423c85a30439009601287788067097c000806f041e080c0ff8f6d0b7a143428185071cba3d1c005806b0dd500b60008f6c804f08540018890804b074c05f401981ee005c0bb88d6802f009456a4015833a1d3c00c822b16a2014467a8017002a2cfc68c8445169a2ce40a88145013229a200cc177194e05440448ab4802f341c00ac2cb02f1004600080e709b205ec12c80ff0a85003e0008011002e00340138011002e0034016800f04be095c2d0806700e5003e00c800d002e004400085230086037412f86eb040600543328165001e0bf42a38109018a3ba2016c00d002e0044016804304ae00ca021c20f04061baa019c00d002e004418d402d801a005c00880011152095c013c5bd01210066006801700220064013820f0dd6080c09240278032003400b801104ae009c37e4019801a005c0088019004f1bac00682030f56083a00cc04100d224d40e88f4b02ee2e3a006c0170022003406e825719ea00643764025966e07445914019841a085a006c01100a2005c000820f003208041018207004a08a401683f903320f7c103820319ea01440098161004e13940c884e705ae0b64180844519ea003403c803303a22c9a006ccf5002600040a8813900620d640068055020100ce03c892f03a22c9457b843d14bd00b600085bb02f1009e67a8b1f169e2cf459b815114ce00ac5a5843d15fe063c0428aca804b004400b805119ea00640128177004e31a41718c6302a22a440168c1509a600ac639402d82ee063c03f8b6a804f00441078017003200940bb82010002009c0a38191005a06640a285bb18c9009e0138011002e343c0a980010b7a0132013c20f0022005c67a8019040e00940bb81610406004c000802702a204e401881eb001a01dc18084a7020201541ac400d9bc20032016c20f0406080467a80510002343c0138191033216ec07d4027804e074406f8a70804f315c6078a89087a3162012c20f0022005c0288cf50032080c07b8151004a228401280f7026a054c0a2802d004e2acc65d8c2501c232ba016c08914e9009e0e88c83191230640708a96804b31d45d381d118b5006667a8051022600840128033019e00b44888c6102a2009c547802b003100ce67a8c2d00a20084086807102e209e45cb862503a2046461486ed02a2009c54080330086343c0f78c2f03b204aa021c151150233d4616813502a60384617402580a200840868cf5163a2b4c58c84b103a22c543768151004e) (q (ReplayFast.packedGroup 4 0x1d645d54001800a150c0048005004a083400a80030002018409a800b19ea053c0a58143075632a45508b39192606946508c1f11220a7c21c80cd08ae1adc237400b841a002c012800303ea105a005c00900360fec006820d00060a3411880c3001e0184285800b0046007c096808b03a62bc2005c02f0296005a004c00d0016081400180070036023c225801303fe011c1068008803700941068222801b00640064005800e000c1af800506e60dd41c68cf5003a081400d4005804a083400a8007000600040028601013e0144473814b0a42040410580ef15422ce403f8b72800b003c0028020804b001c00180250a860d7c79487c50ac212742908a3b0037006c0434025841a03cc0138015000e000c6298ab7001e007c5aa84eb19ea05a40b88cb118f232fc0a780610a02142c65e8143198232e401a8c268017001c001800a804700540018a7d14ee074c55b4021800e000c047401f800e000c02d401580060054003808f000a000c00a8007010e023c074801f02ae008c20b401f84b6018200ac14d00623aec006401180062ce2004c009001b001c001801518ee0394590400b80b205e40b480fa80130fec00380030002023c67a80511d760dd40188009001625b44b98d9112e1002e30980c701120622004c003000e023c75d80310016) (ReplayFast.packedGroup 2 0x2095c00c8007000600140b48c64800f000412b8010800b001c0018c448003083c0018001000e2e740028b9102da2b72002c005000200540038003173a29dc56e8a09005e05c45e0808b08962ef42858958800b00040038003173a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21443 : (runProg 6 (evenMask 217) (s21443,get4 s21443 0) p21443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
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
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h62 h64 h78 h80 h87 h90 h94 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u80 (R u78 Z700 78) 80) 94)
  have u74 := (R u94 (R u80 (R u78 Z709 78) 80) 94)
  have u70 := (R u94 (R u80 (R u78 Z711 78) 80) 94)
  have u110 := (R u94 (R u80 (R u78 Z713 78) 80) 94)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s21443 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5044 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u94 Z1494 94),(R (R Z6100 u64 64) u70 70),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R Z2457 u16 16),Z7484,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3553⟩,⟨⟨(R u8 Z356 8),Z5353,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1771,Z6806,Z1771,Z1771⟩,⟨(R Z2675 u124 124),(R (R Z7696 u28 28) u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3858⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R Z5695 u124 124),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R (R Z1995 u70 70) u110 110),(R (R Z6958 u64 64) u70 70),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,Z2870,Z4520⟩,⟨⟨(R u87 Z1177 87),Z5790,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u43 Z2221 43),Z7163,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u109 Z3150 109),(R Z4728 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5207,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1588,(R Z6410 u28 28),Z1588,Z1588⟩,⟨(R u113 Z2512 113),Z7552,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3619⟩,⟨⟨(R u26 Z469 26),Z5378,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1849,(R (R Z6847 u28 28) u64 64),Z1849,Z1849⟩,⟨(R u62 Z2736 62),(R (R Z7762 u28 28) u64 64),(R u62 Z2736 62),(R u62 Z2736 62)⟩,Z3880⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z5718,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z2051,(R (R Z6981 u64 64) u70 70),Z2051,Z2051⟩,(R u113 Z2924 113),Z4556⟩,⟨⟨(R u22 (R u8 Z1213 8) 22),Z5817,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨(R u107 Z2241 107),(R (R Z7228 u28 28) u74 74),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3238,Z4944⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5271,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1618 87),(R Z6554 u28 28),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2550 113),(R Z7593 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3710⟩,⟨⟨(R u107 Z556 107),Z5407,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1889,(R (R Z6891 u28 28) u70 70),Z1889,Z1889⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z7852 u64 64),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩,(R Z4110 u124 124)⟩,⟨⟨Z1005,Z5743,Z1005,Z1005⟩,⟨(R u8 Z2069 8),(R Z7022 u70 70),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R (R (R Z2994 u90 90) u124 124) u126 126),Z4617⟩,⟨⟨Z1292,Z5842,Z1292,Z1292⟩,⟨(R u107 Z2277 107),(R (R Z7289 u64 64) u74 74),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3319,Z5004⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5289 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u80 Z1668 80),(R (R Z6721 u28 28) u70 70),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨Z2639,(R Z7648 u28 28),Z2639,Z2639⟩,Z3765⟩,⟨⟨(R u45 Z634 45),Z5667,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1959,(R Z6934 u70 70),Z1959,Z1959⟩,(R u87 Z2823 87),Z4236⟩,⟨⟨(R u87 Z1082 87),Z5767,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7078,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3045 107),(R Z4681 u124 124)⟩,⟨⟨Z1388,Z5978,Z1388,Z1388⟩,⟨(R u45 Z2330 45),(R Z7433 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3434,Z5024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5050,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1510,(R (R Z6232 u64 64) u74 74),Z1510,Z1510⟩,⟨(R u80 Z2479 80),Z7489,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3572⟩,⟨⟨(R u8 Z365 8),Z5358,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1780,Z6818,Z1780,Z1780⟩,⟨(R u49 Z2682 49),Z7723,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3862⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5701,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2020,(R Z6964 u70 70),Z2020,Z2020⟩,Z2881,Z4524⟩,⟨⟨(R u87 Z1182 87),Z5795,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u43 Z2225 43),(R (R Z7192 u28 28) u74 74),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R u62 (R Z3180 u30 30) 62) u64 64),Z4927⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5251,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1603 87),Z6442,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2517 113),Z7567,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3639⟩,⟨⟨(R Z481 u14 14),Z5384,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1859,Z6869,Z1859,Z1859⟩,⟨(R u62 Z2748 62),(R (R Z7768 u28 28) u64 64),(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3884⟩,⟨⟨(R Z959 u23 23),Z5726,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u8 Z2056 8),(R Z6988 u70 70),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u113 Z2937 113),Z4566⟩,⟨⟨(R u8 Z1218 8),Z5823,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2245 43),(R Z7236 u74 74),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3261,Z4951⟩⟩,⟨⟨⟨Z141,Z5276,Z141,Z141⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z6630,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2554 113),(R Z7622 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3718⟩,⟨⟨Z565,(R Z5416 u124 124),Z565,Z565⟩,⟨(R u45 Z1899 45),(R Z6898 u70 70),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2795,Z4206⟩,⟨⟨Z1019,Z5753,Z1019,Z1019⟩,⟨Z2080,(R Z7027 u70 70),Z2080,Z2080⟩,(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z4640 u124 124)⟩,⟨⟨(R Z1304 u90 90),(R Z5847 u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2306 45),Z7411,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3325,Z5008⟩⟩,⟨⟨⟨(R u8 Z251 8),Z5294,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z6730 u64 64) u70 70),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2647,Z7671,Z2647,Z2647⟩,Z3773⟩,⟨⟨(R Z748 u16 16),Z5676,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1966,(R Z6940 u70 70),Z1966,Z1966⟩,Z2834,Z4250⟩,⟨⟨(R u22 Z1098 22),(R Z5771 u124 124),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2175,Z7112,Z2175,Z2175⟩,(R (R Z3075 u28 28) u64 64),Z4690⟩,⟨⟨Z1411,(R Z6044 u70 70),Z1411,Z1411⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7443 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3460,Z5029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5196,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1572,Z6304,Z1572,Z1572⟩,⟨(R u49 Z2490 49),(R Z7502 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3593⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z5366,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u43 Z1801 43),Z6827,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2713 113),(R Z7750 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3868⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5709,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2038,(R Z6969 u70 70),Z2038,Z2038⟩,Z2886,Z4534⟩,⟨⟨(R u87 Z1187 87),Z5803,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2229 107),(R (R Z7201 u64 64) u74 74),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R u62 (R Z3184 u30 30) 62) u64 64),Z4931⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5255 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1610,(R Z6456 u28 28),Z1610,Z1610⟩,⟨(R u113 Z2521 113),Z7574,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3677⟩,⟨⟨(R u43 Z530 43),Z5390,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1867,(R Z6873 u64 64),Z1867,Z1867⟩,⟨(R u62 (R u22 Z2754 22) 62),(R Z7832 u64 64),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩,Z4074⟩,⟨⟨Z971,Z5732,Z971,Z971⟩,⟨Z2060,(R (R Z6996 u28 28) u70 70),Z2060,Z2060⟩,(R u62 (R u26 Z2953 26) 62),Z4574⟩,⟨⟨(R u87 Z1232 87),Z5828,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2249 43),(R (R Z7247 u64 64) u74 74),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3299,Z4995⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5280,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u94 Z1652 94),(R Z6670 u64 64),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u113 Z2558 113),(R Z7631 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3756⟩,⟨⟨(R Z589 u28 28),Z5656,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u109 Z1925 109),(R (R Z6904 u70 70) u74 74),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2815,Z4214⟩,⟨⟨Z1029,Z5757,Z1029,Z1029⟩,⟨Z2087,(R (R Z7033 u64 64) u70 70),Z2087,Z2087⟩,(R u43 Z3007 43),Z4656⟩,⟨⟨(R u26 Z1317 26),Z5856,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 Z2311 45),Z7419,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3393,Z5013⟩⟩,⟨⟨⟨(R u8 Z309 8),(R Z5300 u124 124),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1731,(R Z6752 u74 74),Z1731,Z1731⟩,⟨Z2652,Z7678,Z2652,Z2652⟩,Z3799⟩,⟨⟨(R Z776 u77 77),Z5683,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1970,(R (R Z6945 u64 64) u70 70),Z1970,Z1970⟩,Z2852,Z4470⟩,⟨⟨(R u22 Z1105 22),(R Z5776 u124 124),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R (R Z2203 u74 74) u110 110),(R Z7135 u28 28),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,(R u62 (R u45 Z3108 45) 62),Z4696⟩,⟨⟨(R Z1460 u90 90),(R Z6056 u70 70),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7449 u28 28),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3465,(R Z5033 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5201,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1578,Z6350,Z1578,Z1578⟩,⟨(R u113 Z2508 113),Z7518,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3615⟩,⟨⟨(R u1 Z414 1),Z5373,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u107 Z1819 107),(R Z6840 u28 28),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2725 113),(R Z7757 u28 28),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3876⟩,⟨⟨(R (R Z930 u86 86) u90 90),Z5713,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z2047,(R Z6975 u70 70),Z2047,Z2047⟩,Z2891,(R Z4544 u124 124)⟩,⟨⟨(R u87 Z1198 87),Z5810,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2234 107),(R (R Z7217 u28 28) u74 74),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3234 u64 64),Z4936⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5265 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1614,(R Z6494 u28 28),Z1614,Z1614⟩,⟨(R u49 Z2525 49),Z7584,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3683⟩,⟨⟨(R u107 Z547 107),Z5397,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1885,(R Z6886 u70 70),Z1885,Z1885⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7842 u64 64),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,Z4080⟩,⟨⟨Z993,Z5738,Z993,Z993⟩,⟨(R u8 Z2065 8),(R (R (R Z7000 u28 28) u64 64) u70 70),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R u26 Z2962 26),Z4592⟩,⟨⟨(R (R Z1253 u72 72) u86 86),Z5834,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u107 Z2269 107),(R (R (R Z7256 u28 28) u64 64) u74 74),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3313 u124 124) u126 126),(R Z4999 u124 124)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5285,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u94 Z1664 94),(R (R Z6714 u70 70) u74 74),(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨(R u49 Z2588 49),Z7638,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3761⟩,⟨⟨(R u80 Z610 80),Z5663,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1943,(R (R Z6912 u70 70) u74 74),Z1943,Z1943⟩,Z2819,Z4224⟩,⟨⟨Z1035,Z5762,Z1035,Z1035⟩,⟨(R Z2100 u72 72),Z7069,(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u107 Z3037 107),(R Z4664 u124 124)⟩,⟨⟨Z1360,(R Z5863 u124 124),Z1360,Z1360⟩,⟨(R u109 Z2322 109),(R Z7424 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3399,(R Z5018 u124 124)⟩⟩,⟨⟨⟨(R u87 Z345 87),Z5306,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1756,(R Z6783 u28 28),Z1756,Z1756⟩,⟨Z2666,(R Z7687 u64 64),Z2666,Z2666⟩,Z3826⟩,⟨⟨(R u80 Z810 80),Z5689,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1990 u110 110),(R (R Z6949 u28 28) u70 70),(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R Z2864 u64 64),Z4496⟩,⟨⟨(R u22 Z1114 22),Z5782,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u43 Z2213 43),Z7159,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u45 Z3121 45),Z4708⟩,⟨⟨Z1466,(R Z6078 u70 70),Z1466,Z1466⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7475,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3503,(R Z5039 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5046,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u94 Z1497 94),(R Z6182 u74 74),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7485 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3555⟩,⟨⟨(R u8 Z357 8),Z5354,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1772,(R Z6808 u28 28),Z1772,Z1772⟩,⟨(R Z2678 u124 124),Z7714,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3859⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5697,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1996,(R Z6959 u70 70),Z1996,Z1996⟩,Z2871,Z4521⟩,⟨⟨(R u87 Z1178 87),Z5791,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u43 Z2222 43),(R Z7172 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3151 109),Z4921⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5247,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1591,Z6422,Z1591,Z1591⟩,⟨(R u113 Z2513 113),(R Z7556 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3620⟩,⟨⟨(R u26 Z473 26),(R Z5379 u124 124),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1853,Z6857,Z1853,Z1853⟩,⟨(R u62 (R u22 Z2743 22) 62),(R Z7763 u28 28),(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩,Z3881⟩,⟨⟨Z936,Z5721,Z936,Z936⟩,⟨(R u8 Z2053 8),(R (R Z6982 u28 28) u70 70),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u113 Z2928 113),Z4558⟩,⟨⟨(R u22 (R u8 Z1215 8) 22),Z5819,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2242,(R Z7231 u74 74),Z2242,Z2242⟩,Z3239,Z4946⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5272,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1625,(R Z6556 u28 28),Z1625,Z1625⟩,⟨(R u113 Z2551 113),(R Z7595 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3712⟩,⟨⟨(R u107 Z557 107),Z5408,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1890,(R Z6895 u70 70),Z1890,Z1890⟩,Z2787,(R Z4112 u124 124)⟩,⟨⟨Z1016,Z5746,Z1016,Z1016⟩,⟨Z2076,(R Z7023 u70 70),Z2076,Z2076⟩,(R (R (R Z2995 u90 90) u124 124) u126 126),Z4620⟩,⟨⟨Z1293,Z5843,Z1293,Z1293⟩,⟨(R u45 Z2299 45),(R (R Z7292 u64 64) u74 74),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3320,Z5005⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5291,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u80 Z1670 80),(R Z6725 u70 70),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨Z2643,(R Z7650 u28 28),Z2643,Z2643⟩,Z3767⟩,⟨⟨Z724,Z5668,Z724,Z724⟩,⟨Z1962,(R Z6935 u70 70),Z1962,Z1962⟩,(R u87 Z2828 87),Z4240⟩,⟨⟨(R u87 Z1083 87),Z5768,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7081 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3047 u124 124),(R Z4682 u124 124)⟩,⟨⟨Z1407,(R Z5990 u28 28),Z1407,Z1407⟩,⟨(R u45 Z2331 45),(R Z7434 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3436,Z5025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5051 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1518 u77 77),Z6298,(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u80 Z2480 80),(R Z7491 u28 28),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3574⟩,⟨⟨(R u8 Z366 8),Z5363,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1781,Z6823,Z1781,Z1781⟩,⟨(R u49 Z2694 49),(R Z7729 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3863⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5702 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2021,(R Z6965 u70 70),Z2021,Z2021⟩,Z2882,Z4528⟩,⟨⟨(R u87 Z1183 87),Z5798,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u107 Z2226 107),(R Z7195 u74 74),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R u62 (R Z3181 u30 30) 62) u64 64),Z4928⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5252,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1605,(R Z6446 u64 64),Z1605,Z1605⟩,⟨(R u113 Z2518 113),(R Z7568 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3654⟩,⟨⟨(R u43 Z519 43),Z5385,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1862,Z6870,Z1862,Z1862⟩,⟨(R u62 (R u22 Z2749 22) 62),(R Z7807 u64 64),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩,Z3885⟩,⟨⟨Z960,Z5728,Z960,Z960⟩,⟨Z2057,(R (R Z6991 u64 64) u70 70),Z2057,Z2057⟩,Z2942,Z4568⟩,⟨⟨Z1219,Z5824,Z1219,Z1219⟩,⟨(R u43 Z2246 43),(R (R Z7237 u64 64) u74 74),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3262,Z4991⟩⟩,⟨⟨⟨(R u8 Z146 8),Z5277,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6638,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2555 113),Z7623,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3733⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5653,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u45 Z1904 45),(R Z6899 u70 70),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R Z2809 u23 23),Z4208⟩,⟨⟨Z1026,Z5754,Z1026,Z1026⟩,⟨Z2081,(R Z7029 u70 70),Z2081,Z2081⟩,Z2999,Z4646⟩,⟨⟨(R Z1305 u90 90),(R Z5851 u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 Z2307 45),Z7412,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3327,(R Z5009 u124 124)⟩⟩,⟨⟨⟨(R u8 Z260 8),(R Z5295 u124 124),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6736,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2648,(R Z7672 u64 64),Z2648,Z2648⟩,Z3774⟩,⟨⟨(R Z749 u16 16),(R Z5677 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1967,(R Z6941 u70 70),Z1967,Z1967⟩,Z2840,Z4252⟩,⟨⟨(R u22 Z1099 22),Z5773,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2176,Z7116,Z2176,Z2176⟩,(R (R Z3077 u28 28) u64 64),Z4692⟩,⟨⟨Z1412,(R Z6050 u70 70),Z1412,Z1412⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7445 u28 28),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3462,Z5030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5198,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1573,(R Z6310 u28 28),Z1573,Z1573⟩,⟨(R u49 Z2505 49),Z7508,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3609⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5368,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u43 Z1802 43),(R Z6828 u64 64),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2714 113),(R (R Z7753 u28 28) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3873⟩,⟨⟨Z883,Z5710,Z883,Z883⟩,⟨Z2043,(R (R Z6970 u64 64) u70 70),Z2043,Z2043⟩,Z2888,Z4536⟩,⟨⟨(R u87 Z1189 87),(R Z5804 u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2230 107),(R Z7203 u74 74),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3211,Z4932⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5262,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1611,Z6486,Z1611,Z1611⟩,⟨Z2522,Z7576,Z2522,Z2522⟩,Z3679⟩,⟨⟨(R u43 Z531 43),Z5391,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1875,Z6879,Z1875,Z1875⟩,⟨Z2763,Z7833,Z2763,Z2763⟩,Z4077⟩,⟨⟨(R u87 Z980 87),Z5734,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u8 Z2062 8),(R (R Z6997 u28 28) u70 70),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R u62 Z2957 62),Z4576⟩,⟨⟨(R u87 Z1234 87),(R Z5829 u124 124),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2250 43),(R (R Z7251 u28 28) u74 74),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3310,Z4996⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5281,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u94 Z1655 94),(R Z6698 u64 64),(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u49 Z2576 49),(R Z7632 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3758⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5658,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u109 Z1930 109),(R (R Z6905 u70 70) u74 74),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2816,Z4216⟩,⟨⟨Z1030,(R Z5758 u124 124),Z1030,Z1030⟩,⟨Z2089,(R (R Z7035 u64 64) u70 70),Z2089,Z2089⟩,(R u43 Z3009 43),Z4657⟩,⟨⟨(R u26 Z1327 26),(R Z5857 u124 124),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 Z2312 45),Z7421,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3394,Z5014⟩⟩,⟨⟨⟨(R u87 Z340 87),Z5302,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1742,(R Z6758 u74 74),Z1742,Z1742⟩,⟨Z2653,Z7680,Z2653,Z2653⟩,Z3800⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R Z5684 u124 124),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1972,(R Z6946 u70 70),Z1972,Z1972⟩,Z2853,Z4480⟩,⟨⟨(R u22 Z1107 22),Z5778,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R (R Z2204 u74 74) u110 110),(R (R Z7136 u28 28) u64 64),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,(R u62 (R u45 Z3111 45) 62),(R Z4698 u124 124)⟩,⟨⟨(R (R Z1461 u90 90) u124 124),(R Z6058 u70 70),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7451 u28 28),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3467,Z5035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5202,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1579,Z6402,Z1579,Z1579⟩,⟨(R u113 Z2509 113),(R Z7527 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3616⟩,⟨⟨(R u65 Z446 65),Z5374,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u107 Z1827 107),(R Z6842 u28 28),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2726 113),(R (R Z7758 u28 28) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3877⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z5714 u124 124),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z2048,(R Z6977 u70 70),Z2048,Z2048⟩,Z2893,Z4550⟩,⟨⟨(R u87 Z1199 87),(R Z5811 u124 124),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2238 107),(R Z7223 u74 74),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3235 u64 64),Z4941⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5268,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1615 87),(R Z6532 u64 64),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2526 49),(R Z7587 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3684⟩,⟨⟨(R u107 Z548 107),Z5398,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1886,(R Z6887 u70 70),Z1886,Z1886⟩,⟨(R Z2783 u86 86),Z7844,(R Z2783 u86 86),(R Z2783 u86 86)⟩,Z4082⟩,⟨⟨Z995,Z5739,Z995,Z995⟩,⟨Z2066,(R Z7018 u70 70),Z2066,Z2066⟩,(R u62 (R u26 Z2964 26) 62),Z4600⟩,⟨⟨Z1254,(R Z5836 u124 124),Z1254,Z1254⟩,⟨(R u107 Z2270 107),(R Z7281 u74 74),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3314 u126 126),Z5001⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5286,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u94 (R u80 Z1665 80) 94),(R Z6718 u70 70),(R u94 (R u80 Z1665 80) 94),(R u94 (R u80 Z1665 80) 94)⟩,⟨Z2628,Z7639,Z2628,Z2628⟩,Z3762⟩,⟨⟨(R Z615 u74 74),Z5664,(R Z615 u74 74),(R Z615 u74 74)⟩,⟨Z1949,(R (R Z6913 u70 70) u74 74),Z1949,Z1949⟩,(R u87 Z2820 87),Z4228⟩,⟨⟨Z1038,Z5763,Z1038,Z1038⟩,⟨(R Z2101 u72 72),(R Z7072 u28 28),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u107 Z3041 107),Z4672⟩,⟨⟨Z1371,Z5865,Z1371,Z1371⟩,⟨(R u109 Z2323 109),Z7428,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3412,Z5020⟩⟩,⟨⟨⟨(R u87 Z346 87),(R Z5307 u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1768,Z6787,Z1768,Z1768⟩,⟨Z2667,(R Z7691 u28 28),Z2667,Z2667⟩,Z3827⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z5690 u124 124),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z6953 u70 70),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,(R Z2865 u64 64),(R Z4502 u124 124)⟩,⟨⟨(R (R u22 Z1121 22) u30 30),(R Z5783 u124 124),(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨(R u43 Z2214 43),Z7160,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 Z3143 109),(R Z4712 u124 124)⟩,⟨⟨Z1477,(R Z6086 u70 70),Z1477,Z1477⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7477,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3506,Z5041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5047,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u94 Z1499 94),(R (R Z6194 u28 28) u74 74),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7487 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3559⟩,⟨⟨(R u8 Z359 8),Z5355,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1774,Z6812,Z1774,Z1774⟩,⟨(R Z2679 u124 124),Z7721,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3860⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5698,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2017,(R Z6960 u70 70),Z2017,Z2017⟩,Z2875,Z4522⟩,⟨⟨(R u87 Z1180 87),Z5792,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u43 Z2223 43),(R Z7189 u74 74),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3153 u126 126),Z4925⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5248,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1594 u23 23),Z6430,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u113 Z2515 113),Z7562,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3632⟩,⟨⟨Z474,Z5381,Z474,Z474⟩,⟨Z1856,Z6863,Z1856,Z1856⟩,⟨(R u22 Z2744 22),(R Z7764 u28 28),(R u22 Z2744 22),(R u22 Z2744 22)⟩,Z3882⟩,⟨⟨(R Z957 u23 23),(R Z5722 u124 124),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z2054,(R Z6985 u70 70),Z2054,Z2054⟩,(R u113 Z2930 113),Z4560⟩,⟨⟨(R u22 Z1216 22),(R Z5820 u124 124),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u43 Z2243 43),(R Z7233 u74 74),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3258,Z4947⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5273,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z6562 u28 28),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2552 113),(R (R Z7596 u28 28) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3713⟩,⟨⟨(R u107 Z558 107),(R Z5409 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u45 Z1892 45),(R Z6896 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2790,Z4118⟩,⟨⟨Z1017,(R Z5747 u124 124),Z1017,Z1017⟩,⟨Z2077,(R Z7024 u70 70),Z2077,Z2077⟩,(R (R Z2996 u90 90) u124 124),Z4632⟩,⟨⟨(R Z1301 u90 90),(R Z5844 u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u45 Z2300 45),(R Z7401 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3322,Z5006⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5292,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u80 Z1671 80),(R Z6727 u70 70),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨Z2645,(R (R Z7651 u28 28) u64 64),Z2645,Z2645⟩,Z3769⟩,⟨⟨(R Z746 u16 16),(R Z5669 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1964,(R (R Z6936 u28 28) u70 70),Z1964,Z1964⟩,(R u87 Z2831 87),(R Z4242 u124 124)⟩,⟨⟨(R Z1093 u86 86),Z5769,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7097 u28 28),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3073 u64 64),(R Z4683 u124 124)⟩,⟨⟨Z1408,(R (R Z6034 u70 70) u74 74),Z1408,Z1408⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7438,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3437,(R Z5026 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5053,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u94 (R u78 Z1548 78) 94),Z6300,(R u94 (R u78 Z1548 78) 94),(R u94 (R u78 Z1548 78) 94)⟩,⟨(R u80 Z2481 80),Z7497,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3578⟩,⟨⟨(R u8 Z369 8),Z5364,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1784,Z6824,Z1784,Z1784⟩,⟨(R u113 Z2708 113),(R Z7732 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3864⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5706 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2022,(R Z6966 u70 70),Z2022,Z2022⟩,Z2883,Z4530⟩,⟨⟨(R u87 Z1184 87),(R Z5799 u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u107 Z2227 107),(R Z7196 u74 74),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R u62 (R Z3182 u30 30) 62) u64 64),Z4929⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5253,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1607 87),(R Z6448 u64 64),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2519 113),Z7571,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3656⟩,⟨⟨(R u43 Z522 43),(R Z5387 u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1863,Z6871,Z1863,Z1863⟩,⟨(R u22 Z2750 22),Z7821,(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3886⟩,⟨⟨(R Z962 u23 23),(R Z5729 u124 124),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u8 Z2058 8),(R (R Z6994 u28 28) u70 70),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2946,Z4570⟩,⟨⟨(R u8 Z1220 8),(R Z5825 u124 124),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u43 Z2247 43),(R (R Z7238 u28 28) u74 74),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3263,Z4992⟩⟩,⟨⟨⟨(R u8 Z152 8),Z5278,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6650 u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2556 113),Z7628,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3735⟩,⟨⟨(R Z587 u16 16),Z5654,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u109 Z1918 109),(R (R Z6902 u70 70) u74 74),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2810 u23 23),Z4210⟩,⟨⟨Z1027,Z5755,Z1027,Z1027⟩,⟨Z2083,(R (R Z7030 u64 64) u70 70),Z2083,Z2083⟩,(R u43 Z3002 43),Z4648⟩,⟨⟨(R u26 Z1315 26),Z5853,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 Z2309 45),(R Z7413 u28 28),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3328,Z5011⟩⟩,⟨⟨⟨(R u22 (R u8 Z263 8) 22),Z5298,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6738 u28 28),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2650,Z7674,Z2650,Z2650⟩,Z3793⟩,⟨⟨(R u80 Z755 80),Z5681,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1968,(R Z6942 u70 70),Z1968,Z1968⟩,Z2841,Z4296⟩,⟨⟨(R u22 Z1101 22),Z5774,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2178,(R Z7132 u28 28),Z2178,Z2178⟩,(R (R Z3078 u28 28) u64 64),Z4693⟩,⟨⟨Z1444,(R Z6052 u70 70),Z1444,Z1444⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7447 u28 28),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3463,Z5031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5199,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1575,(R Z6346 u64 64),Z1575,Z1575⟩,⟨(R u113 Z2506 113),Z7510,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3613⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z5369,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u107 Z1815 107),Z6833,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2718 113),(R Z7754 u28 28),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3874⟩,⟨⟨(R u26 (R u22 Z894 22) 26),Z5711,(R u26 (R u22 Z894 22) 26),(R u26 (R u22 Z894 22) 26)⟩,⟨Z2044,(R Z6971 u70 70),Z2044,Z2044⟩,Z2889,Z4540⟩,⟨⟨(R u87 Z1190 87),Z5806,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2232 107),(R (R Z7205 u28 28) u74 74),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3229,Z4933⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5263,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1612 87),(R Z6490 u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2523 49),(R Z7577 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3680⟩,⟨⟨(R u107 Z542 107),Z5392,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1879,(R Z6880 u64 64),Z1879,Z1879⟩,⟨Z2772,(R Z7839 u64 64),Z2772,Z2772⟩,Z4078⟩,⟨⟨Z989,(R Z5735 u124 124),Z989,Z989⟩,⟨Z2063,(R (R Z6998 u28 28) u70 70),Z2063,Z2063⟩,(R u62 Z2958 62),(R Z4578 u124 124)⟩,⟨⟨(R u87 Z1236 87),Z5831,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2251 43),(R (R Z7253 u28 28) u74 74),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R Z3311 u124 124) u126 126),Z4997⟩⟩,⟨⟨⟨Z187,(R Z5282 u124 124),Z187,Z187⟩,⟨(R u94 Z1662 94),(R Z6710 u64 64),(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u49 Z2577 49),(R Z7633 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3759⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5659,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u109 Z1931 109),(R (R (R Z6907 u28 28) u70 70) u74 74),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u87 Z2817 87),Z4217⟩,⟨⟨Z1031,Z5760,Z1031,Z1031⟩,⟨Z2092,(R (R Z7036 u64 64) u70 70),Z2092,Z2092⟩,(R u43 Z3016 43),Z4659⟩,⟨⟨(R (R (R u26 Z1329 26) u28 28) u30 30),Z5859,(R (R (R u26 Z1329 26) u28 28) u30 30),(R (R (R u26 Z1329 26) u28 28) u30 30)⟩,⟨(R u109 Z2319 109),(R Z7422 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3395,Z5015⟩⟩,⟨⟨⟨(R u87 Z342 87),Z5303,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1754,(R Z6760 u74 74),Z1754,Z1754⟩,⟨Z2654,Z7683,Z2654,Z2654⟩,Z3821⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z5686,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1975,(R Z6947 u70 70),Z1975,Z1975⟩,Z2859,Z4492⟩,⟨⟨(R u22 Z1108 22),Z5779,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R (R Z2206 u74 74) u110 110),(R Z7151 u64 64),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,(R u62 (R u45 Z3113 45) 62),(R Z4700 u124 124)⟩,⟨⟨(R (R Z1462 u90 90) u124 124),(R (R Z6062 u28 28) u70 70),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7452 u28 28) u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3498,Z5036⟩⟩⟩,⟨⟨⟨⟨Z35,Z5203,Z35,Z35⟩,⟨Z1582,Z6404,Z1582,Z1582⟩,⟨(R u113 Z2510 113),(R Z7529 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3617⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z5376,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1837,(R Z6844 u28 28),Z1837,Z1837⟩,⟨Z2731,(R Z7759 u28 28),Z2731,Z2731⟩,Z3878⟩,⟨⟨(R Z932 u86 86),Z5716,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2049,(R Z6978 u70 70),Z2049,Z2049⟩,(R u49 Z2902 49),Z4553⟩,⟨⟨Z1201,Z5813,Z1201,Z1201⟩,⟨(R u107 Z2239 107),(R (R Z7226 u64 64) u74 74),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3236 u64 64),Z4942⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5269,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1616 87),(R Z6542 u28 28),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2528 49),(R Z7590 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3688⟩,⟨⟨(R u107 Z551 107),(R Z5400 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1887,(R Z6888 u70 70),Z1887,Z1887⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z7848 u64 64),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩,Z4096⟩,⟨⟨Z996,(R Z5740 u124 124),Z996,Z996⟩,⟨(R u8 Z2067 8),(R Z7020 u70 70),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u62 (R u26 Z2965 26) 62),Z4604⟩,⟨⟨(R u26 Z1255 26),Z5838,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2272 107),(R (R Z7282 u64 64) u74 74),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3316 u124 124) u126 126),Z5002⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5287,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u94 Z1666 94),(R Z6719 u70 70),(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨Z2633,Z7641,Z2633,Z2633⟩,Z3763⟩,⟨⟨(R u45 Z631 45),Z5665,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1955,(R (R (R Z6916 u64 64) u70 70) u74 74),Z1955,Z1955⟩,Z2821,Z4232⟩,⟨⟨Z1040,Z5764,Z1040,Z1040⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7076,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3042 107),Z4676⟩,⟨⟨(R Z1383 u28 28),(R Z5867 u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2325 109),Z7430,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3432,Z5021⟩⟩,⟨⟨⟨(R Z348 u72 72),Z5309,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1769,(R Z6792 u64 64),Z1769,Z1769⟩,⟨Z2670,(R Z7693 u28 28),Z2670,Z2670⟩,Z3829⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z5693,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z6955 u70 70),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,(R Z2866 u64 64),(R Z4504 u124 124)⟩,⟨⟨(R u87 Z1175 87),Z5785,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u43 Z2217 43),Z7161,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u109 Z3145 109),Z4720⟩,⟨⟨(R Z1489 u30 30),(R Z6094 u70 70),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨Z2435,(R Z7478 u64 64),Z2435,Z2435⟩,Z3517,Z5042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5048 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u94 Z1501 94),(R (R Z6230 u64 64) u74 74),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7488 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3564⟩,⟨⟨(R u8 Z360 8),Z5357,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1775,Z6814,Z1775,Z1775⟩,⟨(R Z2680 u124 124),(R Z7722 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3861⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5699 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2018,(R (R Z6961 u28 28) u70 70),Z2018,Z2018⟩,Z2877,Z4523⟩,⟨⟨(R u87 Z1181 87),(R Z5793 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2224 43),(R Z7190 u74 74),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R u62 Z3179 62) u64 64),Z4926⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5250,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1602,Z6434,Z1602,Z1602⟩,⟨(R u113 Z2516 113),(R Z7566 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3633⟩,⟨⟨(R u26 Z475 26),Z5383,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1858,(R Z6868 u64 64),Z1858,Z1858⟩,⟨(R u62 Z2745 62),(R (R Z7765 u28 28) u64 64),(R u62 Z2745 62),(R u62 Z2745 62)⟩,Z3883⟩,⟨⟨(R Z958 u23 23),Z5725,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z2055,(R Z6987 u70 70),Z2055,Z2055⟩,(R u113 Z2934 113),Z4564⟩,⟨⟨(R u22 (R u8 Z1217 8) 22),Z5822,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u43 Z2244 43),(R Z7234 u74 74),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3260,(R Z4949 u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5274 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z6566 u28 28) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2553 113),Z7614,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3716⟩,⟨⟨Z559,Z5411,Z559,Z559⟩,⟨(R u45 Z1898 45),(R Z6897 u70 70),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2793,Z4120⟩,⟨⟨Z1018,(R Z5751 u124 124),Z1018,Z1018⟩,⟨Z2078,(R (R Z7026 u64 64) u70 70),Z2078,Z2078⟩,(R (R Z2997 u90 90) u126 126),Z4636⟩,⟨⟨(R Z1302 u90 90),Z5846,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 Z2301 45),Z7405,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3324,Z5007⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5293,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6729 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2646,Z7669,Z2646,Z2646⟩,Z3771⟩,⟨⟨(R Z747 u16 16),Z5675,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1965,(R Z6939 u70 70),Z1965,Z1965⟩,(R u87 Z2833 87),(R Z4244 u124 124)⟩,⟨⟨(R u22 Z1096 22),Z5770,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2155,Z7101,Z2155,Z2155⟩,(R (R Z3074 u28 28) u64 64),(R Z4684 u124 124)⟩,⟨⟨Z1409,(R Z6042 u70 70),Z1409,Z1409⟩,⟨(R u45 Z2334 45),Z7440,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3439,Z5028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5055 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u94 (R (R Z1567 u86 86) u90 90) 94) u126 126),Z6302,(R (R u94 (R (R Z1567 u86 86) u90 90) 94) u126 126),(R (R u94 (R (R Z1567 u86 86) u90 90) 94) u126 126)⟩,⟨(R Z2482 u110 110),Z7501,(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3591⟩,⟨⟨(R u8 Z372 8),Z5365,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u43 Z1789 43),Z6825,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2712 113),(R (R Z7747 u28 28) u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3866⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5708,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2025,(R Z6967 u70 70),Z2025,Z2025⟩,Z2884,Z4532⟩,⟨⟨(R u87 Z1186 87),Z5801,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u107 Z2228 107),(R Z7198 u74 74),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u62 (R Z3183 u30 30) 62),Z4930⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5254,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1609 87),(R Z6454 u28 28),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2520 113),Z7573,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3672⟩,⟨⟨(R u43 Z525 43),Z5389,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1864,Z6872,Z1864,Z1864⟩,⟨(R u62 (R u22 Z2752 22) 62),Z7828,(R u62 (R u22 Z2752 22) 62),(R u62 (R u22 Z2752 22) 62)⟩,Z4056⟩,⟨⟨(R u87 Z967 87),Z5731,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u8 Z2059 8),(R (R Z6995 u28 28) u70 70),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R u62 Z2947 62),Z4572⟩,⟨⟨(R u8 Z1221 8),Z5827,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2248 43),(R Z7242 u74 74),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3298,Z4993⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5279,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z6658,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2557 113),(R Z7629 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3739⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5655,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u109 Z1924 109),(R (R Z6903 u70 70) u74 74),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2813 u23 23),Z4212⟩,⟨⟨Z1028,Z5756,Z1028,Z1028⟩,⟨Z2086,(R Z7032 u70 70),Z2086,Z2086⟩,(R u43 Z3005 43),Z4652⟩,⟨⟨(R u26 Z1316 26),(R Z5854 u124 124),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 Z2310 45),Z7417,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3339,Z5012⟩⟩,⟨⟨⟨Z300,Z5299,Z300,Z300⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6742,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2651,(R Z7677 u64 64),Z2651,Z2651⟩,Z3794⟩,⟨⟨(R u80 Z758 80),Z5682,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1969,(R Z6944 u70 70),Z1969,Z1969⟩,Z2846,(R Z4304 u124 124)⟩,⟨⟨(R u22 Z1102 22),Z5775,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R Z2202 u110 110),(R Z7133 u28 28),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3105,Z4695⟩,⟨⟨Z1447,(R Z6054 u70 70),Z1447,Z1447⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7448 u28 28),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3464,Z5032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5200,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1576,(R Z6348 u64 64),Z1576,Z1576⟩,⟨(R u113 Z2507 113),(R Z7512 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3614⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z5370 u124 124),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u107 Z1818 107),Z6835,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2719 113),(R Z7755 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3875⟩,⟨⟨Z925,Z5712,Z925,Z925⟩,⟨Z2046,(R (R Z6972 u28 28) u70 70),Z2046,Z2046⟩,Z2890,(R Z4542 u124 124)⟩,⟨⟨(R u87 Z1196 87),Z5807,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2233 107),(R Z7215 u74 74),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3232 u64 64),(R Z4934 u124 124)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),Z5264,(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,⟨(R u87 Z1613 87),(R Z6492 u64 64),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2524 49),(R Z7578 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3682⟩,⟨⟨(R u107 Z545 107),Z5396,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1884,(R Z6883 u64 64),Z1884,Z1884⟩,⟨(R Z2781 u126 126),(R Z7841 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z4079⟩,⟨⟨Z992,Z5737,Z992,Z992⟩,⟨(R u8 Z2064 8),(R (R Z6999 u28 28) u70 70),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R u62 (R u26 Z2959 26) 62),(R Z4580 u124 124)⟩,⟨⟨Z1245,(R Z5832 u124 124),Z1245,Z1245⟩,⟨(R u43 Z2252 43),(R (R Z7255 u28 28) u74 74),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R (R Z3312 u124 124) u126 126),Z4998⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5284,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u94 (R u80 Z1663 80) 94),(R Z6712 u64 64),(R u94 (R u80 Z1663 80) 94),(R u94 (R u80 Z1663 80) 94)⟩,⟨(R u49 Z2579 49),Z7636,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3760⟩,⟨⟨(R u80 Z608 80),(R Z5660 u124 124),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1939,(R (R Z6910 u70 70) u74 74),Z1939,Z1939⟩,Z2818,Z4222⟩,⟨⟨Z1032,Z5761,Z1032,Z1032⟩,⟨(R Z2099 u72 72),Z7068,(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u43 Z3018 43),(R Z4662 u124 124)⟩,⟨⟨(R (R (R u26 Z1333 26) u28 28) u30 30),(R Z5861 u124 124),(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R u26 Z1333 26) u28 28) u30 30)⟩,⟨(R u109 Z2320 109),Z7423,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3397,Z5017⟩⟩,⟨⟨⟨(R u87 Z343 87),(R Z5304 u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1755,(R (R Z6763 u64 64) u74 74),Z1755,Z1755⟩,⟨Z2664,(R Z7684 u64 64),Z2664,Z2664⟩,Z3825⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z5688,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1981,(R Z6948 u70 70),Z1981,Z1981⟩,(R Z2862 u64 64),Z4494⟩,⟨⟨(R u22 Z1111 22),(R Z5780 u124 124),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u43 Z2212 43),Z7158,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u62 (R u45 Z3115 45) 62),Z4706⟩,⟨⟨(R (R Z1465 u90 90) u124 124),(R Z6074 u70 70),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7474,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3500,Z5038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5205 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1584,Z6406,Z1584,Z1584⟩,⟨(R u113 Z2511 113),(R (R Z7530 u28 28) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3618⟩,⟨⟨(R u26 Z462 26),Z5377,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1840,(R Z6846 u28 28),Z1840,Z1840⟩,⟨Z2734,(R Z7761 u28 28),Z2734,Z2734⟩,Z3879⟩,⟨⟨(R Z933 u90 90),Z5717,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z2050,(R Z6980 u70 70),Z2050,Z2050⟩,(R u113 Z2921 113),Z4555⟩,⟨⟨(R u22 Z1212 22),(R Z5815 u124 124),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u107 Z2240 107),(R Z7227 u74 74),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3237,Z4943⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5270,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1617,(R Z6550 u28 28),Z1617,Z1617⟩,⟨(R u113 Z2549 113),(R Z7592 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3708⟩,⟨⟨(R u107 Z554 107),Z5403,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1888,(R Z6889 u70 70),Z1888,Z1888⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7851 u64 64),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,Z4104⟩,⟨⟨Z999,Z5742,Z999,Z999⟩,⟨(R u8 Z2068 8),(R (R Z7021 u64 64) u70 70),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R (R Z2993 u124 124) u126 126),(R Z4612 u124 124)⟩,⟨⟨Z1280,(R Z5840 u124 124),Z1280,Z1280⟩,⟨(R u107 Z2273 107),(R (R Z7286 u64 64) u74 74),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3318,Z5003⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5288,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u94 (R u80 Z1667 80) 94),(R Z6720 u70 70),(R u94 (R u80 Z1667 80) 94),(R u94 (R u80 Z1667 80) 94)⟩,⟨Z2637,(R Z7642 u64 64),Z2637,Z2637⟩,Z3764⟩,⟨⟨(R u45 Z633 45),Z5666,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1956,(R Z6933 u70 70),Z1956,Z1956⟩,(R u87 Z2822 87),Z4234⟩,⟨⟨(R Z1068 u23 23),(R Z5765 u124 124),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7077,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3044 107),Z4680⟩,⟨⟨(R Z1385 u28 28),(R Z5870 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z7432,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3433,Z5023⟩⟩,⟨⟨⟨(R u8 Z354 8),(R Z5311 u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1770,Z6800,Z1770,Z1770⟩,⟨Z2673,(R Z7695 u28 28),Z2673,Z2673⟩,Z3830⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z5694,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z6957 u70 70),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,Z2868,Z4514⟩,⟨⟨(R u87 Z1176 87),(R Z5787 u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u43 Z2218 43),(R Z7162 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u109 Z3147 109),(R Z4726 u124 124)⟩,⟨⟨(R u94 Z1493 94),(R (R Z6098 u64 64) u70 70),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R Z2456 u64 64),(R Z7482 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3531,Z5043⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21443 ok21443)
