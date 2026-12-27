import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s26085 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155503644696) (lf 57349) (lf 57349)) (node (lf 103915460059277) (lf 9298276015816687157320) (lf 103915460059277) (lf 103915460059277)) (node (lf 761931) (lf 1540256) (lf 761931) (lf 761931)) (lf 9335178535360133824700)) (node (node (lf 2885787659) (lf 13825064988) (lf 2885787659) (lf 2885787659)) (node (lf 4362543159) (lf 12617580552) (lf 4362543159) (lf 4362543159)) (node (lf 6778560549) (lf 129753513033766) (lf 6778560549) (lf 6778560549)) (lf 3522869)) (node (node (lf 1261038683667218440) (lf 138549069316126) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 35738356228145) (lf 130851279847436) (lf 35738356228145) (lf 35738356228145)) (node (lf 13429734148749317144620) (lf 8781695112063214223410) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3449251)) (node (node (lf 1035927981128999074) (lf 136352327729216) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1062970472298791108) (lf 1098959680723943444) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 16846315699) (lf 17046683715))) (node (node (node (lf 1597587) (lf 9150449835259330035736) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486540) (lf 720654014831771656) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510321693) (lf 6567806592340562624548) (lf 6510321693) (lf 6510321693)) (lf 3350935)) (node (node (lf 1171471) (lf 1008911876090232860) (lf 1171471) (lf 1171471)) (node (lf 66524816023593) (lf 738678309214519308) (lf 66524816023593) (lf 66524816023593)) (node (lf 6912794663) (lf 936852087995236394) (lf 6912794663) (lf 6912794663)) (lf 3424585)) (node (node (lf 10478164980977407000588) (lf 9371900839435329765406) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663171) (lf 936852086116188174) (lf 1663171) (lf 1663171)) (node (lf 15906676909) (lf 15570108472) (lf 15906676909) (lf 15906676909)) (lf 3506559)) (node (node (lf 26940786647049) (lf 139652204838996) (lf 26940786647049) (lf 26940786647049)) (node (lf 1071971074416656526) (lf 129752305074196) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1135043461982863588) (lf 1080973874818842696))) (node (node (node (lf 10000375941) (lf 9298275989428408090648) (lf 10000375941) (lf 10000375941)) (node (lf 131953275011240) (lf 1062937482117349384) (lf 131953275011240) (lf 131953275011240)) (node (lf 193520556818524) (lf 9002812838871671652388) (lf 193520556818524) (lf 193520556818524)) (lf 3490073)) (node (node (lf 5435924489) (lf 1144027563506122780) (lf 5435924489) (lf 5435924489)) (node (lf 12819194011) (lf 90169349013516) (lf 12819194011) (lf 12819194011)) (node (lf 136905372803301) (lf 9002812845468741419056) (lf 136905372803301) (lf 136905372803301)) (lf 3408225)) (node (node (lf 123708011454623) (lf 7822284270745919422504) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729259987013) (lf 1071944682177413140) (lf 57729259987013) (lf 57729259987013)) (node (lf 1144045712696983758) (lf 15973449838) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 107215269134364)) (node (node (lf 128104984289445) (lf 9298113876334496874550) (lf 128104984289445) (lf 128104984289445)) (node (lf 16174948559) (lf 1062940782262845478) (lf 16174948559) (lf 16174948559)) (lf 1693419988130267192) (lf 864774695634042904))) (node (node (node (lf 1677795335) (lf 864783491727163420) (lf 1677795335) (lf 1677795335)) (node (lf 7852204069) (lf 846773496096096264) (lf 7852204069) (lf 7852204069)) (node (lf 1990891) (lf 127554355527716) (lf 1990891) (lf 1990891)) (lf 3260709)) (node (node (lf 5704491029) (lf 92369580261406) (lf 5704491029) (lf 5704491029)) (node (lf 35738356211743) (lf 96766418878476) (lf 35738356211743) (lf 35738356211743)) (node (lf 7315742763) (lf 8560172052492199690288) (lf 7315742763) (lf 7315742763)) (lf 3178861)) (node (node (lf 3020234789) (lf 131952938975276) (lf 3020234789) (lf 3020234789)) (node (lf 1695947) (lf 6567833605142233874452) (lf 1695947) (lf 1695947)) (lf 132507192107185) (lf 13087719478)) (node (node (lf 26941055131661) (lf 9298086860234290741312) (lf 26941055131661) (lf 26941055131661)) (node (lf 1098999269653250196) (lf 11812470832) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2072701) (lf 8855148807692109463576)))) (node (node (node (node (lf 1106053) (lf 139648178307096) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 9372062998708729348180) (lf 97318390243469) (lf 97318390243469)) (node (lf 1007691) (lf 1062977066146562152) (lf 1007691) (lf 1007691)) (lf 14093884496544902398014)) (node (node (lf 11476770955) (lf 16643981340) (lf 11476770955) (lf 11476770955)) (node (lf 35737953558569) (lf 130851011411976) (lf 35737953558569) (lf 35737953558569)) (node (lf 15638241445) (lf 7231916403891613597738) (lf 15638241445) (lf 15638241445)) (lf 3375425)) (node (node (lf 10268876937) (lf 7379562407478526738462) (lf 10268876937) (lf 10268876937)) (node (lf 175926222979120) (lf 765699907113009166) (lf 175926222979120) (lf 175926222979120)) (node (lf 132507057873069) (lf 130853829984306) (lf 132507057873069) (lf 132507057873069)) (lf 3187075)) (node (node (lf 1384489) (lf 123158724870216) (lf 1384489) (lf 1384489)) (node (lf 1062970471896088716) (lf 1098981673104474132) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 8389566579) (lf 954870335600754742))) (node (node (node (lf 1409359877) (lf 8855337958876459368472) (lf 1409359877) (lf 1409359877)) (node (lf 62125695672361) (lf 6493920521460625080328) (lf 62125695672361) (lf 62125695672361)) (node (lf 1843421) (lf 9002776810074652622884) (lf 1843421) (lf 1843421)) (lf 3326217)) (node (node (lf 86871016292486) (lf 1144019866924613660) (lf 86871016292486) (lf 86871016292486)) (node (lf 12819341491) (lf 87970325921804) (lf 12819341491) (lf 12819341491)) (node (lf 1908841) (lf 107763548586026) (lf 1908841) (lf 1908841)) (lf 3440975)) (node (node (lf 1302559) (lf 100066832859176) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 127552879132686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69826572574799) (lf 16375513144) (lf 69826572574799) (lf 69826572574799)) (lf 878301993096364056)) (node (node (lf 57727112224777) (lf 139653010145376) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750412361) (lf 765702107344224292) (lf 53331750412361) (lf 53331750412361)) (lf 1135043461982748884) (lf 1080980471888609364))) (node (node (node (lf 13221666949) (lf 10603446300) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 6493992579054663139336) (lf 1466419) (lf 1466419)) (node (lf 843877) (lf 1044925280483213348) (lf 843877) (lf 843877)) (lf 3440925)) (node (node (lf 1225023082331226120) (lf 1135023662652096540) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 855787295240175770) (lf 765688906225369100) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 136905372803273) (lf 1062946276330897456) (lf 136905372803273) (lf 136905372803273)) (lf 3514795)) (node (node (lf 1008911880453079192) (lf 7822320299542938452008) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57729796874249) (lf 6567779561946705330196) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856946225) (lf 129755526299716) (lf 62129856946225) (lf 62129856946225)) (lf 123158389325852)) (node (node (lf 1044931881915957412) (lf 9371954895824997842998) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16175079633) (lf 93469226237994) (lf 16175079633) (lf 16175079633)) (lf 8389615731) (lf 1008889885857382424))) (node (node (node (lf 40134926082057) (lf 1008898681950502940) (lf 40134926082057) (lf 40134926082057)) (node (lf 1387172460662915092) (lf 96766150443016) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1990819) (lf 134151425392676) (lf 1990819) (lf 1990819)) (lf 3211559)) (node (node (lf 954846693886673028) (lf 6715389548831227346974) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1432213954964668446) (lf 97865930522636) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 15906726091) (lf 114361021104176) (lf 15906726091) (lf 15906726091)) (lf 3342701)) (node (node (lf 774711505958748292) (lf 105565330604086) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14027415693) (lf 8560081965106489327636) (lf 14027415693) (lf 14027415693)) (lf 132507057856721) (lf 13826023502)) (node (node (lf 59926403964941) (lf 9371900858127027437632) (lf 59926403964941) (lf 59926403964941)) (node (lf 974871) (lf 1062947379332612146) (lf 974871) (lf 974871)) (lf 1711436586065690716) (lf 6715371531134182948888)))) (node (node (node (node (lf 1597573) (lf 9150404799263056248856) (lf 1597573) (lf 1597573)) (node (lf 130304007577741) (lf 1540179) (lf 130304007577741) (lf 130304007577741)) (node (lf 2056413) (lf 16375873652) (lf 2056413) (lf 2056413)) (lf 17114808558)) (node (node (lf 13624500363) (lf 954863182198259740) (lf 13624500363) (lf 13624500363)) (node (lf 66524279136297) (lf 6272559594774731063308) (lf 66524279136297) (lf 66524279136297)) (node (lf 16443547845) (lf 7231925411090868355114) (lf 16443547845) (lf 16443547845)) (lf 3522881)) (node (node (lf 2080612379) (lf 9371810767442782191646) (lf 2080612379) (lf 2080612379)) (node (lf 106115557105825) (lf 90169483231246) (lf 106115557105825) (lf 106115557105825)) (node (lf 139104396091621) (lf 134153036005432) (lf 139104396091621) (lf 139104396091621)) (lf 3441021)) (node (node (lf 57727112241189) (lf 116562057658446) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929465414) (lf 9002893894868871446548) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8121131093) (lf 900827140743299136))) (node (node (node (lf 4630618117) (lf 9371873814539030609944) (lf 4630618117) (lf 4630618117)) (node (lf 7583703081) (lf 8781316786604770230280) (lf 7583703081) (lf 7583703081)) (node (lf 2072797) (lf 846773497975144484) (lf 2072797) (lf 2072797)) (lf 3293453)) (node (node (lf 113260302033030) (lf 1117002666804314140) (lf 113260302033030) (lf 113260302033030)) (node (lf 12685041835) (lf 1062937482385784844) (lf 12685041835) (lf 12685041835)) (node (lf 108807751488355205487820872) (lf 129753781469226) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3391829)) (node (node (lf 10551960982613777367054) (lf 123156577386536) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13490495621) (lf 747685509006147604) (lf 13490495621) (lf 13490495621)) (node (lf 132507192090831) (lf 1062957276816310340) (lf 132507192090831) (lf 132507192090831)) (lf 1080971123154092056)) (node (node (lf 57728185999369) (lf 138555109113976) (lf 57728185999369) (lf 57728185999369)) (node (lf 6510223439) (lf 1062939682751217700) (lf 6510223439) (lf 6510223439)) (lf 8121147447) (lf 1144037463741677664))) (node (node (node (lf 2617319431) (lf 927828389891653660) (lf 2617319431) (lf 2617319431)) (node (lf 1089971177395601554) (lf 6494001586253917896712) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1892581) (lf 882808892064038948) (lf 1892581) (lf 1892581)) (lf 3359007)) (node (node (lf 12013707411) (lf 1135030259721961500) (lf 12013707411) (lf 12013707411)) (node (lf 1126003272882405530) (lf 9002776796880513089548) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 9150666052579048063176) (lf 882808892869345328) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3228003)) (node (node (lf 303139) (lf 9298239969427482083368) (lf 303139) (lf 303139)) (node (lf 128107132035269) (lf 90169885884436) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722695761) (lf 130855843250256) (lf 62129722695761) (lf 62129722695761)) (lf 13087522846)) (node (node (lf 1342130966025822242) (lf 8265042170506912530496) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1744981) (lf 1062942981286101034) (lf 1744981) (lf 1744981)) (lf 16980599027) (lf 1143997876691763224))) (node (node (node (lf 756688309476966532) (lf 1144006672784883740) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 34638307680295) (lf 8781451894593591590920) (lf 34638307680295) (lf 34638307680295)) (node (lf 7852597349) (lf 103365233541158) (lf 7852597349) (lf 7852597349)) (lf 3162411)) (node (node (lf 1677910035) (lf 9297933719155262193694) (lf 1677910035) (lf 1677910035)) (node (lf 106115691372703) (lf 882808890453426188) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040943787) (lf 130853695766576) (lf 16040943787) (lf 16040943787)) (lf 3342703)) (node (node (lf 1026915284114751620) (lf 136351656640566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027366541) (lf 96766955749396) (lf 14027366541) (lf 14027366541)) (lf 1085498367919587536) (lf 16107724912)) (node (node (lf 59926403915789) (lf 9298239982621621616704) (lf 59926403915789) (lf 59926403915789)) (node (lf 2040021) (lf 127554087092280) (lf 2040021) (lf 2040021)) (lf 139105067180221) (lf 9150341748868272947224)))) (node (node (node (node (lf 1204363) (lf 7600923333064909127704) (lf 1204363) (lf 1204363)) (node (lf 130304812884109) (lf 6567671468958578475016) (lf 130304812884109) (lf 130304812884109)) (node (lf 137453719077018) (lf 8560036937906308562980) (lf 137453719077018) (lf 137453719077018)) (lf 3162371)) (node (node (lf 3020136461) (lf 1144014369366392860) (lf 3020136461) (lf 3020136461)) (node (lf 8120705081) (lf 7231790286609372577804) (lf 8120705081) (lf 8120705081)) (node (lf 7449944167) (lf 103365501976618) (lf 7449944167) (lf 7449944167)) (lf 3227973)) (node (node (lf 1302683) (lf 9150512888952648220702) (lf 1302683) (lf 1302683)) (node (lf 106115624206496) (lf 846773496498749454) (lf 106115624206496) (lf 106115624206496)) (node (lf 139104396091565) (lf 1098992666072973368) (lf 139104396091565) (lf 139104396091565)) (lf 3383707)) (node (node (lf 31338833174537) (lf 123159530176596) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644899552838074382) (lf 9003056024455457079316) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139104664576213) (lf 1135014321366990912))) (node (node (node (lf 9463472261) (lf 9298113859841822457880) (lf 9463472261) (lf 9463472261)) (node (lf 132503030833321) (lf 765699906710355976) (lf 132503030833321) (lf 132503030833321)) (node (lf 778271) (lf 96768029491236) (lf 778271) (lf 778271)) (lf 3522833)) (node (node (lf 3288457225) (lf 1008919572671741980) (lf 3288457225) (lf 3288457225)) (node (lf 16845873323) (lf 6567779557548658819084) (lf 16845873323) (lf 16845873323)) (node (lf 108807751488355205487591464) (lf 7231925414389403238448) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359063)) (node (node (lf 855771900802187406) (lf 139649252048936) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8412670170696942895236) (lf 87970862792724) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1144046262788374758) (lf 13960183888) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 1335324)) (node (node (lf 97318121824393) (lf 8265006136212335362102) (lf 97318121824393) (lf 97318121824393)) (node (lf 7583965257) (lf 792724804620124198) (lf 7583965257) (lf 7583965257)) (lf 66528306077753) (lf 756688302966538264))) (node (node (node (lf 9597689991) (lf 1116979577059786780) (lf 9597689991) (lf 9597689991)) (node (lf 3422855189) (lf 6567806576947399835656) (lf 3422855189) (lf 3422855189)) (node (lf 1876131) (lf 1098981674178215972) (lf 1876131) (lf 1876131)) (lf 3522847)) (node (node (lf 1946361877) (lf 1144046255204073500) (lf 1946361877) (lf 1946361877)) (node (lf 16980091053) (lf 846773496364531724) (lf 16980091053) (lf 16980091053)) (node (lf 9150666052579047833768) (lf 1098981674983522352) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211625)) (node (node (lf 1368227) (lf 109962706092076) (lf 1368227) (lf 1368227)) (node (lf 14027399305) (lf 7231889370199221420052) (lf 14027399305) (lf 14027399305)) (node (lf 13577312605488242360368) (lf 134155988795496) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 819747502097350696)) (node (node (lf 15772000427) (lf 9371846814931498893376) (lf 15772000427) (lf 15772000427)) (node (lf 12544308438262509879316) (lf 96767761121328) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17114816747) (lf 7379409281792660979736))) (node (node (node (lf 900812294652502150) (lf 1144008871808172060) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12752183474) (lf 9127264264) (lf 12752183474) (lf 12752183474)) (node (lf 7315693637) (lf 1044938478783889446) (lf 7315693637) (lf 7315693637)) (lf 3178801)) (node (node (lf 1253401) (lf 116558836432926) (lf 1253401) (lf 1253401)) (node (lf 17114325175) (lf 12617613324) (lf 17114325175) (lf 17114325175)) (node (lf 1941613) (lf 11945836594) (lf 1941613) (lf 1941613)) (lf 3252619)) (node (node (lf 88859811120682653817520134) (lf 113262583201856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906611397) (lf 9002812830075578630164) (lf 15906611397) (lf 15906611397)) (lf 1085497268139327664) (lf 16644595832)) (node (node (lf 130304007577771) (lf 9372081002112122585152) (lf 130304007577771) (lf 130304007577771)) (node (lf 1843353) (lf 107764757299268) (lf 1843353) (lf 1843353)) (lf 1139548161054703836) (lf 105563317338136))))) (node (node (node (node (node (lf 90117) (lf 131951596797976) (lf 90117) (lf 90117)) (node (lf 130304812884139) (lf 9298167936022699835476) (lf 130304812884139) (lf 130304812884139)) (node (lf 1007709) (lf 1062957274937262148) (lf 1007709) (lf 1007709)) (lf 1139544861982818492)) (node (node (lf 2885804043) (lf 14227767324) (lf 2885804043) (lf 2885804043)) (node (lf 3825655849) (lf 107761266884616) (lf 3825655849) (lf 3825655849)) (node (lf 15906709733) (lf 6567833617236861780010) (lf 15906709733) (lf 15906709733)) (lf 3277113)) (node (node (lf 1261038683667202056) (lf 7084369466302363254814) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 175926223028280) (lf 134149814779916) (lf 175926223028280) (lf 175926223028280)) (node (lf 13429788193594314358828) (lf 8781713126461723738162) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3473785)) (node (node (lf 1035920284480454790) (lf 138551351017536) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 990906280788394124) (lf 9932570644) (lf 990906280788394124) (lf 990906280788394124)) (lf 137455330025650) (lf 17047249022))) (node (node (node (lf 7158066364012550996100) (lf 9371810764144247308312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 846754804398145544) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8389369941) (lf 765702100364902436) (lf 8389369941) (lf 8389369941)) (lf 3547567)) (node (node (lf 5301854223) (lf 1080969471201902620) (lf 5301854223) (lf 5301854223)) (node (lf 66524816023577) (lf 747685508469276684) (lf 66524816023577) (lf 66524816023577)) (node (lf 16040927463) (lf 1062952877561839658) (lf 16040927463) (lf 16040927463)) (lf 3457353)) (node (node (lf 1279072873654468628) (lf 9371954882630858309662) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1613893) (lf 1062952875682791438) (lf 1613893) (lf 1613893)) (node (lf 16980484269) (lf 1071986461069115448) (lf 16980484269) (lf 16980484269)) (lf 3539327)) (node (node (lf 57727649128485) (lf 131956428636256) (lf 57727649128485) (lf 57727649128485)) (node (lf 130855844044942) (lf 130851816718356) (lf 130855844044942) (lf 130855844044942)) (lf 1135043461982863572) (lf 1135017070347386952))) (node (node (node (lf 11074117765) (lf 9372062965723380514840) (lf 11074117765) (lf 11074117765)) (node (lf 131954281685164) (lf 1098966279136378888) (lf 131954281685164) (lf 131954281685164)) (node (lf 193520556818512) (lf 97867541135396) (lf 193520556818512) (lf 193520556818512)) (lf 3522841)) (node (node (lf 5436219405) (lf 1008922871206674460) (lf 5436219405) (lf 5436219405)) (node (lf 16845889707) (lf 91268860657676) (lf 16845889707) (lf 16845889707)) (node (lf 132506789388489) (lf 97868346441776) (lf 132506789388489) (lf 132506789388489)) (lf 3440993)) (node (node (lf 123708011454617) (lf 8265006128515753967656) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729796874309) (lf 1098966279941685268) (lf 57729796874309) (lf 57729796874309)) (node (lf 1974385) (lf 16376103028) (lf 1974385) (lf 1974385)) (lf 109964249595932)) (node (node (lf 128104447385737) (lf 9371900852629469298742) (lf 128104447385737) (lf 128104447385737)) (node (lf 132505178595529) (lf 1098969579281874982) (lf 132505178595529) (lf 132505178595529)) (lf 16712106216) (lf 900803493189877784))) (node (node (node (lf 2751668233) (lf 900812289282998300) (lf 2751668233) (lf 2751668233)) (node (lf 7852204053) (lf 7231916385199915925512) (lf 7852204053) (lf 7852204053)) (node (lf 1925315) (lf 9003074047650059616292) (lf 1925315) (lf 1925315)) (lf 3309861)) (node (node (lf 117108257235091) (lf 7084306415907579953182) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823350956087) (lf 7231925394598193938444) (lf 69823350956087) (lf 69823350956087)) (node (lf 7449960491) (lf 8707746005082144538672) (lf 7449960491) (lf 7449960491)) (lf 3195245)) (node (node (lf 88255274378863047984037892) (lf 136350985551916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1925323) (lf 792714902036152340) (lf 1925323) (lf 1925323)) (lf 132507192074449) (lf 12886237248)) (node (node (lf 59926672416811) (lf 9371873836529263165504) (lf 59926672416811) (lf 59926672416811)) (node (lf 778263) (lf 97867272749106) (lf 778263) (lf 778263)) (lf 14020088513050675347548) (lf 9150296712871999160344)))) (node (node (node (node (lf 1138821) (lf 7084369463003828371480) (lf 1138821) (lf 1138821)) (node (lf 130304007577765) (lf 9372081013107238862932) (lf 130304007577765) (lf 130304007577765)) (node (lf 614427) (lf 1099005863165591656) (lf 614427) (lf 614427)) (lf 14093884496544365527102)) (node (node (lf 13624254603) (lf 16912449564) (lf 13624254603) (lf 13624254603)) (node (lf 35737953558553) (lf 134149546344456) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443613413) (lf 8707655929791062081578) (lf 16443613413) (lf 16443613413)) (lf 3408193)) (node (node (lf 10805780617) (lf 7822284265248361283614) (lf 10805780617) (lf 10805780617)) (node (lf 106115691421873) (lf 792721504877281294) (lf 106115691421873) (lf 106115691421873)) (node (lf 16980484331) (lf 134152364916786) (lf 16980484331) (lf 16980484331)) (lf 3219847)) (node (node (lf 26940786663461) (lf 136352864600136) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062970472298741900) (lf 12617678868) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 7852679253) (lf 1080971125167358006))) (node (node (node (lf 2483101701) (lf 9150485864056349065240) (lf 2483101701) (lf 2483101701)) (node (lf 4362477613) (lf 846758102933078024) (lf 4362477613) (lf 4362477613)) (node (lf 16980386013) (lf 93469494558756) (lf 16980386013) (lf 16980386013)) (lf 3178765)) (node (node (lf 927828394254614662) (lf 927851479636181020) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12819341483) (lf 103364831576076) (lf 12819341483) (lf 12819341483)) (node (lf 66528037642313) (lf 8707908131370195288106) (lf 66528037642313) (lf 66528037642313)) (lf 3457359)) (node (node (lf 10551960965571011592206) (lf 105564391079976) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11953940565910645915652) (lf 129751902421006) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 69826438291535) (lf 12752224318) (lf 69826438291535) (lf 69826438291535)) (lf 878307490654584856)) (node (node (lf 31339370061833) (lf 136355548954736) (lf 31339370061833) (lf 31339370061833)) (node (lf 62127843434569) (lf 792723705108496420) (lf 62127843434569) (lf 62127843434569)) (lf 8121147507) (lf 1144030866671910996))) (node (node (node (lf 13221798021) (lf 819741997224149020) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 738665109437841416) (lf 12282388627) (lf 12282388627)) (node (lf 876645) (lf 1062939679261130788) (lf 876645) (lf 876645)) (lf 3473693)) (node (node (lf 1225023082331209736) (lf 1144030862041055260) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1126004373065187498) (lf 846770197829599244) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 136905372803241) (lf 1071953475719856176) (lf 136905372803241) (lf 136905372803241)) (lf 3539297)) (node (node (lf 123158188531870) (lf 9150593959243499175976) (lf 123158188531870) (lf 123158188531870)) (node (lf 12101424440460528091144) (lf 738671706507608084) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 62129856913489) (lf 130855037943876) (lf 62129856913489) (lf 62129856913489)) (lf 131954482479132)) (node (node (lf 1044931881915957384) (lf 9298276005921082507318) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 132506252353737) (lf 103365502828586) (lf 132506252353737) (lf 132506252353737)) (lf 8389615723) (lf 1080947480969052184))) (node (node (node (lf 79791760605869319544422404) (lf 1080956277062172700) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1499191) (lf 7231925392399170682888) (lf 1499191) (lf 1499191)) (node (lf 8929278100447367282850) (lf 792724797640802342) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227943)) (node (node (lf 116558434312338) (lf 7379472335485979164702) (lf 116558434312338) (lf 116558434312338)) (node (lf 12953575607) (lf 1062926485121597452) (lf 12953575607) (lf 12953575607)) (node (lf 15906726059) (lf 127555160834096) (lf 15906726059) (lf 15906726059)) (lf 3162479)) (node (node (lf 1026915284316102818) (lf 116560447045686) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15906463941) (lf 8707655917696434176020) (lf 15906463941) (lf 15906463941)) (lf 132507057856689) (lf 14228676692)) (node (node (lf 26941055082509) (lf 8855446067257749012544) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104422855913029654) (lf 1098976176351641650) (lf 12618104422855913029654) (lf 12618104422855913029654)) (lf 1711436585663037532) (lf 7084306412609045069848)))) (node (node (node (node (lf 1138823) (lf 9297978751853001097240) (lf 1138823) (lf 1138823)) (node (lf 103915460010125) (lf 1540191) (lf 103915460010125) (lf 103915460010125)) (node (lf 2056395) (lf 6494001601647080685604) (lf 2056395) (lf 2056395)) (lf 17114808510)) (node (node (lf 1155085) (lf 1008906378532012060) (lf 1155085) (lf 1155085)) (node (lf 66524279136281) (lf 6493920523659648335884) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443547813) (lf 8560090984400371990570) (lf 16443547813) (lf 16443547813)) (lf 3547567)) (node (node (lf 1946378251) (lf 7822320294045380313118) (lf 1946378251) (lf 1946378251)) (node (lf 106115624304816) (lf 91268994875406) (lf 106115624304816) (lf 106115624304816)) (node (lf 16175177957) (lf 1540152) (lf 16175177957) (lf 16175177957)) (lf 3506557)) (node (node (lf 31339370061863) (lf 123159127523406) (lf 31339370061863) (lf 31339370061863)) (node (lf 100948774286038799349235726) (lf 114359142055956) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8389566549) (lf 954870336271843392))) (node (node (node (lf 2483200005) (lf 8265096191712208519192) (lf 2483200005) (lf 2483200005)) (node (lf 7583834161) (lf 81372987424776) (lf 7583834161) (lf 7583834161)) (node (lf 794719) (lf 8560081973902582349860) (lf 794719) (lf 794719)) (lf 3375377)) (node (node (lf 1006739465) (lf 1135017065582231580) (lf 1006739465) (lf 1006739465)) (node (lf 12685041819) (lf 10738565132) (lf 12685041819) (lf 12685041819)) (node (lf 108807751488355205487820840) (lf 130853293113386) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3424597)) (node (node (lf 88521357615247) (lf 131952670539816) (lf 88521357615247) (lf 88521357615247)) (node (lf 15369674949) (lf 765699907515662356) (lf 15369674949) (lf 15369674949)) (node (lf 132507192058063) (lf 13154877508) (lf 132507192058063) (lf 132507192058063)) (lf 1135014318682636312)) (node (node (lf 97318121824421) (lf 139654620758136) (lf 97318121824421) (lf 97318121824421)) (node (lf 7583965263) (lf 1098968479770247204) (lf 7583965263) (lf 7583965263)) (lf 7986896951) (lf 1135039060579942512))) (node (node (node (lf 2617368583) (lf 954849988058529820) (lf 2617368583) (lf 2617368583)) (node (lf 3825623077) (lf 747672308692598792) (lf 3825623077) (lf 3825623077)) (node (lf 1925349) (lf 936852087592583204) (lf 1925349) (lf 1925349)) (lf 3440927)) (node (node (lf 97866870849683) (lf 1144037459110920220) (lf 97866870849683) (lf 97866870849683)) (node (lf 1126004372394033306) (lf 93467883945996) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 9150666052579048063144) (lf 936852088397889584) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309923)) (node (node (lf 319523) (lf 9298275998224501112872) (lf 319523) (lf 319523)) (node (lf 114912455598217) (lf 6494019607249497178132) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722695729) (lf 134154378182736) (lf 62129722695729) (lf 62129722695729)) (lf 900827138461597726)) (node (node (lf 10994736873683535806474) (lf 8855337980866691924032) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 64327135043605) (lf 1098971778305130538) (lf 64327135043605) (lf 64327135043605)) (lf 16980599019) (lf 86871619387416))) (node (node (node (lf 900803497552822404) (lf 11543085084) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 30239992635415) (lf 1044909887320424456) (lf 30239992635415) (lf 30239992635415)) (node (lf 7047258181) (lf 1044926379994841126) (lf 7047258181) (lf 7047258181)) (lf 3195179)) (node (node (lf 2080579607) (lf 9371720695450234617886) (lf 2080579607) (lf 2080579607)) (node (lf 140200686117047) (lf 936852085981970444) (lf 140200686117047) (lf 140200686117047)) (node (lf 16846250155) (lf 134152230699056) (lf 16846250155) (lf 16846250155)) (lf 3375473)) (node (node (lf 10846928731713944436742) (lf 138550679928886) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15906611409) (lf 801722101290909716) (lf 15906611409) (lf 15906611409)) (lf 1085498367919587504) (lf 16643981347)) (node (node (lf 97318390292645) (lf 9372026958916594040896) (lf 97318390292645) (lf 97318390292645)) (node (lf 1745049) (lf 129753110380600) (lf 1745049) (lf 1745049)) (lf 139104664527037) (lf 94568200896536)))) (node (node (node (node (lf 1335435) (lf 7822284261949826400280) (lf 1335435) (lf 1335435)) (node (lf 6936768500368374268044) (lf 630578718380752904) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1810525) (lf 9002758795676143108132) (lf 1810525) (lf 1810525)) (lf 3195139)) (node (node (lf 9887652997285959254020) (lf 900825483422728220) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3825541145) (lf 8559955859918876213260) (lf 3825541145) (lf 3825541145)) (node (lf 7047274535) (lf 1062942977796014122) (lf 7047274535) (lf 7047274535)) (lf 3293509)) (node (node (lf 1269907) (lf 8855392005370522796062) (lf 1269907) (lf 1269907)) (node (lf 106115489988768) (lf 96766553096206) (lf 106115489988768) (lf 106115489988768)) (node (lf 16175177901) (lf 13959299128) (lf 16175177901) (lf 16175177901)) (lf 3408255)) (node (node (lf 57728185999399) (lf 131955623329876) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405666967695) (lf 127553281785876) (lf 131405666967695) (lf 131405666967695)) (lf 139104933028053) (lf 1144019869408149568))) (node (node (node (lf 10000343173) (lf 9371900836136794882072) (lf 10000343173) (lf 10000343173)) (node (lf 132504104607917) (lf 792721504474628104) (lf 132504104607917) (lf 132504104607917)) (node (lf 1843297) (lf 801730897383931940) (lf 1843297) (lf 1843297)) (lf 3375385)) (node (node (lf 5435940873) (lf 1080977167783411740) (lf 5435940873) (lf 5435940873)) (node (lf 12819259563) (lf 738667308461096972) (lf 12819259563) (lf 12819259563)) (node (lf 108807751488355205353373736) (lf 8560090987698906873904) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3424599)) (node (node (lf 104464276209806) (lf 7084369471799921393704) (lf 104464276209806) (lf 104464276209806)) (node (lf 5302198343) (lf 103364831641620) (lf 5302198343) (lf 5302198343)) (node (lf 1080995317913796814) (lf 15570796648) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1597468)) (node (node (lf 128104984289447) (lf 9150449851752004452406) (lf 128104984289447) (lf 128104984289447)) (node (lf 7584096337) (lf 801732003874881574) (lf 7584096337) (lf 7584096337)) (lf 1693419988264583272) (lf 774702701744455704))) (node (node (node (lf 11208302727) (lf 1144001175226662940) (lf 11208302727) (lf 11208302727)) (node (lf 7852154917) (lf 765686707202113544) (lf 7852154917) (lf 7852154917)) (node (lf 1925351) (lf 12617809956) (lf 1925351) (lf 1925351)) (lf 3178789)) (node (node (lf 46731190542357) (lf 1135043453861691420) (lf 46731190542357) (lf 46731190542357)) (node (lf 139101174472877) (lf 7231916387398939181068) (lf 139101174472877) (lf 139101174472877)) (node (lf 9150666052578913616040) (lf 12617908272) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3228009)) (node (node (lf 1400995) (lf 113261241024556) (lf 1400995) (lf 1400995)) (node (lf 128107132035209) (lf 8560054943508725055508) (lf 128107132035209) (lf 128107132035209)) (node (lf 13577312604388730732592) (lf 130857722298476) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 1080956277062393896)) (node (node (lf 1053936882281627786) (lf 8265069192104676802624) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16443416725) (lf 1044931881311469616) (lf 16443416725) (lf 16443416725)) (lf 2089211) (lf 7600770210677578252312))) (node (node (node (lf 900812294652502148) (lf 12214255644) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12282380454) (lf 882808890184990728) (lf 12282380454) (lf 12282380454)) (node (lf 7315693605) (lf 12617826342) (lf 7315693605) (lf 7315693605)) (lf 3211569)) (node (node (lf 31337759285257) (lf 123155906297886) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114325151) (lf 107761535320076) (lf 17114325151) (lf 17114325151)) (node (lf 68727060930605) (lf 1098981675117740082) (lf 68727060930605) (lf 68727060930605)) (lf 3375481)) (node (node (lf 127005875314855) (lf 116561118134336) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832672909) (lf 97866467393556) (lf 14832672909) (lf 14832672909)) (lf 1990771) (lf 16912769148)) (node (node (lf 103915460059301) (lf 9150539933640156676168) (lf 103915460059301) (lf 103915460059301)) (node (lf 2040009) (lf 127555966599272) (lf 2040009) (lf 2040009)) (lf 1139548161054703804) (lf 109961363914776))))) (node (node (node (node (node (lf 90119) (lf 136349643374616) (lf 90119) (lf 90119)) (node (lf 130303739125901) (lf 9298239993616737894484) (lf 130303739125901) (lf 130303739125901)) (node (lf 761883) (lf 13154648132) (lf 761883) (lf 761883)) (lf 2089087)) (node (node (lf 9597722763) (lf 15033171996) (lf 9597722763) (lf 9597722763)) (node (lf 3825655833) (lf 114358336749576) (lf 3825655833) (lf 3825655833)) (node (lf 16443580645) (lf 792726996664057898) (lf 16443580645) (lf 16443580645)) (lf 3244351)) (node (node (lf 88520954912905) (lf 7822239229252087496734) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926223028272) (lf 738678309348737038) (lf 175926223028272) (lf 175926223028272)) (node (lf 139104396091627) (lf 9003074055346641010738) (lf 139104396091627) (lf 139104396091627)) (lf 3506553)) (node (node (lf 8486322021408760414342) (lf 139650862661696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1062963874826322060) (lf 936852086518841364) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 2007157) (lf 878307492667850806))) (node (node (node (lf 1089541) (lf 7600959361861928157208) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 720657313366704136) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6241820701) (lf 846770199440212004) (lf 6241820701) (lf 6241820701)) (lf 3178761)) (node (node (lf 113810124955787) (lf 1116998268757737500) (lf 113810124955787) (lf 113810124955787)) (node (lf 66524279021593) (lf 765699906978791436) (lf 66524279021593) (lf 66524279021593)) (node (lf 15638257831) (lf 12617859114) (lf 15638257831) (lf 15638257831)) (lf 3539273)) (node (node (lf 1279072873654468620) (lf 9298275992726942973982) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 11953940565910847266882) (lf 12617629710) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 9298240007368016167084) (lf 1099008059235991608) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 139651063988259)) (node (node (lf 31338833158153) (lf 136354475212896) (lf 31338833158153) (lf 31338833158153)) (node (lf 130855776895118) (lf 134150351650836) (lf 130855776895118) (lf 130855776895118)) (lf 1117027414004498644) (lf 1144024269602144328))) (node (node (node (lf 13221601413) (lf 9372080980121890029592) (lf 13221601413) (lf 13221601413)) (node (lf 131954281685160) (lf 10738532360) (lf 131954281685160) (lf 131954281685160)) (node (lf 15101206689) (lf 103365099323428) (lf 15101206689) (lf 15101206689)) (lf 3375389)) (node (node (lf 5436219401) (lf 1080980466318344220) (lf 5436219401) (lf 5436219401)) (node (lf 12013887643) (lf 6494019602851450667020) (lf 12013887643) (lf 12013887643)) (node (lf 132506789388457) (lf 882802288551723056) (lf 132506789388457) (lf 132506789388457)) (lf 3473761)) (node (node (lf 105563922088088) (lf 8855301938875533361192) (lf 105563922088088) (lf 105563922088088)) (node (lf 44535120437257) (lf 10738630676) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856946281) (lf 130854635290686) (lf 62129856946281) (lf 62129856946281)) (lf 116559171977244)) (node (node (lf 128104984289417) (lf 9150593966940080570422) (lf 128104984289417) (lf 128104984289417)) (node (lf 15101206729) (lf 11141382182) (lf 15101206729) (lf 15101206729)) (lf 2056315) (lf 927825091356753944))) (node (node (node (lf 4899151881) (lf 927833887449874460) (lf 4899151881) (lf 4899151881)) (node (lf 7852040213) (lf 7674638242969750470664) (lf 7852040213) (lf 7852040213)) (node (lf 1925283) (lf 129753378816036) (lf 1925283) (lf 1925283)) (lf 3326245)) (node (node (lf 117108257235077) (lf 8264898036627138740254) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823350956063) (lf 8560090967907697573900) (lf 69823350956063) (lf 69823350956063)) (node (lf 16040960235) (lf 107763951239216) (lf 16040960235) (lf 16040960235)) (lf 3244397)) (node (node (lf 95119098552453) (lf 138550008840236) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663115) (lf 846773496901402644) (lf 1663115) (lf 1663115)) (lf 132507192074417) (lf 13087801408)) (node (node (lf 24741897609229) (lf 9150539929242110165056) (lf 24741897609229) (lf 24741897609229)) (node (lf 974919) (lf 103366039699506) (lf 974919) (lf 974919)) (lf 1711436586065756268) (lf 9297870665461944008728)))) (node (node (node (node (lf 1204357) (lf 7822239225953552613400) (lf 1204357) (lf 1204357)) (node (lf 103915728511117) (lf 9298276037806919712880) (lf 103915728511117) (lf 103915728511117)) (node (lf 1007643) (lf 15570567272) (lf 1007643) (lf 1007643)) (lf 14093884494345342271550)) (node (node (lf 10403045515) (lf 17046683676) (lf 10403045515) (lf 10403045515)) (node (lf 66524816023607) (lf 846754804666581004) (lf 66524816023607) (lf 66524816023607)) (node (lf 15906676933) (lf 9002803834970951778346) (lf 15906676933) (lf 15906676933)) (lf 3440961)) (node (node (lf 87971199090824) (lf 9150449838557864919070) (lf 87971199090824) (lf 87971199090824)) (node (lf 106115691421857) (lf 103364831592462) (lf 106115691421857) (lf 106115691421857)) (node (lf 139104127639725) (lf 127555966140472) (lf 139104127639725) (lf 139104127639725)) (lf 3391869)) (node (node (lf 31338833174565) (lf 138551887888456) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 104463537258516) (lf 1695823) (lf 1695823)) (lf 68727597867093) (lf 1116992774085738550))) (node (node (node (lf 4630585349) (lf 9371846792941266337816) (lf 4630585349) (lf 4630585349)) (node (lf 7583703085) (lf 7674512142180183867400) (lf 7583703085) (lf 7583703085)) (node (lf 1810645) (lf 6567833613938326896676) (lf 1810645) (lf 1810645)) (lf 3195149)) (node (node (lf 113259295359110) (lf 954873077803057180) (lf 113259295359110) (lf 113259295359110)) (node (lf 12819341467) (lf 882793497290637324) (lf 12819341467) (lf 12819341467)) (node (lf 66528037642281) (lf 127554758180906) (lf 66528037642281) (lf 66528037642281)) (lf 3539279)) (node (node (lf 10551960982613777399830) (lf 109962437656616) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 14295834821) (lf 130851414065166) (lf 14295834821) (lf 14295834821)) (node (lf 13503584177088541573222) (lf 936856487249707076) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 900827138058944536)) (node (node (lf 57728186064937) (lf 138554572243056) (lf 57728186064937) (lf 57728186064937)) (node (lf 5436465225) (lf 90170691354660) (lf 5436465225) (lf 5436465225)) (lf 8523817079) (lf 1080987068958376032))) (node (node (node (lf 1105927) (lf 864777994168942620) (lf 1105927) (lf 1105927)) (node (lf 16308953267) (lf 8560027915313891016712) (lf 16308953267) (lf 16308953267)) (node (lf 876647) (lf 1098968476816965668) (lf 876647) (lf 876647)) (lf 3490077)) (node (node (lf 1204243) (lf 1080987063388209180) (lf 1204243) (lf 1204243)) (node (lf 1126004373065187482) (lf 7231889365801174908940) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 132506789159081) (lf 1098975073886732336) (lf 132506789159081) (lf 132506789159081)) (lf 3162467)) (node (node (lf 1008911880453079192) (lf 9298167911833444024360) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12101532530700077023240) (lf 846766899831537684) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 62129856913457) (lf 127557308317776) (lf 62129856913457) (lf 62129856913457)) (lf 139648916504604)) (node (node (lf 1044931881915941000) (lf 9372062982216054931510) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1080987069898670280) (lf 882798996190953514) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 8523833459) (lf 1116976278524887064))) (node (node (node (lf 92919001325703) (lf 1116985074618007580) (lf 92919001325703) (lf 92919001325703)) (node (lf 31339772796967) (lf 8560090965708674318344) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876069) (lf 8560081975002093977638) (lf 1876069) (lf 1876069)) (lf 3309863)) (node (node (lf 116558232961156) (lf 7822194193255813709854) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953575583) (lf 1098955282677432332) (lf 12953575583) (lf 12953575583)) (node (lf 16846282987) (lf 9003074054247129382960) (lf 16846282987) (lf 16846282987)) (lf 3244399)) (node (node (lf 8412490009117514285188) (lf 123157516910646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15906463885) (lf 8781442893991406600212) (lf 15906463885) (lf 15906463885)) (lf 132507057660081) (lf 15033720928)) (node (node (lf 59926672416805) (lf 9150593972437638709312) (lf 59926672416805) (lf 59926672416805)) (node (lf 1843413) (lf 11946688562) (lf 1843413) (lf 1843413)) (lf 139105067245805) (lf 7822176175558769311768)))) (node (node (node (node (lf 1204359) (lf 9371765728147973521432) (lf 1204359) (lf 1204359)) (node (lf 130304812884133) (lf 5460866824533992112136) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663131) (lf 747687701855387684) (lf 1663131) (lf 1663131)) (lf 140204511707326)) (node (node (lf 1946263563) (lf 1116992771199516700) (lf 1946263563) (lf 1946263563)) (node (lf 4362543145) (lf 666609714423037964) (lf 4362543145) (lf 4362543145)) (node (lf 15369543845) (lf 8707664936990316838954) (lf 15369543845) (lf 15369543845)) (lf 3178821)) (node (node (lf 10671579283) (lf 9150485867354883948574) (lf 10671579283) (lf 10671579283)) (node (lf 106115624304800) (lf 846770197963816974) (lf 106115624304800) (lf 106115624304800)) (node (lf 132507057823917) (lf 1062957271447273528) (lf 132507057823917) (lf 132507057823917)) (lf 3539325)) (node (node (lf 26940786663433) (lf 136353267253326) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929465358) (lf 8707908119275567382548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7852564565) (lf 1008913531800387648))) (node (node (node (lf 4630683653) (lf 8855392002071987912728) (lf 4630683653) (lf 4630683653)) (node (lf 11216124835161333661736) (lf 738678308946083848) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 778319) (lf 8707655926492527198244) (lf 778319) (lf 778319)) (lf 3408145)) (node (node (lf 3288457229) (lf 1144024264971190300) (lf 3288457229) (lf 3288457229)) (node (lf 16845873331) (lf 6272631652368769122316) (lf 16845873331) (lf 16845873331)) (node (lf 108807456308923179341512744) (lf 134151828045866) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3490133)) (node (node (lf 105014166282383) (lf 136350717116456) (lf 105014166282383) (lf 105014166282383)) (node (lf 14295801989) (lf 792721505279934484) (lf 14295801989) (lf 14295801989)) (node (lf 140203907735759) (lf 1044949475376562256) (lf 140203907735759) (lf 140203907735759)) (lf 1144021517937393688)) (node (node (lf 92919941079177) (lf 139654889193596) (lf 92919941079177) (lf 92919941079177)) (node (lf 62128917192777) (lf 11007164452) (lf 62128917192777) (lf 62128917192777)) (lf 8523800631) (lf 1144052856904466556))) (node (node (node (lf 2617434119) (lf 1008893184392282140) (lf 2617434119) (lf 2617434119)) (node (lf 3825623061) (lf 8560036922513145774088) (lf 3825623061) (lf 3825623061)) (node (lf 1990885) (lf 1044938478649671716) (lf 1990885) (lf 1990885)) (lf 3473695)) (node (node (lf 1220629) (lf 1117024657037197340) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 6567833600744187363340) (lf 12953559213) (lf 12953559213)) (node (lf 8855486620552901755048) (lf 1044938479454978096) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342691)) (node (node (lf 352291) (lf 100067101294636) (lf 352291) (lf 352291)) (node (lf 128106595131529) (lf 765693304271880212) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722499121) (lf 129757942218856) (lf 62129722499121) (lf 62129722499121)) (lf 954870333990141982)) (node (node (lf 10994736873683535806474) (lf 9150485886046581620800) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12544308438262509879364) (lf 11409817642) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2072827) (lf 6715326495137909162008))) (node (node (node (lf 900812293645844612) (lf 1080958476085461020) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 34638307581975) (lf 1062924286098341896) (lf 34638307581975) (lf 34638307581975)) (node (lf 7047258149) (lf 1062940778772758566) (lf 7047258149) (lf 7047258149)) (lf 3244331)) (node (node (lf 3691192343) (lf 100066161770526) (lf 3691192343) (lf 3691192343)) (node (lf 140200686117023) (lf 1062952875548573708) (lf 140200686117023) (lf 140200686117023)) (node (lf 15772246187) (lf 1062947375842525234) (lf 15772246187) (lf 15772246187)) (lf 3457393)) (node (node (lf 10847144912192706764834) (lf 139650191573046) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 14832771213) (lf 846774596413046804) (lf 14832771213) (lf 14832771213)) (lf 1085498367919390896) (lf 16644333688)) (node (node (lf 103915728511147) (lf 9298276011418640646208) (lf 103915728511147) (lf 103915728511147)) (node (lf 1843401) (lf 134151156957240) (lf 1843401) (lf 1843401)) (lf 139104664395965) (lf 8264916047727113371672)))) (node (node (node (node (lf 1597579) (lf 8265006119719660945432) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486564) (lf 846753704886501384) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510321749) (lf 91270471270436) (lf 6510321749) (lf 6510321749)) (lf 3252619)) (node (node (lf 11610988677) (lf 927847081589604380) (lf 11610988677) (lf 11610988677)) (node (lf 8120639529) (lf 8707529812508821061644) (lf 8120639529) (lf 8120639529)) (node (lf 7449927719) (lf 11408965674) (lf 7449927719) (lf 7449927719)) (lf 3342661)) (node (node (lf 1269899) (lf 9150539910550412492830) (lf 1269899) (lf 1269899)) (node (lf 565315) (lf 8707664921597154050062) (lf 565315) (lf 565315)) (node (lf 16980484325) (lf 1062977062656868408) (lf 16980484325) (lf 16980484325)) (lf 3441023)) (node (node (lf 57727112241161) (lf 136353669906516) (lf 57727112241161) (lf 57727112241161)) (node (lf 130855844045002) (lf 8781713109969049321492) (lf 130855844045002) (lf 130855844045002)) (lf 139104664461525) (lf 1144021520621748288))) (node (node (node (lf 11074084997) (lf 9298167903037351002136) (lf 11074084997) (lf 11074084997)) (node (lf 132504104607913) (lf 87970057486344) (lf 132504104607913) (lf 132504104607913)) (node (lf 1585320401457348688) (lf 846774597486788644) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408153)) (node (node (lf 5436219407) (lf 1117005965339246620) (lf 5436219407) (lf 5436219407)) (node (lf 12819259547) (lf 846766899294666764) (lf 12819259547) (lf 12819259547)) (node (lf 132506789404873) (lf 8707664940288851722288) (lf 132506789404873) (lf 132506789404873)) (lf 3318163)) (node (node (lf 106113677910169) (lf 8264961092519480180776) (lf 106113677910169) (lf 106113677910169)) (node (lf 6912860231) (lf 1044923084413141012) (lf 6912860231) (lf 6912860231)) (node (lf 1144046262788374734) (lf 1099008064067895404) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 100066497314844)) (node (node (lf 128104447402121) (lf 9298023804341949300790) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027448521) (lf 91270202982438) (lf 14027448521) (lf 14027448521)) (lf 1693419988264583224) (lf 10200776728))) (node (node (node (lf 11208351879) (lf 11274616860) (lf 11208351879) (lf 11208351879)) (node (lf 7852154901) (lf 846770197561163784) (lf 7852154901) (lf 7852154901)) (node (lf 1990887) (lf 104464611000356) (lf 1990887) (lf 1990887)) (lf 3195173)) (node (node (lf 46730922074117) (lf 1144050653250650140) (lf 46730922074117) (lf 46730922074117)) (node (lf 138551351550124) (lf 8707655913298387664908) (lf 138551351550124) (lf 138551351550124)) (node (lf 7449976939) (lf 104465416306736) (lf 7449976939) (lf 7449976939)) (lf 3309929)) (node (node (lf 1466531) (lf 116559775957036) (lf 1466531) (lf 1466531)) (node (lf 1044949476249731208) (lf 8707628896098669903892) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507192107241) (lf 134156257230956) (lf 132507192107241) (lf 132507192107241)) (lf 13087637548)) (node (node (lf 1417261) (lf 8855365002464456196160) (lf 1417261) (lf 1417261)) (node (lf 134705007206549) (lf 1062946279820984368) (lf 134705007206549) (lf 134705007206549)) (lf 2056435) (lf 7822131139562495524888))) (node (node (node (lf 1138699) (lf 12885426204) (lf 1138699) (lf 1138699)) (node (lf 12752183462) (lf 936852085713534984) (lf 12752183462) (lf 12752183462)) (node (lf 7852564549) (lf 114360350015526) (lf 7852564549) (lf 7852564549)) (lf 3244337)) (node (node (lf 1261021641035644936) (lf 131951999451166) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 140200551833759) (lf 127552744914956) (lf 140200551833759) (lf 140200551833759)) (node (lf 68726792429613) (lf 12617924658) (lf 68726792429613) (lf 68726792429613)) (lf 3408249)) (node (node (lf 127005875298439) (lf 123158187999296) (lf 127005875298439) (lf 127005875298439)) (node (lf 15906414733) (lf 103364025581588) (lf 15906414733) (lf 15906414733)) (lf 16846332147) (lf 16913031292)) (node (node (lf 95119232770189) (lf 9298113886230101524552) (lf 95119232770189) (lf 95119232770189)) (node (lf 1646745) (lf 129754989854828) (lf 1646745) (lf 1646745)) (lf 1139548161054572732) (lf 113259898847256))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 138548666662936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511141) (lf 9298276022413756923988) (lf 103915728511141) (lf 103915728511141)) (node (lf 680011) (lf 13959954512) (lf 680011) (lf 680011)) (lf 14093884496544902529118)) (node (node (lf 10403029131) (lf 16107044892) (lf 10403029131) (lf 10403029131)) (node (lf 8120639543) (lf 127552476479496) (lf 8120639543) (lf 8120639543)) (node (lf 15638241477) (lf 846773498377797674) (lf 15638241477) (lf 15638241477)) (lf 3350935)) (node (node (lf 10805780629) (lf 9297978755151535980574) (lf 10805780629) (lf 10805780629)) (node (lf 1441187619047669808) (lf 747685508603494414) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16175177963) (lf 129754318340146) (lf 16175177963) (lf 16175177963)) (lf 3539321)) (node (node (lf 1035927981061849222) (lf 116561655005256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062970472298791052) (lf 1062952876085444628) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 68727597867123) (lf 900827140072210486))) (node (node (node (lf 872488965) (lf 7822320290746845429784) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 6272559592575707807752) (lf 1450033) (lf 1450033)) (node (lf 8389369885) (lf 8707628904894762926116) (lf 8389369885) (lf 8389369885)) (lf 3293449)) (node (node (lf 113810124955783) (lf 1135012667535654940) (lf 113810124955783) (lf 113810124955783)) (node (lf 94300641436780481776779288) (lf 792721504743063564) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 16040911015) (lf 8707746001783609655338) (lf 16040911015) (lf 16040911015)) (lf 3359055)) (node (node (lf 1279072873654419468) (lf 94569274638376) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 11953940559313576148996) (lf 114358739402766) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1957999) (lf 15838576696) (lf 1957999) (lf 1957999)) (lf 13087473688)) (node (node (lf 57728185999397) (lf 138553498501216) (lf 57728185999397) (lf 57728185999397)) (node (lf 1712209) (lf 747687708834709540) (lf 1712209) (lf 1712209)) (lf 1135041812513980628) (lf 1008922877850550356))) (node (node (node (lf 11074183301) (lf 756691601501437980) (lf 11074183301) (lf 11074183301)) (node (lf 1080969475564863656) (lf 6125057697579801018376) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123709823778976) (lf 855774093315080228) (lf 123709823778976) (lf 123709823778976)) (lf 3391773)) (node (node (lf 1225023082331226124) (lf 1117009263874179100) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 16845791403) (lf 6567806579146423091212) (lf 16845791403) (lf 16845791403)) (node (lf 136904835899561) (lf 1044931877552980016) (lf 136904835899561) (lf 136904835899561)) (lf 3490145)) (node (node (lf 123156108132504) (lf 9150449844055423057960) (lf 123156108132504) (lf 123156108132504)) (node (lf 57729259970569) (lf 6493992585651732906004) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856946257) (lf 127556503011396) (lf 62129856946257) (lf 62129856946257)) (lf 116561319460892)) (node (node (lf 792726454291169416) (lf 9298167919530025418806) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16174948553) (lf 792727003643379754) (lf 16174948553) (lf 16174948553)) (lf 8523849851) (lf 954846689523630104))) (node (node (node (lf 4899282953) (lf 954855485616750620) (lf 4899282953) (lf 4899282953)) (node (lf 1387172460663029780) (lf 8560081958509419560968) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1990851) (lf 130852890460196) (lf 1990851) (lf 1990851)) (lf 3162407)) (node (node (lf 83572884127876) (lf 94568603549726) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823216672799) (lf 8707664920497642422284) (lf 69823216672799) (lf 69823216672799)) (node (lf 16846266603) (lf 8560226095687728234544) (lf 16846266603) (lf 16846266603)) (lf 3309933)) (node (node (lf 125905692598437) (lf 139649520484396) (lf 125905692598437) (lf 125905692598437)) (node (lf 15906513099) (lf 7231916391796985692180) (lf 15906513099) (lf 15906513099)) (lf 132507191877809) (lf 13423370312)) (node (node (lf 59926403964965) (lf 9298113881832055013440) (lf 59926403964965) (lf 59926403964965)) (node (lf 581655) (lf 1044932980823097394) (lf 581655) (lf 581655)) (lf 1711436586065756252) (lf 92369177608216)))) (node (node (node (node (lf 1335429) (lf 8264961083723387158552) (lf 1335429) (lf 1335429)) (node (lf 130304812916909) (lf 9372081032898448162936) (lf 130304812916909) (lf 130304812916909)) (node (lf 1810635) (lf 15839002732) (lf 1810635) (lf 1810635)) (lf 115457101795695841518534718)) (node (node (lf 11476787339) (lf 864791188308672540) (lf 11476787339) (lf 11476787339)) (node (lf 31339772715033) (lf 720657313635139596) (lf 31339772715033) (lf 31339772715033)) (node (lf 15906676901) (lf 96768432144426) (lf 15906676901) (lf 15906676901)) (lf 3506497)) (node (node (lf 1269787) (lf 9298023791147809767454) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 10738581518) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906726061) (lf 129754989428792) (lf 15906726061) (lf 15906726061)) (lf 3416479)) (node (node (lf 22542605918217) (lf 139651399532616) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028331806735) (lf 8707745989688981749780) (lf 61028331806735) (lf 61028331806735)) (lf 8389599349) (lf 1135007172595253302))) (node (node (node (lf 2483134469) (lf 8855364980474223640600) (lf 2483134469) (lf 2483134469)) (node (lf 4362477609) (lf 8707529810309797806088) (lf 4362477609) (lf 4362477609)) (node (lf 16980353237) (lf 792723698129174564) (lf 16980353237) (lf 16980353237)) (lf 3244301)) (node (node (lf 113260302033034) (lf 1080973869248479260) (lf 113260302033034) (lf 113260302033034)) (node (lf 16845889725) (lf 1044923083876270092) (lf 16845889725) (lf 16845889725)) (node (lf 62129453998121) (lf 9003074050948594499626) (lf 62129453998121) (lf 62129453998121)) (lf 3375445)) (node (node (lf 10551960982613777399822) (lf 116559507521576) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15369576645) (lf 738678309751390228) (lf 15369576645) (lf 15369576645)) (node (lf 13503521126143666995278) (lf 1044942878306795588) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 954870333587488792)) (node (node (lf 57727649128457) (lf 139654083887216) (lf 57727649128457) (lf 57727649128457)) (node (lf 62128917192783) (lf 103365100175396) (lf 62128917192783) (lf 62128917192783)) (lf 8121147495) (lf 1135030264486920288))) (node (node (node (lf 1006706695) (lf 900806791724777500) (lf 1006706695) (lf 1006706695)) (node (lf 16308920467) (lf 90169080578056) (lf 16308920467) (lf 16308920467)) (node (lf 106994141370981130044981282) (lf 11006312484) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522845)) (node (node (lf 3422724115) (lf 1117015860944044060) (lf 3422724115) (lf 3422724115)) (node (lf 1126004373065121946) (lf 8707628891700623392780) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 136904835670185) (lf 11811618864) (lf 136904835670185) (lf 136904835670185)) (lf 3195235)) (node (node (lf 123158188531864) (lf 9371954888128416448552) (lf 123158188531864) (lf 123158188531864)) (node (lf 12101532530700077006856) (lf 9002749779680795328532) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 62129856716849) (lf 129756331606096) (lf 62129856716849) (lf 62129856716849)) (lf 139651063988252)) (node (node (lf 1342096881098178570) (lf 7600959383852160712768) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 696403) (lf 1044928582776586282) (lf 696403) (lf 696403)) (lf 17114833147) (lf 1134990677302804504))) (node (node (node (lf 110512261243017) (lf 1134999473395925020) (lf 110512261243017) (lf 110512261243017)) (node (lf 34638441930791) (lf 8707664918298619166728) (lf 34638441930791) (lf 34638441930791)) (node (lf 7315726437) (lf 96768163708966) (lf 7315726437) (lf 7315726437)) (lf 3326247)) (node (node (lf 116558434312324) (lf 9150359766565317345310) (lf 116558434312324) (lf 116558434312324)) (node (lf 17114341567) (lf 9395699724) (lf 17114341567) (lf 17114341567)) (node (lf 16040943819) (lf 129754184122416) (lf 16040943819) (lf 16040943819)) (lf 3285391)) (node (node (lf 1026913085091496068) (lf 131953610063926) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15906513093) (lf 9002803822876323872788) (lf 15906513093) (lf 15906513093)) (lf 132506789224625) (lf 15033983072)) (node (node (lf 59926672416781) (lf 9150666030031676768320) (lf 59926672416781) (lf 59926672416781)) (node (lf 1745097) (lf 12617777208) (lf 1745097) (lf 1745097)) (lf 139105067245757) (lf 8264898033328603856920)))) (node (node (node (node (lf 1597575) (lf 7379562404179991855128) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 720652915320127496) (lf 130303739076749) (lf 130303739076749)) (node (lf 2056347) (lf 846768000416923684) (lf 2056347) (lf 2056347)) (lf 17114710206)) (node (node (lf 1946263557) (lf 1135007169977434140) (lf 1946263557) (lf 1946263557)) (node (lf 4362543129) (lf 846758103201513484) (lf 4362543129) (lf 4362543129)) (node (lf 1892455) (lf 97867943788586) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 10671579275) (lf 7822347315643144585246) (lf 10671579275) (lf 10671579275)) (node (lf 869299194305052832) (lf 93468018163726) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16980517101) (lf 13153894456) (lf 16980517101) (lf 16980517101)) (lf 3359103)) (node (node (lf 57727649128487) (lf 138552290541646) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644900102929432590) (lf 8781695095570539806740) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104933028083) (lf 1080971125838446656))) (node (node (node (lf 4630814725) (lf 9150539907251877609496) (lf 4630814725) (lf 4630814725)) (node (lf 106114751766697) (lf 747685508200841224) (lf 106114751766697) (lf 106114751766697)) (node (lf 1040479) (lf 9002803831672416895012) (lf 1040479) (lf 1040479)) (lf 3457297)) (node (node (lf 5435940877) (lf 954876376337989660) (lf 5435940877) (lf 5435940877)) (node (lf 12684976283) (lf 6493992581253686394892) (lf 12684976283) (lf 12684976283)) (node (lf 108807751456828358694338600) (lf 801737494453698608) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3539285)) (node (node (lf 104464343359642) (lf 138549740404776) (lf 104464343359642) (lf 104464343359642)) (node (lf 15369543813) (lf 801728704534691860) (lf 15369543813) (lf 15369543813)) (node (lf 9372026984762366017742) (lf 1062963873886077008) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 107212987154460)) (node (node (lf 128104447402149) (lf 7822284278442500816950) (lf 128104447402149) (lf 128104447402149)) (node (lf 6510223433) (lf 765703206855852070) (lf 6510223433) (lf 6510223433)) (lf 2039929) (lf 711652306021744664))) (node (node (node (lf 4765048839) (lf 1080950779503951900) (lf 4765048839) (lf 4765048839)) (node (lf 7852204083) (lf 91268592222216) (lf 7852204083) (lf 7852204083)) (node (lf 1876163) (lf 1062952877159186468) (lf 1876163) (lf 1876163)) (lf 3490079)) (node (node (lf 5704425491) (lf 1135039055815114780) (lf 5704425491) (lf 5704425491)) (node (lf 16980123837) (lf 792710503989641228) (lf 16980123837) (lf 16980123837)) (node (lf 9150634525732254580904) (lf 1062952877964492848) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3178857)) (node (node (lf 1351843) (lf 105564659515436) (lf 1351843) (lf 1351843)) (node (lf 15638077641) (lf 846770198366470164) (lf 15638077641) (lf 15638077641)) (node (lf 62129454063665) (lf 130857453863016) (lf 62129454063665) (lf 62129454063665)) (lf 11275624488)) (node (node (lf 1342130965958639626) (lf 9298059838636526469184) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 12544200348022960848916) (lf 801737501433020464) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 17114816755) (lf 7084261376612771282968))) (node (node (node (lf 7379454317793297612932) (lf 1116987273641295900) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 104465887019174) (lf 1098953083654176776) (lf 104465887019174) (lf 104465887019174)) (node (lf 7852630117) (lf 11140530214) (lf 7852630117) (lf 7852630117)) (lf 3326251)) (node (node (lf 3691241495) (lf 105563719991326) (lf 3691241495) (lf 3691241495)) (node (lf 12819292319) (lf 1098981672567603212) (lf 12819292319) (lf 12819292319)) (node (lf 9224444023324234301610) (lf 1098976173398360114) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3482023)) (node (node (lf 10847144904496058220550) (lf 109964048269376) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15906513037) (lf 8707664924895688933396) (lf 15906513037) (lf 15906513037)) (lf 1085498367650955440) (lf 16643981379)) (node (node (lf 97318390292621) (lf 9372062987713613070400) (lf 97318390292621) (lf 97318390292621)) (node (lf 2040033) (lf 1310776) (lf 2040033) (lf 2040033)) (lf 139104127525053) (lf 100065759117336)))) (node (node (node (node (lf 1335443) (lf 8855301930079440338968) (lf 1335443) (lf 1335443)) (node (lf 8707655931444491223180) (lf 76974940848136) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8389402717) (lf 6494019616045590200356) (lf 8389402717) (lf 8389402717)) (lf 3326211)) (node (node (lf 94567463469188) (lf 954868679756480540) (lf 94567463469188) (lf 94567463469188)) (node (lf 8120639513) (lf 81373255860236) (lf 8120639513) (lf 8120639513)) (node (lf 7986798631) (lf 882808892466692138) (lf 7986798631) (lf 7986798631)) (lf 3375433)) (node (node (lf 1279038238836817932) (lf 9298113863140357341214) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1614019) (lf 9529917454) (lf 1614019) (lf 1614019)) (node (lf 139104127590573) (lf 1071984262045827128) (lf 139104127590573) (lf 139104127590573)) (lf 3473791)) (node (node (lf 31339370061861) (lf 138552693194836) (lf 31339370061861) (lf 31339370061861)) (node (lf 114363102478478) (lf 9003074038853966594068) (lf 114363102478478) (lf 114363102478478)) (lf 9298276040563618513108) (lf 954873085252239432))) (node (node (node (lf 13221568645) (lf 9372026936926361485336) (lf 13221568645) (lf 13221568645)) (node (lf 105564995944616) (lf 103364831543304) (lf 105564995944616) (lf 105564995944616)) (node (lf 1585320401457348688) (lf 8707664933691781955620) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424537)) (node (node (lf 3288440841) (lf 1135020364117164060) (lf 3288440841) (lf 3288440841)) (node (lf 16845889715) (lf 8707601870102859120652) (lf 16845889715) (lf 16845889715)) (node (lf 136904835915945) (lf 8781451916583824146480) (lf 136904835915945) (lf 136904835915945)) (lf 3375457)) (node (node (lf 123705863954585) (lf 7379562412976084877352) (lf 123705863954585) (lf 123705863954585)) (node (lf 1646665) (lf 1062937482922655764) (lf 1646665) (lf 1646665)) (node (lf 1144046262788341966) (lf 15839232108) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 107214597963804)) (node (node (lf 97318121808009) (lf 9371810780636921724982) (lf 97318121808009) (lf 97318121808009)) (node (lf 15101206735) (lf 103365234393126) (lf 15101206735) (lf 15101206735)) (lf 1693419988264484920) (lf 819738698689249304))) (node (node (node (lf 1122313) (lf 819747494782369820) (lf 1122313) (lf 1122313)) (node (lf 3825508373) (lf 6567833598545164107784) (lf 3825508373) (lf 3825508373)) (node (lf 1892547) (lf 114360215797796) (lf 1892547) (lf 1892547)) (lf 3227941)) (node (node (lf 5704458261) (lf 1144052852273938460) (lf 5704458261) (lf 5704458261)) (node (lf 1564735) (lf 9002803818478277361676) (lf 1564735) (lf 1564735)) (node (lf 8255283307) (lf 7674728336952530599984) (lf 8255283307) (lf 8255283307)) (lf 3342697)) (node (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 7181295691) (lf 93468420816916) (lf 7181295691) (lf 7181295691)) (node (lf 132507192107217) (lf 134156391448686) (lf 132507192107217) (lf 132507192107217)) (lf 12215148598)) (node (node (lf 26941055131685) (lf 9150512907644345892928) (lf 26941055131685) (lf 26941055131685)) (node (lf 134704470204565) (lf 1098975076840013872) (lf 134704470204565) (lf 134704470204565)) (lf 2056427) (lf 8264852997332330070040))) (node (node (node (lf 1006739467) (lf 13422362652) (lf 1006739467) (lf 1006739467)) (node (lf 104465887019174) (lf 1044938476770623496) (lf 104465887019174) (lf 104465887019174)) (node (lf 7852564517) (lf 127554489745446) (lf 7852564517) (lf 7852564517)) (lf 3326257)) (node (node (lf 1261038683667218452) (lf 136350046027806) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1581121) (lf 129751768203276) (lf 1581121) (lf 1581121)) (node (lf 13429788193594314408036) (lf 8707908135768241799218) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424633)) (node (node (lf 819747502366670982) (lf 131954281152576) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15906611341) (lf 1062930883168108564) (lf 15906611341) (lf 15906611341)) (lf 16443662515) (lf 17046683683)) (node (node (lf 130303739125925) (lf 9371900862525073948744) (lf 130303739125925) (lf 130303739125925)) (node (lf 2039961) (lf 134153036365940) (lf 2039961) (lf 2039961)) (lf 1139548160517701820) (lf 116558433779736))))))
set_option maxRecDepth 524288 in
private def p26085 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x100c0914ed781fe3b5631f868c9da70f3c0708591084a0f62768c045013d3b3e34883089d9b0b8c1814e5b886639dc72d8d788deb1bdc37a4ecb8862145c2fc4ec9886217e2763c4310bfd1b1e36386c90d1e0c22387c5bd0e1b1c3c3864ec5884e03647428e6501fd360e21b8d829d870a7c06c858f1d613b0675085bc9c9310dc7244ebf8b8e3aea754c3cf01b63aa275ec11902753aee2c78e2a9d7312ac1a64eb786c2106275ac59908d53ace6b785911c4d1ac621186b09d6303fc70885bc9d5f038421285911c5d3ab61758e148e1f1c3c37e464d8c9a1b2438946b18b8e16b41e7858d0d613aae2c785e69d133a242dd4d839b0604b2754c58d07b13a9e255855885f30be470a4ea5884e16347304e21825a38841834ea3873602ba358c3d90d621ad438786c90dfa1c6c38985bb0c0e15142f14ea189761bf2715c433083e38aa74fc6fd0b793a7672a86fa8d731c6435c83ea9d37103472646918d261a4238fc71f0d571bdc3554e998b9e184a74bc06502013a5606d80fe9b0310e41738d809d27163c2de4e9185f635d2747c4ab0b7d3a361da843c9d17129426a4e8987ca0d32743c5c71c9939b616b8e6c9d0b03640914e8387ce03f2740c06501f939fe244816a9b03171c6c08d6a9cfb0edc21f4e7b85da35d273cc7190e2e393a73bc421088139d622080f30d9604b432cc6930cb139ce5f78bff04c22eba738c421088203fc737c6c30c7f1c0431f4d819b023932736c5d50bf91946344868f0e321b2432886c7025a10142204e4785c6391c7274e6b85ea04dc20bc4170c2517661cd853a8baf17642eb846a9cb3175c2c146578cae39641824e698d921b1a733c1231ccb191c31e4e63822203cc70d812c80f7361407f407980f2002403d4deb8946120c6f54e6181b638be1e78e2e9cbf12142d34e33886e110435f87190ca21c5c7194e37879e38da72ec3031cb71b1c72cc6c90d1d395e35f8e558e321c5a729c0b30241394621885170bfd393e21b85b505c61822726c4370b6a0b9c3044e4b85ee35d2724c6091c8f1c5c38c8e458d120c0a6c5c439083e362c70f4e438e1e1c32720c7110d660f6271fc6b50d921c4c2f346b38e021aca71ec4251c770f3c1ec8d911add38e6386870f0e3538de1ec80ff1c6b1ac4387863c9c6704b41f486089c63176c17786129c5f0f6435987010c92048a716c4a30c2138ae2f38d8b8882362c3864e299b1a048a323c70f0c8d389e2de8e258d8e1b243824e2385c2147c1818e218ca21c643444e1f8b8e179a70ec1110a3e386e09186510e3219120b1c03702c538660448dae9c2f13c429c4e158bb6184a709c46508b6016c0c14e118e0a190636486409c1f022404f4e0d89220f7c2d44e0b8906134a700c26f093a38026f2c4a51bc9382625385388717129c278838b030d381e27181d29c0b12940dd8dd69c07128c29c41d38106074a700c151031a05d26ffc08f03b50cae18e832a9bfb19c432d469b8d7a1a6a6fdc6670cb537e61b6837f083137de2f982dc9beb03446f9c04101cd37c6040809a9bdf0c741e983288dd3197437482349bdb01241ef80ec9bd7157426a46f98cf2154c11a46db8df21b6a6f4c4e50a49379e08e811b0045379602e81868c5b1c2c3164de38cea18746d44de188c214e230cc619000d377e02e81db08b6061a30dc61b000d359624785248c871be4372447d863a11f41e9832a8c47055c6b2437986f20dac20c46038c46190a2fdc5fb0822180a6eec4a309a9376e25184d29bb3055c021821302d1375627081551ba9375e02e81828dd31c2c33d46218c421ba2333c7090ccd37560408dad03a9374e0ab804b092a05ba335c6e10a01187630e866a8dab113c31086d49ba313840e844e989ce13a420c4dcf846a373633387090cf1372e235802302fa09f26e4c157092615fc0b8800d04a1371e2bf85a09b8b19a4339c70b0ce536f60d981571b8a05b422884531b793716004800b0306116c0ed4dc389d6076a6e0c6710c5536fe18f804b092a0ce2338c7090ce136f60c1838b8026076a1c2c38b081e0e126ddc6e70c631af43184db98c5e36de37c86989b6b055c025849502d936ce372865f8df2197a6d8c62b0d2a026c070832a8da31874368844e9b5f13c40ed4dad8a0236ae33887090dc136a60aa805302ed02c638c8650815f02bc00980b09b4f15fc2d24da39b4635626d2c051093605da6d1cd5d0a8a357a415c9d5052e20aa351c1cb038e122426844db8dee1a8a26cc4db08a213626d0c2331005367e0cb818b149936761df8d9b86c20e7a6ccc08903ee027a6cbc4f10a75365627981da9b270b44277c5df0bba11aa276c4ef09da10626c8c6c109771c3c35844b98976112425c4d8f82421acc38086489b1b191c6c5c70f0d810f8e1f483e30c1136261b083bd073d18562ed86149b0f1754300453f86c20e0229ec53f08b614f26c2c6510e3218ea6c1c6091b03195c3648720859713d420c42c98596105c1644d7f8932138c2974d7d822a04ea6bdc48509a135e614c83029aef142c28e846a8a3f10e40888d708a1b143428f846a9aeb046409b4d73852616f26b8c2e11ad535be219841d088135b66b68297050a26ea6b6c821050220426b5c0f7025935a621983bb0885021e043808b0831359e23284531acb011c0b84d6381a209426b0c15102c5) (q (ReplayFast.packedGroup 6 0xb5c21286c109760f642c285d502320bb4167813b1bfe13ac2fd46ef811e1bba7e3c2eb06253f1624185c29f8716142188e6c800f001c34e83269f7b25743f988731f7a257a7e0c39b07993efe2e38e409f7b259473b86c109763d8a6b2c4eb1ac93eee1498e369f73036c7dbc4251f6b0444714ce291ced3ece7d585fa9f630a1407f4faf8112076a7d6ce9b0d7d3eae2b585c29f530c8420c4f6d8b1e3db27d3c23d06253e96365863901913e8e20e843e8a6b14d41ce4e118b0a39b227ac06509563842048c4f50122076a7d0c04302e13e7e2d685bc9f3b114c0ed46bb8d761a6c1934f9b814604aa7ccc16d0012060a7cbc1a1199d10f6031843c9f2b1a743324ce599ca0f4c5b846ad8c22184c29382df0d5a0e5a6b5c1111ad53e4e0708b8a8d5b1ab432c812e9f23168c2c980e117113e3e1f5871c9ee73dcc0954f8d890a35ec7c5c45d0b413e262be85a09f0f021404f4f85850e16f27c1c6c11e47191c7218f229f03097c62d4f7f8222048a7bec04509220ce27bdc4cb0b853de619c848d070d3dde02e81868a7f0f0429f466b889e19aa7bac343068e2a122c1c24d0b05131e263846a9d131a843678e889ee70f9c1c94f718a523dbe1cb839507ce102c09546079caa1a9c2e385290c0e0f941cb4f6d853e16f2760cec107b13dae29386069ed303cc05180fd1e7318fc79c4f678676028c7b28f389cdf39bc1ec4f658d420d32741c0df1cde3d8a1a7c34f069a0f4c7414f638846037c2c983d89ec3104c1c44f5f807e01ca7aec05900e53d6e07980a31bbd3d6617d8e149eaf174420c4f55853e03fc7a9c3e90b793d4601f803907093d3e20983871e9b0e0402283389da302147684f4b8082027a71aced31c6a040a7a4ced30b223b027a3c4090c0d3a6e0588e551d3635aa7a2c29f1ded3d0e26e846f096a140436986d89e83171c74ec5ad0c0d35ce7268e9d1ae538460808e111de13cfe00c80e69e7b00e41c14f3b811e36ba79cc6530d52377a1a5c3e706953cde2d686089de30a4c7784f3586ca0e0a080c0f505260402799c33b07253a262c684ab1d113cc624585249e5f0d8c20c4f299e521aba6c7c42701b6363c7544f2d81e604440954f2b8be21062794c0b102553c9e360843e9d730cec75c4f258b5a171c3044f239db2179a790c7110bcd16a61b0839c8b4716a422a85a29c6f163421183d91c6e12ec74fc3e91d3d3c7e20583929b2310fc6c883d89ddb129c0c34ecd89da14ea73ec4750cbe3582738c0db1d5239be71a80fc9cc7012c730c49502e1389671284429c77173c3084e2f8c8e1c0221ec28f087936c618e8db09bbf10d47374dd5852e3bb26e8c4251c5d10ce2198e708ca310cc3284da58872398a6cfc4251cc11c2e20e8e3a8e130a347664701884e3a1237fc1e91ba91bde2198e7c82c712040b146f1884e387a377c15b1bbd074e0a981d28dd711e4195438b82b60e2a371c1951b3d1b7e0ce8da48d2705546e8412f887204ba0b9c15302e5110e219844282ef054c0bb417582a605d20e7c155039d07560aa81d483a305540e841d782aa075a193c31d064d0ca618e8328864b0c741924393886a0e4a1ecc3cf07b10f561e783d48c1310dc304412b887204aa098c4390261182e21b860a8c0f10dc303460f886e183a1ccc43507310e5e21a8396872310d41c84395886a0e52340c6930d01187e385861e8c371c2c30d46978e161a5a32ec70b0cb91b4e38586e28c6f1bdc31b43eb8e020faa367c7010dfd1a1e34386f08d7b1a1c36f469d8d0e1a72313c6bd0c4d1a0e3778682889f1c2422746198e121862366c7090dd5113e366844e8d771b4c227461f8d9e113a1f5c6bb07d5001e30f80069e3b126c0bcc15302f13a362198e8c9e3703dc096c439025910fe219843e8c1b10dc3064d738b6235ca6b8c4391ae111f601a847c9bcb05646f24e0782aa381a6ffc15b1bfd375e0ac8dd69c33056c70c4da78926369a6cac15b1b2905c60ab817082df055c0b74339863e0ce20b5c15702d505b60ab816c82d3055c0b4418582b206120c3c159030d060e0ac8182830305640c0417f82b205fa0edc15b03b509460ae82509ac705746b14f1985ee3af278bc2f31d3138160ac8e049b7b07cc6de4e6f8256102c1c9443d81ea10cc0808e6f08793c561b083869e273a742de4f11883e1c3e2e385ad0e1d3c3e2e78eee9e1b098c1328c449e170bdc13c4e418b26390234cc5010c87190c34c4f038b263c0a784c1111b0139061e784271c813c1e35a87129e0b122426a4e418bce03847204e77886639da754c4271d513c0e2138e2e888310cc220470d8e1a179a780c1011dff38442df4efd86c23bee21483bf07013be609f8e4a9def16b42e384270b1e1c3e38785e69cff10e4079812c8ba7055c73f45d18ba6174423546a18e021a8238cce6f0205141628885048c9f1a4c32745058a0a11aa38bc719086e1c5c3044ef59c4a16fa779c6490c7e040a778c5b10b7d3bbe17e861287af0f3c1eb4eed81b23b5c1844eeb81b210942c88e369c4310e47104ee98c8e1a2a773c33b069938be0708e2e9dcb03840914ee38842044473ac4391ce936be0ad8dae9dc303cc07f4edf85ca396a6b5c43905ce35aa76ec1b1149d1b2632386348d6b1b2435a46398d2618e2353c7190d4d3b6e01c809e9b87056c6e14ed9881a) (ReplayFast.packedGroup 6 0x42dc3718c1903422952868c3e90259072e11e84cb0395433e008801d013d433611e831aa1970b0420c50c984a6431e8628c9b03da3212862c1df03ce3322861c5851ba143062ea85fea17f175420c50bd878203be18f832101dd42ee18f83210862145c1c450b995ae2bac0f18ac88a6b0c8429a50b79492299c619818f18d93e8e20e86811f4542d60e090ac9c3b03842128e1ca1670a8c07f45eb87be0ce2263c4bf098d17962f284030bd539d6201840d1ce91dee3bd877d08d53e6625281b309123e62858c15d02b60b42102c08904091b7e0a986dea15f016c038503f808640fa856c4892157010c0b650a98d8e35ba853c01303b5429624481c3214700f40b64185837a0612850c6cd0dad427e1ad80748dff11e437f4185894a016c0c2509d89c20752780c0f31e01426e2538180a133138c6c750978a52220247bc8f7014625e284ac4dd0a01424e1c78d7ea123016c0c1417f80b605fa847c05b211b12940c1508b8b8e38ca844c05120dd421e0dc908580b6420e2538182a10309bc0ba507f8106075283ec05102f141ee27181d4a0f3126425a507780a641ba83ac05302ed41ce270865b20e319c40e8506f893a05da836c50f08d541ae04280aaa0d3014c24d8176a0cf13c42538540a0cb1af43375063894e375a6fecdfd03a9418612f8c58a0bf00ac6b0505d80ba0e7a82dc4eb03f237fa82cc47b20ae36ce6d985008bb31394253855f0bb1415e0178d60a0ab10c420c44498892113428050538d3a18a2828c08103a90ea619d83a90725413e2bf8250985b097c12a8c2ca09b2d145da825f17ed412e5c98c5f04be346a824c5330739411e21683610782144c19983809eaf10c47ab504586aa121c01f833894e72b6461881f119ad294614289c4949b29446248c1903322932528ca51031a069452a4a5194e6063c6394a499492068c0cb81af148d292652481a90322294267bd04519b5292667b8a48a08b316c0f58af88a3b10c428e85fea08700ec03b5039a072316a6c6d0431b1a2b2c0f38abc9b1b07a46c6504395ea315c0f28ca2a0831574705408d82660234054503f891e05b281ec237062540ee31c86ca826f04f409b503995f207946525037892605aa134c59104d136360f88c2498c7010c0b44c379986333c12b825504a633cc5b8900118711a066c6812484d33b4c07086b70d0209a2614cc2918c6078c61b503598722b040f78c64a067094c5da4cf7833a304a620c4ad1dea110261fc1bf02d12de65bc8c41197a077c61f4c4183c6079c6164c21803203b25bccc95190607b46104b73850e0a7c3fb4b4996e62de4620826316912de6130825f16f12dce67b8b7304ca30ea55cd0331572077c56a503383ca07846165031958e320c0f58c209ff7123c0b54f77808203b2093c4a71eed047e08f8405024d3fae3028feb1ff5144621785110b3a17e2817c401087d40b605380a5004540ae2bc839b0ae53f9602383e09f5b117c231853a9c4b03dc2d882e71fca194e7d6844088730ed47128e8e87d7195435586530872028c19d83eb080f101c1c9439188120e42814c57f204f122c2d05025827610541cf50238956355a7f8c0431fe1408604280aca03f1af4332431785da0c5a80ec413070104e608c8138a03737ec0bb501988c2169208ac115026d405e7ca832681a70454069443381e610ca04bc4310a4617fa003c097000d405606c8b8aa02703845a250118a3217fa03dc0db022201ea807c0f501e6212a7f0c4291fc1403606d8b44a01712ac6064f1b80ca040203dc0f700f63c6a7b4c33b1ed138fe71f83d8a013197c3175003a006402c8048c86a017077c0f58acaa013079456c50039862400c612500783be07b4651500583ce335a801c1e1157940060238fff892605c27fec0f300f639fa7fdc5b510213da60328f689ff3100c2204e579cae10fa7fbc41d07b13fd60aa81df02c53fce6a18cfd04b6316a7f8c48f042e05c27f7c0f501fd27064e0891f05ce282a783cf071c3d35ce2e3858f1ae53fb62c78f138b8e3c4c30449c38b5a16c44e14feb8b5a16c440a4fe98016076a7f3c083039d08161028dc29f3b02247ce4fe5880a100c6c14fe383b211aa7f0c3c9088d3ef62c8858f10713ed61dd843e9eff10847bf4fb185c203dc32883029e9f10847da48e991d22572219c0d90865394e31085009ca314046d581d49b1f19c40ea4d8581b23ec2474c8e90fe523c61fa842b0792145c7a78e5091d7145c29f48e992ae3ef40a08873084a036c47483f507ee394c47788eb00ca16441ec86b70c060a7c08148e992ae109447483f71b0a23c44778ea90b8e163471f4d858256258c2c6896491d33f7c4748d8f1b0923a64748fdf87ee258a474c0db11d13f762158e6c9fb7018c0814fd38baa3f4a077c4310a2e0e02075c0ef001a03aa133c3d90d6e1a041334fd980be07327ebc2d71f8d3f5617683129fa70b5c7284ecb8b0a3b2a7e8c58d0b793f3e6b786c109763b4a7e6c4a5030d3eee12685a69e5304446e84e53825610ac708412b81e6044406d84251cde0f6435786b70162193c729812a9b0b3ab447948e99b1e23a26b5cd851ad523a64788fbb11d1363e4b280f30222363c7548e7101663ca27e5c0d9053e10ca04ac0d9050a10ca003c095000d3f26021809e9f7b3ef443981470fe6255c4af8d6f01b6))) (q (q (ReplayFast.packedGroup 6 0x46c62118da4a35f169c1f885a0a35b068c82b407780b606d403b5169985e31240cb8c1496972d2c12e8c4c94e745a453981eb15e945a60f881ed15b12af662b8abd14e5459617f82991ad93d1e35380b122c91c7e21785cf0bf1183e5d28d2904be31a21ccc3b722d10e561cb839507ca3d1a098c3b11ede1afc221412f826204bc1f383e9081610341cc871f0c1d18462ed8610a35719a434b83269b6311e46d851a9804e11bc8d3c347064d461e0ff90e493a3461c4e883b913d5166e217859b1cd9469611986c71f69468e2758dfe9f9721cc7e587f31f9e46861f9895c9f973f2c439516f8b1a38aa6d2c0db1b493dbe35380b122dd3c7e05180b10d4e3c7c16f86170a4e3dba3afc15d02b209dc3af4db1806236c2719c41f1c650fae1d683ea89ef0d8c27b519f8afe169a7b5c231095e03241a680a107ca3dac1d2519185ca14a430550d181462652817c3610baa42c428b83c122ee180424891669ff303dc8c84fb1811e195a6efc3b708851bde1d880a30dee0cec35f902f0d4e377a306c2811f61182e0588e550c16183420690d08ca3124c2d343e385ca1a2434786511caa39a47fc83e29d1b12bc7464abd83de2af2893c593224d467635f843e929301944a4519b8912188a8ccc48b0b4d0cce7ff833302e1465e27d91958b8e17a28c9ce691d9d39d61b083a4887b0eec21e440581e60b9c2da86531cea10146c151918b6a360a743c41f1d0e0eec72b518f89220e028c6c017003a02a41cf4f1f8d4e02c40518131025e0f9c78f518b853e0a1c40551898776266a4e7c3b1139d461e1db83bb13a546161c4838506c20f328c1cc2b18ca07a45605181883e387a8bfc361074145f629186009cff107473f4e9385323a4a8bdc36107820e1a8bcc22b045e249a788c29f0b1e3c42823c361078241248234f738762028c35380b1081a10247b9517786c20f04824853f0a26444a8bac23b21b53dc60518f70a2e70c9c8b8c6970db145be0518f6ea2db0a94620455b845a156a36ac5870da945ae1b083bd073945a603280c8a05f195405886ab0d7e40bc1c95167a092444a823d047222545960518f729d4316447698ea10b8145062109141087d16ee2558e8c824716fc2dd82630245458e06d83d89dd703cc14f8eea9f9703cc7e550d9883a037c2c890d8a2c30a7c14e87eaa2bf39248a6d14d06054576068804701d938b671691051af617e28adc28d0546203a2f5c0490bd545661da8442a2671bec8998704a2af125419c46878d0e19ba8aac2e50605454e0238168a2a329145da818f178944ce72a8e692265453e2d68eb2a29b1a2c3238ed8a2970654844514981be232a8a3c0df110545160ae815b0591450e76786c30b1e1b3c7c251418d82191c7bf513f8b1e3e1289ec04101d13b867328ee09c5f39dc71786c0a277116c292513989f242e40f481ef19091c6e211871aa26f12ac3e151358a4e448a774c3051dd20492899cff91e6d3de67bc83828803100409251318146265a199c33307c144be6088c0d0b722fda896c22b060944ae76a8308a2530264092512789f6179232bc05d015104b632b812ca24b374c1c25123877e16a27c4c5a3082610447c4833309160e02890c29917ed447e20484011d553b3e20f84408e0f3b3c383482f8d221ada412c3b307722092414c829075a20ba888c233222144765f08a4503422ed2794c5911e51446e1468fb0a23308cc4d14a038b1e1644501511781461ff288ac2330611444e27784189de312ac77851118d1a0c22887c58f135944361158966a21718cc064471b81be1c6a884c1df18b5441e2d8828d0b79441624184d0a20716342f3510185c225b27c5c4511f1543fe22b845f09a143f60e38de5039942de22f8463064242da87dc08521f3016405447ed80ce1fb287bc237063543d6023816e9e03018c78050f386b61362878c04721c943be04280a8a1db395479b50eb853e0a1c40a4f2588a611842d04eb181e60a7c2d68eb09a47016403845e38b8e178a5f9cbf3167e03ec5204d1d999234742a68d228bc7178c79250e98afe435a246c48b091a0f82873c58f21b13fb61438feca1cb123c0b850e3892605ba7f6c5ad1fd9185617786149c4f163c2d68e26a1c3168c5c050df82c2316a86ec23b06251426284846aa1b70bbc18950d988821b0c367863f1ea91ab605186ac9f0b16c47c250d78926168280cc453203139fe2c883d89c43002400580a8994f0b9471080b11caa329a722c22b061138861518e448e2f16b417283071c421a242068716994f0b9479b840d1cfd279e2c7859113cd30a66148ca703da077c6574ca799da079c6464adf95be0f4c5494c89991207bc0f08ca69913338c0f48c8899b3114c22d84d696cb334466c83d316c91d1e02c803900e91d163a287470045435639f873d004541660f89058a0c310843294d8581ea3612828c1e120a1364620e8d90a083098c830500583be40122f5c4910bd5393e2e38e4e987f128c82046eb807a30fa0b1c15102c51ac601886ea886f10dc3584e6b828239aa869c28d1c453ede0708fb69c67171c1728e329d1b3a341da86c50dea156a82ac13d1cf53906781840d1c8138fe08c85d520a91c6e2c98e3e8bc71c6c72185e29df70c7c1908efa969f2d245c08253169d42de29c83a494ab06fc0b64a498ee214a43c146e39492) (ReplayFast.packedGroup 6 0x11f65208ba908fa2f34547c04b03ba398223ec47d14822ea45ee81c1179e06cc5db849b151e11bc0c484f914720d1c5e480cf17a63f962dc8f47896e3a2e36c869715512f765208ba903ba454c5208ba903ba40dc5ee8bd282f3014424d819d02f130262168fe497bb2ccc1318bc888fb29045d484f903ba18d4319804302d207745208ba909f218d43198043178e3ffc5e98a8f1472062423e8623091212545e78bcd068e154c554869b0dba2f7425c4aa9805a469a23ec1dd14822ea427c86350c66010c5478a39166611f45e6915706f60cca23ec029031207745208ba909f218d4319804308fa1a743148bc901f62aa41a38bcf180712247d0447d83ba29045d484f90c6a18cc0218fff08fa2f4a547ca41175213e40ee803d214a2f3c2378c030c6a2f1c31985531ffe2f4c6048189036a2edc5e4849b0b7212cc36b866720ea2a3a604c1dd007a05a2601ca4117522fce0ee86ea97d301cc5e0c013013d2c2624d805320092ab60dd8e8a955301ac0278a8f9f0e2c22520c1e717a918965d681e71791033e0ee90372002124c7ff8fa103120094025803d151e18d452091f503662aa45e88b3f18063d1c6048bf317820554040831d0936014403586250cce186483e80cf04d637245f44aa983d22ccc5e68bcf17922edc1a391a901f6014434e862900d52a3e0c481dd151e18cc5588aad142e47d40d98479155e2a8c554834700a203ec8e0806aa4470f4c602522189364012520ca4103d228e252ac03d14a9487e23085a6a43b419425b521ba2e612da7a3cc09068e300a5eec5b917912a965598be103c22f52391d171097118d631a81ef03d22f1a31acbd103c22f72319caa71562078c55244018146044404c822b018e18cc31a8f470c8e1002355c06505460ee425583070d1a1a8431f83e787ce3a5a32cc0db1c6d182e172860a8cab0264340843e872b196439186550d56028c2948394a43312041948f959f2a058a90bc05d01593f960258fe4a0230b6c80852159d7a052a03dc2e1051601ea1cbc33b075a0e5a789c017003a02b2304c58d0b5a3c4a096c111025a0c141f486890d1639543238ed90c114826218920887af036c1eb4ee385ca3b8a6c1c0f302220b946c15213884e439e06c90e6a423046420c5163884a458a907c2a31ea642ca790c6b3081a3c82906c0d9052e483408f86490c8e18fc3458103018a0c22906c0c301823b561848ed502053bce06c8ef3023d16662cc85d51ac60b32090c42501b60482905c3ad1e6538ce21784188de30444719464d8c9a1bc2904c52323b5046e16482cf0236413a903ce7705421b1a81dd03b087d481605080b50276480e16f8304a40302fc184471781e60a8c38b51ff873614f28fec49321e947ee0ae815904ed469e23991a6a39704642ed82fb059d44ee24e84e32395401e33386711b5211340e9500582ee41942594a899512355c1a38d4a9fbf14648ed4f5b85f63a6238cc71908813b062c8829f1d813c0605980fc9dcf1384040809b1b7337040ea4c5782ba056c1694c1f983e24942c9891c983f163c2c8891e93eb36e404d49538b26254a4f3c1e9183d257e228913a92b7279c4fa859313c91c264af870907f21fca384c70912bd256625682a51e011c267ef80f912b21c2417f83ed11d11c264ad896710e60be4384495b90e6255c15185ad12b60fb44ae495b81b610942c88ec092b30fe43f983f5085225647f08961088e0fdc1d383bf00ca258c4ad84ab06763b9c34f80b10d4e3d6c4738e1f12ae090c1198be0986313541fd84d2984b30948039005190d30966188c5703c630928fccd1318b6063463d51f78862021a786cd430b7234ea688cb7d1e1a34428fac1c10ba547ce1878beea3e30bac6b151ef85de3a62711c2811c453b962128ee4a3db00a4238834707a60ca48b884b6a3d700ac83e8dfb1ac147a610386eaa3cf11ec0f89056a3cb051c18a51e385263a3a714c0d91c5147762e391dc9e5f3cbc23551e1877e45fa8efc5b505c6457a8eec28b1c8d463e69f8c5b03ce3292478c3c90a2e10ac2ff85fb11e2104c8c751db8baa0b642ff51d98a2611aa35dc31d0d75475e11a867d0c3a41da6f1cde303a547562528dd692932cec5ff826317dd1fb63f6806312911fb63f68826a3a7121c19c507f89c241fa67dc345064d0d5e2b7835709b13166040909c89af0d5426b4c3d8026002c03a4b7596ea2d3462c825d18792dd667d8b7504b62e2267dc26504b233ea8e8c013001601c28e7c549212947362a390948cdf19bc33b91cb82ee00140ea4fef85163fba26bc48709ad472617a8e98a38f01648104b7b96f6097c12c8cf896f72e0c1298b7aa38b2d1412c8beca387316c5c5825919f93eb654083471a65175e09384a7015e3eb429e853b1dde114c2eb4d5b8a9a154c6ad4f278c8e3c9a81dd03b018d47068298326a37f073c6e28174a37b00f48ddc48902dd3cae2fb8f2a9d6b3ad4675854b19d13ad62a7854d1a99144621785111d6a17e28dcc46f09360d242a884b4a36f11cc8d586dea36b1a5c3344ec39da6038435b864f023d2af600580ac94e729cc55e43e787ce0d32384c9550e1218fc6c2470992aa255c151868d06061c2416f896712aa16c407a8ec31d32259270fc1411cf51c5632787151c3d42060c990809f97257c4b18fcb11cd46ce3538e550729)) (q (ReplayFast.packedGroup 6 0xfdc3bc45b585da10767898ebc879f46cc8ce43a985aa437219ec77907fe0f3a01ac3b1087e1b2c34886c11c8612ec35f86a707aa36442f385e5006a103420485cb0b9211e47d1920507520e4c19e86ba879f1c9c3bc8737002e1bdc00e8da50ed20fc437b8011004203a400b8073003a0f3c3c390d50f1201945a543cf876210ec20e843f0d8618fc35f84350022008400e801701ea36143a28743079e0cec7ac86b90b6a1d3a39bc3fb0ef11bde21d8769083a0fc41fd83b1087e1afc0588011004203a421d8147002e01cc39b80f31f361bdc08887428e6f1d4c39b8755144b019406d8a249e071b04770c6471dab036408f4ec588c6119c22f84570ef517a671c85e89d831eac2c687b49d3b1ea42c687b28f4716343d1430784660c1a74ac58d0ed539fe6328aff03ca32c2730cca519b6078c69f4b4f863e0044190801d08520fd41e483ed1ef20e0428d809e8d0302643404b4b81b628ca5a4c73300ca1e8a3a4cb4f1692095c12d8b4a883b10743a484251cc139966e0909c9c5b433c85d441d884210747164e6187e21e9a716c0110042007400b83f10e8937ee2ea8c4c9bdf05248904dd9879203ba6d2c0ad1e31313608c8fa8969f2d245a7825504b23132564c1c323792aee55d8ac903ce2baa510c29f144131ce770811e98d7081c81b4b3181e62cc2284c5150a11302e23883471bdd2fc673b80d91f052f9e249919e97bf0c4c18d8bdd826a43e25edc1f314a92f66270905095af02d45924abd80122af2304cad71576077c564429385261822496cbd90fce01944964bd980c6019c3fd4bd7850e344a5e9c19f18dd2f3e0e38fcd03992f362188eb6812b03d404a4bcb8b9e38b25e4c0d91da92f1e0758b8287230cec1d5852907223a72382c06509560ee474787030e0a136c32083e6978703642128ec0977703645dd4bbd831a331a5ddc5ad0532457a5dcc2a514f12ede1268278825f0ecc0974bab85fe05121cac0a11e3104be1728529072a028c0974ba79bf6417a32cc2a30cb12cd606d84368c2f0bf430b4b3381460eb419d80f31e723a5a598c0651ecd2c2e21d870885970b2c1694b07837a423a475c43111d52c162bf8d6281fb399407e4aaf85d60c52553ce651d292a8e63981a318d5290e2169046948304447814a3d81be39fa51dcffb206e17ea51cc0a31ede442a51bc1411c9528d62128da4944304440798ec4942f04447fe46738906157429242af855a0abc6fc40fb88e60d0c2a5832722e212c2027ca41176a013c5478c04805303ec014806a88fb126c23e4633893212d436b86198cce1b7a23ec4b520ca36a2027ca41176a013c600847d03d2078c0ee861917b62abc5f880431ffe302c319862308aa37640d9867304ae2f9a339cd63055209f2319c1dd00863ffc6058bf104c62cf230cc47d03d213e40ee80cf23ea18ca067c1dd1805013e600847d03d213840f18a4103ba013c19f8347019e18645d58aa1146a010404f8f8700fa30f45828189146e014c24d81770cd2075e33981d68c33011c30c8aa71476027c009810900e5186602391e9142e027c00c8082819f013c1a38c0108fa078c52080cf165e28948f48b34819f29045da804f068e300423e81e309f2033c30c8a2104c62f62510c61923d2098c51e4625885a0f8230ccbdf23d2290a027cc0108fa07a40f18a41009e18645d58dd9154d18660278c0108fa2f240f481dd1bb205a48f4816b0012285c228818309722a8a192d0d111fd013e23c847d03d229040ee8189009e009401680350c3228dc24d862515422cbc04f8f8700322c146d486690d2e0c941e880ec8c4b186451b849b031211e40f481dd037e3ffc51e8a21148636a42dc921c8c33062423c81e903c607745d58a3b1ffe06d45998bdf17722f642dc849b243a36a2027c47d03d2078c52081dd009e2eac55380431ffe2f645ef826304ae2cd430c8bd6809f2e9c24d847d03d2077402781b3177a2a8c0218fff1786098c12b8b3117761866068808381da0fcc073404f948211f40f181e9174e28e424d8a37009e020c0c4847902aa2a843128327063a1a5434e86190c52033403580f901f637cc5974a3996162ed424d81dd03662a8c51c8b069617126c0ee8bab154e2c2c5dc81570086021402e8fff17b22f7c13182571f422cd45eb845701a2008a5d3c18908f211f40f481e3148207745e38ba717562a9c599804314423ffc5ec8fe517bd2e9e5e38bb7031211e423e81e903ba2f245d3921a979329045da4bc783122f1c23c847d03d2078c5208da922e6062423c81dd096e2f245d58aa700863ffc5ec85b917bd2f265da8ba783662ef455185b900863ffc5e14a37974e28dc0d98a34974f06e40df8ba6978f11e48d54bb7897211f40f481e3148207745108b33037e2a845828ba980723e1a599c1dd17562a9c585803d1f0d28860ee8a35142e288451cc0431f0d18d633386dd0c5241f425b829300d512e61a3802d236d11f65e48a41175213e40ee847d019e2f4c0b4804704c62cca23ecbcb03122f745e6847908fa0cfc5208ba909f2077425c80cf23ea47a40d98bd3179e28e45db85b909363d1a25cca4117522f745e6847908fa0cfc0c484f903ba18d45e3863300863ffc5e98fa109122f3c2a985b909721b6434b8def16662aa451c806f07de03aa6f7c0351bdd2f765208a8f1751) (ReplayFast.packedGroup 6 0xc8421483830e8a0e64008801d08be005c3998e6b027e1e2c04f821904220fdc1fa91050ece01cc7d68cea8733008401a832108c6117c29c83bf07390086221876108be115c23187710ede1b143b391590d861b3c37a80a10eca14e43c180210ef2134425585ad1d1e0e6409e8c0c87330a7c39340218ede1d9c8ac86cb0c721cec361863f0d421b0425d83bb0022008400b839920aa1c9c03983f100ca1dac07480db22c628c42a6834e87330e641ff8726818f08b406347659c62110a3b0c443003a005c05486f59c621d42362c035003a005c36280a91b111b16221876f08be118c01a916b0a721cec8e4877d07f61de41fe92130e4d110e3b8876f0eca1e4c3bc873b0842110c3b383fd0e4e0a8c8d244438ee21dbc1dd87930ef2110c36286f50f1600d419084ab0ab2149c3b0839c8f271e4c1f8876a8f270f441fd87670022008400b873b07fe1c9c03980e9029e28923c8d2031d311d863b883a70ede1d943bc87910efa107c3c982f90ec20a348d247938ede107c22186c11c861e0c2e38eaa8f2317543b883a70ede110c36286f50f1600d4190801d002e10c462680a9077a0e943b385271d4d1e2e3b282330ee10ca61a383288f1302141cd92168baf05642eb473f88621cfa378c0370de11e1e0478bdc8f0b00dc90c476988f233ea3aec1eb23590cae240832a8eab078c83f475383fe3592339c4e50ce501de01e80768e670c843994751a16e00d23a7c20921691d2e10b903e8a6b14d401a47459df600d23a1cdd708b637fa3a0d1fb1b95001e18e80068e7f42f48174333885a0cca39ac82510511cce8c680348e630a648b0472f808e039a195c03706551cb60de90908e57114422e83f10b4d1ca608891288b0717742c146f78072383a378c481202e058a354c47b1ac1182e624819d182918066728cf28b3f18042cf91690326066c61946018c022a8c0cf81a718d9180660a8c13035a30622cfc18b03222ef2200ca79031e313a1f5c27118750cf6229921e826311ec82f412b84de02ae11a8dcd02e900d622b845f08ce118c055877b067a00d439d812b08021d94378813105f21e0a098c76521a61d82095c73b01560cf409583eb0262118c233845f08ae1dec2cf8fcf1d76171c1f987aa8b3f1ebc72083f30f4d04c620080350ed218542938130880304ac3b743eb867a00d4055873b0e4e288476243b388422fc2095c4670156115c19e85b702560fb42cf412b87ea1cec3b4833d006a02ac1fc83ed07661cb43a1812b0f3d0ece1f683b3169e3a7425583ab07d62cc439743eb8b1a1ccc06d80f6876700441f6802101d216dc1f58b4f21fe0ecc39987b301b612ac5cc43b380220c7c1f6802101d216dc87f83b30e6203cc06d8e7117220d1c5cc43eb87da16dc5a787a921fe0ece2558d5881ef0eb47b440ab867a02ac07b83b30eca1d7416b85d50b6e119c22b8519202217ec21785a4876702ac0ee8e2c860f10ac7ef42e18856043e22383f9028903de0558dd9015600d419e80f70ede043c3a78fcf1e9e1eac06c83f30e69043e28b810f05b238b2087c2e5226616b42ea80110042007400b810f085e0a6472d8eb30e89043e2d686010b0a0a642de40f785f21dbc01a86a9067902ae01a87690c1603dc05582f90ede043c3c5873f07661002087c33d006a182c07b876f0dee043c1708d71051a02c434483eb060e1d2a1f5c33d006a434c07b40ab8156182c3d6874b01ee00d43b483eb0f420eb4200c4010cb3482458543eb87ea1eb2055c46308be14dc07b860b006a0cf43b483eb0a521ec41fa803502520cf42db8769003a005c87f87a5095602ac0518b2887d70fac3d883f50b6e43fc81187a487d70b943b78d450dee0ab46a040f78c16196401a833d0ed2118c22f87970f2a03dc3ce85370a521e5c2db83f50f2243fc81140f78dee043c17c87850b6203dc7cd83f507d61e42305c60b0cb200d419e878305f21d94354d11b0ec1182e32c80350ed2182c1d784430d7e46443b2460b8c0a1e5c3a58e770d7e29243054659806a1da435487290762110c35f80b10d4e1962394d1ef0f05031e04c80c68d53118c22f91ef0a6e0b5c2ea80350e521aa43d8842b07f21d3c2fe83ed0e6a161409587aa8e531eb421583f90bfa0fb4398874b0b0a04ac3d446a9806a04a43b4801d002e14a405580a3165919661d88f710ee10a4e2d68d82806b00d43a8801d002e369414942fb9abe1d4c6a542938ea2007400b829305f61ca2149c75102321bdc354833d07ea0fb432c87411cf635d439587990f0a1e4c3ce82df05251d060a0872b0f321e143c987910e82019407a8e708cb30fb435482ff0ea2046437b865906791aa61fc8035806a1dba2dac6a90e3a0e4201ac7510b6a00d239bc5b101ea1ae2394c0ad1d791c961e98a9e883b036c38540358ea21d9420e8783006a0fbc21d803508361da400880170762110c35f8e5507e6053c0398e4b148a2d24727872900ca1e1a20dc42f1bf500d601a8c4d0b8a37ec3be876b22de0cf201ac41b083a046419e87690e6e00d43be85c71d2a38aa01ac79d0e4a1eac3da8ec1006a1d3a32cc7550f3a1eac3da874f0cb21cd23aac46308ce117c22b877b0eca1c9c8ee87608ea70f4c5d147438f461e7a09cd2150271107617d841c8e6f0c8471f46f7864210ac85f45e78a76184219ec33d0ede)))) (q (q (ReplayFast.packedGroup 6 0x23e21dec3af236501de71687ff1bf6393c0758e031c963c6403b83bc8c0f281c06c829f17050ef64cf842121ce267203bc2ff133e3b3c360864700ee0b5447480991da901de05082eb04f209f4738899f1d9e1afc2109189133603645f886070b0a2e144c88457077a01dc4c38065145539c617f8e7105aa23a404c899f1e063b3a738c2eb06263e9c6eb8e051ccf11447dd85c29caf0be44d04e4f8ffe38b447c8e770d82191c0888701133d38b63ff8e2d1bf539361528d129c5b38b417885d505ae046478c82cf05ae10c4642905b062538b673b86c10c8e108447c81111d09380e71889a09bf7220c3ff809512d5378604c811e9bb347bc41d4dcd9fa620d26b5cd6b02011b1e11986c69b9710ac2234a538322294a2f4c5c70bd239320a6c14d17c136962148eb699f33e5419547ad84a2160490847a98f5a1ea43e04c4b9502316c0d48d3a94eb07a453a4c4398860a5c14087e8988724ec14287ea976306142cf47f18e620a5c14a87f095772ec464d8abb03ca312a5e8cbd119f2310c1308d0a8f331e6467e4bd197a2313c12d8d2895732ae48184d71981e2acc5ea86ff18092f4e66d8acb959632920c2cda51ae206145e98ccf031631da5e9c18d17a536966278c390356064c52781851839360e6b88c4f187206ac5274d719ae229e40cf8a689ae306947cb4d65994a442466d4d5f89e21502651cfe902d9321616b90c095eb15d42518578954f04440798aa702412b2e0f08af88d8b1b145658c8503c22bd2642cca3159707bc0f18aca9767098c5d94c2f991e07b46584b519856308c61c49e796a2279a00ac015001203b24f3cc85185d14d629a89e69ab303ac8064d4b86c241226a2c03d214a3ffc2e14cb781b22e0a646c42f07c1320e07080d9107530b60f78c8295232d4c0f78a9095a3323456881ef195d2a761318aee95272a4c0f081e916d52a4e54981e3153918b687286098c5a1822611c1df03c6319256ec1df03d62b4a562cd4518712ade272855d1c05279e56e8ab703e2279a55bcab703ce2b125bdcc39191e079c5f74b51a18e308c0f18c4a8ecb02043b291e68f672dec3d98b50968f02644934259968e30b45b18259196d30b612f825316c12d1e6178c2d168d006600c800d013d351664781e515c134466778cfb83e22b82610c00b184133965608c3903c230aa66bc1050076039a307c60f19ae09841318b5099af2e0c1328c4e9917124c7d04c87986e32740ef81e303c2313c6938ff115dd32168628c8498e70acc20c4c6d808a474a624c0991d8530d614f80d918e5309e113903503da07ac57f4bef981e0c446774be5856e37e25a0c28f12e12cfe1dd8fa51ad12cf659f8b410a8a2cf208bc059015e02b408b813723a1252661382eb061608dc5f28bef186a2524006904e97df2f948f88b0508aa43d47394be597de2f94129825704aa2ffc5d791fd167530d64a490e3186930ee22e8de0986b2fbc5d7825f167530ce2ea843122f9309e16a83148ef310bc6c3466b8ef224a223bc4770cd530662138e6721652b7629a8c351916079456e470d8846171c15185ad0b1a1c347e84c13a3261a3a5eecae91886079464b4bd184a6095c634411d83b6024408e8418977b217c150889497632aec0f481f118452e8e2c8870a898f131c2e14b99884e3c8a5c8c05907362d225c4c54521292e0623c8031064d2d2e2a28f429693023c0564adf88ea06a46b04adb8102063c0f2831e9563013c5588bd103ca2ec2567c42d1d6d2afe2168f14956b12240e084d495470eec4994a49836e418a518c48f042a188a512c4211e4e047a50bc4f5122520a614f89a4904b3cc4292848f1fe5206e24d8de28f0b0d1c3c247b59f0e002481047b3989e095462147b182f609f23d7c0eb17151eb607080d910351eae0058f3e8f53037c44f47a7853e037c2c88b808f4b036450b8c1f170103fe14f80fe8f470a6468947a1829230023cfc3011a251e768fc89268f3309545c546418b1e3aac38987110c821b3c7aa47978b46350a3cac33f0f091e4e02391ba8f1708bc49b4783877e0d847a68f148efb03ac7c9477b826a052a3bcc93905ce23823b8c5f31e611dbe0cb90688ecb1d9432d476b836a42423b3c49d02e91d96338909c8ec345c425a474588ea064424d84b48e771584272853a8e6706e484740e9807603a2393c05302e503a608280e88e43127483b86878d0e14ba37ac1dd03c6188c54846c599ae2b640f48c868c5b44e485c81e11935182689c8cc88a6b14d40f581ef03c2309a29ac4d1157e077c56744d183c607b455a44678dae1b64333862d1e3a000404d401d88a2114c29c4017802e0074054445f8b1a354a22bcd1120822d341308b8888870b840a5439d826a0c3c0a283f902950e6624e91ea864305cc6e28692863f138c8448dc503a90b0e16190ca81df0d0c378407395be2b6a01ac609006a30bc0f08c22806b07ac0f28c848043083c1214011806a00441e080210ede0c7c039877907f60edc3b340738022118c233845f08ae03bc039431f8022118c233845f08ae01cc00885350f0600843b7803506420e7429385c7063e1de41ff83f10e4e1c6c3b5431f883e395c7a040ef80421dbc00885350f0600d4190839d0a4e3d043908e691cee1cea039c0ef0ef500865a78011806a00841df8429088e00d401083bf063e) (q (ReplayFast.packedGroup 6 0x1c6a441c425110523a6344840d1cf122466f08b0a9107367c790916290770ffc17f814f0e6d20de24384d4904f0b8c3fb43d99e0e0f623f4c17b03911c76070828123bd01ee03d82f90e3a38744b8471d80f61fa438e80e1106e01ec4138d6f0e161b042c28647023e20e604c8c3312c520de03d8e41136120d6290906c8e3b1c7447f451f92e2147c47f4833846626aa413c07b13491e7e3cf8d2a901b08ac4b147ff80ca0eb454247e985f201ec070916507a22f1a30bc3d10bc2164c870451588520efc78a44178472145217ec61705fa1f542538dd7082e04ea3eecd7d04a11f5617e827c8f232cec5fc83d317fd17f60a78e9080f70ffc1fb807a81f7126407d407b80f617f417c83d101d60bfc0948149201a038470e8b39052a1fa408890c31ef517f617c8f5907a203ac17f81490bfa1f540708281167117f606d82971671053622e87dc80f70ffc1fb807b1b42109440084410d961a443c88e41100d01ee17c807b1eb2036c73b8fb90bf901ee17c91191eb20bfc0a6807b2412090a03dc07b11f51f76230853a8e6f0f4407590128bfb1b0c31f8fef11e901ee03d89c7220246c221ac99d0ffe17f421a87370fb9145628a84c50af11cde40682f912d510d64ce87ff052617f47398f59086a0c1c585822b01320a8c1848ee10d1510d64d08f45133d101e21a8f1b075a0cec31d86a7080e1cda320c42701b21902149c29307f239ca38ec13f1d210a4e4cd87ff133a1c742fe8293101a3d6c4d082e31775203671188f88e3b1ffc4ce85fd052639cc406896b05463c3c41385ad0e39209e11982a3179201941fa89fe901b25ac2fe82f90fbb268465388f88f4b149c71d4293933a1ffc4cd82931d8239ca149c99d133e03fc72b897b13361ffc2e385ad01fe0a8c14988f91c96053c38ec70507ea261a2dac3b90b6a1a8430346c982520514890460780ca3ae22fec0ff12f50f961f28f648ab701bc5e7451d85aa3002285c29b1fb5103e20984150599049620784130bf903fe73983f901fe049473984290a16387c2ea82d71b96214c2ff920906ee3a14476450b81fe39cc092850b07ee39ec48e450b81fe39cc0928fe11c62142c73d89c307ea1f7448d89211226247c48291e30df61b3c72a85b51e8244d448b450b81fe39cc51b88f881ff39cc0928fe107ea0fdc214812901fe0fe42ea82d71b9617fc90483a7077e0ddc5858ab30132231436488c681ff39cc1fc8e73024a3f841fb8e3101fe1f1c46288c9118e232c2d6850b1e821c743678f6c8a17149c2949123116d03fe73983f7133a1ffc73981251fc20fd4718882701e628845028a0b095616b406c829f1dfe03fa092ce730286050428583f71fa638c470182ff1ce6050c214850b07920fd471887a511d23f4c1fb855b140e231c41b89fb084e044404c80f3024a1474324455b910639cc0a1850b1c623f4c1fb855b0c0e20e441a880c8c0f03ac74e86068f4b146c11d847795ea15d450b836108ed156e739850b079238c41fa8fd307ee050c21482ff0f4a23a42ad883910761c5621387290b1e1c52413c9ff1e8a27f23d2c2eb05aa146c11d8fa715ea15d42bc8a1719b20d842a0455b813230d2285ce730a16270473987a505ae142c0a1855b07ee20da2adc0eb2029147631f80d91d01142e3d282d71ce610a42ea85ff0a1648241fa851d0282050c03b88270ab61f1c46288ad1d4e13d444848278b6e246c75388328ab70bfc0a1920911d202642ad8c351b99156e17f8143241223a416b84290baa17fc28584f907ea14747538ec1101a37644138e9b09560ee4379855a9d830fd44b584f5130d3a9e2db82d70baa17f417585a5049a047416449c187ee231a41acf0910751e963d28e7307ee26723d2ce7302863a9c3d287c7118a224427a83f511591e96739814102861e9448d883514091e96739814301d63a9c2db814100ee1e941fa88328f4b16dc0a185a3028238c474e8839053e27043d24e9d82223a746c08a2110193a9e4418e731d5a16dc0a081431c06267c0a18a210ffd20d651088349d3b288441d4e8581322aca636c2f10625285e2bc838118da0e1a364c8ad09563a12065c11f0d92032a419c833120a285c48e4e9599b60c3c6954e858f8e214c4568b31116d39ce03b89989c07214c3ee8921123e3d1448e4833906605043ee4bf188423ed24aec09904563ba2295c57515ea11de1b18540887f16b48b6407780ee220a091c52b08ed01de03b812317e210fa283c50723b110fe70183ff12ba0be421f4e7185320c2221fc43f1341257617c897b1342267473b85ad0d861b2c14c86cf0d2239142de895d1c9f16146194e0387fe380a716c1e719dd30ce16c8c329c0725ec70189a1133a37ec72d4e039eb223e26fdc2e312d52fc6091807717e20ffc4bd82f9133a3b7c4d04bf192f625ac28f80b10d7e39da5c2c14b1801282667b8991840a359232ac3bb0ca9048e03b905511f204441ff89910842048c5c28a0905aa39dc3608647024a02644ae4a0985f2168c5048a0b0b1e350a5c2c1231e2e2682091c123087f267c2e38ebb1339048e08884211fa6266c1dd843f0d821b0c32386cf133a16b409184ab07fa261a4c8c99107fe25ac4d091ef133e450c4ce4991a0aa23e4830896a80ef220c03b8dfb087628ac6fd87ff00ee264472b4a2b829e392a4c8c97b1dc6) (ReplayFast.packedGroup 6 0x2e92379c14101f20fb46ac80fe8da316b45e145c98b920fdc28c463d800e260a2e4c2690b9218f2342c24d1e1518f600389f913ee17f62c780d917321bf431e8f548b93001c4c08f451305170616d85bf8b360f3a2dec00712fd09a613487088ab33abc4204523800e2602134c52304d2200482a88fa8a4709a428cc00712f90f3e3be80fe872f0a1c7a442e9800e2612134c11305aa09a43e98143180109a60a08c0082270fe403dc7f9000f044c03d800701f20bfc094814905d101ee03d8397000d03c6397833280f701ec08988fb1eb609a203dc007022601ec1e780f08a1303ac06d8b8a89d305245fb43cf82260bfc00380f9145503c6003811301e226a2134c007022613a44d34007800e09a408983ce880740a43d943cf85fe052c890430582962fda174d121000d09a618282690806001c14c8e770d961a440038e71044e3bdc2d68f490a320bdc78c82e923f61b0c3678f9f0b0a160c2df84a908420bfc11591a5079e258c8d043cf80220284406910f1a2614242bc902b0ae60e9c4cb8527079d142610a87e90a110ba60038e770d861b3c7cf85850d961a442d68f491dee39c421082e9234a1e2c8bc892f0b7a24ca28cc007053239dc36586911c8a001c73b86c30d9e3e7c2c284210b5a146417189551e923bdc8d28dfb12e616f44b745199cba39da201c269060a044c00385ad05323d241f98998860733141e98ccc838f2ea40428fc9038d0ba6117891c84d30c0c20182f9000e39dc365869105d209a473842e99cee1b2c348800705d2443473842e99e320bdc08c82e90baa0b64167851900ba1cfc5a4451985ee09f2174c26b1cee1b0c36786c11c86001c210812911ea1e043bf89b505d20a647558e930b1e1a142e585c90b5e170428c85e488073d64201451988de1b42201c3030a3239dc365869104d2100a28cc0071cee1b2c34884030a461b0c36788f5221a0c0416c851912ea16c48838eb30b0a1de44d045239cee1b0c367800712ea44fc4da44039ce2001a181c4030605099e005826688070be408989a88607001c14c811312da044c181911906121a3436780070b62268c7478989000e16c40898f4907de2662181c00708060a64089896d06060b7c75e80a1000e044c2d889a902261db40088119000e3d244cc8f5b134e148c37d86fd0d4e390c1f7911f1312290c90589928a473a4c0034403822625b408989a908063d6c4d344038d1a1b3c89f800687af0fbc3fd43058ab20f5c1828e770d82191c21086f287af0c1400381130a461fd43ef8099045604441728ee9225a100c1eb430582260bfc0a78e4b060a39dc36586910a46209c89687f2860b001c08982ff029e148c3fa80990456392c8ad880f1c8e100c18245598ab239dc3608647084217f4379c6f3225204443e946f38a461fca2fec11305fe17f440443bd8a520ef22dec2d90a321de2291c523000e044c17f81291bdd148e29182d90f46001a2acc1131001148e08982ff029e001c2918e4b0fa5148e3fb88012286201a282c01d0f050e46255839087af43b434442938a0a17e2134c233135d099e1b28f7884b304cc76642498a0e0e020fac7070b79057e07587b28227001c14c83ed07ae044c2a18293222a20bc769411387f2001c14c83ed07ae03ac21a842501c2164476982691d5e3b0c13386b70d6600bc20681130132092432787111d5622442ac852302be2df45bf847b0a061b8437286710cbe42743548b55045e07d412c455982be03ac2d18748872314a42ac86f30d4e39541c8496b9fc60b3a4b1c2d91a25257624e852e9247063c8f547f185fe1fc2490c46f17111d960f3876489a307bc268432988e60ca248fc54b212524769038006922f06748dc48ff80562b7a3b4c02d0ed11d7623a875c91eb396c003489f81fe227a1ebc5b707ad23a601391aa9077023c5ef4633833a18ca355c2330d5520e624c8b4a90670eb45984729884e1ca2406c2dd1a251c761c787208c83154c69d44e9800e0a8c2c7864101b210345cc8e9f1831001e1eb8007133a0fb438e83f309d11c761eb8007133916562ed8eee8a3f30e46678253198513a638e851f09d20f5c2ca88ff1dc626ca28fc4e90e3a0be473b86bf01620f5c28f459d8b3a361a38ec3d705fe053c7258d6d17ed16561eb880489d30f5c4d2439788420e5a1f4cac9148901ee49180d9052e23a403d43d787ee001c1f88e72872f39dc90680d9052e1b2c51287190d224802183c5671a7104b62778f2e81e3036414b839700f74534724830307d23b5a030c4e90a49001e03d8007107220ec2128fbf025a018447a400780f620ec003871d11fe20e441d8ef912e1001e0788839107620143b98297000e26ac18383f5101a262c0328bc881e30f5c03d883910761c747df80f087af20ec4d8807b1076171c38d880480c3018441940f1924a3be44e54061860e26c2003c29701c21094119911517923754345806500c203c432384bb023e458c1eb8595000d20e648b8d6f0d82191c41d80e11c8238f408f89b10b0a20e248dc09912c9245e41d89a480f720ec03d89b292270aac1588278920b3c243fb48e985ca23ea1cbc2e312d90d7e0f88aaa82470eb4799839706be048a182c2e31dd223a418248f98022008a47ac11105ca23d2096c2e501c204b23c1c4290f0523d64ae8b0a90770fdc41d48ed8b8e))) (q (q (ReplayFast.packedGroup 6 0x452c5548c7b1a7612940db90ad03fa32943aa87fa92c72a0466d899f1382336c62d81a106ee0df469c8d33068a1bc40ee8d650172258a4cfca8119b6267c4e0c0bf15f1267e66d8a81133e26860628d38933f336c69f8c5b08f607b4540802b03421aa43328621239e3504331869b0cb619c41b88d33064e2aa419f8d3b133e26844e08b250eaa386465249c198b6336c0f6839b16160f324d0ccdb1a7e316c23d81ed0056068435486650c42473c6a086630d360dc46998aa91a76128c4cf821d0e0e02e4592499f8a86158c28084dd1a812676317865f0fd11e1e6528c010f0e1e7c11a499ba3462b2a4cccc7b1327066c689498f8362344a4c4c1991a251ebe2b187ae8e430aec67e46ed88ea34e45928d410a960e3c2718d7f0dda1b6c3bc84990e4212d463d833f037230f24c3c47509361d1436b86d90cce19740bb80011ac1261683d80031ac125ae7fa865b0cce19c489d8e0718f62c940de874692c7468c592494b9a7624be0d68d12924b00e484f491d88a2060a48dc49b096a1af433748f58a8a41e2413c33f08f22e040f7869b018620a405a86e71a720204592882719492246247820b14a920be0f98f3a905300c44fa8326904f0d6c5c88d3b101b24846a047fb9bae2c923fac343064d1fa662d81630fbf067c68947b9836a42123d7c4a303863c1238ac08100fe1c5465247a3871e22ea3c5c2f910f51e062d681f48eff0d4c6994779834e344a39fc1a51a251cde3dc806510c51ca6122830f12911c6e6a08b911649113669987691a71073e33386711fce073c0e88b25000a113427181771a82418c63d44a1837e070437940578942015c0bb4715a0b62c92383c39b1b2d12c685084b08de73eb469d46d1846621f2359d09711191a2640b80670fd5028e05188808cb344dc3e6464b82c6316a324d08718f518de78f86888b33344c62d91f9034a421c54045199b8241ea284c45508c214921a5c0650d4218fc1a5435f84a633f2149cbfd06be2eba134c1dd048507ae01c8be8822709a408980f9018e03645c587ab03ba3d2c38340c7818e0b5c13480c7022614240f580ff1c82269a0f5c3f104d2044c07c80d9018e0a4c0f585090a3107ae39f81ea8a3320a408941eb83ba2e0c66787ab03d6313c3978d670496076c643450981b203e41f680ff01d62e0c14f83f70b462e942c9873706222dc40ee85a31236183c54f822d1f423fc45068489079215e216dc2b1186d0a4e06382d70226031c16d80ff0526142414289c91f7e271a284c11301f20b6c0758cb683d707b40f581df1a4e2bbc64e82b917c90b6e1f88113018e0a4c3bf826903ba044c06c80f901322e0c57787ab1e950a4e1fb86f307da03fc16b80f901d603642d187a705263efc492859913950a4e32c8617141d031e089826905b614641fb850901b2001c0638293053e243404c80f3023e192431f8e810e290a4e06380f90ef20fb421a8099154d031e0ee82dd0856175406c80f9000e313478c82f70232028462b86d105360a7c34289470f62026408f86490c961acc31b83ed086a458c2c280c7052627ba063c007018e0ee438a46d181b203e400383ed086a1b4404c811f0c9218fc08180650e2b0fd44ea4509800e27dc00380991d860fb44f442db822614641fb80d901f21c6c1f68bc682270b6c284811304d207742cd80ff01c20b5c04c85c082271c543948509022604441f980ff1d5e269216dc72907fe0b6a38ac7810e510b6e08989a704d21ca408982db0e2a1e0608988fb20aa142238ac71513491ca608988008b832be42e08b8a8a131464089c50902251c1e04c8af88a131c1c1fc85088e0f0fe41f683f701fe168c07580e1174a1c062c98fbd108119360688f768c8b193439445c9875a2c8216dc9a907f20b6a2e0c0191eed16fe16b85be85b70fdc17482db0a130fb416b83ce85b7210c422858f07da168c64180eb174909a6384870105b6172428480f904d217044d342698e0209a416d85c90c8a142438389a68efb386c7964707934a03647278eb08e0309a416d85c90a12390451080ff07e22692284c3ed05aa1422322c26905b626a432292091369196614f82851399191606c81110e02192431f80f31d020fd44c745c984d20b6c28c83f701f2001c1f684351dd6260216dc2db07fe191216dc2db134a172413486591e5203fa32cc3f30c8b0b6c40045998222166474d86451db1172628c82db8cb20b6a2ccc2e71ff10b6e13481130b9216641fb811302220b6c2acc3ed01fd0b6e16d85588b93044c40485999616050c28e42db8b261934772426984d21724383877d11f609a42e487070efa1c2407c82db079e16641f882f105b6344c189829b053e08dc4a5459985b603e42df82db01b203e43bf859901d62df22ccc42f05b60364176811917161664736477f853e2942284c0f90a111df607c8b0b05b60fb41e7470784d2172438385188ef3001c1fb890d0da20fb4485476d80ca018c49f4707800e255c16c80f907da03ac07c80d90e0e2df414f85228a5325fc29489788e3703e414f8d6c8e0f0fc43d746fb89de25aa2e4c2690b921bec4d3870704d2172437d871a8e7f0c445fb471b9352171c38d871187e203fa1a5c34b1d011c1e13485c90df6269c2fe89a48a13142407f46fb87ee1bea37ec2d51f8d1bee06c86f301f20fb407585a3183e) (ReplayFast.packedGroup 6 0x316c23d84dd042e329413a8c7b093a0e7c59291f91bc50e7e23d80590e8e249419f83551a7234cc8e680370c860c9a13ace0511ea2c9469c8e071b56473210bc0391b3107fe62d847b1a82085c57c81ff18f60134702827381662c9210bc47b1a8201340358ca5031631ec0ffc051031e12745d38176831738145928e070cea197c39f813080d701340fb8872809b336c2228d3903fe34ec0c5804d00d609d466d855706fa1d2c6998189036a11cc1a18c7b093612d436b86d90cce1a5c0bb8001064d07fe10b818b809a282462d8cdb031634ec0d184451a72127c026418b98b601340ff84e5088a128c2ae818b03ba33dc6b28f3b06da0e7c29d418b99b601ac02681ff088a34e41398ca504ea336c28c8c7b03161574251837d007234cc0b186f10cb60cfc8039105164a0ffc7ae4273888a34e4026827319b51466251872c83ff111469c804d00d6336c6a0854f03fe0774504803d091e05b40c481b518f609cc6528bd309c616ca139c20504e907fe2228d3919b635042a7804d00d609cc10b8d3b03fe3294271827506fa1d2c6998189036a0d0c239891b18f507fe2228d4104e6085c2bb804d1a72336c2a781ff10e9085e2228d39009a01ac66d90a5042e09d2139c4451a72013466d8c5b04e634ec0d1849f81862be41be80ef81de34ca139cc5b088a34e466d8273089f02f45924273888a34e466d8d41009a01ac1398c7b0316030c57c837d040a34cc65286f1067e25aa139c27300d51116026837715f2336c56b804d088a07741bb899b19b51116026844f00d600f41bb8af906de34cc0188cdb088a35042af834d1a7611cc24f8ca50102026c414862f067e18743dc8c7b0ede2c941cd8f5d07f20f3224fc06b088a3504026837715f20d0466d4445809a113c1bb8af906de34cc018837306ce127c65281ff0586111224fc0810a32026a227c04d06ee0dbc6998cdb19ee26742278d41009a0ddc67b8af906de34cc018806b19b602d404d8b2501022e44652444f809a0ddc67b8c5b15f20dbc699803100d6336c2278d3b034615343ae86630cba18c433d80b501362c940408786889f01341bb8cf718b62be41b78d33006201ac66d87e90cb6198c3338631016a026c592800504e631ec0c5906e84e706f48ea404d99b6013469c827304eb030c57c4273809a34e469f86b91a7611bc66d855304e601ac13a87b918f6065c24d844f017a1a7c5928ca503fa3cea13ac6b9009a15e469c8cdb1a7e34ec2a9827300d6350426e849f03ba398413a8c7b032e16ce38e852d97522c9213acd411a7206d43a18274893f34fc6a084dd009a1ae42bc8d3919b634ec2a9806b04e6127c49086e10d9a14b463d819712ba0eb441c452d80b2350401e81b500ea0cfc3cb404d9a7e1ae469d846f19b6154c139806b00aa2be40f7804d1a821ee463d819709361a7c652834197222b5a026cd3f00d609cc35c805515f20d0466d81ef1a76154c26e849912421b8433386710d9a14b463d81970ede44ec4ae8177164a32941c6804d169114b601e805b036a01d21a0c06b19b6209c3bf40559a7e34ec1b880550682113e0ee8e191cc10d062378cdb0aa61ee463d819709361a7c65282e383fa386202acd331a7e34ec66d8a11142635043d78c7b0dee065c0a9849909ba0c742378553107224841a086e10dca188433386cd089e1b6c33f876702ee14b42d985cd096608d417180551f1e3cda3d7c03d1a7e336c02d81b500ea0cfc3cb86f783ba1bdc7304797925e20e238dc05900e91ae603582730386336c8478c7b032601ac13981c310b90d361ad87ae8327064c689427399b60d3413985791a7e34e42aa88868d3f13842f5ce530cdd12a625384f1030e0be429c434d9a7e336c1398d390aaa316c0f6847b069a31ec0c584a9194a000e27085010dc21b94338865f213a000c35444a999b601ac1afcd13031607b41af86a902c600cc699826117160d542f58d4286bf07b432d86650cce188422490811a560aec1af449f9a8234e413acb2522fe1e8a139cd3f19b6316c0f6827315f20894017827518f60d3469d855303461d7482c866309ba13843188d41194a026c03e8dae84eb00bc66d81ed08f601ac0c586a90cb61994338862117b209d21a6cb0700d509d605a91cf0e363292139cd3f19b6316c0f6847b00d60dc4699803700ae34ec2a981a30d5233e433283d10c421af42248503096617842db858d0f2d015e62d80371a7e336c0f6847b095223d463d818b0d521bc432d86650cce18848e78d4100ae41cc6524057874e017c5088a1317222c94029907500ae05cc24f834d0d3e1ae413a82730e431c8469548f580b606f4492406b80d62a0466d89a10f3f0ddc4e0406b9502336c03589c0835f129c278839b024e0be42a0406b9a7e258c66d806b03ba398470c8d411cc634cc23c8a81180634ec0d782599f5a2aa48b888f480d7336c54089a11a7e258c540806b19b6010c12c444599b61e7c189895684b302e47c38b2480d70dc4699847912c62a0466d81fd194a13840358d3b0aa61a64554406b92c6336c54087fb1a820dc469983750946158c4b18a81005a11e466d80b918022c94524839b18f601440ca8445067e0fd4193869d0c5201ac07c8259028d111666d8a8101722c941cd8c010ac611141e647fb86e234cc23c91cf0dc21b9433386711b6e)) (q (ReplayFast.packedGroup 6 0x12241d28ca503d20204013844486570c74026859900d50c76026806b019a31ec0388af90946159469f831d18b612240e08ab5074a3294195851995020d341aa83848657009c195862f06ad0e960f984f119450d5e04081e901350cae19f8db71702030469983511a710c76026806b019a31ec0388af90946159469f81f1005e479c33186310a9e026c652807f1b2e2c941cd8abf1a720e140609045150101c669f874f0b321d3c62d80e9194a079c23d84a30aca01c459290070cb604c40b18a811a6607141aa883680e31d3c62d85651a2607fc54081c50072016487d8071124e091409e894883ff417c32d866703af0144600839d1a5609bc0b940e989e20e7a066c06b094601342b290871c0a06ec54081831862114c244853b06c241746c4835707fe166439b406b809a35040ff806b11222a040668d3b01d231ec0ce80ef15f212e4699815186de030469c40ef89322a041bb837d1a7234cc7d6854b08e61d8455440e9809a07fc03588911502082c0d9874b15f203042e68d3881af075c33489892111033603581ff009a082c8fa406b83fe35040268c5b00d603bc69d83a518f60334592905b194a079457c837706fa127c69c8d330d36152c1a186dd0e89033662d80ef1a760e9463d819102a207fc6a0804d00a641dc3348697093e2be438a802f06f602dc69c8c0106de34cc18e832b0c360f4406680d701d22e2a24fc47506ee0df469c8d33006e1fd21d2cd4101de34ec24c8c5b08ea01ac0ff804d074a32940f28af906ee0df469c8d330a9600dc1a183270d2a1a6c36686dd123e12d4592851918950e960778d3b18b6127c0ff8d41009a416c592820501222be41bd81b9074a173469c838f0ef221922e6c56d04810dee0598a8081df01ac62d849f03fe3504026856b01de31ec1bd8ca503ca2be41bb837d1a7234cc2c58a810b830714120458b890200dc0c78051068a46ac837437b809a07fc82d8b2506f62be405980b7150234e460081c506b6042c03c437b840a07fa077c4830ad606ec03ec4a5186101ae62d81ff00d634ec23a807d194a0dec63d819101de2be42c3c54f2012415a077c37706fa03bc69c437b83fe161c5408d4109c6127c026837b06ee146401c86ed013d161e47f86630c621a6c2a78aa90b0d01f662d806b093e01f40ff45879a6615ee1be8af880fb316c69d8475040a370c57c807d005e026c317865f0ef23582035cc5b093e07fc026856b00d615ec0c4824086f72be438a837a8af732946a08927038a06ec5408c7b15b6422457c866906fa19740b18d3280d7013462d849f00d61ccc0e2879c80d707fc026905b164a2a0403584ff81662be224fc1ff1a8201340ee821103f22be4652871509c60dee6dc854e83ff35040268d3f03fe07741bd849f194a079c3758c5a893f077469f849f037e429452a8dbd1b6a34ec229846d092631ec6998dff1a860c7459280531326054c2a2849909ba41bc91086690da6187c2c384fe893f34fc62d81f1042e2be2231c05308f61374837866908c634cc24f83710a8e34e2231c697093a054418e832b0c3e0f442c5857b1cbe350a1bdc1ff03ba350469f804d15020dec2318ca503d22be43a78d3b08de15142e0898f04b117063a78d3b1b6a0dc40d98d3918f60d243194463950234fc0268dbd18f6118c69d846f033a398c12c4463809a1d3c0e08db5070a15bc120437b950207fc0ee8d411a7e137462d847b03e22be41bd8c7b031e118c69d85450abb096424fc3711da234e438e8b2488c734fc0ff81e7194a07c457c81dd08b70224689826104a6097c6a18cfd171612142bf8d63058a0b1c0ad809103b6004420c845b1eae10b47dd43759da2022468983751a7234fc6998769068a1a747a5862900522e2a1bacdff08c6118422d84530122056c044856f06ea090c161812d062a027c004808c86f734fc0ff8c5b03ce32940f88af908f62a040ee8d41093e34ec62584990a8a0dec592825906e234e48bf85710f45096654082591a650dee69d8af90112076c2298d95012201745a486ef0cae38fc17b81191a263adc166842d06f63eec2e08d331a863c348f6449f83fe077469f81e7194a07c457c8089009a076c22d84531a8238140dd8b251cea30c42b78d39071e22020ffcd411a7e137402681ff1a7612642a289210dc219c4366849f0aba2a042e68c7b0c863294703907b0a5e2c94040838d00b2408457c4643837e07cc4c989268b9b00f40df8dbd00b632947038b251a4616ce1fe80748abb127c6a089210dce18c43728db70dc2199c5548d330aba1b7c63d455d809a06cc6de8db5194a082457c8081004e026a24fcd4112421b9c31886e50cbe1b843388667009a316c47f8a81093e32947038b250a9e2be428c8c7b032244ea2a7c02f1be114660dc8059204245ac3a3449f92421b9432f8c5b11fe2a0437086670a8a1374026849f18f606448f3907715f22c940fb8ba8893f316c47f8a81009a06e4709839f15f21de482c439f83ee3eba0ffcd3f03fe0e7c5648a80873f01343a78af9004e127c0e08dbd03e631ec4c4892683ff34fc6a0804d18b607fc540827515f200bc1cf849f9dce3292222ce6501350e7e62d804d1a8234fc0ff8a8104ea2be40178733073e2c9403f809b0c5e197c8fc91e6873f071402c8b4922d601d403c8f510ade0ffc8794275838a) (ReplayFast.packedGroup 6 0x3244a48e95061e344c137827d125103265408027000e25144a18bf107761b2c69c86390d3a032440d8d3a81371aa404d85b709b2009c003811715f231ec69f8c5b03e2479c49386610d0609143948d2b1a2609bc15380f907e20f3a04dc4d9022e1aa409b8af918f634fc0138b4703ba07cc65284e102e62a04250803d1a76126c6f18b2500b201d419f88391a82026c69c8551126505ce0f98ca5010207741138051048a252474a8d1304de42746e28172826f31ec26c811715f234fc62d81f1124e088c8f3865b0cce198c34d86a9089a2a041228729129234ac6898e0104de35043938b2517220164047808d015204dc269cf511a4511364938c5b08f631ec02887291a56344c700826f1a82248c78e8727092e34ec59284d30e0e121c22646a9822e136457c80270d52009c003892a8d5308ec5a344d998f647e44c48a811a26066c5648d3a8943122487984a109b22f6c69c8d4106aa32942a386ff1a651a7601e834d06b60f3438d8e748d2f1e4407f46878bfe09d62088f60822f09d408b81f70481152e2188c84848f2514003886a83a727ac00388cc822f09d40498227004e34fc63d8ca509c2091c120820918b61ca40e980a1022e24c42108aa32075045e0c78191150234ec08b874700e245aa0e9cc7b1a5608240ee8b2503a619d430e91f90a961c9a123cc7b004e024c113824703ba082462d91f9000e25144a18421077640ec51290070066196c354427584ea31ec0748d411a7e02240fb8fc9013e316c022803908f634cc540818f04b234ec2b7858b1a7109d613a8c7b041236d4699874f1a7634fc7e48001097215c454083c7187909d613a85651a7e19fe0008d3a84eb09d411d8d3f194a316c0f3879c84eb009c69f8c7b194a316c6a0800703ce24ac0c78191150209d469d466992fa195e00388848c9312246ee464396ae2d340f38b868c5f326468781e7188918a6314862f1a1a063462a463580ba408230fc61f1a6118ce3198d2f069229ea319c343068a29fa317c62f0c5117662ec8d368c631cc43f8829b104118be0cd8191188911d624d84750966407c82b462ba26224021e1c7470786471a314cc79182e069c638461f98a2079c64f45d99942079c62945cd893612ca2e0c0bb1631153e3e8806511691276368888683af12740eb44a18912376a1c5c2f90715127e2288540893b031405f8af2805f00bc53e80bd1445120601e90ae8147028c42443a59666215a183c04300960e220ebca1d01862a120b1c163143a02d45114163817202fc546415189ba1c7203fc065140101ae6e7914a806f120401b832722e21d12026c47b1b6604c2017c0c501722c82015c49d0d0e4222013c04d00d6009c01588910416123c54091f51a7600bc0c4819d02da31ec0049082805f0134013802b11222a040178af902a2013403580270056082c4488a8123ea34ec183844518f500be4488a8106fa1d3c3a58d331a7606cc2508473005a2aa463d8d130d2a1a6c34e8051093618d2015c06b009a166462d802700d601340158a8100fe34e40eb8ca5074a2be401781e50a9e18bc32f8d6102c611d46998d3b038a0d546f543a5a10e31ec62d8211074a2c942e08d3b0936127c8da8da88b8315842e043a584222ea20ebc027009a416c1028b25016e2be203fc02700d601341b7837706e634cc57c807f194a07942a7900902c501fe272856103f204742ea85db003a1492015cc5b009a009c02f83a518f601fc69c85cd194a00ac57c81e50a9e18bc315861d200e075a015c02b06fa34cc2408345064e1a5433380bb03af2c940eb8d128b9b009c026905b040a033203fc05f18b6009c1b783771a662be4240807f194a07942a7900920bd01fe013837715f2013482d807e874b017c035802709ca01342b084a70e7614e41b083a520ba0be40c343a5804e01ac1bb85d9019b2be403fc37b1649009e035804d019a34ec03f802707490d5e2808dbb06ad01fe03f804d00d634fc0668d3b00022be423780271502421c0df803d18f6126c04d8d39070a154424a8db517b6077465284e11bc6140459286e500b21b6c03a833f0969026e8438c7b037e159c04d8b250b9a329430dc4e103d2378a2e6c1f30481026e2b3839b1d4647fc12282f5022d009e0668d3b013631ec026806b1a7e000457c8273009a01ac69f80cd1a76000457c802700fe20bc65283570c5e187436f409b809a01ac69f80cd1a76000457c807f0366418c139407f819a34ec035804d18b601fc62581910c9101fe026806b1a7e033469d800115f200bc0f891e70cb6198c33386310136001403f8b250a7634e40608a811802421c1ce8c7b1a563c742a5c26f1a2514ee2b38ea31eb247fa000c001131e0e965409087133100060008c5b041203a4652846f074a2a0484381bf18f636d469982410a86159c69c834308fa14b21d2c00118b608241838c7b0a320e9469c451986e2111625c8d32874b245c36c86971552398c69943078366418c59280bb060e0902000c0e9194a13840f3832b1502421c63d8191210e31ec24d80e9194a079c270846f1bc62c9402c9021073634e42a885010dc21b94333865f0db61aa4259800117ae3c72195c46f11fe198c332869b0c422aa42808d330aa20c761b88d38819b34fc035804d0aca128c0668c7b00e22be418e832b156a1464026806b0312))))) (q (q (q (ReplayFast.packedGroup 6 0x4de2378237047a06244b081e703d2316c57c81bf00860c747c3847d164904ae038809b046e31ec69f81890382071462d8a811a2611ec09b8ca502562be40f891e70166196c59286671e7635041cc8e0104da1c8209bc47b03ce04dc0ff8b248257014469f8e190a9635041ba8463164901c663d8d3f013606240388d3b0936065c66d855304862be40f780b5164a344c013800718021dec0958d2a848701c469d819718f6026c0c48243089a34fc66d855308de126c6528e610d3d090e03881970392026a08bcd3f19b6154c01380071cc2045a0cbcd3f00e234ec63d849b004e001c04d8189032e2be412181bf18b6344c0f891e712ae196c11c82230cce116c2a285511a8234e45c890751649116e8f386650c4207c4237847503a616e482c850309be38aa121c19715f231ec0388d3b093634fc04d81891502116c25a85430a8a15446a08d390486329430d8b251d46472c8ff42438a8607cc12144b5804e001c25a8ca503e602644ab44b5804e001c0f489570472054a22dc19715f201c469d8c7b1a7e026c0c48c5b03e2479c33286210d7a02cc48b8b251a7214ec406419780e234ec01380071a7e026c0cb81bf0072366462d8ca503ce255c11c80011a8215140a9431d95023eb41a4831c832f34ec63d81970a8a00046a0419782a611bc0c482390002350426e855c80e3009c0038d3f0136065c26584bf00e2336c25a85490aaa350469c845b15f207bc4ab82250442070c383816288b734fc0388cdb096a155469c85491a82026c0cb84cf0996116c0e18a8109b23f0459244d98172336a25ac09b032e132c0a94197804e001c69f809b00e2336c0cb8af903de255c11284b383860c9e05f8a80832f01c466d8d3f0136065c2a185490aaa350469c84a306e234cc23c845b03862a04351802d067e02e45928707194a3984270832720e21a5222dc3711a66128c66d8027000e34fc62d81ed12ae08743838b2500af02e402b8a80832f31ec0cb835f83862a040c4844d00a2336c01380071a7e398411a867d0cf618743698177889205da0cbcd3f18f6336c0a88b25004e001c0c48c5b03da255c10e80c506be2a02062c1ed004e001c0358d41018a34e42b1819682a306240a88c5b0386064e05c8a8082a3009c00381ed046a19f433d861d0da6112483a407198f6009c0038d3f013606240e081c518b62a04689807115f207c48f389570cb608e4111866701662c940608d39032e35047008d2b0ef63002038c0710a86054465281f70485054604d8c7b02a234fc0e08c5b08f6344c0e28a810312079c0ff41518382316c0e28a811a7e06245928137194a07dc22d413783ce064a038c09318f6026c0e28a8100a2089c013800702a22c9409b81d3084201c481d89d1076245ac4ee4137810a071454081c1004e001c69f8189047215bc4ab8f871e960dd4022813682a3026c63d8d3f0312054c2b785651a7205446a0444f9646078c58a40f180860064078444d811207f47e443cf8b82334a1adc3470e462aa204bc5cf012d0d0604c8886854f08247e4419789461c1a0c9d0070cb604c20b6caab01662c320a9c5bd110d04de31785d90c3e190c1a2876920a600a204dc09b1a7e31ec66d8137032634ec0cb8153054e00f40b6892706822be4110835b016a2c945c8871b1a820cfc41c435b99b62be40618d388683336c69d8197124e04dc69f855302a60a9c237805503fa34e4652834109c20cfc48d416d813631ec09b81931a76054c66d8d3f054e00f40ee8e6103de05b47ce8af8854f336c0cb8d3f0aa6009c0038c5b03da249c1128987046a0cfc33e87470c3a1dbc592415399b6065c24d8a81054e0d6c4e08197124e014469f85530eb611bc24d8153008607f48718ca50bf6350c270866f12a21b54910435b99b634fc0ee8e6103de0d4657c8f9d21550a9e5408d3f19b6154c1e789a08327026c63d813719b634fc0c982a715020d4449985550a9234e41a68d4086a30a9c5408d3f19b605cc0c9892718b608941a88d3906e2015c699435182e60d0419f83550de234ca153c137004e336c69f82a71382031469c800702e6064c0358d410c920d44699802d08f20cfc49381fd194a0c9c0e78694854f34fc66d817303260a9c493406b8a9201aa153ccdb1a7e316c10e81310cb6199c8a580b91a82031459284a30e0e34e209bccdb1a7e150c09b85b7054e34ec2bc8573093611bc0cb8b0909662c9436b86670ce20d6c25a8b9100aa32945ec8af886b71b7c54042a799b634fc0138007099205cc0c98927054e2a041ad8563089a2b24112444d9a72336c1a0c747089d0a9e0c982a6826f150c66d8d3f026e34ec2bc8573032e113425a805515f207bc4938341044112d666d81971a7e009c0038c5b03da249c10e8b91164a12866e7876e889b04dc66d8a81138215e428c8d3a879f2a0469f846f19b6316c0f688ff124e199411286bd096a0dc47d6413799b634fc0138007026e0a9c540835b0ac634e405e8b251a7e336c0b984a309ae34cc564892718b60894378833f0e8d0d6e69f8cdb02e6249c2a18027000e15d46a0835b23ae2c9438d8747007a0892153c1730a8601ac6a08563134105ce0ee81ef03da2be48568c5a826f064c66d41179b9e1b7a064c1dd013d026e35484d9022e2be463d8d3f004e089c04d8b4703ba07cc0b98ca509c2) (q (ReplayFast.packedGroup 6 0x2c940c984a700b6061c17c81c280e3004c01380071a7e336c6a0854912fe34fc0098cdb1a821524035818918b607b40138007000a15cc0de8a810dd204c2035cc5b1a7e004c66d81ed000a01f4493822500d6336c0388d410a9224ca035ccdb00e201aa03ecc5b0fbe336a038c4a720c62c94848819280d715cc2ba91d511ea015e0c98b248027316c0008005002601ac2538057046e08f41c58e1680af34fc000806b01d22be400284a703722a040dd8d3b00ae385c0b6827280d700140dd8d3b1a7e35042a284dd03120004035905915f101ae0fb819680af062401380070472065c02a8956802700140008013210e418c07480cc8027000462d8d3f1a82004c04d80571a761514499823b124e065c02a4057800a000469f8e050e662c94540805700fa114c1cf84fe80af08ec02b892700ab07c457c4013804e001c04d892a800334fc00280130a86000402a8cdb0aa634ec0db811680ab00040098543194a34fc00281b300aa350484390631502045c5928d3b0256263c493820909fd01560d985430a8a045c69d40018026150c6528027000e34fc0028c5b03ce000466d821d0aaa154c2a489571a7234ec6a08055037a0c4c54084d9164a379417991fe80ab1f7c49340018026150c69f800500aa06ec0dc8d3b150215142a88d411a72000457c80b3164a0e6c2eb4055994a34fc62d81e7000a01c404d8927044601546a0806b0cfd01560098ca51a7e0154002409b98b6026c00240718026150c122405583ce15142a38d3b1a7223d40c58a8080270014038801300aa06cc0da81a199b62a0418d831309b22c940e389c080ab004c0c480711a7e32942708027000e001462d81e708f6068466d81ff1a8201540e6805b0626090e1758eec80ab32940c48d3f03ce13840de805483ff08d433e86790cbe19c44c241cf837a158c4d08a80834306240dc8055809a2a02009c013194a336c7308027000e015469d81a1046a073c33c41a1925e336a02ac0050342045c0098e6119b60684652800503fe08841219063164a02f405c8d391502158c02a4243844215cc2ba84a511ea2a046eb84d9164907fe66d8d3f09c236d4699847903fe418c5928dad0ea907fe6da8d331a7e15cc85686ff15f104ae0f4800115f1004e0028d3f194a01c40d080131266344c08b8d3b036204ac5404117891201f2009c4e1047636d47cc8117002634cc69d8a8115f246a423c81e90d31068669f8ca5000a316c0f381ff19b6087449381a103462a045838d3a83ff01c46528c5b1a7e079c00281ff013624ca0ffc23b124e026e68981a5034e090a038c027000e0014038809b036606dc0da8cdb1cc22a044ab84d904422c940ff8789134107fe2b98152813701c469f8ca509c2009c003800518b6079c4ab8223043a06ec0dc8d3b06562a02038c027000e00140ff807119b639844ab82210136418c59280b9017a2a0469c834d00a9026e0ff8071004e001c73089570442344c013800719b6001404d8945035a06ac121cd3b211e2a0204dcd4119b634fc00285730aea23d43fd8a8080e307fc002809b094e421c8318b251a262a040138007054e25140388242854f2a042b38259817634e204dc1ff004e001c04d897e848706c469d409b804e001c6898005048634ec2b8809b150206c449542439a82009c0038e050ade2c9469c83a3071e25e20ffcd3f194a13840138007000a316c0f38957043a07fc8438a810b3201320ffc027000e329469f8c5b03ce255c10e822308f6138400285011a8234fc0f386e10dca19c432f8e07164a38141228d3b0ae20f0c47f8a80838f017409a90ee83870f048334177826a3ec2017c02f079e29820b6c2f9024d05460b68a3e826f114422990a7030504ae01e805b0b66120208bc1b314aa1144848409b80b600f41ac807480e312246184013854e42ac009891c80d706ec702856521363ab400e853d1b12377202bc1bb211a014e0048bc0800b026c0c480271a7e31ec003807100a6336c002805715f207bc0358d3b0aa61284592883b064d01ae66d8af9031202d459284b31a7e336c57c81ef004e001c62d822523ce3cec32e8d410cf6152411a405798f6015c22681c880af336c69f806b0a8615242aa8d411a72128c3838b2505c6336c1b880571a6503160ee81da80d7336c0c48151164a113462d80c510762a02002c05319b6009c0038d3f013606246528e6109c2001457c90510eca19c462d80bf0cf22a0411a81c30c8100160298e61194a336c63d8d3f013606240028d3b093611bc2a9869e800b014c002821d18f6336c7308071004e001c69f809b0312070c540831309b201ac1768b251a823a8c69c855506bd00160298e6119b6009c0038c7b1a7e026c0c480051a76154c08b84a10a5a2a02002c0531cc2329466d8c7b1a7e026c00285551a720dc4699812b038e2c92095ce61194a062426c90071502196c0e1864a800b13840138007031208d433e86790cf6187433886d303aa00140bb405380e231ec69f809b031208dc0958d3b026e32940cb8af903fe15142a88d411a7214ec592805318b606fc1bd405380a6126c0c4901b23cd07fe0c48237032e2be411e834112c1065e2378e191b323504022803904b104de63d849b046e08f40c481370a8a15446a08d391a26000457c81e90c362c948ff8ea30faa0bd4695826f12a9) (ReplayFast.packedGroup 6 0xad424b81dd054e085410c8cdd1986323c5708c6f1ebe1b8c0408271237d009e0c383f500be0e9c01381a1800e22d43e888dd1182236430382a30d4a1a4488a402787da0fd40038187004d017e1fa818707da001c02f81cf064d017e00381a100be073c45a87d111ba232c46088d905e60a8c88841cf800e009e0d08027039e231a013c0070b5a009c38682a3118a1c1445641a191ae236c46f88b30f9e16d445f41879fc20c740a28d9d014e02340c383c906c20c7c1f68b4f000e10a41fa81a10e9a2374465917722ce16342a784911515068618e8187063e0f241f683f505ba068428d84170f050c7618f83c9000e0fd418e8327916a1f443ff88c0863b0fd400383c9063e0c9c1f6842905ba146c18e81a181d6001c3f881a10fda29e2193c8b30f9e1ffc45f431f87920fb421483f5063e0d846ce80591eba3d7c79e431f80f20b7428d831d847214ac50b42ff870e3d441c28363208a0ce424f857085eb18b401a4027800e1f1c14c802681fb036c07e811e85e70eac74442e790b621441c8884e854f0e0410c838284e7242c00388528343009c0d041fd83fa207a12cc29f103d073e0e788da83ff462c6b641fd853e27ba0fcc4ab1065075e14f87d0839f1f3447688dc838f20b432287d88387256c2d18a771a32030457641c18f4e1f3a0d0c8db0f9a037c30b417382e608cc00382ff01f20a8c364830907ea1a3442786a10c7e06820b9c00705fe05cc3e641bd81ea44ac74b41af800e1f2c00388d9194e215a0d0c2a3034106762c8819c834312ac03283b907cd067606f920e832f0b9c7f6413788460f6206ec2a31c8a1a3431f86cf0d16390c25d858d084638dc7e881371ea617941ea80dd0b5e16ac2e58e9709fa1aea0cac0071119064e71c813682db05b450d418b800e22220c3c007111505ce00386c90f6d05b653a8a5a82c710d444f41378846440a093c0070f7903be1d689de81af163444140cd800e217205dc00710fd009e211858d0e1d00060bb800100520912000c0291502009c00380010176033469c89d1018215ec1ae40cd817634ec0bb8001150200a4013800706ee2be404c89570416316c47f86630d362aa41b78d32817705dc0148027000e02ec69c89d118020ff40a740bb8382316c540816d164a381463d800120b632941bb8af915b635041cd818680532a040008029019a035c2b0856d047a15ac11d8d411a7234ec09389270176416c0b18ca518b6079407740bb81762c92093c0cd0002035c2b58d3b131e2a0206bc0cd00522a0400080d7024e32940b990631c0a058c6a08d3b18b6138c12081dd042223fc57c865b0e2a363a093c4eb03f204dc292843100e1035e06680291502009c0008189037606cc69d8c5b02e6416c65280d71a82064c2718af90e2a02646fe88fe81af000408b81271c2903360d080299502000463d8029019a15842b6823d0ad6350469c8d3b01762c9482d8ca5031606bc57c40cd805231ec540800119b606540668d3b01ae350405f80ee81af2a040148cdb0002157c4d040cd800215a44d0402998f62a04000802902ee033469d819d01ae35040b68b2520b632940c580ef81de2be20c5c19d00021c5456d831f18b607746da844481af2a040ce8173031600041cd8241079a0dbc0ee820b067e34cc3788c5a819b05dc0148a8118f600040b9905b194a03346a084e3032e34e40d78af90e2a035a0d7c0010e9608447c38c5b008a162c69941978002416c652837715f22b6c62d820b0481033600080cd187d05b60b68258830f128c39d402998f62a040138001031205cc0bb905b194a00a469d81871a82064c57c871501320c7a0c9c0ef0001061e540817302ee00a469d8001046e31ec0c3818b9a72000425c8d3306fa030457c4187a3fe3a8c1cd91c912be1cea014c00120b6329411b818918f601440e08d1318b6061c6a0908915b619b457c8627010a3d2c1be8377171634cc69c83450051061e33991ef156d05de5408cdb13422a0466d879f000105ce5928a8104b22c94540816d80020ddc27f4163836604ae1058ffa824f1394253853905e6049a04dc6330135045e2728e08805b00b419440e993de001c46a40cd87f637aa04dcd3514fa0d1c696407d813601f4066409b81362a32066cb19016e334a038c4eb00e1026e56c80bd15e501f606180b5164101c62ea811c80d72a5c57883d315ed015e0eb8a6115b20304669401389163f12002c0eb0d2d00060028001002636f466d8057036a2a0403582e3138101ae009800500ae00046de8cdb036a2a04035831b062602e40bb8b2480d7004c0028057036e34ec69f80011b7a15cc66d85530b7a009a02bc0050002004c6de806b00ae3f1c84d4057800a004c0008dbd19b634fc6a0854900ae24cc0028001002636f466d8071164a47544a5407180260004002807103fa2be46de80b519b501c66de8cdb0e862c9405a835080af36f466d857323aa2b2402b406b9b7a336c03584a720c61dac171816280d736f466d8027000e34fc6a0854912fe34fc6de8cdb004e001c2b991d502e62c944ab81fd016a2be2009c001000a004c03580710136129c03e90db1c2d026e035818918b634fc0098cdb004e35042a481ed08f6001c11a867b0da6473a038c06b0026336c000800500e2129c03e8e17095205b402d805680fb336c0e78579035e))) (q (q (ReplayFast.packedGroup 6 0x38cc3678f850b0a04921acc337069e0bb41a882d7023217541678359100a39dc36084bb1da603fc2178e330122404440143599fd62fc436084bb100a3b4c07f8b7308720f5a19bc80905da04641a882d70baa0b3c1a788051cee1b0425d8ed301fe10bc71980912022200c1a88119069e3c6405088051cee1b0425d8ed301fe10bc2ea84211d6e0cda1a8c34f06b20d4442288152286210a1acc34f02323c640508351108a210c7208e771d7603fc35f84090b8a1a9c21683ef1d6e20b4905883086a3201c1a78ebf10090d3e2df834b100d0d3617683a88697390438843419ef642342e1433b8d8618fc6c28968866f1ff41d783bd23390cae7868d1286530624318432787a21c0217fc1ef05fd0c8e00e8d12863f0a648c541ffa2ca07fa139c0ff04e50c7600e88f08613077464342cb8bbe0b2a17fc6f509a1063e0c7839885e71cac7c54173800e05ca173c9b1087e24da170c26f18f50a9e03c892d14890a8e42d800712210a2e81a8c2719f62fba144cc271a2240d213fc23d063109c65628add19c909668c9871283fb2b4c0f88c2a83f3007433441f58c7a222a0e7c14f17c1070e5b58ce307a633b2034c069076a12bc1a741c1803a195a0decc13061106be21386811d9d06861888c10809f013c607419d99de308c658419395de333c0f78d26830f16c41cb4173977a0a24146886c825f04443be410182021cdc03387c2822f3c643ee410181f2018c39b40f7968a488c60840d786460d2a00ec3f90039031e21a88c6811b27c400388d680430194151808c803b0fdc21483f50876007401083bf088e0fb40a082d701fe03dc06b80c70f9a1f8c5208840818f03fc063885911b622c407980651d05035e010801d07da03fc16b91230a4e10ec06b80c70f9e1f442e381931e81008600e8e31004103de1868e1481af0b5c07f80eb0b461e9a010c0210876031a010c7bd1112008400e806101ae220473583ad01ea215c30384db0e063bc4756884a81af007401080611c3e035c45d88c10b5a0a7c38240d781ae215c07ac29f1665035e25585b51066216a030c3f510fd008600e83f51fc20f2418683ed10fe385407f82d7004222fc47688c0804303fc16b83ad0b4603ac22f81c0803b10a41fa801d0042018489183bf06c2111c1f684431b3a04d40998e991e561412030c01d07ea10ec030800701ee0b841d380d7102e20643eb8113067604442e786ac81af018400380f707da058c1fa80db01ae018400380f7028a0fb40b1801d004210a41fa80f500be2f2c74c82df146a402c48440f5800e03d44e940f780c201ec0308007130201840038021003a0404787811701ee25e41dc80070c0e1a943018f1b12d103de003825901ed045e030800707ea25da080c05f00c103de03280072412255c04c8ef281eb019400380db03fa38d2030c021003a0fd407a889d11361f0445288a300c20eb430380650b6a1a9445486031e1e040444740f58042007421483f501ea051407b87cb0f8a1edc32c812f02e6303207bc0f5004200741fa82e1074e03dc45880e9117a21640328233025e28e43d288dc81ef0a8c07b8e9905be045c35583a51175045e15188af109e22ac31b911481ef06bc11981a10e2e0b9a07ac3ed0f7a0074010818701ea0e9c1fa920903162c2c1158f5b054603dc08b85910f0206820c3c3f5115e22c445682a3222a1a34367863f033903d6010801d08520fd407a87cd0f961f0c3e287350cb208cc6a6839102e72f2c3e840f5804200741fa8f5924122c2c0c580eb045603d407b83ad022e037c5c94117918a16d446540f7854622ec46085ad0e0903d645888b5053222b42c887808043007421483f50a2e0f247f083ed088600841b088eb22f6367450b8045014a083404f4021803a0fb4214802110fa058c28b91db0baa255c7648585004e3124410402781b6458c35b864f1bc100860038889003a001c7f083c908860fb428b842907ea476c71f8f590baa2c2c1b28ec90b0a008401387d10b5a08ac14c81f4804f0a8c075800704561e0445a91491182153c1d68a2c80433b6c17f401d88520074010802681af27544ef80f71219018644d87c1114a227445181f91099009e0138061003a0fd417c811707da058c70a88f705be03d43fc8a3501ae243208bcf590039035e06b89e113ae101c4de40f591361f0445288a309ea223a010c3bf0042111a046c3b9222a1c1425583e50d1901860138007003a0fd417c8061116203a43e6889504660a2c0de4061803a009c36480071eb205cc42b4027803a3f84010cf590289007621483f5004203d489183bf06c2111c1f681451b3a029c04681351b4a13b4013801d0a721e0c253806104320ad413f82a703fe3d7c0e14027885203d489183bf088e05146ce80a7011a36940108b4f0a66009c3cd85dd06c245dc8b38507090e0cdc8bd8579041a3e1a07ac021087603d408988a881eb03d4010843b022e044c452411787ea10ec089889b0f8222742da88a281eb00841f681631fc205141fa8027115227e44fb882313b2278c212858d1d4a3aa406d8065075a0cec737840b0d5e03d435389bf072a0e4a013c02107da009c02fc43b0225009e0b187c111da229a010c42907ea001c0c3802722460efc1b0844707da05146ce80a7011a04d424e801d1b4a13b43c1853900c2045c0108ab70572) (ReplayFast.packedGroup 6 0x43a46a14067817a0d3405e806100ce0b541c790cc80cf048403380a7112621544698197119d029e053888880cf019c05ec0bd0243018411b86fc81f335bc36084bb1ec61ef205ec0bd00c208dc06bc2d51fa902f64248e3107322232053d14310f501860308937017a035c21d83af014d035e07c806101ad03e6053806112620b8447040bd80c224dc0308929017a147403080a71c6205044708f09127102f603080bd01f214740a380d7814e01ec49840bd80c2147405e81430fcd02f6030851d014e035c03080bd11c1035e09e807b0fdd02f6213806102520444718834b0cd6422c49c40a780c22172033c2d522e9018616a80a700ce018421d83ae80cf029c1fb851d014e05040a18061017a08ec71880d700ce25bc4ba823112e22cd42ac406782860a3c0318066817b05040a190db01ae0634090806305ce29e403c91d121f20f2c58f80bd1a3508c64e5838b120d06360a1814101ae018c090818d046226ac47e8d6b135d04860908971054a333a090c28f199d035e40383a70fed029e053839502420bc41f8827d04f2035c78c412180c20e5428e83ab00f60dd403d834f00c625b41478a7902fe04821d7cead02250e56053851d071f0ffc0a340a780c2029c1c7807b13490e3e03080a70a3a39341a7c07b027a2002053c0a7069e044c030434f80c214740a3833b87e6059a0c6c23112dd029e8ba851d028e01841f980b1134a02c414e833a8143063452740618a3a01841fb81430f7a22240318143054a019e53c83f500f1018628e8061072a051c1a782f121ba2214445814705e20e3c1f880ff0b8e35bc35f86c30d96395435086390f7a221c03180a70776028409d841507f601e443f8a8500ce0f321c7c3af0f9e234446b88db054a0e3a1d7c885083e1ef4443843f11110e56030839505d643721cac34f07fe2214445841f110e22242d6829d18810d3e718888c80c338c41a7851d0282050c43d888d0f7a0a3c80788491d3618ec74b8060869f14741ca8885069e051c1d5c2ed21b90e5628e813d1c620e54424887b110a223474d86bf07f6377c43f439591120e5442443a998c234840d28a8686a31f3414e8350874f202478487d2874b25b447d81111b0226a21ccc88510f63a1c4434397803a0c6a1cac88510f638944464393963e2c4c0c68b10871f16b41c743918246044a1c7c4ad1dea35a21c5c96f0b5a25621c0ca0313490cee07f833b1d410dee3de80df17150dd611889a286e3059c089436581fe03ac7c8435f95162a0c1e98a3286b30fd41e4851b085211da128c45504a10d4620f87cd1c4e11021a7c88b083e21ec443843d0f790d2e4a788e5127a21a4784894c867712b44d14337866e0bbc19d88971e22226219dc4052286237a19bc8d311261f246b988d085df1f443df81970f9d0b860b383f305c1005e00b875085d30b54177903c85c30b8416a82ef0876048c8f242e182220b8421d8123028e0b5455742e19c5e0b82173c2a516810b864828808849b0e04102838282cf02c407f80e11f861c2a058c0ff01c2059c2108441016239043858591100e0ffc4d841db8246108448089730ca626d2090cd1305c23a52033c0671ed502c6361863f0d82191c35f80b10222036c0798f2d1e0204820ecc2eb0631059e07f8e4102cb048c480412584c22cba091cf5900d3059c03483fd024a048c2ea81191799049609283f300d1049603d800712f6059409185170baa01ec00381251d9216140708d9082cb10ec1e6807b000e0494302853d0a523542091c07b000e260c0b28ebf0245061e0088a4282cf01ec174416587fe01a2092c3b7139d048e03d8522823f40cc5f6410397ee2fb41368bc480f74154034c00700d201ec73b833b087601a4515407b80f601a60c381251cee1b0c31f8d8501b21b3c03481030b7e047c21789711c223d5208fce770d8618fc6c280ff21b225c2081c2f100d20b5c08c85d5059a09341679145024a040c08f81d902ca1ec409180ff01d610742c2845702ce004437d416580d204940818e7701b21b0c31f850b0842059407f83ef126a0a7c496871882cb39dc361863f01b2142c36084bb147a24d208fc2f105ae04642ea82cf1e32023c08f4123883610bc286859d08d5047e0488dc303b638cc80c85fa82070bc41f8827d01fe0b5c20e8c6d0b0a3ecc2fd85c300260fec55640d780ba375c8468e66814f018c1188b3e80d3035c4da80d7024a39dc361863f0d82191c03480d91bc2142c4b282ed05aa451411d8e770d8618fc6c280d9023225cc0088937066e1ec44d88685053e1bec08184c502ce3f62034c0d7024a39dc360864701b237844b282d50d8618fc6c286bf084225cc4d68f1901420ef44cb80a7014a01a4173823718d901a60928e770d8618fc6c2897300220bb416a91450d4209e41f8824b01fe03ac011841d0b0a115c0b2893707f601a44c640d7824a035c9098e4101fe0fc44d940d7824a39dc361863f0d82390c32386bf0d4e10841a580d91b0a484c1d98e411bc2465408f858901fe024c09180d68683138472841238a86046400887770eea1dcc4b883ef14863c644c589950142048a06bc4f9087626ac21683ef0776262c06b9184866f0bb478c83f104fa03fc02e841d0b0a0d02092c125030f0bb470a412582320d3c1a882d70baa0cdc1ac88151086061c73b80ff0d86)) (q (ReplayFast.packedGroup 6 0x2b440ae83d3152101ce0f181e900e50b1616282db04aa0bfc5a942db985a2b1a162ca9303c607a412a8ad4855f2d8c0f78a9484db287c0f78a6883bf182412d825503bd07260e4826d19ea0974692426d8392098c12a8d0484b732f457381e119290876030827b03d207bc16d8c8e83bf2a4c5ae41c9973e2ddc12b8b7e833b018413d82c50a6905865bc90c916a105766448acc82072f545da81e5156502c65da8bed04b6304201ac6c71ad1006e00d80070e71006e00d8762803f0874612827a80370b8416b80350162007c030800f0036027c0ab81590392018413d846908ca056c007845902ba14d455c82f50a4a094c13682570996168460d40358162018413d803505ca1d5a01ac0b1003e0b84030827b0eae056c0ab828313ce0abc01a40b18162007c0ab815902062ec43ac410385d61d7a058c75f05d6055c00f81590392018413d846508b2040c26585250161040e3c7846908b216843c6815b02ae163c6798cb503be31a2058c15b02ae1e3c4b784fb0339007e00882e100c209ec234846502ae007c007801b08b20574185874102061e3c058852512de13ec6838d2704a63192058c01108ca007c185800f0036116423487410622018413d8157047a1d640b0809f01621cf2081c2e1062205640ae810285cb055c0ac815d02c20a0c62383eb18290b868a2806104f6056c0ab815d18b633f46b2825323e50b56208901c859b333c64e81e31a4d0a2e030827b05160c440f8428b80c20a2c13d42c586222ac2110c6c5044209ea111c2231b1a09ea153c3e305ca35e2152c3e322a90a3e8e28bb484f71c24439812311ce21cc0038957000225544398111000e255c13d81670b3625947188d8112cd09fe142843284f721cc13d8b0b1f9509ee091870884b3066c2e64237927e21844718943076a4502114c29d128508060ad8fe283b3041460041d791c6001c423418d9d6a33c46ab85571aa104961008fae819b033449540f984fa0aa413d40d9852a0a6443640638532222200bc1251671000675682eb00020b5c00b8fa701b2217416b80611476437c439401781f2005c000818d00c6175416b82eb00c2046478c8685059e37fc82d809108a617ec71985a480c70b5c1758062831b005c00082d701b2166c07f80eb06f5005e0c682eb002e03e40d9827c802f41540c6800105ae036400b83ff1112075c07f85910e163e0468941d785d62edc3d882d7228a10bc6bb8c84831b018412080f99fae000606c80011115036606c8fd3024610ec19d814701b2000407c823d17ee24dc14d880681f3048c21d80f882cb098460840f9828e076206cc16701b210bc1758bb723f6048c07c87b1190a005c6bb40f980c20b5c175824106250366030800112ca05944d6811108421952058c099154100062f080d920aa000407f80b101f103662f0800101620184439800101fe178405880f901b23ab400080ff0bc202c41ff85a30b260ff46b786c11c861afc8c08e2b10b622d47b983b711820f046a940d9800203fc2f080b11ade1b047218ead0b26449c0c6406388764792000c00100c221cc1f88ead0002018c03083f301b1018e030807b20aa075a000c3f10bc2018c82a80010d0a435c0308e6305d609e412582a4800308a40318f1900f6000475683f1023201842168259046e36347c3805320420cd429f4237811e02446ca84188453018c7258f19023201ec1758ead07e201841888259046e09e415a822884b3107c27c8259232a17942c788dc80c710ec1f9814705d6018c13f8000847707a464741db858a024420c40638876018c1f98146832f29cc7078c2480c70fbc1f982a68003065c03d806110e6065c03182f10876076c636827d037200020edc5e1032e392c82a83f105e22edc78c811900c20c4413c891304960ad4114827103b60b32114cacf0f69018e0cb8595032e01ec82a83f107de08ec03c822900c60b52114c86d11aa08a414742d586a21f4206cce770d82191c16a80d90fe50b567bf8ed91d7623ba166ce63054b1cbc31241af80c209020cbcead07e60fc403081af032e075e43b88791e221eea0cbc061032e23bc75f88f2835f0fc421d83f3028e107c0d78ecf0d82390c5fb8889110e465c0eb41af87e610ec0a381af17ee09841318257176a2d145f680d10e5d0a3e20f886d1162235427d8e8c8477107c435886d10c613ec11685ba80ab34fc02a8c5a846f0a2c18941f1976a303c0f88ab2846309845da41af9c5610340d741dba1d2409c29a4197822238bc3f9418da30223620bfc6ff1a2d05de2c88952827b2ec40bf8d82825320f4409884520c21f92090c3ed0639018e0318bb8817b1efc091880e80c34824030406798ee295c0d28c1c80c3048403082370252019c480812100c208dc1cb8143017a007418982df00ce201c51a8558825300740a083168243018411b86fd0242019c4d380bd00ce076a090c2e900c102f644580678242019a053c55119a9019e03383f700ce02f40a080a7003a018411b90db07da03fc1b2812881af103c12682c8804713bc6f380d7004504a607585a311121e9c17787b681af0b3412786fa817b0184033801d21ed029e033801d00c208dc0a1831a80cf0484030823701ae029c71883a500cd029e053806707e2059a053c2d500c208dc18d80d7028e05dc68981050f322e2c12f826318b6) (ReplayFast.packedGroup 6 0x1460288320879f04140a74015848e0052153c847024e218200ac24900290a962bf91ae852f053416941c1803a2394093894281b3001c06c419587e6369a093c1c1024e0ffc152818b000e0a9c4464127803a195c1528127052e0652152c3cf000e1e2a0cac2a50329038e07188f8879f18340e043cb800e22c219dca8f07110b2e635827f866e170a12ec48f046d0856165811c8387123c13d407380e6070a04acae9153e0974581406996e2330c12e8cf28003221c0a9821900d200044b78215067602543f0421582a60864000896f20c2054c10c8167000225bc13f83f3107d07760ee8214813f077404f427b83ba37a20edc1dd03b50046008827a832f07740cb4023804609ea1acc35904f50186030827a83d707740f543c383ba3b6a078c1dd01e1014e0ee805280e3077403843c183ba428a04bc09704f50ef60ee8508876b077431143af83ba318a1d5c1dd1e950ea60ee8dc2874f077465143a583ba466a1ccc1dd19150e560ee8fc8823b077408e438f83ba2ea21c5c1dd1a8900660ee8018870307743b8437b83ba20921bac1dd0f690dae0ee915286cb07742e9435183ba468a1a7c1dd1bed0d360ee8a548697482413d433783ba47d219ac1dd206d0cce0ee8fa0863b476c13d409183ba024218bc1dd06650c2e0ee8ffe85ff077487242f583ba43c2179c1dd21490bc60ee90ac85df077479d42e783ba36ba16fc1dd186d0b760ee8f8685b307747fd42ad83ba4002151c1dd1bfd0a560ee8e18850707746da426583ba3722125c1dd1acd082e105827a82e307740b84207840e09ea109c21304f5092616c827a8413082413d420d841a09ea108c21104f5027604e827a83f707ec13d41f383e609ea0fbc1f704f505ae0ee816a82d307740b4423f83ba08fa120c1dd048108e611c827a848f146c13d4225844a09ea10fc21f04f5086e10d827a846f0774292423183ba0b7210cc113110d08567a58c21085a021a04fc053013e05f404482ce805b00b430c869480d72d9403581ef170e34c41e98d3c840313c4083401180220802011c0110045083e008902c825b00440964203802209220fec0110a0d079e00884c683a70044288417d8022379a0bbc0110ba1053600884ee826f00446c94129802235da083c01108d503e607c83370f6d03e675f812881d339fc8c181e703f9039e08988ce81ab0ea406a81a7035229e206acedd189d030e0308fae811b0a0c14e89ba8093310c14182950536202a00ac049011a005408a82dd042a100a024c3f10091005e00b80c304be2eca061cbf504ca2eb2046c015022a0b7410a860e802f005c5a14049802a045416e82150c1e1ecc245919e802b045416e8215041e007406a8015009203ac1ff8109020e0ff42d181cd1b062f4412382a91c2a35d411b800705fe05dc433404987e2012203bc7310fe2251a024c011022a005416e8215041e086400d8077106a409c5e882f105660ad46b1824b01f205ec0be84a707e60fbc21680e72086012420c8d8306ce091c0618eb50e622a244154077822a0b74287821508ba177403b85e7022a0b7410c8215003a143c2ee807708ba10b400a8203041e13e429b8137029a16142bf83df0a3e0e0c20a82d305be030c0468eb50462094c684408d83a60234074841f0532178c4f940c395de030c68d414d826e117408a82dd042a14842168015041e077400d858317a20acc06882e7029a0dac1f982f501ce348468b830b00763dd20a6c01108ba444a09bc11505ba085400e842d06ce0f6c2c18bd107e60bd406887ad09d101de00e8acf056604640a582f317ed005600880150946139403b801b090630ec235407780220054251801b0906139423584ef01a6184c0a682ad05522b3c2d18e58802b184417780150afe045416e8215041e147c03b8391093901de08a82dd041e08541778015003a0c5c2bf858508ba03540ee84f900ee35ec706833f05e60c2a03bc01d07e201dc08988d111a604dc461407780ee0a8c38588c88547179438986b51fee232c6c5827280ef001c03b8fb7121e3efc151431788ba06246c18e0b07e2042407542f38296047a00ac2ef08ba045416e8215041e160c17980d3220a0fbc00a855b01d50c2e62786f11a2d0bce22e848309aa0fec70542ef822a0b7410a82ef1ac62f44008811505ba006c179883485ff0074423887110de362c43442f587e60fc40ff42f19872333c1308cf285df045417782dc82cb2fdc0b28bb485df004400d8835094a03e2174c01d07010b9e0c481810b3d04560308509022a409c0ccc3f1233104560cc811517a20acc15a8df8822b066408a806104f609c4172c2b117a108c661c8c610832155c1b38c5e83330454030850904f6398c3a98ff11462066407f860104620784170cb030e4a2bea118ccb516be0f4c654411580c214241888115233208c47318a3101ee03fa118c0610a1204548cc801d17a2183c06a8d6300023ab407f80eb0226234c1ff88cd11a210dc46741a198d20794581411580c214242168115034212340cc85251cc613ac16d41a194620f6c1888bf70462068216dc31100c2040c13d41e995fa31840f28cac833310b41f8902707c104567f8837d085a018428483f1204e0f841f9804101ce03445e840d387e20ffc07540a1822a0aa4069406780ce10040cc80a082bb09745fa407380e6)))) (q (q (q (ReplayFast.packedGroup 6 0x360b4816b001a0942080c1011ac904861d4800b230d044624582a4821f15bc2b48026820339847f88bd281fb35941998bd281f3022406240f583ca161a079c29907b103be0ce822281cf0d3c00a405d82b2017206ec15b0401036e29a821e8197031403040c783c61a7a052c6b3000101e65e9821a80cb05dc2ff402794e60892007cfe1004e048406381f500f20f241f6800f01ea367411383f5004e0fdc06383f9003a039c0528065000e329469c8155075a064c44480dd0ff901960b1887d0ff2026403280db025a03bc06540a581e602ec0b18817025a226a03cc0f507ea009c06383f9003a08e403c80a481eb03e41e483f9001e0fd400e807d03d600ba007c00f01ea08e407cc10f07da0d6207ac0270792031c1fc800f048e134c07a40a5814a2a0207ac3f5014a007454040a581f2001c080400f803a009c00782dd026604d41f6842907920fd47bc8413081e076c167400f804e04cc55e83ed004e02941e48361209210a400e80f5001e03f41ca83ab008a080c75b85810afa2dd207ec36108520f2400e8f1507060ea41988dbf2006158489140f586c210a41e482dd07ea3de2063c1411fc1009e21483c9004e0d841fa811100c20fb46ce8e21018d03ce1e589d4818f0b747bc40278242009c31580af0792265c1fa8b27075a2632013c3f7079200741f683f507f203d40138325018e108c40280f31162245406d812e81e70c9405780650b9222f448c809901e603f2013c0f507920fe41fa80af021e06dc013817b0ff215642c68b27028a0eb40e387c2828b1f1441886450fb503d61fc8fe100c20512013c1b707f20fd41f683f702c61634013884910fe03d444041b787f22eac7f04193916e0eb4456417ba22e1f4a096c58d004d043e1e484291c623d64087411187f205147f040fb803a115c1f680ea81f31db434440e788520f24048824d01ce022402280c881cf024421483c9070e0ea41fa83ed04cd02f6091886080bb021402e88f8804b0ab4185833507322a3c01e827700f602f401281df0ca215f407c80fb01ce28bc08881b681f716dc0c48b6b0486150c265812c81cf0ab413b80bd03be2f9c32884610616002c1cc80fb0702039a07dc07b066a132c2a180f90b6e09dc0c48a8f055a03ec5c7835b172903ee03d83350996150c07c80bd03be19442be80250b6e06245478399055a03ec1ad8a9903c204445ac40fb81f202f40ef86510afa00941cc82ad022205ea07cc0bd03be19442308be704ee064c185800b0732095407c8381018a096a07cc335061600f40c9807b0996150c5478277017a077c5f3865104aa072c13c857d08c200942db8189073209940f081ff056e0a8c07d80f884f316dc0c48cbd1972090c2a184cb06b632ea0e5c0bd03be2f9c185803d0396297a0efc3f100f5072e01280bd04ee0c2c01e839917ce19445378a190afa078452c8111856e03ee0e58418804b02f403d85b703260cd40c4830b007a00940058a8f0732124c15281110486132c1b381df04aa09e45428a5f14da29ac50c80fb03c229c41738a5884f309542a1827919760d6c65c42798a8602fc132cae506b62b8a0ffcc9306b632420efc335061600f403d82ad151e044412184cb06ce150c2db818900160e642bb82e7025a05ec0db835b16b2078454c41b7944e078450a417b96b6078454d412d96d228a41ad8b66822302f424982ad054a09dc1cc811081f329bc65e80b9163902f613b8399055a17cc05e80f9022302440ef40f9817a105403d85970bea0cd4249815704ca0f940bd812c817b17d42f785f304ee0e641568c7303be0adc20c407b84ee064c2c2811121d2168c11883f31c6201ec175827880f7007403d8287053e02f2073c0c503bd02f6875880f017a03e203dc231003a039c18f828510821f34421842700f617a43f1411184ee064c1cc801d055a16142f982b303be244c0db82d707b207fc1de88a5121a0fcc0888dd113c90ace2fa83350926055c2bf826505660aa43d8812c84ef09dc24984f903260ab41cc8373058a15fc0ab83e7066a09940bd82b3046217d4096427786e6124c27c8193055a0e6416282d707c643a20dbc30b00160ac40c98335055a0a1c13b81b705ce0c842b9896f05f2000218fc01d1396271444a83b3102109de158819305560a64143801d04ee0b5c18f8329111e0fcc4818f29136d0f9e27c819307320ab424982c507cb0aa413e826487c70fc48cf43d9800e0a0444a43bd914a048c4f643738562064c1cc82ad05be07bc5748255153d0c2656981e315fd064e1cc830903250abe1578b7e8397090c185803d00120cd40e585f304620c3412184110be60c2c0058335085a0dcc5f385a305a6132c1738576848717cc1ec8199877a06620e5c5f3085a0dcc2d182310996072c2bb824306310c262f9830b09260a9400583a906110806251820087b317cc7928380865326e4091888e80ef0ca403b43cf803a0f3a10ac2b704290f5e8e690990dc10f5603083d507ae39041ec8ebf0bfa27a41f9882287b301844c043d7914a3afc45443d585f201844c0914312d10f4e08884211c51047e08f8bf686430c841e98cc9197a09545b543d387a60f5412a8b6d0a8a2da21eaccc70a8a332a1e9ccbf0a8a32ea190c3210a92154c5cb8d0104aa347a190cd1d064209545ca854d17390c8667f854d1a05) (ReplayFast.packedGroup 6 0x29603f806b00c20ccc05280df033901961f6806b0036168c2d2845d00c9037e06b839f00fe0fb403080a5025e168c0358333003a11847f9831523e2115a06bc07f072d02961bb8429088d01fe1f68143028201ac718806101fe03ac03f8a8f02e2003c71080df01f2035c17d91e1014903e67ee80df80d6018403f816b01be007407e81b3061e0ccc54780f908561a1c2f6827d023503e61fb85a281bf01ac030817100160ea4062842903ad035e718806b00c20ccc13d85150a7902961b880a480ff01fc0a180fa80ff01fc187806b003a037c21483f51efa03e41bb83f70b4a15fc06b40f980fe03e42148c8481f30184214830f00d6007419e85a7233e15f408e82c880cb0074215806481bf007421483f70b46406486085ed0852018400e811d026501fe030801d19ee01fc030801d132101fe03f8061003a065c00f800b08523214061c33d018901fe0a08061003a01fc0cb8027001200e40228efd20d600bc00e80270852007c1b480c309e6106416083128187007401380c3003d01fe035800f0852018400e8d6500c213ac736823680d70fb403583f901d501ae0358e310876003c10c8215003a03e4249848f0bf612240308a8f07da114c2288efd07f214dc6d180ff064e037c59e406b9c6210ec0078219042a007407c8493091e17ec2448061151e0fb42298451028603fc0358efd07ea14dc0f5807e80d7018407c83ed01fe050c718843b001e086410a801d0926123c2fd8489151e114c228806b17e63bf41fa853700ff368c1af83270b26164403f421581f2124c24485c281f303e424583f901f503e62298061003a085407c918e842b018400e80548407011c66d417b90c20a44447401787fe05ec1f880eb0406005c1658206840703ac0bd8c6b209905ee00e817a840330342a98be083ff3d641c840e181c225020f8c2d7005a04540f841ef803a052c00b41e7803a052c6b841df95fe154c57e41db9a92154c6a341d786c60c1a053c1d70aaa029a0ebcd350aa6334a0e0c0891e69061601e82fe822f045c0c28b4304aa2faa0c2c25704c62cda0bec17d052d05a611881fa800711ec001412783820a9c0eb812707a61faa0aeca4d034e05a209cc1db114901b63d4800700d9045e5f1815d167103d607180c481cb19341f98df481c71eac1f98c2080db049c3db80df04e50146124805080bb007406c80bc80a3079c0f781ff17a2034402e864d01da00ec00a8bd10562087c1548061003a08041c881391c0a019c03680f304d601446158261196901460718a4f18ca014460e40e384c235743b28b0280db34a46278c9d15de11fc07a405d803a01840f781ff17a20aa415881e7002a0f4402e8d6308ba08041c8813901e6313c6938c9d00da08347028aef18b219d43b28db70312019c35884d71a2d01b65e880150036061410f81df1bea038c42e806d21f901760ff858317a20aa415881e701a20054030801d0402392c08b814f04fa0394702805d043d08060a5816483ff07d40f340e381ca038a0f7c1e70bb607bc5e881f587b6168a0f7c2a90c25079e3078485002a1ecc6e385f50639076e00e889f03b622a206dc8a501b62792079c0f3114a0a1c44741dba29e22820e4c3d5114d01a60e4809503de01a20b0c2fd0721036e003801d077a076c4864073918e001c4f24047844e309c023830903ea2be2023c1ef1a7e089c0128d5d03c232c41588d0704ae349a016c23100e60034023802d0f660584023800d051602241d5407383ce01cc0068047005a0ac411880db0032413c756822d0001079e11881e7001a011c01682b116f5079e01682de80e70034172800d008e00b461489e704c22d42006c047005a0094547823103ce07fc10080ff040601cc00681ef05620722101c02d008e08c40f381ff040200941d285c3040501ce03982b1042a0c0c1574215842a098c12a8cc0842b2dbc12b8b608407059c10e8d5c8403079c0ff8a8f008e08c413a830d005a0094216838907c20d841b183b5074a184c2288537000208745f78d5b1aa9079e118802d004a006c1d7833308a611540f3820102ce0fcc078416781fe0ba42c9859102ce236a100c333046200b40128489008e080c14a82011ab9080e30a8da3000108060128cf303c632d20ffc02d008e07fc1848ae083ff00b40fac02505622c0c577825715d100360f081ef0019011e08a8230801b32bc0fa8b5d074a32ac0068257192a0344023872f07e603b20fac2631935077e047808501b5076e7db89ec8397168c1e88c0503962ed488e87951f19072e5da8c05223a29143c28c0c838f250c0038868836f17540cdc2ab056208520c1c15702b6007a0bccafd158206445614177a09e470a0b9c49907620edc258852e811b05cc0468947050e24ea05ec0bd128505b66338cb303ca2c020b4c19b0362291a016c311046100363048abb15d6343c8f4817702da34541a38473001a349463581b318ea23a436f400d9a1e05dc68a84730b0a00b41b5816b02d22dfc0e484510012302c006869504d6199c0bc818318e900b61a38189036631d424d8e8b096e1644016419d80c200748c74193873208220bdc311029d05de547820682c70b640128f7a82b3313c63485b918c105561728cf6828b115c0688ff2826b0244090833a826740e4030412f803a10ac860412d81220b0a065c4eb0195)) (q (ReplayFast.packedGroup 6 0x2c0c2e1807b00ee0414559406d89c206b424d80a903a101a60048aef1582097c1298a9f15d2034466b8ab280770024006806100762bbc0348ac101de09841298b0317ba17cc0884069807601848f4803d012900ee030803900760e648f48ff1071601941ca80e3062e0b5c0b34065801a32d46ae81e319e500ee01d800d00c200c4188804e807700ec024c60f01ca2f4201dc37700c2122c2f9806503ba0eac7c483f1184100c60068b5100da30ba004c03100c2002401d87b3079e047a01dc031049200c4030801d007602040a783ff00d100ee040803100c20124004801d011a413401d80d11bda03b418283d1181a30145da81a719f102360408e4b209e2c14050408180620184004860f079e0592018c0090126003413882db0061019603287b307e240a2018c009001a024c07480e701260024006827101d202042b0816d0ada150c02481e9003a3eac01881e50342138c0ac8c5f08e205cc4d240818012003404980e90102039c018860f03ca0f3c5da4081812600240f840498012024c006804904e203a40e2856b047e0b5c08a40498012024c0068061002a087c0e280490aca0912024c00d01260054004821f038a012402c8081007e0d5403a4081801a024c00a8009043e02042b780908103003404980150012087c0e28061048901260068093002a002410f81c500c209142b78049011a003458b8b11164e2cb4040847b07ad02360068093002a002410f8061038a09142b780b7180e0f3c8254049802a2cac05b8d4e806300346158cb504c23272004c049007a438c04991e9012a018456480090b8602340858076801302948f48ac9012600f404a80150092374c0b7846d00122f846078c0d180a13842a9803106ad002601e80491ba6024c8f48095002a2b240048c0f040202aa004c049012647a401e809500c20f3c004808c81570054030800d03fe079a052c00d007a01248718cb523d2024c04a806117aa0f3c5af82630119024600a80930709012604991e9007a0254006804917aa018400e810b029d01268f48093036a062401e8095002a2b24048804919d631bc677849b09c211bc2f5409585fe011a024c543036a47a40488c6f159233ac24d8189003a018400a8cef0092186c2a88b1b19d20e6c1e6806f039d02468f48ac903c200540488543009202542a985571a9e0054030801d016a303c595839b079a01bc0a740958a86078400a8061010200746aa8bd90aaa19c46a680b5181a2ca41e7839b17360f346d8835303b5024604881e1002a02048f48093011a062456480951aaa126c05481d508960292054c6750ce2187433c8175050208d2052c49b014a08d4055867d050e1b6c12c40a5800e0a64140846704b1025604881e123d2024c046818917b219d433b86710c3a188433c8235050211240ba409183c2005404081b5159231fc640855308de0d02046c00d199e32740f08015043e349c5648d210aa602346e9817e811b349c2378553031206d463b849b018d01ee54e8a9e80db00345a88c231c59011e006804719de08ec570406b8c020d7c05f82e0801b0034124800d03f60ac43d9800d0556018400b81f500d501a61f985a2809301246ab8d550a9233aa006c00d00d20d3c0354069801a048403482b105ae1d24036811480d3003407183a8801b0ac4034800d17a101a604882b9056e01a42fa841880d308c416b806906220ac408f8069032604d4185842d0016030a036c2d7056201a4188823d066a01ec062808d07fe168c15c806c811b1eac147407b85ae0cf4034823d066a0c4415c82b100db0a3c1ee819a80d301a4035806d0bea06da036c23100d301a41028069011a01ec1588095014a00940368167174a34a412a8d0a814b01ec15887b2812b01a408a82b102c61eca03dc09501a601ea04ac069011b17dc2f98e6c80f701ec03482f50b46055203dc069085a0ae4275811c80db01a40128c09230d01a61558069011a01a416b8319005a0ffc15b806d090a00941f880eb00c901b600e8573028e0bbc09d406980d201ec144806905ae3c94092406985ca0036035806105ae0ac4155806d063200342268069074a15cc07182e680db01ac1588311022e01ac0368060811b01ac03082e504fe01ac172807f00c20ac42e183a500d101fe03080cf0b8501ae17281fb00d601b612580f480d70b940fd823100d6024c17281fb086204d2035c2e505720ac40358ec91fe20252035c16905c9005e70a801680cb1ecc8cf860e8093356c67785450aa633c200bc3f1002e0ffc075801d07fe053c5a2401787fe005c1c887bd0722451a00bc3ff003a05241f880eb00da2d12004c009003a01941ff8049002e0584093814917c241340d681ab07d23032032c07700120fcc00380db00ca0a740704065803a001c06d829d04522e8c4a04009800e344c0328077001201ac6a1826317161e4c69d832b128e06c40ec8a8080d747f41f98da70f3100260328d1318b6097c0048b8a80cb019421d812307fe1e82032cd13000e0fdc0e3829b07fe2072004cc5b1a26002408982f90119002603b8007024630040828a81034a3d3c471400587ee01fc0358061003a035c052800502e20d34004800b02a239ec0544005814a0fb4030801d000a168c032842b00e240e2002c01d00fe037c214844706de0fe41f6800481bf007403f80610526) (ReplayFast.packedGroup 6 0x360058061001a0094009851707fe0fc48cf815e804b002c012801500c10096031800b00c20f0c044801680170014005809b00c21d2c226802500c2026c120800f00c2026c04f848f01dd027e030809f004a1134004409f801e0074030809b0506055c187800b00860e5404f82d5078e30f403140ef8782018a04dc0ef089a026c7f880ef800a002a04dc061004a00140df8062801b170c2b5800c801701840058bf300c50006000809a814f000405340ed8002060a075c001028903a6000817681cf0004314402f800200ba072c0011d8d038e000837a81c30004379409f8002027a06fc001032d008e000802280af000402b407d800201f204bc001012d009e000802681b700048584079800201e206cc001026d035e0008cd081a700045fc40d1800217fa067c00118b5032e0008222818f00045d7401f8002007a061c001059d02f60008cd4816b000466940b380022872058c001177d02ae0008a608153000416840a580020b22050c00114b9025600083148127000457c4091800231ea046c0011a8502060008b2480ef0004189400b8002018403b82ff0016032c080407f83da014a03dc001063501de000820300c100a6000807700520d2c8c7851704d100a60008005069610c42ea90390052021c1e14077806a0d2a039c001207101b60008d2a80d713dc083406980022822032c0011412091a031c001005101760008d4080ab000466d4053800234fa028c0011709013e0a7801c809b00046894049800233da023c3df07ba070201ec001055a33dc00082ad132100ee0008d38806b00046b240338002113c58c40318002463c14a8054805b00045fd40258002398200ec0011801003600685c2802f00048c7400d87e20004265800d05e2115c0a283ff2279003600e80170019007600084cb06ca043a00bc0170002130426585650442009c27883a6802f005c2658575061e00041c282830525005e00084cb001a0c4c2b78016803300045404017802a0a0c1c2401580020152006c009099608fa004c0010405000e0ae8a4d0006294c52540038352182a000c009001a000c00a800100c20c441388095008e009454782f5181201ac07f4001802a00740a7814b07fe005c1c8800100320fcc09c4019802a00740a5814f07fe00041de80190462175408c80170722000c00680f3053a0bdc342805d05a61ec41ff800d003600b2000c0190462175400a801d0296046400b8391029e0ffc001800d0036000407980d905ee1a143d882d3005b10c409480e9032a17e2000c001002e006411581f9002a00740a58391029e0ffc72290a90d1e01cc7348ddf07de22c2000c017003208ac0fc8015003a052c1c882991c8a42a43478e691bbe000446583ef116900060fc801700320a64722868d0d9e00d400082310baa3b2c7cf4019849200743348015003a052c00b8391029e0ffc0e480630006002400c8227002a00740a580170722053c1ff888b037a0f5200ccaef14f202fc6674017802a00747ac814a802b000c004800d15662f5452280b3017e2c3c5f0801702062ed400a8c0f18b219d432f91e711fe45447028c0c802f000c5598009148a02fc5f082070006005c0068231154a013c54783370be60bd42e18c8d01ee44bc0394017801a018416b8aa5009e040c095823d0229000e00c802d0062000c00b83ff001204345da8009148a00345ea8033041a0054124911d181e3834270804d0a86072a019c00d00d2013a00cc02d0062000c004800d0032083400a8bd5176a44746079073006500660168031002e08c400c85d51d920db471f83f31eee07ba018c21307323fc411885d51d91000e0188015041a00b400e814b002e0ffc004800d00a2360c0e680bd00ba32746278ccf1a4e08cc0014031805a08c42ea81dd0c1e00b411885d503ba00740a58119003217543d98bcd209e0aa413e86351e3100b600b83ff001a006c030805300760c4418682d7005a0194018803d0a2601040248dc71f1605f2032c06107fe0e647f8806507e6059a01dc0610032005c01d83f31eed005e00b8061003237cc01d801700c200646f9831105ae00f41cc8ff101e201fc0b38064807b00c430781110f6500ee030800d009e3fc48264017801a00740a78017209a084c7f8804e8067002452280150262303a00bc01d029e00243d580eb1bea0eac1e8820d042644745da80b119f20f7c60240098076002401e8017079e00cc6fa811e8067042400bc03d0f6601dc6278b83006601b400a8d2700120834667803d189e003464e803b0552005c02886931a4219d40d18e7c80ef01b400a803d00ee319412f8ba080ef00f43d9800900da083401d800d00ee30ac61c82a918ba005c18080510d26318433881ad0df101de004806d041a097c5b8819f001a2d7c01e87b300760aa45c68017060201443498b9b0ce21be2036c009007608c41e185d523ed01a611885f103b900f6004800d042647a47f882cd0012084c564800d00da01a401e81e3195901a60048ff123d2084c1cc803b00d20b7a036c00904263fc48f4839900ca095c01d8d0700d308c415a8ec8807b00241098ff123d20e64032826304ae0ccc22984510076003400d81e30aa62d7c64b8231056a457438f81d30001002601d8009001a2b4c577806923d200f45648ae1012a2bf400a8aff03be01b456181b521c6))) (q (q (ReplayFast.packedGroup 6 0x340028009045a029c67740098012081401a8009001a08b4002837d003200e41bf80a109ce021c0644009800a0034026800d001200f403c82ef00f90026002800d0319001e05d8046800b001401080bb009d0016010800d000a001c06885a8800f00840038009017a02e2004c021001a02bc08c8005000e055c010800d01c212240a680c1020e002402182e30152093c0174009801a0024005400780420034002811901320194076801f004e035c0038031013a004424280dd0d0a01a402880bf0b4500460768bd101d602241079024800f0084032800d015d00160108005017600340094005823200840458093012a006c208807700a200440688f591abe001c0618ccf05ee00a400240118232104406d8021012a01ec045802501be004404f803a804b008404a80510232036c045800d0d0a060401d809f00aa00fc0f981f700ce01b41c2401b80420094010807b011600ac00d814c8057008404a807b0116046400680db0076027c02a80110d0a060401f81f303ee0e140389045005500fe342802100aa025404f807b0116046400680d9049e015c05580cb0082020a008c01100d500ee00680af01360b640324025811604647ac84ed0a81008601083b9077600fc012402b80ce0142010c03b001b00ac02980bb00ba023403b800d0042017a046c3f70055017601583bf001a0174052402b808e02641ff802b00ee163c1f9808c8017025c005409b8136002a070cd4b001501ee03d800a802b0054005406580ca002a01ec543007902862a180a081bf07f400540d7830e002a068c565001503162b0800a818314c400540bf8996002a057c575001502b62b8800a80ab15ac0054017802e0152052c3f7224201da051c22b0019025e1238096806700cc0624097812e0e1204dc2470ae9025e01980268123317c63e81911a99022e048800a81130aec00f4081811e0164056404b8096003202ec13f011202bc040404b86460a6405f403380661254025805c8067011c24a804b0065001e117800c800b001c0024089800e028a02fc0070f79017601f83ed012d015e1049124802700ec1d68012802f001c00b4033819a0fcc04b400d800e003200bc2330019001e02e805f002e001c1fb80570065017e1f6801680bb017c00b4033814a0232017c20f1b35005e003805d0111004e1db802e801f003c1bb80c1013e00cc00b400f8182003c03080630016004c04f809b07860e3c037803b002e022c1db83ad0ac20e8401740638a86018a007c00f001600fc067c3b90075030610b8012812b025400540bd85e6004a049c0930015016e02d80748177003c00540b9848e002a059c239001502ae074860e80bb048c02e403d807a070a050c03d04b9026e0df80bc813300f41a54075867e01d204bc33f067101c61968070812b13340384093899201c2048c4bd00e10216197807080f7130c038406d86aa01c2034c1890279017621d804e80af00f404b4053878a01c2026c0a700a500f60268013030a00f200cc35d00e2015c02e801914c901761a1834914c5015e1ae807119ce299c1a28ce0809b10c403d40498af2002a019c1bf002500ae05d888a8033337c1a38ce68027004c0198019000200ac03140198026027c0dd818900c600640264033802a018c009402f8136001c45c401380260124019802f010a0e54034403380260ddc02440138092004c021844d05ba014c02b80330172015202bc0ab03c60282024c04900ae02ac059826d045608b404c8053012a0dbc2b4802b878e03840384019803202442b2805d0ade00ec2a1856b00a6137438e808101820074049839d0e9e01b4067826f08f600ac0c7838d06e902f604f8208816b02d405e834301ad00061ae8000819b0ff403840c584160e12046c5a3011900a6150828d005102fe1fb8076807f0fd4038402380b200fc0114001800201c2002c00502f502ee002863c814b00144ad409f800a08fa04dc00513b5025600288a2811300144be404586a20e8a00ac015001e04640274015951e00540228088802b003c00a83ff008d005600a804506de2a3c28b8073058e3e245e84015951e011400a408986f20052022ca8f06fa011406f837d008a366400b407f981a301c1a18c0480df01bc0384077831601da03dc5d501a101de002898080e302ec002897680c700141344061800a053a028c0050199013e00280508093015405f8092808f00140274029800a217c003893a804b0014334400d800a21f2005c153000b002c030800d002e0014006800b00c2005404483c300c50036002800b00c2003404a8025005210c40964025801a01ec0248095004a002c03080730576011a024c00d012a0094005806100e613ac15d80e2801b0094005806100e6003403880492052002c03084eb01ea183a024c02500e20124187800b00c2029427580e3008f13ac03087b317a215b4062804718410126005804900c101c60058070804b0074005820500c201dc01280a480ef0014006800b040a00a4814804d019e09840464025861e00d2009c05500fe033a006c0250026003411e806100ee026c0cc85c28137004c00681c500c5004e1ff801280ef002c2ea80e500e3018401ec029086201c2006c3ff002606bc0058061001a01dc01e82bb057a0afc00f8df900f100f63d98bd1007a009c02080de802701dc176814700f5) (ReplayFast.packedGroup 3 0x352007c00d000e0004010800b006600140488179016e0e4a001c001004202e4003800d001600cc065800902b602cc1c2800520c6023c1ce80030046038404040098002008405c800d000a02b2003c00d000a001c000800901720122004c017000f012c0008007016601441088209000a003405680d5210e039a003c00d019e03340234001800e027c002800d00c600540048001037e06e405d8005001a018405880d3018e01fc01b802c8013001c03180bb002a027c002800d000206fc0378009070a01cc0628045002500260068015000a001c007807e800f00440668009000d00460048015000a003405180b48013)) (q (ReplayFast.packedGroup 1 0x4010800b016600cc05c800500a203547a8807500b601640074003801a001c000802101720e14042800b001202cc019800500a20074001800f210e) (ReplayFast.packedGroup 0 0x1800d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26085 : (runProg 6 (evenMask 217) (s26085,get4 s26085 0) p26085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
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
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h26 h30 h64 h72 h78 h87 h90 h92 h93 h102 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u111 := (R u108 (R u107 Z2227 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26085 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4974 u23 23) u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1129,Z5814,Z1129,Z1129⟩,⟨(R u45 Z2299 45),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3209⟩,⟨⟨(R u1 Z200 1),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1414 26),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u49 Z2532 49),(R (R Z7563 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3570⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z5233 u23 23) u87 87),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1630,(R (R Z7035 u64 64) u128 128),Z1630,Z1630⟩,⟨(R Z2757 u38 38),Z7724,(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3861⟩,⟨⟨(R Z984 u87 87),(R (R Z5548 u23 23) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u102 Z1990 102),(R Z7255 u92 92),(R u102 Z1990 102),(R u102 Z1990 102)⟩,(R u113 Z2937 113),(R (R Z4419 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5018,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1145,(R Z6732 u16 16),Z1145,Z1145⟩,⟨(R u45 Z2333 45),Z7412,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3328⟩,⟨⟨Z300,(R Z5152 u78 78),Z300,Z300⟩,⟨Z1431,(R Z6917 u16 16),Z1431,Z1431⟩,⟨(R u49 Z2591 49),(R Z7599 u30 30),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3654⟩,⟨⟨(R Z693 u16 16),Z5302,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7139 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u102 Z2779 102),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u102 Z2779 102),(R u102 Z2779 102)⟩,Z3885⟩,⟨⟨Z1001,(R (R Z5576 u23 23) u87 87),Z1001,Z1001⟩,⟨(R Z2046 u111 111),(R (R Z7289 u64 64) u128 128),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R Z2994 u90 90),Z4608⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5054,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z6775 u16 16),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7442,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3437⟩,⟨⟨(R u8 Z366 8),(R Z5177 u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1506 93),(R (R Z6945 u64 64) u128 128),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨Z2665,Z7641,Z2665,Z2665⟩,Z3759⟩,⟨⟨Z813,Z5376,Z813,Z813⟩,⟨Z1840,(R Z7185 u16 16),Z1840,Z1840⟩,⟨(R Z2839 u87 87),(R (R (R Z7795 u30 30) u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R Z4152 u78 78)⟩,⟨⟨Z1028,Z5696,Z1028,Z1028⟩,⟨(R u102 Z2078 102),(R Z7316 u16 16),(R u102 Z2078 102),(R u102 Z2078 102)⟩,(R (R Z3078 u44 44) u64 64),(R Z4911 u78 78)⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z5078 u78 78),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u26 Z1322 26),(R Z6820 u30 30),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u113 Z2515 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3493⟩,⟨⟨(R u26 Z478 26),(R (R Z5194 u23 23) u87 87),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1578,(R (R Z6981 u64 64) u128 128),Z1578,Z1578⟩,⟨(R u49 Z2688 49),Z7668,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3810⟩,⟨⟨(R u26 Z894 26),(R (R Z5427 u23 23) u87 87),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z7227,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,Z2870,(R (R Z4376 u23 23) u87 87)⟩,⟨⟨Z1098,Z5772,Z1098,Z1098⟩,⟨(R Z2206 u105 105),(R (R (R Z7342 u16 16) u64 64) u128 128),(R Z2206 u105 105),(R Z2206 u105 105)⟩,Z3158,Z4933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4978 u23 23) u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1133,Z5861,Z1133,Z1133⟩,⟨(R u45 Z2309 45),(R Z7388 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5112 u23 23) u78 78) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1418,(R (R Z6882 u64 64) u128 128),Z1418,Z1418⟩,⟨(R u113 Z2552 113),Z7571,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3614⟩,⟨⟨(R u108 Z606 108),Z5268,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z7055 u16 16),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2764,(R (R Z7731 u64 64) u128 128),Z2764,Z2764⟩,Z3866⟩,⟨⟨Z989,(R (R Z5554 u23 23) u87 87),Z989,Z989⟩,⟨(R u102 Z1994 102),(R Z7263 u30 30),(R u102 Z1994 102),(R u102 Z1994 102)⟩,(R u26 Z2953 26),Z4492⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5025,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1214,Z6752,Z1214,Z1214⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7421,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3359⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z5156 u78 78),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u93 Z1493 93),(R (R Z6922 u16 16) u92 92),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2628,(R (R Z7617 u64 64) u128 128),Z2628,Z2628⟩,Z3683⟩,⟨⟨Z724,(R (R Z5328 u23 23) u87 87),Z724,Z724⟩,⟨Z1755,(R (R Z7166 u64 64) u128 128),Z1755,Z1755⟩,⟨Z2795,(R (R (R Z7768 u64 64) u92 92) u128 128),Z2795,Z2795⟩,Z4076⟩,⟨⟨Z1005,(R (R Z5580 u23 23) u87 87),Z1005,Z1005⟩,⟨Z2054,(R Z7294 u16 16),Z2054,Z2054⟩,(R Z2998 u90 90),Z4680⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1254,Z6781,Z1254,Z1254⟩,⟨(R u49 Z2490 49),(R Z7448 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3454⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z5181 u78 78),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u93 Z1513 93),(R Z6961 u92 92),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨Z2671,(R Z7648 u92 92),Z2671,Z2671⟩,Z3763⟩,⟨⟨(R Z826 u78 78),Z5384,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1856,Z7191,Z1856,Z1856⟩,⟨Z2844,(R (R Z7829 u64 64) u128 128),Z2844,Z2844⟩,(R Z4172 u78 78)⟩,⟨⟨(R Z1037 u92 92),Z5701,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u102 Z2089 102),(R (R Z7322 u16 16) u92 92),(R u102 Z2089 102),(R u102 Z2089 102)⟩,(R u45 Z3111 45),(R Z4916 u78 78)⟩⟩,⟨⟨⟨Z161,(R Z5083 u78 78),Z161,Z161⟩,⟨(R (R u26 Z1333 26) u30 30),(R (R Z6828 u64 64) u128 128),(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u113 Z2519 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3500⟩,⟨⟨(R Z507 u78 78),Z5210,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1598 u23 23) u29 29),(R (R Z6991 u64 64) u128 128),(R (R Z1598 u23 23) u29 29),(R (R Z1598 u23 23) u29 29)⟩,⟨(R u113 Z2713 113),(R (R Z7677 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3817⟩,⟨⟨(R Z930 u90 90),(R (R Z5522 u23 23) u87 87),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u102 Z1973 102),Z7233,(R u102 Z1973 102),(R u102 Z1973 102)⟩,Z2878,(R (R Z4396 u23 23) u87 87)⟩,⟨⟨Z1105,Z5778,Z1105,Z1105⟩,⟨(R u43 Z2224 43),(R Z7349 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R Z3182 u30 30) u64 64),Z4940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4999,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1137,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1137,Z1137⟩,⟨(R u109 Z2316 109),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨(R u65 Z239 65),(R Z5132 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1422,Z6904,Z1422,Z1422⟩,⟨(R u113 Z2556 113),Z7581,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3619⟩,⟨⟨(R u45 Z622 45),Z5276,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1665,(R (R Z7081 u64 64) u128 128),Z1665,Z1665⟩,⟨Z2771,(R (R Z7739 u30 30) u92 92),Z2771,Z2771⟩,Z3876⟩,⟨⟨Z993,(R (R Z5566 u23 23) u87 87),Z993,Z993⟩,⟨Z2017,Z7276,Z2017,Z2017⟩,(R u26 Z2962 26),Z4556⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5041,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u8 Z1220 8),Z6761,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z7425 u30 30),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3378⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z5162 u78 78),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u93 Z1497 93),(R Z6928 u16 16),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2649,(R (R Z7629 u64 64) u128 128),Z2649,Z2649⟩,Z3708⟩,⟨⟨(R Z749 u16 16),(R (R Z5335 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u102 Z1770 102),(R Z7174 u16 16),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨Z2816,(R Z7778 u30 30),Z2816,Z2816⟩,Z4108⟩,⟨⟨Z1009,(R (R Z5584 u23 23) u87 87),Z1009,Z1009⟩,⟨(R u8 Z2058 8),(R Z7303 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R u43 Z3009 43),Z4708⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5066 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1304 u90 90),Z6794,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u113 Z2506 113),(R Z7454 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3460⟩,⟨⟨(R u65 Z440 65),(R Z5185 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1517 93),Z6969,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨Z2675,(R Z7653 u30 30),Z2675,Z2675⟩,Z3769⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5413,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1875,(R (R Z7201 u64 64) u128 128),Z1875,Z1875⟩,⟨Z2852,(R (R Z7841 u64 64) u128 128),Z2852,Z2852⟩,(R (R Z4200 u23 23) u87 87)⟩,⟨⟨(R (R Z1064 u23 23) u29 29),Z5756,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2155,(R Z7328 u16 16),Z2155,Z2155⟩,(R u109 Z3137 109),(R Z4920 u78 78)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5087 u78 78),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1371,Z6836,Z1371,Z1371⟩,⟨(R u49 Z2524 49),(R (R Z7522 u30 30) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3517⟩,⟨⟨(R u43 Z516 43),Z5220,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1604,(R Z7002 u30 30),Z1604,Z1604⟩,⟨(R u113 Z2720 113),(R (R Z7686 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3825⟩,⟨⟨(R Z934 u90 90),(R (R Z5529 u23 23) u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u102 Z1982 102),(R (R Z7237 u64 64) u128 128),(R u102 Z1982 102),(R u102 Z1982 102)⟩,(R Z2887 u128 128),(R (R Z4408 u23 23) u87 87)⟩,⟨⟨Z1114,Z5784,Z1114,Z1114⟩,⟨(R u108 (R u107 Z2271 107) 108),(R (R Z7357 u16 16) u92 92),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3193,Z4949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5014,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1141,Z6720,Z1141,Z1141⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),Z7406,(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,Z3317⟩,⟨⟨(R u8 Z261 8),(R Z5137 u78 78),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u26 Z1426 26),Z6910,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u49 Z2576 49),(R (R Z7588 u30 30) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3635⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5295,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z7109 u30 30),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2775,(R Z7757 u92 92),Z2775,Z2775⟩,Z3881⟩,⟨⟨Z997,(R (R Z5572 u23 23) u87 87),Z997,Z997⟩,⟨Z2022,Z7285,Z2022,Z2022⟩,Z2978,Z4584⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5045,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1240,(R Z6766 u16 16),Z1240,Z1240⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7433 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3399⟩,⟨⟨(R u8 Z359 8),(R Z5173 u78 78),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u93 Z1501 93),Z6935,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨Z2653,Z7636,Z2653,Z2653⟩,Z3716⟩,⟨⟨(R Z774 u111 111),(R (R Z5339 u23 23) u87 87),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1781,(R (R Z7178 u16 16) u92 92),Z1781,Z1781⟩,⟨(R Z2835 u87 87),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩,(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨Z1021,Z5667,Z1021,Z1021⟩,⟨(R u8 Z2068 8),(R Z7308 u16 16),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z3067,(R Z4905 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5070 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1315 26),Z6807,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u113 Z2510 113),(R Z7459 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3467⟩,⟨⟨(R u26 Z471 26),(R Z5189 u78 78),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u93 Z1554 93),(R Z6973 u30 30),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨Z2679,(R Z7658 u30 30),Z2679,Z2679⟩,Z3794⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5422 u23 23) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u108 Z1881 108),Z7220,(R u108 Z1881 108),(R u108 Z1881 108)⟩,⟨(R Z2865 u64 64),(R (R Z7848 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z4266⟩,⟨⟨(R u93 Z1077 93),Z5760,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2178 u44 44),(R (R Z7333 u16 16) u92 92),(R Z2178 u44 44),(R Z2178 u44 44)⟩,(R u109 Z3145 109),Z4928⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z5101 u78 78),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R (R Z6847 u64 64) u92 92) u128 128),(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R (R Z1409 u75 75) u92 92) u123 123)⟩,⟨(R u49 Z2528 49),(R Z7534 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3545⟩,⟨⟨Z565,(R (R Z5229 u23 23) u87 87),Z565,Z565⟩,⟨(R u93 Z1611 93),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨Z2734,(R (R (R Z7696 u64 64) u92 92) u128 128),Z2734,Z2734⟩,Z3854⟩,⟨⟨Z960,(R (R Z5544 u23 23) u87 87),Z960,Z960⟩,⟨(R u102 Z1986 102),Z7246,(R u102 Z1986 102),(R u102 Z1986 102)⟩,(R Z2892 u128 128),(R (R Z4412 u23 23) u87 87)⟩,⟨⟨Z1125,Z5788,Z1125,Z1125⟩,⟨(R u108 (R u107 Z2275 107) 108),(R (R Z7363 u16 16) u30 30),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,(R Z3205 u128 128),(R (R Z4969 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4975 u23 23) u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1130,Z5855,Z1130,Z1130⟩,⟨(R u45 Z2300 45),(R Z7379 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1415 26),(R (R Z6868 u64 64) u128 128),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u113 Z2549 113),Z7567,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3585⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5248,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z7036 u64 64) u128 128),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2760 u38 38),Z7727,(R Z2760 u38 38),(R Z2760 u38 38)⟩,Z3862⟩,⟨⟨(R Z985 u87 87),(R (R Z5549 u23 23) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u102 Z1991 102),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u102 Z1991 102),(R u102 Z1991 102)⟩,(R (R Z2942 u105 105) u123 123),(R (R Z4420 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5020,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,(R Z6739 u30 30),Z1146,Z1146⟩,⟨(R u45 Z2335 45),(R Z7413 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3339⟩,⟨⟨(R u8 Z309 8),(R Z5153 u78 78),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1432,(R Z6918 u16 16),Z1432,Z1432⟩,⟨(R u113 Z2602 113),(R Z7601 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3656⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5306,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1731,(R Z7141 u30 30),Z1731,Z1731⟩,⟨(R u102 Z2780 102),(R Z7763 u92 92),(R u102 Z2780 102),(R u102 Z2780 102)⟩,Z3886⟩,⟨⟨Z1002,(R (R Z5577 u23 23) u87 87),Z1002,Z1002⟩,⟨(R (R Z2047 u99 99) u111 111),(R (R Z7291 u64 64) u128 128),(R (R Z2047 u99 99) u111 111),(R (R Z2047 u99 99) u111 111)⟩,(R Z2995 u90 90),Z4616⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5055,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z6777 u16 16),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7443 u64 64) u128 128),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3439⟩,⟨⟨(R u8 Z369 8),(R Z5178 u78 78),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u93 Z1507 93),(R (R Z6958 u64 64) u128 128),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨Z2666,(R (R Z7642 u64 64) u128 128),Z2666,Z2666⟩,Z3760⟩,⟨⟨Z822,Z5377,Z822,Z822⟩,⟨Z1849,(R Z7186 u16 16),Z1849,Z1849⟩,⟨Z2840,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2840,Z2840⟩,(R Z4156 u78 78)⟩,⟨⟨Z1031,Z5697,Z1031,Z1031⟩,⟨Z2081,(R Z7318 u16 16),Z2081,Z2081⟩,(R (R (R Z3100 u92 92) u123 123) u128 128),(R Z4912 u78 78)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z5079 u78 78),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u26 Z1323 26),Z6822,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u113 Z2516 113),Z7484,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3495⟩,⟨⟨Z489,Z5198,Z489,Z489⟩,⟨Z1579,Z6985,Z1579,Z1579⟩,⟨(R u49 Z2694 49),Z7669,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3811⟩,⟨⟨Z906,(R (R Z5428 u23 23) u87 87),Z906,Z906⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z7228 u92 92),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,Z2872,(R (R Z4382 u23 23) u87 87)⟩,⟨⟨Z1099,Z5773,Z1099,Z1099⟩,⟨(R u43 Z2221 43),(R (R Z7343 u16 16) u92 92),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z3179 u64 64),Z4934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4992,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1134,Z5862,Z1134,Z1134⟩,⟨(R u45 Z2310 45),(R Z7390 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1419,(R (R Z6883 u64 64) u128 128),Z1419,Z1419⟩,⟨(R u113 Z2553 113),Z7574,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3615⟩,⟨⟨(R u108 Z609 108),Z5271,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1653,(R Z7056 u16 16),Z1653,Z1653⟩,⟨(R u102 Z2768 102),(R (R Z7732 u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3868⟩,⟨⟨Z990,(R (R Z5556 u23 23) u87 87),Z990,Z990⟩,⟨(R u102 Z1995 102),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u102 Z1995 102),(R u102 Z1995 102)⟩,(R u26 Z2956 26),Z4500⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5026,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u8 Z1215 8),(R Z6755 u30 30),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z2358 109),(R (R Z7422 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3372⟩,⟨⟨(R Z348 u72 72),(R Z5158 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u93 Z1494 93),(R (R Z6923 u16 16) u30 30),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2645,Z7623,Z2645,Z2645⟩,Z3684⟩,⟨⟨(R Z746 u16 16),(R (R Z5330 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1756 u38 38),(R (R Z7169 u64 64) u128 128),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2804,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2804,Z2804⟩,Z4084⟩,⟨⟨Z1006,(R (R Z5581 u23 23) u87 87),Z1006,Z1006⟩,⟨Z2055,(R Z7295 u16 16),Z2055,Z2055⟩,(R u43 Z3002 43),Z4692⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5061 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1292 93),(R Z6783 u92 92),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u49 Z2491 49),(R Z7449 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3455⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z5182 u78 78),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u93 Z1514 93),(R Z6962 u30 30),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨Z2672,(R Z7649 u92 92),Z2672,Z2672⟩,Z3764⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z5409,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R Z1859 u44 44),(R Z7192 u92 92),(R Z1859 u44 44),(R Z1859 u44 44)⟩,⟨Z2846,(R (R Z7831 u64 64) u128 128),Z2846,Z2846⟩,(R Z4176 u78 78)⟩,⟨⟨(R Z1040 u92 92),Z5705,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2092,(R (R Z7323 u16 16) u30 30),Z2092,Z2092⟩,(R u45 Z3113 45),(R Z4917 u78 78)⟩⟩,⟨⟨⟨Z165,(R Z5084 u78 78),Z165,Z165⟩,⟨Z1360,Z6832,Z1360,Z1360⟩,⟨(R u113 Z2521 113),(R Z7502 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3501⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z5213,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u93 Z1599 93),(R Z6997 u92 92),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2714 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3818⟩,⟨⟨(R Z931 u90 90),(R (R Z5526 u23 23) u87 87),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u102 Z1975 102),Z7234,(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z2879,(R (R Z4400 u23 23) u87 87)⟩,⟨⟨Z1107,Z5779,Z1107,Z1107⟩,⟨(R (R u43 Z2225 43) u44 44),(R Z7351 u16 16),(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,(R (R Z3184 u30 30) u64 64),Z4942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5000,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1138,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1138,Z1138⟩,⟨(R u109 Z2325 109),Z7399,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨Z247,(R Z5133 u78 78),Z247,Z247⟩,⟨Z1423,Z6905,Z1423,Z1423⟩,⟨(R u113 Z2557 113),Z7583,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3620⟩,⟨⟨(R u45 Z627 45),Z5279,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z7094 u64 64) u128 128),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u102 Z2772 102),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3878⟩,⟨⟨Z994,(R (R Z5567 u23 23) u87 87),Z994,Z994⟩,⟨Z2018,(R (R Z7282 u64 64) u128 128),Z2018,Z2018⟩,(R u26 Z2965 26),Z4568⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5042,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u8 Z1221 8),(R (R Z6763 u64 64) u128 128),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7429,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3392⟩,⟨⟨(R u8 Z354 8),(R Z5163 u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1498 93),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2650,(R (R Z7631 u64 64) u128 128),Z2650,Z2650⟩,Z3710⟩,⟨⟨Z752,(R (R Z5336 u23 23) u87 87),Z752,Z752⟩,⟨(R u102 Z1774 102),(R Z7175 u16 16),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2819,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2819,Z2819⟩,Z4116⟩,⟨⟨Z1016,(R (R Z5585 u23 23) u87 87),Z1016,Z1016⟩,⟨(R u8 Z2059 8),(R Z7305 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R u43 Z3015 43),Z4716⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5067 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1309 26),(R Z6796 u92 92),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u113 Z2507 113),(R Z7455 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3463⟩,⟨⟨(R (R Z455 u75 75) u105 105),(R Z5186 u78 78),(R (R Z455 u75 75) u105 105),(R (R Z455 u75 75) u105 105)⟩,⟨(R u93 Z1518 93),(R (R Z6970 u64 64) u128 128),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨Z2676,(R Z7654 u30 30),Z2676,Z2676⟩,Z3773⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5415,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1876,Z7215,Z1876,Z1876⟩,⟨Z2853,(R (R Z7842 u64 64) u128 128),Z2853,Z2853⟩,Z4220⟩,⟨⟨(R Z1065 u23 23),Z5757,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2175,(R Z7330 u16 16),Z2175,Z2175⟩,(R u109 Z3139 109),(R (R Z4923 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R Z5088 u23 23) u78 78) u87 87),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1374,(R Z6843 u92 92),Z1374,Z1374⟩,⟨(R u49 Z2525 49),(R Z7526 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3519⟩,⟨⟨(R u43 Z519 43),Z5221,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1605,(R Z7003 u30 30),Z1605,Z1605⟩,⟨(R u113 Z2725 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3826⟩,⟨⟨(R Z957 u23 23),(R (R Z5530 u23 23) u87 87),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u102 Z1983 102),(R Z7238 u92 92),(R u102 Z1983 102),(R u102 Z1983 102)⟩,(R Z2888 u128 128),(R (R Z4409 u23 23) u87 87)⟩,⟨⟨Z1122,Z5785,Z1122,Z1122⟩,⟨(R u108 (R u107 Z2272 107) 108),(R (R Z7358 u16 16) u92 92),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3202,(R (R Z4952 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5015,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1142,(R Z6721 u92 92),Z1142,Z1142⟩,⟨Z2329,Z7409,Z2329,Z2329⟩,Z3319⟩,⟨⟨(R Z272 u38 38),(R Z5148 u78 78),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u26 Z1427 26),Z6912,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u49 Z2579 49),(R Z7593 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3639⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5299,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z7117 u64 64) u128 128),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u102 Z2776 102),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u102 Z2776 102),(R u102 Z2776 102)⟩,Z3882⟩,⟨⟨Z998,(R (R Z5573 u23 23) u87 87),Z998,Z998⟩,⟨Z2032,(R (R Z7286 u64 64) u128 128),Z2032,Z2032⟩,Z2984,Z4586⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5046,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1242,(R Z6767 u16 16),Z1242,Z1242⟩,⟨Z2435,(R Z7434 u92 92),Z2435,Z2435⟩,Z3432⟩,⟨⟨(R u8 Z360 8),(R Z5174 u78 78),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1503 93),(R Z6936 u92 92),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨Z2654,Z7638,Z2654,Z2654⟩,Z3719⟩,⟨⟨(R (R Z776 u75 75) u111 111),Z5353,(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,⟨(R u43 Z1789 43),(R (R Z7179 u16 16) u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2836 u87 87),(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨Z1022,Z5669,Z1022,Z1022⟩,⟨(R u8 Z2069 8),(R Z7309 u16 16),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R (R Z3073 u44 44) u64 64),(R Z4906 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5072 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1316 26),(R Z6808 u92 92),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u113 Z2511 113),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3488⟩,⟨⟨Z472,(R Z5190 u78 78),Z472,Z472⟩,⟨Z1560,Z6975,Z1560,Z1560⟩,⟨Z2680,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2680,Z2680⟩,Z3795⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5424 u23 23) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1882,Z7222,Z1882,Z1882⟩,⟨(R Z2866 u64 64),(R (R Z7850 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z4299⟩,⟨⟨(R Z1091 u87 87),Z5769,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u108 Z2197 108),(R Z7338 u16 16),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u109 (R u93 Z3147 93) 109),Z4930⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R (R Z5103 u23 23) u78 78) u87 87),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R (R Z1410 u75 75) u92 92) u123 123),(R Z6849 u30 30),(R (R (R Z1410 u75 75) u92 92) u123 123),(R (R (R Z1410 u75 75) u92 92) u123 123)⟩,⟨(R u49 Z2529 49),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3546⟩,⟨⟨Z579,(R (R Z5230 u23 23) u87 87),Z579,Z579⟩,⟨(R u93 Z1614 93),(R (R Z7021 u64 64) u128 128),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨Z2749,(R Z7703 u30 30),Z2749,Z2749⟩,Z3858⟩,⟨⟨Z971,(R (R Z5545 u23 23) u87 87),Z971,Z971⟩,⟨(R u102 Z1987 102),(R (R Z7247 u64 64) u128 128),(R u102 Z1987 102),(R u102 Z1987 102)⟩,Z2893,(R (R Z4414 u23 23) u87 87)⟩,⟨⟨Z1126,Z5804,Z1126,Z1126⟩,⟨(R u108 (R u107 Z2276 107) 108),(R (R Z7365 u16 16) u30 30),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,(R Z3206 u128 128),(R (R Z4970 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4976 u23 23) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1131,Z5858,Z1131,Z1131⟩,⟨(R u45 Z2301 45),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3211⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1416 26),(R (R Z6873 u64 64) u128 128),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u113 Z2550 113),(R Z7568 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3609⟩,⟨⟨Z602,Z5252,Z602,Z602⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z7053 u16 16),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2762,Z7728,Z2762,Z2762⟩,Z3863⟩,⟨⟨Z986,(R (R Z5550 u23 23) u87 87),Z986,Z986⟩,⟨(R u102 Z1992 102),(R Z7259 u30 30),(R u102 Z1992 102),(R u102 Z1992 102)⟩,Z2946,Z4476⟩⟩,⟨⟨⟨Z35,Z5022,Z35,Z35⟩,⟨Z1147,(R Z6748 u16 16),Z1147,Z1147⟩,⟨(R u45 Z2336 45),(R Z7414 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3351⟩,⟨⟨Z341,(R Z5154 u78 78),Z341,Z341⟩,⟨Z1433,(R Z6919 u16 16),Z1433,Z1433⟩,⟨(R u113 Z2605 113),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3660⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5310,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1752 u38 38),(R (R (R Z7144 u30 30) u64 64) u128 128),(R Z1752 u38 38),(R Z1752 u38 38)⟩,⟨Z2782,(R Z7764 u92 92),Z2782,Z2782⟩,Z3970⟩,⟨⟨Z1003,(R (R Z5578 u23 23) u87 87),Z1003,Z1003⟩,⟨(R (R Z2048 u99 99) u111 111),(R (R Z7292 u64 64) u128 128),(R (R Z2048 u99 99) u111 111),(R (R Z2048 u99 99) u111 111)⟩,(R Z2996 u90 90),Z4620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5056,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R (R Z6778 u16 16) u64 64) u128 128),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u108 Z2479 108),(R (R Z7444 u30 30) u92 92),(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3451⟩,⟨⟨(R u8 Z372 8),(R Z5179 u78 78),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u93 Z1509 93),Z6959,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨Z2667,(R Z7645 u92 92),Z2667,Z2667⟩,Z3761⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z5378,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1850,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1850,Z1850⟩,⟨Z2841,(R (R Z7816 u64 64) u128 128),Z2841,Z2841⟩,(R Z4166 u78 78)⟩,⟨⟨Z1034,Z5699,Z1034,Z1034⟩,⟨(R u102 Z2086 102),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z3105,(R Z4914 u78 78)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5081 u78 78),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u26 Z1327 26),Z6823,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u113 Z2517 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3496⟩,⟨⟨Z500,Z5203,Z500,Z500⟩,⟨Z1582,Z6987,Z1582,Z1582⟩,⟨(R u113 Z2708 113),(R (R Z7672 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3813⟩,⟨⟨Z921,(R (R Z5429 u23 23) u87 87),Z921,Z921⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z7229 u30 30),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,Z2873,(R (R Z4384 u23 23) u87 87)⟩,⟨⟨Z1101,Z5776,Z1101,Z1101⟩,⟨(R u43 Z2222 43),(R (R Z7344 u16 16) u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z3180 u30 30) u64 64),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4996,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1135,Z5869,Z1135,Z1135⟩,⟨(R u45 Z2311 45),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u65 Z231 65),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1420,(R Z6892 u30 30),Z1420,Z1420⟩,⟨(R u113 Z2554 113),Z7576,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3616⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z5274,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,⟨Z1654,(R (R Z7059 u16 16) u30 30),Z1654,Z1654⟩,⟨Z2769,(R (R Z7736 u30 30) u92 92),Z2769,Z2769⟩,Z3874⟩,⟨⟨Z991,(R (R Z5557 u23 23) u87 87),Z991,Z991⟩,⟨Z1996,(R (R Z7271 u64 64) u128 128),Z1996,Z1996⟩,Z2958,Z4502⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5028,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u8 Z1217 8),Z6758,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7423,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3373⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5159 u78 78),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u93 Z1495 93),(R Z6925 u16 16),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2646,(R (R Z7626 u64 64) u128 128),Z2646,Z2646⟩,Z3688⟩,⟨⟨(R Z747 u16 16),(R (R Z5331 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u102 Z1768 102),(R (R Z7171 u64 64) u128 128),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R Z2809 u23 23),(R Z7776 u30 30),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z4088⟩,⟨⟨Z1007,(R (R Z5582 u23 23) u87 87),Z1007,Z1007⟩,⟨(R u8 Z2056 8),(R (R Z7297 u16 16) u92 92),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u43 Z3005 43),Z4696⟩⟩,⟨⟨⟨Z88,(R Z5063 u78 78),Z88,Z88⟩,⟨(R u93 Z1293 93),Z6788,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u49 Z2495 49),(R Z7451 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3456⟩,⟨⟨Z406,(R Z5183 u78 78),Z406,Z406⟩,⟨(R u93 Z1515 93),Z6964,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨Z2673,(R Z7650 u92 92),Z2673,Z2673⟩,Z3765⟩,⟨⟨(R Z828 u72 72),Z5410,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1862 u44 44),(R Z7193 u30 30),(R Z1862 u44 44),(R Z1862 u44 44)⟩,⟨Z2847,(R (R Z7836 u64 64) u128 128),Z2847,Z2847⟩,(R Z4186 u78 78)⟩,⟨⟨(R Z1041 u92 92),Z5706,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z2100 u72 72),(R Z7325 u16 16),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u45 Z3117 45),(R Z4918 u78 78)⟩⟩,⟨⟨⟨Z175,(R Z5085 u78 78),Z175,Z175⟩,⟨Z1362,Z6834,Z1362,Z1362⟩,⟨Z2522,Z7507,Z2522,Z2522⟩,Z3505⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z5216,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 Z1601 93),(R Z6999 u92 92),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2718 113),Z7683,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3821⟩,⟨⟨Z932,(R (R Z5527 u23 23) u87 87),Z932,Z932⟩,⟨(R u102 Z1979 102),Z7235,(R u102 Z1979 102),(R u102 Z1979 102)⟩,Z2882,(R (R Z4402 u23 23) u87 87)⟩,⟨⟨Z1108,Z5780,Z1108,Z1108⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3189,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5001,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1139,Z6714,Z1139,Z1139⟩,⟨(R u109 Z2326 109),(R Z7401 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u8 Z249 8),(R Z5135 u78 78),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u26 Z1424 26),(R Z6907 u92 92),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u113 Z2558 113),Z7584,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3632⟩,⟨⟨(R u109 Z657 109),Z5282,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z7098 u30 30),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2773,(R Z7750 u92 92),Z2773,Z2773⟩,Z3879⟩,⟨⟨Z995,(R (R Z5569 u23 23) u87 87),Z995,Z995⟩,⟨Z2020,Z7283,Z2020,Z2020⟩,(R u26 Z2966 26),Z4572⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5043,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1223 u23 23),(R Z6764 u16 16),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7430,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3393⟩,⟨⟨(R u8 Z356 8),(R Z5164 u78 78),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u93 Z1499 93),Z6933,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2651,(R (R Z7632 u64 64) u128 128),Z2651,Z2651⟩,Z3713⟩,⟨⟨Z758,(R (R Z5337 u23 23) u87 87),Z758,Z758⟩,⟨(R u102 Z1775 102),(R Z7176 u16 16),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2821,(R Z7782 u30 30),Z2821,Z2821⟩,Z4120⟩,⟨⟨Z1018,(R (R Z5586 u23 23) u87 87),Z1018,Z1018⟩,⟨Z2066,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2066,Z2066⟩,(R u43 Z3018 43),Z4732⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5068 u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u26 Z1310 26),Z6801,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u113 Z2508 113),(R Z7456 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3464⟩,⟨⟨Z459,(R Z5187 u78 78),Z459,Z459⟩,⟨(R u93 Z1547 93),Z6971,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨Z2677,(R Z7655 u30 30),Z2677,Z2677⟩,Z3774⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5419 u23 23) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1879,(R Z7217 u92 92),Z1879,Z1879⟩,⟨Z2856,(R (R Z7845 u64 64) u128 128),Z2856,Z2856⟩,Z4232⟩,⟨⟨(R Z1067 u29 29),Z5758,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R Z2176 u44 44),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2176 u44 44),(R Z2176 u44 44)⟩,(R u109 (R u93 Z3141 93) 109),Z4925⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5098 u78 78),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1377,(R Z6844 u92 92),Z1377,Z1377⟩,⟨(R u49 Z2526 49),(R Z7527 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3521⟩,⟨⟨(R u43 Z522 43),(R (R Z5223 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1608,(R Z7005 u30 30),Z1608,Z1608⟩,⟨(R u113 Z2726 113),(R Z7693 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3829⟩,⟨⟨(R Z958 u23 23),(R (R Z5531 u23 23) u87 87),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u102 Z1984 102),(R Z7239 u30 30),(R u102 Z1984 102),(R u102 Z1984 102)⟩,(R Z2890 u128 128),(R (R Z4410 u23 23) u87 87)⟩,⟨⟨Z1123,Z5786,Z1123,Z1123⟩,⟨(R u108 (R u107 Z2273 107) 108),(R (R Z7360 u16 16) u92 92),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3203,Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5016,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1143,(R Z6722 u30 30),Z1143,Z1143⟩,⟨(R u45 Z2330 45),(R (R Z7410 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3322⟩,⟨⟨(R u102 Z292 102),(R Z5150 u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u26 Z1428 26),Z6913,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u49 Z2588 49),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3641⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5300,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7124,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u102 Z2777 102),(R Z7759 u92 92),(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3883⟩,⟨⟨Z999,(R (R Z5574 u23 23) u87 87),Z999,Z999⟩,⟨(R (R Z2043 u99 99) u111 111),Z7287,(R (R Z2043 u99 99) u111 111),(R (R Z2043 u99 99) u111 111)⟩,Z2989,Z4588⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5049,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1245,(R (R Z6769 u16 16) u92 92),Z1245,Z1245⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7435 u30 30),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3433⟩,⟨⟨(R u8 Z363 8),(R Z5175 u78 78),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u93 Z1504 93),(R Z6937 u30 30),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨Z2660,Z7639,Z2660,Z2660⟩,Z3756⟩,⟨⟨Z809,Z5358,Z809,Z809⟩,⟨(R u43 Z1801 43),(R Z7183 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R Z2837 u87 87),(R Z7792 u30 30),(R Z2837 u87 87),(R Z2837 u87 87)⟩,(R Z4142 u78 78)⟩,⟨⟨Z1025,Z5670,Z1025,Z1025⟩,⟨(R u102 Z2076 102),(R (R Z7310 u16 16) u92 92),(R u102 Z2076 102),(R u102 Z2076 102)⟩,(R (R Z3075 u44 44) u64 64),(R (R (R Z4907 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5074 u23 23) u78 78) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1317 26),(R Z6809 u30 30),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u113 Z2512 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3489⟩,⟨⟨Z474,(R Z5191 u78 78),Z474,Z474⟩,⟨(R (R Z1571 u78 78) u90 90),Z6978,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u49 Z2682 49),(R (R Z7666 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3799⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5425 u23 23) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1886 u99 99),Z7223,(R Z1886 u99 99),(R Z1886 u99 99)⟩,⟨Z2867,(R (R Z7851 u64 64) u128 128),Z2867,Z2867⟩,(R (R Z4316 u23 23) u87 87)⟩,⟨⟨Z1095,Z5770,Z1095,Z1095⟩,⟨Z2200,(R Z7339 u16 16),Z2200,Z2200⟩,(R u109 (R u93 Z3150 93) 109),Z4931⟩⟩,⟨⟨⟨Z194,(R (R (R Z5105 u23 23) u78 78) u87 87),Z194,Z194⟩,⟨(R (R (R Z1411 u75 75) u92 92) u123 123),(R Z6850 u30 30),(R (R (R Z1411 u75 75) u92 92) u123 123),(R (R (R Z1411 u75 75) u92 92) u123 123)⟩,⟨(R u49 Z2530 49),(R (R Z7556 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3547⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5231 u23 23) u87 87),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1617,(R (R Z7030 u64 64) u128 128),Z1617,Z1617⟩,⟨Z2752,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2752,Z2752⟩,Z3859⟩,⟨⟨Z982,(R (R Z5546 u23 23) u87 87),Z982,Z982⟩,⟨(R u102 Z1988 102),(R (R Z7248 u30 30) u92 92),(R u102 Z1988 102),(R u102 Z1988 102)⟩,(R u113 Z2924 113),(R (R Z4416 u23 23) u87 87)⟩,⟨⟨Z1127,Z5805,Z1127,Z1127⟩,⟨(R u108 (R u107 Z2277 107) 108),(R (R Z7366 u16 16) u30 30),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,(R Z3207 u128 128),(R (R Z4972 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4977 u23 23) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1132,Z5860,Z1132,Z1132⟩,⟨(R u45 Z2306 45),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5111 u23 23) u78 78) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1417 26),(R (R Z6877 u64 64) u128 128),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u113 Z2551 113),(R Z7569 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3613⟩,⟨⟨(R u108 Z604 108),Z5256,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7054 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u102 Z2763 102),(R (R Z7729 u64 64) u128 128),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3864⟩,⟨⟨(R Z988 u87 87),(R (R Z5553 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u102 Z1993 102),(R Z7261 u30 30),(R u102 Z1993 102),(R u102 Z1993 102)⟩,Z2947,Z4480⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5023,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1201,Z6751,Z1201,Z1201⟩,⟨(R u45 Z2339 45),Z7419,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3357⟩,⟨⟨Z344,(R Z5155 u78 78),Z344,Z344⟩,⟨Z1438,(R Z6920 u16 16),Z1438,Z1438⟩,⟨(R u113 Z2614 113),Z7614,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3680⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5313 u23 23) u87 87),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1754 u38 38),(R (R Z7162 u64 64) u128 128),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2787,(R (R (R Z7765 u64 64) u92 92) u128 128),Z2787,Z2787⟩,(R (R Z4068 u23 23) u87 87)⟩,⟨⟨Z1004,(R (R Z5579 u23 23) u87 87),Z1004,Z1004⟩,⟨Z2049,(R Z7293 u16 16),Z2049,Z2049⟩,(R Z2997 u90 90),Z4676⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5057 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1253 u72 72),Z6779,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R Z2485 u111 111) u128 128),(R Z7445 u92 92),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,Z3452⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z5180 u78 78),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u93 Z1510 93),Z6960,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨Z2669,(R Z7647 u92 92),Z2669,Z2669⟩,Z3762⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z5379,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1853,Z7190,Z1853,Z1853⟩,⟨Z2843,(R (R Z7826 u64 64) u128 128),Z2843,Z2843⟩,(R Z4168 u78 78)⟩,⟨⟨(R Z1036 u92 92),Z5700,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u102 Z2087 102),(R Z7320 u16 16),(R u102 Z2087 102),(R u102 Z2087 102)⟩,(R u45 Z3108 45),(R Z4915 u78 78)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5082 u78 78),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R (R u26 Z1330 26) u30 30),Z6824,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u113 Z2518 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3498⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z5208 u23 23) u87 87),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1591,Z6988,Z1591,Z1591⟩,⟨(R u113 Z2712 113),Z7673,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3816⟩,⟨⟨Z922,(R (R Z5430 u23 23) u87 87),Z922,Z922⟩,⟨(R u102 Z1972 102),Z7231,(R u102 Z1972 102),(R u102 Z1972 102)⟩,Z2876,(R (R Z4388 u23 23) u87 87)⟩,⟨⟨Z1102,Z5777,Z1102,Z1102⟩,⟨(R u43 Z2223 43),(R Z7348 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3181 u30 30) u64 64),(R (R Z4938 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4997,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1136,Z5872,Z1136,Z1136⟩,⟨(R u109 Z2315 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3237⟩,⟨⟨(R u65 Z232 65),(R Z5128 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1421,(R Z6901 u16 16),Z1421,Z1421⟩,⟨(R u113 Z2555 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3618⟩,⟨⟨Z618,Z5275,Z618,Z618⟩,⟨Z1659,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1659,Z1659⟩,⟨(R u102 Z2770 102),(R (R Z7737 u30 30) u92 92),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3875⟩,⟨⟨Z992,(R (R Z5558 u23 23) u87 87),Z992,Z992⟩,⟨Z2006,Z7274,Z2006,Z2006⟩,(R u26 Z2959 26),Z4506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5038,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u8 Z1218 8),Z6760,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u109 Z2361 109),(R Z7424 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3375⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z5161 u78 78),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u93 Z1496 93),(R Z6927 u16 16),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2647,Z7628,Z2647,Z2647⟩,Z3707⟩,⟨⟨(R Z748 u16 16),(R (R Z5334 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u102 Z1769 102),(R Z7173 u16 16),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R Z2810 u23 23),(R Z7777 u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z4100⟩,⟨⟨Z1008,(R (R Z5583 u23 23) u87 87),Z1008,Z1008⟩,⟨Z2057,(R (R Z7298 u16 16) u30 30),Z2057,Z2057⟩,(R u43 Z3007 43),Z4704⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5064 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1299 93),(R (R Z6792 u64 64) u128 128),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3458⟩,⟨⟨(R u1 Z414 1),(R Z5184 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1516 93),Z6967,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨Z2674,(R (R (R Z7651 u64 64) u92 92) u128 128),Z2674,Z2674⟩,Z3767⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z5411,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R Z1863 u44 44),Z7200,(R Z1863 u44 44),(R Z1863 u44 44)⟩,⟨Z2850,(R (R Z7839 u64 64) u128 128),Z2850,Z2850⟩,(R Z4188 u78 78)⟩,⟨⟨(R (R Z1063 u23 23) u29 29),Z5754,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7327 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3134 109),(R Z4919 u78 78)⟩⟩,⟨⟨⟨Z187,(R Z5086 u78 78),Z187,Z187⟩,⟨Z1365,Z6835,Z1365,Z1365⟩,⟨(R u49 Z2523 49),(R (R Z7511 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3506⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z5219,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u93 Z1602 93),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2719 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3823⟩,⟨⟨(R Z933 u90 90),(R (R Z5528 u23 23) u87 87),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u102 Z1981 102),Z7236,(R u102 Z1981 102),(R u102 Z1981 102)⟩,Z2885,(R (R Z4404 u23 23) u87 87)⟩,⟨⟨Z1111,Z5783,Z1111,Z1111⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3191,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5012,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1140,(R Z6715 u16 16),Z1140,Z1140⟩,⟨(R u109 Z2327 109),(R Z7402 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨(R u8 Z258 8),(R Z5136 u78 78),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u26 Z1425 26),(R Z6908 u30 30),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2575,(R (R Z7587 u64 64) u128 128),Z2575,Z2575⟩,Z3633⟩,⟨⟨(R u109 Z659 109),Z5292,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1675 u128 128),(R (R Z7106 u64 64) u128 128),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u102 Z2774 102),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3880⟩,⟨⟨Z996,(R (R Z5570 u23 23) u87 87),Z996,Z996⟩,⟨Z2021,Z7284,Z2021,Z2021⟩,Z2973,Z4576⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5044,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1238,(R Z6765 u16 16),Z1238,Z1238⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7432,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3395⟩,⟨⟨(R u8 Z357 8),(R Z5172 u78 78),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1500 93),Z6934,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨Z2652,(R Z7633 u92 92),Z2652,Z2652⟩,Z3715⟩,⟨⟨(R (R Z773 u75 75) u111 111),(R (R Z5338 u23 23) u87 87),(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨(R u102 Z1776 102),(R Z7177 u16 16),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨Z2834,(R Z7783 u30 30),Z2834,Z2834⟩,(R Z4124 u78 78)⟩,⟨⟨Z1019,Z5666,Z1019,Z1019⟩,⟨(R u8 Z2067 8),(R Z7307 u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z3052,(R Z4904 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5069 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1311 26),(R (R Z6805 u64 64) u128 128),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u113 Z2509 113),(R Z7457 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3465⟩,⟨⟨(R u26 Z469 26),(R Z5188 u78 78),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u93 Z1549 93),(R Z6972 u92 92),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨Z2678,(R Z7656 u30 30),Z2678,Z2678⟩,Z3793⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5421 u23 23) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u108 Z1880 108),(R Z7218 u30 30),(R u108 Z1880 108),(R u108 Z1880 108)⟩,⟨Z2859,(R (R Z7847 u64 64) u128 128),Z2859,Z2859⟩,(R (R Z4258 u23 23) u87 87)⟩,⟨⟨(R (R Z1068 u23 23) u29 29),Z5759,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R Z2177 u44 44),(R Z7332 u16 16),(R Z2177 u44 44),(R Z2177 u44 44)⟩,(R u109 Z3143 109),Z4927⟩⟩,⟨⟨⟨Z191,(R Z5099 u78 78),Z191,Z191⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z6846 u92 92),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u49 Z2527 49),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3525⟩,⟨⟨(R u43 Z531 43),(R (R Z5225 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1610 93),(R Z7007 u30 30),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨Z2731,(R Z7695 u92 92),Z2731,Z2731⟩,Z3830⟩,⟨⟨(R Z959 u23 23),(R (R Z5542 u23 23) u87 87),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u102 Z1985 102),Z7244,(R u102 Z1985 102),(R u102 Z1985 102)⟩,(R Z2891 u128 128),(R (R Z4411 u23 23) u87 87)⟩,⟨⟨Z1124,Z5787,Z1124,Z1124⟩,⟨(R u108 (R u107 Z2274 107) 108),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3204,(R (R Z4967 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5017,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1144,(R (R Z6730 u64 64) u128 128),Z1144,Z1144⟩,⟨(R u45 Z2332 45),Z7411,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3327⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5151 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u26 Z1429 26),(R (R Z6916 u64 64) u128 128),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u49 Z2590 49),(R Z7598 u30 30),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3652⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5301,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2778,(R Z7760 u92 92),Z2778,Z2778⟩,Z3884⟩,⟨⟨Z1000,(R (R Z5575 u23 23) u87 87),Z1000,Z1000⟩,⟨(R (R Z2044 u99 99) u111 111),Z7288,(R (R Z2044 u99 99) u111 111),(R (R Z2044 u99 99) u111 111)⟩,Z2993,Z4600⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5053,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R Z6770 u16 16) u30 30),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R (R Z2457 u16 16) u44 44),Z7440,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3434⟩,⟨⟨(R u8 Z365 8),(R Z5176 u78 78),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u93 Z1505 93),Z6942,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨Z2663,Z7640,Z2663,Z2663⟩,Z3758⟩,⟨⟨Z810,Z5373,Z810,Z810⟩,⟨Z1837,(R Z7184 u16 16),Z1837,Z1837⟩,⟨(R Z2838 u87 87),(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩,(R Z4144 u78 78)⟩,⟨⟨Z1027,Z5671,Z1027,Z1027⟩,⟨(R u102 Z2077 102),(R (R Z7311 u16 16) u30 30),(R u102 Z2077 102),(R u102 Z2077 102)⟩,(R (R Z3077 u44 44) u64 64),(R Z4909 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z5076 u78 78),Z141,Z141⟩,⟨(R u26 Z1321 26),Z6818,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u113 Z2513 113),(R (R Z7478 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3491⟩,⟨⟨(R u26 Z475 26),(R Z5192 u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1572,Z6980,Z1572,Z1572⟩,⟨(R u49 Z2686 49),Z7667,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3800⟩,⟨⟨Z883,(R (R Z5426 u23 23) u87 87),Z883,Z883⟩,⟨(R u45 Z1904 45),(R (R Z7226 u64 64) u128 128),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2869,(R (R Z7852 u64 64) u128 128),Z2869,Z2869⟩,(R (R Z4374 u23 23) u87 87)⟩,⟨⟨Z1096,Z5771,Z1096,Z1096⟩,⟨Z2201,(R Z7341 u16 16),Z2201,Z2201⟩,(R u109 (R u93 Z3151 93) 109),Z4932⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1412 u75 75) u123 123),(R Z6851 u30 30),(R (R Z1412 u75 75) u123 123),(R (R Z1412 u75 75) u123 123)⟩,⟨(R u49 Z2531 49),(R (R Z7560 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3551⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5232 u23 23) u87 87),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1625,(R (R Z7033 u64 64) u128 128),Z1625,Z1625⟩,⟨(R Z2755 u38 38),Z7723,(R Z2755 u38 38),(R Z2755 u38 38)⟩,Z3860⟩,⟨⟨(R Z983 u87 87),(R (R Z5547 u23 23) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u102 Z1989 102),(R Z7253 u92 92),(R u102 Z1989 102),(R u102 Z1989 102)⟩,(R u113 Z2928 113),(R (R Z4417 u23 23) u87 87)⟩,⟨⟨Z1128,Z5806,Z1128,Z1128⟩,⟨(R u108 (R u107 Z2278 107) 108),(R (R Z7368 u16 16) u30 30),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,(R Z3208 u128 128),(R (R Z4973 u23 23) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26085 ok26085)
