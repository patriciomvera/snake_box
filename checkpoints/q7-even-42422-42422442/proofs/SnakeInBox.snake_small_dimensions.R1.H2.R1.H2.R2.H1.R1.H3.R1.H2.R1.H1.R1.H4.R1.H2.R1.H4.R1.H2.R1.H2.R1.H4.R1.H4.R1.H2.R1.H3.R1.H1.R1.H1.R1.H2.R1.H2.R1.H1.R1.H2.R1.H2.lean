import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s27227 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326251) (lf 8781505953182282924068) (lf 57349)) (node (lf 105014166282383) (lf 1008922877850550356) (lf 105014166282383) (lf 105014166282383)) (node (lf 5302198343) (lf 9371954882630858309662) (lf 5302198343) (lf 5302198343)) (node (lf 1925315) (lf 1071979320014913604) (lf 1925315) (lf 1925315))) (node (node (lf 79791760605864921497911300) (lf 3342703) (lf 936846584397103154) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 9297996761853464100880) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707800064226900869260) (lf 112163608428616) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846266603) (lf 9002677717688710758412) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593089371192508422) (lf 102265520603164) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 133602945163411) (lf 7379517368183718068248) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728707) (lf 9371900858127027437632) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 801728704534691860) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910035) (lf 1966275) (lf 1677910035) (lf 1677910035)) (node (lf 16980123835) (lf 131955086163996) (lf 16980123835) (lf 16980123835)) (node (lf 1007699) (lf 122606553661476) (lf 1007699) (lf 1007699)) (node (lf 17114783983) (lf 107762877497392) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1335443) (lf 3375425) (lf 1098969576328593446) (lf 1335443)) (node (lf 1008911880453079192) (lf 6715299469142098378768) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128106595147973) (lf 1080966176425066536) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 666607515399782408) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261243017) (lf 3506559) (lf 1098986069003108408) (lf 110512261243017)) (node (lf 10994520700901422022666) (lf 9371873810140984098832) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 131405666967751) (lf 16107864148) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104127639757) (lf 8781388846397831544844) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 26939175854093) (lf 139651063988252) (lf 26939175854093) (lf 26939175854093)) (node (lf 1387172460663029780) (lf 9298113859841822457880) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 9003002018649834406036) (lf 9298167931624653324364) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800691) (lf 747678905762365460) (lf 8523800691) (lf 8523800691))) (node (node (lf 12282159239) (lf 1008906383028650038) (lf 12282159239) (lf 12282159239)) (node (lf 69823216705567) (lf 8264898036627138740254) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056347) (lf 1004400584444756004) (lf 2056347) (lf 2056347)) (node (lf 3219847) (lf 936853186835775550) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 1044928579018096682) (lf 11074084997)) (node (lf 774711505958748292) (lf 131951059238928) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5302214667) (lf 112161729380396) (lf 5302214667) (lf 5302214667)) (node (lf 15638257863) (lf 7674584199774221926408) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 1008885487811190800) (lf 11476787339) (lf 11476787339)) (node (lf 24741897609229) (lf 1134990677302804504) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 9298023804341949300790) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438324303) (lf 1062926485121531916) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114909770817679) (lf 900827139132686376) (lf 114909770817679) (lf 114909770817679)) (node (lf 1107989974220161174) (lf 819747494782369820) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777863) (lf 1135039062526099552) (lf 1777863) (lf 1777863)) (node (lf 1908953) (lf 936830091722686484) (lf 1908953) (lf 1908953))) (node (node (lf 972865490711134356) (lf 918839888039215168) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 35738356228145) (lf 6863008537417445982238) (lf 35738356228145) (lf 35738356228145)) (node (lf 16980353229) (lf 116009885696042) (lf 16980353229) (lf 16980353229)) (node (lf 3293455) (lf 7010528450110397169700) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 1062947375842476080) (lf 13355786375)) (node (lf 1384489) (lf 9371720687753653223440) (lf 1384489) (lf 1384489)) (node (lf 100344237589254090412032012) (lf 139650191573046) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257833) (lf 1098953083654176776) (lf 15638257833) (lf 15638257833))) (node (node (lf 95117487743115) (lf 1008895936929988632) (lf 95117487743115) (lf 95117487743115)) (node (lf 15906218125) (lf 7600815246673852039192) (lf 15906218125) (lf 15906218125)) (node (lf 123709085556937) (lf 9298167921729048674362) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144045712696983758) (lf 9003056020057410568204) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1220629) (lf 12483584058) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957843482) (lf 16912449564) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 5973385241) (lf 122606285062156) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 1044925284241702948) (lf 2072701) (lf 2072701))) (node (node (lf 837756402512576650) (lf 131954818703432) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55530505183301) (lf 9371810767442782191646) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101206689) (lf 129757338239024) (lf 15101206689) (lf 15101206689)) (node (lf 3473695) (lf 801730897383931940) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1106053) (lf 3326257) (lf 9002947946860493013028) (lf 1106053)) (node (lf 8191210140627843104918) (lf 131956429316192) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503843527) (lf 94569274638376) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 5239505895649074839560) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 84122371432583) (lf 3449251) (lf 9002866889763781591090) (lf 84122371432583)) (node (lf 57728185999369) (lf 1080969473349386256) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 138551887888456) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 87970325921804) (lf 16040943819) (lf 16040943819))) (node (node (lf 113809185431687) (lf 109962102112284) (lf 113809185431687) (lf 113809185431687)) (node (lf 1089971177395601554) (lf 8264979098121896673304) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135043605) (lf 1080976074177347656) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415253) (lf 936836693356052500) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3691175955) (lf 17046986878) (lf 3691175955) (lf 3691175955)) (node (lf 138551351525548) (lf 1008922871206674460) (lf 138551351525548) (lf 138551351525548)) (node (lf 1827037) (lf 14966587448) (lf 1827037) (lf 1827037)) (node (lf 17114833137) (lf 134151156957232) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 872488965) (lf 3522881) (lf 801734195516145706) (lf 872488965)) (node (lf 303139) (lf 1080947483116503056) (lf 303139) (lf 303139)) (node (lf 128107668906181) (lf 1080969474959999016) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 765699906710355976) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793767399558) (lf 107214597963811) (lf 1062977062656868408) (lf 7379454317793767399558)) (node (lf 10994736881380117200906) (lf 1135039057157390352) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 113813078204559) (lf 138553498501216) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091597) (lf 6567806579146423091212) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44533509398543) (lf 878307491057238046) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339772796967) (lf 1135039057694261272) (lf 31339772796967) (lf 31339772796967)) (node (lf 729159) (lf 9372081008709192351820) (lf 729159) (lf 729159)) (node (lf 2089207) (lf 8707628896098669903892) (lf 2089207) (lf 2089207))) (node (node (lf 10330428896601853558792) (lf 1144014371850010678) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115691405471) (lf 1080958479172468766) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389402717) (lf 950367284521107492) (lf 8389402717) (lf 8389402717)) (node (lf 3318163) (lf 1099008062188847212) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 7674701312056231444522) (lf 13221601413)) (node (lf 1026915284114751620) (lf 86871082516496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980235) (lf 139649520484396) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 7674593206973476683784) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 89620398440472) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 6715326495137909162008) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388905489) (lf 9371873831031705026614) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735787) (lf 7674647252368028483596) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 114909770817673) (lf 1008898681950724136) (lf 114909770817673) (lf 114909770817673)) (node (lf 4362543159) (lf 954855485616750620) (lf 4362543159) (lf 4362543159)) (node (lf 2023635) (lf 14966587475) (lf 2023635) (lf 2023635)) (node (lf 8389615723) (lf 7674728321559367811092) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269787) (lf 1008913531800387648) (lf 1269787) (lf 1269787)) (node (lf 12953575585) (lf 7600878300367170224158) (lf 12953575585) (lf 12953575585)) (node (lf 1040479) (lf 1044951123436044330) (lf 1040479) (lf 1040479)) (node (lf 3408153) (lf 8707628904894762926116) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 127550328602672) (lf 11208417415)) (node (lf 57727112241189) (lf 116557896908816) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713566560397) (lf 123157785346106) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145161) (lf 8707800026287440527368) (lf 16175145161) (lf 16175145161))) (node (node (lf 112709673787525) (lf 131954482806808) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416605713) (lf 94568200896536) (lf 35737416605713) (lf 35737416605713)) (node (lf 132505178579089) (lf 7527172407557188288576) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194345) (lf 765699907113009166) (lf 16175194345) (lf 16175194345))) (node (node (lf 5704458261) (lf 12885450816) (lf 5704458261) (lf 5704458261)) (node (lf 12819325083) (lf 1135007169977434140) (lf 12819325083) (lf 12819325083)) (node (lf 15101272277) (lf 122604942131212) (lf 15101272277) (lf 15101272277)) (node (lf 2072827) (lf 765703206855852070) (lf 2072827) (lf 2072827))) (node (node (lf 1279072873654468620) (lf 1144024269602144328) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 97926681115941660810297348) (lf 1080973872335487006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 122607492333618) (lf 876647) (lf 876647)) (node (lf 3195173) (lf 8560090981101837107236) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 91263223595046) (lf 1597573)) (node (lf 88521357598865) (lf 1144037463741677664) (lf 88521357598865) (lf 88521357598865)) (node (lf 48933703852101) (lf 16107503656) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258181) (lf 630578718380752904) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187370119) (lf 3391869) (lf 8560226096787239862322) (lf 110511187370119)) (node (lf 128104447385737) (lf 1080973871395962896) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929465414) (lf 16107798604) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023324234301610) (lf 6272631652368769122316) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 711647915559436422) (lf 116561319460892) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7852204083) (lf 8265006119719660945432) (lf 7852204083) (lf 7852204083)) (node (lf 102762974726246480931749908) (lf 1080980472223924296) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566549) (lf 1098966279941685268) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893331) (lf 864791194952532022) (lf 10268893331) (lf 10268893331)) (node (lf 35738356244535) (lf 1144037459110920220) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810587) (lf 122609506451536) (lf 1810587) (lf 1810587)) (node (lf 2072817) (lf 1062947379332612146) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1062942977795948586) (lf 1409392645)) (node (lf 1351843) (lf 756683904920027152) (lf 1351843) (lf 1351843)) (node (lf 7969930299079227113608) (lf 9371900844932887904296) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547813) (lf 936836692550746120) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885787659) (lf 878288798419763216) (lf 9003056057440805912656) (lf 2885787659)) (node (lf 1053944578930204834) (lf 756688302966538264) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8191291231262545068174) (lf 139654889193596) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307497500845) (lf 8560054939110678544396) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44533509398537) (lf 131954482855966) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730989123407757334) (lf 10603446300) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 679959) (lf 9371954909019137376334) (lf 679959) (lf 679959)) (node (lf 16577880247) (lf 1062930883168043028) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573028832560971784) (lf 918841538850160698) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140200551866551) (lf 109961766567966) (lf 140200551866551) (lf 140200551866551)) (node (lf 6241820701) (lf 1062972118612672548) (lf 6241820701) (lf 6241820701)) (node (lf 3227913) (lf 747687701855387684) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7231862348606289805445) (lf 3359067) (lf 8560172049193664806954) (lf 7231862348606289805445)) (node (lf 10847144904496058220550) (lf 1080950781651435536) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8634004080183119200394) (lf 105565330604086) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1621353597059760168) (lf 882780298319101960) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 42333143965709) (lf 13087473688) (lf 42333143965709) (lf 42333143965709)) (node (lf 95119232770189) (lf 8264852997332330070040) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858317001) (lf 9371954895824997842998) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735759) (lf 882782497342423052) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 936836693155233928) (lf 1144006675268616232) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737953558553) (lf 1144006672784883740) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826967) (lf 1004396184519131144) (lf 1826967) (lf 1826967)) (node (lf 16980599027) (lf 747687708834709540) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959660571) (lf 1144019869408149568) (lf 3959660571) (lf 3959660571)) (node (lf 1597507) (lf 9371765731446508404766) (lf 1597507) (lf 1597507)) (node (lf 2089183) (lf 1098994318964588586) (lf 2089183) (lf 2089183)) (node (lf 3391773) (lf 90163711967268) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13745036271623) (lf 3309929) (lf 1062957271447273520) (lf 13745036271623)) (node (lf 31338833174537) (lf 139647641436176) (lf 31338833174537) (lf 31338833174537)) (node (lf 121510062301325) (lf 109964048269376) (lf 121510062301325) (lf 121510062301325)) (node (lf 8855486620552901755048) (lf 7674485122781442850828) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 918813498284261508) (lf 1144021517937393688) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1369121227708629008) (lf 109961363914776) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 8265082710607389065360) (lf 1080973874617188416) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507057856721) (lf 6567779558648170446862) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117108257235077) (lf 13826023502) (lf 117108257235077) (lf 117108257235077)) (node (lf 16845856947) (lf 1008911876090232860) (lf 16845856947) (lf 16845856947)) (node (lf 1843417) (lf 1044957718492545036) (lf 1843417) (lf 1843417)) (node (lf 2072797) (lf 93469226172458) (lf 2072797) (lf 2072797))) (node (node (lf 10551960965571011592206) (lf 1008918477656555596) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125908377215173) (lf 9298077834343338311710) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 122609505796152) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 855774093315080228) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 8560090982201348735014) (lf 1597575)) (node (lf 123705863954577) (lf 1144052856904466556) (lf 123705863954577) (lf 123705863954577)) (node (lf 57729796874249) (lf 7379517376979811090472) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693605) (lf 639585917098639368) (lf 7315693605) (lf 7315693605))) (node (node (lf 92919001325701) (lf 3539325) (lf 9003056040948131495986) (lf 92919001325701)) (node (lf 1044928033423917192) (lf 1080976070419251216) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644899552838074382) (lf 16107814990) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429720636300764741676) (lf 7010501415318493364236) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 927828394321764486) (lf 16107724828) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3825508373) (lf 1080976070956122136) (lf 3825508373) (lf 3825508373)) (node (lf 134705007206549) (lf 1144046260170244168) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443547861) (lf 738671706507608084) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671546515) (lf 918834390481076278) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956087) (lf 92369580261406) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728715) (lf 950352990869733412) (lf 1728715) (lf 1728715)) (node (lf 1974465) (lf 127554087092280) (lf 1974465) (lf 1974465)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 8560090984400371990570) (lf 4630683653)) (node (lf 3020234789) (lf 864770297587531792) (lf 3020234789) (lf 3020234789)) (node (lf 8560262142083443753096) (lf 1144046258022760488) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274535) (lf 6125057697579801018376) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403029131) (lf 837759150552727568) (lf 10403029131) (lf 10403029131)) (node (lf 1417261) (lf 900803493189877784) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 7600896327959819272246) (lf 1712209) (lf 1712209)) (node (lf 9298240007368015970476) (lf 76969572433932) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 88520417992845) (lf 13087604776) (lf 88520417992845) (lf 88520417992845)) (node (lf 105015642742935) (lf 131951998779420) (lf 105015642742935) (lf 105015642742935)) (node (lf 974871) (lf 9371954912317672259668) (lf 974871) (lf 974871)) (node (lf 2023669) (lf 8707664924895688933396) (lf 2023669) (lf 2023669))) (node (node (lf 119307280490633) (lf 1135014320964337722) (lf 119307280490633) (lf 119307280490633)) (node (lf 9371810785588751548574) (lf 123155906297886) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15101305045) (lf 122606686961702) (lf 15101305045) (lf 15101305045)) (node (lf 3195149) (lf 9002758795676143108132) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 97860293378096) (lf 2617368583)) (node (lf 1035927981128999074) (lf 7527028265980833103888) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535388872717) (lf 116560447045686) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621353596925313064) (lf 7674647250169005228040) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 81000834017446539126980612) (lf 864780748853870616) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 6715371531134182948888) (lf 130303739125901) (lf 130303739125901)) (node (lf 132505178595529) (lf 9371846811632964010042) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144046262788374758) (lf 1098955282677432332) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12013707411) (lf 12214255651) (lf 12013707411) (lf 12013707411)) (node (lf 3825541145) (lf 12885426204) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002143725928598) (lf 950373879711924232) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114816699) (lf 90170691354660) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671579275) (lf 954873083104755784) (lf 10671579275) (lf 10671579275)) (node (lf 1630403) (lf 7379562407478526738462) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 116011630624816) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522845) (lf 1044925280483147812) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40133852274697) (lf 3244397) (lf 1099005860212703280) (lf 40133852274697)) (node (lf 26940786647049) (lf 9297978747454954586128) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886822541) (lf 123158187999296) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742763) (lf 666609713886167052) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 1335324) (lf 1171471) (lf 1171471)) (node (lf 3959873587) (lf 138548666662936) (lf 3959873587) (lf 3959873587)) (node (lf 8855446076609772716176) (lf 8265069192104676802624) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 111830139851395719213236274) (lf 9002812826777043746830) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 954846693886673028) (lf 15033983072) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911211163) (lf 131954817695772) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777817) (lf 1004417075643023374) (lf 1777817) (lf 1777817)) (node (lf 14093884496544902529118) (lf 1062942981286101034) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88521357615247) (lf 1144026466477916236) (lf 88521357615247) (lf 88521357615247)) (node (lf 8412634141899923931268) (lf 1080980469405351966) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 1044957721847988286) (lf 1990887) (lf 1990887)) (node (lf 3195179) (lf 1071946878650089508) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 90117) (lf 3178801) (lf 9002866882067200196644) (lf 90117)) (node (lf 87421577519247) (lf 131955624009812) (lf 87421577519247) (lf 87421577519247)) (node (lf 13893181639) (lf 1135039058096914462) (lf 13893181639) (lf 13893181639)) (node (lf 1925283) (lf 1062972121565462608) (lf 1925283) (lf 1925283))) (node (node (lf 79791760605869319544422404) (lf 3482023) (lf 1044932977064607794) (lf 79791760605869319544422404)) (node (lf 31339370061833) (lf 9371783738148436525072) (lf 31339370061833) (lf 31339370061833)) (node (lf 8707854109071898132620) (lf 116561655005256) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 738678309214519308) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365067) (lf 107214866432028) (lf 87420906365067) (lf 87420906365067)) (node (lf 133603213598867) (lf 8264961083723387158552) (lf 133603213598867) (lf 133603213598867)) (node (lf 1990867) (lf 1080987068756918336) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 87970862792724) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080579607) (lf 16912449571) (lf 2080579607) (lf 2080579607)) (node (lf 16980074669) (lf 1135019264605519900) (lf 16980074669) (lf 16980074669)) (node (lf 614427) (lf 122606956314666) (lf 614427) (lf 614427)) (node (lf 17114718399) (lf 114359947362352) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1597587) (lf 3408193) (lf 8781532975879558823974) (lf 1597587)) (node (lf 1008911880453079184) (lf 6862873421732043227152) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107132035271) (lf 7379562412976084877352) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443580645) (lf 7674512142180183867400) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379382255801213173892) (lf 3539327) (lf 1044949469739221048) (lf 7379382255801213173892)) (node (lf 10994736881380184383522) (lf 1080987065535692816) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 114912858267791) (lf 138552693194836) (lf 114912858267791) (lf 114912858267791)) (node (lf 130307900154029) (lf 9002749775282748817420) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44531361898509) (lf 13087522846) (lf 44531361898509) (lf 44531361898509)) (node (lf 1387172460260261908) (lf 9371900836136794882072) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 9002984002601856041108) (lf 9371954907919625748556) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800679) (lf 765693303735009300) (lf 8523800679) (lf 8523800679))) (node (node (lf 6715326495144419672198) (lf 1008913531129298998) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216672799) (lf 9297915704756752678942) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224371956932425629850) (lf 116009483042852) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227907) (lf 1098982773421408318) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3408207) (lf 1062942977796014122) (lf 13221568645)) (node (lf 1026915284316102818) (lf 1134986279256293392) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 99740291179273090748661770) (lf 123156845821996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257831) (lf 8560027915313891016712) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 1008913528579162128) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964965) (lf 1143997876691763224) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523123217) (lf 9371810780636921724982) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438291535) (lf 1098955282677366796) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 88520417976457) (lf 918841537642201128) (lf 88520417976457) (lf 88520417976457)) (node (lf 1107986125593821334) (lf 864783491727163420) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023641) (lf 1144046261780856928) (lf 2023641) (lf 2023641)) (node (lf 135256306680024) (lf 1062930883168108564) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 972861642219094152) (lf 918841539252813888) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 175926223028280) (lf 7084369466302363254814) (lf 175926223028280) (lf 175926223028280)) (node (lf 1135030266232471756) (lf 950367284923760682) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3490065) (lf 7231889378995314442276) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134610055) (lf 3539297) (lf 1098976173398310960) (lf 10134610055)) (node (lf 26940786663461) (lf 100065222246416) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323595) (lf 105565599039546) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145189) (lf 7674701293364533772296) (lf 16175145189) (lf 16175145189))) (node (node (lf 112709673787531) (lf 1008913529116033048) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062944631225090188) (lf 8264898033328603856920) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178579145) (lf 9371954898024021098554) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107241) (lf 9003074034455920082956) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46731190509587) (lf 13087752250) (lf 46731190509587) (lf 46731190509587)) (node (lf 94905178124557991190806554) (lf 17046683676) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288969) (lf 1004392886252634124) (lf 6510288969) (lf 6510288969)) (node (lf 68727732084845) (lf 1062939682751217700) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1279038238836817932) (lf 1135017068199903304) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042054213) (lf 7527172388865490616350) (lf 55531042054213) (lf 55531042054213)) (node (lf 8302034753247350751392) (lf 130856849883184) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3490079) (lf 7010564478907416199204) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 8781695104366632828964) (lf 1138821)) (node (lf 8191210140627843104910) (lf 1135030262339436640) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13893165191) (lf 100066832859176) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 5460866824533992112136) (lf 1876069) (lf 1876069))) (node (node (lf 92918464454791) (lf 3187075) (lf 8560172053591711318066) (lf 92918464454791)) (node (lf 92919941079177) (lf 9298023783451228373008) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028331806735) (lf 139651399532616) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 936836692819181580) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124972175) (lf 109964249595932) (lf 113810124972175) (lf 113810124972175)) (node (lf 1089973376418857106) (lf 9371783742546483036184) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762974726248130400632900) (lf 1080977173688991816) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566579) (lf 1044923084413141012) (lf 8389566579) (lf 8389566579))) (node (node (lf 2080563207) (lf 17047249022) (lf 2080563207) (lf 2080563207)) (node (lf 16912957612) (lf 1144030862041055260) (lf 16912957612) (lf 16912957612)) (node (lf 1810643) (lf 116011228725310) (lf 1810643) (lf 1810643)) (node (lf 2089201) (lf 97867272749106) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 93462246850602) (lf 1409359877)) (node (lf 319523) (lf 9297843639466133225488) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 9298023796645367906344) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676933) (lf 87970057420808) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793767399556) (lf 107215269134371) (lf 1071984262045827128) (lf 7379454317793767399556)) (node (lf 102815948431499) (lf 1144046256412147728) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532717199) (lf 139653010145376) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091565) (lf 765688906225369100) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 26939175837705) (lf 900827138461597726) (lf 26939175837705) (lf 26939175837705)) (node (lf 34638441930791) (lf 1144046256949018648) (lf 34638441930791) (lf 34638441930791)) (node (lf 974937) (lf 1080980472626577486) (lf 974937) (lf 974937)) (node (lf 2023655) (lf 9002776801278559600660) (lf 2023655) (lf 2023655))) (node (node (lf 10330573011789929414664) (lf 1144021519950659638) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691372703) (lf 100066161770526) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321693) (lf 950373881590972452) (lf 6510321693) (lf 6510321693)) (node (lf 3326211) (lf 1099009161700474990) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 8560145027595900534826) (lf 11074183301)) (node (lf 1368103) (lf 6715326490739862650896) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 9371864818334892130348) (lf 15772278987) (lf 15772278987)) (node (lf 9076870068535266164902) (lf 8560036922513145774088) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 107212584484888) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 7379409281792660979736) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750395921) (lf 8265096208204882935862) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192090831) (lf 8560090967907697573900) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 720655664502898824) (lf 131954482937896) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825655849) (lf 1008898681950502940) (lf 3825655849) (lf 3825655849)) (node (lf 1728663) (lf 1004379691844468744) (lf 1728663) (lf 1728663)) (node (lf 8389615675) (lf 9002893894868871446548) (lf 8389615675) (lf 8389615675))) (node (node (lf 2080612379) (lf 131954281570368) (lf 2080612379) (lf 2080612379)) (node (lf 1581247) (lf 7822239229252087496734) (lf 1581247) (lf 1581247)) (node (lf 778271) (lf 1044957720505810986) (lf 778271) (lf 778271)) (node (lf 3424537) (lf 8781415881189735350308) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 129749620293680) (lf 13356032135)) (node (lf 31339370061863) (lf 123154966773776) (lf 31339370061863) (lf 31339370061863)) (node (lf 130305886871693) (lf 16107651130) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175145129) (lf 9002947931467330224136) (lf 16175145129) (lf 16175145129))) (node (node (lf 112711552868493) (lf 1134996726496591896) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416572945) (lf 100065759117336) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085524113) (lf 7600959383852160712768) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192074449) (lf 87970460073998) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46731190509573) (lf 13087801408) (lf 46731190509573) (lf 46731190509573)) (node (lf 16845889723) (lf 864793387331960860) (lf 16845889723) (lf 16845889723)) (node (lf 14564368585) (lf 1004410478438940684) (lf 14564368585) (lf 14564368585)) (node (lf 16980599021) (lf 91270202916902) (lf 16980599021) (lf 16980599021))) (node (node (lf 10478164980977407000588) (lf 927853686511222860) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115943859833552900) (lf 9298059819944828796958) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 1098994319501459506) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 8707664933691781955620) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 936839987327270950) (lf 1138823)) (node (lf 106113677910169) (lf 138554572824700) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729796874309) (lf 138549740404776) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 7674476113383164837896) (lf 7047258149) (lf 7047258149))) (node (node (lf 84122371432581) (lf 3416479) (lf 8781587025672157134898) (lf 84122371432581)) (node (lf 92919873962120) (lf 9298059812248247402512) (lf 92919873962120) (lf 92919873962120)) (node (lf 100948774286038799349235726) (lf 138552156323916) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 738667307924226060) (lf 1941613) (lf 1941613))) (node (node (lf 7600770206283894702214) (lf 123156241842204) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3422855189) (lf 1080969473886257176) (lf 3422855189) (lf 3422855189)) (node (lf 134704738771141) (lf 1080987069293789256) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852564565) (lf 6272631656766815633428) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671562903) (lf 878307492667850806) (lf 10671562903) (lf 10671562903)) (node (lf 35738356244511) (lf 138554572242972) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827019) (lf 130856850292846) (lf 1827019) (lf 1827019)) (node (lf 2072801) (lf 1098976176351641650) (lf 2072801) (lf 2072801)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 1098971775351783466) (lf 2483134469)) (node (lf 1368227) (lf 9663905808) (lf 1368227) (lf 1368227)) (node (lf 8560226109437932765320) (lf 9298167911833444024360) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15369543845) (lf 1044923083607834632) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033271307) (lf 13087408144) (lf 9003083092232709718120) (lf 5033271307)) (node (lf 1053936882281627786) (lf 10200776728) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125297806) (lf 7084387493895012302902) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298240007368016167116) (lf 8707628891700623392780) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10035389073414974177288) (lf 1134996726899245086) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105015642841255) (lf 864777994168942620) (lf 105015642841255) (lf 105015642841255)) (node (lf 778263) (lf 1144046260572897358) (lf 778263) (lf 778263)) (node (lf 17114783975) (lf 1098959680723877908) (lf 17114783975) (lf 17114783975))) (node (node (lf 88520954929301) (lf 954870335869190202) (lf 88520954929301) (lf 88520954929301)) (node (lf 140200551866527) (lf 112160789856286) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389369933) (lf 1071979317867429924) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 7010510435711887654948) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3391835) (lf 8707746001783609655338) (lf 1105927)) (node (lf 100616656707719) (lf 9297870661063897497616) (lf 100616656707719) (lf 100616656707719)) (node (lf 1679437) (lf 109963377180726) (lf 1679437) (lf 1679437)) (node (lf 13282128667113555558440) (lf 936823494652854280) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 42334217707533) (lf 819744752580083736) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125925) (lf 1080950782188306456) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573325) (lf 9372080996614564446262) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773485263) (lf 936825693676175372) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 936836693155217544) (lf 1144021519011135528) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 31339772715033) (lf 11543085084) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023623) (lf 122604673695752) (lf 2023623) (lf 2023623)) (node (lf 16980599019) (lf 765702107344224292) (lf 16980599019) (lf 16980599019))) (node (node (lf 2080595987) (lf 1144021520621748288) (lf 2080595987) (lf 2080595987)) (node (lf 565315) (lf 7084387480700872769566) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 1099000916034355242) (lf 1826975) (lf 1826975)) (node (lf 3440925) (lf 855774093315014692) (lf 3440925) (lf 3440925)))) (node (node (node (lf 22541666164743) (lf 3342697) (lf 1044949469739221040) (lf 22541666164743)) (node (lf 57728185999399) (lf 6863008529720864587792) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306155323533) (lf 112163071557696) (lf 130306155323533) (lf 130306155323533)) (node (lf 1925227) (lf 720657313635139596) (lf 1925227) (lf 1925227))) (node (node (lf 918828891648401546) (lf 107212987154460) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1369129474381414416) (lf 116558433779736) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8855378520966094717072) (lf 8265060184905422045248) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175177937) (lf 738668407972724750) (lf 16175177937) (lf 16175177937))) (node (node (lf 83572884127876) (lf 14227767331) (lf 83572884127876) (lf 83572884127876)) (node (lf 12550758555) (lf 131954280759324) (lf 12550758555) (lf 12550758555)) (node (lf 15101272217) (lf 1062972117002059788) (lf 15101272217) (lf 15101272217)) (node (lf 16980549869) (lf 93469226237994) (lf 16980549869) (lf 16980549869))) (node (node (lf 10551960982613777399830) (lf 1008918479804039244) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111478853765) (lf 1080977170870419486) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 127558314950712) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 936838887815708708) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 9002812839971183280166) (lf 1204363)) (node (lf 106113677861009) (lf 684626310076760080) (lf 106113677861009) (lf 106113677861009)) (node (lf 99135754527527676485877828) (lf 7527091329569755938856) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564549) (lf 7674485120582419595272) (lf 7852564549) (lf 7852564549))) (node (node (lf 92919001391241) (lf 3359103) (lf 9003074055346641010738) (lf 92919001391241)) (node (lf 127554691580040) (lf 9298077826646756917264) (lf 127554691580040) (lf 127554691580040)) (node (lf 114912858300615) (lf 138552290541646) (lf 114912858300615) (lf 114912858300615)) (node (lf 110016824868412175078228012) (lf 7231862344203410636812) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 927828394254614662) (lf 138549404860444) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7852204069) (lf 9371864807339775852568) (lf 7852204069) (lf 7852204069)) (node (lf 134704470204565) (lf 1080977173957427276) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461525) (lf 7674584206371291693076) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159251) (lf 918841538581725238) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956063) (lf 6715371534432717832222) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 1004396186398179364) (lf 2056403) (lf 2056403)) (node (lf 1843393) (lf 129753110380600) (lf 1843393) (lf 1843393)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 8707664936990316838954) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 900799095143366672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 9372080988917983051816) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 738665108900970504) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 878304191582781456) (lf 11476770955) (lf 11476770955)) (node (lf 26941055131685) (lf 954846689523630104) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523156041) (lf 9297996782744185028662) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298226494919463764140) (lf 855760899175481356) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114908697059469) (lf 819747502097350696) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802505322663) (lf 1134993975837704220) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038938879508502) (lf 1135039061720793172) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023657) (lf 9002812830075578630164) (lf 2023657) (lf 2023657))) (node (node (lf 119307817394313) (lf 1144016570873266234) (lf 119307817394313) (lf 119307817394313)) (node (lf 1144019871287689374) (lf 16107421726) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15101305037) (lf 122606687027238) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 765702099828031524) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 882803388063301680) (lf 9597689991)) (node (lf 1035920284480454790) (lf 1080956279209656336) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928820162573) (lf 123157516910646) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145191) (lf 9002812823478508863496) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000834017453136398098442) (lf 878307490654584856) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11611185293) (lf 7084306412609045069848) (lf 11611185293) (lf 11611185293)) (node (lf 114912858284177) (lf 9298077849736501100602) (lf 114912858284177) (lf 114912858284177)) (node (lf 1080995317913796814) (lf 7674701295563557027852) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12013723795) (lf 12215148598) (lf 12013723795) (lf 12013723795)) (node (lf 35737953443865) (lf 14227767324) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777753) (lf 1004417075240370184) (lf 1777753) (lf 1777753)) (node (lf 16846315707) (lf 855774099891798052) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550660251) (lf 954873085252239432) (lf 12550660251) (lf 12550660251)) (node (lf 1663171) (lf 7822284265248361283614) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 122608700391472) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3359007) (lf 1062939679261065252) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926016521) (lf 3309933) (lf 1099008059235991600) (lf 40134926016521)) (node (lf 57727649128485) (lf 9371765723749927010320) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306960629901) (lf 16107700288) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449960523) (lf 6567707499954620760076) (lf 7449960523) (lf 7449960523))) (node (node (lf 43432789811215) (lf 1597468) (lf 43432789811215) (lf 43432789811215)) (node (lf 7718002739) (lf 139648178307096) (lf 7718002739) (lf 7718002739)) (node (lf 696403) (lf 1080977173152120896) (lf 696403) (lf 696403)) (node (lf 16577896691) (lf 738678309751390228) (lf 16577896691) (lf 16577896691))) (node (node (lf 116558232961156) (lf 1966115) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001528610987) (lf 1144024264971190300) (lf 138001528610987) (lf 138001528610987)) (node (lf 761931) (lf 950349691261059092) (lf 761931) (lf 761931)) (node (lf 14093884496544902398014) (lf 1098971778305130538) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 105014166282395) (lf 1144026468625399884) (lf 105014166282395) (lf 105014166282395)) (node (lf 8412670170696942895236) (lf 9298113863140357341214) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 1099000917376532542) (lf 1892547) (lf 1892547)) (node (lf 3244331) (lf 1098968476816965668) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 90119) (lf 3211569) (lf 8781532974780047196196) (lf 90119)) (node (lf 105014032031887) (lf 1135023667417153620) (lf 105014032031887) (lf 105014032031887)) (node (lf 15503794375) (lf 1144046257351671838) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 1062977070374420584) (lf 1990851) (lf 1990851))) (node (node (lf 79791760605869320014209030) (lf 3424627) (lf 1062947375842525234) (lf 79791760605869320014209030)) (node (lf 57728186064937) (lf 7379562399781945344016) (lf 57728186064937) (lf 57728186064937)) (node (lf 8707854107422429315212) (lf 123158724870216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 765699906978791436) (lf 15906726059) (lf 15906726059))) (node (node (lf 113809185431691) (lf 105564055535644) (lf 113809185431691) (lf 113809185431691)) (node (lf 837769598262853778) (lf 9297978751853001097240) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728659) (lf 9298167925027583557696) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 855771900063236116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910023) (lf 16912769148) (lf 1677910023) (lf 1677910023)) (node (lf 12886425772) (lf 1144026463994478620) (lf 12886425772) (lf 12886425772)) (node (lf 1007643) (lf 14966587440) (lf 1007643) (lf 1007643)) (node (lf 9408965512754617893054) (lf 127554087092272) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 8560226090190170095654) (lf 7158066364012550996100)) (node (lf 8265006124671624741008) (lf 7084234350616960499728) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 128107132035269) (lf 7822284270745919422504) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 9002677715489687502856) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454313395251101828) (lf 107213658325027) (lf 1071971067906097208) (lf 7379454313395251101828)) (node (lf 10994736873683535806474) (lf 9298167898639304491024) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 131405666967695) (lf 139652204838996) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823949) (lf 8781397853597086302220) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 26939175854089) (lf 819744752982736926) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499191) (lf 9298167903037351002136) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 1135039061183922252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800631) (lf 6567806583544469602324) (lf 8523800631) (lf 8523800631))) (node (node (lf 1253401) (lf 1135007172595253302) (lf 1253401) (lf 1253401)) (node (lf 11732696719620923932726) (lf 9371702681051725103134) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 6510321749) (lf 122606552809508) (lf 6510321749) (lf 6510321749)) (node (lf 3252619) (lf 1098992669026058320) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 1098971775351849002) (lf 10000375941)) (node (lf 8412490009117514285188) (lf 1143993478645252112) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893214411) (lf 16107536428) (lf 13893214411) (lf 13893214411)) (node (lf 16040911047) (lf 747672308155727880) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 1144003925214478352) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964941) (lf 6198817661073102192664) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412305) (lf 9371846809433940754486) (lf 53331750412305) (lf 53331750412305)) (node (lf 1648386740300103782) (lf 801717703244398604) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 114908697043081) (lf 1008898681950502947) (lf 114908697043081) (lf 114908697043081)) (node (lf 1107989974220062870) (lf 900812289282998300) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777815) (lf 9372081019704308629600) (lf 1777815) (lf 1777815)) (node (lf 2056315) (lf 1098959680723943444) (lf 2056315) (lf 2056315))) (node (node (lf 972865490711134344) (lf 954870336271843392) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 175926223028272) (lf 7379517371482252951582) (lf 175926223028272) (lf 175926223028272)) (node (lf 794719) (lf 1004410480452206634) (lf 794719) (lf 794719)) (node (lf 3522833) (lf 7674611236765148987428) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 107756703383600) (lf 11208351879)) (node (lf 31338833174565) (lf 105562780467216) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912724082829) (lf 112162668904506) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638241481) (lf 7674728314962298044424) (lf 15638241481) (lf 15638241481))) (node (node (lf 112711552835723) (lf 131951596167192) (lf 112711552835723) (lf 112711552835723)) (node (lf 35737416605737) (lf 9297915701458217795608) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724066449) (lf 1144046259230720058) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194349) (lf 738678309348737038) (lf 16175194349) (lf 16175194349))) (node (node (lf 1946361877) (lf 12885426211) (lf 1946361877) (lf 1946361877)) (node (lf 12819325107) (lf 864791188308672540) (lf 12819325107) (lf 12819325107)) (node (lf 6510288921) (lf 950352989259120652) (lf 6510288921) (lf 6510288921)) (node (lf 1711436586065756252) (lf 1071946882005975076) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10478164980977407000588) (lf 1135017070347386952) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734143692805) (lf 7600959365160463040542) (lf 46734143692805) (lf 46734143692805)) (node (lf 843877) (lf 134154579509296) (lf 843877) (lf 843877)) (node (lf 3522847) (lf 7231925407792333471780) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 9003074047650059616292) (lf 1204357)) (node (lf 8191210140627843072142) (lf 1135030264486920288) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8486430125394151096454) (lf 105564391079976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 720652915320127496) (lf 7315726437) (lf 7315726437))) (node (node (lf 110510650499207) (lf 3219847) (lf 8781532982476628590642) (lf 110510650499207)) (node (lf 128104447402149) (lf 9371810759746200797200) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028197556239) (lf 116561923440716) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846250155) (lf 1062937482385784844) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955787) (lf 112161125400604) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825623077) (lf 7379562404179991855128) (lf 3825623077) (lf 3825623077)) (node (lf 102762089264516544363790356) (lf 9298086864632337252424) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679253) (lf 1062937482922655764) (lf 7852679253) (lf 7852679253))) (node (node (lf 3691241495) (lf 837769590141796387) (lf 3691241495) (lf 3691241495)) (node (lf 16913006764) (lf 131956428505116) (lf 16913006764) (lf 16913006764)) (node (lf 1810635) (lf 122608298491966) (lf 1810635) (lf 1810635)) (node (lf 2089185) (lf 882803394237464626) (lf 2089185) (lf 2089185)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 855777391849898026) (lf 2483101701)) (node (lf 352291) (lf 9371630615761105649680) (lf 352291) (lf 352291)) (node (lf 128107668971721) (lf 1080976072029863976) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676901) (lf 87970057486344) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 878285499884830736) (lf 1099005860212703288) (lf 1138699)) (node (lf 129205167038635) (lf 9372080975723843518480) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405532684431) (lf 16913399932) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057627309) (lf 7010528436916257636364) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361882121) (lf 954870333990141982) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638307680279) (lf 9372080980121890029592) (lf 34638307680279) (lf 34638307680279)) (node (lf 729111) (lf 9371900865823608832078) (lf 729111) (lf 729111)) (node (lf 2023607) (lf 801722100888240148) (lf 2023607) (lf 2023607))) (node (node (lf 10330573028832560988180) (lf 864793393975787578) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 140200686117023) (lf 102265185058846) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241820749) (lf 1004417077119418404) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 747687701318516772) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 8707718980185845383210) (lf 13221666949)) (node (lf 10846928731713944436742) (lf 7084261372214724771856) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13893197963) (lf 1080987067414741036) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 7674611221371986198536) (lf 1908841) (lf 1908841))) (node (node (lf 15944059559941) (lf 878288798956634136) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403915789) (lf 7526983234382605828120) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750363153) (lf 9298113876334496874550) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735783) (lf 8707664920497642422284) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 936828446616682632) (lf 1134999476013858856) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3825655833) (lf 131952669949980) (lf 3825655833) (lf 3825655833)) (node (lf 1827015) (lf 1004392885984198664) (lf 1827015) (lf 1827015)) (node (lf 8523833403) (lf 9002947938064399990804) (lf 8523833403) (lf 8523833403))) (node (node (lf 1946378259) (lf 131954483134528) (lf 1946378259) (lf 1946378259)) (node (lf 12953575585) (lf 8264961087021922041886) (lf 12953575585) (lf 12953575585)) (node (lf 1843423) (lf 1062965521945559082) (lf 1843423) (lf 1843423)) (node (lf 3522841) (lf 9002776810074652622884) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 134148203675696) (lf 7305658333200028598407)) (node (lf 26940786663433) (lf 16107307024) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724033677) (lf 138550948364346) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789159081) (lf 720654015100207116) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112711552835717) (lf 1135014318682636312) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132547092496) (lf 102264782405656) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 132505178546321) (lf 7822320312737077985344) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194321) (lf 87970460139534) (lf 16175194321) (lf 16175194321))) (node (node (lf 5704491029) (lf 13423370312) (lf 5704491029) (lf 5704491029)) (node (lf 12550824107) (lf 1008908577555300380) (lf 12550824107) (lf 12550824107)) (node (lf 1777877) (lf 950373879980359692) (lf 1777877) (lf 1777877)) (node (lf 2072821) (lf 91270202982438) (lf 2072821) (lf 2072821))) (node (node (lf 1279072873654419468) (lf 954875282128011340) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 117111747322053) (lf 9371846796239801221150) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 1099000916571226162) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 8781451909986754379812) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1044926379994775590) (lf 1204359)) (node (lf 123705863954585) (lf 139654084190334) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535120437257) (lf 139649252048936) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 9002641686692668473352) (lf 7852630117) (lf 7852630117))) (node (node (lf 92918464454789) (lf 3441021) (lf 9002947954557074407474) (lf 92918464454789)) (node (lf 127554691580068) (lf 9371846788543219826704) (lf 127554691580068) (lf 127554691580068)) (node (lf 100949364644900102929465358) (lf 139651667968076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792233005) (lf 6567779557548658819084) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927820697673220230) (lf 123158389325852) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7852154917) (lf 1080973871932833816) (lf 7852154917) (lf 7852154917)) (node (lf 134704738771093) (lf 9298167929425630068808) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662549) (lf 738671705970737172) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268893319) (lf 900819991971561526) (lf 10268893319) (lf 10268893319)) (node (lf 69823350956091) (lf 139654083887132) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056415) (lf 134155385176180) (lf 2056415) (lf 2056415)) (node (lf 2072769) (lf 107762877497400) (lf 2072769) (lf 2072769)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 801734195918815274) (lf 4630618117)) (node (lf 1400995) (lf 819734300642738192) (lf 1400995) (lf 1400995)) (node (lf 8560262138234951729288) (lf 9371954888128416448552) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892455) (lf 1062937482117349384) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 819744752043212816) (lf 2885804043) (lf 2885804043)) (node (lf 8633913990596238000266) (lf 819738698689249304) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125265038) (lf 7379535399074901999670) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007368016167084) (lf 9002776796880513089548) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10035389090457605750796) (lf 1135014319085289502) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 100617327796375) (lf 900806791724777500) (lf 100617327796375) (lf 100617327796375)) (node (lf 974919) (lf 1080987070099095636) (lf 974919) (lf 974919)) (node (lf 17114783927) (lf 801722101290909716) (lf 17114783927) (lf 17114783927))) (node (node (lf 84122774184073) (lf 1008908582051905594) (lf 84122774184073) (lf 84122774184073)) (node (lf 140200551833759) (lf 113260301500446) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241755165) (lf 1098994318561935396) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 7674593222366639472676) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 9003056036550084984874) (lf 1006706695)) (node (lf 127005875314855) (lf 9371657637358869921808) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928551710789) (lf 112162400469046) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282128667113555558440) (lf 1044909887320358920) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 42334217805837) (lf 878301993096364056) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234445) (lf 9297870665461944008728) (lf 11611234445) (lf 11611234445)) (node (lf 132505178595533) (lf 8265006138411358617658) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773452495) (lf 1044912086343680012) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10134659219) (lf 11544059948) (lf 10134659219) (lf 10134659219)) (node (lf 4362543145) (lf 12214255644) (lf 4362543145) (lf 4362543145)) (node (lf 1630359) (lf 122604673761288) (lf 1630359) (lf 1630359)) (node (lf 16980598971) (lf 90170691289124) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959676955) (lf 918844288233209928) (lf 3959676955) (lf 3959676955)) (node (lf 614467) (lf 1080966175753977886) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 14965735472) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 882795691481890852) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40133852209157) (lf 3178861) (lf 1098992666072973360) (lf 40133852209157)) (node (lf 57727112241161) (lf 7084369458605781860368) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629957) (lf 113262583201856) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976939) (lf 6051198665889813790732) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891447050372) (lf 92369915805724) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215908654132547092496) (lf 123155503644696) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8855446076609906966672) (lf 9298077853035035983936) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175145169) (lf 7010501416418004992014) (lf 16175145169) (lf 16175145169))) (node (node (lf 954846693886673028) (lf 14227767363) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16845856939) (lf 1135012667535654940) (lf 16845856939) (lf 16845856939)) (node (lf 1777865) (lf 1071979316256817164) (lf 1777865) (lf 1777865)) (node (lf 16980484317) (lf 882798996190953514) (lf 16980484317) (lf 16980484317))) (node (node (lf 10551960982613777399822) (lf 131955087138892) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377247941) (lf 9298086841542593069086) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 134154579509304) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 1044925280483213348) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335435) (lf 3277119) (lf 936839987327336486) (lf 1335435)) (node (lf 123705863905425) (lf 5829855753602429288464) (lf 123705863905425) (lf 123705863905425)) (node (lf 99135164195684672269221896) (lf 8264961092519480180776) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564517) (lf 720657313366704136) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187435657) (lf 3383707) (lf 1044942872669356088) (lf 110511187435657)) (node (lf 127554691563656) (lf 9371864802941729341456) (lf 127554691563656) (lf 127554691563656)) (node (lf 131405666967755) (lf 139651802185806) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057873101) (lf 8560027917512914272268) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1187857) (lf 138551552344092) (lf 1187857) (lf 1187857)) (node (lf 7852204053) (lf 8265096191712208519192) (lf 7852204053) (lf 7852204053)) (node (lf 9003002018649834406084) (lf 9371873843126332932172) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513980628) (lf 8707601874500905631764) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10671546503) (lf 954863187500105782) (lf 10671546503) (lf 10671546503)) (node (lf 34638576148511) (lf 7084306415907579953182) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728667) (lf 122606552743972) (lf 1728667) (lf 1728667)) (node (lf 1144052859925168320) (lf 130852622024760) (lf 1144052859925168320) (lf 1144052859925168320)))) (node (node (node (lf 9463472261) (lf 3391821) (lf 9002812842170206535722) (lf 9463472261)) (node (lf 95119098552453) (lf 918813493921284112) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302231115) (lf 100067101294636) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 6567779555349635563528) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 878307490117713936) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131661) (lf 1008889885857382424) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 9371783759039157452854) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007367613317292) (lf 882782497342357516) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 88520417992841) (lf 837761900606865448) (lf 88520417992841) (lf 88520417992841)) (node (lf 855784546461073558) (lf 1144001175226662940) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777875) (lf 1144046260975550548) (lf 1777875) (lf 1777875)) (node (lf 2007273) (lf 855765297222058004) (lf 2007273) (lf 2007273))) (node (node (lf 720660063086346376) (lf 900825489529700416) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1144019871287656606) (lf 138549069316126) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 14832804045) (lf 116009885630506) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 6567806592340562624548) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 936846584397054000) (lf 10134560903)) (node (lf 8486322021408760414342) (lf 9371702673355143708688) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551661581) (lf 16107618358) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404841) (lf 936823494652919816) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81000834017453136196747268) (lf 900827138058944536) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 15906218149) (lf 7379454317788934766616) (lf 15906218149) (lf 15906218149)) (node (lf 123709085573265) (lf 9371864826031473524794) (lf 123709085573265) (lf 123709085573265)) (node (lf 1144046262788374734) (lf 8560172032700990390284) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 12013756563) (lf 12214362166) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 15033171996) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 1044957718224109576) (lf 6510288981) (lf 6510288981)) (node (lf 16846250171) (lf 882795697656070180) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 1008916278633300040) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 8265006123018195828766) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348688) (lf 122609505796144) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408159) (lf 1071946878650023972) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40134926082057) (lf 3342701) (lf 855781789896474674) (lf 40134926082057)) (node (lf 31338833158153) (lf 7084387473004291375120) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898132676) (lf 138551351017536) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960491) (lf 666609714423037964) (lf 7449960491) (lf 7449960491))) (node (node (lf 43432789794827) (lf 100066497314844) (lf 43432789794827) (lf 43432789794827)) (node (lf 102816619585683) (lf 6863008534118911098904) (lf 102816619585683) (lf 102816619585683)) (node (lf 942163) (lf 9298086860234290741312) (lf 942163) (lf 942163)) (node (lf 16846332147) (lf 765699907515662356) (lf 16846332147) (lf 16846332147))) (node (node (lf 116558434312324) (lf 1966243) (lf 116558434312324) (lf 116558434312324)) (node (lf 9224227823600260169882) (lf 954875276826345500) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007709) (lf 950352989795991572) (lf 1007709) (lf 1007709)) (node (lf 14093884496544365527102) (lf 97867272699952) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88521357582479) (lf 1008922871206674467) (lf 88521357582479) (lf 88521357582479)) (node (lf 8412670172895966150788) (lf 9371900839435329765406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 1004417079266902084) (lf 1892515) (lf 1892515)) (node (lf 3260715) (lf 7674701308757696561188) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 8781587017975575740452) (lf 77978150488493595035746308)) (node (lf 8191075032088930599054) (lf 1144030866671910996) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13490512007) (lf 9372080983420424912926) (lf 13490512007) (lf 13490512007)) (node (lf 1990819) (lf 1071986468652433516) (lf 1990819) (lf 1990819))) (node (node (lf 79791760605869320014209028) (lf 3252619) (lf 1098976173398360114) (lf 79791760605869320014209028)) (node (lf 57727649128457) (lf 8265006115321614434320) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854109071898083468) (lf 16107765832) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846282987) (lf 87970325856268) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365063) (lf 107215269134364) (lf 87420906365063) (lf 87420906365063)) (node (lf 1089973376620322978) (lf 9371765728147973521432) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1744981) (lf 9371954901322555981888) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 882793497827508244) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 16913031292) (lf 3691192343) (lf 3691192343)) (node (lf 16913006778) (lf 131955220398108) (lf 16913006778) (lf 16913006778)) (node (lf 104576584825608356753915930) (lf 122607493185586) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089213) (lf 129753110380592) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1089541) (lf 3506497) (lf 8781587019075087368230) (lf 1089541)) (node (lf 1008911880453030032) (lf 7526956208386795044880) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 114912455598217) (lf 8265006128515753967656) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 738678308946083848) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454317793297612932) (lf 1597475) (lf 1098992666072973368) (lf 7379454317793297612932)) (node (lf 90068884532266470469812234) (lf 9371954874934276915216) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532717255) (lf 16107962464) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057823917) (lf 765688905688498188) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44531361898505) (lf 878301993499017246) (lf 44531361898505) (lf 44531361898505)) (node (lf 34638441930803) (lf 9371954879332323426328) (lf 34638441930803) (lf 34638441930803)) (node (lf 729171) (lf 1144046260438679628) (lf 729171) (lf 729171)) (node (lf 2023667) (lf 765693304271880212) (lf 2023667) (lf 2023667))) (node (node (lf 31337759285257) (lf 1135014320695902262) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115691405495) (lf 94568603549726) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321741) (lf 1004407181514620964) (lf 6510321741) (lf 6510321741)) (node (lf 3293443) (lf 1099005863165591656) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3211601) (lf 7231979454286396899370) (lf 11074117765)) (node (lf 1026913085091496068) (lf 6198817656675055681552) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15772262603) (lf 138550008840236) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 747672308692598792) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 1144021517400522768) (lf 13624500363) (lf 13624500363)) (node (lf 26941055082509) (lf 86871619387416) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 9371864823832450269238) (lf 53331750395977) (lf 53331750395977)) (node (lf 1648378493627318350) (lf 7231925394598193938444) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 114909770817677) (lf 1008898686447255592) (lf 114909770817677) (lf 114909770817677)) (node (lf 9076653868811560468630) (lf 918826688060915740) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 1144052859924365436) (lf 1728711) (lf 1728711)) (node (lf 8523849851) (lf 9002866873271107174420) (lf 8523849851) (lf 8523849851))) (node (node (lf 972865490711117960) (lf 1008911880586788928) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 175926222979120) (lf 7527091324072197799966) (lf 175926222979120) (lf 175926222979120)) (node (lf 778319) (lf 1004417077522071594) (lf 778319) (lf 778319)) (node (lf 3375385) (lf 8560054952304818077732) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355835527) (lf 3195235) (lf 114354578456624) (lf 13355835527)) (node (lf 22542605918217) (lf 109960827043856) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871749) (lf 116560715481146) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638241449) (lf 8560226073697495678984) (lf 15638241449) (lf 15638241449))) (node (node (lf 95117487743109) (lf 131951596429336) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055115281) (lf 9371702677753190219800) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085556881) (lf 9372080998813587701818) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192107217) (lf 747685508603494414) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46731190542357) (lf 12886237248) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325099) (lf 1008906378532012060) (lf 12819325099) (lf 12819325099)) (node (lf 5973286937) (lf 1004396184787566604) (lf 5973286937) (lf 5973286937)) (node (lf 1711436586065690716) (lf 1098968479770247204) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1279072873654468628) (lf 1144024267454660680) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 97926681079912863791333380) (lf 8265042151815214858270) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 116010422566962) (lf 876645) (lf 876645)) (node (lf 3178789) (lf 7674647265562168016932) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 9003083054849314373668) (lf 1335429)) (node (lf 8191210140077751713934) (lf 1144037461594194016) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1646665) (lf 116559507521576) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 630578717843881992) (lf 7852597349) (lf 7852597349))) (node (node (lf 92919001325703) (lf 3375485) (lf 9002893911361545863218) (lf 92919001325703)) (node (lf 128104447402121) (lf 7527172381168909221904) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028197523471) (lf 123158993305676) (lf 61028197523471) (lf 61028197523471)) (node (lf 15772246187) (lf 1098966279404814348) (lf 15772246187) (lf 15772246187))) (node (node (lf 113810124955783) (lf 116559171977244) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825623061) (lf 7822284261949826400280) (lf 3825623061) (lf 3825623061)) (node (lf 102762974726248130400632852) (lf 9371873840927309676616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329300565) (lf 1071944682177413140) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3691175943) (lf 837769597188259894) (lf 3691175943) (lf 3691175943)) (node (lf 1564735) (lf 1135030259721961500) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 116012436684880) (lf 2056413) (lf 2056413)) (node (lf 2089153) (lf 936846589766008882) (lf 2089153) (lf 2089153)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 882798990016774186) (lf 4630585349)) (node (lf 417827) (lf 711647907975233552) (lf 417827) (lf 417827)) (node (lf 8560262142083443769540) (lf 9371873823335123632168) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547845) (lf 882793497022201864) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 107212047613968) (lf 1099008059235991608) (lf 1006739467)) (node (lf 837764100167843978) (lf 711652306021744664) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8781650092566125297862) (lf 17047617662) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590605) (lf 7231889365801174908940) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44533509398541) (lf 1008913529518686238) (lf 44533509398541) (lf 44533509398541)) (node (lf 93696104730989123407855638) (lf 756691601501437980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974931) (lf 1080987069696442446) (lf 974931) (lf 974931)) (node (lf 17114783987) (lf 81367618945044) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330573028832560988168) (lf 878307492936286266) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015911309471) (lf 105563719991326) (lf 105015911309471) (lf 105015911309471)) (node (lf 8389369941) (lf 1044957720103157796) (lf 8389369941) (lf 8389369941)) (node (lf 3547567) (lf 6567788577942053109796) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 8781505956480817807402) (lf 13221798021)) (node (lf 10847144912192706764834) (lf 8264852992934283558928) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15772246155) (lf 102266795671606) (lf 15772246155) (lf 15772246155)) (node (lf 1621353597059760200) (lf 74770549178376) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 24740957921293) (lf 756694357796782104) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611234469) (lf 7822131139562495524888) (lf 11611234469) (lf 11611234469)) (node (lf 12396576851988690042896) (lf 9298167919530025418806) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 132507192058063) (lf 9002812825677532119052) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 936836693155233932) (lf 1135014319756378152) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 35737953558569) (lf 1134999473395925020) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023647) (lf 950352988990685192) (lf 2023647) (lf 2023647)) (node (lf 17114833147) (lf 9003074038853966594068) (lf 17114833147) (lf 17114833147))) (node (node (lf 1946378251) (lf 1135014321366990912) (lf 1946378251) (lf 1946378251)) (node (lf 1581217) (lf 9297978755151535980574) (lf 1581217) (lf 1581217)) (node (lf 1827023) (lf 1062972119015325738) (lf 1827023) (lf 1827023)) (node (lf 3375389) (lf 801730896981262372) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3228009) (lf 1062953972912341040) (lf 1122313)) (node (lf 57727649128487) (lf 138548129792016) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306960662733) (lf 139650460008506) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638012073) (lf 639588116121894924) (lf 15638012073) (lf 15638012073))) (node (node (lf 774698310208405636) (lf 1144003925751349272) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1369129474381414440) (lf 105563317338136) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8855446076609906966728) (lf 8265042170506912530496) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175177961) (lf 855771899660582926) (lf 16175177961) (lf 16175177961))) (node (node (lf 117108257235091) (lf 13691805772) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824091) (lf 954868679756480540) (lf 12550824091) (lf 12550824091)) (node (lf 14564368537) (lf 1004417075508805644) (lf 14564368537) (lf 14564368537)) (node (lf 2072813) (lf 1044926383753330726) (lf 2072813) (lf 2072813))) (node (node (lf 1302559) (lf 954875284275494988) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 1080976071358775326) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 122608297689144) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 9002812838871671652388) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 801731996895559718) (lf 1335431)) (node (lf 106113677910161) (lf 139654084452478) (lf 106113677910161) (lf 106113677910161)) (node (lf 57729259970569) (lf 7084369471799921393704) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 720654014831771656) (lf 7315693637) (lf 7315693637))) (node (node (lf 110510650499205) (lf 3506557) (lf 8781695112063214223410) (lf 110510650499205)) (node (lf 1044928033423917192) (lf 8265060158517142978576) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929432590) (lf 116562057658446) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788191944845590572) (lf 738667308461096972) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 927828394321764490) (lf 16107462684) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7852154901) (lf 9371846792941266337816) (lf 7852154901) (lf 7852154901)) (node (lf 121510330671253) (lf 9371954905720602493000) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549845) (lf 6567779561946705330196) (lf 16980549845) (lf 16980549845))) (node (node (lf 12282175639) (lf 900827140072210486) (lf 12282175639) (lf 12282175639)) (node (lf 35738356211743) (lf 1144052852273938460) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826971) (lf 1004393987374891044) (lf 1826971) (lf 1826971)) (node (lf 1974497) (lf 114359947362360) (lf 1974497) (lf 1974497)))) (node (node (node (lf 2483200005) (lf 3424585) (lf 7231925411090868355114) (lf 2483200005)) (node (lf 1466531) (lf 837748699420655632) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443769480) (lf 1135039058768003112) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449944167) (lf 1098966279136378888) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 878301992559493136) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578863022218) (lf 864774695634042904) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092016033906830) (lf 7527109351664846848054) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855504637150434525356) (lf 801717702841729036) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 79724190736521) (lf 1144021518340046878) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968418983) (lf 1008893184392282140) (lf 135801968418983) (lf 135801968418983)) (node (lf 581655) (lf 9298167936022699835476) (lf 581655) (lf 581655)) (node (lf 16577781943) (lf 7674647256766074994708) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954912905) (lf 1135009371618508858) (lf 88520954912905) (lf 88520954912905)) (node (lf 1144019871287689398) (lf 116558836432926) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 8389369885) (lf 1099000915631702052) (lf 8389369885) (lf 8389369885)) (node (lf 3178765) (lf 8560036937906308562980) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3375457) (lf 9003074050948594499626) (lf 2617319431)) (node (lf 819747502366670982) (lf 7084306408210998558736) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 59928551710733) (lf 113261912113206) (lf 59928551710733) (lf 59928551710733)) (node (lf 1621353597059530792) (lf 801715504221143048) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 80999653353768227677749252) (lf 837759151089598488) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15906218155) (lf 9371657641756916432920) (lf 15906218155) (lf 15906218155)) (node (lf 114912858316945) (lf 9371810782835944980538) (lf 114912858316945) (lf 114912858316945)) (node (lf 9372026984762366017742) (lf 1062926485121597452) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403094675) (lf 1144008874291871788) (lf 10403094675) (lf 10403094675)) (node (lf 4362543129) (lf 12482723868) (lf 4362543129) (lf 4362543129)) (node (lf 2023575) (lf 1004410478170505224) (lf 2023575) (lf 2023575)) (node (lf 17114816755) (lf 801730904363253796) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671579283) (lf 927851487487967304) (lf 10671579283) (lf 10671579283)) (node (lf 1614019) (lf 9371783745845017919518) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 122608297689136) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490077) (lf 936838887815643172) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666230281) (lf 3195245) (lf 1062977062656868400) (lf 22541666230281)) (node (lf 31339370061861) (lf 8264961079325340647440) (lf 31339370061861) (lf 31339370061861)) (node (lf 121509793800333) (lf 116561118134336) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742795) (lf 6272559594774731063308) (lf 7315742795) (lf 7315742795))) (node (node (lf 918828891648401540) (lf 107213658325020) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466419) (lf 16107372568) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906933904) (lf 7822347334334842257472) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085498367919587536) (lf 936826793187737614) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 116558434312338) (lf 14228676692) (lf 116558434312338) (lf 116558434312338)) (node (lf 105015911276699) (lf 1144019866924613660) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564270233) (lf 122606285078542) (lf 14564270233) (lf 14564270233)) (node (lf 2089087) (lf 1044928582776586282) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777367054) (lf 1135019267223158860) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111747289221) (lf 8265096195010743402526) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 134155384815672) (lf 1925351) (lf 1925351)) (node (lf 3162411) (lf 1062939679261130788) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 1044926379994841126) (lf 1597579)) (node (lf 1008894837821472912) (lf 83572547584016) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99135754527527676485877768) (lf 9371765736944066543656) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6778560549) (lf 6567707497755597504520) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261177481) (lf 3408255) (lf 1071964470836232248) (lf 110512261177481)) (node (lf 1400875) (lf 1080977169930895376) (lf 1400875) (lf 1400875)) (node (lf 114912858300559) (lf 123159530176596) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873069) (lf 8707601870102859120652) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9346855575561) (lf 139648916504604) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852040213) (lf 1080980469002698776) (lf 7852040213) (lf 7852040213)) (node (lf 8117540287063797563540) (lf 1080987069562224716) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 9002749779680795328532) (lf 2023543) (lf 2023543))) (node (node (lf 12282224791) (lf 954870335600754742) (lf 12282224791) (lf 12282224791)) (node (lf 69823216705591) (lf 7600815249972386922526) (lf 69823216705591) (lf 69823216705591)) (node (lf 1663131) (lf 950357388916310052) (lf 1663131) (lf 1663131)) (node (lf 3187075) (lf 134151156957240) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 882798990016839722) (lf 10000343173)) (node (lf 125905692598437) (lf 1008885487810871312) (lf 125905692598437) (lf 125905692598437)) (node (lf 7181295691) (lf 105564659515436) (lf 7181295691) (lf 7181295691)) (node (lf 16577798375) (lf 738665109437841416) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403045515) (lf 1008885487810928656) (lf 10403045515) (lf 10403045515)) (node (lf 59926672416811) (lf 131951596109848) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523155985) (lf 8265006136212335362102) (lf 44535523155985) (lf 44535523155985)) (node (lf 1957999) (lf 936825693676109836) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059465) (lf 864783498371137576) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107989974220161190) (lf 11274616860) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827033) (lf 9372081013107238862932) (lf 1827033) (lf 1827033)) (node (lf 2007257) (lf 882786895388934164) (lf 2007257) (lf 2007257))) (node (node (lf 7969714099905612644488) (lf 900827140743299136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1581121) (lf 139648580960286) (lf 1581121) (lf 1581121)) (node (lf 16980353237) (lf 950357389318963242) (lf 16980353237) (lf 16980353237)) (node (lf 3326221) (lf 765702100364902436) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 1044932977064558640) (lf 11208302727)) (node (lf 1035927981061849222) (lf 1080958478232944656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947140) (lf 138550679928886) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257865) (lf 1044909887320424456) (lf 15638257865) (lf 15638257865))) (node (node (lf 81000834017453136398098436) (lf 954870333587488792) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130303739076749) (lf 7527028270378879615000) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178595473) (lf 9371900854828492554298) (lf 132505178595473) (lf 132505178595473)) (node (lf 1144046262788341966) (lf 8781695091172493295628) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 7748434236364146507923) (lf 13087719478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 1966108) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 5973385289) (lf 1004380791624548364) (lf 5973385289) (lf 5973385289)) (node (lf 9372081034555501134010) (lf 936838893184614436) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 12550627467) (lf 131954818441288) (lf 12550627467) (lf 12550627467)) (node (lf 46734412161093) (lf 9298023791147809767454) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457315920) (lf 127558314950704) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440927) (lf 1098968476816900132) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 882803388063350834) (lf 79790579942186610048679940)) (node (lf 57728185999397) (lf 1080966174814453776) (lf 57728185999397) (lf 57728185999397)) (node (lf 8117504253868195217548) (lf 139650862661696) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 8707529812508821061644) (lf 16040960235) (lf 16040960235))) (node (node (lf 43432789794823) (lf 107214597963804) (lf 43432789794823) (lf 43432789794823)) (node (lf 133603213631667) (lf 7084369463003828371480) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745107) (lf 8265096213702441074752) (lf 1745107) (lf 1745107)) (node (lf 16443662515) (lf 87970862727188) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 1966147) (lf 1237015) (lf 1237015)) (node (lf 12953542829) (lf 1008918473160097820) (lf 12953542829) (lf 12953542829)) (node (lf 761883) (lf 116008409235476) (lf 761883) (lf 761883)) (node (lf 14093884494345342271550) (lf 10737877040) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 105014166282391) (lf 1008922871206674499) (lf 105014166282391) (lf 105014166282391)) (node (lf 1630279) (lf 9298167906335885885470) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1044957722250641476) (lf 1990891) (lf 1990891)) (node (lf 3309867) (lf 8707718976887310499876) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p27227 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4356057812101ad0a8611482bb054142ee2b585589cd7013428d817a9cd301ac12e4e678c921562732c04d21fd21be443886e9cbb077c0ee80249cb3019412f4e538bfe1b62726c065056617dc12f4e498c7a1ba489f4e238c5a1ad270dc88710f1384e0238249846209226adc7750ed642fa6acc3d30c3614241f54475846242ea233c47508ce168a3e6c1af0f5f1ebc3e6487d8bd621d444588648fef019c2ac43fd87ae0ff23dcc06b0ab11ea631e86708f4b08c402382db04811e7e33c822d0f3d1e86032825a8c171ee41e4c88d1009093e12783c90572182c73582dd0f41182e12782310c16091c0258e23008e384c01383c905721fcc73283d321aa186c16782dd1c9a39a43d280b108ba0a9424387b68c170f246ad83c90572093c3168e1b1c9a39a43d2860b0fe6399486a879f8162117443e43c9849e394c1188243048218b40238e691c921ea2127d0d5049e0d7411883c91cba44cc72c87f71cd60c743cf47f7846244523cfce230096056412485f106150f2672e83c905ba39a21e4ce671cb20b3c72682b921aa093c1ae867905b6384c058879f1cd60c7471183c905491e7e1678e4d0572399c72c82db1c2602c433c826121aa093c1ae8e5304621bfc18382a50fee1e7c4018d59226d399e72e83111cd60c3c71190d505720b3c72682db1c2602c416e8e690cf208f48a29137051a399c306887d8d3221d43cf911c8f5b1eb443e47f191161fc286ac22d1c9a0b3c1178e59045a44e47264e1b859e1ea2127ce530462093c70d82b90486090431680471cd239261658e129c37093c1188e1b0c5a0b741214e1b849e1e8473587a9059e39343d28e690c2a1fcc73287f91ab70b6c70947f98162117488982a68fe708c40278633048d1ef630a83d3006a11741f587110d351ea67348231223209047328047228e384a3d2ce69046219cc33c8e4d059e435412047a19cd208c43188243048e009c023804f0096384c7328e230f4a19e43d047a59cd2185c22e83d30d3221e443d87a50f5220c43de83eb02da037405887a1859e3932127ce5304c2356c72c8e5d061e0c448a191331c4639ac72682b9047a0b6c16e8e1b1c2639a43fb87f90cf21e7c3d0880310ea1fcc8a282ef0d320d242f2860d049e399c1468e48a29321d434c514789021174620513384620c3c1888e23226639aa8a2c45308ba43fc732514384620c3c1888e231cd60b3c899c04b0c620922731c3d900ce12b4322840c9ab7394c11891331c46012c0ac8d5b049217c4316830b1cd2398c8a282bf2285451613082ef10061e7c3fb914122870db472651418cf20a8a731d1331c4608c40258d5b049217c40ac830b1ca60d9473183c11cb9356e6ad8e5ca27f1e0c36c4d5b9ab60b3c72682b904c2394c16d83651c26398c05883c1054244ee3fb879f10060bba359c6b322631a0434185a29c370ae489d8e529ab70b3c72682b92266388c16d82dd1c2639a40588679054e0f263fb87f90f3e1e8440187f31cba0564118830b0e061c0430283050096098472983c91ab30ccc8988e6287930c946ac8d5b1c9209340298059004a386c06180bf0b4605cc0bd81970ade16fc1a281c507920e1a89ec1a1068944ce8998e4d059e44e611891390bde17c41b6830b00360ad289cc2310492002c006836d061617fc15a5133a26644e472e513ba26a0a8c709867905be39a289cc2b904c20c7473582db05ba384c73480b10cf20a9c3fb879f10d621d489b828d1cce183434c845308ba3994895840f0cad44de39e829aa267397418e91331cd544d605882bd054144ce1308e53046218c4124800d008e446c709836501620af473182a10fee1e7c4018e5d22630f04177512f911a1fe2896c685056544ae1eb804f0c660fe2894c3d7009e18cc1fd51278ada148a243c88b0fed1206243858d090144962248482a2471a6c06e887b224321543de511f910e20c288ec7f70549446e37f830aa23308c4027863304891fae44387eaa22f1a3c06382b4a22b18c437f830b001a09223dbc7b7105a03740b683eaa2271a643fb888b10e9444631b86508d7b16e42b485e28d731ae42f786bca21f08b402c8250823322743ed4117822e004c08c510d818e168a885c6470cfe1b8241cc883107144262e684ff0ad21562214c42908421562883c68b0db544166ed8dd90ab11a3634682b28daf43f436b51038eba1d6c3045101a1a6083c21cc1d9004910ce21c8541086543fe1eb851b0c5e0ff287ec6890d0e168a87dc577038543e62bb81c4a1ef216432cc8931091195e32c85e50cad43d60ec80c8a1e7212c44487d2a1e31f44877c89310b143b621e8460a1d70ebc62d45338a7214cc3bd50e98b9e100c22284d10961439e7228e4f04e6395236fc68b056d1b7636f85f70db943963ed889d0f8d438e2bc81c4a1c3172c0ea874d03ea437e3bd90dd8fc6218445050db83a20d7a0e3c68f0b4506f60e38545037943661b980c50569211e417888d108d435e33c8696a1ab002c15950d38332075c10746af8da60452350c6a10d5e1822868c5cb0396431a867c1db041143361a4839105f20cba865c0a10869432617c8320a18f0e5c86150c58b8a15742d285daa18706340f950c18b4e132c23045d78aca175a85fc0b9017a168a85ec6030bde42ee0258248a173056418450b7845208ea85ac04501e1) (q (ReplayFast.packedGroup 6 0x1d5e1d792188e5f1cbc3ab47e9846a1fa288bc235222d434e2e990d2a4db06440df526b8aea19a43a1420f8ba6083a934c1f10b06124a933c01502f149960c385d78aca17140d791eb0bad498e22284828f9b1f34431471b863e388228ec4ff0e361472930c5cf0806156292fc1c1038a05bc42751b38ba646ca8c4c3af033e0d026f2c5091bc9386e38891889063386c418525d8b6e4732929c71124a5496e0e590dca31313ec2db9188a4b3213444b5257832e070a8c4c76502da462242fc5c510bd495608181070049494e2db9178a403064c90045db8b8a176a8e5d1cb0351494610a91a0a49f173410a9156a49b172c0c181f2a2f716c40b391cc883f130420f50f3846245ea3a9c16123b51d463a987510c1120de44488368a1b13ec0b391cd21e61432412d1eb03511f4644981610fa247323e5c7cb111220941e147d990561f62925c193042202740df489b913a172444d877aa4931d342e4839f0e4a1dea923c5ab0e9a49160e883a1236f46dc921c52d0a56437a920c74d073e480a91fc0e9004948f627d850ca47703440f4484982ce212291cd16b1045107e200841ea46f0584290c56d0a4145e60b69178a46b05b40f35233862e079a3d3c00710aa1e9a918c5ab039647c62e591f0a45f0d541e1522d830606b2915c39b078548a60b081e6a187172c1d190c2909b218442647c590561f12420c89d1081297e1758a5ea25b00f407741b1846a44b20d4c1b10a5a06a2913c5850afa079a912c1ad244747a4412452189fe1482198c52d0a560cc28ecc4ff23b1454e27f91528a3b0fc428e45218e2e1482910c72d0689487e3c88c44a1cf405414490e6a43b059c0f351678b96459a90dd18d1045437e2e490dea33717248cd52198ba6067c0ed820ea42f07448fc52158aaa154c1a05207888a168a19fc5c50b521d1c903433d867a155c19f52138fae218444b50dfa1be07ca908c1970ade07028d0c5d3234145968b283c4a37316442c491b8a41f027487c484f8126022401248119022205e4498816901f2274407453b913a213c29d520d8e5e1ccc304520b8b0a468a414c82b105121164418844a41301e40d750dd8b960e8c86e52078ef646a42ed520587220f0a901c2f921b548062e983b3219d47fe18e81aaa3fb140c2d151fb89be12d28fcc16503cd47de03c81aaa2f7189c121515983961d1c1d081e722b245ea8fac1e722b2226a8cec5d3233947ce2e983ab23e6016c10651f38ba60eac8dd915503ae009286ec74721ba430a8e3c563099a17628cec3a9219d14862df852090bf16ac8ce47db9042209c44e88610fb6217c8e381f2a29b13fc8a651f1a33a060c43181f30fcb20ac3f244e78b76139c2f151ef8b5615948ce91ed835a47ae42d91e991121f2a8f3c72b0e4e18228f2c89d22f5437686e91a2a2cf459c0f94891912622443b351e38e8e46628f0c821104e227443087db10be07cc2bf85daa3330e648cc91a4a2cb459444d51cf8b9216ac8e751bda37a1f6a8d5c04502e6006c07a47578a061d5c382512789fe449a3f1c7e323560f128efc5d10eb20ecc3c251dd89fe16f429051db89fe14828ecc3ed0a39475e31086b4a3ab13fc28e51d390c2217a8e8c1590609473e2b291af0bb547360e881e6a397079c8b587c8a393072c0c1915d03e5439687281ac880f060c8c540ab833a101c2ac40a98152002405551c78a5a176a8e2c16722f313ec8bc51c38e961d928e0c579038146fe1a6832ea36f17248db51bd913a215a8bdc5c922f546ee2e983ab2373067c10451b78bb6215c44e917b8fb6226c8bd51b58af245ca8cac5c9232945f62db917ca367076408182069093158427d8848902720ac40951b1a18a46be1e191ad90be46ae4308826a353215c8d3c89d113546962e4872507321dea8d1c5c90e4a0e8c3bd51a1875e067c867517d873645f28cfc57f0ec946762b285daa3371dec8ccc89b113a20841e151978736172c8cac5a922c245fc448852b112621642ed519383aa1d2c2e5818d05f20e741af881711261f740f951918e4a0e648bf518fa1de1d928c6c8931121462e2e5839303aa07ca8c4c8951096143a8c3c84d10c2225c3b251858eca43bc86251758af245d2425c8891095460e2d8918189f6157428790f7218945fe2e4874722c21dec4488893113d212628781ad1092224c3e4517d8b921d1c8b0889111261f7444f917b83e614e43bd51798a1e45de42588890fa6079a8bac21303260702877d0ef112145ce0cb81c0a2e313fc38c90fd0c1145be43087e2a2db43c40f3516b91261f428b4c39721a2459e1e187db22cb22744105163832e1cd41a051618e8e1d928afc1cb21a245760f3915b8fb6456644e87cea2af064c86746bd8b9a1af28aac1d9041108ee01d823aa2a716f41f6851ea2a31a2c36c4e69846619247344e678e56399a886c5ff0c0605741854e59846a436488682b29ab7011407a487f85c2356a3f4c68501760b6415a43c985da0f243f4481d8c86396207bc7730c521aea079c0f3001603da3fec81d10fe1ff28a7c579038545362dc8520a2971cb42ba866f0e85451e06082b29ab7011407a8d5b071945162d190bf08d203d28a1c76f071920ce42a8832a27f11ac23d85a2a273056489bc04502e544ce33c869aa23b18fc3045115880e009287fc3d30a120fa2150c0b50541) (ReplayFast.packedGroup 6 0x5540d152678012499a9acc04b26af18c412453558306439492643fd809a0ff29a9c0790bad4d462be85daa69f1dfc8d485d8885b10b421185588c83190431f8558a69b08b415d823aa6971c949a4d33d0bb10b7e31682df04914d1e0858206a68b061c0d6525987be48f2897d25922c106c616c81b090270ab430448119026228a197c18705f20e7c392924110220cba736d12f1009385e7368e1702563baa976c5ab25d94d0e050819721f14d060b2888aa67f121c152531f82ca4c7a99ec89b10ad4cee3eb881882fb1704354847c82ef05f40068176a673059c4455337a592125a99ac5750cd210ba999c64304bd4cc63618850a65f0bfc38e532d8b0e1f3a995c16526530d34445532781820092430c0c110c14c963a38e1a9c471a147115323a2da217a990d0f110bd4c7e1a681aca63b430c42b531b87b6168a98cc5a50bb14c5e36884aea62b46f486253138e22470a988c44509094c3e0ea83a10e9a46da986c0fb03e145e603b9178a61720d43f753098daa1b4c304530783b204341035305839607ca981c40d0ab14c063a5858690370d7c40d8898a5ff112424252fd871e433a97dd2ed21e2176a97cd1d30bb54bde05b80eea5eb1d643c252f3832e0712978d1b31c994bbe42c9289a2d6463494452ed8396079a975d1d30bb94ba60478195229d4b9e3938704a5cb155c0e052e38b3e120a970c0fb03e949962009264a5bf16942ae84c707be4a3a96ec10900494a46948850ea5b7019412f51498bd6452296cc6770b0d4b5e8de85d8a5ab026c0de52d381360712968c2ff0e094b3e2a085550385110e392928a800f110c00352cd8cce1822965c63307f94b26422885ca58f064c0e252c5897a4992961c39d03aa49d2960c05f05294afe1f69184a57b01241fc52bb906e107295cc5af02d21c4428752b78ad61c641f891d4a56b1cd41da8784907b03e410747d5907a1f52959c66f0cce0fe2958c05b01454abe00a8172a55b21143f052ab8e8e1de2954c043007a1202953c04501dd482e2c2877aa18704648d3920b21854a9622586cb095d4a8e0ed820ea54300fc051529f803605ca3a9c7070ea512ae87e84ab08a14a76224847ea5371004249483b8ca220ec43652998c521ad294bc4470b454a5605b80f4a28306848a0476b8ed6168a949c5ab0bb6072c42b811903e14a4632c88590bb54a3e91e865910b21762946c19900494a2e3a3877aa513489c3b251f38aea19bc8f98434a50f18bc1fc4f4987be3d22942c445095d0f261e490b6a50710f424952818b06124a87bc5d921ee143a93fc19902bd49f63d38850a4f718941fc52798b6e470a89ec253227949de05d80f4a4d3013c3198248a4cb10f4248525fa2d621da8fdc5ab24e547ce2a98742a3df47548f0c04d07f11e8e3d180d8a393111425851c788c6168a3d1c7a30f7547163968742a30b100c217518182c247728bcc35324c945c601f80430a3d01860308558a2b30fd48ea51418336009289ac56d0e7a10ac8ea51018e2a45c23dbc3d30f6d43862e392689c9b15bc92f47f98c2e1fe252fc5b122f122760cf91f2912716a48c2488d8b6e4562445c5c523dd22262e291e0910f172c8e448858b6247123edc5c50fb5220e2e99100910316948c048778b6e47e23cfc2c50f3d21ce1d090e085cb0b9452f48698b9e47ea433c5c5238d08ee30f823a90cb16dc8b040ab8ba602aa430c2351c9920ae1169134849b08b48a041f58b9607d2115c22b0499177e2e285de84a308ac12842a5845a0a92153c22d054d0a8e11682a2855308b415443e787a60f9a1f4c3d307d10fae1e983ea8927171c249450f89f6143a285c4fb0a15144627d85108bbb17142ee477b8b921dea0f8c5cb03e107de2e581f68efb17243be47798b921de224cc5c70931125e2e384968923171c24844958b8e125240dc82b10351f0e43087c28faf21843eb47a3910e1e8a3d8c8870f6120ee446883a905f2234417483f911a21da41ec883107d1be644486f8901b222440647ab91261eaa40fc8931079161e44e8586902b227440a4443903e110a42ac81f1101214e40f8872906b207c41a47c190aa1f023d9c8550f6517ae44585ea8df3221437c45eb90ca17aa428c8690bd520ee43385ea8b0f21442c347ab90a6161a221c83b0885001e3d580068f471e8c0035275831a07ce2e581f2a4e715942ecc5c50bb147662b585bd23b149c60c982088eff17243bf50c78b96431a28ec5bf0a39139e2e684e6a49715dc92551558ba645528e8c23723a1455e2e991569ab300e46ac481d846620728a3c235228d1e8611987a0a23708dc88d526f8c8e441a346c2350d191b7e11a86de848f08c412343fb87ae0fea382c5030e09436611a90d882bf14140af42438462090a122c23104890906118824084bb08cc12e425f8466097a157c235055d178e2e685e284b708cc12d42598466096212bc23304ad149627f85248a3f13fc28f452389fe148a228c3db08a10fe61eb83f88963173c258440d87b2103215bc235056d0ac611a82b0856b08d415a42b3846a0aca259c5cf096512be2e784ae896b173c25a44b78b9e12da3c2c5d10f0939061278e40861708dc1854309846e0c22182c23706090c1e11b8306a17308dc85c5219832e438a106c5d30419081e2e98206a19f174c86742098ba60822105c5d30415))) (q (q (ReplayFast.packedGroup 6 0x5f44ebc9eb097a131c4eb49eb93d613044ea417d87ae0f6c0be545587ae0f6404e85770861514e75c8ed7057e3aaa98bc3db07b24c5a99ac3d707b24cd2a28c56d0a3d513e2bc850107b21cb4a26c1970ab1512e0c991c0a42f47ec8789216a89305a40b28910a88f067c1a2544582da16c48af54439e020c5477d5441820a1134258518589b24612a1fc5b90a3d509628d83faa59b198496648858ac222128d4c85f23524922a01c0a10cde0a728dec5dd237a07d26fcc57d0b0a47c2144cdd7051126164c289870c1106c605d81b09aaf1a4430444198832104c6ab4df3801e03d26d8c55d263935ce6c08d850576360a6b3cdb11ace0b0c6b94db185820b346e7454f9ac6366c1628db08a7f153c2e885cd0a7e1dbc3ce86ef0e85375e3218258929f253c4a6884e9bab17442e68dbb8cd61e726dcc627052201041224d53851e50fa144c2891aa636926aac09b0441354e6aa82811be5353615e940299af335c6a68d9d04fa354a6a6c28304ee353266bcdd51b4a09e46aa4cc39bae37bc1428df89967190c12e49af8ba2174c4d789d3074224a25e9c0fb1aed2f0e2e885d3284a2f0c5e98cd717c12f0ea1285d10ba62f0c66183a11965365e6cb8dd51b3a09946dc4d97a882365c13b8dbaa88309ac1318da48f3f185c3cf543f8c86017c12e543d8cf20a92a1dc64704b14cfe33e933ea873019412b54378b9e174c5368bbb01f632626d7c39b074631426aecb3116c64c3c5ab42899aba0a2413e8dae9abb357413f8d4ca86b00fc05254238c86508aa19d407286e50d46ea826504fa50caa1bd40704c236746d2826b0506365ca168d4ca86b0984131827704f236eca168d54a8670984a038db9285a354aa18c05f04b550be02f8256a85b017ca15c64304b550a602a808099db158c67654258ba65094a13c39b07320e545e054258ba2174c5df839718c1508e12d80190c1150862d2930e97a70e8c1cf8bd2a83f2ebc1d08c7ea83b0eec1a052458b6e1d2c9224cd7873a335aa0dc64704b5506605a82a4a82f19f415246538c6e194aa0ac51b07f9503e02c940ea827016412854118fce121c151540f8c760942351c6a30c111b7e06086de83cb072c2d581e4a81b215c98cc55d2631502e392855d067d182e32988530fe90bb630582eca813191c3d05407a80e37cc6ea827b1b49501ea038ddf04fe3672a03c277050a36ba856cffb215a09ec836540584f60a0472740a78aea15e405341a3836a068a016c02d216d500e05893fea80300cc85b4427884e44aa9ffc67d05e2182e73682a48bd30bc430580d88bcb17942f48698a7fb20d43da53fb81620a92197c34d065d4fe62b9821d09cd27be20084c1092527b64f789ed0049420637f83089e6f3cdc7a08ff3062642029d7c03d026e4eba9fbc319061e3f3a79bd3f71e6e0c647f353f7861a0c3c78d53f5a7ea0c641878feaa7eb3fdc1899084a7e701740da93d6a7e315b42df871723a91b3e3678409095d4fbe2de844509aa1a941fa847ca7db043487a442b8d7e12da021c42b0c4a010c1fd53eb8ac613042ec40bf82ae02fc01253a78ac64e9a9f4c5630bbd4f9e26f86f6a7cb14a429b85d9237a07ca9f1c19f0756085c10653e18ade024c0b881bea7bf16ac9eed1af0bb54f6e333874285a30b4402380f4a783050c0a4847e9c8b39147fa8fb704e2390a722ce4504ca09f47254e459cbe099c80f4e3b9c7609ec13782871c7138ee71d828104d2391271dd3c11c754f6653680d119214f5e01f80a6a7ab07e405f8110a1ef157487b53d38f8a218a9e8c21304114f3e3188242a79b405c81083171e414f2e85f92a6a79345ac0f153c7a2da176a806cfcd201a0afc7ef53c59d4640341658fdea78702640478024a78309d47d653bfa642485a814d029277e418415d8feaa77f0afc1618fcea10f006c0bd5029a07640a41648fbc9e7742fc92a80ee9e6b47540bd4f179e6a3cec7f7831d1e2d3cee18d83191e753cd68438f35063e3f829ded3bd1d2a0aec75b53bd85820af47e74ea99d5240a41638fbca77718b412152db808a05ea0f6c64725b5078e0f1857f03d94ee62bd85d8a76f169c2ec53b5821e4ece0868024a76301249d7c0b701e14eb60258524a757012c027851ea75317ec30086daa63b4c742ed53a78b5217629d2d0bf01e14e8e8d38778a73f47549cf91daa743476c8ea8159273f01340b9539d9cce097a9cdc0d1099204ca9ccd0d3272e083c441859f081612c29cbc555033a12c49cac44d00494e4e25a84b30aaa167c10751538ad6454a92ac0450092147a21cd37d24aa4df4106820b033a10e29c8c0950116009216fc04705bd4e3e05b8114a6a713349a9538d8aca176a9c5c5f1060d4e2604f8150a70f214c3f7538583b6082a98ac5450aaa10d293ad31524e94e0e205810909614e061648fc0a6bf027c9af537f8e4a0cfa9bec1d7033208229bdc71111014a462d29290a6f34c2c1f3527f83ae49fa9bbc19923394dd60c19340a6e71ecc4385371830e4d029b7c1d70b454db625284f4a6d7061c4455369807a03c224ac4bd087a1252946c19d251943960b3856103964392920d241102e227c92448498b62061c4245367839649329b2c4510b4543960c690e524e9461e8c3850ea6c73b0c1609032a6c31a543b3535f8cda4d762768432a6b70aec1638eb48347) (ReplayFast.packedGroup 6 0x4b34881872b0e8547fe3a387669def47fc0d74e719ce204ac77b51f38a0a140c18447c78f8e47a408c885b271933ee03791f299e333ec678552fa59a0a721a9c07706a554b68e9916f271b4e342bf924caa5715940c183a30e4a4c746fc857f21bd54a62b691dcaa4f19a42194851a5d622821a9c353035d1c3e384870f10a14a163ae86cb25094a06420811901f607dc0fa8537250153862b294daa50b173c22284d529c24a12640d4cf190146b68d685deaa4b03f4361927ca637140498d55238b521d9a3a8c4090ea15476a8e8cf0aa431214240844509ed547e1dd8344a83b065ca0e551d899a2a22a8dc5a922c1057e17e815eaa33111425953ef80de070a367c4ff0b9e111426a86cf27dd481e2e79206a7730fdc28f4845905e21b236ac4450daa47f23f0c7e10232211442b93b9092553262e786cf23f934b668791531a594fbe9f794c8a3fb182488191fcaa2f15fc2ec52bb89824aec9f552fb8b564beaa8ac4090ab1544e007802102e5217604f885c8ad7476c292856b225533ee2608cfaaa23131c638550fa33653fea7f83c2aa1b0e6c65753ed809a4fb2a85c2cd1f0d542631983faaa0f21543fa550582c24732943c51f250e476a962c40127d2215c42092c4aa074be441340518aee05c40285229a452476a1a3c23704660d1aa80c14b02a603e425c8492a9ff208c8b59226a84f0e6ca1354fd8fb60f0a9aac1cb02ca4d52a7dc7831f4153760b48b8a90bb1394a6e483990722172a7cc16124b953de42c916b25d949be39a83b125ea0d1c937837c8213042493654bd8c5618a48ea51c98b6e47222a1c5530a8619b4a5e51c98d2a53a4909876689af135c8e454f58e0e148aa79c5f70d6953c604d8152a1b31a1486c54ef8d26514c16282cb2055461e2d79186a9db13941f6847ea3e316a48f854eb878a48e40f454e98b6a03540f454e7811249b40a754e589d21202604c5f300490fd61fa852494b713a40a742e585ca302452d54e383aa4b8292ac0cf03d101461f9917124aa4eac02847e38fc607ca932c4bb24c94a8693392a0a9c3151c2d154df87da10caa6ec0eb02a5486e3a5921b0ec9178e26985e289d713ac35e52bba576216aa6dc5a90bb553662508558a9af484c0f454d5967e0bac5195283897a4a0aa69c6e525e9453621e914ca9a31cd41d892f4a99f065c05090faa6c316cc9b054cd87362beaa65c68f08a143b625f90eca993440c2d1514d897e124a2b4c569229944561ec9114a98f19b437b518782d2461aa62c39b072e3342a61c39b19555306a6080248e671ccc3c254c1a282094c0458109297f102c03654bd813e10daa5dc153094a052a40dc81b238512de12f84090c8e12daa5cc647053552de733825ca8df181430083db28dd2076149881d053951ae2fd83d90c020f6ca3554b5868a0cf4398830aa597013c96543638096091a117c22d045e0d8aa59c0b7022152c6310829ca95f056418554ad84ae09640348e66a957031c15b54a98116094c149527b884a49eaa53c49f0b4552962a185450681528e07d8492a9230a54a48829ca9431d2c3a38ce4a6030c3479c45cb8b964c02a4fc4bd276d52763168248a5bb041496e549b8fe610caa4cc631048d42ee2e7840321754b06960829ca1df43bc8e154978d3e1822960d2c1014552562f6825e87fb18ac1fe5493896612dc20184f8a923017c12f548f9bf21deaa33d171037d509e1cb839319792f5ea13946717ad486e90d83c4a91b0024005811098130b941748c08a9170e6c8b385852335522615a85ef0491521e1ec85010ab149b607080e7004941de2b7816f24d941c637a86f320ed4036806907105920aec82b5071a0f60b0c81950539d86142473c502fa05e0b2c15e9052a05f41c4162902e82bf06440af52e58a864b92a42c23704660d0aa33c39328cd244602d803d0149243e44f881706bd23fe27d85ad0f55021e48789110049021647f88fd004900060428001010d4c060ea9300a907065c969547b924a249c0124933926624d4012538989da4e222a0c4dd0bc615042a284b128ef167c10352598b5a4962a33c391072a2f42a11c233284550162d5931ca47716d491d531f830e4c7a449c71111254fee15e93faa1ef09fca0246f98b4a43da27ec4fd0df145f60e5917ca84b1744a3b53ed8c5e50929e8c74723494ae60c993d0834701740d1444d889a4fb2168c0bb05a108ee2b092b8845308a411d47018e0217fc2fc86db0e061e12947c55d0b4a4a3a8cec193233950fe2b4943e8a3b15ac28e539582da51ea8dbc747073646da40cc35f1032205c8b7889f28cd12d625a84b308164e528cec213233942ee27f90ba892313042008490894f129c36d44ab8b46030c2555253a4a6161470d548183b6174c3aa85c10b4551fe0ed8206a8fb08440c981c52366213aa3dc5a50aba4beaa3cc43d13dd51de28083d90af21ca42ac5475813619c28c3c711230d51ce2b485b923a951c62729454a8df1d7c2d1546d836a156278fcf171e8a0c3478f546b8db212da722c4ed28a938ee71d8e44a8d30f5c1ec857708694c5698a90f8a8cf0754a32c3a128c71deca30c53903e5517e03b85d6a8bb13a40be437986f2168aa2dd45920860b24815545985760b0c83550cb8aee0f5c1ec866d2195513639a944ca5c30e84970545789aa05f24f5c4b9266a)) (q (ReplayFast.packedGroup 6 0x4d2afac167247957ce1cd9230a9d34c848e65361a9d216149b055f182ca0d5caf881e30fa645ac8f48823035204c41e355f1825e04b4911c3c7244606a2af7c03d0146004c07855ed8cde575a876c5b501a243b2996c5c90b6213ec0e8917b0e9a4cb28dbc1cb236d484e9098864a2bb16dc1cd81cb0fc657048be95e102420c748ae81f4abd714b42ed55e982324c12af3c7cf22d6469c42c877b0a56176aaf2c1db0326084410455e383260844a3f55e183960e6c0f487cf0232469c98285392515535ea6b9160abbf02640e155dd808206f209ac1350bb9576e07c8121041e0e3c1e255d98136070a94ec12b078d4986383951a87df15d493040e981d2454c94e956a81d3167c2c884e507de03a423f55d78aea10da2b9c1930ae50d8e3188362abab08dc119833caabf1844aaf42518c7619f4128473384b250ec39955d38b7a0fb423e4dbb9b761d0aae8d1f321721c0c2d150f9814243e2ae7d42513a5209641285daab9b02e407855cb861a426aae4c017003a0452ae3c449022950d611b823506f92a26281830a85cf065c1a281c50382017ca1a42e585ca30fc61482e71511030e0618114ab8b3a1c08f8e2aa89b1744a264061832a0182ae1d5c31ea93eee1628fbaa9e717b4a7955c39ee20b0474354a7840a529aae0c39b03961d1c8cd853922cd310e621863f8f2e31121fdc63f0c8210a42b683faa7c7042c9f155bf869245a2a4dc4ed0cd2526c71d52358b6248d2900c211240156f6015860f082e14241f488450ca956ee0c9821528fd56e63968340ab6f065c1a045e38b76178aadad1b5243256ce01f817aab6317b432195af8e3a1d0aac5d58b041920663a681d507422062991c1652645243e3a6839f05f2243c92450db8e96436aad6c349078556aea8183c4a5f314ac97c55a98e0e2192ab0c74b111b0e4c0ea917d111a0c5c40c55198e8e4ab295dd2970c11134e26995188ae708542b992bb2ac1567639283992a1d5626035825aa5775624104429f853e0b8a905c5a90aca540cace481b8e96206a444c82111121f6c8d3852b24154ab61a89198a487490c9568856a35b0d5c2b291ad07851a96352860881db158c20092ba81cb039407680249aaf140428185990b36355aa0cc6792831569e243824c8d6f0ae435b4d8d86260c5c7b34d8b9b1a362c2ac55a58cf20a9aad1c6432b3d56863568480ab3f39a412e80690ab11f06009800b0149040608087c10ffd1fd63fa880104a3094400282a4a7634ec49d78430ab3b0d4490253458736221a904c351268915de2b39208812315dc88a8025012210c22a0c1d7040d137626e8540ab3706541088107040d4a7604e85770b7a0fb48a984e500a210c40b7911501c64a72899c2c32265566600a801b0229565e0ab81e0ab2b16942d385ab16f9564ea7b85dcaab71c44aad5591846208cc1494d218b6a16dc69041e58b560794abad16b10b21772144c289295946f60e591bca7a755b409ad3d3026955ceab99574a7fb184420b800127fa0f9aac7d0f124b9563644b91d32631562e2bc9589838a070402d803f017d30261188c09048d561e02095858c4e091aac1d2d5013611d414955818a0a13fc0bd476b8eea1daaa33c56f02e2519aabfc0550052047c040557d898a509a6c7c00b0229342e6c78d910b45226e2628d0a8fc71d1c1cd81cb0fc60f1429c889aaaf716bca8b5579a8a21c72abbcfd11fea09bc7d855759eaa3d641428f609e333c6418b8ffaaae755cc13d82771f3155ce7c2827f1efd55c67339302aadf0594443556d8b4e132c2ee556b82ae05caab4c4ff0a061c72ab3c7350f09559642f8863105221648b58857234e20542d585650e9a0e540e8877d06c24f7c1e281e906b635322a0c10b0a8208642c685910962558e2aa820683ef215c0fb55618326085410642b5801a002c1b682cf056a17fc18547b78c2e11743db555f882e0f9aaaec305060e00542fc825eaa3b5474681555b83a2297aaacc397031a072c3f155578a5645faaaac685228d520e10d9482aa9316ac2ed41a183420d02a8bc167110d517e1cd945ea957065c3969484a48707543a692430bbd517e8d381192a9107de0fb81f50a5a545aa13c5a90bb94a06262857ba502215c2bd51598e3215b48ac4bd7a84e2f5a2a0c2190a81057e0ee815e8a8713b42a152d18e624b4292cc55f24b1244609b89108d1f1a3ca554f3b89fe3cea3dbc0350f6d46de2d491b6929f026c4a7539783324e5a3fcc22d0ff14f9688091d89a17133468552e186b2517a3f0c3a103aa03ec26292e127ca1f82aa7c563099a03ecaa75553888e1a42877c5a921de536aaa8c71723b1528e037866f0869519637f871ca55b07548d381190e9a519236ac5d10da915ee07d84c52a8a177c2bf857b0a5207d495694a2aa73430ca9c554f88021f82aa6c6630e8547961cd91e4aa971314940554983ea07dc2c28532aa8f13349f45545898a17749408856aa871d0caa0c6f50dde120232fc65f2a7f101421746f982d21be2660c357069a3302870c4c501f6158c433840110ae1f8442090e0a6a31314699489b913620823bfc119234e1df43bf858528c122261cd8821104e22248d391d326a214caa9ec7472a770d248cc553990ae1772a9bc62708e954d61b28344aa6718a438e43f5a6ae0fd4124553185fa0d029c6c75b0eba) (ReplayFast.packedGroup 6 0x33043a5816505f133066609341141943260d28011004605ca405c0110046007c00c89a329d2021217cc2f9134615941ab91ed29b50be61a8839121920be4405880d102a22548cf835ea87f0f5c0088023003e0064a1f891d2c2f24549058084ac2b0f5c008802302e650faadec72d2b793fee3aa8ffaa30f15848c3560b8ada1cb4a4356098ada525a9d4c72923be1e2c9d4531b87324dfa7fdc5d303b64c6a78fcf171e3e0c3c1898ffaab7b17342b89486ab0f0a44ac354978e5a3aee2e9819f290d3ab60b091b4883f158c20f483d907a0b1c160902c907b3aec15d8eac826707a409981c910791ff62df91d4874b1a9ca4b42a9874a1ff4154558d80960902977c85f02ca4bbaab8c63128c90f36167836d29110eb61e683aca35316a4ac69312875b1e6c3cc8ca70f320eb465783ab07521e64ab88c6b18ba2d7c92491a9113e2bdc8b5819329f24702ab8c7990f2a32b2706c1211c19363e0bd80091b1d3aae75c8e9705763aaaaafd4db0a564a2aaa7c79b194d552e0b28f02aa2f1e6c3cc8ca6a7174e2c123550992da13044b85429a7ea3d0aa09c70106114dbe3208742a6670a4c999829ca657170490352d3830e4caa93dc1932c0d20461cf87251022492236ec26520d1128625086dca21f1d34887522d8b3e11f28dfc00b04912046408818705f246fa8fbc73105fe0d027c0cf812ad945e6068956d21e2078a8b2c04d24f5456e2ed852d2315451625592f4a21f45943be50ff86ae05a491650cd8ace47da810d3ab26ad405e10081168f731ee4ab8484986a22122809c1cb25da456c0f94fb58a0a4dba7c0d0f12475071e0e3837c9efb0a3ca164f77a0423ec418a90169eeb3ec418990169ee31bfc85c4f6f8b1e1a427b5cf6f04fe3d420fbc0fb2a9e552c0fb4f699ed2419c80e82631fe53da67b48fd704d63ed27b4c26504ee404a775ce4f1c8e098c71f4ee9901e43326dcc5f90e6e21c61858340908b02dc85a483384364b4a417c09b04451ece80f827b20211e962b2931e8d9f16f436746558b6e55ba327c01f0046078498d4513899645e21fac5b12a2d020e31086e30d6900ae308841300560f9a000c08300020afc1fa8f54809301248a24101816a122c08082a887eb0fd400082bf08ee3e021fac001057e020c7aa83f500020afc7c28001058a1a4cb0482b91ed10fd61ee8001058a0afc04182b907ea103c20b84130a263d5402593591d0e38ac7c1814501e603bc23880130036028c0bd81b923a9182e2b791d48a27000415f8eff0106000428982bf1ea9144e1fa8413082e185c00082c5057e1a4cb0a8f891d0e38ac7c187a5028a0984145960f1ed6114c31c8d59106621c432843f580020b1415f808307ea3d543d28e86805720cc01543f58002020c1fa802f04c2185c16282bf1eaa38ac145864f1ed618e4305910e87eb000416282bf01060ae41fa86391eaa3a1c7b5804705164d5c7bf8f89063a0c447098eff1efa17c40ac90b9066a05ec0b9856f03890fd6130861700020b1415f80830572144c7aa8e870c9e011c71593571f1256f432a8eff07ea21b2289c261108a185c000910f1b7221b4438882f0f660f9c229826100020afc0418f551ed6144c145811d285238aa6dcc2610c2e1952422c6170c15193e15c8f551d0e3bac0209616805721c432740019ee6020c7a9869305720004b0a8f7b0482012c18e8efc8003020c7a988451eea185c000840f04c21a4c15c960b2c12011c9ab8f7b1c26189c7bb865710da20bc6dc8efd005638a404f80a12c1e47640bb4db9807243fa422c0831ea611de15c926887eb20bc015400181063d4c34982b92c16582402382410572020c7a986932c16582402393571ef618546dc8e2904c2000423a86270c663ddc7ba8417108a00ae017841707d2557c283845302f6006c6ad40018572020c7a986932c1658240238db91c523bf40008f752256542423b83f4800300ac13082b901063d4c349960b2c12011c77488350f6a3dcc0d38001082e3ddc7b4c6271c253ba601582b901063d4c349960b2c12011c9ab8f7b0c2a43fc20b8f770c4e09226dcc0831ea61a4c15c80411b723ddc306960b2c123dc4130828b1ed218e4328886b0fe2504c7749617826e4bda7b8c2b900820902041c2c905863dc2000c0830002015408e92f71dd1585615c86311c26584eb0596089d0b0dbc8864b7d8bfe1c723bac7751d0a0aec7414775858e0af47a94513ac22583c7b88e870a260ae41608f550c5a11d477f80310eea1ae435d8b7d275b3e2418e8f7e96fb17fc9e793570e3a098402780410cd6141c7c08e2b1f0a184420b83e9108b211432b45139d0e0b047aa862d05722df43b985130bfe1aea5bec2b90c5a11d477f949d1f124eb40278f810a1229a406780d316f9144e23a93570e3a55e428993aaac230ae4079560f8572582c0799608ac1b0dc4381830aac17582c16582c51ee1582e7bc82bd1f0d58267438e8d057e3a12b03c09b21c558161ab9340a54b448406c43f18cd2100c8c290bb254a0fc48f35603843246823bfc39b0efd437e298852f21bd580644f87dd0e9a14cc8c555ff872a4f7a985d30b0451099e7b58f5504ce38aa9d6c04f275957f6113822303264a8a872c39706a24392afdc5b102ce0e4c44355f9a51a1562afbc09b0295125e20084c3092d04d62d580cf05d2)))) (q (q (ReplayFast.packedGroup 6 0x7c00c89a3116e13143e841f78c9e10f417c835d12e20044011801f003221c44d188b7098a23fc3c590cb11d226ac4cb947b074207da47fc35d18ba21c63028023032e1cb4438464f8f32193a474c01f0032084c0c981150419193e1ae864f18b91f462bd83ad28f5193e30280230bf600640cb872d04b60c2c1a1443d92e205f417c843d0b971e644c045ad86323e2a273c4e7122a16dc2d8920a8a630f5c4ed93f113c9139e2d4933c887b193c4e483d7087a273c9f889c50b4a14c408c91a70b5a139c49445ad8af2525c0c989932492573a298c9c9098250344e244e7a5864c3c4c981972b9d10f64e4843d138651c44df85630982241c2d689290b52139c96b85308b5b16a43a585790b5914c62d485d9258621644c9916b29f246d2273c5a904221764494885702324b0c4c98197248a573a21ec9c90b520d7421e89070fa2139c108949f1252215c08c85cb258614c44c99305135e513a3e8c9c90ac6193e4df8e451399139e25e85a90e9615e427389290b5b525c0c989932b9e0e7c9a544e7887a16a4a4f88570232172c9618d49289e264a1afc21909cd0be60be879b12d505f617c835f02f9101e10e92d486bf1e4c3cb8a1285f305f417c88e902fa1f44203897106be1734a27835d0022008c00f801903c202142db878d0e961d842e681d506ba171c280946f135616ec86f843d13350d7e0be87d1080e25c41af835d0046007c0f087970ec217341ae850113ea16ec503435f8e9607542e3843d06be23fc3ee90c686bf1d842e6835d0c0218143c687970ebe280c2dc864e82fb1f44203835f12e205f42d68a110f1628222d6c74d087a07542e385ad241616cc86f45ad8e9a10f40ea85c70b5a437a0bec35f13e60d7c50487d1080e0d7c48a82f911c60e4c1df835d12e2007c00c817d0446044c46180fb1dde35dca27878b077105f62bc83d707b614041ec84e902fa28342db917f13465134a278a110b1211fc06595e0a2ff05f450692c30fca228c9e8878b14211f461af82f90ba645fc8cf944f0fa228444d192411229462e38891908fa31f443cb89188fa3467c10a85d30326513c8c587930f2e284c62e85b727a247043e8889ea3171e5c50b517f91c623a63cb88e8940f1e34a374933842249ea203c35f125e1e5c498435f92e2101c503835f126624d43c88930926725c42038a0706be0f5c8bf8933284a05fc8c5811910ae43148f6923127e21e2450151ed8b563aea8bfc39312e2101c503835f24864c3c4f585a5101524ce0ea83930baa0efc1ae83d70c0a008c50c93f112661cb4185941c86bf1d2c2d491ed072607543ed917f078614b4a6d885710b220541af51eda4061d2c2bc83d70022008c00f801923da24dc42b8395232a469c383924928f6513c2c491d5112624b2901d42502fe45fc3c58930a3db16a49f585dd2afa24ac25c9455116145fe2d4874b072607548b3918b0fba205c1afd18d06be0c448e148dda7d623742ee4a0785f22342203c2f9080e467c46848dd91ba12e499a88e8880f0be44b891ed11a216a43a585d30af2064ca43917f10ae21648d3916b231a101c3b292490e0e480c9898a06a4070f5c2919505124145fe2bc85d30326521ca27874b218a45fc3e78815234e101c1c892032ac145fe2e9944f0af255842d493eb0ba6064ca43871f07ae47342ee957d02c212e4afd839522fe56f43838523133d57ee463945513d156f60c991910e0e148c0e0821114d155860088023003e0064490953d010947b62e982f923da2864476944f134e492445091d324624cf62d585a51d7548c64b893eb13ca177425c84c513d6515455451ed85f223442bc85d30326521c38f944f07ae4fc48f689ab133e1d341ca933d218947b61eb93f123da431442b91a724921e4450b519f832650924f5c971098212e44f5933513c9202e1eb8a0327e2284a17cc2f91015437e1ca960121be1eaa502c4ed2669107e20084c1083e06bc20e861106b620ea499ca11140e49d44d5480b834a202c1c989332bf648c48cf920b2c2a28148f6c7911405467eafd81a5233e5584b0a8a069267202c48c89330f2e467a499c7911239202e47d8933101647b4a1f874d2c32482c2b283572bfd50fe1eb8a0727e22862905c3d7287d47b62b0917b02ce1f4c8b591e910b2482442f91ed142226ac0cf95bca3db45ec8b58823072a4322499c80b07ae0044011801f003223cc49b8933072a4fc4496917b22d6208c864c3570785202e0d291ed101623cc864892d10b2585442f892e90171d2c2e996191016067cb05897690170044011801f0032585c1eb85b72416202c4cf89a3135605841ca8cc12329482ea8c920b142158660d285712c2a525c50392ad133d47b63a59186880f1c7c39689ab072a1dea17cc2f9080e23cc3c389352192216442f878d125d43261eb916b231a45ec92e9279219224b2203c3d7072647b43c684071d7648c4a1fca0d27e2280275dc3d70022008c00f8019010e4fc448e4407880e046442b95fb1d7547b63c6919f83aa0e4c8f884070fba46348b583d7122a45ec92e9279140243260b08cc18e0e449a17cc2f90f1a4324660917b22d621648628787141943263c682f90ac223ec8bd916b10b2536c4bc4ebba18a2452660c78712390be64bb87290ba20efc1eb93f10ada521c75d817f0f1a4324291943f0e0e) (q (ReplayFast.packedGroup 6 0x4d430a86990e1221f20bac55d09f61d1c2ea84e70bba215c8d387790d861b043bd884110b615e42e383d1234a22ac4df840113de14ec220832d0312063c0ba928f01da05849f7417587c60f943d3927d0e1e13f2043c8d106a6051400c81e5043e007c451897111da0514008802302ea006405185d5003e021c62e8997010a267c03c81671c3a1e6411340878aca13142ea84e70bb2216c8f488570b8e0044011801f0032061c1cb80871216246427d84010f1614ec3928920872f061c2b2839702ce276c501857706a21e644e24397830e433490489e10f3226fa1a9c21f0aca25c426285d507ae0f642ba880b292e139c47685d910b647a448c8c5d072e061c1a981ab2946252a465cc5d142e46944e643979016059c501421f828a17544b884e711da087c40589310aca13142ea84e70bb2215c08c8183261a072c48c421f8aca13142ec88570232004401181750baa087c00c80a3072e060c98690e10396242a1cbc92b11e624b403c839685f313141eb957d05f1202e2719334872f059c70e42f9a63226e49f889b2828b05140f2c17d12c5051647d839705f20514a278589032e15e41eb83db236a4f040e14145872e051417c944f0b1251c41eb83db02c2202c23f80cb2a120792405c1610baa139c25c959285f325c42ea84e7028a23ec46d885922d623b417c4531940a260217cc1cb12ee21c4468414591be0e5c4b88011004623cc17c81450a622334476892d02ea059c4988a0509d224ac2608f088a630f5c1ed944f0b1211fc2748930828b0be446f839712e2032c47985d509ce051446688ed11b624b442c8167279105161ed9471289e486449585890b2a165c0a284c11a150be647188df126e0e5c2ea897107ae0f6c17c82210a62513c0a380eb0b12450c23e42f991be23cc17c821b119a23b42b29253125914c62ea84e707ae00441ed8023044215e4a38944f032e24ac2c484c127d24f04242885903861a4c8c6817b23fe4fc449a439791c617544b880110046007c00c84e711e20e5c4058921010a0e8c39285310e8e4d242b188ca8a6317542738db11d750e5e47885d509ce238c4b888f7072e14c44d3945d11b90e5e0e589ab143250fc93a83970f2a274a46ec5d509ce3174298c1cb07465014861952b24ea158c42b88dd28e214c247bc8f10396238c4c590dd12bd23c647188df0022008c00f8019126e51ec47889290f3224c2478c725073223c4a38892b0ac60cfc49a945d126123c647988cd11da061c1a89339125923b61eb8011004605cc474c5bd28a1238e3c5898091bf25c446f93a911c6172c4b548cb92161594a3888ca91c746844af83db0a02520442588e32a32262a471c3db0a0252048d0884b0baa139c46a893328e2455c1c7898b26fe1d1c8cc8563069e250246fc6010bf6237c47187290db6477a471c8df042e17541ed850129021e7246fc3d7087a085c1ed850129020e3246dc85f11b9235647688dd11aa23c442b91a727a122c692f8858915f007c00c88a3822a1d5a438c5ab243921460b087070c9d212e30086050bf617cc4c247e18422064c90746f9a64245ea327c5b724ba1f6444c91c2887b13a407595a0873b14041ec856f289907de113820c82fb05f44b5878f03ed0be63ca89348477525c4d141f792e20be40fb839d0c9e10f4008802309ce05cc11d84c50df2232c92091a9248e235446f960911991be69398859231a0f5c8d491c31982214211dc8e3122a0744197887713461f3c3e981191096538c11d892f2c12280221ec17d05f210f44e48795141910f64b882f903ee0e7432784c5087a23b42739217123910f64b8839d098a07dc1eb93f10df2237c2d288cb03a205b421e46f992e20e7426282f902fa139c37c9217120d1be626283d727e22144011835d0c0a0c2c26285650fc20044011801f0032485ca2486f911e621c40bf8187010a0eb4adc48718e0e49cc42d91e90aca0f5c97090cd1dee23dc67d890a90a30044011801f0032485c043464f91e2284426289210b56485a1cec1f705f225c41ce84e70c9e23c44638a111242485c26089e9140a285a405c4c11216281448c464f8f1e193a3f2cf1f1e2e0c4418a8f188c9f0e740be89d303ee05f446d82f9139225c448384e70c9e26fc2ba885f10b245ac8c687e50f0e273a3f2c3d724ba49e40b081670e0e148c4e2464f8982485a1cec1f705f205f44b883d70b96272446d8565073a24a43f28993073e241c9bf89cd139e27ac9f8864e8fcb174c4e4819f292e582c2ba89bf0982193c48347d190ae527a327c9c50b4a07440b3916d23f510f68b69318873b0e7417c8979074207542b291f1249a046442b90c50bbe27ac405439d91a207de21e864f03ee0eb447441f785f2139c0fb843d12e221443e881f710a20e7417c843d09ce25c43f288c3115e491c46347e5a5861f9445192492a8a28423e8c92f116224dc26287d090a31e3c327483d907a3f4c7e082bd1d310e761ce839f126d193e0be897105f207dc21e88bd0c9e24a40c995cf1392131427387d190a24922327c9c9098a0e742bd41f7887a15e417c817d12e2007c00c81f7117a264ca2794971252044c1118bd283ef10f42bc82f912e2007c00c864f03ee1f44a2794970f32044c47f84f710e2282426084c5152123fe050866f28d121c6a1b8d788fa30e3c4b880110046) (ReplayFast.packedGroup 6 0x19b454747d1a9de514c15e90428eeb53bc83546d58daa0b1c16582bd1f911b5636a8e9f05763aca36ac2bf05923a42300d12b06c647522fdc31b2b950dee1bd87428be718a4ab445cb899a342226cc3650fc912a62e785470952168a257d52109f110ae22e857a86f71cb439483bc86f30dec1bc421f8e6244720bec3332ab903ee8298ebc81473aac0518fd1057a3efa051c2c7058240aa00fc7752b8500667ad8f5507823d62008c9810f22260410f8987130205f407d8979130201d425784d912da158c25c84d512de4edc42d883710ae469c3a385a709be22cc2e783d7002200649e8895f289e23440518079003e248c0cf960b12ee0f7c20e85370a6a4d4c9a483c11ca1007e03a83db07b2007c00c81ef0efe044421544af81f625e44c086010c0a17ec2f985cb266a25b426684c7116625bc25786d51309172e4c086050be618042fd85cb0f2226122e5c9810fa2262c07d89790b9625ac03a83d907b612c407c85cf0e8e4cd44b693a710ae469ca2f93d11246257c0cf944f2c1623448c38976895f01d41ed83d90962042c49189810fa2262c25786bf01f203ec4bc8747266a25b42b188fb2a924a4c42b8539274522261cd8888915700bc9fe48a98726490a2bdc03b0af507962ae81e4914f16dc8ff48a5843657da451c5612be921f630c91328f670b143d943eb8c3e0faa1e6c2bf28310b4e1698e22856b0ad41e640838cfe020a425c5ab1a4120cea35807490170b5c86c40c7818e532a3fcc5bd22b11f4698b80748dab515c03a46d38da61b523e3c75924dd1ece33c87f88ef716f4a76475b809605ca387c15902f10fae01d83ea8dbb0a3ca1845df89964f4a2ecc1cb24a9175e0c993e10871171e0c690128b5b00f497b45818eb64b422bdc61f26f208a22bbc619216d14ee1b7815d223514c674290fc8a030b241658e8284cf099c13685011ea109b6136826b1dd5144e2de93b88a0309dc7b642759fee0b2c74b427184e209d487382850506392a13ac2711c8e4044143901e84e309c413a826d04de397a13ac2711c9e09d4834427184d609cc1388e5489fb140427e957704d609cc7ec45018a021ecc13b827f202914067d88fad050a3eda27ec26304d21b72273c5d30b46152c104448f8bde2df2246c4bd153d117e84a8f4d061e429a220ce611c4a0c3c72d441f9cfa3a041888e7a87cb0c4c2d643e3833e52d21f0c2850ca10f462d591bc872f0ea4085938481ff026c8a740af815e03fc3d1435f8af2084c96343538aba386a196c17b004a0654726432b832e15bc41942f98b564bba0f2c1672521074e2df8ffa835f57f49c241458b5e462a03ac07501f71e5c4c0407580ea25e2043c57106bd01d603a808703ca4ea44c5408783ca021c07d807512de25c40a28725035e12f42d385c705f215940c385d92692215c2c0853b0802074a17cc2f90ac612f42d385d910ae2104a3c80f92bc6234217cc8d1130239144b64145897a05144af41af897a05141c782f912be0e640d742f9897a169c9c2915711a203e42b285d910ae2104a3c81d38a6225b20d7c21712d505162e983d70022008c8d094970eae513c0a0856d0aea05cc46888fb12ee25b40b28f4880eb01d44c040fd813a43ea03ac92312e2021c07d8a0513ae0be43cc878b00ea262c04380fb140a275c07e89d5132e169ca9c40fd940a275c9f488572186257a03ac78b140a0f441958565030625ac07e826113161b0c360839b1bf2177ca9687c710ae216442d88a128be479440f8837291e03fc247848d0afe074c390896d114e25bc20f814500ea106c1f0952481fb060c07e89fb13d2254c2d3807d06b6175a07ec1830aca0f4436186c1073637e42ef952d0f8e215c42c885b1142517c8f2881f106e523c07f80fd091e12342bf81d30e4206bc4a18941114a051420f807524fa0f8420d41af86b606bc03e896c865725ac468878b131615e4396832b0cd61d0c3c88707130e45f447d432ba89e00442f9824712720d546c48df10292335a0dac1b502950be617c92c512dd0be6502896c8313158c93288410fa103ee4b888b301f626040c4821f8f16262a0c4c4c5124615ec1cd817d8f3225aa0bac5d50f3903ee4c08791010e03ec425414590761844306845e81f726043cc896b0ec225c40be88b301f616a4262878b0bba215c457885b23d2469c1eb83d902ea051446a8565031226ac0c383510a2615dc0d7895313d201bc33585750869062626285a90bba215c8d393d112bd05163c581db0ba615e40c994870e3e05120bac9fb27a2266a0a2c193003e006408a820f071e4a2c4c540fb8b5226c417c885922d6207c8c6890307ae0344876923b03c616140b087650e0e142489389b2810f05144598087028a03ec2ea81750b96088a07dc97102ea03ec00c8145003e044c2fd8d77289e097c0c48ee6831f202c4f441899246257c2628eed065615ea07dc0fb124505d60f2814512e2007c00c819302ea0454a3f417587b61404a408987233e262c8cf919d098a175427385dd10b2463442b91a70ba615e40c994870e3e525c22983d70e8e1dec1c795fd119603e44058175031246944e285bd24c247520c4c3d70022008c00f8019010a267c2de95a923a905d63a384c50baa139c2ee8857234e1de436186c110b246341e880110046007c00c8175010a22a44c991ff10ca))) (q (q (ReplayFast.packedGroup 6 0x72711c10b040e51fc106859f076e36f42a99484810b042c6e184df042e05440a7803d072e12cc36880848967042c26f84b310d2167cab14397821600949cb9477270502160858217010a064c1d6820c810b4f8c10b839709be042c0a78151007a388c00b80851192247c40889009c47388c46b88ef2482234a711c9c513120cbc4ad4dc19b824b6a70ecf7b1ece0aec7c44e1b9c3637e416485fa9c370c3418893c4942f39d450b8f149bf33a547e782cb1fd537ce10d92d49ba34ef47544dcd8146269c18683111a9d03d6004801301e9370e1ed8dc29b9316342c880c89b7f02ec6df41018cfa04026e1c3d91b7a01d200ec01d1be5370600d800d01e934866908f149b7f00f407a4731863a3d9a303c6070e62009418087049b7b137c2584d49801e00840bd4a059a9228120dcc1b92b0251b26dcc015001205ea6d8d0591fc20b248424d9fa3b22b2a6ccd5d527c601d421c4a05940a3f426bec045008e1f925bec56f1af928365068b7c93cb0904ac689e48dab00046cc86d51f0d36660008f788dab0aec7b145018daa14047b182c71d191b567aa950b1d0d0b0636a82c09b1f0eb44ea4d7d8b7e49a481087fc8a4b16fc2924d79857a3cb479983111e5d35de6bb8f27208a0c5c81a4d779aee3cac187903c9aef0c741888f249acb3c8c1658e768fa340cc75a82cb20ad0ac615882bd058a3cc2158ce79057e39fa157c2b1055e17bc8df47758fa21dd26add02123a90b061608d5b059a3eea6adce9305863a9a5becb7d1fa53526a2d8d489a9f3a8c15e8fcc9a933efc15f8ff69a43280c15f8f1c99f70b249fa9301285133061648ecd061a3b5a5e9cbd319823cbc189905899830c641868f2c97a73f449fb8f149763006c00680ee96fb41bc161902c961f002c8434adf8176356a548c3111b3d2a3e0db8a89807e05ca13ac2751fa128661658ff6942f0af47894a13863e3cbc15d8f26941b28347ff82bb2099283615f9380941318c47094a0785863cc2502d4592055280e7948f2305923c4a500cf2f1e860afc79349fb82620494738433d93462162132c2651ed63db2132c33d1f3209947b0433d84d209cc7ac41a1867a191c0d049f58bf2394a0d0c25904b61cd40d049f39ebe3e5c1868f8e93d74df40cf820d07c636e43d048cd919a302a4f2c21b012606f24edc5bd0ada475213ec9db04fa0a0c7ec49dba0d209e47fa48df82864702390c615229114be1cd928b0e421c8c29787470b9216dc0e5917d0fc6237caf087dd231a1eac45386770c2a0b2c22b914891bf072c46f49d793aa0e3caf3925c93ab084c0c9958b24e1274e2de92fe939f0fe429149cd8436026cac182930c4e0a6a4e4d5991b1d27163cc8c6a9387489c3b349bfa78606f23a4c74925b21d9a4d9c56d238926be4d7914e93630eb495c49af837a064c11147a390b255b2160c6d51fb640c41608ec080e7078c0f381a90052073c0e6807700e61e8a4cbc3c51042209c8d391d32abd20c63dc83428d37185c4cb88310d35269e4d389af20c60c347ef49af86360c447e749a7a0da3f4418a9058934b4174833831120e9268e2db928893370854a2549978c2e00d41f34993818204524c5cf831c6204ac745498799160e6c5d8498580023a347bc82c11ec525e62de920692ef15b42ac49718b7a498a4b7c3572a9525b664884c70996299a218c575086125ae31682dd08e9258e15f812512bf0f344a9ce6d05e1252e2d5957503c5250e9cf817692831f3c29695e8853f032c14f493980124aba0ddc1bb0539120e35680eb090524dea5589a08e9f1e3c3a78759070d24d62b190ee91e70d8c4794931a3263172497c255068924b60b68165161d24ae005929e9253061c994492382d22dba490c6250c46475248ed4ab134924662d593be922b086c0cb920e921716ac4334907877e0e1a481d25d2676436a0dfc84f037d23fe322840c91f7026ca1848f780ca4e723a9c5b70e8a163c8b5918d03ce1d4c3b248f38fe618c4abc48f18a0a2a22471c7b90689237e1cd88dda8c24a2a46dc74d072a23561e1919b25f2209a468c2010282088a2a4c5490a960d02466cc1507462e62465c399195d22ae3b9929890ab185c38ec67508ba1a621f0c6370c1e0f82362c201044110de33e94170c6e200442a86c488570a14177427f84fe366421b958704fe3664215850309fe18c43b6871c886f10dc6e0453d88ba22aa21bc27f1b3223446be84371aca011c16d9357063a374221bc8cb1a9e09fc6cc88d11afa069c29e854b038636f427f8547025623349659129086e138c2728a28919b36f46a7812b1196372413f8d9911a235f40d382831b8622ac22e8dcd063a17cc6e848cb9a9e09fc6cc88d11afa069c29e854b038636f414188cb119a0a346b2827f1b3216642c590f30fe60b746e184851b9a117456f48d189fe1414025817a919b23341878dbe919b140c28285490a960c2ca9a8308919709fc6cc8627008e0b6c124432984d60ca460b48b38c621d0a375c6eb26d909fe13f8dc080ab015409280808bcb1794328442b8a9214f43a1427f86320c6c6be8dd10e7a372413f88af1aca141473588471b8610ac6a748af808a5602215c5f31b9a1cf46e48417059a10aa2f9c7730be5211e27f85052b651b1e31c8650899f0f9c42384ce8c7718eca0795070d8d19b620a845914b2) (ReplayFast.packedGroup 6 0x4841e848ef8f9e45ac08c885922b5010e907804311dd23f63c588fc920b1e441ae838891fb240447e46dfa48e3402021c153029e010c36f86f692030d740a2489d8f1e01cc44e88d291eb180c01248efa2520b8a44ec5790f321e5447a94ab11de084c8ba835f292e00fc44e48ef91de2eda47ac8d711ea2fe469e917502c216ac480899d133e275c66649018b560e7caf3925d1a7523f65db88f5a48e34f2477d247194923ae04e947491c301e407648db82563dfa469c8d31941236642b8859102a45ac1cbd18d072d235e3a6874b1a7d234e03987990f162bcc3c88c77194a328c1ca831280e701cc5ad480f84224682352c5d503de4bb41118eac8ad71b0c390407398ce01cc64685350ad6203a34ec69d0d49203e4078ca10f221e2c3968579032e16ac5db8ca5194646843ab83af231208441a282ff14d20194ad8825b0cd61d0c383932f0c5e458444b91d32a8e55f46419185192d203e650878b0f2231dc2bc85ab101e19ac62c8ca5194623243929191067e1c1c2b187431906154c27180a12bd9203e62c8ca5181e23241a788d28663203c8e983310bb5234e1e18821104e469c8e9955f1945233e5fe8bcb2a7a2fea464c39918b115ae29a856a91674bac41348918c4e22ca3c4d5bf18b915ae650878b0f2231dc2a3cca5236e328a28fc4e3298d01ce5ad8c670a6a2bcc2a385d50a3e15ac8d08227023a32843c58c77194a217c431882910b647a442c918d22d615942d58ca312e625d40b2835710ee229c1e381e3104a073c165802900e515ae57985350f1215aa434c78b194901ce03985e88f1331dcaf98bb68dc72164aa445478a3e2bcc29a8c590a8e2d6a300c0e3247d151e651885f10ae469c2a3856b994a1e2c6504547a7a231da2a2c555254514d63cc8ca08a3f1e4465044b3873215941e184b3255912d606781e2896715f4a8143eb87661d640ed85550aa6151c8a292a287230d241c893df240a14b42958ee910410e5e0e890db0b6e48cc93c4379aa6256d2189c56529b6218c41490c8818f031c1bc4237a34227aa080c7472346224444f40f7a7561804a4c856a818716ec903409780ce151c2d184a90185021698583ea80db19ac14a401d925a248c55b400f8216021400e84df1b8603dc007839702a200f40a740599b864e440a8401d812e01640428791021612cc3ab821101ee003c6e184dd003a4e44036401d981a04046058237187630cc00e8b4e846f061ca9e8b51268230d2080cae515b254f4573409780b21e4408584b30eae084404280f7001e370c0369391011b02341ab834915b101b61c6810b09be053416d806c811b305c1a68ada80db0e3408587571b86137c0a6808d01ce14d425a86e905390166036835509be042c6e1808501ee003c3c8838d09661d5c1308535011a2a3c0a1809706ba047411b851f1ed20c4c1b28bd304de098c7798ff900b204047df426f9eea3c8211bc26105ba1fccac3804104c24e641b294991aee107411b826f27990236085814d01ce49b49cb94be80db042c259875704c214d41088085012e1e441c680f7001e370c26f84dd00da1d6c16e82db0fe605340209587004a4e64a4c808d06ca15142408d77083a08dc1378c7918e231cc263901c8a8b0d641a58afe80db042c259875704c214d404280970f220e3407b800f0a3e07fc0364535a87639a4434406d9b86137c27e8535004a12d420586e300da050c171453581ce1bbc171451f84c2042c6e184df27324e4c073943b06270b8c37184fc812f02143c8838d021612cc3ab821101ee003c6e184df09ba0b5c16a82cf06ce0db40a6939927264a8c5479391012e4aa4a1d85450aaa155c6de858d22e21ba427e87430e0e3cdc29a831318562b6c5a182f9184d0c4e189851e8a6b307460d84c718310c4e1cc83491e7a3fc4189907c8a3f307c6188b5110922b9a259c08502891076797906d062e416211bd09d1daa1e7c85441458f220e1a07bc10b09be1b449c983b30f120e1a007c085001e08440a284b302161d5c11a823109be13740a6806f083a0e344aa82c10d52180c07b9513046208dc3f2441d846a08c41c182e30d5a147c4c889c7120a236420e93708a3f147c1ab85351352247c9b88a0e8a6b0d5c29a88fd1342212c0b288378aca209229ac357073254f448d91cf1415147e47788d32a7a23aa259c23504620e141c386ab05c5051610882310466050c0a2866b052d051608584dd028a1d5c1c280eb096626b44e3890512322362259c11d0966147c46488e111ae23bc2d5835511b5147e119835b0a3e27c448989b50b6a05940e891cb293601f44ee451f86b6147c48f89191375147e28f8901121a169c46d451f92322582259c93f12a2251c46788f52aca24f220ec991069a23620a2d513046208cc11b87e50eda1cf471d8144803b0e648e7400f8216137c0a8810b09be053c25980850216137471185450aaa067c0c98dbd0b1a167c222820b076e00740078a0b1342283c4e3951911c1003e1188233001e4e2437484fd028b254449f894d2a7a24ea007c38f0d7e26542fa92bd071e01bc484884b2a26147c00781450ac6131c9db934f10b614d43928837083a0f7c4ce499593a227e44f38e2511dd05164f189d9132a05144de400f801e005c4fb89c113da05144cc4909920a243448488c91c4b131c8d6401d8706)) (q (ReplayFast.packedGroup 6 0x19dc294855f1086345c334926b265e18bc31491851a62453469184e3271e12020f2c7c103ca0ba44cf87aa85d3101ca9e8c5a8413130c200929b092e453421f856a83cb32ac4cf8cb08357267c556418b931205ae008802480e3001c3cb80070f22001c3e0834f02d601c457c818b0aba0ba4a6d418b96120e540b140718316059c2b085b12a32143c038895482d706ac4cf816a83572c9c6a28ce30ac2556a038c1e50b62431442c86591146186c1ee83d322d645ec0b3885b23d2463442b91a71082218c2ae8747114e21c40f1869308ba07242c181cf019600d4038819f041256ac299877d059606ac38e812b254a21ea104c3bf071e082463294e5044d01c60658693131a32dca7284810f92135427180cf00e232e465a887b09221b0434c434f8f820d3c2e4864f15f2059c2d883bf195243140f2885710b2469c8b5865911460f4c30d8c5f0eae4684113810b06ae4d043869235244e078c29c81850302073c01a8983193613ec3bc464f8c9e267c57a464f8d6217266588573133e2c9a2b9c56124a50d3e3e08bfd069e2cb46a2850d86ae4dc21a7c99f164e1d8c8c3407386a20d3c5734007800e1e4c039449992261d5a0e6c10b2bc501ce00387c10b62141c6578ca712fa26042ae90c510ae2164420916b0cb205b45fe8881247a47349ca81e703c6317438387130e1a0f746358bbb0b06073c0e680cb006a1cb40cf91a1075e1d5c2c084990af207d40398743068a4f644e486430b821a84988449981f2329c4bd897f077e2bdc113835702164d0464c8537030a126427dc7a70d824cc20fac1930ba615e4108947d03ea075c9a344b3877e0e646d78baa87ab1cb4adb43c58e5a065c039435b8df20d0a174c85922d616c4576816d23990a3e0ca8089038908be5fe8bcc83e70d442594007995a0d6c3e085b109f6528463581d1195e17241ca83c505d208bc1e287c1000e2fec1ad8caf18d60e540f994a1077e0bac4c08c1112fa0a3c4468bba851f15c40c98215133615cc9638161076e193c481872d0e0e0bdc3a1828f06850f160038a6c83e731ac6578a6d0b620e540e882e90b9213ec57b856122f64cb4286888512fe25ec3e787d90e12469c44c928b114e1d240f9422fa21e0f14a75921b1042208c0688709102a469c2c3918d045e4a2c1ea867b114e1c8c39040cd85d603323e4ca232a3229ca1adc35b19591eae5fe8c5e86b70d6c5fd80070f8229b465787ab22ba2eea3d5d24f071e058a37cc5591cce56221adc7c10df22be43e0800717f60d6c37c85b10a0e059c6588a6f02ee1eac3d7d1a106ae57c42f08f408f574d145de46f9995e2bdc358c747230d0d6e65687c118ba1f2465740cd86b601dc91140718f5e1f640f381e3039e073406687a7030a01c40d5467782da1ac222bc39518d911561ca8c68880f2ff4667437994ee496c527421d832615e496391c1012635241db8438800f001c48341f5832615e439691b52b6a1f842828159106107ce39184550e41062e65490c510b245ac8bd8c6c82d7339c6a286f91659058e2d887112aae4c92003c007195902ce0e59234800f2fec20396030f8216c42838007032e4fe410e91b5241e0584057838f01662eec0e581e70f9e04648d388dc816716c46028d271a32072c8bb9258815f065c3968378800f101c5fd811d0b6213ec60785c90e8e305c0e5839b0fc65784abd88e711ca14bc44f88a122d646343d5916f03ce229c059867703ea07cc0b581630596115c057818b000d305eb018bba8a1f44bc2874c0f8f8232ba605c25505292ff60b68ad8880f32b45fd8407137754f462e47c9aa322bda203c7c10f9226ec63085b122be45a40b0834f080e30e24ddc7c118ba439457d47c998c21f245df924f071e05b438889bb2b591f266308b2b11961f225fdc7c117370efc3ce4ad98692567252fcad115ae2b5498d8ac890930e64a0547c982ce15843e547638e8e2c9c3e4876310911ac638889a28d471ac43514a0ba1a60c224fcc735076a511a4eac3b303b60df23e0c78b13a903c601e87c101e127de1aa8349173527c62d8816d0a2127b61758a4893d7119423885a293c700540c89302805718dc01549dd86922c0a4ecd18f29b527563c689d493af10b43dc4941839648d44a08a5e933b17e44ce49d5994e15743c392531959271e0b687110c9d0c860b687110641270e900890693830bdc1aa8320937b267c5de49bb9346208a4dacbcd133e2f3a4d6cba11746267e0b6937a933b17fc36d499983b6433c105854b095526569048c4e89af042c26b47c982ce15842d892090f9245ac8c689c293231d043dc49758c8e0d12255c5c3095525ceadf8b0292c3494c5ff49558e2232a23e5c3510f9648224a6d307021e00924a3c35726a924fe35686f6925b07440f44923876606ba48fcccb2a3234e248dd603193d0e5e40b83969227025c2ac490988961a42482c4c71a21235e0ca81c491a7004421c489da89e27521e8d18d22d64d8214fc693053d010e0218ca080e715e43a181c31efa0d12021c89d00e624143c58073121232341ae88d307a2010c534879111ae07442d58ca5072a579c0f48ca311b2265c486c12f0bb90ba606782e929d5242644e8c7680871ab40c984e9087a03ac108804291fb02844d743d1913a01cc47e8ca0824307442d583930fb60f1447781e9025e) (ReplayFast.packedGroup 6 0x5943e544358316001c3c68ca48317021c003865f03161d84a1f8cab194a13fc2df852127e2013421a8193042205bc8d984970c5e139224bc193042246cc2e981db0eaa0734acd85a311ea114221ac52102c2125c21a8afa885314849f8804d02c21c5c2b684ff0ba61514396819f0f221d0c32084290c4a4acc33845458a8a1e4459544978a42058438b85bf0ada4e8433d84968e4312f4459467b8e5a46220c5c65f010e001c1df867b03160e1a38ed4ab289e3932386c545239a2c2a0c5c84b03b63294655870d101e57940e6959b071e3254630819304224f848d995ad104e474c2ed85dd0ac612f4687818b02de492a386c56d09fe174c386872d033e46841d78757068e040c0858141027a1c2638482e88e274b242ee470d99562bec42f856510b647a498f8c608e13067c2e9872d0ab20ebc3359189068a0a7417e87b9222a1a86027843282c721640b1467b8cbe2e6a33bccdd12322c6a32fc7870f16241c20083bf240219dc32f8af68cef1d640ed83b3286a1ca48ef856d09fe174c0cf91a10eae0e344ba85590206042c09c86db220e398c3e3867f05c60bf488a823d0df227e232fcca710be216c8f487a518b9193e25880748803001c65040e9800e327a043c087000e03a43c88453077e1e2c0598401070d18bea558e4c8b93454c42891d88a8b08bc48c8cbc8803076c200819304220734acd93e1236601d40c580211c9910062b684ff09d2174c2a2872d033e46841d78757080204f4471856b8cd2537a2a2ccab0a53125c0b28afa892f318457d822f86a24daa039c07326d62bea074c453000e03a42bc8193042208bc3b08787016650fc29093e102de125c27294ab28f913961df83b7131210e224bc193042246cc0ed959b142a0092117c3bf13861e72074c453000e03a411784e5092e1484aa8878702c22c9c2a28b0a89cb135c29081610f0e32ac21ac5ab10be21648b591cd18dd08be2e084530ba61e1c0ed87551ff602cc27f87170a4255442b687f92902481c223939f2a2600540aa91e70ab24dbc20641638b56217c2ed8563162d03a61178b9b08a6174c394816309fe15b447687f90a522bd43a784e5033e0ed41a395670ab215ac38a80e9261210d22b5c5bd23b24e7c73190d289cb15b42b587070e2a03a42728b0515fa24d458044e587222bb2074c5bd0ff223b42b684ff22a60fb427295130c1203a494b456b8b7a476c0b091d915da15162d591cd22d621642ed856315e114a62298163194e16ac42f885922d614a40e491f88a531d3c2de856d09fe1ca42e992070b46111c2a2885f10b647a442c916b0aca16ac294870702ca45ac8e69209134632ea294c5650b5616f48ed81610a5115160cf83b52ace25d436d44e589ca197a294d1cd1329058e0038162886b1ee44fc43f7a3b219c2117c22f17350cf689886b4845f076c22985d3000e0efc39483b30eb2477ca1a840100ea08bc24b84ff0ada16f41c690fd0a521b6c2fc863d0c8e19142ac928d22e20fdc28993ab23aa10d40b087072a5e09c45718ae515ba2b842d4833d27d5125e0218b1c845f114c003822f092e15b40b14497892e14a6075810308920aac87a4497892e135e2298162892f1ca42e984ff23be0ecc20081db0b7a43f436d86450ab205fc3ac8075286a4a342898161194e0d5c44544018216151426b422f877e0e320b1c043193d02ce0218d3880e314b40f84007800e1e5c24b800700e202cc3c8822f272a0e6c0e5857908021cb44a0923502c61c1c8b58743104619ac1e18355186510061cd944502c6333a191c72d0af219aca0e87430dfe52bc8da882f24ad08be117879106462ffc1aa84012361144604e84ed2bad0c8e3b0832313da1444200899686471d843888865112e474c42690c513e225841ee855f17ce19a404e935c845f15e411785290e5a1e445ff8323135914a63c88bfd179d08be2bc8761135a19ac117872d0e861c1c432889723a64314288c34f02c508be3b089b5109208ba24bc071000e1f043c8849689f70d9c1b68340892f1e5c5df8497272a351224bcbbf133e1c4424b44c38136495a24bd4c3128112462bc95d90446470221fc72b0e4e0e92203cbff2a322f32174c6f9068902ce003879105d2431442c916b016601c44de4401873626f21fad1b72be62c12174c7c1000e01c41748797069e2ee41fa8af4869f0e6c5dc42e98f2e3004a618c011a8a55ec5934071800e1e44038421d86aa307a0f2c34906aa30720e0c39918b506ae10881930af207049638d49012605ec01181f5043901c6003879700e2001c3e081ab05d20d3c4cf8cb1218a100486288590cb245ac2ae85b102da2ff48c181e322f248f465d87070196336c1ee81e4869f0ba44cf8cb1218a0d3c200c85903a245ac91a434f8a0e2a044dc89b717fa07d465d42e999520ba422a816285d3271c67141e58e5a15e4aa141ab80e2064c2bc80070f82141c0f2872d075e1d5c8c4834505fe56c40d582e90f420c8e33587430e0e05b4440432181324eca174cca90e5a462417b880f14d616c40b692530e22157c4328897112a1f5c426880d03c614441908323019e03441aa857a83570ebc3ab81930e5a0d14032880f0af216c4174855d0356431442c916b0cb2267c0b69179110248f40f18d290e0e0f74065954285d31cb48c4875701f2141c5538d4524a6))))) (q (q (q (ReplayFast.packedGroup 6 0x477c35f875903b60ecca1a83bf124603e43c5856d09fe174c26e8193233e15641ff84ad1cc619141748457153113761df878b044e468462e41818f16329a028c007010e04fc0c080510956137426580d10b6a1e2c2b6956d22f221640b0916b103e463491d85830b0a11841ee85230e0e1d9465843f1918e23142b685db0bba158c25c84bd152a0fc455044dd8f1629c20c7c4e30ad501463c58c95027e12ac26e819300a21e2c2b681db0ba6139407c853909721334262818f193a1b3c4f38669257d14e62de87f90ada13fc658801113121b3c24b8c9d0ab214a61ff849289cb04fc2de87f9032616ac3c581db077e06bca3f838f2b5a209c8e988670bba12e426284e5088a43a494289e713d25322272cd2d1a1e06dc2b544dd864a062e3c5852880a316ac3c5856d09fe076c2e98aad153a2314463818b0ff216f43678193092e2a842ac83ff0692137407c84930972130454a91d922a60fb402884050e2a05bc04891030d3a42fc4e944938b56177442b849310b113763c581db118e23143678aa103260efc0d7947f071e0f0c41391d30bba4fac25c84dd1529125e39591e722064a5a249c841092e124a26ec66922a60fb40db843289571e2c6554181800e021c09f856d030216d42558d4315560344ab6917910b205848b5881f231a48ec2c1858521820f7429187070eca351a255c5b50ada13fc04385d3077e1ca449191df01f21afc65384ab0326156425684951931135e2da8a9f092b12f438984948957114c1df89230e52477c9b680f9044e29b406884cb0bbe53ec1e08f96830304fc1df81810f39125e27f858308761d4c2d14469a40e1d7488191e72a29062e553850d145906062b684ff03b6174c1df872912460ecc3ac91df01f250d435f818b0302064c8cf855907fe12b43228e6305d2347c22bcd251a3655f4262933683030efc491822719220ecc867819d03b61d64a1a872923be23b40c0418b8e52477c1d981db0eb250d41df89230ada13fc2e9818b0326467c2ac86451cc62a64174c5bd27c9062e1d981db0eb250d439491df077e248c11390cf02fe06740c59605115a0604513418b8766433c0ce81db0eb250d439491df152e230c0c0c7f90b7a139c36995c6827f04fc3c38ca482674fbc099413f90d229a426b8c8d01a204fc0ed85d3077e34d469e8b1f099645e439489230eb2477c0b0936d095635b49d789ae827f21a41df81a5044e135c69e85d30e520ecc3ac899923bd021e043813f03021e4c48341818f261e5cb0189bb195904fe04385d3000e04fc2b6818103160ba438b852127e205841eb804d072e11a42d58383092e064c499821102de46cc38e898f08ae175c012838f2b360f0c91c8434892f14840b084690706062c5764469872e4fc41eb818b0eee174c1df8af5032608448d9871d13420edc2eb43978a420e6439281610692543a1c1c3950b561d34af391cc85d304fc0c58906839b1d1c2d5839511b2579caaf8397113d062e0c581cd0a424fc402685d309fe076c3aa85bf0b46074c0c989330422566c0b787f32366125c012846708d208d44c281cf8706487a0e6c18b0a4205840ed85d30a8a0ebc56c8aea8317062c2d581cf032624cc108880f039a455c8d98075071e0ba422b88d50e8e317a22bce4d06aa24ea174d53d06921c942d583c32a1e209c0b091d32496176c2b18c88839f1ddc0e784e515d5073ea9e8af88317062c4078af48317062c499821122ae07941c783c31042469c87593d11951062e59289dd23c62c0a0c0c007010e06040d2813f0ada062c0e785bf0e2e115c0cf93a105d256e222bc85f10b245ac2d5852102c247340f98c4e839f062c42f8859231a04fc2b684ff0eee174c1df84dd0e5a067c29c81c10e0e219422b81ce8a731be40e784eb871e0d1226ec1f308ab246462744358b220724914418b827e062c290816108aa0d5c0d5418b831633843a683950869062e22a83570e8e05940c541c18e5a15b46dd4181800e021c0e081db034a04fc2e981810a8a0ba61c781cf86ae473a0c0c13f0ba606040cf83af0eae042c0e784dd1959073e396856d09fe217c42c918d2a361c1c17481858e5a15b427f914b11c506060f98c5f03e6217c42d91e910b246348b58857234e1d1c453951b0c2a58140b2835710ee1c2c0bf8539030a060429981e30352073c3bc838f005219d4951895d12b249f408586c318ad0706003808703b6069409f85d303820ebc27585458ada13fc3aa85bf0e2e4e841be81c707063962275c77709cb0efc3ce84dda3421d5c0a0810b02061cb40cf83af068e04f42b684ff0ba61c220e0c16506ae07040d5d4ff031504fe09f84dd0eee0efc0d58af289bb327c09f811d2aca319a21ac16506ae062e8cd83c30a7214ac912413f831604fc26e8c58827f062c26b8c8d027e31643ab80f9021610d209fc13f0317062c1cc84d7191a327c57981cd0b6a325c39095ac89bb203c579443590be215c4208c972c0a14dc941435187320d44a8c91cf1a6d0866a8c8ca28317059456c413f9236332a07bc91f1639021e1df808703161e4c3c68435070e1e5c10c84eb2c0631842728afb0ba615c43cb87930b72076c2a282190d7a13ac27f84dd00ea064c499924f2b76566c8d993e101ee031c09d813f0a020b8c83b89570049151627f94bd0d65139668c88cb0ace) (q (ReplayFast.packedGroup 6 0x67c1d78347022a56e49d087192206399c1a2413381ee04cc65192512a7a3162099c79714d203dc0b18b1f0266546462e85e12341058e5908163043233320b1cb2102ee05943d74133963e05dc0b283572be23d0207bc79701a31e3465740b38ae213841f691d90e2a1cf4a9f82e880a3021c0038051016603dc09980d10a4205841c1816281a304cc53485ab00860344ab6885922d624b40b1c79118d504ce3c88ca681ef241c059c051010e001c0598755030215e40c980f7026613fc2df8163022b076c2e98114826703dc0c08a69193e010cab688630f8a21648b584cb01a216ac0c98579026506061df8227234203dc0b1c79118b903de1cb839914d2327c021956d10c620a4ad640b383b601443bb80870ba6001c1df80b309fe15b407b8163032606040c5891d18be1cb41d787572c160d042ac80670641062e0c0818b2956256a0c5c56d03160a640088181032616ac27f81db0eee174c1df823b18aa1cb41d787570ab20d1473387a103821c1c38c88652206225c04b91d30a32219c6404299aada074c8bc885907ba05848c695a90a4508ee2de80110ff2064c2b684ff03b6174c24b82990ab20ebc11d8756853316f43fc856d09fe076c2e98469092e15641ff829918a64764202871505d10a662de856d0ba61334485885910c645ac8c6882910ca1c1c62b952909260584aed81e2831706040c985ab0ada13fc0ed87770ba60efc0c58a630e5a0ebc3ab960b0ab20d1473387a103821c1c38c88652206225c04b91d30a32176ca67856314cd08ee1a280971cce440a0c5d4ab116906060ed953d03020e642d584ff15b254ec1a495ad02c21d14039882723a6219c2ee84c5192616f490391531a190606a9e8a6e82c7021c1df82272342058c62f8163010e0efc11391a100a2001c07b874715d6217c42b91a72c0a05fc97e853282c7021c003805101ee058c0f98af882c754f402840f7816615b407b8163047632a40b1893714d6064c2b684ff03b61ddc2e983bf18b61cb41d78757068215641a280f905fe399c3d082e903821c1c38c88652206225c04b87c30a324b3ca678c8f00de4e6c6424163aa7a32a207bc0f7077e089c8d08c5a81ef32a4a8c8af4816729a405985790326327c2d5804301a2132cab6885910c645ac3e280f7026745e40b0813318b103de021956d10ae469c9e88ca2816729a43bb83bf044e468405980432ada218c4148c59073256b2059c0f71a6d014604385d3000e01440c580b30f0e058c0c98181053216ac9f883dd0a4205841c881d307ae47348b5885910ce1e4469395511a310f5e9f883dd0e2e15b427f8cbd19ba1cb4aa885590e8633641ff864d0ac61334485883908350e463c88aaa85330e443c88ce482c7060414c83bf044e1e1c29093f1009a0f741eb87170b7e15b427f85d302c61cb40cf8559273e544cab581d3040e19dc04b95990ff21d420b1c5ab0f0e14840b0870d085245acaa88162853316ac3c3852102c22a0ca748a2c816729a43c380b31a72337c0e88f8084cb55b48bc8f8103a621640b0858507ba4634a7a876483a70344ab68f8110b2160c40f90c083170144483413f8aca217caf8816506ae218c4a5882510524a72039d1af2ad901460438007027e01442e984ff0eaa076c2df85a308764fc41ee852102c21e1c2b68073032606040c5826507e21e1c3aa81d30b7e1e4414c84d684cb076c2e9811514f5062e0c085210ba613fc3aa81db0b7e168c21d93f107ba05840c5826507e3034486087d503c509963c88073032614840c0818b0b7e074c3aa878704ca0a662b684ff03b6174c50a8d270ff2025c24b855884cb16ac0c98161077e06bca3f838f036e56b4411882722d6474c0f185dd025e048c0968e1883171e1c53841818f0e32aa08ac72d093101ce9f88521009a05842e984ff0eaa076c2df85a303a61e1c2b683bf044e544c495817323424a3400a947f022a025c22585590e561cec8f3825f0a3a18cc13292b1053230d40398c1e826b019c256899280a3001c043813f00a2060422b813503160fc426580d1032616ac2b6956d22f22164431816122d6207c8c687c52476160c2c2846107ba148c383876519a604ce1d7813287e3062c0c981350b5606042b684ff0ba62ab453d88c5118e2aac1f8872d075e1d5c42b88590ab203e48c4834510820f441ff82ff1cce4a0c5308aa1074a12b425186f909bb19ac37b41358302062c2a280f90a7213740c9856d09fe076c2e983bf0a521cb41d7960b068e15648c4834500ce0bf417f8e6705d234a409a810d0df2009404c8171135d04d627f856d1cce0ba42ac83ff01f20efc68e87b9098a49ac09a84930e32312c2c6858f0a32182434f82ad11fa502434845298ada13fc4d58cd31352331c3fc85bd08d2125c6648559098a14a22a2c75718c114e60c9856d09fe076c2e98a9d14f62314463872d075e46241a282ff09cb399c17444dd83022e6a26bc75718b9062e0c083bf044e46840c58b9a88af04fc0c0856d09fe076c2e983bf1422283c668872d033e46841d787570ab2089c033918906430d1417e8e670df2070438c9103012e146447e81c306421ee2174c4ff0ff216f488192ba830315b427f85d3077e1ca4491878b23be03e435f818105d231740cf91a10ab2089c2568e6309ae27e48bc86f902c223f2174c1810e52) (ReplayFast.packedGroup 6 0x63e5678351179506267c08042810f1e2c203407180a20efc04382190f16063c0c481e5043a095403885ab111246dc1cd83c306aa304a12ac255195257041aa89451292033212ac72d0356065c19f94ab03961e2c1df832301360704335829d01fe0a6c38a816102de05c49ac851b04aa094c1d2843d0c12440c012884b055a113c0f386910f9e1afc3bf421d831e1e2c1df84ab00e216ac39681ab032e072c2b684ff043a1f6c1e183551829024e0cb833f295615b48da809d0386057c0498089028604f44278e5d055637240648449250d091e39681ab0ada16043a1926b0cb61ba437791030c120ab424b421d8e5a0efc1c78393068a0d046378c150df20bfc2c4836d090623cca1940718b561cb40d58197067e52ac0e5832301360704335829d01fe0a6c38a816102de05c49ac825504a618240f3802524da397415687cf22d6113c08c88590192176c07c807083cb062402880870432063c3c584b3043a07942ab80ff02c20cc210ec21d0aae091c24980fe8967021c10c818909c212cc0f2c1e5236e106a0f2c1e52b8232a2259c56d0cd61d0c383917d08350876655821d09660d5446644e184321e2c0c484b30692318226bd01310b257aa259d16918c1124e6688d4502c216dc8af43318736060438f839b03960e442db91f52515091e2ab85ab0a8603fc0b0915f25da33148b585630dc508762d581cb0fb60f0c1a4821c835356fc668418980a2021c10c81a9031e2ee4198878b077e0e1c39681ab032e15b427f8189048e124c5de8197067e1cb40d594ab0ada465438385810e8649ac32d86e90dde440c3048367092f1a44aa9858d23de476a249c72d077e0d141a086f905fe0db424187070e7a46546618ba2890716542c987430a7e1ba43489422848f13fc1c7834517321be42c494332756091a0c4c197067e1cb40d594ab077e026c0e0866b01fe0a7414d87070e2a146c0b78171049209541298609074a4d7c21e926d1cba0094881844f055a032434892dd0d7e120c8ca8beb17e206245fa4483930e2ecc0c48bb4867f01d42e7960a86631e2c5df41ab8ada1c64aa641a980a2021c10c818f0f1606a402881aa847713a424141ab83562efc2498bbd0b561d1c4fb88d4835716ac2b6809b0cd60a6c1258bbf096606ac11d8349179d08ee33591950e0e1d0c38f8543067e158c1f841ab91aa0f0c3a38821104e0cc45e741a9979a2ffca9e8c00831f1e2c24b81ab0476063c2d581a9236e0e6caf98889245e2b920d4c18f0b56072c07b8ae706aa53f407b94cc831f135c0c78ae3164a0d54ae0418f87364d9c3ef91e906ae57040b2956f128e06a4425856700de063c68a423b877e0704383823b0396135c8be839b164a060e0c1835722cd135ea6184e083570efc11084d703562ef4563835710be21642d5916b10ae21042b281652c0a21dc41281e30a6e160c03780cb02a6540426f84ed17ca01f45cf41ab8f1606aa26bc78b092e0efc0e0870703560d3c5de8499aa36225c8e98498869f16ac56b92ef180d06ae5688c0102ca0d5c1a781aa892f125c1fac4d709e656fc1fa44f381ee56fc58344e1964e19546a244d7a98a0e4432a8972892f101c25184972a7a2eaa251cad70a1a2f4224cc85f158d027604e8669259e144224bcbcf03e62b52249cbab07322efa230cacb0ac6297a203cad1080e300222bc6690a2108661df82190f3910a62b192fa843301440438219194e2eec2e8872908520e74a558383032e072c2d5856d09fe112c0b080ff0df20d141a1838f05ee1f6c1e1845706aa30da22bc1cb0b560d5418e881b1841112e2d592ed11de31aa214c7891775106eadf8c5e87ff30144dd8c0287e32fb4a9e8bc487af05c4289439781360a6a1c1c56d09fe51340cb87290ba20e0a1c8d5bf199d0e0e1d894d106820d144ba82ff00d61be404d925702e239741b5c36b0a3244021b5c56d0e520d1427f85d10df24f6c984818484330efc10c879c847708ec190c0f715f108ee8db80f715f508660288ca7043208be07b8af68433329c5de821917aa246456942198b560efc1108ad302ca0d5cb02856510be08bc412853710ae216462e806f108245aca68887703c6160c065950129762fca10ac563159502ce2b685bd2a524e7c9d081552b71021e02880070166021c10a8bb683034bb4809916b030108563c58546830314b437141338f16233a074c3bf04421e2c0748133236e57cc590413381ee2c8a074c17712de2b3a043c9fd13fe34dc5fb8087019b16dc0e595c122fa14bc18e91f48167001c02880cd01d204cc5fc80f7016504ce69d80cd0266065c2bc80430b561cb45fc91b71a7a0ec48b180af068a0bf417f95b1030205840db817b25da01348b588590bba12e425e89051a56062e2018430830323ec0e1413397f22c7c07bc1832c0903363c48bf881672c7c651819718ce010c2d588ef24ba0e4c46c81610bba03f448240878f1634e2028c0510f2601440438007077e02cc1c340c782ca0332059c5d303b604cc27f85b901ee064c10a924f2b761af4059836b294d02ce2dc879728ce13fc03a95c903024adc87c80b30d66091c063960f0c7e0b8c1b593a48303572403a86bd0b721e5c27f84f30ff2125c884836b012d03de07b8797195903de3cb80f682c7566486940f781ee04ccb0a85b909fe15c42e989bb0e5a))) (q (q (ReplayFast.packedGroup 6 0x83a286cc29000e2d32279cc7909d7001c5ae44e58c72184c32893872801138e27f897689c3100c9d844dfa25625c489444d7a9aa2d62269c5bd124112ce2e995f889474a341074485852a191ca484435886a0a72089d1410685037e023804f0909036e06d800301bd02a608984a30fed0206014808080c30294054857900c1128e031811284a3121c1284417882e128a255c5e727f5129e31e86dc884b109489544a3805e184402a93730ca5126626585ca891b123454c449390a61fd2241c62b257901e65188ab100f22d12230c56121fd113e392948a815715d4055444b90222af2224ca25161a01ec56d44218b6647fa066c71f019903566a084211899033e06780d515350e7e2f885ff0d6907ae6908a030576281a038c1d10b6e49241cf889f22d6205c8c6807103d511162db94d6886b00f496044218d2a347a20dc2b30001101e1ba86d4867b52f419e4401858e28621ffc89104910feea1986f887f3085c8d043f58ade49a4810860a87e32ca434a8b1887db0c3475b43eb82b24b6a1ebc00716250e46909812486f3038c7268191032a1802048c1a90121066e9d0939f033656e21bbc0eb14b50da60038c7486830da41b7834086d70dac52b807d15090dae03c807718450d8622295d282cf05840b395290a690c86a8b832086a313fc272434f800e31da19fd24114e90cc60038c7a86470eacaea85d311390c86190800718f10c863cd80070f2e31ea175c00715dd0ab639b892e8213137ca78810905590ba603a810b1b8620ca173c0f30b7a3cea156d4e702a10a7ea6787b884ab07f42ac40d181c60342117c5d107d5087609c92f684331d644ea41e585aa2b7a0f1c1370b5907362d888a2837f14d45b741a98ade0f5a0c7c6cd0d921b4403a8608831317e4ad841858bda0fea0c1c2612935057eac8952e827f22bc43f41258b6e1762090ce172b8a049470640f7891618ea076d0fd094d03a60b7815e8123138c04895d281a313a489240cd81f221ca063c6cb055a2422061c5cf0e6e5452048c44922a60fb4271816f0121021e0c98211236606fa038c361053e1d9a028d529139d001e0038797000e01442008bbb00e21c1c38b80d122fa32b2038c0710e5a100400380c7032e44242dc84ff0ae2173402883bf0ad251cc3c6874302e205bc49084210c820fe433893f9010e50741858703077627d489e818509a6178c9ea80c2818f014400384011776031c383871701a2072c1cd917d03062ca2063cbbb0ad21e340b08793195e32b41cd81cb0b6e079c44387cf11ca239c8d3852e810f513ca5581970e5a16041748e5d227a094c1bb834280e7397417440718f12001c3c9800700a21e341ff400780e21e440388051000e328429081610f0e329c5dd950d030101c60288007077e01c41118073010e0334074878b01da031c07b8321236a05842d583bf0d4a45ac42c85db0a5a404c1cd8cb081ef072c2b6878b0b561cb41df8223236e03dc0cb91b50d4a05843e7916b0232208c42c94db284e55f4433852d202607c41c78129078e048417390bb06aa30ba090d343191503de8db812115f5031e0288bbd00a2001c0388073010e03b406680e90ada1e2c27f85ab0e5a0efc11180c7032e03dc09f874717320d546c488d50df213aa09fcba506aa0bac7bf40f7818e46d40b085ab077e07049a187071346216444f94db10ce14ac5f689872515031e2b685ab01ee031c14c8121159a2b141aa82eb078e208c413918d23a6219443387071b3d04862d5813e818f2b5c0638ba481ef0efc0e0870709320d3a076c0cd0f1616ac1df8223149203dc0768aad236a1a941cd816122d6135a07bc72d077e46dc07b8a2d032e46d435281610fa645ac406885929b614b42b19013152a0e3c9a1926b0682297438389c081d303341df822314d2010c8bc8161236a03a2066cbb90f160334654915d1955033655388bf1182033455240ed955a57cc515408780e601440388007194e0efc3ce83bf04462eec0e58087031203b409091b502c2112a090c12101ee2bb2076c56d09fe174439680ed045d06262d583bf031e062435288ef14fd063e2b684ff0ba21cb40c480eda36a486403080ec831303dc50f40b381662fba076c1710ba2513ca5581970e5a0ec4a688e5d22c625d417f836a810f0624534407380e2014400381e5010e01cc3c580ed0432106c8db8c6082671c1c8c040edab7e0872043c07307221e2c0d4915d06f101ce0438bb9026616ac2bc878b031e01cc4938bcf124a2f440e6829917822f1c12a885710b221048b5918d22c21c1c8ee91d913b610d40b083f107ba1b3c0f381e3099a2f242c1929b023e03b212ac8672afa2f1412a8bc880e716ac3c58323180e0d241cc8ad92b5a01cc0b0882717e2454c8e9886717d50c8e3c5953d177d095633483ed2309063e0c78a4a83cb01440388bbb03ca329a10eca7b236e29e20f2c1e5043231720f2d5bf14c5063e52a953d14a5021e0f280870f160fd2043c1e5010e16ac10e878b15922f3c5e892ef0e0e063a10ec78b094607cca9e8ad483cb1e240f242198b56072c86887dd22d607a408c8857121a55620f2cbb918ba1434569418f831e15b43bb84070b560794a8c885f124e2494525885906260a648b58bd7178e10d48ec89db0d9e2f141ee88e1179107963bb840708c228748ec82991599) (ReplayFast.packedGroup 6 0x1c4e580758042016c3c883308043016c003802118fd00e62d58264804303a4052805b000e079c01c8075021a31f4010805b03b615e400380110d9e0a64639410d80b60d3a03ac05b021900e60f380e9023a029402d80210baa001c0868c77021e31f400385ab00b631dc03a811d004217543a38171098a17744b2896918a2215c42c87251082469c8b5918d08861de43b38765071e1b0c36086930c2a1c2c0d785eb01f220b40d58c71012231cc0e9917900720fa20d5c9ef0412160c136417180b60da2087c4ff00ea15e40c985d30e5a0ebc0d583450d66399c3dc81c1220607d4a67410d8a0e0832074c05b000e084c63f40258af2064c2e987570e5a0ebc074810f021a0d1401286b302e2577a109c00700b61394010821304222992109c2130042016c003834f14ca08de0c992f08427016c0038c7d0aba4c92106c00718ee267c63e41f58a3204520f3c00700b6318c02d890102eb016c19840bf867e2a32052c05b02e901c60c982112366174c386944f03e9016e3c78799075a008495c81c90426064c02d90f900e2029404c87030042084c95c81c9032608349be85ab03ce45ac42c85dd1216226c4f089df1299029601081930b5607140de855b02c24f1a02dc3ad00420d7c8ba803f0af201c408e80bf233a084c0c985d325724df410685910392167402d94b7014a05ec11b8795226a13f47c08c371842172461642e980120054196423786c61fcc0258f3480e31e5401080bf233a01c4174919d046e363a174c8c51172490445a4237918e22dc92088ba80e3174c0108579017e084c0c99607046e0a3c17491b322ea0d7c01f8161233a0bac0b78e4d181217d42fe88eb09fa24f44a7895112760e2c3a5807085d70d7c174821322ea00fc6a483cb0871060e34785a2817f0c8c0104095802202fa010c00700420bac42f80950aca060a04ac5d5012a008411391a108aa0bae17580218f2a00821a3c23f0c1100863cc8cad07ba00841eb42a78cf2444c153402187520d1c42f885922d602540b282f90ae612d48bc87070a6a00841bf8c4087bb1e6404a8a6c87af1e641fc8346876b13fc4bc416382c6504a1a3c79915ed00862b685bd068e00849cf43478ada13fc0ed85bd0ff223b49cf819908d2058a0e6c6b30689025626d871f0eae042c03a91a1027a04e4083814101f2175438481db012a1d3c95a83b5033e1cd41a385d30f161e1c3e3838d05fa0bfc34e83d7039a15b4271866d1cc61b6c88383f30cfe0b8c219875b0e7a148a0e6c85f10b2196403a86bf000e1c8424a80430ae6073467a83dd090219b43514721800e33f42b98cf68e3b3e847c783271f2d025604a84db8e12001c38e856510be060e42d91e909b502560cf8709012a174c38e871f0eae468407c810b027a1e44396885f10b245ac42b88410baa001c63e8c750ae60be443b8c770e0e160c0e089ef181a1acc0c18c708e3f1c2438e8455800e115238ec00715de1c263cc809489b74c7c6284095812a0cc20c5c4db0315115648c8c6287f3246463540958f2a2bdc2b2885f10b647a404a83f9263e317204acaf7012a217c42d91e90aca4c7c22a4095812a1c7211bd4ad04b213fc0c44095842e174c1d5819f0e5a4f8c8dd937d2b7216741f18709046e14ec11e80952296264414e471d842e46841c546d3827a089a272c2e911790e762b186d284d309a42724383873a0e0a38bc3d92731142e003850a882f0a1c20b40c78eba031a384c2170e111c4e1658854890711e424144698b9e11a2196c32d02e504560cf8114892f17bc24b466d8e5625d2096c12d0cd90e0ea5583828e1b065c38e41f5a95607d2303c50513c506e601f81b8838f1d740e345a78636284a0c4c72b031112562d384948c0b181430340978a9a025a384c3ab1b311a6e22e869a8b6f4d6c6a7426d8b6e4952125c24b04d91c0e0b091c08afb0e6c2be45118d5a03ac27485108dc732fc0038b668dbb2cf40038be087431bbc27e438985720e221cac395074115fe5ee8007166d15f641088890232469c2bf857d28c5059e38381668da70584368d58f29b51b363c58b5e8d971e2c2da46c98aba33b235ec5a913b11ace27f856d0df11a9600892cc8d3b220c0128103044e4552348c78b066119ee2df84ea80f70f443d1407780ee01e403d8ab88abf1d5c505450b86ae0d2455a43df8b660f7a03bc1a500ee01e21efc3df0abe1c44897850a8cef1cb40cb83428cbf2f7c0038b3a8cab0ef41be46538d2a2fba327c00716ad18fe53e8007146d18ee5268007145d18be5ec80071669179e54280071475178e30084808bc336347c9831f1ead177e7158f8505023d522ecc8911c25175e71688db1d110e861d08bae867b13fc19e45cd874631722e5d25b14e916fe3cb85b98f360cc22dac00716bd16c6181837c8b5b16cc8c8450f8b5e143a2bac00716c515c6094812f1c1115ae0968e6e8ad3001c5b04567800e2d522b0c0071565155e0038b3e897b123455144bb8976131c25e8cea8a8f434c110454598e6544463c454382da05a4559454182b60c121edc1990a810f661ec83db0c9d14fe0068304897733bc25d8cf88a7304e40328201296514de0a193688a672994297c00714650cc61988b5e8a530104a4c40ef857203ba28ec5912459146e0ac8a888a2715b42ba91288a231644971420f8326)) (q (ReplayFast.packedGroup 6 0x3b4c1938ec883370cac17583f3079e0b34079852b00960e04a44800081f70bac19583cf07e6000407982cd034a24ac175819a81e71e54121853504820abc19583cf05d60b3493484c50b7e0fcc1c580d500b6317416883f1037a02846f980f304da13e407d836d06ce1c72168c169069a2804168854e84870abc19583cf05d60b3493485bf07e61494121838b01aa016c62e834d00020b441b684db1f16106e18b8f9e84871494291856f07e103ee07d87d1096a14246b240fb857e0b1407d424185d60f3c16682410016090c2f7832b08360fca157c2cd05d614fc15783cf05d60fcc000832a8a9f3cbc1658e7c8a7f1e3c00883cf06560b341758a0926b24d5c020800b279e11a400689bf07e60e041f885bf01aa016c62e834d098a1dd41e5818726822e54a95873d053621849c28653042514ae5878b7d12551396272852b210a0c5c857452b89ca0c74187909a86570f3c262832b1f351406175914711490cae17583f30f2a0e2c1e782cd098a0cac50493592c263c341b6830f1f210cae17583f30f2a0e2c1e784c51f520c741888f0d1f2203d41b6961281eb0b34175958d01e603d46e091ab139a0cac04444e59e9e3ce41888f4289b7107c1658f2e859b0b3426282eb07e61394079821b0daa07946df81bc859b131417583f3079e140417583f3098a136c29f82cd06da14ac1e791ab1df60c3c7ab453f898a14b61e782eb0daa0fca295c4db098a0bac1f98a05059a0f3c7ac42cd86da0b32293c5190b85141e18e900c89cb131422343ed9b5636b42d142cd89ca07942838527059a0fb475c4527a0c20c348354507858e3302272ccfb17a5136e1758795071510064d38e1b1b62100476c83151d2d13267f3900906223fca262c2eb0f2a1ae225fc96b2bba527225ecdcd1ba1123624684bd097e131468f448d9a5e12342658d1a896b40bc75744998b6e4d8c7ef44958d560fca245c56506ae4f72230d0c523d61182234c469000e23e2234c967079e0bac1f9823504621b5430185f505d61e543cc86b484af43f424b4233802208d499340898466114412b4017802e022422a81bc88a3086c1758df3013611542289333292a11d222ac01100260ba2228c29b2a6e0a4a0e4c90f039226c2225c011122e363a223c2eb07e60f3c280444583a60c8216cc2d924ed110e223913108f910ee5d68c6f0736318a21cc4ed2a4d10ce2be922a87f31d34a9d43f7832e48821f9cc4316a600845d38b53000e30fc02d8c3d16a6072c0038c3f0f2a311c3c790dd18910fa61a6937487b31d1c449427384e61b1a1e8ccf3000e2dfa1d5c23510250e9e39b85f9068a0d0c1b294ae87232e740038b2e8647048429942b38aae3032061c5f701861142104cd670a9d044e0898f0283570c547ac4149829204f41ec939080b71e643ca8cad0f321d8402d81ab16bd079e1d383cf015d066e85e82b2826749a46ad40b382b21d6a02dc7990f1e02cc02d8323157e2e542b2874704120eac191819b079e46e2059c2eb16be04cc05983e90396079c57440b382661d845af810d074e0bac05941338f1e2d7c1758bbb188a1d8408683a70e5a04cc38383c502c24bb48b583f310b24764aa48563190d04ce396839107a221648b589a3024a05840998aaa87231d1c1c886bd14da158c48a8c8687e7072c0cb85a90f9e45ac3ec8119234e216444c9549284e0f448ff852d0a56158c34a81f12556342424590bb1a350f460cb9549284e158c68c891521764d4455540b395a62ea442f82f910b21c1c1e880b287d3072c0f381cb0ec204341d3878f0b521714595874723922c642de819b0e0e0e4443284450d7a28a444780cb0a4e158c2c38b1508761dea1eec7f907ed07d63a381f487af13a449f43ad8b7a182a106c20d09f90dfe5618101156909b61bf826c85d71e5417543a9946a008453b439d956a0084581436189a20d821bfc4991a26132468f4369899613345f1435f8bf2198439595ae83130a540c49490811f023c46b434f96ce2e442258b6c868f27e4a6894090ead0cfe5ae8b930b523572175c2eb06fe0a3a175c79916bd0a6629f938a851f0434190428980420c8213cc4cb170107062ef81c11c4e0a1c7b0426d92da29aa132cda91af614246da421584b2095c2fc80150611084e5cb8b3b158254ac5b4420da85e0a220e6c32116b907062ef827b04f238ca0b6c72d039904ce10d9210821b1e3c4e28133248e0434658413382da0436099810d038207447c09247192907063cc810d12621e64923891916562aac48a821b1a320e748da410d8f320432099c799026631aa0b3cf57061e3d62099c1330382059a099c16703a615b492285c90266158c3c78c8a82cf00845d68021177a059c0e9856f0042172409985630f322fa20b3c1d30b9200842b68167042a04ce87781330da1082638386bc833715b40cd41678aca1b440b390ee83eb159435e41e79162217a0e9c795035714d49ca81aa8383491c3c78cb0835714d44cf816c82eb0d8c29481bc82e34904525416d80422ef2089c31b1df5008e2bc821b051e520ca5595b50e5a46d400d800d00460564089810f8312096a086c021177502961d280c7068d0086052805b000e05d43c589d1004101d602d800712ce01d2074c16d25bd00863c88020814b03a43c880a481d31ddc02d800712ce0082052c77700b6) (ReplayFast.packedGroup 6 0x2e1c08095390ac61a4c13c836116f101ee0c681cb20264bb41d187cf22d6351c555811910b201ec98681f11216349c69980f921d23462147c1ef051e0cfa173c37f0f361e543c785790486016c62e83ab05ce0bac1f9858f0b2a16841fa833d079e101a173c2e707490eae29a83ab03a615742d2931d17290e963ca82eb0af200041e792e5037a111c02083fe85cf1e543c7879b00460bac1f9857906fe00041e783cb236a470497281bd18ba15442ec912d05ce02ec1d28a0c87572e346a1925b1a810e960f780f70746074c6a1439fa1020c242f885f90e4e19c406a437f86fe16e45dd8021194d0dfe2da8b7308962ce207dc0fb1f7a3f341888fbe86f30c447b342518fe209421a8c93927ad0d2e345818484731cb411c8344802300441d54237802208da052c01101490096008802481cb0044072434180224ed2196c01109650cae00884a282130044084409180220242043c011010d091e0088246864f004421f42e980221802169c01123cd087e008821e85a300441d242cd80224e42157c011251909fe008938c82bf00440af4275802247f2132c01129810976008926c847300448a042338022397210dc0112611079e008884e836b004490641a98022440a0c2c0110c11008e011809b04364864ac884508047008c3cc8c10811300442f140238796098417589e50046501c27e87990f2a086c1668017011200442bc82eb071611a40cb91f70e5a079c1a083508047004410d826105d627943cc82cd08d21e54000801707160fcc39e802323820644300823904b9008e008821b0e7a1e3c13082eb13ca008c3cc82cd08d21e5400080171966365c1f9826509fe276c1ee8379035205bc0c282c1046606d2132c79505d60e2c8ce879904c227942df83f3088a14d411c80f717261c44801425d85820db44d38e1b04e9008e3ca826105d627943cc82cd07ee190c39e83dd004509660b98177009a1ff2120c76f01050236046834b06aa0d6457f421399e2340a106c2950565080e39492f48227044c10183190e61080e7cf831f1eb1059e10183e502cd080e7808f03061a3bea00cc2210226007400c831f06323e7a089c1131e2103a61109572814716fc00380a3184e30940748c2283bb18a4a3240a38b7e001c0518c26839b098410641b1853a096a0cdc12f1a9905a60b48b4306962d920b4c35506922d02099c277050638e2051c00700864e545ce40a18b7e2cbc5a18b51169e465c5a5408380020cc201dc01f1b4637d418a8de6803f007c5488db4803f0c3418d8dea800316fc17583f3073e00ec00f91d70e7a1a14000896b0146016c0e6400181420bac00f91d70d0a0e7c39e808300760f3c000816900b653441909529236a04cc29a416985d60fcc0519269293a12fc474800d0a6a0c246bb8543048103562bc8742815f4df48d083090431007e008878f05d60e2c057803b07960f3ca79839f00020fcc2348693003e0354934949d0c5a25ac25f800d220623a4a9985350266016c2d2830906fa35dc12081db02d2084c1bf8aae826716fc5c88b8f0d622af206ac01f05d60e2c2df80d500b62d7206ac01105d60fcc01d83cb015e20f43c783cf29e60e7c0008469014618a4455953322061a0c2de9491040604cc46640a38146126425e831d063642e40cd80d51e29007e17580af00760f3c00083f3003e1112099c26104b213f200fc5bd0ada04cc00f40f7972a2e3459c805b0b9902be1e583cf05d600042df869305a61a1494c86b50f1e1fe41c5836d088a14d43f28177233a02bc59c8b9518ba2e345c985a5020101ce0398ed9062a3b12039c30d06363b3a01dc1b105be0f3c1758073253200ec17583f301ee3d547bf85a706323cca07bc2eb07e603dc15d81dd0b4e41120eec2bb0632169c79540f785d60fcc7ac8efb063a387201dc2eb00e61ad48eb929905be000423c846b08e611ec1e583cf08a653cc1f988af071607742ca85a10e9e0dc43fc92db1b7205dc5d8815526ee02bcb03857904ba1d0c0e284fd0aa6078c25886d7119a269c07b82bb0076411a07bcfc11ffa40047d98ef50cfa03da01dc2bb00764124825802b209d077600882eb071622bc02282df000211ec1e7846905a209fa039c2df000211e4239847b079e114c17594f3073e17bc33f868103ba0e2c13285f30e7a54ccabc80731b3a37746ed8de31bbe00ec015426580221a04000847b079e0bac16f81dd071611a41688265008a22bc13fd3cb227e115472e426585be11e4474853504ca44fc1b787e484cb37646f28d7e83bb0bac1c582df000211e41e782eb07e60abc16881dd09fe09fc4578535057609920eec0110d02000423d847908e60bac2348443217e0dbc0ee82e9008a0cb49e542e985be1f92168c2eb1ae60fca157c6810bde000423c847b07960f3c17594f3073e16fc2f995332af201cc2cb837d1ee2016c121c321171901ce00880450b7a11a403993cb217e0ba2101d38509ce080c86742419af2107a0cdd0b906123c9c795800d0636527478940fb81f64114186903c81f70c6c18a903481eb4df41b2927e81e70b0405187730932169c18e8a1681ab0af473a40a185d60e2a000c2af06560f3c17582cd24d216fc1f9824101e611d485e95370be203ec0cd80d507e2016c62e90b9079603d400085010486028498a424384da13e44d282cb1db6)))) (q (q (q (ReplayFast.packedGroup 6 0x274049835b2866028a1d0c5bf044646d2099c2dd05d60f141ec824105ba0b841758133285e09be1d082b282672f4c0a694390566092c099826e87b30b7417085bf05d60f1403a809b10390f162df822302cd0da62df854501420da21dfc2dd0fc90e9e13c82d103521c121cac43b283e0e540508bbe858b16fca8e80a1058a15fa051c0a307190e6e2f094431e210e5e5ac839381422cc21c6cb2f01422d0a1bfc0a114ad0dde2559400850342b4140871b1c7d0a0613e828705023f42112c5bf044a044a0d5c8f1007503767cf81ab1f15010e01a82eb1ab2142441a87bf01ba001c0218cfe86c3173ca6c4357a14a0c34849434f9f4a3e5c18d8f5e868711bc8e3432f86de0574182431386263c6c804831d1fe50c4e1898f4d06363d02189c319063e429a151c82b054619f475042f7a0a2505482a4287850e09f216fc1db070d04962df86e3024a0b7c0038b11065e341a16fc5bf069d0b4e2cd91f306f90b1652884cd17d10abe0508b70842716fc5d080a1184d07be2df82130142329c5f484c117e506362df8a4f01422a1a066cb3916e6028606680a106ba0efc3c38386819b001c5b180a106ba0efc1c381ef0776063433d8393115210cc40c84b905ee0c34188830f242a1524a52876d06ba04640f785bf1f463d1c8018dfb044608840d981b705b61564066814c855744a4a7295948143028433d41d7aa6a0d0a050c0a103ae1e1c2b441d78142001c0eb8b60842f065c39683450af247140b683c51b7250aa050c5b5042e063400380a10af21e2c33591c50e0e465c5b140a181420e6c003878b16c502861df876103e2063432781ef000e11a415583550f162d4405083d90e0e091c5a442ab8b52001c21983c31046209c3ed918d23a61614a6d87650ac61c1c3c5872d24d62dea0c6c18d0acd085e2df84eb0d9615841ab821685231e1c0eb4245848e1e72118d1310c560aaa0c6c349031a1b2c10bc4330ae906363658349031a001c2df844f17210806335839683af1e4401c41c78b5e45820a7c7b9074e10320a4c2eb0565047e4fd8e71023e3afa092ccd5000e2db2044c211258d021e2858ab7069a2d9202cc1c707fd013e2bc8086808f1f4483d82c51d85004e01c82310ba613a4027805905c60fc4225837701d6011c319814d0112004c0a4808b013e0a44157850509be44a41eb85bd21fa23fc068c2d309c5022602c824480bb2d945bb8ab710222daa02cc791009e13a411881f1042e0f6c0a7815100ba0162009c4e90462004c00d80e301a202240a685bd02490166274804f008e08c402c820706c20fa428e41d396c607cc5aa405d80ba0ba202cc4e9029e038c02c418f972e2da40f98ac0808f011c020814c80b30f6c02c4125813e44a2027c04f05c604942e081d3009e0b8c092847b0c5a13a40a980410491013e092804f09d2041c2e0823103e2090c23b821726ee0222027c1250b7a17042dd85910b1e040c083823105d60fc40278633225205ac122851f07ba0844100817724fe51940c7914b0512075c5b0828905be2e2455d8b8b11920c4a16fc28905be2b0c1ec8abc85bf0a243588b9129ba4dea0ebcb7716ea2adc35881be831f08c41bf818e824b04940eb82458fe60fc20ebc125071a00341f481d70a0a042c27482310ba60d841228481088617b431381390dee0b7c46943e98c5a0914171438d89d20494118810705d2040c0b5804f07e20e3424043ab8cba52e21bfc2eb070e0b3c2d842df8f061b82092c2df0216040c274866b0dee1e2c09286e10bda1914395823b0b320dfc23b83e509010dfe11883f1047a144c196423b89d208ec23b847c824b040c08386890d0e049216fc2e30d5213a416f83ab00820dfa1efc02118f10dfe0a981d3842e07c2092c5d31f6a08c40b582e9009e11fa03dc5bf19e633fc6828d0707be33ba03ac14f1aaa053201ccb5f0662553c03a805b18ba00e41bf92d315a500e603d83312a9e074c02d8c5d05d60fa41f984511a8e2cac011856f1556049401c916b1a4e21648a995471a3111461f481cb0b560bac861925b0f9e2ca492a802315510fce198954f00f614840e9407b86621e54198954f00b631740b0892900ea01ec07b8ad280f70cc4aa7805b18ba0bac1f4818100f60e8c0118b2a802300441f943d787ae0fca052c0a507e5039607283f2847708ec1f942eb85d60fca225c51107e50ae615c8474888f0ae45be443f85724a9a063c0c707e50dde1bb83f2821304241f9409381260fca123c24707e50c9e19383f2887b0ae494a4407857254da1ffc2b91cb1078e15c81e287ef0ae45d8421d85720872172c2b905c90b4616883f287eb0ae4aaa43f1887a0fca024c2b900910f9615c8e1287bb21741f943ab8572527212ec25d07e50e9615c92f6871b0ae49dd438b85724d621c2c2b923550d8615c9118867f0ae488b433d85721a3216ec2dd07e508f611e83f284930ae412442e185c20fca16dc2db07e50b5616a83f285af0b5c1f942cf859e0fca122c2b904890b9e34f83f285c71ab41f942ab85721aea147c2e307e508fe11f83f284f31a9c1f9424385720e2a0f8c2b90719046615c838481c303841f940e781ce0fca080c2ab07e503ae07583f281ef0cc41bf81ef05d60fcc011879b0f1e1e5414782e702c2090c02d8c5d075601ec5208b9501ee2e4c94085a926fe) (ReplayFast.packedGroup 6 0x702094c197068a0ab41fd82b280df01bc094809f0056090416e84690b7e0bac19380d504420a7428d811282ab31fc5d78c7d18a2496c5ac406f851204a4053809f0056090413c82e7092a0b74349846905d60e1c0aa81b500de06ec17f819f055a0b420ddc5bf070e174c8f981fd052a57940c981af037623da0fec087031e16a40d894e110b246348ff8b62810f16fc0ff406f85d6090424a802b070e11a41738279014e05542df81b506de04a404f82dd2342455c867820b26fa021c0bf8063061217e412f829700de07f40ffcb8f172254f45b341fd831e06c42b287cd29c106c62df839d2a7a2b0a094c0a7013e00ac120827905c60b9c24a82dd0d2611a4175812902aa06c40da81fd042a0a240b481ff2bca135c1e38823231a13f45a38b4f08422d420ffc5bf16ba13f40c78b512a7a2d020fec2eb048204a423480a7036206d42e9809f05ba46843ab81fd2bca04f415983550502091c0bb41fd8b7e085c11341b585122d620d8c09f00560b7417582b309fa085419b85bf2ae603541104179800e0e4a0aac1b529a504ce2b7860b23c2476a093c5bf0a660da427940d1833e1502053c02b06ca04a2049c3710ebd013e74a83111d4500ae120804f0dca00aa027c2eb05c20b7416b8241092a024c068813302aa013c13c82e704c2049c1438179007e017ca178377014e47120bcce43050a38fa093c26108d2508ca158dd70a0601a410f812702f20fea015c093009e090417182d705ba0b840d88e9101f63f2c7328fc3006a1bcc3778fc500563f1a0d8c2dd05c2024c0d88ea1009e09041718fed1ff20c448078e65200a00d405881330de6401c09784590bd106c611681330126013c12082e305ba0b8433e81b11d2e3a5437783111d3a3a8c31b8e651d360f4c308883b0ca20bec4358487054506c60998093009e090416e82eb0336353408e812b0de616fc7208f5f031306dc11341558ba2173c6b194331b36442c6d9819b0de636b20a4c459099d04ce049804f04820b8c16e82e11d261bcc37786e51fae3f647ee89a71cca3f5401a802b88b200aa068c13301260b74068809f1ec1034612082eb05ba013c06881b7052609ba068c241092a0bac1c3804f04f20b5c17084690b7e05dc1138221023a0b7c0a480d10aaa05540ff81fd151e0df40a681a90dce1bc4325414984a20902068c2d70ba604cc049824105ba0b8413c82e708d203440a482d10e2a0e9a0a4c65b0c8a3f6474e8fc709fa353480541338c9a0b7427e82dd05d6083204ec09d022e0482049c1490126184c16b82dd05c2269c03980fb04f600cca0080b10fda4484099811d0792001c06b413385ba052416b80fb134e0b8403980b10126184c13d94010fce121ca0b804f0482184c13d94010fde214c326827905c611a4193874301aa49ac13486510ada478431a92a124ce06c4099414981261934027824105c60b5c16e82e11cca062437986e50e7e08a41ab811d02920a7417b81b706b50bde16e829d007e09041718e6508d24b04217840505ed0d5e1ab830d213e3b4481f8d4d20c90d5e82d908d1d8e353481b42298c2608a43f788530cae1944209863706ad0d6e7c6830d1f2904ce37986e5204e3a94099902285ef0b4438a817684fb0bac1c341898482013c2f980930c9a0b7427e82610c9a50cc87b818906ed024e027824105ba024c04f82f704c20d6c2f9943303120ddc13e8e5f04ee39521bbc2e31cca09e4173849508d200fca1885f90c9254cc05380d127e61bcc217435b86b642b418a908285ef027c12082f706ee0c541bf86f321610dfe04f82e105ee0ddc18a8ee120f20b5c82a8241025e353437290b286ef0bdc04f824105ae0b8484c8ecb2072187401980b1216e1f9c24394170dca425a1adc30d0636426217bc09f009e090417182d705c239941ad830d1d96422c81c82f7016208a437387e7267e425a1add069213a3b548208229016204cc3f390a3090e1b9ca0b90aa85ef4244765908b0266417a128c469064d0626234806900be0a740bc8e670df21bec1684179802a002428a857902f1049e2c0838681270904377809320be0c34834409381264064186901e8127024c027824104f20b8c16b8263024e04bc099818905e2201c40187eb090e0dda0c4d039062a0bda099c12f0066187c22c822907921fb4003912101b5049e131804f04820b8c16b82e11d963ac418a8ee11cca3b749a687e704a21b9476f40938126027e377824081270904349809320e241ca049c24101261bcc812409385ba0bac131820c809f09043c583bf0482125402795330dfa024c17182d705ba0bac1c381db06fa0ebc2f987070dde1cfc1448189039a2d0c5a78b4716a216b45a0404f812649fc2e983bf0be6090416e846905d61c542b682d1013e064c0278e6700da0a2426b8bd2813f0b742b682eb0482125417382e3077e17cc04984690e2a0b44093865b039a1bcc79b878b05121c1c2df8167044e04cc5c28b9116a2131c0af809f16f504ce2df8b5902662d9c5c785ad07a104ce0c785a923222d52094c2eb048212541c34127833e56e41d7838680d701ac9ce409384821bcc120849505d6024c1c341238252048c707411f824e047a051ce71026215aa04ec37f148d024e17585bf0126088416e816681270efc2f9824105ba11a41758133032e0e8419380ff0af2)) (q (ReplayFast.packedGroup 6 0x19e430a83e110d621b44298487107e20241e6869905e23bc4229811d108902d601580cb051e00cc0158feb05d63fbc2df87e5134e02d47f680cd1fd2036c07487ad10120bcc08e812b01eb3d5c0c48e3c81d319d47f786150fca1a64389845308b63f948b284c881b7269c17583c11fc616d41b38144819b00ac7f586750c2a0bac1f0886d10a620fc40486970ec210ac1e08fe306ce0e1a05ac9a700663fbc0158feb0c2a0bac05a8fe9050a033426486ed0661033622d812f019a0bd400380db0f761efc43787ad0bc90336403880510de20fc2f240b5934e00cc23486e9016a09ac1418faf094e38f205ac2eb0d1618f472491511fc61cbc1e086a5181900ce05a804f017a00ac2fd830d06361f9483180330c320bac13b94010fda448406680f5079203a400390d51df103d62df812b1f26062472d40e98c3209dca0087ed224200cc17585bf0792001c1e080db1f26422422d88d12129033630c827728021fb48908033023a0f2400380db21aa3e4c22d8ef90282425205ac0bd005617ec175830d063616fc3f282d51afa269c07d8277016a03a41c3835d019a047407a8ef902723e4a07ac9530541033642290b52b9a033477c892b0326258c10381b71cb503a618d830d017a00ac2fd89a705aa03ec13b80b501d219e430c87610d2d03a630c887510f2121c3f583cd005a3be49d78e5a816b02f401585fb05aa03ec33c89a704ee1864175845301d20e1c3b080b510f903a6229802b0bf60b5407d8679134e09dc30c835d00071a64153887900061fac2bb40cd84463e4a05ec30d0636007c05e8d7d134e0b2415d909b207a0b6440587e906ea44fa05ec30d063602f4831407380e60c6c1868dec80e736dc1888da0809f01cc02740c79bee0c546d240bd858e01ca05ac87510f2121c3f590b700060a92052c1cb0b564c8a04fc2eb070e11a42df824500bf0bac04f806d0af2065c05a872d03ae029497991b500be00fcac080c30df1029603781970e5a13ec0368579016a0bac2df8223010a029466b82b2816b0d8c29481c2814b065c0eb84fb00de02140e1828f115e1be2042c143051d017e1b2872d032e075c175806d0af24bcc8da8175108e04a402f825b00db029438382eb00da1db43c58085016a0c8405e82f902ca217ca7b865e817b0bac57740b58b7e2adc5b88b7703ea2dd2042c5bf000e02842bf8aaf0dba07d459d4075835200441be406d8e7a01d405e80cd0e7201b42bc8505032247040ac80c31cce43e49f6816121c6581c00d878b04c21c1c03785bf05d6181c2ac876d070e0d7406382d526d2114c26a86f713e6398c05a835b010a15ec440841106422e442878b8e816b3d8c7ae86171ea60a9c05a8ee4818f01bc14784fb2921030e6c08d89061a361a05ec0750e7a030c05e80cd0af2023c037846905d603a205ec4690212173c2bc808f00de16fc17582db01ca01b414e93af01324da4ae68791017a0e1c25b80c722e656d460585270e3209d2061c78b00ea15e4047873d00de11a42df80f505b60974072806d28060a74278809926d21bdcae68791017a01d417583870c8e16fc278857901861b848b9875d0a4e049c68540f580ea15e4047873d00de11a417580cd01d30a74147809902d61e440808386819b01d42bc82eb0f220e1c061872d032e4bcc14581d6818702943c582eb0f2205e40aa40a585d60cc204fc76d070d024e57b8165019901d639e82eb0b7e088c1108579014a130c0cb872d013604740d2826100de0a6c14e8253059e0b6c318876d2ad20e1c1ae80c30f3a01d42ac84570b12164c9f6823b01fe03a407a81410dda027c0498115016237849ff8e06822b1ecc8828d4d1c0103fe7028dcb1bfe1ecc6b840f59c0637f46e387b31add03a62e785bf083218bc05084bb19d101d63b682eb0b7e1e7407486ed00ea398c256935f0236006c73540e98a9a01bc26e93e709da053a061d5690af20e0ca2683b128ca4852052c2eb0b7e088405280f6814f31fc6288baf24b631f2052c2eb0b7e088c110809b0af219ac3c58201053a0b3c3188791070e02942aa81910366065422b908108d219ac14e823d04660bac1de825f06fa0d7c1d5858f07ae4a1a052c2eb0b7e0884111809b0cd60a7411e914f2b023dc416782010f1615e42348387014e39ac0bd84390e2a030c73380a50e721ee2061c5950b2e1952053c09b0cd60a748a78631040215e400a816f06be097a04fcd5f1aea35ac6b484171a95024e6e78dc50a7a3542037c5bf05d600ac03780930186029c840815b01d2027c11080ff0445027e074802b00de029c840815b08d2090424a86ff05a207742b685f3013e0b5c16e82e104c2121414a86f31cce36446b08d851b06066c6c940e9805601bc0538241092a07742b685f3013e0b7417581cd0565029e06184690482029c24a802b00de1bfc16881dd0ada09442f9809f05ba16fc1758c0b025203a415940c38126090424a802b00de1bfc23480a705a2077412885f3013e0b7417585d308d215b437f83870abe030c840801b001a056c07a832d1cce1024acc813d1c760a5c15940c38ba6302c0cf816c8127090424a82e7005601bc37f8469014e1e2c04982d103ba15b4128853b0be6027c17182dd05d63dc40ac94af0a3205cc2e9855f033e04542d18103018505ce60585bf02520acc1108173007e) (ReplayFast.packedGroup 6 0x188c31385f1003242e408680bd85d60f3c05e80dc821b198c31186270be2006485c89a70bda1d0439d86670cca040408681110a19031e0638de8822300ec4d382631eee354c66b95a2821b269c080803b1b4a567c7bb850d049603dc1a841018076030c039800502d2567c186800706523ee200cc6630be2189c31181010fca0c1c8f98309021a18841b6809502b618943a0873b0cce449c00c88df038500663f2836d012a47cc00c8795039e02345024019801a006c3f2836d003203540f8401988d216fc17580eb00321e742e1822f0659043631386210c461f941b6809502b600342df83f705d6073c3ce85d104061d0439d86670cca01840e18559044a398c0fb41098b7e05e463c8b5903022eba080c4d9060e1f9207fc4690b02075c0c2854b0a61010e22e804281870c6c18880c281f703ec18e830f20c503ee79983111e59011e023831d05623c8a07ac0f51d9e0c3c76c40f5863a0c5c76240c180a6030407d82b1057e03d477140fb80a603043e88e7701eb0c743ba40c1857a0b2c06040e986ca080a060d05701823ca415c85f10eea0c4481d90b902b2101c00f875a81830c7482140b7818202dc04a40e383460fba010c02114890166090809f0142016206dcc27000e2d2a03ec163043101e6121827c80ef3844705831d1c29010602086a080ab01dc02a8a1f0bce001c03e807881a70c845b840cf8b1a3dba04fc0211519016e5f0803317b501660108a5480671c440e3402181a60164019802100b616fc11391a10c76028451280a514710086019805901a6027c1c080cf01b6286c515802124b6287206dc0d30066027c0678187069a01641c080d32682290c3588a6905d61d1c2b294db0d7a216442d8707231a47a4a9181ad0d2a0584a948a3c819f16fc51a83a914960294510409f81a6027c0108a35013e034c0108a3901a6027c010803303e6286a04fc09f0066034c5268a4b03e6287204fc03301a60284512952b14e900ce02c80d30a5e036c0108033013e033c31d8a7515164e541d18a69246e171a067c0d300b214bc06d8033013e00842d582eb070211145298a7921864c740e583a30f9e158c2e381e9152605848a980ce813f00842df805b0c76088c545939514d2073c22381970e5a13ec3b786d48067034c06d80210eee1d843a3835314d200cc02d81f1013d00ce06980db0a5e00cc01085cb0c7500ce3bb803281b714bc3bb80331471016607180db01a616fc3bb80f501d200841d48811143607241fc805881eb038c06d80d303aa491c4878a3481d305c451740e381a628dc31f87950219036e299805b01a716fc1908a3e819f034c0678b8281873f846d08004817b030c05e8379000903563ca852d0f320002069c0cf01a6290a01ec03d008a06f2066d1b307b60b32065c7570da6468205fc46904fd02d6aea823880a315b402840af876602ba051c211046d00ae11a802a812b0b04147408184c20fea03bc11d00aa001c03b405586d61122017c055049e00bc0918e1880b302fc51c4055823e028a017c02f13f6093a029c76d03e2013e3c780338f3200e2017c9fb0ae100ae31e834a803f1cb406a400580661f94002802b003e02d40a18f56803f0154017802b000a00cc2df87e5003e12f46fc804f06ce3d5c1fa8547151d013e405804f071100be019802b005e1f92027c33f0ed500be0db8f56805700cc01584c91c7a00147f787e5003e269c02780531afa00bc81481e500aa07c408c85c10eaa0d9c1b9805880ab00cc1e78f56805f00bc0658384805f0a0c22984791fca186c017841507ce20d43da80551de208747ab4053897a37e41fa814c809f0254019802b099238f44d38131050600147f787e5003e02d402784bd1bf2202c02980811fca0ff428b876f0461020622c812d053a2962029c80b005204c422986a904860dd42338fe50c3610541f38149106a12243da80812afe014c4c98ef0812b00143f28095016b10fcb088b0f125602ec8ec83ad090640a204ac005006609046fc402b8066007c3f28005012a00ac05a8dd1134e37e434286f3098a1adca5882e4816b007c3f28005012a00cc25e8df9016a202c354834306ea090a05ac01f0fca001404a8033097a37e440584630ed6020a015c01f0fca001404a802b006637e40a583cf000a1dbc0f8409588d202540a38455016a07941c290290197008c09f40b581c611c4232847305d240a40ab833d0b45025621f9611161e24ac23683ac805700140158d7d02760e92015c9a7000a00ac1fa8e1a805712f48148d7d08e610f2002c0b5009e0b5407d89a71afa1f940198fef012a3fa4002826104d60a0c7d7942d1c79001616a80fb134e3fbc0158feb0c2a1f940028faf00563fac06588750f5a121c40483cd05de3bc41e08f570a723f8a002c02b1fd619e406588750f5a1fc42438809054a0bbc00283490455032e0158feb05d6435c06d8761023a0e1c178835d2b4e200a04ac02b1fd619e430a828501963fb404a8faf04e618e424940958c9a00ac7f58095023a03344af8ef0819b04dc14e9408812b19340158feb05d616fc23480cd0cae103c06d8875090e0f3477880b72812019404a81ed1cc6044414e84350372062419d927081b700ac7f5867905d616fc34c8453108a3bc44b180f4819b19e4435886d090e20fc1e686991de2114c42240cb850a))) (q (q (ReplayFast.packedGroup 6 0x174c00a86f50dd2549c32d800f029a355c2068254802b004c3f99585001a00a40239587000200642df801505320c240e783650bf21e74338804383161c0200ac5d30e761d0401480132b0a0034b06800b0fe6011c16d806f2b0e000400c85bf033e04543ce8771039e23c418585590c8217fc3388423029a07e400a40278e7a004c3f995850096449c017811d004e011c16d82cf2b0e000403785bf00a23c0c7b98e891f363e547cf80b1008501460288f111c6e3e2400e8283034e001c5584051863a39cc77e8f0d1e0e02c433c845d01b21eec3df911f0f5a1ef2017c0132b0a012c3f98029008e0b6c03782cf2b0e000400c84690b7e089c017873d0f0e1e2c893838701d21ea42078051011a0d1c17f821b291a02740bc812106b22892028c5d71ee63a247cd8f951f3e29a433c87110d3500be2df8001044e004cac2804b0fe6011c16d806f059e561c39e802f0dea549c3c88055070e01dc7148e351c5e0d743d9402f80261fccac2873b0e820034014804705b601bcac38001003216fc3ce8771039e0a64478830b0bf219c401785d3033e0a2421683ef00421204246898a805f003418585ff11e2583400595870b7e078400a802f01be13442c980a900b100be27a85cf0b46127c1914015890210c42a6840326c9004e014804705b601bc1679587000216fc146823d00a219bc00a873d0e821cec335879d0ee21da40e78013005e08849d081772252014c16284af1e123e5c18e8fa480a716fc335879d0ee219bc0a9814b077602d408292ff09dd00be0e78052802723c4335828d2b0e16fc2e9819f051215641a2801324324b3c04481fb005e13dc99584f8802719acac384690b7e4e848948063094201fc18084af002613bc226826480c716fc240806302a609b44c5802080c7089c362814c805f067c23481590eb605ec1f180a30c1615bc01084df038a405c0174053832e547a00ac02923e60cbc0288047047a0b6cac3800108d216fc3a0873b0cc219ac3ce87710ed2073c8e88541060a453c00a801b00a610342ac832d17860ee41108d8a80a716fc2e785a30ab212a424d814d00e60edc0fb4051808e08f4146802905b60b3cac38001003211a402986e90c7a1e043c1873d0e821e1c337838706de018c04091f3015a0c0c4ce8361094a1274064816b032a1d6c028832b0b7e08840a5812114d2287c31d8a6508c20632056d1f30ba211a410d8309002a056c981408186ba19bc3bb828d08d216fc19282ff05fa27e41a280b5032e1a94056875b044219cc0288179003a3c141548efc80c7174423485bf0102018c17f89f9016a03fc0cb821b1b9208840a9811680c7056c2aa854b08d20c24031832d089a2672031c55508d201cc031816b017a51044ce40bd8b7e0b141118f831f42262c7cb83c114c902060eb91f30ab2398c9518073829a00bc31d80a114c9014e01480e9018500d60678053006900a60008029009656141488387008e0b3c2df866f0cd61e7410c805782c20e5c00385bf175e31c421484f280a7125c484860702f500d6ac0956b04ae05da018c0070b7e0f7a014c04705b601bc167805700f21d843b6807309ca35dc0588029000e148401a943d0ff61ffc24387b1224200c4029403585b601cc03784e5059e35dc0588679006a0304040866f225100d601a80bc818301bc27282cf1aee19e416d807301621fccac28027010202f630b845d224502068508f3f062e41fa03fc4690b7e19bc3529553121213ba014c001036a011c02b80790eda00a400085bf0f0e1484069807f16662ddca1081be80ff074403f8bdb218a43c491a407fa72a1b7a02bc04706ba1cf4014c2db00de0b3cac3807309ca35dc05886792b4a1fec3ff8801090e447c3d891210f5a00c40298e211e8a3cbc014812b0f7a036479f845308b610947a0405380de13941678d770cf20b6c03980b12b0e03ec02b83111c3e0a0c014812b00a5015e220802902560364229845b08ba117c2128f4a80630b3c6bb82db00e602c403784e52b0e1edc018808101f60c741878e5b211e0a0c09581a70fe601fc14680572035020616d8073006201bc27282cf1aee19e405895870102110483690a102560364229845b084a117a040c0310162561c18b905920fe395c3f9812b04c2014e06b800705d9011e000801903e2101c12483e500a61dbc0058047056a139403982cb01f61072000c01905d61e5403c800101020db405e840707ca011e02987750182011a05ec79500f20db406a40bb8a0e07aa040c73d00020f3c1758019017a101c1f284e500e60b2c07d8f7e80e703d420f40018f2a1bbc000402380e6031a00cc6270c42188c00c808105d61e541e5807901aa0db43f28401294a07946be80bb09a603bc01181768103006431286230c42189c2f885ed0b7e1d0439d86670cc6199406e816116be001c14481270252020406d8c2308522e72094c6270c46198c5af82890b7e04342f685f10c4e188c31280190cce198c06e81270b7e0f5433b83b10f3a50ac9f88db8824f01e4a5793f102ee36e412d8676824701e408fc787007104361108004810304341b2836d032e0d1404a88af0101037606e81150071046e254840c822b1e1c1a3838681bb03dc08840c38f0e01e2002c0dd01863d9c18680730009043608694ae822316fc1108112821b0db489c80948033) (ReplayFast.packedGroup 6 0x2a008c29103e2000400880f70522002c003878b014d002e5ac80a1166216fc2798015001611a4051400b802a004c148819303e201bc5ac84690b7e005c00c879d0016006c41391d32ada551c00e8b8501222dea00ecb612a7a2d5200dc3c316aa0e645b140198ba60a4403c85bf0e9e1e2c39483b312461e142718135095a01f200bc013002e2d6200ac01516b5005e1a48b54802b0a4436690c510b246345b0803316c5004e000801f052201e4396918908d201c40c981d706e2004c24795710eae019417e83af23ee13ec2bc81f100de043c00a83410132057a00ac065271e0a3a009c757075e1cb42bc81db0326174c27f84e302da025c0128519053d004602f801e801f0074003854316b500367c5841b1e05002e0108007013d00262df810c80030024000801908d21cf43a0873b00161ba437786690cb61e441c381f1035200343f2802325ce06140088035008a0252006c00100161e441c3865b0cd219ac37786e90e761d0439e8009003211a41b683651aae0254006800f2272044401390cf02724a8a007c791070e0db404a836508d2003c2e992a30ab2244405b806703860564022816a801f1e440f8800f01c203ac009853700ae070a009c469002e47040ac825c801f16fc111802f038a00f4030400d83e211a42df855102b600340c98197032a568c072825d0566088c0788266801b056c23491390222009c0ce825c80171d0439e80090002003c006800b0ede1dc43b48013039e0db400a801b00550056009836f06da073c0ad8029002a00ae05d8a04802b154400a81b3130900a612c81108027056c0148541032e0962005c00f001a056c005866f0e821cf4004800100320e1c0f88083017e0db41b780130aa2152c2348095005600e412e808b00d20a4a01cc5bf044600e2015c5bf01d627ac11182c5069d004e1b6815b08d2064c0cf819d012a4ccc12e80e52bdd0036007800b0cde198439d87410e7a0024000801908d216fc009838703e23754041879d06da0d94074802b2546398c2ac850323e6086c89e800d271e0252015c38701d2020c3378469007600ac2c580430b02075c10d87b88087162c01d8047070e0db4041809507d644e42de8042808f01ac2ac40438b7e0a4c0db809b00730b1427c834e80570dbc330802b23e65744076855880570db423485810d4a14c445780948027003c005873b0e821cf4004800100321dbc3b887690f0e004c0e78039007605648e882590056565c05c80c5051d00ae0d5866f0cc211a402194a9005609742d1868f0129010e2df8223005e023cada8559081a0ed40994039839e06ac33786610b7e174c2ac803902b252bc8e882590bfe01c436c8043012e083c103817d151e0a4a021c043081a44f40fd808e808707642cf840b0c0a011404c804d2a4207140fc94928073073c0d585d30ab219bc330846900724ba40e18933081a0264021815d03b205aa021c5bf0b464cac24d826d062500e629085d3039e06ac33786610072060c88681d9056d00e601382890ba606ac234828f01ce42fc0758039010a04e40a382930f722afc38b838f0666049402e9595091500e62e9855908d2234c01c820707b603340a8832f04ca275c1494039840a019c08d40278b7e089c08940138cde16fc08c836d06ca004c86792a3004e00e40e18227027203ca01cc1e301e5009e08c85d3004d004e08c836f06da00ec0ac803904b2164c2e78209005e07bcb03814707da37c40098e02807716fc248811080730464013c36f06da009a007c00b0e761d0439e80090002006401c811f004600ec3f2866f0cc211a42df838703e21e7404180bf001e1cbc10c86a5000a08840db82930f72086c48440398e7a00243f2800b0cc21d0400080190b7e00e400d858f0ee24b9c1c381f10f3a004410c40398e7a00243f280010b7e00140d98220805f16fc1118d951b020c6c6c4402b87760e546d38def063637ea005c00b024500a63f2854101a2065c0884027802a0252005c00b0071006e0cc81931285005645783eb00924fc2009c31b0586374a005c73b0e7a0024000800b25ea477c1c784d902c20422005c78700021cec3a0873d001200643c1800b022a1ea40ed81f10c7a003c16980ab0106004c25c821908d216fc147801504ba03940d784e109190056234801b0606434c0c2800d0d5d004e0ed82d304321744147801302b2056c2168312802711a42df825d01ca06bc37588450625003e008836d0e5d00360859107133a0a3c09c80ae80171e0c00c8787010600040f8873b0e821cf400485d100161604015828f042e003c0d0400b8f521d3c2df87330016088c0898005217247cc159899d01c6099a005c7a908d2002c1b691f3051e0034181899d04ba0fbc0ca800fa2720442006c3092172056c07e8110801718f423487e5134e4b9c0808f77005601d4159828f02ae077c12581e7226d002600085bf2b0e011c01480130fe65614006804b00121d040e181bd032e064c14c83090446073c1b2800b073e010c3ce400b8052004c00487412b0e561402581c3032e0a6402381cf000206f42df8193044605fc39e87f3224e0b6c03786f52a4e1e2caa0807301f205e403d86c90556176c42c918d16b24a4c02d865e801300bc0099585001a002c00487f3008e0b6c03782cf2b0e000400c84690b7e1d0439d80270442)) (q (ReplayFast.packedGroup 5 0x2c00a8221052207c40028003001e0984000806f05b60b3c0038009001a4eb4008831d1f323e6c3078e891ee619e4058879f287a3e5440084870f5a200c34c82f108a6116c2eb84271f2d003677f8f0d1e0a39cc77e800d1e0500467c48fa91ef63e7c7478fa3001b02c41e0913b2879002600280070012000c16782db00020034009831d1d123e647b980b100221ddc3c184371f39004e00280070012000c16782db00023c2c7398efd016200443bb8783086e3c3a008c365002a0eea006c005000e00241b28003059e0b6c00a80011f4e3dec74780b107761ddc3c184371f55002600680091e220c3c7c9400986220c7478040058006002c0598003000a0e2c003c00f002a01b2002c0030522001c148807900060a440f8800f047e012c00581772ad60024002800e80130054000856d06f5001e0f882ce800b15b405f837c8007000c00b800f002a002c000829d007e01b4004800523a226cc3874003852201e4001836d02cd000e0088017001e0054001806d0735000e037800f002a000c786831f00da3ea2001c29100f20d74009800f04c2005400380190c3219e400140139dfe0c647bf400780361864148807906ca0d740078261002a002c33c801d1e0a09343fd8801090e1fac3d68803005a1a5c17785b3000e02841e08013106e2aba00ec00f04c200dca0890b68037003c00a801980da006a008c01700de003c1308015001600047aa8f611df63d8c306816700220d741b680931ea619e412687fb1002121c43787ad10061a6417882ef000e004c2658f5f0dda44447b240138b7e0abc2bf400f852201e40078013002e005400580010b7e088400c9573059e1fcc1b1852904e21cfc39c94510b12163c2c884ff0d6652b419c833506f9003e00b806f002a002c14880010b7e01e41ae822102ee0accab982db059e1fcc0074013802e0054005829100020074008800980de044400491390025007603c87f3059e0b6c03785bf06ba088400e8177003e3e6c7448f730f663e5200fc9b3011900761ae87f3059e0b6c0379127001f16fc110800f1dfa39cc78687b31e0d0066109838d00320e4200dcf7b063e3bf200cc0a1014a2b6a00bc29103e10056198800b052211a400085bf0d2201e40f881db00de005c00c819f0e5a46841d78757231213ec17e81d7044e00540a08103020e0a3c37b816b047a506a00cc28916b2063c0e981b0802f01e414485bf16e22e3c55e8b910d622e24043856d09fe174c23485bf033e1cb406591a1075e1d5c8c482fd03ae089c0b6810b020601943dc8141053a01040b5401582720384073832a80270db41474011852201e2005c0110062) (ReplayFast.packedGroup 0 0x4f0b7e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27227 : (runProg 6 (evenMask 217) (s27227,get4 s27227 0) p27227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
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
  have Z5890 := (m.poolC false [15] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h26 h30 h56 h64 h78 h87 h88 h92 h94 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u90 := (R u26 Z1307 26)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27227 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3525,Z7465,(R u1 Z3 1)⟩,⟨Z758,Z4676,Z758,Z758⟩,⟨(R u43 Z1789 43),Z5306,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2516 113),Z6644,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z164,Z3825,(R Z7691 u92 92),Z164⟩,⟨Z1005,Z4857,Z1005,Z1005⟩,⟨Z1992,(R (R Z5551 u23 23) u87 87),Z1992,Z1992⟩,⟨(R u113 Z2712 113),Z6915,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4146 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1296,Z4993,Z1296,Z1296⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5778,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),(R Z7177 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z516 43),(R (R (R Z4408 u23 23) u56 56) u87 87),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u94 Z1549 94),(R (R Z5168 u56 56) u78 78),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u45 Z2307 45),(R Z6236 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u128 Z3242 128),(R (R Z7336 u16 16) u88 88),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,(R Z7529 u92 92),(R u65 Z31 65)⟩,⟨(R Z826 u78 78),Z4739,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1866,(R Z5369 u56 56),Z1866,Z1866⟩,⟨(R u113 Z2549 113),(R Z6754 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z187,Z3885,(R Z7752 u92 92),Z187⟩,⟨(R Z1063 u23 23),Z4888,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2028,(R (R (R Z5573 u23 23) u56 56) u87 87),Z2028,Z2028⟩,⟨Z2768,Z6943,Z2768,Z2768⟩⟩,⟨⟨Z356,(R Z4188 u78 78),Z356,Z356⟩,⟨(R (R u26 Z1330 26) u30 30),Z5045,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨Z2204,Z5830,Z2204,Z2204⟩,⟨(R u43 Z3011 43),(R Z7205 u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u107 Z558 107),Z4494,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1588,Z5203,Z1588,Z1588⟩,⟨(R u109 Z2327 109),Z6308,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3320,(R Z7371 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R Z7592 u92 92),(R u65 Z64 65)⟩,⟨(R Z930 u90 90),(R (R Z4764 u56 56) u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u45 Z1905 45),(R (R Z5423 u23 23) u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2604 113),Z6787,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4031,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1101,(R Z4919 u78 78),Z1101,Z1101⟩,⟨Z2054,Z5670,Z2054,Z2054⟩,⟨Z2801,(R Z6978 u88 88),Z2801,Z2801⟩⟩,⟨⟨Z388,Z4280,Z388,Z388⟩,⟨(R Z1409 u92 92),(R Z5076 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2228 107),(R Z5864 u56 56),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7251 u92 92),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R Z614 u92 92),Z4558,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1630,Z5247,Z1630,Z1630⟩,⟨(R u109 Z2363 109),(R Z6410 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3388,Z7415,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R Z7639 u88 88),(R u65 Z118 65)⟩,⟨Z989,Z4812,Z989,Z989⟩,⟨Z1965,(R (R Z5531 u23 23) u87 87),Z1965,Z1965⟩,⟨(R u124 Z2663 124),(R Z6846 u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z276,Z4102,Z276,Z276⟩,⟨(R u94 Z1141 94),Z4945,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2086,Z5745,Z2086,Z2086⟩,⟨(R Z2839 u87 87),Z7029,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z459,(R (R Z4378 u23 23) u87 87),Z459,Z459⟩,⟨(R Z1490 u30 30),(R (R (R Z5113 u23 23) u78 78) u87 87),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2246 43),(R Z6040 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3158,(R Z7302 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R Z665 u78 78),(R Z4608 u56 56),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1743,Z5276,Z1743,Z1743⟩,⟨(R u128 Z2481 128),(R Z6480 u88 88),(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3464,(R Z7434 u92 92),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3551,Z7477,(R u65 Z19 65)⟩,⟨Z773,(R Z4696 u56 56),Z773,Z773⟩,⟨(R u107 Z1827 107),(R (R Z5313 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),Z6713,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z172,Z3861,Z7710,Z172⟩,⟨Z1009,(R Z4864 u56 56),Z1009,Z1009⟩,⟨Z1996,(R (R Z5557 u23 23) u87 87),Z1996,Z1996⟩,⟨(R u113 Z2719 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z333,(R Z4154 u78 78),Z333,Z333⟩,⟨(R Z1304 u90 90),Z5007,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2175,(R Z5792 u56 56),Z2175,Z2175⟩,⟨Z2952,(R Z7182 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4418 u23 23) u87 87),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u94 (R Z1569 u78 78) 94),(R Z5178 u78 78),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u109 Z2313 109),(R (R Z6256 u16 16) u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3292 128),(R (R Z7341 u16 16) u88 88),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R Z7567 u88 88),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4747 u56 56),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1877,(R Z5378 u56 56),Z1877,Z1877⟩,⟨(R u113 Z2553 113),(R Z6766 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z192,Z3926,(R Z7759 u92 92),Z192⟩,⟨(R Z1068 u23 23),(R Z4899 u56 56),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2035,(R (R Z5579 u23 23) u87 87),Z2035,Z2035⟩,⟨Z2774,Z6960,Z2774,Z2774⟩⟩,⟨⟨Z363,Z4216,Z363,Z363⟩,⟨Z1362,(R Z5052 u56 56),Z1362,Z1362⟩,⟨(R u43 Z2212 43),Z5837,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7223,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4510,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1601,(R Z5218 u56 56),Z1601,Z1601⟩,⟨(R u45 Z2332 45),Z6322,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3326,(R Z7393 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,Z7606,(R u65 Z68 65)⟩,⟨(R Z934 u90 90),(R (R Z4770 u23 23) u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 Z1925 109),(R (R Z5430 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2617 113),Z6800,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,(R Z4050 u78 78),Z244,Z244⟩,⟨Z1108,Z4925,Z1108,Z1108⟩,⟨Z2062,Z5692,Z2062,Z2062⟩,⟨Z2815,Z6986,Z2815,Z2815⟩⟩,⟨⟨Z397,Z4295,Z397,Z397⟩,⟨(R u26 Z1414 26),(R Z5082 u78 78),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2233 107),(R Z5890 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3113 45),Z7272,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z618,Z4572,Z618,Z618⟩,⟨(R u94 Z1654 94),Z5251,(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6430,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3433,Z7419,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R (R Z7647 u88 88) u92 92),(R u65 Z128 65)⟩,⟨Z993,(R (R Z4820 u23 23) u87 87),Z993,Z993⟩,⟨Z1976,(R (R Z5537 u23 23) u87 87),Z1976,Z1976⟩,⟨(R u124 Z2671 124),Z6870,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z286,(R Z4108 u56 56),Z286,Z286⟩,⟨Z1215,(R (R Z4952 u23 23) u87 87),Z1215,Z1215⟩,⟨Z2091,Z5753,Z2091,Z2091⟩,⟨(R u128 Z2871 128),(R Z7055 u16 16),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4383 u23 23) u87 87),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u94 Z1495 94),(R Z5136 u78 78),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u107 Z2269 107),(R Z6056 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u128 (R u94 Z3188 94) 128),(R Z7307 u16 16),(R u128 (R u94 Z3188 94) 128),(R u128 (R u94 Z3188 94) 128)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4620,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1755,(R Z5281 u56 56),Z1755,Z1755⟩,⟨(R u49 Z2495 49),(R Z6496 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3489,Z7439,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,(R (R Z7502 u88 88) u92 92),(R u65 Z23 65)⟩,⟨Z808,Z4708,Z808,Z808⟩,⟨Z1848,(R (R (R Z5336 u23 23) u56 56) u87 87),Z1848,Z1848⟩,⟨(R u49 Z2525 49),(R Z6721 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z176,Z3874,Z7718,Z176⟩,⟨Z1031,(R Z4872 u56 56),Z1031,Z1031⟩,⟨Z2017,(R (R (R Z5562 u23 23) u56 56) u87 87),Z2017,Z2017⟩,⟨Z2731,Z6933,Z2731,Z2731⟩⟩,⟨⟨(R Z347 u87 87),(R Z4168 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u26 Z1311 26),Z5016,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2180,(R Z5803 u56 56),Z2180,Z2180⟩,⟨(R u26 Z2965 26),(R Z7186 u16 16),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u107 Z542 107),Z4474,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1573,(R Z5186 u78 78),Z1573,Z1573⟩,⟨(R u109 Z2317 109),(R Z6272 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R u124 Z3301 124) 128),(R Z7349 u16 16),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R Z7574 u88 88),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4752 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1885,Z5407,Z1885,Z1885⟩,⟨(R u113 Z2557 113),(R Z6773 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3984,Z7835,(R u1 Z200 1)⟩,⟨(R Z1090 u87 87),(R Z4905 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2044,(R (R Z5586 u23 23) u87 87),Z2044,Z2044⟩,⟨Z2779,Z6966,Z2779,Z2779⟩⟩,⟨⟨Z372,(R Z4240 u56 56),Z372,Z372⟩,⟨Z1385,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1385,Z1385⟩,⟨(R u43 Z2218 43),Z5846,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3041 107),(R Z7234 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z591 u16 16),Z4524,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1611,(R (R Z5226 u23 23) u87 87),Z1611,Z1611⟩,⟨(R u45 Z2336 45),Z6336,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3353,(R Z7401 u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z87,Z3733,Z7613,Z87⟩,⟨(R Z959 u23 23),(R Z4780 u56 56),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1939,(R (R Z5522 u23 23) u87 87),Z1939,Z1939⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6822 u88 88),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z262,(R (R Z4068 u23 23) u87 87),Z262,Z262⟩,⟨Z1127,Z4932,Z1127,Z1127⟩,⟨Z2076,Z5701,Z2076,Z2076⟩,⟨Z2821,(R Z6994 u92 92),Z2821,Z2821⟩⟩,⟨⟨(R Z404 u88 88),Z4310,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1419,(R Z5087 u78 78),Z1419,Z1419⟩,⟨(R u107 Z2237 107),Z5980,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3137 109),(R Z7293 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u45 Z628 45),Z4586,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1678,Z5257,Z1678,Z1678⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6442,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3452,(R (R Z7424 u88 88) u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z146,Z3799,(R Z7669 u88 88),Z146⟩,⟨Z997,(R (R Z4825 u23 23) u87 87),Z997,Z997⟩,⟨Z1984,(R (R Z5542 u23 23) u87 87),Z1984,Z1984⟩,⟨Z2677,Z6895,Z2677,Z2677⟩⟩,⟨⟨(R Z295 u78 78),Z4120,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R Z4970 u23 23) u87 87),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2097,(R Z5757 u56 56),Z2097,Z2097⟩,⟨Z2878,Z7071,Z2878,Z2878⟩⟩,⟨⟨Z500,(R (R Z4396 u23 23) u87 87),Z500,Z500⟩,⟨(R u94 Z1499 94),(R Z5152 u78 78),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6084,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u128 (R u94 Z3200 94) 128),(R (R Z7320 u16 16) u88 88),(R u128 (R u94 Z3200 94) 128),(R u128 (R u94 Z3200 94) 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4630,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1771,Z5290,Z1771,Z1771⟩,⟨(R u113 Z2508 113),(R Z6548 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3498,(R Z7445 u92 92),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,Z7517,(R u65 Z27 65)⟩,⟨Z812,Z4732,Z812,Z812⟩,⟨Z1856,Z5354,Z1856,Z1856⟩,⟨(R u49 Z2529 49),(R Z6736 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z181,Z3879,Z7725,Z181⟩,⟨(R Z1039 u92 92),(R Z4879 u56 56),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2022,(R (R (R Z5568 u23 23) u56 56) u87 87),Z2022,Z2022⟩,⟨(R Z2757 u56 56),Z6938,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4176 u56 56) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u26 Z1321 26),(R Z5032 u56 56),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2200,(R Z5813 u56 56),Z2200,Z2200⟩,⟨(R u124 Z2986 124),(R Z7192 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u107 Z551 107),Z4482,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1579,(R (R Z5194 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u109 Z2322 109),Z6298,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 (R u124 Z3308 124) 128),(R (R Z7357 u16 16) u92 92),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,Z7583,(R u1 Z44 1)⟩,⟨(R u26 Z894 26),(R Z4758 u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1889,(R Z5414 u56 56),Z1889,Z1889⟩,⟨(R u49 Z2579 49),Z6779,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4006,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1095,(R Z4912 u78 78),Z1095,Z1095⟩,⟨Z2049,Z5656,Z2049,Z2049⟩,⟨Z2784,(R (R Z6972 u88 88) u92 92),Z2784,Z2784⟩⟩,⟨⟨Z381,(R (R Z4260 u23 23) u87 87),Z381,Z381⟩,⟨Z1403,(R (R Z5069 u56 56) u78 78),Z1403,Z1403⟩,⟨(R u43 Z2224 43),Z5856,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7244,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z606,Z4548,Z606,Z606⟩,⟨Z1621,(R (R Z5230 u23 23) u87 87),Z1621,Z1621⟩,⟨(R u109 Z2356 109),(R Z6356 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3373,Z7409,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R (R Z7633 u88 88) u92 92),(R u1 Z100 1)⟩,⟨(R Z984 u87 87),Z4791,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1956,(R (R Z5526 u23 23) u87 87),Z1956,Z1956⟩,⟨(R (R Z2654 u56 56) u60 60),Z6833,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z270,Z4082,Z270,Z270⟩,⟨Z1131,Z4940,Z1131,Z1131⟩,⟨Z2081,Z5724,Z2081,Z2081⟩,⟨(R Z2835 u87 87),(R Z6999 u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4373 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1427 26),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2241 107),Z6006,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3147 109),(R (R Z7297 u16 16) u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4598,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5268,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2457 u16 16),(R Z6466 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3458,(R Z7429 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z159,Z3813,(R Z7680 u88 88),Z159⟩,⟨Z1001,Z4847,Z1001,Z1001⟩,⟨Z1988,(R (R Z5546 u23 23) u87 87),Z1988,Z1988⟩,⟨(R u49 Z2688 49),(R Z6905 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z300,(R (R (R Z4134 u23 23) u78 78) u87 87),Z300,Z300⟩,⟨(R u26 Z1255 26),(R (R Z4977 u23 23) u87 87),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2101,Z5769,Z2101,Z2101⟩,⟨Z2916,Z7126,Z2916,Z2916⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4404 u23 23) u87 87),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1506,(R (R Z5161 u56 56) u78 78),Z1506,Z1506⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6148,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R Z3232 u64 64),(R Z7328 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z752,Z4646,Z752,Z752⟩,⟨Z1780,(R Z5299 u56 56),Z1780,Z1780⟩,⟨(R u113 Z2512 113),Z6612,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3519,(R Z7450 u92 92),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,Z7466,(R u1 Z4 1)⟩,⟨Z761,(R Z4680 u56 56),Z761,Z761⟩,⟨(R u107 Z1815 107),(R Z5308 u56 56),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2517 113),Z6660,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z165,Z3830,(R Z7692 u92 92),Z165⟩,⟨Z1006,Z4858,Z1006,Z1006⟩,⟨Z1993,(R (R Z5553 u23 23) u87 87),Z1993,Z1993⟩,⟨(R u113 Z2713 113),(R Z6917 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z328,(R Z4148 u78 78),Z328,Z328⟩,⟨Z1299,Z4997,Z1299,Z1299⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5779 u56 56),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),(R (R Z7178 u16 16) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4413 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u94 Z1554 94),(R Z5170 u78 78),(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u45 Z2310 45),(R Z6244 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3246 128),(R (R Z7337 u16 16) u88 88),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,Z7549,(R u65 Z32 65)⟩,⟨(R Z827 u78 78),Z4740,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1869,Z5373,Z1869,Z1869⟩,⟨(R u113 Z2550 113),Z6758,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z189,Z3886,(R Z7754 u92 92),Z189⟩,⟨(R Z1064 u23 23),(R Z4894 u56 56),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2029,(R (R Z5575 u23 23) u87 87),Z2029,Z2029⟩,⟨Z2770,Z6944,Z2770,Z2770⟩⟩,⟨⟨Z357,(R (R Z4200 u23 23) u87 87),Z357,Z357⟩,⟨(R (R u26 Z1332 26) u30 30),Z5046,(R (R u26 Z1332 26) u30 30),(R (R u26 Z1332 26) u30 30)⟩,⟨Z2205,Z5831,Z2205,Z2205⟩,⟨(R u43 Z3016 43),(R Z7215 u88 88),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z559,Z4496,Z559,Z559⟩,⟨Z1591,Z5206,Z1591,Z1591⟩,⟨(R u109 Z2328 109),(R Z6310 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3321,(R Z7375 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,(R Z7593 u92 92),(R u65 Z65 65)⟩,⟨(R Z931 u90 90),(R Z4766 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1913,(R (R Z5426 u23 23) u87 87),Z1913,Z1913⟩,⟨(R u113 Z2605 113),Z6788,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4032,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1102,(R Z4920 u78 78),Z1102,Z1102⟩,⟨Z2056,Z5671,Z2056,Z2056⟩,⟨Z2804,(R Z6980 u88 88),Z2804,Z2804⟩⟩,⟨⟨Z390,Z4284,Z390,Z390⟩,⟨(R Z1410 u92 92),(R Z5078 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2229 107),(R Z5865 u56 56),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7253 u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R Z615 u92 92),Z4560,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5248,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2381 u78 78),Z6422,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3397,Z7416,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R Z7641 u88 88),(R u65 Z125 65)⟩,⟨Z990,(R (R Z4814 u23 23) u87 87),Z990,Z990⟩,⟨Z1972,(R (R Z5532 u23 23) u87 87),Z1972,Z1972⟩,⟨(R u124 Z2665 124),Z6857,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z277,Z4104,Z277,Z277⟩,⟨(R Z1144 u88 88),Z4947,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2087,Z5746,Z2087,Z2087⟩,⟨Z2867,Z7032,Z2867,Z2867⟩⟩,⟨⟨Z466,(R (R Z4380 u23 23) u87 87),Z466,Z466⟩,⟨Z1492,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1492,Z1492⟩,⟨(R u43 Z2247 43),Z6044,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3163,(R Z7303 u16 16),Z3163,Z3163⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4614,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1745,Z5277,Z1745,Z1745⟩,⟨Z2483,(R Z6484 u88 88),Z2483,Z2483⟩,⟨Z3465,Z7436,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,Z7480,(R u65 Z20 65)⟩,⟨Z774,Z4702,Z774,Z774⟩,⟨(R u107 Z1828 107),(R (R Z5328 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,Z6714,Z2522,Z2522⟩⟩,⟨⟨Z173,Z3866,Z7713,Z173⟩,⟨Z1018,Z4866,Z1018,Z1018⟩,⟨Z2006,(R (R Z5558 u23 23) u87 87),Z2006,Z2006⟩,⟨(R u113 Z2720 113),(R Z6926 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z335,(R Z4156 u78 78),Z335,Z335⟩,⟨(R Z1305 u90 90),Z5011,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2176,(R Z5798 u56 56),Z2176,Z2176⟩,⟨(R u26 Z2953 26),(R Z7183 u16 16),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4420 u23 23) u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u94 (R (R Z1570 u78 78) u90 90) 94),(R Z5182 u78 78),(R u94 (R (R Z1570 u78 78) u90 90) 94),(R u94 (R (R Z1570 u78 78) u90 90) 94)⟩,⟨(R u109 Z2314 109),(R Z6262 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R (R Z7343 u16 16) u92 92),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R (R Z7568 u88 88) u92 92),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4749,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1879,Z5380,Z1879,Z1879⟩,⟨(R u113 Z2554 113),(R (R Z6767 u16 16) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z193,Z3934,(R Z7760 u92 92),Z193⟩,⟨Z1076,(R Z4900 u56 56),Z1076,Z1076⟩,⟨Z2038,(R (R Z5580 u23 23) u87 87),Z2038,Z2038⟩,⟨Z2775,(R Z6961 u92 92),Z2775,Z2775⟩⟩,⟨⟨Z365,Z4220,Z365,Z365⟩,⟨Z1365,(R Z5053 u56 56),Z1365,Z1365⟩,⟨(R u43 Z2213 43),(R Z5839 u56 56),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7225,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4512,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1604,(R (R Z5223 u23 23) u87 87),Z1604,Z1604⟩,⟨(R u45 Z2333 45),Z6326,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3327,(R Z7395 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,Z7607,(R u65 Z69 65)⟩,⟨Z936,Z4772,Z936,Z936⟩,⟨(R u109 Z1930 109),Z5487,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2626,Z6801,Z2626,Z2626⟩⟩,⟨⟨Z247,(R Z4052 u78 78),Z247,Z247⟩,⟨Z1111,Z4928,Z1111,Z1111⟩,⟨Z2064,Z5693,Z2064,Z2064⟩,⟨Z2816,Z6987,Z2816,Z2816⟩⟩,⟨⟨(R Z400 u88 88),(R Z4300 u56 56),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1415 26),(R Z5083 u78 78),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2234 107),Z5956,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3115 45),Z7276,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4574 u56 56),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u128 (R u94 Z1655 94) 128),Z5252,(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6432,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3434,Z7420,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R (R Z7648 u88 88) u92 92),(R u65 Z130 65)⟩,⟨Z994,(R (R Z4821 u23 23) u87 87),Z994,Z994⟩,⟨Z1979,(R (R (R Z5538 u23 23) u56 56) u87 87),Z1979,Z1979⟩,⟨(R u124 Z2672 124),Z6872,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z289,Z4114,Z289,Z289⟩,⟨Z1218,(R (R Z4967 u23 23) u87 87),Z1218,Z1218⟩,⟨Z2093,Z5754,Z2093,Z2093⟩,⟨Z2872,(R (R Z7056 u16 16) u88 88),Z2872,Z2872⟩⟩,⟨⟨Z477,(R (R Z4384 u23 23) u87 87),Z477,Z477⟩,⟨(R u94 Z1496 94),(R Z5138 u78 78),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u107 Z2270 107),Z6076,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u94 Z3193 94),(R (R Z7308 u16 16) u88 88),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R Z696 u30 30),Z4624,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1756,Z5283,Z1756,Z1756⟩,⟨(R u49 Z2505 49),Z6526,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3491,Z7440,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,(R Z7506 u88 88),(R u65 Z24 65)⟩,⟨Z809,(R Z4716 u56 56),Z809,Z809⟩,⟨Z1849,(R (R Z5338 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u49 Z2526 49),Z6725,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z178,Z3875,Z7720,Z178⟩,⟨(R (R Z1036 u88 88) u92 92),Z4874,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2018,(R (R Z5564 u23 23) u87 87),Z2018,Z2018⟩,⟨Z2734,(R Z6934 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z348,(R Z4170 u78 78),Z348,Z348⟩,⟨(R u26 Z1315 26),(R Z5017 u56 56),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2195,(R Z5807 u56 56),Z2195,Z2195⟩,⟨(R u26 Z2966 26),Z7189,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R u107 Z545 107),Z4476,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1575,(R (R Z5188 u56 56) u78 78),Z1575,Z1575⟩,⟨(R u109 Z2319 109),(R Z6284 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7351 u16 16),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R Z7576 u88 88),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4754 u23 23) u78 78) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1886,Z5410,Z1886,Z1886⟩,⟨(R u113 Z2558 113),(R Z6774 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z3996 u23 23) u87 87),Z7846,(R u1 Z201 1)⟩,⟨(R Z1091 u87 87),(R (R (R Z4907 u23 23) u78 78) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2046,Z5653,Z2046,Z2046⟩,⟨Z2781,Z6967,Z2781,Z2781⟩⟩,⟨⟨(R Z375 u16 16),Z4246,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1397,(R Z5063 u78 78),Z1397,Z1397⟩,⟨(R u43 Z2221 43),(R Z5849 u56 56),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3042 107),(R Z7236 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z592,Z4532,Z592,Z592⟩,⟨Z1614,(R (R Z5227 u23 23) u87 87),Z1614,Z1614⟩,⟨(R u45 Z2337 45),Z6340,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3357,Z7403,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z7614,Z88⟩,⟨Z970,Z4782,Z970,Z970⟩,⟨Z1943,(R (R Z5523 u23 23) u87 87),Z1943,Z1943⟩,⟨(R Z2651 u56 56),(R Z6823 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z263,Z4074,Z263,Z263⟩,⟨Z1128,(R Z4933 u56 56),Z1128,Z1128⟩,⟨Z2077,Z5707,Z2077,Z2077⟩,⟨Z2827,(R Z6995 u92 92),Z2827,Z2827⟩⟩,⟨⟨(R Z405 u88 88),Z4312,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1421,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1421,Z1421⟩,⟨(R u107 Z2238 107),(R Z5984 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3139 109),(R Z7294 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u45 Z631 45),Z4588,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5258,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6444,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3454,(R Z7426 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z149,Z3800,(R Z7673 u88 88),Z149⟩,⟨Z998,Z4838,Z998,Z998⟩,⟨Z1985,(R (R Z5543 u23 23) u87 87),Z1985,Z1985⟩,⟨Z2681,(R Z6901 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R Z297 u78 78),(R Z4124 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1225 u23 23) u56 56),(R (R Z4973 u23 23) u87 87),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2098,Z5763,Z2098,Z2098⟩,⟨(R u128 Z2880 128),(R Z7072 u92 92),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4397 u23 23) u87 87),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u94 Z1500 94),(R (R Z5153 u56 56) u78 78),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u107 Z2275 107),Z6088,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u94 Z3202 94),(R (R Z7322 u16 16) u92 92),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R Z747 u16 16),Z4632,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1772,(R Z5294 u56 56),Z1772,Z1772⟩,⟨(R u113 Z2509 113),(R Z6552 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3500,(R Z7447 u92 92),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,Z7520,(R u65 Z28 65)⟩,⟨Z820,(R Z4733 u78 78),Z820,Z820⟩,⟨Z1858,Z5355,Z1858,Z1858⟩,⟨(R u49 Z2530 49),Z6742,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z184,Z3880,Z7728,Z184⟩,⟨(R (R Z1040 u88 88) u92 92),Z4881,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2023,(R (R Z5570 u23 23) u87 87),Z2023,Z2023⟩,⟨Z2759,Z6939,Z2759,Z2759⟩⟩,⟨⟨(R Z352 u87 87),(R Z4182 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u26 Z1322 26),Z5035,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2201,(R Z5819 u56 56),Z2201,Z2201⟩,⟨Z2989,Z7196,Z2989,Z2989⟩⟩,⟨⟨(R u107 Z554 107),Z4484,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1582,Z5196,Z1582,Z1582⟩,⟨(R u109 Z2323 109),Z6300,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R Z7358 u16 16) u92 92),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,Z7584,(R u1 Z45 1)⟩,⟨Z906,(R Z4759 u78 78),Z906,Z906⟩,⟨Z1890,Z5417,Z1890,Z1890⟩,⟨(R u49 Z2588 49),(R Z6781 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4008,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1096,(R Z4915 u78 78),Z1096,Z1096⟩,⟨Z2050,Z5661,Z2050,Z2050⟩,⟨Z2785,(R Z6974 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z383,Z4266,Z383,Z383⟩,⟨Z1404,(R Z5071 u78 78),Z1404,Z1404⟩,⟨(R u43 Z2225 43),(R Z5858 u56 56),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7246,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z609,Z4550,Z609,Z609⟩,⟨(R Z1622 u87 87),(R (R (R Z5231 u23 23) u56 56) u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2357 109),(R Z6364 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3375,(R Z7411 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R Z7636 u88 88),(R u65 Z115 65)⟩,⟨(R Z985 u87 87),(R Z4795 u56 56),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1959,(R (R Z5527 u23 23) u87 87),Z1959,Z1959⟩,⟨(R u124 Z2659 124),Z6837,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z271,Z4084,Z271,Z271⟩,⟨(R u94 Z1138 94),Z4942,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2082,Z5730,Z2082,Z2082⟩,⟨(R Z2836 u87 87),Z7010,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4374 u23 23) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1430,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1430,Z1430⟩,⟨Z2242,Z6008,Z2242,Z2242⟩,⟨(R u109 Z3150 109),(R Z7299 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z660 109),Z4600,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5271,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6468 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3460,(R Z7430 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z160,Z3816,(R Z7683 u88 88),Z160⟩,⟨Z1002,Z4848,Z1002,Z1002⟩,⟨Z1989,(R (R (R Z5547 u23 23) u56 56) u87 87),Z1989,Z1989⟩,⟨(R u49 Z2693 49),Z6906,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z309,(R (R (R Z4136 u23 23) u78 78) u87 87),Z309,Z309⟩,⟨(R u26 Z1261 26),(R (R Z4978 u23 23) u87 87),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5770 u56 56),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2921 113),(R Z7173 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (R Z4405 u23 23) u56 56) u87 87),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1507,(R Z5164 u78 78),Z1507,Z1507⟩,⟨(R u45 Z2299 45),Z6174,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3234 u64 64),(R Z7330 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z753,Z4648,Z753,Z753⟩,⟨Z1781,Z5301,Z1781,Z1781⟩,⟨(R u113 Z2513 113),Z6624,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3521,(R Z7451 u92 92),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3546,Z7471,(R u1 Z8 1)⟩,⟨Z764,Z4688,Z764,Z764⟩,⟨(R u107 Z1818 107),(R Z5309 u56 56),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2518 113),Z6676,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z166,Z3837,(R Z7693 u92 92),Z166⟩,⟨Z1007,Z4859,Z1007,Z1007⟩,⟨Z1994,(R (R Z5554 u23 23) u87 87),Z1994,Z1994⟩,⟨(R u113 Z2714 113),(R Z6919 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z330,(R Z4150 u78 78),Z330,Z330⟩,⟨(R Z1301 u90 90),Z5000,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5781,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,(R Z7180 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4414 u23 23) u87 87),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u94 (R (R Z1566 u78 78) u90 90) 94),(R Z5171 u78 78),(R u94 (R (R Z1566 u78 78) u90 90) 94),(R u94 (R (R Z1566 u78 78) u90 90) 94)⟩,⟨(R u45 Z2311 45),(R (R Z6248 u16 16) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3263,(R (R Z7338 u16 16) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,Z7552,(R u65 Z34 65)⟩,⟨Z828,Z4741,Z828,Z828⟩,⟨Z1875,Z5376,Z1875,Z1875⟩,⟨(R u113 Z2551 113),Z6762,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z190,Z3910,(R Z7756 u92 92),Z190⟩,⟨(R Z1065 u23 23),Z4896,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2032,(R (R Z5576 u23 23) u87 87),Z2032,Z2032⟩,⟨Z2772,Z6956,Z2772,Z2772⟩⟩,⟨⟨Z359,Z4206,Z359,Z359⟩,⟨Z1360,Z5049,Z1360,Z1360⟩,⟨Z2206,(R Z5833 u56 56),Z2206,Z2206⟩,⟨(R u43 Z3018 43),Z7216,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z565,Z4506,Z565,Z565⟩,⟨(R Z1594 u23 23),Z5207,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2330 45),(R Z6312 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3322,(R Z7386 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R Z7595 u92 92),(R u65 Z66 65)⟩,⟨Z932,(R Z4767 u78 78),Z932,Z932⟩,⟨(R u109 Z1918 109),(R (R (R Z5427 u23 23) u56 56) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2613 113),(R Z6794 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4046,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1105,Z4921,Z1105,Z1105⟩,⟨Z2058,Z5679,Z2058,Z2058⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z6982 u92 92),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z392,Z4293,Z392,Z392⟩,⟨(R Z1411 u92 92),(R Z5079 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2230 107),Z5868,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3105,(R Z7255 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R Z616 u92 92),Z4568,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5249,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6424,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3399,Z7417,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R (R Z7645 u88 88) u92 92),(R u65 Z126 65)⟩,⟨Z991,(R (R Z4816 u23 23) u87 87),Z991,Z991⟩,⟨Z1973,(R (R Z5534 u23 23) u87 87),Z1973,Z1973⟩,⟨(R u124 Z2668 124),Z6863,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z283,(R Z4105 u56 56),Z283,Z283⟩,⟨Z1212,Z4950,Z1212,Z1212⟩,⟨Z2088,(R Z5749 u56 56),Z2088,Z2088⟩,⟨(R u128 Z2868 128),(R Z7053 u16 16),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4381 u23 23) u87 87),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u94 Z1493 94),(R Z5128 u78 78),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u43 Z2249 43),Z6050,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7304 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4616,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1746,Z5278,Z1746,Z1746⟩,⟨(R u49 Z2490 49),(R Z6486 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3467,Z7437,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,Z7484,(R u65 Z21 65)⟩,⟨Z775,Z4704,Z775,Z775⟩,⟨Z1833,(R (R Z5330 u23 23) u87 87),Z1833,Z1833⟩,⟨(R u49 Z2523 49),(R Z6715 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z174,Z3868,Z7715,Z174⟩,⟨Z1019,Z4867,Z1019,Z1019⟩,⟨Z2012,(R (R Z5560 u23 23) u87 87),Z2012,Z2012⟩,⟨(R u113 Z2725 113),(R Z6928 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z341,(R Z4158 u78 78),Z341,Z341⟩,⟨(R u26 Z1309 26),Z5012,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2177,Z5800,Z2177,Z2177⟩,⟨(R u26 Z2956 26),(R Z7184 u16 16),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u43 Z531 43),Z4469,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),(R (R Z5183 u56 56) u78 78),(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,⟨(R u109 Z2315 109),(R Z6264 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7346 u16 16),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R Z7570 u88 88),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4750,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1880,(R Z5393 u56 56),Z1880,Z1880⟩,⟨(R u113 Z2555 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,Z3976,(R Z7761 u92 92),Z194⟩,⟨Z1077,Z4903,Z1077,Z1077⟩,⟨Z2041,(R (R (R Z5582 u23 23) u56 56) u87 87),Z2041,Z2041⟩,⟨Z2776,Z6963,Z2776,Z2776⟩⟩,⟨⟨Z366,Z4232,Z366,Z366⟩,⟨Z1372,Z5056,Z1372,Z1372⟩,⟨(R u43 Z2214 43),Z5842,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7227 u88 88),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4514,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1608,(R (R Z5224 u23 23) u87 87),Z1608,Z1608⟩,⟨(R u45 Z2334 45),Z6328,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3328,(R Z7399 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,Z7608,(R u65 Z70 65)⟩,⟨(R Z957 u23 23),Z4774,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u109 Z1931 109),(R Z5499 u56 56),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2628,Z6812,Z2628,Z2628⟩⟩,⟨⟨Z258,Z4056,Z258,Z258⟩,⟨Z1114,Z4929,Z1114,Z1114⟩,⟨Z2067,Z5696,Z2067,Z2067⟩,⟨Z2818,Z6988,Z2818,Z2818⟩⟩,⟨⟨(R Z402 u88 88),Z4306,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1416 26),(R (R Z5084 u56 56) u78 78),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2235 107),Z5972,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3121 45),Z7281,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4576 u56 56),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u128 Z1661 128),Z5253,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6434,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3439,Z7421,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z139,Z3794,(R (R Z7650 u88 88) u92 92),Z139⟩,⟨Z995,(R (R (R Z4822 u23 23) u56 56) u87 87),Z995,Z995⟩,⟨Z1982,(R (R Z5540 u23 23) u87 87),Z1982,Z1982⟩,⟨Z2673,(R Z6885 u16 16),Z2673,Z2673⟩⟩,⟨⟨Z292,Z4116,Z292,Z292⟩,⟨(R Z1222 u23 23),(R (R Z4968 u23 23) u87 87),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2094,Z5755,Z2094,Z2094⟩,⟨(R u128 Z2874 128),(R (R Z7058 u16 16) u92 92),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4388 u23 23) u87 87),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u94 Z1497 94),(R Z5143 u78 78),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6078,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u128 (R u94 Z3197 94) 128),(R (R Z7310 u16 16) u92 92),(R u128 (R u94 Z3197 94) 128),(R u128 (R u94 Z3197 94) 128)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4626,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1768,Z5284,Z1768,Z1768⟩,⟨(R u113 Z2506 113),Z6528,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3495,Z7441,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R Z7507 u88 88),(R u65 Z25 65)⟩,⟨Z810,(R Z4718 u56 56),Z810,Z810⟩,⟨Z1850,(R (R Z5339 u23 23) u87 87),Z1850,Z1850⟩,⟨(R u49 Z2527 49),Z6729,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z179,Z3876,Z7721,Z179⟩,⟨(R (R Z1037 u88 88) u92 92),Z4875,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2020,(R (R Z5565 u23 23) u87 87),Z2020,Z2020⟩,⟨Z2754,Z6935,Z2754,Z2754⟩⟩,⟨⟨(R Z349 u87 87),(R Z4172 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u26 Z1316 26),(R Z5025 u56 56),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2197,Z5809,Z2197,Z2197⟩,⟨(R u124 Z2975 124),(R Z7190 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u107 Z547 107),Z4478,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1576,(R (R Z5189 u56 56) u78 78),Z1576,Z1576⟩,⟨(R u109 Z2320 109),(R Z6288 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R (R Z7355 u16 16) u92 92),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R Z7578 u92 92),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4756 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1887,Z5411,Z1887,Z1887⟩,⟨Z2575,(R Z6775 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z206 1),Z4002,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1093,(R Z4909 u78 78),Z1093,Z1093⟩,⟨Z2047,Z5654,Z2047,Z2047⟩,⟨Z2782,Z6969,Z2782,Z2782⟩⟩,⟨⟨(R Z377 u16 16),Z4248,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1400,(R Z5064 u78 78),Z1400,Z1400⟩,⟨(R u43 Z2222 43),(R Z5853 u56 56),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3044 107),(R Z7238 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z593,Z4534,Z593,Z593⟩,⟨Z1617,(R (R Z5228 u23 23) u87 87),Z1617,Z1617⟩,⟨(R u45 Z2338 45),Z6342,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3359,Z7405,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,Z7625,(R u1 Z89 1)⟩,⟨Z971,Z4783,Z971,Z971⟩,⟨Z1949,(R (R Z5524 u23 23) u87 87),Z1949,Z1949⟩,⟨(R Z2652 u60 60),(R Z6824 u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z267,Z4076,Z267,Z267⟩,⟨(R u94 Z1129 94),Z4935,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2078,Z5712,Z2078,Z2078⟩,⟨Z2830,(R Z6996 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4314 u23 23) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1424 26),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2239 107),(R Z5992 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3141 109),(R (R Z7295 u16 16) u88 88),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u45 Z634 45),Z4592,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5264 u56 56),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2435,(R (R Z6456 u88 88) u92 92),Z2435,Z2435⟩,⟨Z3455,(R Z7427 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z156,Z3810,(R Z7676 u88 88),Z156⟩,⟨Z999,Z4839,Z999,Z999⟩,⟨Z1986,(R (R Z5544 u23 23) u87 87),Z1986,Z1986⟩,⟨(R u49 Z2682 49),Z6902,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4126 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1227 u56 56),(R (R Z4974 u23 23) u87 87),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2099,Z5766,Z2099,Z2099⟩,⟨(R u128 Z2883 128),Z7074,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4399 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u94 Z1501 94),(R Z5155 u78 78),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6092,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u94 Z3204 94),(R Z7325 u16 16),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4636 u56 56),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1774,Z5296,Z1774,Z1774⟩,⟨(R u113 Z2510 113),(R Z6562 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3506,(R Z7448 u92 92),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3610,(R Z7525 u92 92),(R u65 Z29 65)⟩,⟨Z821,Z4734,Z821,Z821⟩,⟨Z1859,Z5358,Z1859,Z1859⟩,⟨(R u49 Z2531 49),(R Z6748 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z185,Z3881,(R Z7749 u92 92),Z185⟩,⟨(R (R Z1041 u88 88) u92 92),Z4882,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2025,(R (R Z5571 u23 23) u87 87),Z2025,Z2025⟩,⟨Z2763,Z6941,Z2763,Z2763⟩⟩,⟨⟨Z353,(R Z4184 u78 78),Z353,Z353⟩,⟨(R u26 Z1323 26),Z5042,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2202,Z5822,Z2202,Z2202⟩,⟨(R Z2997 u90 90),Z7198,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u107 Z556 107),Z4490,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1584,Z5198,Z1584,Z1584⟩,⟨(R u109 Z2324 109),(R Z6304 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3314 128),(R (R Z7359 u16 16) u92 92),(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,Z7586,(R u65 Z62 65)⟩,⟨Z921,(R Z4760 u78 78),Z921,Z921⟩,⟨(R u45 Z1892 45),(R (R Z5419 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),Z6782,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4012,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1098,(R Z4916 u78 78),Z1098,Z1098⟩,⟨Z2051,Z5662,Z2051,Z2051⟩,⟨Z2786,(R Z6975 u88 88),Z2786,Z2786⟩⟩,⟨⟨Z384,Z4270,Z384,Z384⟩,⟨(R Z1407 u92 92),(R Z5072 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2226 107),(R Z5859 u56 56),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7249 u92 92),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R Z612 u92 92),Z4554,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1623 u87 87),(R (R Z5233 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2360 109),(R Z6402 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3378,Z7412,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R Z7637 u88 88),(R u65 Z116 65)⟩,⟨Z986,Z4798,Z986,Z986⟩,⟨Z1962,(R (R (R Z5528 u23 23) u56 56) u87 87),Z1962,Z1962⟩,⟨Z2661,(R Z6842 u92 92),Z2661,Z2661⟩⟩,⟨⟨Z272,Z4088,Z272,Z272⟩,⟨(R u94 Z1139 94),Z4943,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2084,Z5731,Z2084,Z2084⟩,⟨(R Z2837 u87 87),Z7017,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4375 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1466,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1466,Z1466⟩,⟨(R u43 Z2243 43),Z6012,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3151 109),(R Z7300 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u109 Z663 109),Z4602,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1731,Z5272,Z1731,Z1731⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6472 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3462,(R Z7431 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z161,Z3817,(R Z7689 u92 92),Z161⟩,⟨Z1003,Z4849,Z1003,Z1003⟩,⟨Z1990,(R (R Z5549 u23 23) u87 87),Z1990,Z1990⟩,⟨(R u49 Z2694 49),(R Z6907 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z315,(R Z4142 u78 78),Z315,Z315⟩,⟨Z1292,Z4991,Z1292,Z1292⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5772,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2924 113),(R Z7175 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R (R Z4406 u23 23) u56 56) u87 87),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1518,(R Z5166 u78 78),Z1518,Z1518⟩,⟨(R u45 Z2300 45),Z6182,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3235 u64 64),(R (R Z7332 u16 16) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z755,Z4673,Z755,Z755⟩,⟨Z1782,Z5302,Z1782,Z1782⟩,⟨(R u113 Z2514 113),Z6632,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3522,Z7462,Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3547,Z7476,(R u1 Z18 1)⟩,⟨Z772,Z4692,Z772,Z772⟩,⟨(R u107 Z1819 107),Z5312,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2519 113),Z6692,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z167,Z3854,(R Z7695 u92 92),Z167⟩,⟨Z1008,Z4863,Z1008,Z1008⟩,⟨Z1995,(R (R (R Z5555 u23 23) u56 56) u87 87),Z1995,Z1995⟩,⟨(R u113 Z2718 113),(R (R Z6920 u16 16) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z331,(R Z4152 u78 78),Z331,Z331⟩,⟨(R Z1302 u90 90),Z5001,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2155,Z5782,Z2155,Z2155⟩,⟨Z2946,(R Z7181 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4416 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u94 (R (R Z1568 u78 78) u90 90) 94),(R (R Z5174 u56 56) u78 78),(R u94 (R (R Z1568 u78 78) u90 90) 94),(R u94 (R (R Z1568 u78 78) u90 90) 94)⟩,⟨(R u45 Z2312 45),(R Z6252 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R (R Z7339 u16 16) u88 88),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨Z35,Z3618,Z7554,Z35⟩,⟨(R Z829 u78 78),Z4743,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1876,Z5377,Z1876,Z1876⟩,⟨(R u113 Z2552 113),(R Z6764 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z191,(R (R Z3918 u23 23) u87 87),(R Z7757 u92 92),Z191⟩,⟨Z1067,Z4897,Z1067,Z1067⟩,⟨Z2034,(R (R (R Z5577 u23 23) u56 56) u87 87),Z2034,Z2034⟩,⟨Z2773,(R Z6959 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z360,Z4208,Z360,Z360⟩,⟨Z1361,Z5050,Z1361,Z1361⟩,⟨(R u43 Z2210 43),(R Z5834 u56 56),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7217 u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z579,Z4508,Z579,Z579⟩,⟨Z1599,(R (R Z5208 u23 23) u87 87),Z1599,Z1599⟩,⟨(R u45 Z2331 45),Z6320,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3325,(R Z7390 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,Z7605,(R u65 Z67 65)⟩,⟨(R Z933 u90 90),Z4768,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u109 Z1924 109),(R (R Z5429 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2614 113),(R Z6796 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4048,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1107,(R (R Z4923 u23 23) u87 87),Z1107,Z1107⟩,⟨Z2060,Z5686,Z2060,Z2060⟩,⟨(R (R Z2810 u23 23) u56 56),Z6985,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z394,Z4294,Z394,Z394⟩,⟨Z1412,(R Z5080 u78 78),Z1412,Z1412⟩,⟨(R u107 Z2232 107),(R Z5871 u56 56),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3108 45),Z7270,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z617 u92 92),Z4570,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5250,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6428,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3432,Z7418,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R (R Z7646 u88 88) u92 92),(R u65 Z127 65)⟩,⟨Z992,(R (R Z4817 u23 23) u87 87),Z992,Z992⟩,⟨Z1975,(R (R Z5536 u23 23) u87 87),Z1975,Z1975⟩,⟨(R u124 Z2669 124),Z6869,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z285,(R Z4107 u56 56),Z285,Z285⟩,⟨Z1213,Z4951,Z1213,Z1213⟩,⟨Z2090,Z5752,Z2090,Z2090⟩,⟨Z2869,(R Z7054 u16 16),Z2869,Z2869⟩⟩,⟨⟨Z472,(R (R Z4382 u23 23) u87 87),Z472,Z472⟩,⟨(R u94 Z1494 94),(R Z5133 u78 78),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u43 Z2251 43),Z6052,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7305 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4618,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1754,Z5280,Z1754,Z1754⟩,⟨(R u49 Z2491 49),(R Z6494 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3488,Z7438,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,Z7486,(R u65 Z22 65)⟩,⟨Z776,Z4706,Z776,Z776⟩,⟨Z1837,(R (R Z5334 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u49 Z2524 49),(R Z6719 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z175,Z3873,Z7716,Z175⟩,⟨Z1025,Z4868,Z1025,Z1025⟩,⟨Z2015,(R (R Z5561 u23 23) u87 87),Z2015,Z2015⟩,⟨(R u113 Z2726 113),(R Z6930 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z344,(R Z4166 u78 78),Z344,Z344⟩,⟨(R u26 Z1310 26),Z5015,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2178,Z5801,Z2178,Z2178⟩,⟨Z2963,(R Z7185 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R u43 Z532 43),Z4470,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1572,(R Z5185 u78 78),Z1572,Z1572⟩,⟨(R u109 Z2316 109),(R Z6270 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R Z7347 u16 16),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R Z7571 u88 88),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4751 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1884,Z5402,Z1884,Z1884⟩,⟨(R u113 Z2556 113),(R Z6772 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3980 u78 78),(R Z7764 u92 92),(R u1 Z195 1)⟩,⟨(R Z1089 u87 87),(R Z4904 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2043,(R (R (R Z5583 u23 23) u56 56) u87 87),Z2043,Z2043⟩,⟨Z2777,Z6964,Z2777,Z2777⟩⟩,⟨⟨Z369,Z4236,Z369,Z369⟩,⟨Z1383,(R Z5057 u78 78),Z1383,Z1383⟩,⟨(R u43 Z2217 43),(R Z5843 u56 56),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3037 107),(R (R Z7228 u88 88) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z590 u16 16),Z4516,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1610,(R (R Z5225 u23 23) u87 87),Z1610,Z1610⟩,⟨(R u45 Z2335 45),Z6332,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3339,Z7400,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,Z7609,(R u65 Z71 65)⟩,⟨(R Z958 u23 23),Z4779,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u109 Z1936 109),(R (R Z5521 u23 23) u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z6819 u88 88) u92 92),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z261,Z4058,Z261,Z261⟩,⟨(R u94 Z1126 94),Z4931,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R Z2072 u56 56),Z5700,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2819,Z6990,Z2819,Z2819⟩⟩,⟨⟨(R Z403 u88 88),Z4308,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1418,(R Z5086 u78 78),Z1418,Z1418⟩,⟨(R u107 Z2236 107),Z5978,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3134 109),Z7288,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u45 Z627 45),Z4584,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u128 (R u94 Z1667 94) 128),Z5256,(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6436,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3451,(R Z7423 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3795,(R Z7663 u88 88),Z141⟩,⟨Z996,(R (R Z4824 u23 23) u87 87),Z996,Z996⟩,⟨Z1983,(R (R Z5541 u23 23) u87 87),Z1983,Z1983⟩,⟨(R u124 Z2674 124),(R Z6889 u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z294 u78 78),Z4118,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1223 u23 23) u56 56),(R (R Z4969 u23 23) u87 87),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2096,Z5756,Z2096,Z2096⟩,⟨(R u128 Z2877 128),(R Z7060 u16 16),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z489,(R (R Z4392 u23 23) u87 87),Z489,Z489⟩,⟨(R u94 Z1498 94),(R Z5151 u78 78),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u107 Z2272 107),Z6080,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u128 (R u94 Z3199 94) 128),(R Z7315 u16 16),(R u128 (R u94 Z3199 94) 128),(R u128 (R u94 Z3199 94) 128)⟩⟩,⟨⟨Z724,Z4628,Z724,Z724⟩,⟨Z1770,(R Z5288 u56 56),Z1770,Z1770⟩,⟨(R u113 Z2507 113),(R Z6540 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3496,Z7442,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R Z7512 u92 92),(R u65 Z26 65)⟩,⟨Z811,(R Z4720 u56 56),Z811,Z811⟩,⟨Z1853,Z5353,Z1853,Z1853⟩,⟨(R u49 Z2528 49),(R Z6732 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z180,Z3878,Z7724,Z180⟩,⟨(R Z1038 u88 88),Z4878,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2021,(R (R Z5566 u23 23) u87 87),Z2021,Z2021⟩,⟨(R Z2756 u56 56),(R Z6936 u92 92),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4174 u56 56) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u26 Z1317 26),Z5028,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2199,Z5810,Z2199,Z2199⟩,⟨(R u124 Z2984 124),Z7191,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u107 Z548 107),Z4480,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1578,(R Z5192 u78 78),Z1578,Z1578⟩,⟨(R u109 Z2321 109),Z6296,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R (R Z7356 u16 16) u92 92),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,Z7581,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4757 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1888,(R Z5413 u56 56),Z1888,Z1888⟩,⟨(R u49 Z2576 49),(R Z6777 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4004,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1094 u87 87),(R Z4911 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2048,Z5655,Z2048,Z2048⟩,⟨Z2783,(R Z6971 u88 88),Z2783,Z2783⟩⟩,⟨⟨Z380,Z4252,Z380,Z380⟩,⟨Z1401,(R Z5068 u78 78),Z1401,Z1401⟩,⟨(R u43 Z2223 43),Z5855,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3045 107),Z7242,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z602,Z4546,Z602,Z602⟩,⟨(R Z1620 u87 87),(R (R Z5229 u23 23) u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 Z2339 45),Z6344,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3372,Z7406,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,Z7628,(R u1 Z91 1)⟩,⟨(R Z983 u87 87),Z4789,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1953,(R (R Z5525 u23 23) u87 87),Z1953,Z1953⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6829 u92 92),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z268,Z4078,Z268,Z268⟩,⟨(R u94 Z1130 94),Z4936,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2079,Z5716,Z2079,Z2079⟩,⟨Z2834,(R Z6997 u92 92),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z437 65),Z4366,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1425 26),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2240 107),Z6004,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3143 109),(R Z7296 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 Z657 109),Z4596,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5267,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2456 u64 64),(R Z6464 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3456,(R Z7428 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z158,Z3811,(R Z7678 u88 88),Z158⟩,⟨Z1000,Z4844,Z1000,Z1000⟩,⟨Z1987,(R (R Z5545 u23 23) u87 87),Z1987,Z1987⟩,⟨(R u49 Z2687 49),Z6904,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4128 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1254,(R (R (R Z4975 u23 23) u56 56) u87 87),Z1254,Z1254⟩,⟨Z2100,Z5768,Z2100,Z2100⟩,⟨(R Z2889 u88 88),(R Z7112 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z4400 u23 23) u87 87),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1504,(R Z5156 u78 78),Z1504,Z1504⟩,⟨(R u107 Z2277 107),(R Z6108 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3211,(R Z7327 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R Z749 u16 16),Z4642,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1775,Z5298,Z1775,Z1775⟩,⟨(R u113 Z2511 113),(R Z6564 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3517,(R Z7449 u92 92),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3613,(R Z7526 u92 92),(R u65 Z30 65)⟩,⟨(R Z825 u78 78),(R (R Z4737 u23 23) u87 87),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1862,Z5362,Z1862,Z1862⟩,⟨(R u49 Z2532 49),Z6753,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z186,Z3882,(R Z7751 u92 92),Z186⟩,⟨Z1042,(R Z4885 u56 56),Z1042,Z1042⟩,⟨Z2026,(R (R Z5572 u23 23) u87 87),Z2026,Z2026⟩,⟨Z2764,Z6942,Z2764,Z2764⟩⟩,⟨⟨Z354,(R Z4186 u78 78),Z354,Z354⟩,⟨(R u26 Z1327 26),(R Z5043 u56 56),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2203,(R Z5828 u56 56),Z2203,Z2203⟩,⟨Z2999,Z7200,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z557 107),Z4492,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1585,Z5201,Z1585,Z1585⟩,⟨(R u109 Z2326 109),Z6306,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3318,(R (R Z7360 u16 16) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R Z7590 u92 92),(R u65 Z63 65)⟩,⟨Z922,(R Z4763 u78 78),Z922,Z922⟩,⟨(R u45 Z1904 45),(R (R Z5421 u23 23) u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2603 113),(R Z6783 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4029,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1099,(R (R Z4917 u56 56) u78 78),Z1099,Z1099⟩,⟨Z2053,Z5667,Z2053,Z2053⟩,⟨Z2787,(R Z6976 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z386,Z4274,Z386,Z386⟩,⟨(R Z1408 u92 92),(R (R (R Z5074 u23 23) u78 78) u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2227 107),Z5862,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7250 u92 92),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z613,Z4556,Z613,Z613⟩,⟨Z1625,(R (R Z5234 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u109 Z2361 109),Z6406,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3380,(R Z7413 u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R Z7638 u88 88),(R u65 Z117 65)⟩,⟨(R Z988 u87 87),(R Z4809 u56 56),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1964,(R (R Z5530 u23 23) u87 87),Z1964,Z1964⟩,⟨(R u124 Z2662 124),(R Z6843 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z273,Z4100,Z273,Z273⟩,⟨Z1140,Z4944,Z1140,Z1140⟩,⟨Z2085,Z5742,Z2085,Z2085⟩,⟨(R Z2838 u87 87),Z7028,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z455,(R (R Z4376 u23 23) u87 87),Z455,Z455⟩,⟨(R Z1489 u30 30),(R (R (R (R Z5111 u23 23) u56 56) u78 78) u87 87),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2244 43),Z6032,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3153,(R Z7301 u16 16),Z3153,Z3153⟩⟩,⟨⟨(R u109 Z664 109),(R Z4606 u56 56),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1742,Z5275,Z1742,Z1742⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6476 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3463,(R Z7432 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z162,Z3823,(R Z7690 u92 92),Z162⟩,⟨Z1004,(R Z4855 u56 56),Z1004,Z1004⟩,⟨Z1991,(R (R Z5550 u23 23) u87 87),Z1991,Z1991⟩,⟨(R u113 Z2708 113),Z6913,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z318,(R Z4144 u78 78),Z318,Z318⟩,⟨Z1293,Z4992,Z1293,Z1293⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5774,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2928 113),(R (R Z7176 u16 16) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,(R (R (R Z4407 u23 23) u56 56) u87 87),Z512,Z512⟩,⟨(R u94 Z1547 94),(R Z5167 u78 78),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u45 Z2301 45),(R Z6186 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3236 u64 64),(R (R (R Z7333 u16 16) u88 88) u92 92),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z756,Z4675,Z756,Z756⟩,⟨Z1784,Z5305,Z1784,Z1784⟩,⟨(R u113 Z2515 113),Z6636,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3524,Z7464,Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27227 ok27227)
