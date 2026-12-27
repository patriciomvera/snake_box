import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s35918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 25636552766) (lf 114361826410556) (lf 57349)) (node (lf 10773348923201055662114) (lf 12482723875) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 9224227824150619963546) (lf 7379562407478526738462) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901657) (lf 140750642372676) (lf 8120901657) (lf 8120901657))) (node (node (lf 79791760605869320014209030) (lf 3309867) (lf 8560145024297365651492) (lf 79791760605869320014209030)) (node (lf 128104984289417) (lf 116561319755860) (lf 128104984289417) (lf 128104984289417)) (node (lf 141300197695665) (lf 116559775957036) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925315) (lf 1153024867827154952) (lf 1925315) (lf 1925315))) (node (node (lf 7600770206283894702214) (lf 3440987) (lf 9003083058147849257002) (lf 7600770206283894702214)) (node (lf 61026049810471) (lf 900799098364952592) (lf 61026049810471) (lf 61026049810471)) (node (lf 5167996939) (lf 12214435894) (lf 5167996939) (lf 5167996939)) (node (lf 7315742763) (lf 1044931877552914444) (lf 7315742763) (lf 7315742763))) (node (node (lf 1253401) (lf 9663963152) (lf 9002866895261339729980) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 7600923333064909127704) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085573265) (lf 1008908577555447866) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419363505) (lf 93468420816916) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 1335435) (lf 3482023) (lf 127557308317776) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 15033172003) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356244511) (lf 1008893186003435550) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810635) (lf 8559928836122088685576) (lf 1810635) (lf 1810635))) (node (node (lf 110512261177481) (lf 3178813) (lf 8560054953404329705510) (lf 110512261177481)) (node (lf 837764100167843978) (lf 7379409277394614468624) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 97926681079912863791333380) (lf 900814491527741484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 792711602964119564) (lf 15906709733) (lf 15906709733))) (node (node (lf 82209907429028706310520840) (lf 3309929) (lf 1153024870511509552) (lf 82209907429028706310520840)) (node (lf 62125695688745) (lf 6715326495137909162008) (lf 62125695688745) (lf 62125695688745)) (node (lf 100344237589254090412032012) (lf 113262583201856) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315693645) (lf 1062977062656868364) (lf 7315693645) (lf 7315693645))) (node (node (lf 972861642219094152) (lf 878301993096364056) (lf 8707908142365311565886) (lf 972861642219094152)) (node (lf 9076653869361651925158) (lf 1008889887468552216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728659) (lf 927847084408291392) (lf 1728659) (lf 1728659)) (node (lf 13651122103080490516530) (lf 129753378816036) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 10000343173) (lf 3457297) (lf 6789149506826970382372) (lf 10000343173)) (node (lf 57727649128487) (lf 1008913531129298998) (lf 57727649128487) (lf 57727649128487)) (node (lf 4228309023) (lf 116559507521576) (lf 4228309023) (lf 4228309023)) (node (lf 15101305045) (lf 17180983304) (lf 15101305045) (lf 15101305045))) (node (node (lf 11476885643) (lf 3342661) (lf 1153055656166457382) (lf 11476885643)) (node (lf 33538393350181) (lf 774698305845559312) (lf 33538393350181) (lf 33538393350181)) (node (lf 15503843527) (lf 15033172014) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 15838576652) (lf 16040927463) (lf 16040927463))) (node (node (lf 10134659219) (lf 3539313) (lf 8781713125362212110384) (lf 10134659219)) (node (lf 106114751766697) (lf 6862963498122637312024) (lf 106114751766697) (lf 106114751766697)) (node (lf 8191291231262545068174) (lf 116562057658446) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927759) (lf 6125057700878335901710) (lf 7449927759) (lf 7449927759))) (node (node (lf 12550627467) (lf 1008913529518686238) (lf 8781695128555888640080) (lf 12550627467)) (node (lf 11511308769138242404392) (lf 7822194193255813709854) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 974937) (lf 116556286296140) (lf 974937) (lf 974937)) (node (lf 134706416615636) (lf 101166478721066) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 13355786375) (lf 3522847) (lf 6789194542823244169252) (lf 13355786375)) (node (lf 92919941079177) (lf 1080971125838446656) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738222010417) (lf 954855485617045544) (lf 35738222010417) (lf 35738222010417)) (node (lf 1153045214564942040) (lf 6789194527430081380360) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 25840603766799) (lf 3440975) (lf 1153022671085568042) (lf 25840603766799)) (node (lf 130304812884133) (lf 123154966773776) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614601) (lf 927847081589604398) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807456308923179341512744) (lf 1044926379994693644) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1237015) (lf 3441021) (lf 8560145035292481929272) (lf 1237015)) (node (lf 63225610002451) (lf 105563317338136) (lf 63225610002451) (lf 63225610002451)) (node (lf 62127843418185) (lf 8855337975369133785142) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 7674638246268285353998) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 105014031999119) (lf 376867) (lf 105014031999119) (lf 105014031999119)) (node (lf 33539064487963) (lf 10603823134) (lf 33539064487963) (lf 33539064487963)) (node (lf 1728663) (lf 11811840048) (lf 1728663) (lf 1728663)) (node (lf 13872496543863466164312) (lf 130853695766576) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 155659) (lf 141303419248833) (lf 107764890763326) (lf 155659)) (node (lf 95119098552453) (lf 12886237248) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362575931) (lf 864777997927317534) (lf 4362575931) (lf 4362575931)) (node (lf 15101272265) (lf 140753864745076) (lf 15101272265) (lf 15101272265))) (node (node (lf 110510650499207) (lf 3162419) (lf 8781532974780047196196) (lf 110510650499207)) (node (lf 8560081976655523119240) (lf 5829855753602429288464) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1153027620231119024) (lf 6863008545114027376684) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8929278100447367282850) (lf 1153035862943596552) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 927828394254614662) (lf 3440993) (lf 8707664940288851722288) (lf 927828394254614662)) (node (lf 34637770711055) (lf 79172890886160) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772246155) (lf 131953610063926) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 140749299908620) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330573011789929414664) (lf 878301992559493136) (lf 9002947960054632546364) (lf 10330573011789929414664)) (node (lf 101717107957911) (lf 900803493458673688) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178546321) (lf 8855392020763685584954) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057856689) (lf 7674638249566820237332) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 17181573200) (lf 7158066364012550996100)) (node (lf 819747502366670982) (lf 16107462768) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 4362592311) (lf 11274666024) (lf 4362592311) (lf 4362592311)) (node (lf 2056403) (lf 93467615510536) (lf 2056403) (lf 2056403))) (node (node (lf 7379454313395251101828) (lf 3375425) (lf 6936804525309719674918) (lf 7379454313395251101828)) (node (lf 1053944578863022218) (lf 711647914015047696) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 117111478853765) (lf 8855364991469339918380) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 1071934784021839884) (lf 16443613413) (lf 16443613413))) (node (node (lf 97316511015049) (lf 3309933) (lf 1153025970023153712) (lf 97316511015049)) (node (lf 35737416605737) (lf 711652309108768792) (lf 35737416605737) (lf 35737416605737)) (node (lf 61028331806735) (lf 12885884992) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080994218402152620) (lf 1099008059235991564) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1269787) (lf 1008913529116033048) (lf 9003083069142965534782) (lf 1269787)) (node (lf 9076653868811560468630) (lf 6715371534432717832222) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762089264516544363790356) (lf 1008916274136842312) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 93469628776486) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221666949) (lf 3277077) (lf 6494019616045590200356) (lf 13221666949)) (node (lf 31339370061861) (lf 900827140340645946) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691372703) (lf 6863008542915004121128) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827023) (lf 7010501413119470108680) (lf 1827023) (lf 1827023))) (node (node (lf 42334217674763) (lf 3375433) (lf 7010555475006696325162) (lf 42334217674763)) (node (lf 59927477755949) (lf 9664053264) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729796874311) (lf 864791188308672558) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 765702099425329164) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 3375481) (lf 1153052358302613552) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 774702706844860440) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712209) (lf 123159530176596) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796814) (lf 8781388847497343172622) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14765211796) (lf 11275624488) (lf 1153055658985029712) (lf 14765211796)) (node (lf 101717107875993) (lf 819741997224280094) (lf 101717107875993) (lf 101717107875993)) (node (lf 679959) (lf 8855392031758801862734) (lf 679959) (lf 679959)) (node (lf 991351) (lf 127554758180906) (lf 991351) (lf 991351)))) (node (node (node (lf 11208417415) (lf 3260709) (lf 8707655926492527198244) (lf 11208417415)) (node (lf 128104984289447) (lf 954873085252239432) (lf 128104984289447) (lf 128104984289447)) (node (lf 1441187619047702576) (lf 954855488033030184) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942183) (lf 7674638242969750470664) (lf 942183) (lf 942183))) (node (node (lf 43432789794823) (lf 3342673) (lf 8707718980185845383210) (lf 43432789794823)) (node (lf 1062952877965025450) (lf 8264961079325340647440) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 128107668906181) (lf 116553870311470) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789388489) (lf 846770192460890124) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2080563207) (lf 3359103) (lf 1153029269094957112) (lf 2080563207)) (node (lf 102816619585683) (lf 116558433779736) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843418129) (lf 927841586850152502) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129454063665) (lf 1153022669206519822) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 999903581552427150) (lf 107214866432046) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11584834534455804051482) (lf 131951999451166) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 2023575) (lf 15838576723) (lf 2023575) (lf 2023575)) (node (lf 13872496542763149099064) (lf 114361155321906) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 1204357) (lf 141303352131776) (lf 130854635290686) (lf 1204357)) (node (lf 8412490009117514285188) (lf 13423370312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557187757) (lf 8855337962174994251806) (lf 106115557187757) (lf 106115557187757)) (node (lf 761931) (lf 792708304429219848) (lf 761931) (lf 761931))) (node (node (lf 84122371432581) (lf 3359031) (lf 8781695104366632828964) (lf 84122371432581)) (node (lf 1400875) (lf 7600743184681767469072) (lf 1400875) (lf 1400875)) (node (lf 581699) (lf 819749698234925100) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 8781713103371979554824) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361898509) (lf 3539297) (lf 9002839867066505691184) (lf 44531361898509)) (node (lf 91277957943850287122137102) (lf 8855391997673941401616) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928551710789) (lf 12482871354) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 1062952873400696844) (lf 16040943787) (lf 16040943787))) (node (node (lf 10330573028832560971784) (lf 1008913528579162128) (lf 1153049060572987452) (lf 10330573028832560971784)) (node (lf 135802505339063) (lf 1008889885857775640) (lf 135802505339063) (lf 135802505339063)) (node (lf 1080987069898670224) (lf 900825483691229248) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 141303419314385) (lf 93469494558756) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 2483101701) (lf 3178765) (lf 17181769832) (lf 2483101701)) (node (lf 1035927981061849222) (lf 983107) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 34638576148527) (lf 92364077383720) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956932425629850) (lf 103363220307976) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1138699) (lf 3506497) (lf 1153022670817132582) (lf 1138699)) (node (lf 26941055131661) (lf 7379454313390888255504) (lf 26941055131661) (lf 26941055131661)) (node (lf 1026930679425286276) (lf 1080958476622889004) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547813) (lf 11408850956) (lf 16443547813) (lf 16443547813))) (node (node (lf 96766755192968) (lf 3285391) (lf 1153029268558086192) (lf 96766755192968)) (node (lf 62125695672337) (lf 8855148807692109463576) (lf 62125695672337) (lf 62125695672337)) (node (lf 12322920481182758551566) (lf 123158724870216) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 131957302001836) (lf 90169483231246) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 1302683) (lf 10940039198) (lf 1153035866970128452) (lf 1302683)) (node (lf 31339772715033) (lf 8264898036627138740254) (lf 31339772715033) (lf 31339772715033)) (node (lf 134704470204565) (lf 8265096218100487585864) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679253) (lf 107763280150566) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1006706695) (lf 3473689) (lf 7010528450110397169700) (lf 1006706695)) (node (lf 57728185999397) (lf 1080971125435793466) (lf 57728185999397) (lf 57728185999397)) (node (lf 864796144299327646) (lf 837761897721184296) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1585320401323098192) (lf 1153011673687425032) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 9887797105876965343236) (lf 3490121) (lf 1153018273038991402) (lf 9887797105876965343236)) (node (lf 59926403915789) (lf 79172890640400) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 1008906378532012078) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 855774093314916364) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1243039678052057092) (lf 3473785) (lf 8560118010396182773810) (lf 1243039678052057092)) (node (lf 132503030800529) (lf 83567984361496) (lf 132503030800529) (lf 132503030800529)) (node (lf 44535523155985) (lf 15033368672) (lf 44535523155985) (lf 44535523155985)) (node (lf 131957436235982) (lf 8781397854696597929998) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14765490324) (lf 1008913530189774888) (lf 1153052362060709992) (lf 14765490324)) (node (lf 105565532897432) (lf 86866519244830) (lf 105565532897432) (lf 105565532897432)) (node (lf 12618104419557378146326) (lf 1080977168320561230) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 7986896951) (lf 97868346441776) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 40133315338247) (lf 3211559) (lf 6936804524210208047140) (lf 40133315338247)) (node (lf 101716705222821) (lf 113262784528460) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115691421873) (lf 927836086473179180) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990885) (lf 7010591485112017682440) (lf 1990885) (lf 1990885))) (node (node (lf 87420906365067) (lf 3473749) (lf 8560226092389193351210) (lf 87420906365067)) (node (lf 34637904994347) (lf 837748703581650960) (lf 34637904994347) (lf 34637904994347)) (node (lf 7969930299079227113608) (lf 113257751363630) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080992019110461640) (lf 1062942977795899404) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10268893319) (lf 3473791) (lf 9003056044246666379320) (lf 10268893319)) (node (lf 1089971177395601554) (lf 819738700165857304) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62128917192721) (lf 1008906380142968886) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312604388730732592) (lf 8560226076996030562318) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 352291) (lf 116561319460910) (lf 352291) (lf 352291)) (node (lf 103916399583387) (lf 7822239229252087496734) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973385289) (lf 2097375) (lf 5973385289) (lf 5973385289)) (node (lf 7852630077) (lf 104465953177656) (lf 7852630077) (lf 7852630077))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 127556503011396) (lf 1204359)) (node (lf 30239724216359) (lf 13825761358) (lf 30239724216359) (lf 30239724216359)) (node (lf 105565801365676) (lf 927828392710619166) (lf 105565801365676) (lf 105565801365676)) (node (lf 614427) (lf 140746615259144) (lf 614427) (lf 614427))) (node (node (lf 110511187370117) (lf 3277113) (lf 1153051257985663012) (lf 110511187370117)) (node (lf 90068884478223274941366282) (lf 6346391609265000529936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1613893) (lf 8855274919476792344620) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1153055654153191432) (lf 7315693605) (lf 7315693605))) (node (node (lf 26939175837705) (lf 3309923) (lf 7674692308155511570480) (lf 26939175837705)) (node (lf 26941189365777) (lf 6198817661073102192664) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928820162573) (lf 131953878499386) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742797) (lf 1044949469739221004) (lf 7315742797) (lf 7315742797))) (node (node (lf 119307280490633) (lf 878296495538143256) (lf 1153052359107919932) (lf 119307280490633)) (node (lf 135801968418983) (lf 8265096191712208519192) (lf 135801968418983) (lf 135801968418983)) (node (lf 679955) (lf 927847081589702720) (lf 679955) (lf 679955)) (node (lf 9445818464107210014896) (lf 104464611000356) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 4630618117) (lf 3326221) (lf 134156391448686) (lf 4630618117)) (node (lf 22542605918217) (lf 864791188510081078) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228341807) (lf 105564391079976) (lf 4228341807) (lf 4228341807)) (node (lf 794717) (lf 127552476479496) (lf 794717) (lf 794717))) (node (node (lf 5033517067) (lf 3195205) (lf 1153029267886997542) (lf 5033517067)) (node (lf 59926403964965) (lf 774698303832293392) (lf 59926403964965) (lf 59926403964965)) (node (lf 98531217785703672605851654) (lf 13422362670) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 12751192076) (lf 7047274567) (lf 7047274567))) (node (node (lf 936845489248256136) (lf 3441009) (lf 9002947953457562779696) (lf 936845489248256136)) (node (lf 62126769446929) (lf 7600815246673852039192) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912858267791) (lf 14227767372) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 129751902421006) (lf 7584211023) (lf 7584211023))) (node (node (lf 10671579283) (lf 878301993499017246) (lf 1153051260133146692) (lf 10671579283)) (node (lf 66524816023593) (lf 6862963501421172195358) (lf 66524816023593) (lf 66524816023593)) (node (lf 9002984002601856041108) (lf 1008919572671742028) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134706416615636) (lf 134151559610406) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 4765048839) (lf 3408159) (lf 8781415881189735350308) (lf 4765048839)) (node (lf 57727649128457) (lf 927847087293972544) (lf 57727649128457) (lf 57727649128457)) (node (lf 1581121) (lf 864783495485456424) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 8707610875103090622472) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9887797121270329483268) (lf 3457357) (lf 6936804527508742930474) (lf 9887797121270329483268)) (node (lf 130304007577771) (lf 109960827043856) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754527527676485877768) (lf 927843783054671918) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 1071946878649925644) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14295441557) (lf 3219847) (lf 1153025970157371442) (lf 14295441557)) (node (lf 1080961228892078224) (lf 1080947480969199640) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62128917192783) (lf 7822257256844736544822) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 8781415869095107444750) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1288063580369010702) (lf 13087637548) (lf 1153055660998295662) (lf 1288063580369010702)) (node (lf 34638710399027) (lf 100066161770526) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023641) (lf 1004392885984198664) (lf 2023641) (lf 2023641)) (node (lf 16577781943) (lf 107763951239216) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 40134926016521) (lf 3326247) (lf 1153022670682914852) (lf 40134926016521)) (node (lf 128105521160357) (lf 13087211596) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197744817) (lf 105564659515436) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990887) (lf 9002839845076273135624) (lf 1990887) (lf 1990887))) (node (node (lf 113810124972175) (lf 3473751) (lf 8781695107665167712298) (lf 113810124972175)) (node (lf 61026184060967) (lf 864770301345923088) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443753096) (lf 131949449314350) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080992019110232232) (lf 828759092217905164) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10671546503) (lf 878285499884830736) (lf 1153052358839484472) (lf 10671546503)) (node (lf 34638441930803) (lf 837753098675372056) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085573321) (lf 864793391090106426) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419363561) (lf 8781695092272004923406) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1400995) (lf 12214255651) (lf 1400995) (lf 1400995)) (node (lf 138001528610987) (lf 837756397210255390) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120967257) (lf 1098994320306765886) (lf 8120967257) (lf 8120967257)) (node (lf 208914994659388) (lf 130854232637496) (lf 208914994659388) (lf 208914994659388)))))) (node (node (node (node (node (lf 90117) (lf 25636487230) (lf 129754989428796) (lf 90117)) (node (lf 88255274378863047984037892) (lf 12483584058) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9224218816401005428890) (lf 864777994974527518) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272277) (lf 140753058463827) (lf 15101272277) (lf 15101272277))) (node (node (lf 79791760605869320014209028) (lf 3457327) (lf 8707718976887310499876) (lf 79791760605869320014209028)) (node (lf 128105521160329) (lf 1080987068958376032) (lf 128105521160329) (lf 128105521160329)) (node (lf 869299194305118384) (lf 123156845821996) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925283) (lf 8560145008904202862600) (lf 1925283) (lf 1925283))) (node (node (lf 927820697673220230) (lf 3318163) (lf 1153052357899960362) (lf 927820697673220230)) (node (lf 34637770743823) (lf 927820693310636048) (lf 34637770743823) (lf 34637770743823)) (node (lf 7181295691) (lf 113261912113206) (lf 7181295691) (lf 7181295691)) (node (lf 7449960491) (lf 1062946276330831884) (lf 7449960491) (lf 7449960491))) (node (node (lf 31337759301641) (lf 10939924496) (lf 9002893916859104002108) (lf 31337759301641)) (node (lf 93696104730989123407757334) (lf 7822284261949826400280) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178595473) (lf 1080966172667117626) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507191877809) (lf 96766955749396) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1597579) (lf 3514795) (lf 129756331606096) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 15033720928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592315) (lf 1080950780041494558) (lf 4362592315) (lf 4362592315)) (node (lf 2056413) (lf 8781289765007005958152) (lf 2056413) (lf 2056413))) (node (node (lf 110512261243017) (lf 3244349) (lf 6789194543922755797030) (lf 110512261243017)) (node (lf 1053944578930204834) (lf 711647911062257680) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 97926681115941660810297348) (lf 927836086473424940) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 936826793187459084) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035389090457605750796) (lf 3342697) (lf 8707718983484380266544) (lf 10035389090457605750796)) (node (lf 35737416622097) (lf 6862900447727854010392) (lf 35737416622097) (lf 35737416622097)) (node (lf 100344827939109294114947084) (lf 116561118134336) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315497005) (lf 1071984262045827084) (lf 7315497005) (lf 7315497005))) (node (node (lf 972878684850667668) (lf 878307490654584856) (lf 1153049060707205182) (lf 972878684850667668)) (node (lf 9076653869361651925142) (lf 1080947481506611224) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1744981) (lf 8265096213702441074752) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 130852890460196) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11074084997) (lf 3522833) (lf 8560036937906308562980) (lf 11074084997)) (node (lf 31338833174537) (lf 1080963977066709046) (lf 31338833174537) (lf 31338833174537)) (node (lf 4228243487) (lf 123156577386536) (lf 4228243487) (lf 4228243487)) (node (lf 1843421) (lf 6125057697579801018376) (lf 1843421) (lf 1843421))) (node (node (lf 13624500363) (lf 3162439) (lf 6567833617236861780010) (lf 13624500363)) (node (lf 26941055082509) (lf 7600833256674315042832) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893165191) (lf 16107044910) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 15972810764) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403094675) (lf 3391859) (lf 9003074054247129382960) (lf 10403094675)) (node (lf 97318390276241) (lf 7379472332187444281368) (lf 97318390276241) (lf 97318390276241)) (node (lf 8781650092566125297806) (lf 123159127523406) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 7674584203072756809742) (lf 7449731119) (lf 7449731119))) (node (node (lf 12684845205) (lf 1080971123556745246) (lf 1153049061915164752) (lf 12684845205)) (node (lf 11511308765289750265880) (lf 8855211861385427648542) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 729111) (lf 1080987063388209228) (lf 729111) (lf 729111)) (node (lf 16443539668) (lf 103365502009386) (lf 16443539668) (lf 16443539668)))) (node (node (node (lf 10134610055) (lf 3178789) (lf 6936768495413189017636) (lf 10134610055)) (node (lf 128104447402149) (lf 107215269593152) (lf 128104447402149) (lf 128104447402149)) (node (lf 11806208975238779568176) (lf 1008898681950797864) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1153045214564942032) (lf 6936768480020026228744) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 43432789811215) (lf 3457359) (lf 8560136020396645777450) (lf 43432789811215)) (node (lf 846773498580123812) (lf 131951059927056) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 119311039013061) (lf 954868679756480558) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751456828358694338600) (lf 1062940778772611084) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2080579607) (lf 3473789) (lf 8707718987882426777656) (lf 2080579607)) (node (lf 63225878437907) (lf 109961363914776) (lf 63225878437907) (lf 63225878437907)) (node (lf 44535388905489) (lf 900819989085880374) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722695761) (lf 8707655914397899292686) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 999886538786652302) (lf 1335342) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 33539064422427) (lf 113260301500446) (lf 33539064422427) (lf 33539064422427)) (node (lf 1826967) (lf 14161412144) (lf 1826967) (lf 1826967)) (node (lf 13872496543863466164280) (lf 134152230699056) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248944352) (lf 114361960628286) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 12885450816) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094124077) (lf 900806791993557022) (lf 4094124077) (lf 4094124077)) (node (lf 15101272217) (lf 639585914816921608) (lf 15101272217) (lf 15101272217))) (node (node (lf 92919001325703) (lf 3195187) (lf 8707800041680603316260) (lf 92919001325703)) (node (lf 8560118005452542083208) (lf 684626311284719632) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1153027620096901296) (lf 7379517379178834346028) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876069) (lf 8707908112678497615880) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 3473761) (lf 9002812845468741419056) (lf 1187857)) (node (lf 61027123585063) (lf 8265069165716397735952) (lf 61027123585063) (lf 61027123585063)) (node (lf 1053955576127045770) (lf 12214796342) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726059) (lf 1044936275599491084) (lf 15906726059) (lf 15906726059))) (node (node (lf 10330573028832560988180) (lf 878307490117713936) (lf 1153035866433257532) (lf 10330573028832560988180)) (node (lf 135802102669491) (lf 7822320290746845429784) (lf 135802102669491) (lf 135802102669491)) (node (lf 132506252353681) (lf 954865383637680186) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419347153) (lf 1153018271562596372) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 1089541) (lf 3227913) (lf 129757942218856) (lf 1089541)) (node (lf 1035927981128999074) (lf 16107724912) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 35738356146207) (lf 819747494782418984) (lf 35738356146207) (lf 35738356146207)) (node (lf 1728667) (lf 96766150443016) (lf 1728667) (lf 1728667))) (node (node (lf 7379454317793297612932) (lf 3408193) (lf 7010591501604692099110) (lf 7379454317793297612932)) (node (lf 1417261) (lf 756683905322778640) (lf 1417261) (lf 1417261)) (node (lf 125907571875973) (lf 927836089292013612) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676933) (lf 9932275724) (lf 15906676933) (lf 15906676933))) (node (node (lf 114908697059465) (lf 3342701) (lf 7674728336952530599984) (lf 114908697059465)) (node (lf 26941055115281) (lf 7600770210677578252312) (lf 26941055115281) (lf 26941055115281)) (node (lf 61028197523471) (lf 13422395464) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080994218402152620) (lf 140753326931980) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 2080595987) (lf 1080971123154092056) (lf 1153052359242137662) (lf 2080595987)) (node (lf 1515577) (lf 7084306415907579953182) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 1080973869248512072) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315699) (lf 96768163708966) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 13221798021) (lf 3375385) (lf 6567806592340562624548) (lf 13221798021)) (node (lf 26940786647049) (lf 107214866579514) (lf 26940786647049) (lf 26940786647049)) (node (lf 105015911309471) (lf 7600878305864728363048) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826975) (lf 8560027915313891016712) (lf 1826975) (lf 1826975))) (node (node (lf 42332338626565) (lf 3408201) (lf 8560081977201117233194) (lf 42332338626565)) (node (lf 59926672416781) (lf 819734300642885648) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259986953) (lf 100060658843694) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 792723697592205324) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 3408249) (lf 1153055656837546032) (lf 1220629)) (node (lf 132503030833297) (lf 10200924184) (lf 132503030833297) (lf 132503030833297)) (node (lf 44535523156041) (lf 131955623329876) (lf 44535523156041) (lf 44535523156041)) (node (lf 131957436268774) (lf 6272640660667535507470) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 120958896783508) (lf 13087604776) (lf 8781713156148537688168) (lf 120958896783508)) (node (lf 106115288604825) (lf 837756396002197534) (lf 106115288604825) (lf 106115288604825)) (node (lf 974919) (lf 954876378753957966) (lf 974919) (lf 974919)) (node (lf 8121147495) (lf 129753781469226) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 9002803831672416895012) (lf 13356032135)) (node (lf 101716168335497) (lf 1008916280780783688) (lf 101716168335497) (lf 101716168335497)) (node (lf 1441187619047669808) (lf 1008898683561574440) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 106994141370981130044981282) (lf 8560081958509419560968) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43433863667727) (lf 3375445) (lf 9002866885365735079978) (lf 43433863667727)) (node (lf 1062952877763674276) (lf 8855256889685120040976) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595131529) (lf 123151745384494) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388457) (lf 855777391849848844) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3691241495) (lf 3383707) (lf 1153035866164822072) (lf 3691241495)) (node (lf 133603213631667) (lf 123155503644696) (lf 133603213631667) (lf 133603213631667)) (node (lf 62128917192777) (lf 8265096208204882935862) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 8707745986390446866446) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 8191210140077751713934) (lf 107215269134382) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11584834534455803985946) (lf 10604183582) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9076798002143725928598) (lf 15839420524) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846315707) (lf 129754318340146) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1335429) (lf 141303352131776) (lf 134153170223166) (lf 1335429)) (node (lf 1026913085091496068) (lf 622627) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953559227) (lf 900806794946347038) (lf 12953559227) (lf 12953559227)) (node (lf 761883) (lf 882780298318807048) (lf 761883) (lf 761883))) (node (node (lf 92918464454789) (lf 3424567) (lf 1153049058962374692) (lf 92918464454789)) (node (lf 32438747504683) (lf 8264825971336519286800) (lf 32438747504683) (lf 32438747504683)) (node (lf 1614019) (lf 7379535393577343860780) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 9003074032256896827400) (lf 7047258149) (lf 7047258149))) (node (node (lf 26939175854089) (lf 3162467) (lf 1153022671488221232) (lf 26939175854089)) (node (lf 1450033) (lf 8855446040869469945872) (lf 1450033) (lf 1450033)) (node (lf 42336231399437) (lf 113262180548666) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250155) (lf 140750105313292) (lf 16846250155) (lf 16846250155))) (node (node (lf 84122774184073) (lf 1080971122617221136) (lf 8781713131959281877052) (lf 84122774184073)) (node (lf 101717107859607) (lf 1080947480969445400) (lf 101717107859607) (lf 101717107859607)) (node (lf 1080987069898621072) (lf 7600959383852160712768) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419314353) (lf 96768029491236) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 4630585349) (lf 3195149) (lf 130857722298476) (lf 4630585349)) (node (lf 1384489) (lf 1597560) (lf 1384489) (lf 1384489)) (node (lf 34638576148511) (lf 92367030173736) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810525) (lf 104462731952136) (lf 1810525) (lf 1810525))) (node (node (lf 1006739467) (lf 3522881) (lf 8560145025396877279270) (lf 1006739467)) (node (lf 59926672416811) (lf 756683907336044560) (lf 59926672416811) (lf 59926672416811)) (node (lf 1026937276495052932) (lf 12214255662) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 11811553292) (lf 15369543845) (lf 15369543845))) (node (node (lf 114358941237384) (lf 3342703) (lf 8560226095687728234544) (lf 114358941237384)) (node (lf 35737416572945) (lf 711652312061558808) (lf 35737416572945) (lf 35737416572945)) (node (lf 12322920481182758518798) (lf 131954818023496) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1957999) (lf 96766553096206) (lf 1957999) (lf 1957999))) (node (node (lf 1269907) (lf 10603749406) (lf 8707908145663846449220) (lf 1269907)) (node (lf 66524279136297) (lf 8855193846986918133790) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003002018649834406084) (lf 8855392028460266979400) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121131093) (lf 114360350015526) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 2617319431) (lf 3490073) (lf 7674611236765148987428) (lf 2617319431)) (node (lf 57727112224777) (lf 900825489529700416) (lf 57727112224777) (lf 57727112224777)) (node (lf 105565935583390) (lf 7379562412976084877352) (lf 105565935583390) (lf 105565935583390)) (node (lf 193520556802136) (lf 6494001586253917896712) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 81000834017446539126980612) (lf 3539273) (lf 6936777505910978658346) (lf 81000834017446539126980612)) (node (lf 59927477723149) (lf 100065222246416) (lf 59927477723149) (lf 59927477723149)) (node (lf 57729796874249) (lf 100063611633710) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642341) (lf 936838887815544844) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10268876947) (lf 3506553) (lf 8707691962986127622194) (lf 10268876947)) (node (lf 132504104607889) (lf 927825091356901400) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750412361) (lf 16107110512) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407344877774) (lf 7674611224670521081870) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1302559) (lf 94568939110444) (lf 1153055660595642472) (lf 1302559)) (node (lf 101717040758936) (lf 954849988058660894) (lf 101717040758936) (lf 101717040758936)) (node (lf 1777875) (lf 1008922872817385556) (lf 1777875) (lf 1777875)) (node (lf 974951) (lf 101166881374256) (lf 974951) (lf 974951)))) (node (node (node (lf 13745036271621) (lf 3227943) (lf 8560118002699601379364) (lf 13745036271621)) (node (lf 97318121808009) (lf 116561319460940) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197744829) (lf 94566053429292) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876163) (lf 8560117987306438590472) (lf 1876163) (lf 1876163))) (node (node (lf 113809185431691) (lf 3490133) (lf 8707800044979138199594) (lf 113809185431691)) (node (lf 26941189349391) (lf 7379562399781945344016) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560226109437932765320) (lf 1080980466318344238) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992019110461608) (lf 1071950177184858124) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 12282175639) (lf 3506559) (lf 1153049060304551992) (lf 12282175639)) (node (lf 1089973376418857106) (lf 7822239225953552613400) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 101553901350691461298487312) (lf 864793388137316410) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 141303419363565) (lf 8707800029585975410702) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 417827) (lf 131952334995502) (lf 417827) (lf 417827)) (node (lf 138001394393259) (lf 8264961087021922041886) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901717) (lf 1004393987374891044) (lf 8120901717) (lf 8120901717)) (node (lf 7852499005) (lf 114361557975096) (lf 7852499005) (lf 7852499005))))) (node (node (node (node (lf 1335431) (lf 3260675) (lf 129755526299716) (lf 1335431)) (node (lf 56628540203047) (lf 13826023502) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564735) (lf 8265096195010743402526) (lf 1564735) (lf 1564735)) (node (lf 1558296054108602394) (lf 78074452492296) (lf 1558296054108602394) (lf 1558296054108602394))) (node (node (lf 110512261111941) (lf 3359035) (lf 1153055656032239652) (lf 110512261111941)) (node (lf 90068884532266470469812234) (lf 711647909048991760) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 46734412161093) (lf 837764096744439852) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 9529573388) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361882121) (lf 3178857) (lf 8560136023695180660784) (lf 44531361882121)) (node (lf 62125695688749) (lf 6346391613663047041048) (lf 62125695688749) (lf 62125695688749)) (node (lf 51132458639373) (lf 12483231802) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194637) (lf 1062963868517138444) (lf 7584194637) (lf 7584194637))) (node (node (lf 119309428007061) (lf 107212584632344) (lf 1153055657642852412) (lf 119309428007061)) (node (lf 105015642742935) (lf 8855392002071987912728) (lf 105015642742935) (lf 105015642742935)) (node (lf 1745107) (lf 1008911876090331200) (lf 1745107) (lf 1745107)) (node (lf 9445818464106941382832) (lf 107763145932836) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 2483200005) (lf 3293455) (lf 17181818990) (lf 2483200005)) (node (lf 57727112241189) (lf 878307492667850806) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228341791) (lf 109962437656616) (lf 4228341791) (lf 4228341791)) (node (lf 6241820749) (lf 129751499767816) (lf 6241820749) (lf 6241820749))) (node (node (lf 10403045515) (lf 3227973) (lf 8707908129171172032550) (lf 10403045515)) (node (lf 33538124898317) (lf 94567664025616) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893181639) (lf 622638) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 13153894412) (lf 7047274535) (lf 7047274535))) (node (node (lf 114361021636744) (lf 3457393) (lf 1153035865627951152) (lf 114361021636744)) (node (lf 91880723694654925561987088) (lf 756688308335345688) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 131405666967695) (lf 15033172044) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584210991) (lf 130851414065166) (lf 7584210991) (lf 7584210991))) (node (node (lf 10671579275) (lf 900827138461597726) (lf 9003083072441500418116) (lf 10671579275)) (node (lf 66524816023577) (lf 7379472335485979164702) (lf 66524816023577) (lf 66524816023577)) (node (lf 9003002017000365523092) (lf 1080977167783411788) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443654372) (lf 17181229094) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 9597689991) (lf 3440927) (lf 9002776810074652622884) (lf 9597689991)) (node (lf 57728185999369) (lf 927848738507571264) (lf 57728185999369) (lf 57728185999369)) (node (lf 35738356260921) (lf 900812289551695912) (lf 35738356260921) (lf 35738356260921)) (node (lf 141302345441489) (lf 1153012773199069192) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1171471) (lf 3490125) (lf 7010591503803715354666) (lf 1171471)) (node (lf 130303739125925) (lf 9664299024) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135754527527676485861384) (lf 954865381221548078) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 1098968476816801804) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117108257235077) (lf 3375485) (lf 8707908135768241799218) (lf 117108257235077)) (node (lf 1080969475564863632) (lf 83570937151512) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53331750412305) (lf 7379562420672666271798) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946225) (lf 6567833601843698991118) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1288063580368977934) (lf 107213927055404) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 34638710399019) (lf 102265185058846) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777815) (lf 1004393985495842824) (lf 1777815) (lf 1777815)) (node (lf 135805928259766) (lf 114361021104176) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 40134926082057) (lf 3162411) (lf 8560136017098110894116) (lf 40134926082057)) (node (lf 128104447385737) (lf 1080977171206242382) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115557171377) (lf 109962706092076) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892547) (lf 1153022668803866632) (lf 1892547) (lf 1892547))) (node (node (lf 113810124955787) (lf 3490135) (lf 1153049059365027882) (lf 113810124955787)) (node (lf 61027123601455) (lf 900799095412162576) (lf 61027123601455) (lf 61027123601455)) (node (lf 1663051) (lf 102266795671606) (lf 1663051) (lf 1663051)) (node (lf 1080992018976014504) (lf 846773490995822604) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 12282224791) (lf 878288798419763216) (lf 1153055657374416952) (lf 12282224791)) (node (lf 31339772796967) (lf 837753101628162072) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178595529) (lf 7600959380553625829434) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074449) (lf 8781713106670514438158) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1466531) (lf 12215148598) (lf 1466531) (lf 1466531)) (node (lf 7010609527555859234970) (lf 8264979101420431556638) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510288921) (lf 1099000917376532542) (lf 6510288921) (lf 6510288921)) (node (lf 208914457788476) (lf 134152767569976) (lf 208914457788476) (lf 208914457788476)))))) (node (node (node (node (node (lf 90119) (lf 210014640652350) (lf 134153036005436) (lf 90119)) (node (lf 10773348921001831055364) (lf 13087752250) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1548349) (lf 7600923336363444011038) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 1099008065611399276) (lf 14564368585) (lf 14564368585))) (node (node (lf 84122371432583) (lf 3178801) (lf 7674728330355460833316) (lf 84122371432583)) (node (lf 6789194545579406164104) (lf 123158389522528) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1153027620231151800) (lf 131952938975276) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 9002866866674037407752) (lf 1990851) (lf 1990851))) (node (node (lf 927828394321764490) (lf 3375457) (lf 1153055656434892842) (lf 927828394321764490)) (node (lf 61027123585067) (lf 1008885487811264528) (lf 61027123585067) (lf 61027123585067)) (node (lf 15772278987) (lf 116560447045686) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 1071953475719790604) (lf 16040960235) (lf 16040960235))) (node (node (lf 31337759285257) (lf 9664225296) (lf 1153029269363392572) (lf 31337759285257)) (node (lf 105015777091763) (lf 8855301930079440338968) (lf 105015777091763) (lf 105015777091763)) (node (lf 132506252353737) (lf 102262635069498) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347177) (lf 114359142055956) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1335443) (lf 3547567) (lf 130855843250256) (lf 1335443)) (node (lf 100616656707719) (lf 15033172035) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738356211759) (lf 94569274638376) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810587) (lf 90169080578056) (lf 1810587) (lf 1810587))) (node (node (lf 6198790635083801870468) (lf 3277117) (lf 8560081975002093977638) (lf 6198790635083801870468)) (node (lf 1053936882281627786) (lf 8264852992934283558928) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 97926681115943859833552900) (lf 1080958476085723180) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 1044913185854963724) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035389090457605750792) (lf 3178861) (lf 8781505959779352690736) (lf 10035389090457605750792)) (node (lf 62126769446959) (lf 7084261376612771282968) (lf 62126769446959) (lf 62126769446959)) (node (lf 100344827939109294114897932) (lf 123158187999296) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016382146554406048989228) (lf 140753058463756) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 972878684850667656) (lf 107212584878104) (lf 9003074061943710777406) (lf 972878684850667656)) (node (lf 9076626847213796245654) (lf 756691601904173086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 954868682172563520) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 134151425392676) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 13221568645) (lf 3178773) (lf 8707610890496253411364) (lf 13221568645)) (node (lf 57728185999399) (lf 1080971125167358006) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115691405495) (lf 131952670539816) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810645) (lf 6493992579054663139336) (lf 1810645) (lf 1810645))) (node (node (lf 909820593553129611) (lf 3293511) (lf 6789194546121779052586) (lf 909820593553129611)) (node (lf 59926672416805) (lf 8855211853688846254096) (lf 59926672416805) (lf 59926672416805)) (node (lf 8486430125394151096454) (lf 983086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 16375513100) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013707411) (lf 3178869) (lf 1153051258790969392) (lf 12013707411)) (node (lf 132503030833321) (lf 774702703892070424) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092566125265038) (lf 131955220676686) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110620845065368920025317422) (lf 8560027918612425900046) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14832607381) (lf 107212987891742) (lf 1153051260938453072) (lf 14832607381)) (node (lf 106115288719529) (lf 774706005379743774) (lf 106115288719529) (lf 106115288719529)) (node (lf 680007) (lf 123153356161100) (lf 680007) (lf 680007)) (node (lf 2023543) (lf 104465013653546) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11208351879) (lf 3195173) (lf 7010555471708161441828) (lf 11208351879)) (node (lf 101716705222823) (lf 109964249628744) (lf 101716705222823) (lf 101716705222823)) (node (lf 11806208975238779568176) (lf 1080956277062467624) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1153045214564909264) (lf 7010555456314998652936) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 43433863553039) (lf 3490127) (lf 8707709972986590625834) (lf 43433863553039)) (node (lf 8707709976289488486564) (lf 9664659472) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035269) (lf 105561169854510) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 792726996127137804) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3691192343) (lf 3506557) (lf 9002866893062316474424) (lf 3691192343)) (node (lf 11289920813158002606098) (lf 10201169944) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62128917192781) (lf 100063611813942) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695729) (lf 8781451897892126474254) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 999903581552459926) (lf 548910) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 34638576115755) (lf 116558836432926) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023623) (lf 12751364158) (lf 2023623) (lf 2023623)) (node (lf 13872496543863466033208) (lf 17181311024) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 1106053) (lf 17248944320) (lf 127556100358206) (lf 1106053)) (node (lf 774711505958748292) (lf 13087801408) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4362575917) (lf 7822320294045380313118) (lf 4362575917) (lf 4362575917)) (node (lf 14564270233) (lf 9126903816) (lf 14564270233) (lf 14564270233))) (node (node (lf 110511187370119) (lf 3227955) (lf 8781587017975575740452) (lf 110511187370119)) (node (lf 8560118009301034123400) (lf 83572547584016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1597507) (lf 7600878308063751618604) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 8781695088973470040072) (lf 7315726437) (lf 7315726437))) (node (node (lf 9346855575561) (lf 3490145) (lf 8560118009296671146032) (lf 9346855575561)) (node (lf 61026049777679) (lf 8855364976076177129488) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921925) (lf 105565599039546) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846282987) (lf 1062950674377408524) (lf 16846282987) (lf 16846282987))) (node (node (lf 84628054252196339615170568) (lf 900827137522073616) (lf 8707908141265799938108) (lf 84628054252196339615170568)) (node (lf 105015777091751) (lf 8855337958876459368472) (lf 105015777091751) (lf 105015777091751)) (node (lf 1080987069898670280) (lf 1008908579166224442) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419347121) (lf 8707908119275567382548) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 872488965) (lf 3293449) (lf 130857453863016) (lf 872488965)) (node (lf 1035920284480454790) (lf 983075) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4362592303) (lf 837761893560336424) (lf 4362592303) (lf 4362592303)) (node (lf 1663131) (lf 97865662087176) (lf 1663131) (lf 1663131))) (node (node (lf 7379454317793767399558) (lf 3440961) (lf 8560118003799113007142) (lf 7379454317793767399558)) (node (lf 26941055131685) (lf 92368640737296) (lf 26941055131685) (lf 26941055131685)) (node (lf 1026937276696404162) (lf 8855392013067104190508) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906676901) (lf 11006148620) (lf 15906676901) (lf 15906676901))) (node (node (lf 114910844559503) (lf 3162479) (lf 8560172052492199690288) (lf 114910844559503)) (node (lf 35737416605713) (lf 7822131139562495524888) (lf 35737416605713) (lf 35737416605713)) (node (lf 12322920481182758551622) (lf 113263120072776) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 131957302050988) (lf 140753461166092) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 2080595979) (lf 107212585238552) (lf 1153055657777070142) (lf 2080595979)) (node (lf 35737953558553) (lf 7379454321087469649950) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311307415701) (lf 109959216463944) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 101166210285606) (lf 2007157) (lf 2007157)))) (node (node (node (lf 882795696851320965) (lf 3408153) (lf 6789167521225479897124) (lf 882795696851320965)) (node (lf 57727649128485) (lf 954870335869190202) (lf 57727649128485) (lf 57727649128485)) (node (lf 864796144299327646) (lf 819747499211669544) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843297) (lf 8707601867903835865096) (lf 1843297) (lf 1843297))) (node (node (lf 42334217707533) (lf 3424585) (lf 8707655929791062081578) (lf 42334217707533)) (node (lf 33538124849165) (lf 864770297587679248) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729796874309) (lf 927841584031383598) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 828752495148040204) (lf 15503777959) (lf 15503777959))) (node (node (lf 46730922074117) (lf 3424633) (lf 6936804531906789441586) (lf 46730922074117)) (node (lf 106114751733905) (lf 819738698689396760) (lf 106114751733905) (lf 106114751733905)) (node (lf 53331750412365) (lf 14228062292) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080995317913796814) (lf 6936723447322287325198) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14765490330) (lf 864783491928686632) (lf 9003074085033454960744) (lf 14765490330)) (node (lf 864792845495894168) (lf 864777994169073694) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 581655) (lf 8855446074954330406990) (lf 581655) (lf 581655)) (node (lf 8121147447) (lf 134151828045866) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 7305658333200028598407) (lf 3326245) (lf 1153018272636338212) (lf 7305658333200028598407)) (node (lf 128105521160359) (lf 1080973874818842696) (lf 128105521160359) (lf 128105521160359)) (node (lf 1441187618913452080) (lf 11543101484) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892581) (lf 1153018270757289992) (lf 1892581) (lf 1892581))) (node (node (lf 81604190059559036492267526) (lf 3391829) (lf 1153025969620500522) (lf 81604190059559036492267526)) (node (lf 1062952877965025444) (lf 819734305072136208) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 128107132035209) (lf 8053686318) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 936842186350477324) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10268893331) (lf 3408255) (lf 8707908139066776682552) (lf 10268893331)) (node (lf 837769598262853778) (lf 131951596797976) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53331750363153) (lf 8855392018564662329398) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577312605488510795824) (lf 9002893891570336563214) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 303139) (lf 109964249595950) (lf 303139) (lf 303139)) (node (lf 105016045559979) (lf 6863008537417445982238) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777753) (lf 16376291444) (lf 1777753) (lf 1777753)) (node (lf 16846250171) (lf 17181327410) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1597573) (lf 141303352131776) (lf 17181425726) (lf 1597573)) (node (lf 1026915284114751620) (lf 1335372) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12685107373) (lf 1008893184392658974) (lf 12685107373) (lf 12685107373)) (node (lf 680011) (lf 1044909887320064008) (lf 680011) (lf 680011))) (node (node (lf 110510650499205) (lf 3506487) (lf 8781713118765142343716) (lf 110510650499205)) (node (lf 25841543503883) (lf 8855121781696298680336) (lf 25841543503883) (lf 25841543503883)) (node (lf 1630403) (lf 837764093791649836) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1153051256106614792) (lf 7852630117) (lf 7852630117))) (node (node (lf 44531361898505) (lf 3195235) (lf 7010609521500759752752) (lf 44531361898505)) (node (lf 26941189365801) (lf 1008885489422041104) (lf 26941189365801) (lf 26941189365801)) (node (lf 59928820162629) (lf 116560715481146) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 1062957271447273484) (lf 15772246187) (lf 15772246187))) (node (node (lf 101715094462613) (lf 89619862323216) (lf 9003074060844199149628) (lf 101715094462613)) (node (lf 135802102669479) (lf 83570937397272) (lf 135802102669479) (lf 135802102669479)) (node (lf 696403) (lf 7822320312737077985344) (lf 696403) (lf 696403)) (node (lf 132506789224625) (lf 101166076067876) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1409392645) (lf 3244301) (lf 134156257230956) (lf 1409392645)) (node (lf 26940786663461) (lf 878304194132918326) (lf 26940786663461) (lf 26940786663461)) (node (lf 4228341815) (lf 100066832859176) (lf 4228341815) (lf 4228341815)) (node (lf 6510321749) (lf 107761266884616) (lf 6510321749) (lf 6510321749))) (node (node (lf 2885787659) (lf 3547567) (lf 9002866883166711824422) (lf 2885787659)) (node (lf 33538124898341) (lf 7600815242275805528080) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302198343) (lf 12482723886) (lf 5302198343) (lf 5302198343)) (node (lf 9003074085041038983332) (lf 12348489740) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 936845489248256136) (lf 3375473) (lf 8707800048277673082928) (lf 936845489248256136)) (node (lf 62126769446953) (lf 756688303369289752) (lf 62126769446953) (lf 62126769446953)) (node (lf 12322920480632667160590) (lf 13422755912) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129856929871) (lf 104463134605326) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1269899) (lf 13087522846) (lf 1153049061109858372) (lf 1269899)) (node (lf 66524279136281) (lf 756691606870229022) (lf 66524279136281) (lf 66524279136281)) (node (lf 8117540287063797563540) (lf 954873080219074632) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852564565) (lf 127554489745446) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 2617368583) (lf 3522841) (lf 8560054952304818077732) (lf 2617368583)) (node (lf 31339370061833) (lf 900827140743299136) (lf 31339370061833) (lf 31339370061833)) (node (lf 105565935550622) (lf 7600923341861002149928) (lf 105565935550622) (lf 105565935550622)) (node (lf 193520556802128) (lf 6789149491433807593480) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 9887797121270329483274) (lf 3375437) (lf 8707664936990316838954) (lf 9887797121270329483274)) (node (lf 97318390292645) (lf 102264245534736) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135754527527676485877828) (lf 864793387331960878) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500738633) (lf 1044925280483049484) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14295408787) (lf 3539321) (lf 8707709977384637136946) (lf 14295408787)) (node (lf 864788446778294416) (lf 954846689523777560) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 62127843434569) (lf 7084387493895012302902) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 8560054940210190172174) (lf 1974385) (lf 1974385))) (node (node (lf 1288046537603203086) (lf 107213926809644) (lf 1153052362329145452) (lf 1288046537603203086)) (node (lf 105565532782744) (lf 1008893184392413214) (lf 105565532782744) (lf 105565532782744)) (node (lf 1827033) (lf 1080980466855444564) (lf 1827033) (lf 1827033)) (node (lf 974903) (lf 103365904662576) (lf 974903) (lf 974903)))) (node (node (node (lf 22541666230281) (lf 3260711) (lf 8707691955289546227748) (lf 22541666230281)) (node (lf 128104984289445) (lf 123158389325900) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115691389105) (lf 100067101294636) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876131) (lf 8707691939896383438856) (lf 1876131) (lf 1876131))) (node (node (lf 87420906365063) (lf 3359063) (lf 8781587021274110623786) (lf 87420906365063)) (node (lf 61026184060971) (lf 864770298393133072) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262138234951729288) (lf 116556286296110) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8855486620552901755048) (lf 1098971775351734284) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10671546515) (lf 3539327) (lf 9003074058645175894072) (lf 10671546515)) (node (lf 8929061901273685835922) (lf 8264961083723387158552) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 101553901350691461298454544) (lf 7600923351756606799930) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192107217) (lf 8781587005880947834894) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1351843) (lf 131954482479150) (lf 1351843) (lf 1351843)) (node (lf 105015911276715) (lf 819742001653530654) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385241) (lf 1004399484933111844) (lf 5973385241) (lf 5973385241)) (node (lf 208914994790492) (lf 127555697705016) (lf 208914994790492) (lf 208914994790492))))) (node (node (node (node (lf 1597575) (lf 3293443) (lf 134153572876356) (lf 1597575)) (node (lf 88859811120685952419553314) (lf 14228414548) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356244535) (lf 8855392005370522796062) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827037) (lf 6493893499862860808200) (lf 1827037) (lf 1827037))) (node (node (lf 92919001391241) (lf 3391803) (lf 6494019617145101828134) (lf 92919001391241)) (node (lf 102815948431499) (lf 86871082516496) (lf 102815948431499) (lf 102815948431499)) (node (lf 55531042086981) (lf 900814488574951468) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 738668406630367244) (lf 7852564517) (lf 7852564517))) (node (node (lf 44533509398541) (lf 3211625) (lf 8707709976285125509168) (lf 44533509398541)) (node (lf 35737416622121) (lf 711652307095502872) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928551661581) (lf 109964048269376) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194605) (lf 1071971067906097164) (lf 7584194605) (lf 7584194605))) (node (node (lf 119309428007049) (lf 10939990040) (lf 8707746012778725933118) (lf 119309428007049)) (node (lf 135802505322663) (lf 954846691940007960) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728707) (lf 1080969471202000960) (lf 1728707) (lf 1728707)) (node (lf 1990771) (lf 114360215797796) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630683653) (lf 3375377) (lf 17181868148) (lf 4630683653)) (node (lf 31339370061863) (lf 107214598144054) (lf 31339370061863) (lf 31339370061863)) (node (lf 34638307647519) (lf 11274911784) (lf 34638307647519) (lf 34638307647519)) (node (lf 761941) (lf 130851011411976) (lf 761941) (lf 761941))) (node (node (lf 11476787339) (lf 3260741) (lf 1153049059096592422) (lf 11476787339)) (node (lf 59927477723179) (lf 6715389541134645952528) (lf 59927477723179) (lf 59927477723179)) (node (lf 15503794375) (lf 13825065006) (lf 15503794375) (lf 15503794375)) (node (lf 7449927751) (lf 13959299084) (lf 7449927751) (lf 7449927751))) (node (node (lf 1204243) (lf 3482023) (lf 8707908134668730171440) (lf 1204243)) (node (lf 91882494649641645491191848) (lf 774702701878804504) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 113813078204559) (lf 16107044940) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856700463) (lf 134149948997646) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12550660251) (lf 107212987531294) (lf 1153052359644790852) (lf 12550660251)) (node (lf 66524279021593) (lf 774706002426953758) (lf 66524279021593) (lf 66524279021593)) (node (lf 729171) (lf 113257751363660) (lf 729171) (lf 729171)) (node (lf 16443654356) (lf 96768432144426) (lf 16443654356) (lf 16443654356)))) (node (node (node (lf 10134560903) (lf 3473695) (lf 1153014974101405732) (lf 10134560903)) (node (lf 97318121824421) (lf 954870336271843392) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356260913) (lf 7822320299542938452008) (lf 35738356260913) (lf 35738356260913)) (node (lf 9445746397716005191888) (lf 6494019600652427411464) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 17043571204107) (lf 3359055) (lf 8560118005998136262698) (lf 17043571204107)) (node (lf 103915728511141) (lf 113259361976336) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455614661) (lf 102262634922030) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 140748494503948) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14295408773) (lf 3391869) (lf 7010609525898806263864) (lf 14295408773)) (node (lf 1080969475564830864) (lf 100065759117336) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 62127843434513) (lf 7600923349557583544374) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856913489) (lf 6789194530728616263694) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10551816850382935736334) (lf 927836092177694764) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 34638710399003) (lf 105563719991326) (lf 34638710399003) (lf 34638710399003)) (node (lf 1728711) (lf 1004399483054063624) (lf 1728711) (lf 1728711)) (node (lf 66528440295481) (lf 127555160834096) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 79791760605864921497911300) (lf 3195179) (lf 8707709969688055742500) (lf 79791760605864921497911300)) (node (lf 101716705222793) (lf 1008922877850550356) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197728441) (lf 11543347244) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892515) (lf 7231970428395444469768) (lf 1892515) (lf 1892515))) (node (node (lf 113810124955783) (lf 3359067) (lf 8781713122063677227050) (lf 113810124955783)) (node (lf 34637770743847) (lf 8265042144118633463824) (lf 34637770743847) (lf 34637770743847)) (node (lf 5302231115) (lf 105565330604086) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 855780690384781324) (lf 1925227) (lf 1925227))) (node (node (lf 12282159239) (lf 878296495001272336) (lf 8560145037491505184828) (lf 12282159239)) (node (lf 34638441930791) (lf 7379562404179991855128) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858284177) (lf 900822188109135930) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192074417) (lf 1153051256509267982) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1351717) (lf 12214362166) (lf 1351717) (lf 1351717)) (node (lf 9224227824150620029098) (lf 8855274911780210950174) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901705) (lf 1062957271447396420) (lf 8120901705) (lf 8120901705)) (node (lf 1711431637323710524) (lf 17181376568) (lf 1711431637323710524) (lf 1711431637323710524)))))) (node (node (node (node (node (lf 548871) (lf 210014640652350) (lf 17181409340) (lf 548871)) (node (lf 10773348923200854310916) (lf 12885426211) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738222026797) (lf 7822284265248361283614) (lf 35738222026797) (lf 35738222026797)) (node (lf 14564368537) (lf 140753327874156) (lf 14564368537) (lf 14564368537))) (node (node (lf 92918464454791) (lf 3211569) (lf 8707745998485074772004) (lf 92918464454791)) (node (lf 8560118009301034123428) (lf 131954482544752) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1153027620231151792) (lf 11543707692) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990819) (lf 8707745983091911983112) (lf 1990819) (lf 1990819))) (node (node (lf 927828394321764486) (lf 3408225) (lf 7674647272159237783600) (lf 927828394321764486)) (node (lf 61026049810447) (lf 1080943082922934288) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893197963) (lf 123157516910646) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 1098975073886666764) (lf 16846266603) (lf 16846266603))) (node (node (lf 10330428896601853558792) (lf 13087408144) (lf 8707800054874742849596) (lf 10330428896601853558792)) (node (lf 101717107957927) (lf 864774699392434200) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085524113) (lf 927843785873408058) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507057856721) (lf 129752305074196) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1597587) (lf 3178761) (lf 134154378182736) (lf 1597587)) (node (lf 127005875298439) (lf 15033983072) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738356211743) (lf 774711502937882664) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826971) (lf 91268592222216) (lf 1826971) (lf 1826971))) (node (node (lf 7379382255801213173892) (lf 3350935) (lf 1153018272770555942) (lf 7379382255801213173892)) (node (lf 8633913990596238000266) (lf 8855148803294062952464) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 125908377215173) (lf 94566053675052) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 1062927584632881164) (lf 15638241445) (lf 15638241445))) (node (node (lf 10035389090457605734408) (lf 3195245) (lf 9002866888664269963312) (lf 10035389090457605734408)) (node (lf 62125695688721) (lf 7379409281792660979736) (lf 62125695688721) (lf 62125695688721)) (node (lf 1695823) (lf 131954281152576) (lf 1695823) (lf 1695823)) (node (lf 131957302051044) (lf 1071986461069115404) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 972878684850651272) (lf 954870333587488792) (lf 1153051259730493502) (lf 972878684850651272)) (node (lf 9076653869361651826838) (lf 92369580261406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632900) (lf 8855446067257749012544) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 17181212708) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074183301) (lf 3227925) (lf 1153012775078117412) (lf 11074183301)) (node (lf 57727112241161) (lf 107214598504502) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691405471) (lf 11275272232) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843423) (lf 6936714436824497684488) (lf 1843423) (lf 1843423))) (node (node (lf 42332338626571) (lf 3342663) (lf 6936768498711723900970) (lf 42332338626571)) (node (lf 33538393350157) (lf 774698308798349328) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646665) (lf 837769590141796398) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 2097164) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013723795) (lf 3252619) (lf 9003083061446384140336) (lf 12013723795)) (node (lf 106114751766673) (lf 7822194189957278826520) (lf 106114751766673) (lf 106114751766673)) (node (lf 8781650092016033906830) (lf 13825409102) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192090831) (lf 8707601871202370748430) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12617728148) (lf 107213658374184) (lf 1153052360450097232) (lf 12617728148)) (node (lf 106115288719513) (lf 10603577374) (lf 106115288719513) (lf 106115288719513)) (node (lf 974931) (lf 131949449314380) (lf 974931) (lf 974931)) (node (lf 8121147507) (lf 107763548586026) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 13355835527) (lf 3227941) (lf 8560081973902582349860) (lf 13355835527)) (node (lf 97318121824393) (lf 927851487487967304) (lf 97318121824393) (lf 97318121824393)) (node (lf 1441187619047702584) (lf 8265096200508301541416) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876647) (lf 7231916385199915925512) (lf 876647) (lf 876647))) (node (node (lf 43432789794827) (lf 3539279) (lf 8560145027595900534826) (lf 43432789794827)) (node (lf 1062946280693907620) (lf 6863008529720864587792) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912455598217) (lf 109959216431150) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608430249) (lf 828755793682972684) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2080563219) (lf 3539325) (lf 8560172056890246201400) (lf 2080563219)) (node (lf 11289920815357025861650) (lf 113259898847256) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53331750395921) (lf 8855364996966898057270) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722499121) (lf 8781478919489890746382) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 999903581552459918) (lf 1597486) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 32439015923739) (lf 123155906297886) (lf 32439015923739) (lf 32439015923739)) (node (lf 1630359) (lf 14161576004) (lf 1630359) (lf 1630359)) (node (lf 13872496543862660726840) (lf 104465550524466) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 1138821) (lf 17248813248) (lf 129755123646526) (lf 1138821)) (node (lf 1026915284316102818) (lf 13423108168) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1423172670715281452) (lf 8265042151815214858270) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1008925627771322520) (lf 747672307484426248) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 110512261111943) (lf 3326259) (lf 8707908128071660404772) (lf 110512261111943)) (node (lf 8560118009301034107016) (lf 684626313297985552) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 565315) (lf 7822239236948668891180) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 1153049057083326472) (lf 7852597349) (lf 7852597349))) (node (node (lf 26939175854093) (lf 3514795) (lf 8707691961886615994416) (lf 26939175854093)) (node (lf 61027123585039) (lf 927820696129224720) (lf 61027123585039) (lf 61027123585039)) (node (lf 59928820162635) (lf 109963645616186) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943819) (lf 1044938474622779404) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330573028832560988168) (lf 107212048007184) (lf 9003056046445689634876) (lf 10330573028832560988168)) (node (lf 105015777091735) (lf 900803496411463704) (lf 105015777091735) (lf 105015777091735)) (node (lf 1080978823360086160) (lf 1080966173204283450) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507057660081) (lf 91270471270436) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1409359877) (lf 3326217) (lf 134155988795496) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 1335416) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362592287) (lf 864783491727212584) (lf 4362592287) (lf 4362592287)) (node (lf 2056347) (lf 101164197019656) (lf 2056347) (lf 2056347))) (node (node (lf 7379454317793767399556) (lf 3473729) (lf 9002839861568947552294) (lf 7379454317793767399556)) (node (lf 33538393350187) (lf 7084306408210998558736) (lf 33538393350187) (lf 33538393350187)) (node (lf 954873085387358340) (lf 954857687056285740) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443547845) (lf 11140382732) (lf 16443547845) (lf 16443547845))) (node (node (lf 114910844559497) (lf 3211631) (lf 8707746005082144538672) (lf 114910844559497)) (node (lf 62126769446957) (lf 8264852997332330070040) (lf 62126769446957) (lf 62126769446957)) (node (lf 12322785372643846045710) (lf 116561655005256) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 130307833233580) (lf 140753863868428) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3959676955) (lf 10603487262) (lf 8707800059272789360708) (lf 3959676955)) (node (lf 66524816023607) (lf 7822176178857304195102) (lf 66524816023607) (lf 66524816023607)) (node (lf 134704738771093) (lf 927851482454802504) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121131123) (lf 104464745218086) (lf 8121131123) (lf 8121131123)))) (node (node (node (lf 1105927) (lf 3424537) (lf 6936741473815424745508) (lf 1105927)) (node (lf 31338833158153) (lf 1008913531397734458) (lf 31338833158153) (lf 31338833158153)) (node (lf 105565935583414) (lf 7822257249148155150376) (lf 105565935583414) (lf 105565935583414)) (node (lf 1585320401323098192) (lf 8781388844198808289288) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 9887652990688889487364) (lf 3457353) (lf 9002803834970951778346) (lf 9887652990688889487364)) (node (lf 59927477723173) (lf 1080943082922688528) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120437257) (lf 954863182198259758) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 846766893925957644) (lf 1908841) (lf 1908841))) (node (node (lf 1243006692703223812) (lf 3449251) (lf 7010591508201761865778) (lf 1243006692703223812)) (node (lf 132504104607913) (lf 837753097467314200) (lf 132504104607913) (lf 132504104607913)) (node (lf 62127843434573) (lf 131956428636256) (lf 62127843434573) (lf 62127843434573)) (node (lf 131957436268750) (lf 8560036925811680657422) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 120958896783508) (lf 900827139132686376) (lf 1153051262549065832) (lf 120958896783508)) (node (lf 105565532897448) (lf 900806791724908574) (lf 105565532897448) (lf 105565532897448)) (node (lf 974871) (lf 1008919574282502222) (lf 974871) (lf 974871)) (node (lf 974963) (lf 17181261866) (lf 974963) (lf 974963)))) (node (node (node (lf 1122313) (lf 3162407) (lf 8707664933691781955620) (lf 1122313)) (node (lf 128104447402121) (lf 109964249989192) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691421881) (lf 819749693805674540) (lf 106115691421881) (lf 106115691421881)) (node (lf 1925349) (lf 6936804508817045258248) (lf 1925349) (lf 1925349))) (node (node (lf 81605370723237347941498886) (lf 3424597) (lf 1153029268155433002) (lf 81605370723237347941498886)) (node (lf 26941189349415) (lf 8264979093723850162192) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443769540) (lf 954876376337989678) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789159081) (lf 1044928579017981964) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10671562903) (lf 3441023) (lf 8781695115361749106744) (lf 10671562903)) (node (lf 1089973376620322978) (lf 10201530392) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 62127843385361) (lf 8855446061760190873654) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577312605488242360368) (lf 1153029266276384782) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 319523) (lf 113262784528430) (lf 319523) (lf 319523)) (node (lf 138001528627387) (lf 7084369466302363254814) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510288981) (lf 2097235) (lf 6510288981) (lf 6510288981)) (node (lf 138004951548090) (lf 103366441533496) (lf 138004951548090) (lf 138004951548090))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 114362363281476) (lf 1138823)) (node (lf 1368103) (lf 1597516) (lf 1368103) (lf 1368103)) (node (lf 12953559213) (lf 86869472280606) (lf 12953559213) (lf 12953559213)) (node (lf 679963) (lf 1062924286097981448) (lf 679963) (lf 679963))) (node (node (lf 92919001325701) (lf 3178809) (lf 9003074047650059616292) (lf 92919001325701)) (node (lf 90067113590792198824411146) (lf 684626316250775568) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663171) (lf 7600896322462261133356) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1153052355618258952) (lf 7315693637) (lf 7315693637))) (node (node (lf 44533509398543) (lf 3228003) (lf 7231970450385677025328) (lf 44533509398543)) (node (lf 35737416622125) (lf 1080943083460100112) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388872717) (lf 123157785346106) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 140750642249740) (lf 1941613) (lf 1941613))) (node (node (lf 101715094446217) (lf 107212048367632) (lf 1153051259596275772) (lf 101715094446217)) (node (lf 105015642841255) (lf 927825094175735832) (lf 105015642841255) (lf 105015642841255)) (node (lf 942163) (lf 900825486644019264) (lf 942163) (lf 942163)) (node (lf 141303419117745) (lf 103365099356196) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 2483134469) (lf 3293453) (lf 17181802604) (lf 2483134469)) (node (lf 31338833174565) (lf 864791188308672547) (lf 31338833174565) (lf 31338833174565)) (node (lf 34638576082975) (lf 102265856147496) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510321741) (lf 114358336749576) (lf 6510321741) (lf 6510321741))) (node (node (lf 2885804043) (lf 3178821) (lf 8707745999584586399782) (lf 2885804043)) (node (lf 24741897609229) (lf 756683910288834576) (lf 24741897609229) (lf 24741897609229)) (node (lf 6912860231) (lf 12885426222) (lf 6912860231) (lf 6912860231)) (node (lf 7449944167) (lf 12616957964) (lf 7449944167) (lf 7449944167))) (node (node (lf 114361021636750) (lf 3408241) (lf 8781587024572645507120) (lf 114361021636750)) (node (lf 62125695639569) (lf 92369177608216) (lf 62125695639569) (lf 62125695639569)) (node (lf 114912858300559) (lf 13825065036) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856897103) (lf 114358739402766) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1532059) (lf 819744752982736926) (lf 8781713136357328388164) (lf 1532059)) (node (lf 35737953443865) (lf 94568603549726) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002018649834406036) (lf 8855446071655795523656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13724918087124272316500) (lf 129753513033766) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 4764852231) (lf 3359007) (lf 8707628904894762926116) (lf 4764852231)) (node (lf 57728186064937) (lf 107215269232704) (lf 57728186064937) (lf 57728186064937)) (node (lf 105015844192414) (lf 7822284270745919422504) (lf 105015844192414) (lf 105015844192414)) (node (lf 193520556769360) (lf 8560036922513145774088) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 9887797121270128132100) (lf 3391821) (lf 1153019372550635562) (lf 9887797121270128132100)) (node (lf 103915728511147) (lf 105562780467216) (lf 103915728511147) (lf 103915728511147)) (node (lf 99135164195684672269221896) (lf 102259682132014) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642313) (lf 1062939679260966924) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10268876933) (lf 3187075) (lf 8707718984583891894322) (lf 10268876933)) (node (lf 1080969475564863656) (lf 1008889885857529880) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 44535523123217) (lf 7379535399074901999670) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856946281) (lf 8707628892800135020558) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1288063580369010710) (lf 11544059948) (lf 1153055660864077932) (lf 1288063580369010710)) (node (lf 1531963) (lf 86869472034846) (lf 1531963) (lf 1531963)) (node (lf 1777863) (lf 1080987063925211232) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 104465416306736) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 40133852274697) (lf 3309863) (lf 9002839860469435924516) (lf 40133852274697)) (node (lf 101716168319113) (lf 131954482479180) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197744825) (lf 102266124582956) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925351) (lf 8781478916191355863048) (lf 1925351) (lf 1925351))) (node (node (lf 113809185431687) (lf 3424599) (lf 8707908131370195288106) (lf 113809185431687)) (node (lf 26941189316623) (lf 7600923328666862616592) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262142083443769480) (lf 123153356161070) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1049465172316979368) (lf 140748897206284) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12282159251) (lf 107214597963811) (lf 1153051259327840312) (lf 12282159251)) (node (lf 1499191) (lf 819738703118647320) (lf 1499191) (lf 1499191)) (node (lf 101553901350691461164236816) (lf 7822284280641524072506) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192107185) (lf 8707908115977032499214) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1368227) (lf 13087211566) (lf 1368227) (lf 1368227)) (node (lf 105015911211163) (lf 7084387480700872769566) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288969) (lf 1004399485067329574) (lf 6510288969) (lf 6510288969)) (node (lf 208914994790460) (lf 129754720993336) (lf 208914994790460) (lf 208914994790460))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 17181474884) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 14228676692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356244527) (lf 954849990474891294) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810643) (lf 7674485120582419595272) (lf 1810643) (lf 1810643))) (node (node (lf 110511187435657) (lf 3522875) (lf 6936741474914936373286) (lf 110511187435657)) (node (lf 129205167038635) (lf 7084261372214724771856) (lf 129205167038635) (lf 129205167038635)) (node (lf 46734412128261) (lf 8855337969871575646252) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778560549) (lf 765690004797243404) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398537) (lf 3228009) (lf 9002857881465015205936) (lf 44533509398537)) (node (lf 26941189333009) (lf 86871619387416) (lf 26941189333009) (lf 26941189333009)) (node (lf 100344827939109294114947140) (lf 12885524544) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722466349) (lf 140751447654412) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 828746454143238280) (lf 13087473688) (lf 8707800055974254477374) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 8855446045267516456984) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990867) (lf 105561169952832) (lf 1990867) (lf 1990867)) (node (lf 7852679219) (lf 127554355527716) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4630814725) (lf 3440913) (lf 6494001601647080685604) (lf 4630814725)) (node (lf 26940786663433) (lf 954870335600754742) (lf 26940786663433) (lf 26940786663433)) (node (lf 4228309039) (lf 113260972589096) (lf 4228309039) (lf 4228309039)) (node (lf 761933) (lf 134149546344456) (lf 761933) (lf 761933))) (node (node (lf 13624270987) (lf 3293509) (lf 1153051258119880742) (lf 13624270987)) (node (lf 59926403964941) (lf 6862963493724590800912) (lf 59926403964941) (lf 59926403964941)) (node (lf 13490512007) (lf 14227767342) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 15570108428) (lf 7449927719) (lf 7449927719))) (node (node (lf 3422724115) (lf 3506545) (lf 1153049059767681072) (lf 3422724115)) (node (lf 91882494582086001678942224) (lf 94568200896536) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8781650092566125297862) (lf 983116) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449960495) (lf 17181032462) (lf 7449960495) (lf 7449960495))) (node (node (lf 12550627475) (lf 954870333990141982) (lf 1153055658179723332) (lf 12550627475)) (node (lf 11511056563710617518104) (lf 7600833264370896437278) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 729159) (lf 1008922871206674508) (lf 729159) (lf 729159)) (node (lf 134706416615636) (lf 97867943788586) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 11208302727) (lf 3490079) (lf 6567833613938326896676) (lf 11208302727)) (node (lf 101716168335525) (lf 1008913531800387648) (lf 101716168335525) (lf 101716168335525)) (node (lf 35738356228145) (lf 900812292504485928) (lf 35738356228145) (lf 35738356228145)) (node (lf 1013431976714764496) (lf 6936741458422261956616) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 17043571204103) (lf 3408207) (lf 8707691958588081111082) (lf 17043571204103)) (node (lf 130304007577765) (lf 116557896908816) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147973) (lf 105558217064494) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820840) (lf 792724797103849484) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 954846693886673028) (lf 3416479) (lf 8560136028093227171896) (lf 954846693886673028)) (node (lf 1466419) (lf 102264782405656) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 864791192066850870) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913457) (lf 7231916388498450808846) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 105014032031887) (lf 1080971124496269356) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064487979) (lf 109961766567966) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023635) (lf 134154579509260) (lf 2023635) (lf 2023635)) (node (lf 66528306077753) (lf 129754184122416) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 79791760605869319544422404) (lf 3244331) (lf 1153024869706203172) (lf 79791760605869319544422404)) (node (lf 128105521225897) (lf 1080980471888609364) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197728433) (lf 113261241024556) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990891) (lf 8560136001704948105224) (lf 1990891) (lf 1990891))) (node (node (lf 711647915559436422) (lf 3391835) (lf 9003074050948594499626) (lf 711647915559436422)) (node (lf 25841409253391) (lf 8855337954478412857360) (lf 25841409253391) (lf 25841409253391)) (node (lf 7181279307) (lf 109963377180726) (lf 7181279307) (lf 7181279307)) (node (lf 7449976939) (lf 936845484885409804) (lf 7449976939) (lf 7449976939))) (node (node (lf 6715326495144419672198) (lf 107212047761424) (lf 8707718990081450033212) (lf 6715326495144419672198)) (node (lf 34638307680295) (lf 864774696439644184) (lf 34638307680295) (lf 34638307680295)) (node (lf 132506252353743) (lf 954865381221695546) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419363537) (lf 1153055654555844622) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10773096719422698307588) (lf 13087719478) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 9224227824150620029082) (lf 837756400163045406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973286937) (lf 1098994320709419076) (lf 5973286937) (lf 5973286937)) (node (lf 25636552814) (lf 104466221613116) (lf 25636552814) (lf 25636552814)))))))
set_option maxRecDepth 524288 in
private def p35918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c1623381af260a22a2998c3fd25cd4bee97d8466a65f257c4ae87faa65b22a4458896b121e215c48681d72657184c329532988524b7e96f92eea5674acc4b4530b835e1944482896b02c610dc985530da61a215a057c0af03ad4c9e29d874ca64b157c328485f90be4bec234532381f215022dbc59b0b6d4c860b592cca63f18e4454890512b611a432a87670ff54c767f884611fad4c6e0a5818a8b67166c2d95319921e243298bc14506d902be8ff818a815b02b400680aea62b170c3295313864a11aa988c4090ff14c3e39d8802a61b25ac482530b90ae075a984c64b089205ec0f253078ca62414982c96b10ae25a49604bb382f22eca981c1bb01e2078a980c64303954bfe8f7846725fb243497dc90f11614be696188eca5ef47bc97ad2e725e72414978c96b12d14bbe3ea842910014bb60a581caa5d706f432591f707fe05d40bd8370a5d305640e552e78faa110440052e5889605ec8fb52e38bf6194a970c80125bf25a496ec96b1152119a96dc6390ff24b1c4ae85c112be4b664838652a5af1f5421492c6a5ab055c0a98028a5a7191c3218660a5a312ec27b52cf92be2572966c421035e075a965c8f3121e25943fc52c989b6232e476895f119523be4a788eea58f1fe440092c592ba4b0e4af896c909b23b44af884ca583482c0eb52bf82de068a95ec7f90ca6483e907895ca577243c42f52b98fca4ade486890f12a54ad642b92b392d622a2958c16f23ed1cc63238730840700fc10152af8c0a19142da52ad877618040c7486f80fa21bc4ab88268d9b1b3436585eaa5571c443a5529583ee0f3c1ca85eb0d9a4a52954c95310a7243c42952a78d421bca952c6a10e550c2e1be86bf061549d636392748183030431852a38e160a8a495c1fb12554a861eb840ea53f1c0c18380b705314a76363826924cd4a6e03185ea914b24c44525299816e0bfc14c5297909224c4434529580d608b2185c1ed046e0c2c10e529388b6103a948c15f251f19140e6528d817a0a92945c87b10c54a260fd87ab06e122fe48188bea50f48ec431420783da081a942c1fb0ce20dc2941c43b17b94a0625f8028a4ff02d406b527d891e1694251527b8166043c06752798eaa1c9a93bc7550de5247e30285ea8b6301242d841c1928e247a0dfc1c1037e00a293ac065046120ce4ac8832a4e719fc3a54817902e002a938c6ad0e51211e4238947114549be3af86dea3bf123c34d85a5094922260fa91de90ab255c4444825831e209442a488d911a251c43f421383ea1a9c109526d8d5a49ae0fa82128967124c259526980d617aa933c0650459490e358820f83ea083a495c1452485207e40f892aa477255c4374925816a147491d829a910b07d402586b3042521ce492872490332064439433d8e4e1c1c3848630844f0cf44378957110908563448029044e1a2401487d902fa0e9a008c1f50d621e9c10a801106e14996438887d92b221f2928c25d03ea4994108866d0cde4942932c00d001e08b433b82a4a4c721140a852618e160a9292fc1f5001e085292ec1b707fd496e05a82bb081e0a5c43d88a0a4b307d410a48979112255c44b525790f620c292ac49300961acc258525383ea1a9c107487b92ae21ea445c87112b2222a928c22d002e0a92927c5db074d493690c81cea49724a441bc903106d492630292478c8a16da922c8351177251c45d52438f4e0dca106c1f5041949060fa804b0d660842433c94710cd48fe38a80c3054d245e40c89170cd548f638882a4a4771c9443d895712491cc632086030cbd1cb6396866f0e6148e60f8805505fe087a91bc96b10ad041e35286f0820b041400b8106a46b07ec0d981b706e548b691691d2a4672b945b7923180ee34d2917c0530d76087a613cc270db63282916d1d70eae4762915c0c30c6130462ea85d3017602fc3184bad817a1c2c15448cf88d625344a788ac90470d2c09b46fb8df62eb460986d9182120864a889531042208c467885309b217340c65229927a233a913c6470c12161c32f5225964e2cc436b8b32a4472f7c5f586d717d12ece07a92068df71bec5da86d717651bee36d86dd18451be637d866d0df1488612082351c95481e0d881e289d3192490344df89d2137c2f5521f8e221d3290ec3f506ea19fc15443e78e260a921f0c3e707c24362386c70d0e911fb620187eb8fda1fac34444f9837600a2279c4f90bae13ca2d8c4930b621abc259521b83ea1acc10a470f81c2486a386c70f0e1a18c290dcb1d01ca2caa90cc1b3036a00a290bc60d03494856483921392be23b2908c1bb0189483e4af8906a41b141c2a3520983ea07dc14548e590462392902c6090af212ec902920909ee141436086ef0e95482e2e78800a413191c2bc920789761512902c4bb0c8e15e42a04e2d9c5e389c1bd8e2ca407394c73082451cd51d4638882a88e9f1d4433b874ea403063c8ffc85712d6212a8fec80107fb217c4878972834f0a8415281b70e261c54318419f834e176c0cf43f187e2030415343fb87fa18bc1fd51fb8d6e1c0c3a251f98d461bc28fbc1bd03c947d605184f4a3e728cc5178688a3e318041da87e4a3df17bc31a8652a3db06c40f251eb96de34a41d68d0aa3d305ac0eb51e78c6e159c29051e58c6e159c8f1c5fb0c9d4786341866f23bf011c10a51dd828a0dc28edc1ed0405) (ReplayFast.packedGroup 6 0x7c414c429783e20a5a14dc1f10535128624784a08947123c25144a5891e1292100c1ed040116ae2ca85aa8b4f16542d3420583da08120ffc1ed03fd227e45a889e9187243c46148d1921e2342415c947105523ee4ac88fa9173256445c486592b22192489c959124d236649e88d8908324f442048c7929e231a47cc94f12991e864af87a091ef257c47b48d792be235a453c96b11f1226e4b5889a9037229c40d4903914e24ca480c8a7124523a645388e89183229c46048c59206231241dc903107520b6481882c913324c444c484992622122335c9570cd512e64ab84b8902f255c40b48ff92ae24b23d0c9430f4119ae489866a91fb246433548fb922a19aa30dc9010c3523e647e861a91ef23fc30d45d191f21742463c8f70ba1230e47d85d08973230c25c48c5918a12e240dc8c70971002e40d800aa84b1f249ccc1af2731508e35d822183de0882a10c1b102de07928f8c7cd23e14f6e30693daa62f07ec98b52b18c964ac2957c59b255d477e01e91dea4eb07dc93a529f83e24a7a946c1f92519499e0fb92669767192c5d952078c96481a5d6c1f91759507e364921e87cf07e41f3520d8c9248323a8c1f90ea112b624984ac87e307e41f841498b420522108c1f5042108be0fb822e846307dc11842a183f20a82331c6470cc5198632386608cbf191c32f465d8c8e1972116c1f7045908ae0fb822a845307dc11445bb8b3616ea2dac59b0b6916e62cd85b88a17125c28544af892612ba258c4930961150632485408ccb191c33244c5892a1312154c1f905510a8e0fc82a2854f07e415342a583f20a922a1c6490a8514fe324853e8a8b19242a245478c92151a1b9c1fb06e50dd60fd837486e307ec1b8436d83f60db21b7c1fb06dd47760fd91dc83d3192c0f441e38c96078a8fbc64b23ed079632581e483cf192c0f341eb889607aa94ec1f7253948fe0fc923ea4a30b54928541d80524b540b681a0a79b158c9e6535f8c864d7aa0dc14b0391506620d91ed8c9647b2a0bc1d5282b18642975413897615f427b54118e3640daa07c01902bd50362fd818f2672478aa05c8251221502699087e4a80f1a8c3dc94058cf21bcaa01c6390f924fcaa00c64502ba07229ffc649097617aa981c64b26054ff624c84f0a7f7259446dc90f11b54fe64798964921b1a9c37a484fa5c62434484890f129e254c42793c8a7ef03c407a8028a79318041de807b0dba4f229fac589013e06842f384f6a7e717e44ae53f187661f343f253ef87421fe29cec16327394fb630083bd00f61b749f5c18f25521f9a4aec95d0ff14fa64a587e0a7cf058c0eb53e5a56611aa9f1c14b0b6d4f869598464a7bf22a423448cd929e23329eed339030d4f269e4818ea7b705bc04f81a0a7b31f9c4a4896992d625a29ebd2b70fcd4f5621a92c38faa200244ed2c311394c1e98385c30b824e429afc64726bd4f4e2fc843b260d4c8e32584bb0afa4c8a9e8c3b3279f1f343f353cd8dba01e424d84daa797237446445a98b2a16a29e4c5cf0fcd327e36c86dd193d24e63b8894d129e24e29e3c49b09a94e8e21787c90772058c30093a312d120760058903103948f60fc923ca78b058c0c553c380ea063a9e0c25b1ca14efe0cf93bd834205cc1e753bb8bce06829dcd22910a123ce48788f2908722d442148dd92d623729dac6c10e9149863e493b4832307e493041878322170c0c353b7887e4e829dac73b0ede20149d9d2f112694ec62168c6ca75f224445453ad83164eae99b88aca75322cc23653a78852119a49dc93d12754e96216846aa407429412d9202a74725ac4548949109611ac3f38259031d4e8610c8382a73f15ec2744883927a220a9cec7c9273125763f283a18742257295ac42102c6119c95a92cca7374b3c455539988764e429c9c60127254e5e9bd87e4a72b052c0c441eb8c9605ec0de81eaa6c718e49b1496992d22002476c63d11d94e4e0c592a90fc90e864af894a873f0e7c2f483a091db1f242ca85f30f6623b29a5d34b0fc14e468fe81d6a71f05640b9860703454e36311862507fd4e2e2ca87b30b554b9632592e4a713102423353878f92108c9705385a56611a29c1c09f242d4e06323880926bd23b62d588ed11e6257c487894b12da25949bfc7e10ffe1d5c3fa537da43207229bdd21312954de6048808500514dde1a9848aa6eb1f2496353738bf24af631c92bca493166c924537192be22729b7c5950936169a448c96b11214db632181b10c9605bc30591ed0cc211cc0e652e98c8a4ba2990d2f1129123d64b588f50ba1215e21388572641491e2cd9246a6d71eb43f252dd8c8e1614304865c90af215c20492dca6d310a49a192ec916722d445952ed9152212c233818b080a4bb297dc90d08124bea9b3c97111c724f4471536580ee063a998c44126614d8e4009361a5e6194a9afc58b0cc54d762fe86d70fcd4d6e221930ea6b311142098482a6af06c4984464f8bee15ac32753558b3e18c29a9c041010a4d4690c81cca69f01dc715534d8b0615129a5c5cb09b14d2603b8188a68b192c9a25331a66247a29a3c5f70ada19429a2c44723ed4d0e4b5896925dd4c5645488b112d6243c42b890d262a075a9a0d2e302c64cfe48881d710c322d4430533d8702224e4a78892a677062c99cc909266f253c42753358e36475a999c6430b6d)) (q (ReplayFast.packedGroup 6 0x1f544b4c9690ca1527e31a949eaaf355fc1e58413036e052c1e283ab039a18cc3219578a6774cec8f255799c1255e42fc865312124cdc5b48d052b1b05940c5555ba5ce18040b2955aaaef1f24abb5581828a057aabfc3ab078a0f2c0a5958d082606dc0a583ab088e07940b081cd0c6655fc6a685f52b02062c99c8652ab1b2dbc6858d4d17d605ac2fa9477a8ee062a704c7c92abd381e70387f11c11562e6a586d71a5d562624d85a8ab0f1b5c9e7519d8e46126c8ce55858c7a18fc6e05409a8122002abcd5791731560e98c8650ab03190c6a8557f87962dbaabec7e52af74adc32855798f9218046a495778f66527aabac60111f24cdc3f385cf031555ce3d491dcaae31e9c8ee43e787fe0f9c1fd556f801e0a92ab6c57f0cc555ae3ea81650316212c91b889125e2076c1c1830d100d55a68fe8cf4aacf0d041765565853e1a22ab1cb6f1a36342c6a6816527aa17d4aad556188fa1982aafc5f30f6618f4a4f555d82ca4f54aadc96f266e062aaacc1652725555e24d901caaab182433055538cc211bc2ed81e4aaa347c4aa7d32127a955363d98d0aaa97134480f533d8faa4cf44b7487d90fa221aaa4ce9b1c3604647995547897615ec27b5545884e05ac9968466aa87028c1e4954182e6485aa9fc4a902ba4abaa94d52909dd25a64b48904aa7b4c34a8d553b8f661f92a9cc6c7046154dea3091ff296554d600780a6aa5f1b5ca9754498be251223b7c3270e761dbaa99c0bd0051207634d881caa631b3ca97c3130ee149c63859270aa5b110c636552b887220029e1c3bd278554a602284b2aa4f125c31855258f6651b2a91c6e10382228aa90d3b72a3f4adc8f7550f8886543aa8ec7d508824d8aa8dc6350ca1546698691eeaa2f0c9c0708124a55301dc36b92a8aa2b10e49875513a6b631caa88c43d2a1f03840ed550d886606bc482923723d1542e38a80c30549542621b81d8aa0f06bc21d9306aa0b1f243f2550380ea0ef4a0648fd91fa22fc250550180ea53f41de895310a6063a9bfc7c926fd53fe92284a0a9fb0ef436c87e8a9f7038c0ea549d835e5272a7cc71b18f953de460886ca9eb1f24a79c4fd096a1ce4a4b54f1898a17aaa41c16b290553be4ad87f4a9db038ca2e54eb91b625ca9bdd37b0fc153a624d8ebaa9c723e446688c70fce13640b083ab29c547e635191f912cf19e43dd489f913e259aa73d3190ca553963d287baa9c701bc0d254e182e60692a6fc4bb0a7d537604581710341536e47c88cd2739536698c8654a9af027c0cf54d589fa229aa69c5d90bd20682a68c5e90345533e07181d8a99b12d492d54cb8c6a17bc2af849b28854b6696c85aaa993019411854c78fbe3fda9e8c6dd27a121ce3358872a98b4c3432854c3813a067aa60c16f26062ecc96a54bf813a0692a5ec49b235d52ee377858906a213cc147804929731acc25954b791c6242aa5ac16f034952ce21994b1835e47a2a57c171283952b639c85330a62173430c81d4a9574bc446e94a98e72529e3ff85cb0a65529602f8286a94712643d685b2a943238c4b88804a593126c31d92c90b51527e9cb85aaa93b10ec9f347ab8f564772a4dd3f90fe95266a388970a92f14b49b387fea92b257c147549382c6038c0c49491a66e505aa47c0fd240d523632181cca917161432186090cbd522625a80e3290a505aa43c17b240d521646684d8a8cf17fc3d685bb0932136ca3384d6a90706bca15548180b6029aa3cc7c928f151fe2d1849b28ae46e2a3ec8e310b951ee2e787e4a8f31ce43ff5477909651d697892e692b3180c4ac54738d1214143a3853ea8e3238c298546f8f921ffa8fec0e1088647f40ed546da5ce4c848f852a9a8c24aa49e7546b8082029aa34c4db1197232c2d3523d817a48f2a0bc85b11c2505aa2ac44128aa4b9aa33c5cd0fbe063aa32c7ad27c54f3e1da93cea8c7126ca28546182ca0ed40c7545f8f924d8aa2ec4b50a5d516e36f945991f62472a2bc045095d05de0be8176a8ab25cca29d2bb03b5514631a87b323de485690a85a6a89f48dc0ea544d8b524b6690992d8a8974d9c2965449893616a446cc51f11b223c210bc2170511511e29993671005510ea2185a8a88b1f344a75443a426241c32854418a5a1daca1fc8e5127d50f60a181e2a6fb190c9be543b82ea00a2a1cc41b286f1f2440054358c5a151aa19c1e3037a113aa18c71b0ed950be2ed92068f871abc25847bd8f8619c43de542d8c86197aa15c433272150a627e852ea84f1a4c8ed53f58c6a1ecc9f9c651242a16aa9e9c1750291207640e88fca74f1a94258539da74e1f8294cc8f925324e7424c87ad0b754f3640b8844a76f1ecc8f8521b8096486a9d3c5cb09a94e7636b87e8a69b242432b530ba46e4a8e4828656a533233447c86d709aa172c3f3525b89fa14b2917c0490961488639d843f1009487639c852c92d712ec277495f808201142da49598c8219724abc0470b7105de0bb8028924b1a5c492494f8c724fca410c5ff104125360f8925a834f07e40d349478c1a4fd24a1c1af273924f60d793d2926717c49e649318faa4eda496c5fb2615249e1d793a6924707ec90e49198c924d32101c69f040524560fc92a2921f07bc94c48b5847e48821b2c247245d07ce0f9836486cf07cc1b3421f83de087a111c1ef044508760f7821c8533) (q (ReplayFast.packedGroup 6 0x34ea0efc3c5087e341a02bc3c51a0e289c51185b903be015c21e93f717cd015e0ef94f70b720d341e58b6b078a341c0b28d510f9a18045128a2714460eac11993f71fae37945f3821707063ebc44a825f04da09ac95d88c31f32403471981db00ae00c434982050d72132c075881b10d9085e17c82f720223cd40ed853b10ba57fc6a141df87962dac1e28d51029a0eac0ef8be70836341c22b86012c0255aa0efc41b29ee16e41a683cb16d60f146838d510f9a18041d581df02621f3430083ab04ee0a0c05082171a6225bcac395f7100d53de2dc834d07962dac1e28d071aa20534af6841b08ee53dc5f395d101ea11bc5138a232a4957463e68601075604e413b82830142085c698896f2b0e201c39995d0a9ef57b423794f70b720d346a883c507962dac5138a23029a580c09c80872a49580e20d8d0702ca1f341d580db03b6216c430889312ea0e0c17c8d070f9a106c40255ed8b720f146838a2714464fdc5f3843d29ee0f2c5b583c51a0e05946a887cd0c020eacaf6818b109648dc44881db05ee0e0aaf6c3ab07962dac1e28d071aa218041a695ed029a58060a595fb8c8a56f2af6c1651a2e52cc42d9337031e01bc09d54f7869a0f2c5b58d51078a341c09d94f71fb5562e23b8fe4a9ef37840b287cd0c0201bc14180a128c23f74698884b099223d22dcc093069a0f2c5b583c51a0e35442dc814ca6d71a7c25194f7040916e6007800d02ca1f3430083ab026204ec06d85b917ce042421e857d0b06076c6988d4f10b61b5cac545b98262036c09d81650f9a18041d580f91a8634ec27e95fb11c223e499b818b029657b430284a926d616e2af6c1650f9a180469881d1096a11bc463843f1bc90746322815d03a1561eaf693210c02561c6a755fd8e8612d4a25c4fd2896201a0efc41b02ca289c51180db01ea03e407881e103be350c0148743100e25bc4b893371126238c1c0835f0292052c0c6806f2bfa04eaaffc8e32bfb57ec27e8d3aabf71524298852f0e7a12d46a785891a6157e60d881cca7ef575c9fb55f78e86160c6a155d182720a0c3cd47ab88021eac1fd5525a4324a3a9fbd3f709f3575c0f481e702f213e2a8fc64503620722a8cc1b5036650ae04980870051071e0e3862503a10536a15814d2a3e35446a483c51a0e1ecc3e691f112924bc4a8c8800829b547c1e285fb029a342c3ea9363078a5744685540d8e3a4dfe1988fde93fb159c69f49f98eae14c23e5d21b051105363e58635029a547c2fd87b323de2414483890925e24b3c47c937e829b05343e5c3c51a0a1f34a8f83c51a0a17eca929362829b547c2fd83c5075608cc31a91ef120e242490992cf11f21ecc9db87e50b4e16ac3f489f913fa173c3e387cb029a57dc26684d1281957de34886e11236247433588b909421c643fa55f581f204daaf9c6e12be32404436551fa8560f2c1e283ab16de2dac5b48b5d17321f343d9951f0fc93f467e88fd507be3ef2af7c1bd03cd57b66a787cd244157ae2ed85e709e9546621f8cc0a3d354648f455e9858a4142af3cbe10a9a2f8a10bc165266e224c0c7838300de085aaf2c69323b64a1c10f55e38cfe1efaad7c0a12b5d527e3e4949eabc31f549b152d98c6a4b62aefd4f7094157762c4813aa7a706e49e955db82ea4d12aecc7e507421ff2aebc17523d957560d881caa5734ae432955d389fa14c2ae8c43f198950ee0bc943aa43b158427e84b52439573e9c085811aa61ce46a355cd8e5a475aae5c5810cc52e2e2f985fd17154e5e3d99396ab7f13f447b558b91f21f9aaaec71b0ff5553e30485850cc954de300807728c1549621f8cbea8570f2caae95bf285654dca9285f30f9a0eac3d9954f0fc9554e3d9903ca72f4e5c2d35525aaa6190cade8bdb2a4a2d7aa9bd5bf2856557432195bd079654dc68a864316d2562c300954f279d572697893d4aa6f5574aa98be52b7e5574321953708fa072c0d49330ab8f250c5b455378c865554a9b8d2eab8b4aec44a55378c8619842f6942b2b7e5574ade83cb15be34545b480772a6d50aeaae86432b7a0f2cadf8d1b2aa62fac0d795910faa50aaae1c0eb198957060d981caab7f0f14685955d2b7e554e32181b1039611f4aa955bfaaba0f2c1e28bd916ba190cade894319f556f60db8413039556ee3de903ca92712d4a4955b98c7a1ecc965d2cb0b5556de084858101fd56d63e6955e9e0f3c1c15b90ceab670a84ad255b190ce20d2abcc7230ff5558e1718bad05d95576abc814b07960f141d5955d2ac556be377858909e555760a583cb078a0eac3e4955f2b5e55743008b68aabb0eac0a587c92abe3414aae8b68ab174e04913958aab5f0eac0a587c92abe55e468a55ad8f663522ad5c43508822f6aad2d5a52b5a56ac86382cd1dc956b615682c305823ba2ad5c2b5056e3beaad2d5a520c63b2c15d9048ab4b569476482c7209d56a615682c505824392ad3c2b505724472ad2c2b1055e3b3aad1c2ad05863bd2ad0c14102fd503e006940eab3f011c663c6b124b12f265e4844308722fb25e4cbc90876331aacec6d724c1566e007801f02bd56668f082a6973317e45cc40af82c602baacbc0490965565699087e6a92701dca495593a5e61942ac8c16b02ca2cca5ccc5f30c022e626e9c63b0b551b1636286c30bd52e765ce85fb1ba5563e46b8522aaff) (ReplayFast.packedGroup 6 0x2f8431b86510abe1594af38bdf035a2fa2aa3c6ef2a8d16b60b2814d04da124c03980570bf60eac2d68a2f1c022b944fe865712124cdca7cd4f9031538060d8940117663802a7cc14b2a3d38069fb846f2a4916b60a6826d0b5a0594322807300ae17ec1d585b912124aa22d6c1b10c8a176c2d691ed08de072a136c07300ae37840a683c507563804136931b97d653e45ec426d829a191403980571c020eac0d8931b04da176c8f6846f03994c6e0a6864500e6015c70085fb078a0eac685951d0cae241448492f1266e4d342ed8161263616d29a6d43923d909b60b285fb0b6a16cc0a587ad031609b499b89fd269938066f0807300ae05341e583c50756191470085b50b6605740aa87ad2ad62b4c5728a9d0f9a06c49488405129d55ae0a686451c0216cc3d685b502ba01cc02b85fb1bc20f2c1e283ab069a562c0b0958f2ad657dc5ec95a123e2021c031895302724c642a48be12bff18dc32855f78f5a17ec3e487e512924bc4afb841b100157deae793f72bdb19d434387baab9f19cc34287baab1f1eb40a583ab080a11bcac795ed2b9e1f344ff89fb27ed57b65198a2f27ed573e2fd83ab0fca254c98c8853031a01bc09d854910a1562e0a686451c0216cc3d68de100e6015c1e283ab2b16101423791ed2b1f2faca32894eab170f140a68de12b16191470085b30f5a16d40ae807300ae17ecab591f112a64c64ac795ed17be56bc5f08be92b9318dc2b28650ab1f1914afc556b946628bc5f58bb32a4938066f0814d0bb63804ab58bea9c030f140a68de10bb6562c302864500e6015c2fd83ab2b1e2a7456c91ed03624d14237847703962b540a593d51c0225baac7c7cd029a176c322807300ae17ec6f095872b1e573c0e681b717b657b4ae48904abdb2f84ae8c6372649573e3e686450bf60eac202847d0c72253c3d685bb0296380448486510abe2f82700c7cd02ca23e499b93cf031a13442658e01118d563e8f681b11766481c20d846f280203e4ae7952513c62854ac78a18ab9f279c50b8a1b2b1f157cafe558baad62f62ac3c6050bb62f7cab5d1ed036211bc947556781fa03ec014555982263cfaa8ec5671a0153e6a308bdf0c8a53e2a30c5fb0ada01dc32b933928c153e60b286050b722f8448491e4a9ef248437054eb83ee07d4144546597d61f345ec53e3808e012c2da53cd8cde1d3297ac6450b654aa631c8652a4c74bd432941ad8dde0284aa3402f805e4f9c0ed8617035a06ac02888c702a212449e6492d925a32ca892c645039516e647c93370b71404638e94f8a01b563c4834de180e6015c6f085f9078a37947e2c7c926c63e662218cb29bcb17e4a8e4de180e6015c1e583c5144b2dbc68588e58bf65472461c43d1989214631c8650903721240a846b983f607e41fd8a0289932174471885b01c612d446386150a5d026e300818a80e70534301864107960f141d5866110121ae404d8b6d1aa60594300885117d24b9c039946c81370eac1e283cb029a180c320866110121ae424084770e621f5440d84c910a2026c66248518c061904ab095f89037053439883ab07961904301866110120f1435c881b0af21604461885116ca34ac30092a891871f5456c935d12924bc43ff873b1591214638d863f029a1cc41d583cb0c82180cab0866108ee120440483c50d72206c2bc854910a225244a592f111ae4b3c9ea87f50f5a16cc2db849924aa012429284b1019a1aacab38c77112b06dc0e648518faa180c320935d16c647c43d685b30b6e0574258866d0cde32e43a58327087e1cec892481b8c06190440d896f11f24cdc44a885116cd22563018641103625bc99b88f909722d94428c1650b7318042dc91f0897318fc25c481b8faa51e4400843f197901ce4b787ad266e01ca35ccb5d1a1634243e4881b1a061ae431f8d009037180430186410e6215242c0857915a633fc03b86d726ba20844a8814b245216d424c84da8d7312e468045b9a8ca062a25cc71b0c061904398854909fa51e44b688d7259e12e428f44c98cc220246a98ae50faa573c91385810ffe34d469f8d4712e2238c90e44b9a9461fd2254c4fd0e72148ca7587fe84db1f34aac409b81360c9c21f8fd683bf1aa43dd409b96da2fa40b291fc80af015c6604073a7c6062a02cc6230c4a100202bc3cb16d60f1468381651aa21f34300814d0756015c570805900e634c4302809b064e353c377826d1096063c03781df2a8e350a136c41b11224bc413641df8836085c69d84fd03be25cc44a826d87060be440341df81ca23943a185308137016423a958a80e7016423a841b00ae2b841e58b6b078a341c0b28d510f9a18041d5807728c2212c428889125e221041c1880705f20c346f08e2b024a23d414184c91fb9016602b8ae107962dac1e28d0702ca35443e6860103be379402c8d3100ee5184719884b04fa09ac14188f51fae3ebc80684b505f20bdc2648d4320223cd429d900a80b3077c02b8ae107962dac1e28d0702ca35443e68601144e288c0a683ab00b2575c039864523da06c4a8f953f02f2052c014818b017a212c0e68fc5112211ec1c182ef1fad01ce27c8f3503d212a404d95eb1c6609fc0898fd680b3131c6f28ae102ca28942d18be701c2544479a885b020a4cdc44988c70a4e062c0c783830702016409f8073043612e493142178aa2)))) (q (q (ReplayFast.packedGroup 6 0x18242c384ef09e2028437956d78f66474ab6ac49b0e463c52b69d6052ad55b4624986850ce6181cb67c7bb0b655b363f78630ad9717c42fe8a80a9371ecca4d56c98ce61a14340867b23e55b1e3e48968ad8b1d2c29f4c9f8db2327ab61c74b0a8d5b061398210ad7f1ce40718f78ad7b1ce43a189f4ac03580454156bb8c6a25a2b56c5892d6122d672196ad116a410c1258e56ad73124c24a860d09e95adeaf59216a58310ec96056b5868e122a0fec1fd2ad60b3cb0243f787ee18c2b59d61321be0b148625613855a0ae488754cfac260b928fac60d0926125437791f494e310eca674a6794e215342af8a6694e329c42a98a64a237181c88d56b18926125404f860d09e15abe77c8f0d05663b9ab56ce431cd6419c11c90a4aa7b15c4a9e56aba4b20d0493556a994ae126c52e56a78776026a079c0f30a0e1502a4dc63d293616aaa18c569286125ae2bd896aa20319042da4c718e3a1db2561c64322012ae655c8c7101c22b0a55cc0eb15714fd62fc93f49573038c55c562f8bf258ba644c44108763222b52c6ab09655a8e62c87b318ad5a86006800f02115a7e3a18caaad3b1d0c6d0569385420a8c0079692ad3707ec0fc840286cb07bc1b256998cee0a92b4bd5f10dbd5a5623592b310095a4e3378210ad23017c099568f8d8e08aab46c79f06cd5a2e12682c318495a2601b9678ad0f005c1525685835e4f9a94bc14f252e46a2b41c07d2d0320b4435567f8cee1caab3ec785254d59ee01b80b32cf359a410353eb8f3e04fc0f94df78e020a626fac635127937ce0b193ea9bbb1b241154ddb80ca08a26eccdd91bee377411c8df49bb3376c11a823f1bb1376e6ed824b1be559de67080e3159959d637f8724ace7017c116567180be08a2b37c05f0d8e08b2b36c10d019d2ea6221843f1751520e3ea9482acd718e4a834bed885e10a42118becacd321ac41b80ceaccf18d4a83565180a65942b32c66f0551598e133805f110f1b24116433f910e0cfab30c0530441597e0858104acbb19243a7565b8e060a62b2cc6b70dc1595e02a830d2ca1595602f8028aca70d2440556518d7e087ab27c7552c49593602a86bb043d592e3bf874eac9302f43a8551b8bde546ab23c5ef26c5591628a8c5aac871b84b20c90110f121f605b82f3067721f419d563f8eaa1d3ab1ec6c924cd46a601b81fea28f02f40328108a203182c33050eba1d6449c8678305228d420683b9171049a4442724ce4904a2093c7414e49a102096c72450eba20246a417a90eaa2030bc417d9100ac77095c128906aab43064cad040d18072128492280d0ac7300c48ed56378d5a0b6c39756358e160b6494656338d6e1a4caf99630a64f1c143648775264d58c601b91da90fb21f414c562f81c6156c98581d8ac5b1d0c401562b896a154c29756298c16068ab13c1e1091158963828726ac4701740c99608a42303ec90856218bee154c328561f8bee195a99fc5bf0b9a4cfc328561d82f611240f454db8bfa1b5ca6d452d92e225cc47193190a5a16fc328561b8c0e02440ad81a0ac330564b0bc6450391585677d906305a24472b09c2ed0545584602286a509d612c2819d0331fc21d94816560f86921d2ab06c6dd1849446e0ac85b4a1c70d4c2434e53898e1bc2722cc450dae30ea721ce45049a090412c8e429c8b3914129823b1ca5430e871911b224139168618e44a23741b41668f08a1c7438c83f82c31e25438e16082c71db9432e86590e320f60ab488d50cba1960abc1609054a197419c15a90caac17582c83d8f0f0586446ab05d60b1e020b0476a560b859a0b1c8334c9f886208648594c27984a327c6138cb0ac13010405556079d8e0b347d3556bac0e55ac77482b91d9d55ae15f956aac0f3c4483e82b721c95816b0282bb059a415ab02cef1056a3b5ab01c23b0401580654286d714d54fce11d824120c943b61ef90eca2fb17bc9f950e7a1ce0f941ec90e2a1cf45f41ef90e6abef210c488553da96617bca9e558f9a1630d436c8d08ab170ecc83755879d620ad4756556b85a2413aa8ec14d07a553e602b83d2a8cb346c2198beaa64b10cc992505f8526417aa09d05b212e0acc835534da0da3b741659098a6370f947e75223aaf61f9a884c7110545430e123903ea0df17e436c93d70ca5417e18a9048a09709cc1064e019c02412c88482ad20dd412e15982b920bd380686a90c3058a412a6f0ccb3076a2d2a54ac6ad111127e6356820e8b5b1904301866089971b0c3ed41ad835a159c2b88b92835b2a542b28a8e80e71fec20295f880af0f2c0d68b6f078a2d743e68057120a4bc4400843f1695015e0d683cb00e6015c31c8b6f04db17e432941ad80e6015c2fd8de1029a0f141d5826d092606b468589fb17b23804569951d0cae241448492f1266e4d340b094f8835b37842d68beb00e6015c2fd826d07560f140a6931b153a06b448488f9279e1b3c48388d7120a23741a6849917c218dc2658bdf2b0e0284a098be32bce13f428f813b0262162406d89f917d1132e03980570b5a37845f08beb0bf605941d583c5029a4c6c54e81ad121223e49e79337120a4bc446e834d28ca131c2af92232ad6052c0c6806f099623d430a813b0262160c06d852f17c555ae6f0814d2bf64f545ed532588622f1a0d6cde100e6015c0a68be1035a18dc9929586835b) (ReplayFast.packedGroup 6 0x4b3cbd557ad81f2481abd5d7972bf135b69ab8d08962317e43108645173635b48f88953263257fc8f2854d16224c8c6e457a99486291401448478b464d5cbba87bd2a3a3fea24fc5f90c6e194c9e7978f26e6241c24f9213259e5e349c587f503561c8c2078847029d5e9e3559596a7fb05640e34d678bf25e5c4b293192bfe15342a4896111f223cc6b3911b0c8a181cb8996d10d5e1eec3439619036606d49bc813b08f6067a6b3c5f90c7e5e446b387cd27e21f941d594c31889359e6b697a11ace169c306809f09764ff2bd2d3192bfe5e8e2af8d32af4335b490a8d60af1b4b3c909863f0be61ecc2d3978d119543ce39190f2a42b157c24d92150ca15de6b8c9218a7ff5de45f452b98f924ae2079c4bb27fe03cc0bb579f8d621eeabbcd7791a9d5e762a185470976164abcdc95b08765d22bbcc5f90c7e194c48292f12ef250dabccc72323ad5e5e20284170c7e1fecbcac72319095e4e1de8c44af231ecc6a5578f8c7e17e43298595279e1ecc48392cf120a18fc0d788a72f1b14443fa578b82c64f0abc4c05f04615e1e967863f07ff1c8c3fa436ba9ca1eec1b583feaf0b49542dd578391d61f24bc0d2f12a552bfe2af8afeaeff1eb4bbec6072e255dee14983eaaef3110c66157778c6e4b8abbacb6d076a3422bb9c43b12d15dc61e2834d26b15dbe9e2976da6724b8abb5c44312d15da60ac973d2ecf257c0d05765836e10540e65763927622babb0c3bb16c54e660b19398aebf32fcb938cb8a56b102495a575d885a5d6e9f29436ad2b10bca1b896d12e225d4967893b11661fd43b887df08d550fe19287c90e7610b4b4a473d8ad21cf4ae9943f2861574e39e95d2a7374e6c23452d18c1215e4968492f91f624babacc4fd01c60754babd47d0a5d24e649c87e6a75f11ac9d78380aeab1024aae939b08d95d4e978974caea310bc970547782ca51daba7c15502ba00a2ba6c42f286d5d2e21193e52df95d269789436ae8f18041dd87e69be718046f957458fc20e861d087f4aa630a14a98828aae8741a4a8890cca2ff1ecc6915157881655728aac1b50399435686a90e922ae0f7c8bf50d5a2aa43941ec90d4a2ab0f941ed9154ae8312542ce85eaae7f4a9c350967eae7b446c30387c32e2552be2ed94aeae77130c2c65413a8265cec16282ad21fd5cee8a182b9219d5ce633786770ded05260b68148ae6f174c2f081a2a9a31764a68573582e201b2b99c6750cfa565cb9953bd8c1a027c9de94d6ae671bccaf55731836a141c062572f83f607dc1d245df8bbe167c1b983a4a777175c9dd572d885e108c5ed56ef813e5bbcb5c572b89ee13c435284b2ae5318340d081a301460f3a585c5690aca153c58548cb8b2a18ec47b408391961352040c0810002020a3f1c7e30b821fa2b93c5610dae4b22b92c7c92e471ce4b90c80526ce574ab8fc1af114d5c7688d97132c361f0ab8dc173013a0f240d2549b8be6526a4dbc9b7137200a2b8cc171011a0682b8bc15903915c56048808526f95c4e0ac9246ae1f108c204970eabc719bcaf152c78f9210bc96357118c7e17e43288907259e1ecc9fa814b0ff9510638d86d70ac213f425a9440ae1f1f2431d87b3258d5c3630485790cbd5c2e38d872317855c2631f849b272d5c1e2c0865f0bae176c2a0862d03c558de31d9588ab171f34ac5549f8bf2527aaaec63f2ab94f0e30093c2a8c717dca3154fd8c0253f2a2ac16b28a94b262f892c8a4431f54910517d8c6a45f2b01c70b2c6d569e3499602aa230ab4ad34b9d97322e72a28c16b2a212f26ad58bc8a79f17bca2848c58c024f3a3d0c5970f41124624888c4ab97190cae555a180ba5682908c5072421412e021904a971718045c55705817a0a82101c1ed04055c0e16c8914a88717bc31a9442ae0305bc9a256ff8c86489a880c60322015bf62119436adf70f1c0b99628adf310bc98356f790be0762b7ac64f0ad6242c49d8770923f166c48f56f3a46e4b340d785c9114d25763e4895cade305bc0d2930326f15b3e24986850ce61914b6756e789fa58aa8c3c347230d4c76204955c88bb4c7422d845d1fa5461e20b82e8a1e743cc89a82af230d42061a382ec8f8342043e094c3069a5b9c209848a8f8342043e096b5882e5ad2840c673002a125c24a80230cf600748408417068e120c0e396e726b206dc22381cd0462190c40596f124d60bb43b9878b0a7e042409b56f1813a0a343c8813aa10319cc00a867b003a49643e0809d29860d3414296e726b208c23e0c6730d02124c88d86850cf65bbc8f986730d0a1f04b1d908106a61a04339872f139628ac4ef86d9239958ee3d98a1ea103272c339801524b21a0439790812c76276450b872323995bbe33d86730dee5ab437956ed813a1bd2b73d6e70296124c88d86810d0a19ec3398a05143e102c31e91f325971ecc2f992caab07560c4b256e98bde56e2b73c9d92dd21a0401182a9002a19cc20b96e7068e0b8c935809d02765bae3c58726add31a0401182a9002a19cc4ec8417068e122c17183cb24d55b9e3408023068e105c15482e88ffb18fc3fe96e5880a071a4efd6e50e361c8c4ef56e594ee1c744ed56e392da5b8696787f48953153c254511b8c8a446ab6fc96d259e1fe2b6ec43b286d5b6e30186410b655b1624b8681092a19ec2c096c4adb3124c24a867b0ce6)) (q (ReplayFast.packedGroup 6 0x17e40a583b526762a743e6814b076a557c2fc83530c6e2f6c4d889b5224a2f9421a815d2a4a04e44b443dd963e0f745c687c90bf218dc0a58a9d0ace47949fa8969120a24244888be525e2210c3ff873f077a2e9c5e382fb061e1d0c0928be300de01dc5ef86052a8d1cfe99b88f9136626bc3e495750fca061c34786b70f5e01d403b8bc70dc21cfca2c4b8d82962f641a987c9036e104c9ac83ab2abe22869478be4827315242af95e702722f7a1eed7ab0f9217e431b814b17b644944508be527165ba428788eb07ba5d22450cbdb136a26c431b815d2a4a1af4a528b8d0a922284af3512597b618dc20b94a50d7b256c9789124831b06346f286bcaab71534aff54bb814252ea04dc16b2eee0ed499c809a8d7b063435e80f291471ab492c46bd96d6052c1da955a8a1f17e431b850e831b211c079818d0d7a228a7e2c3a10fc9228e3e485f926c6110c5a5461b8a9204ea09cc0f7011204e2287c59527ea4e2ca4d850f11de186a450c0f710451c665af8d67167d1af635e87190bf23f1238cc5f902965ddc4849337278a0ef43e4936308861c641a78c288e3317e40a5977712124cdc9e283ab26b11af6bbb8163120a4bc43e48801284a110c65a418d96d6211c0c680f283831f2431f81630c0216543d9938b2abe526c475921311de0ef439087230e324bc447a894b12c250dc3ff86bd0fc21fe4221840f114622840e088ff0dc212d43a2418daba233441a98d0702c618040a593592ee211141d587c92abe3304221943712de352462188f9266e19140ae87e7031a5d9412c8253041a4192358c6b124d55f1e0d78bb8af8b4be49c557c3882e4ffabe0c3bd188553dea7b8d16af7f214c9e257bd8b06150abddc6452f0b4924bc257b58d521ee25abd1fd16ad216e42d9337278503ce07997b517cd5ee63228630af6f0d4c24157b581e65ece49681c72f63104c9ff57af8c9212ec48f53ff8c7e345c641843b27fd5e9625a9758aba3250c68b54f7886e3302668c7c902c62b845a7d1fd19811276112802887ff47f466840f381e6127458f83ff0bf22f7ca7b95d087ff24b45a792492bf61eb41ff54f7925a18dc4838909259e23e4a5293b72bf62f9224ec0f30bf218dc9314491892253da1ffc63723e225244a592f1259e4f541ff436b88ae120a079c36b108e03cc2fc8637093a2f7c2af8651120e4b3c49694a597b6359c5db5125aa562f1a24ec413036e2f7ca31912517c90dae42380f306d61272957d4a5051d127624e86450bf218dc5b1855f0ca2241c96795bd16be359c59f892d882e071a24ecb6928c62d8a1b5c84701e60dac4968353093a57ecbbb8907259e241491b85f90c6e4abc42787c9293a4d8c61b841b078a120c20284170ff61c8c63b449daeee241491b8637293a12746978d15109e5dc4620576b886e5a12496c84701e624b46ab95fb2eee241491b85f90c6e1f24a4e976b19694abe0b194251a1d355e2af856715b124b62fc87c9093a4d8c2218cbe86d703cc1b586452b7a24b25b9c417210124b631b8cff19f6157c496449f9aae01dc573436b96e6518c68240f3893e2f645a7859b0c8a54fc3029249255e124c253836b2b7a162431b87bb01e617e45ed95e72f490dae5a79249255e129c1b597ab8bf218dc54e8bdb0ace5e963e48b8d92d210e45e34b4f97ca1ecc0e3840526e5127e5c6849f2bf618dc5a740f38fae1a1c07957a396be2da4bd0c1af08762ee6bc6896d286d127e24f8b68971b131c5dc8b8d24912ee6bbb8905246e131ca918bb8af1f1ecc68a55238826071a5c6c7ad17192d3e2fc8653120a4bc4a83943708862d3a1b5c413036e11141b5450d8a1a23cc2d34bb9971a1ecc68a9685086e32fa5c6d777120e4b3c48292370c6e5274a918907259e17e431b87f50e462e320e7c1b7039d2dce5dc849f16e52ee631b85f90ca62ee4bc78d0497732ee4abdc7b31a092ee648392cf0bf218dc3fa87232af50ffe1ff8bb89b67359c20582931b65560e21c8968aaf71c845c655238e421fd2a90c55f2b06359a927c5d9249d5296a5280a6893b18dc2fc8653120e4b3c53d849f28c612729ffd437258a359a6d9c89f07d535be40d800a9acf102cabc449d8c6e17e43298907259e241497887b3279e50dc3fc849d2f1a0f745c64d618f665e1a5c6c90911f2241c967890525e21f243fc87e50fc21ffc20783bd0d6e548a53dc7b307fd127e3d9849e948b1c8cb884a438e4603342914847a7fe211c6938a43148a353c3e69421083605bc9038637171a159c2a68ae3145603e453d94c0971b17e44b44a459a9e202c52187cd26ae06c452296190f7a2e346b381c6971b164cbc897a323912916a10841b0c1a4afc1d5846f27fa2912575c56712d129162fc97912811290e9ab9421083635bc5218a450c6e17e43e489690abe159c6b08aeb162353049ed4847a7fe349c4238d4f1ada2c442fc8b8d2f2e5e944b24b8d83622e349479790971b06c494785f90c6e2e6c6d991f10abe55ea588c5f90c6e2c443d9921496234d5c588952117192c462d185f90c6e1eccbd048479a9e211c58897ab1ad94cee0b2933aaf574d5cbba814b0f5a17e4bc886452a7e18145b68a2b145216cc0b2933b15c62ecc9fb95252e9e11c4078813709ce04c2588c8470f5a4924bc848478bf24d5c4238b112eea35b43e687e51296) (q (ReplayFast.packedGroup 6 0x4d2e27293a6a2af074c07987550c8a05740aa87310c065b3c02b968b21ab1cb420b955899a31f7c81547f796d6180419d80f30eaa052c40587c92ba21fdc62195cd0db21f9cbdf89528fef104c02b848b069a3342384c33b0e121fdc9f650818c86336e20988948fef18fc07987550e361ef43fb86430296225438d863f294a10ec66d47f78296101420984170fee566c396896523ae3ca4479847f228635ec64082c30562425cacc90fe9af717cc9c54cdb91da52942218cda92571a84450967c8e130cec079871b0c8a4fb430185ad0e12558424084771af6420481a815d0c8a22543589793299e24ac35897930e3607340da82a721a9420602b87089af716b424086450c0655843aa872d27265b6c35587270e160b8c02b88848e1303cc38d8709206a1c242cd864502ba191c39885491af642048ab88950d625e4c079871b2696455415482eaa6971ac4bc9863f294a10ec0e681b5054e5b4c63b47098b3619140ae864701e61c6c3aa863f27265b6c35587090e4e12c4383970d0c6206dc9a5515781e61c6c3aa84050826105c0e187f70e5a259446d91570f4a40d28abc71b0c7e18c427d8523294a10ec56a80cd18ed42063229081112a455a384c6ab0e121c9a8abd0810c065b3c398815502ba1914079871b0eaa074c8ab96db206a556639686ab0682455439384b109061a0c27284e72bce00a28abc0f30e3618fc8ab9558ad171c6c7fb555992565e4c3aa93930e36120c1a0959f05464356b6990d518ed42066bd85ad01e61c6c3aa8413082e11fc39690350e361d540ae86450c7e567c840970d2697529466cc4b90876110c66c5081a3f24aba6bdc5ad0e62191c0ae86450b3603cc38d87552dfe1604aac934b0df25a2c44a80f30e36166c322815d0c8e16b4b7f87310b021d54aac934b0df25a2c31f9081239a12e4a52843b0dae35ea840d6ff0df25e4c3589081039a06d415396d3184a309c8b683bd167d5a2e2098417038611fc106979722864734794968b212d5e5ebc987a50c62142c00b80bf2c1204c29a5c0f30e3618fc1a6934b2f35556639693932f9e5b6a9a5c34d01e61c6c3aa84050826105c0e187f70e5a25944b088d111f240d439885812dfe191c322859b2f261e94318850b017e04c4037934b097234b29f6c33b01e61c6c9f687552ab240f2abbc72d206d55669c99036a7db0cec079875510154d2e2fe86d70ac24d2a9b5c03f26d536c6385872697371a8437888a18cee1c9a079d79701e65e44450979701e65f041d5814b0c7e36c4abb8b9a9ed3011c0af4b8d9c8255647f240f388b2074c079880929165e5c450814d171a40f43d98b691a5e31043e4816327d922867b4845903a603cc45097a18c86105c44a4f6988b2074c07988a1082e2ee4bcb8d192f42352a5dcc8090692122a450c14b2f2e228422c81d301e62ee4321889515712ee62098ab9af222ee2450d797171a11640e980f30c862024a4593812ada198c2a48ab90826228255cc48b0f1e1e547b48ab90fbe4644beec7f1239d2ae60e9810523ae2ae47bf57cf882e5bfc25892550d564202bcbc45903a603cc2d688090c865e5c44a97ceaf2f104cbcb895b25e25b7468c4b8d971a1ef2bedc5d90bb60e8a5dcc63f2fb61c8c64c81af17715f6ea4d8d8908765292be8c723293512762ed85d9074a5cbc24e4f6983a604148bb8f6915731c8c55c56d38e465b4a5c6c45903a603cc0a585ad10122e345b683ab0f5a36c2bc9c66f0cfe1eea5c6c45903a603cc2d688090f5a052c5c697cf2f262db2bcac0e30a5d5e4e6d897752f260d049ac4db182c636c29c9d12503bd2e3622c81d301e616b4404863f2f2a2e326d8c7c927252e363d68cc31673110ca5247a58f4a1fbc33794e486770cec6d88b39171a5f42573c43b08822b9abecc05b01495f5e36c8e44971b2e340e357d58f665e8c4a18d14af37120c8abc41b29492e3632195bd171a105c39697d30f66320468a979b22ad5f4e38d9034afa35f446d84bb988762ee2be8c6432b7a5f425dccbb919595f465c697cf96da5f364a18d18af975e947fb57c98db240aabe0c5f30c022e6abdad08f049e3a2abd5c3bd1ff939d68b6907504a639d2bd2cf87030a38eabc4d08f2dc7092489e55e7851a089422b55cdaf822daaa36c2872f120a3aa2cc47d038d36c622c81d3031a1c6c19d8b8d1b6251640e384172b5a5732a2cc71b0a4a40da625c33122852ce619d87bc8a4b4494bda433b8c8a5164301833b2ac2071a280c16329f50cee0e38b8d082e0cec38d97948677105c30186452666440435781c90f7619fc1f887a30d0e16b4239847f080a2e342cd96cf2bce12643d687310a9218fc22c87f712ca236c292851f09fa13fc2808b3927c601147d08e3b1fee3f7c7e5900f04920b0c08c82f106752ce6323921909624964b8684bf09ce13942f5828f02fa01a445a8c4b28da2ce2af3c6af224a1eeaa2cc6452b7a5162a77d71f29dd551e88991790ebe45caa52d6e3286d17562ea8630a8b357445b551258ce219fc3934db190162e3622c81d30eaa03cca4588090b5a190c33185492b7a55b49c087bd114340f43d98d4116d2345456f8d2f02c606bcbd241398be617f46d840f3908e03cc0c6813917cd1cfe27e854d0e860f76296880482730f7458f813902960ed43e6955f036e104c4504139963e) (ReplayFast.packedGroup 6 0x1be4b5f814b0c86182c32f81d3034a05c46f591551f1a3a1423c83472b6e163cb618c9f25a9459e0fa926b0ce650727c6c15702b2054c0a597a908825f126f5c6f90e5a083455c8c5d2fde4044bda8e7494a312bc37c814b082e11fc384820d15723174bf7901122cd070e04b96bf0c86182c32f85491586068c0cf816102e2070c913970d09ce13b404c911b14a2071a64fc1f71392278c5018c9f13f52946404841708e61c245288ab92fde404436c8f8c94a31ef4528901119a246cc7fb86d92b1e1f7cbd88c3694a328a452841c3838e2b0c40480970df25f8c30581a302e2067c20b84730e12070c05480451bd6404486a902a9bd7352c68c8c851a6618a621d919c83872b0c404870908e6105cbf180970df25afc0cf87c101225c5425781c3157231748088f8c83875e245144097ad7e190c3058ac31012191c04b81c30c52064c051808b0dda37ac8aa83411bf64b526f5c0a300de052cbf087bd0e5a2ae4742847905024044bd9975f2da646848e6843d2a991bb633d86850fb65d02314c1c32d7e025c0ab814b2fc2190c305865f0a922b0c40481d3034a18a4913970d24121bb46f59530ad9b1a1434084972d9954c655c92591d0a09a48088cd12a6218ec49b92131af548260b8815724124d46b5c93508c53182c0d2817102ae2b0c40486430c524e9c9a886750cfa1bc29d3c6730cf61bc2314c6291bd70d041b54629a412182c0d2817102ae190c314828f24b219cc9a84629a412182c0d2817102ae2b0c40486430cbe0d34bf6858e8387025c0a597e115862024321860b0cbe191c20b847f0e12070c9d3819301460274045858f1bf62ae4be190112f6640ac3148deb0c615f0e24b850725a918a631497f0a9bb1b1437853a7812e070c561880908fe105cb5f81572fc2190c305865f0c8e06940b894dd2f865f5caf586ed0dce4964118828499a3350456f8cd1274d5f0e0ab858f1bf65f0c92c8285051e1b1c37857c382e21784339968b25aa141c31854dd8c1606940b885e103862b0c23f841702ae202432186472dfe1f040988dfb25aa02fc318968b24b20a1493a828e812f5f84561860b033e537404b80a3038e1ef4404841708fe1c246fd937d2c76277c81a57898f7a40447fb96d30c7646cc3ef9789294946ce81785a523655e2636b843b1a1d5b4e66896d31a5d29469be942514a15afe3218cdb2df6054c1e381730c160694321865f15862024bc497c32d7e11e4bf3805f2fe55f2655c97ef20225f22bf9c1f722aa4b5433d822cad7f5f0c3058ac30c86197c40496fb2f1205cc1e381a500de052c9c7854903a6120c20d81cd036a5f14bf786d92fe6489cb8684ed2fa21d3c47696beafe71b64baf926186424982be2cd4b0c7e5f12b5fcd412d7e2b7a85acae31a96311485a8d32af87182c56186430cbe2024b7d978902ae054c0b983c7034a074caa1971b0116163cbe18dfb2fdb5fb40e657f18d8a5a2c37857ed836a4864adb96c2af8711e413397e6ad8719ec24a8681092e5b0abc4c15702a6052c1e3938f02e6069420b847f08e61c24bf397c3041a2ae4bf684e709da4044bf786d922cf5e248b357ef91da31028b3d16d1e1614748b357ed82962ae437c8c5d2fd340448154c5d8dae1b644768c5caf8705cc0d2806f2a8609bc55c90112ebe5ecc22191a0af671b5c4768d2ea7ff1b7469850b580f2158c36e92c89d0b120c0e984569bf719d433e81f703ea1bc41434df98766341a633d7c30f7a5fa4be180f327fe56b43de847709020f1c1e583ab0f925ecc0a5819b032e557c6b58c67088237e46fd91271d0a08fcab090b4af8f4c849f8578d835e5e329ffd3ff10155ec621991a4a7ff5f0cad6863f2f6203cc9ff97c7083611146a48d07286e17cc4b6896f242623e46bd85a727e2052c24d8c43033e028c69857d180b603fabe3c4830692071c0a58d492fa2320a9ffd7c327fe106c6a497c71a2d5f16a1b85f32f894ffebd8848306924ffabf5c7bd2fd356b481e57e7874e0e7c3eb8372af63105cbd855dd813e5772bf2c47d27f95f0e07981592bf65f0c9fe57e382b2446cb9e93fd008a11f40cf57e182b2446c1e5819f01460114b9e57df8dae5e6abebc4e709ca0a3ca5cc04b29715f5636c979aaf9f12bc02481c6af8312bc2569255008a1a9414757bf80ea3902bcdc7c908764f62bcbc66f0cee1bcab92c04724d537ce03a8df2ada71b5c8d0568b8cde19c43f7567d828a0dcaacac7c9286e1b64aca4d598dae3562af3d2552db557460b191fcab9b5b6c3d187bb2b3319b43ed5561845208ac03486ccaab34d2c92a92aea7db180c99987c322014e9e0719724a717139c4af84b0a2df0cc40668f02a2c311d480a515781860aa28a8c4bf123d439e91f8630a1bb1c2c1534cd9810e089414247f783ea07e41714709882e1cb2079c70901e633643fb4d59864e498266cd0812fa9334621d84411ab10cee405848a81e71c2419d86450fee336c0ae87310f5a5b6c9a5864501e61c6c6688cd920561b6486a970d22ad3366442815d0e624d2c2d681550c8a1d5439691250d56105c1b996250e4e12c4385970d09ce0b8c240847922ae1b6486e8cd91c9143768a8916f21ce43748b083051969455e25c8c3ea1ab1d54beb4cd182ba1cc43d696db2696180cb6781550c8a03cc38d875503a6015c86a8cd122ad))))) (q (q (q (ReplayFast.packedGroup 6 0x1ef43d992c72ebf11847f151a18f664682a98c49b2eb946862f991a0968f18ec24d86d7168d374e27e95309ac306dc2f992131ac2374c63c814b29455d762f9863b0b4d5d661918cc0aea30f24621539d81c613f49ce44ad8d5612b25a3c5fd168d562630681592a7e5c6488d84932b1157663e695d8ae8b0d2caee5733882a071ab8ac4bb0afa5caa9ded1b309e9251e9de86ef128d5c4e1e494c2ab134864b0c5579812e3492470c8e1012e203cbf548e1812e05a4692852111c14b5e31f840d2af1336e31f931091c3238468b8b3d836e5862470c8e10c0e5c4c3d68d070c7e102496b48e18c0e19140b997688a43446c322860702b25c4cb6886af0f761a1ca9f97792c3105a604b8b3d19b5002e31d85f30b2a154427e84b5093653b446f88e111ae484c46385212b12059c0b480cb018e002a545c0eb15155b4e40c88348cbb18242bc865caa530ff4a1b539d83b651f4a984b478b4e23c4909922912964e72467c8cf0fc92cf6a948b4703822cf45b396bf81c613f4217974d12e225cc47192bb2a6217340ed56ab8e2a142ab07c33908d92cf659e86432e192d1e59e81c12dfe2a3259ed52903822cf45a38b6281bf037c40b4b47968e1ecc5b44b47971618fc5b4849b168d2cf659e95290382583cb558b62a457038c27e863f035e10840ec922b10b2172447b56ab83822d9ca76842f2d2b4d9ca1b560f83822d8ca948b3d0c7e158cb0783390e365a52b07c1c116da15fc398516786465d7259ed52922ce2cf25a3c42f2d7d2cf65c5863f0382583ca2c96ab0e462d0c59e8b470856126c3d996bfa86e4be42d356ab8c7e10bca1b94a512da1ecc9678b47081a1feab07c1c12f4555363d994a4a2cf07048b38a8caa63154429754ed8ac613f4a76552983822d82a51c4150395526e3d98adea8b3190cbb253b9a0223fda1c4c3890bd54d463d98cbe9bd7180c9994a018b96496a0e0ca011bd60702940c609097615e42784deb877606dc0b186010c8637aa8d9c495250125761da8cfc83834d440e048d1888632da0e0c1630c02190c0e08d1d0c7e1c6c36b85610f925d148bf860322ce234456b41c192ba28040db83d702c61f248d9864322ce072c691814b038146ce8d98ad692bb4ee4b7f8a01082a25743aa872d18f21c7c56b8331286b0d6c7ef53b99402105463c895d0e3e1d54300880d1a3a18fc36b87c92e8a16b48bf495d92ba4d46b7f816326a12576202816312ba4d4656b87c9236747f465b495da2ce1ef48bf895d07560ef461c8d231a4e34741a891b292bb45fc300895ca65f1f24ba852ed8af212ec304952925a11fa6419882889ab23e446687e92946135295ac8ad08d54ab61dd860123431f242179408940346841dd92b5140200ba923c71b0fe948ae27e80e30aa25d640ea85c5244f23dc42c495d8c7e257285dd0bb1a19234630080770dae23443d685b3248e12640a584db27720622468c7f52e8a25942e588d109b1482624c87ad2db546cebe09556a17742ecb4251a182c65094686519d8296526a8b3c5ad0e62456e2c5880ca177343421b8cb6a16b48ac0d3400b801621240a750978f9a0ebc3f248c58c7e359a445c3bb11f24cdc44988c523e25a9c956838107061e7c09f888a90df0d94029886e91170d9c44583649f1b1ecc3fc4e85a65e22aa6d9c63f1b65336e66d8b6a9bd710bcba492ec99b7025c6928a21005f0eec0b186010f9210bc400974912de25cc4a4884b25761f94956818b0f6600ba668c34b05d1327e6a783251981319e2a780eb2ba531762a780eb03ba51f4ae94ab98ea2455c0da863094a3238c478496789fa237445385c524b503ce04b80f2925701ec0c741938cda259a079cd2516d6345c1dd92b4812f03cc6338ac30c86025c23e88951586025cbf283cb07565afc321860b0cbe15244048a510296064c913970d125623b4668492b8f92557c6a5419383263174476892a94a32b0ca2c8096925734bc68a85fd2f35070e341872705c9064e3e48d330bfa5c246a540978c86336cb5f86430c16197c56188090c8e025c0e1815302b2055c528892b0326023427686ed1bd63a1423c8ab922aa327c0144deb8296105c38497c89257190c52881c302ae056404b8ac31012182c0d2973302e224ac23f8deb1d264554a0e4e938ce619ec3794deb82e2055c9a84ab9a2aa3e32495c60b034a05c43218a512e1a489c0e1815702b2025cb5f865f0a922b0c4048ab9125645548b3492b95862024b5f80970386052c0ac86430c16197c2a4815714a2489cb8681a502e22ae4241841b2f8a5ccc6f5892b2fde0bb43de90111d260734b1d92189bd705c40ac8dea95731ef40a584170e12083455c97ef20223344749954d07663fda749ce93212e093c8ba4deb829657acacb866d045e22d4bf74a5183860564b5f931702ae052c04b8ac31012190c305865f0c8e074c37c8a511bd6064c8ad9155216a4684097858f01525f44261805f233a42ecb55866d0cde0734b079434a1773174bf7871b217546768ce81cd0c5617aa8d0cac30386056404b88092d7e055c5288e84a177423c8b682372175467689287db114319b445050b582b2052c7c680852169456e37c87bd0e5a083455c8c5d233a11e48088ff72da646848e6915b06f255328cecc5d2fde404484796e322d937ae5618809012e070c0ac815714a2) (ReplayFast.packedGroup 6 0x17e4044802f189e2cf468f87bd22fe348c90a8d1d0c1a027c4a3814b02ae4fd4b8a854d1a41251eb99894718f220543969798989f18e42fc8089005e313c68f8d0d22fe348c90a81af2f1a34742878907029619444a385651a4d313e31c977d0c0e1eb468f85212e3a347447881730abe0eac67e818d8f9a356a044c02f0112025eabc8d3a811302240178097031a313a66cd43725f235ea0c6c1b70826074c5b2818d0e361594b88928f16d1313e04b802f16c11bae4b293191425025e0448097082618e4971890525e217e401786eb189e548c0a596f707560ef419d834d26b630a2627c1d3031a34f2375c63925c6242447c890525e217e40e9875506a606343e492e71a024d641d596f70fca052c3d995fb1a71025e31c92e3120a4bc4044802f012e349c9ad8cb682bb404481b4097805e025c68f409b86a204ea04bc02f141a282431c92e312124cdc48392cf02c617e40db80970c8a5004bb28c790e4607240a5809b2dee062467e83ab077a01bc61c835102ba50a4a92415d99b2089492c86eb0519025e3de80971a4502260ae808916c9227e31681cc8ffb10dc149840b0e3a0fac44f87fa8e331c5cb5782bf059643120aec15d011234ea0aec0890c724b8c48292371a225a1421b8cba81e7102c3fd4089805e074c07990bb031a159438d97110ffa2da485d80f30bf218fc01781d3031a15943288907259e1ff438c875501120eac40596b4811342ec07985f90c7e00bc0e9818d0aca194448392cf0ffa1c6420b8645039a06a4496815d068e242c49d890911f2241491b871b189e2d7c5ae899f133a1f340b584332a4a4d740ee8b6301b602240984c4f8eaa0cec1e28b370db21dc41908b4a8ffb17e431f85650ca2241c967871b2e221d543fe8d6702965bdc1d583bd189e53ba6b3c92d1a2a231464047fd8bf218fc2b28651120e4b3c38d87550ffa0eac1de8d6729dd5d4e20d84050905359e31f8347069a30946b38c36a9df0ceca14c4050ff51ff632285f90c7e15943288907259e242438d96f7029624b4a1487fd0f5a492468788c518f542ee0178b6101e600bcbbb8905246e42ea94dc067253514366b394ef0a1a25929a0c6392681313e31f8347069a30946b38c4e9f8b1f247e2572790161212b8bc40b0ff15c263e6840b129d3f169cb8d5b0a2a3f12b7bc6392edd54ee2f9953aad7f1ecc51c55a78bfa5c229e8c5fd27a155f622a8ff0aaeb569c9439422aa7302741a181a5051e0a140b89538928b19ac4a254ed8c7a1ecc98854db86460492a66c6730051049e2b68126a8f71ecc7fd54298ad64a629d4c14b2ae9211619c8468829f21140a74a71835e29c29bec40d065a11a2999c1051e7d4cae34f8206a58f4eac2365209814204ea8ddc49b258e28da42fc51f24121fd20ebc85f03ad28de2a594cc91c317e421787c902c65d4c295c90526564e42017c4592e9a25cc98c852b101e284cbf5974d12e64c645098a21005e2dac47083ab075e4e3c68348e1ae9a25cc98c8a13144200bc5b5897511664cbc4708405146e06dc9744a138bf24aa2295c52b1426182cba6896d242646ec1d583b9075e30f4680954302e6068c0a588f11af634e28ddd74d12ea22cc4b69213265e23842028d110c8606dc97481cb1a72052c6bdc63d1af5284e2958a13005e2d92135c26b07514686a07946a98cb18f49884c5b98b636ac36e8c6498b71b6436b8c5a9edb0ce407196f69b270c941918ae29ac3161c3984d5d8c72356e2fc957c968f4ea44aa4a5b8b8651ea51bcd170bf21f2421793628a5718fc51b852a94b318fc3fd4a539276258a26ac6d70bfa23e426a85cb26b928e62b08b46946f17e43299753120924ce1d783bb16b92386210938882d31534a1440978c9a1ecc407903c801705a4470860b0016056488d86430cbe4ccc357938b033e0eac3d684990a56152404b89332e2e071c0d48405146e349c68e94db12c2557251bc57f0f9218fc3fc895b12c223e43f285bd0bfa229c27e8d929267182c0ac911b0c86197c99986af2716124ca9f860b034205c4499400b8a56002c04b8d2292671eec343937c91e3446cb9e8159008a067a295c09702d22384561880d02d2238430586430cbe162c2bf88f10a560ebc68196bf15a514ae0b488e10c16190c32f857f0b16002c2958159038e101499748f182d2238430586430cbe15fc2c2858b001605ccbb4852b95be5afc6a0400b82d223845618097101a025c8d0852b0f9205a4470860b0c86197c0c0858b0b0a15fc56b88f112da4b9c51b8a391aba002c6ad48f1812e238432191a10b4645fc6b0978d1a1914ae8d0816911c2182c321865f012e05ccbae83ab034606940a5806f0a56161c2c58d1d2e4e349a295c52b02d223845618097101914ae0b488e102e6182cbae83ab034a01bc0d181570296468431d85f30b46190c32f85491586025c2c2857f0efe1ef48bf85ab11d623c447788dd24522584295808b14a6126c26b84b514b2296c4994a538c7617cc0a585ab11de25845298a5512671fe496a840522a914ae2d184af00de17cc054805b1a3a126c7b691bb09ae24cc2958af6926753b44998c54aebb1f240b491a111c2182c321865f1586025c40685f30b4616148bf87e51296484cbae849b1a394b1e528975ca34346840b488e10c16190c32f8ac3012e203431d85a30f2e)) (q (ReplayFast.packedGroup 6 0x1504c04c5e703c5601e1e39382a943076c0ec85cd0b9e186429ad4a10a6960160db9290b00700b4346851d3003134425043f587ea1d42bffc2db11455ff633c8230aff73ff47e9847f1fdd5366a6c9220a70b10a49c292eea71310749c457f98c864e02a71c70b25191856a4b861529c55fc60d7842103b15c6621796f9a5e248dcbf8547d885e156cbe0890528f903ce31c80f2a6174c2cb42551daa3a0f42ae9c54f2ba5169e2f785a6827317e409c56378be258da8abc60d2e311c5638a9156a9c717f4a7145b9876a16e2a80c6012a0151fe263947eabfb18e4b7c44c98aae1322a92c54b2bf951a60e89524a63b17c4a3452eb928e4baa492c1f11249037e31f931c81bb037406f52c1835e4bc491b92c0afef1d0c56857f5875611aabf5c0e301c233c2bcac6c9255551f6071855b2fd6195c30986110b7e0764a3e9794a8eb51d4bf057f3880a11a2bf8d20b03b55fb62b6961eafd7156c32a97c112095f969788802a65b10bc454932d25e2482abf1c2e924da0b8aa87d2f1246e110c905950e9d9f0b2c76757e1920a1952bebc027002a057a7b4c1451ed1570e3538888a6734ce40c44f619d4604647b04c5f956e01dc62f54e7881a539aa29d5c31a8d4f9eb16897301d6514a425c84b266e48dc48493e6afa30ec4498544f907a184ca2757c580ea5f12be4d31925764f9e971861327cd5bde2fd96f6a9b353644b957c58762063abe1c01d0046125407f8540af83237491b80e3282b076c0ec85cd28295ed60b181daaf6717ec95457b1aa1232cabd4c14b249128062a68a0092bb25745b046e987762d92295c1630bf21f24ba4852a8d131ba43444d55886e3552372c443286d1a263728688aa4f1674a9357a38ae2195abccd2190c615e2633986850f7d5de631c87f8a94706dca5156a782c65a9a9d4c639255222f690787fa9093212445e45a78c6a169a079c71d01e52a46196833318492a2e5458a9089df1bbc2775299ad9e181450849038bf21b5c481856b12124ea494c576f8bca01b2bb6c8b9123941be1de906eaebb1c741988770ae2f1ecc3f05509835e54229aac07702491fae34487eb26a954260709508adeb1b5cb7a537ba6f616aa260c4c10bd5512e39c944a8e7f18dc39f571182b2067aa5bd4b70ca153ce2b094f2ae1306dcb4d56e996c20ef461c55799f4e08d47dd552f91f63ff2a91c22500d954860058b44a9df42ec23354e7865e11a2a22c2d11fbd4f1698a8468920715ac32b48fb9fca1184803487987a23fc2057c0af278a184cbb645b7920621e22dac5b50f8616da19fc8fb067d318e0058c62a873539c45853d98f924f62a14c0470419500e1ea8ff0a7a30ee41dd8b36a74339047d382391f750426098813b0afa042285dd74911510ea60fd81f7075136ce0058d3a9acf04c409d80db0a9214ba5c4c00b1711319e11f965088bf116c22f8fd4989f48dc9664a4588ba3ffa4a3c1fb03f20fea3fec0470d61135e25a854b09ad02260178d1f0112193400545c582d610f49d045218d561aa42d9450f901e3ff204bd28d026d02260178089012d14360d787fc8113251c2fc80890a1a052c0ac81570a1e1714306809f2e2a29146278089128e14340ac81570a1e171404f860d2e2a291420986390bf234e46a0854d0ca242ec482890927064bc447c81730a42341419d93f1069a3102522c6390bf21ecc69c8d410a9a194448288dd25e21484bc88c6726a117164a3850f08260224286814b0c7200bc52285c527ea35ec475921325e2252c9e88d67280634aa6b3c4130aca359c42345c5948a251c2878413011214340ac86390bf234bc69c855f0ca242ec482890b25e224ec29085c51a9529164a3850f0826022428681590c7217e43d98d2f1a72157c32889051212242c97888f91276148452297910b8b0cec38d952e8a1f0224286815702b2052c4a385f90a1e183404f97150b8a1ecc627d3f51af61524909972b1296179c9c183ab078e1f943e68d010a9a340a2e2c6391a2a34e46a0854d09fa1944482890711ba5c7c96785c5118a14bc64080db068e04c2287c0890a1a05640a589470c7200bc6d98c4f27ea35ec475921325e2252c9e8850f1a565ba420294039ace15ac69e450f8c7217e490a8d0f035e143a9e8c5f907560f1c3f287cd1a02485467f4c4f8c7217e46278d2f1a72105c2af8651120a241c97892cf0fea1c6c4238d6721770eac3e48d5a9b6702242868159128e18e42fc87b3189e34bc69c8347082e157c328890512124bc447c8a450676359ea1c97b6948b1ecc1e383cb2af64f44620450d928e548c2864521882650dc973841b1a0a0f1cbdb450d928e24b42fc8089005e1434a6b83ab078e0f2c2908d671b6642eca018a45038e34042029444a8070d4caee50bb98fa31dc6128c752f1a252c9f84db39a2a3204b848d049acf535c1e3892d0f6655ec68a8c811a7210cc0d78db326a114364a380891ace143485d4a45948a1594423450d925a18e42fc850d0ca2241c9679403148a5c5c688450d925a18e42fc94030a1a34ac688840b0ff225944b088f311f2169c26687c90fc114362ca8639242a1c8c2868d0ea80731f490a8c7aa51f25bc47c87e0a17742ec49685f9189d42ee9fe88f1080a0eaca014d67925a17e43d687b32efa313e31c8d15190234e4a908d2e8137027404d49478c72) (q (ReplayFast.packedGroup 6 0x9f409497d8a52b4a54ab056318d320b44b1854998e860394a4c87feafdf1ce4c239478aef71ce42ae9431126a496e46e92f1301a496a656c7230e3632b2babc5fb26c55cae2b28654ae472024aa75715876a4d7244ec4392e2a2274a95571d8bee157c462920fa41e57fab8ac40b2ef5517e3a184fd0a5a58b2a1cc5f928bd2516a1c84688f6f25143db559d864a5672035c06b04594d9631c85fb28724d92b83c325083e11a2b52d4b3081248dc98f56818c1650b2b02d833120957ee2fc93612df94cb6454932d25e257ae2e08800ab7f05ec8f6408d82e2023490b418b82ca0ed40c55329875a4ca2ac6c7c907764b82ab6d59b281e040a7f7c42f148b5f949ef45b592be16d247ec43927b1117e24788fc88bb291422e845f1fdd55ae28a84cf094154e63058664a94f19bc3a5529587264a52a25c701053550ceb968d0ca54f1e249534d6fa866115240dc017001e02a2252c1111d6507b6ab5960505a60af476441518eb259d2064c5a503da1a6c247881b040e35bc06484a502a1206e2d2881b10d150763cf81f2a77b00ccb40807ca77702dc94f80ef10762202102c69304094e2e10f800505314d9e803901508e23f929b2c3ad27114cfe1d6958ca63717fc9b251b3901255b2528d63714a214ba6ecd3672c59375e90998489bab05bc0d296f1025606e60dc81e29ba325d4a534dcf8b025c1a6e2c0eb0856076499f97568d5f5df488d86af02b21914303819f27161cc26e0c6072b125c726dfc1592a3d361e0ac95fa98c3153cb914849a02a4c6c7f644a5909212922dece8109a24612084c75f0eca4752026c09f0c1a0d1cc2e98610b7a0f2c026970108225d140988d8702120034033817118c21b14b5284f49b0f003c8d941dd8a9e512a0b6cc472fde3112026c09f068e04ec2c381312e8a16f41e596ef078e0774c30860d1b0e4f6c8ab93bb034205b4621804d30b6003c084404d809a08a445a404d89ca1b14026953305cd361e2de83cb30c206541a3809f0262105c0ab8c61175a5f8a362c8a1254d16f604f921730c205c42de96ef0c1a37022dec09f033e052c90b817302e2179c0b0981903ba6184c2e83470c1a52eca9c820b0412565cb8a972b2bd6161c20b87c12432073436784830c66615420d85bd1842373c6e28cf71bae61646c645bdab5a16f460d800b1b7d16f62f987c926f50776362809f068e61740a6819f2976485c0b8816130321834c30813b0afa16f42fc83470276152409880db033e052c32698551b0e105c3e0815724320734241863308361944482923703ba06bc9fa8d149b0f17e406d84170f82055c90c81cd0c66194448288dd30ad16f60a6971b17d6058431c83470c9a615409d85490262036c20b8483083637446ea8d870b7a35a26eacd1b0b7a06bc6b28c5d19a51b16c30809f0c1a5bbc36281711b830d1c098892d082e055c8d9941c8b7b06bcc228859246e2414328951b0b7a3704adf8dca9ba337546c78dd11b8e308c2ca951b09fa5c7c48246c5813e18340d081572dde6184c2e809f068e18343628dd92d4a13d425f8417283a04c48d9c0bd2fc53766c308c61813e18340d0834716e6461c0a9813130b602f48d946c58d8a1a9c3508b728d8b4e0c1d5809f0c1a0684c2e83472b2e49ac9de84bd09ea13c436786c70a9260ec3628dd9188e618c31a863718c160ee30f84173075618e3e49222a77b027c1a3860d03426174acb9861082e054cba281312fc61bcc05e93bcb0c30d1c0fa81f9082e0b8ac2ed74530b9617e0fa81f707960a12c2ed58903ea07dc33e8675013e0d1cb8883cb0de622d44e45681ad02080a911c5f92445616e442926b0d4e13d2c2cc1af18b9615e5f08bc717d2574c5f1585588220cea806c4fd0a9a1c6c8068654b0a7159c0669817304b57dc0915821b0426092c28c0230042005ca34584fa4da0ba4106584d8be617e46a440f581ea279c4f18028a99b07d4a66926ab097086462150d5a986027444482849c8b435472286dd1a655aeeb5d8cbeaecf5d9c89f875d22755d9e3b0875f2385056e303815b2ecd6126a0d9636b08f4d9c2995845835e05ac21981dcb087159c2b68d2ab0831a3435d84d30ec61b82c1fc69106ca128445c8870ac2b558c023926d24d60ba43378ecf817a0aa22e6d6151d9d13662e185cd09b1060e2ff85cd03061362c1ec44f23d95e6632195d48bc7067c0d281570bc2178c0b89798b07719f433d81cd038e18ac31381b525aa05c436255278c9606c4a93583982ae071ac1bc657306b4bccb7e46578bf2195ac19c8dd25e2529ac18c7b325594e3e1e3938eb05f190cc08582da842575423792be862308641884a01a5e223743a18a010ffd60ae0218212806b00d406742f780aa0bdc10f582980be09840555827a0c241cc1209040b04b3e4c7ca82571f3d608e0d881e6ac2b608cb0a82c105863c42b0ad8231e060b34b0a5823859e0b441628efa9d9f608c7678ecb05a65852767c2c91d9d608e8348ed7058e41f2c10d821049a09247fa58219fba09447e954f18d9a53c2c0fc459126647aac0ec7d50705606e38982a2b03305bc90b58178c6e159c32a54d58c6e53529aac56d26a9605622c8088a627109498954c58ace5314a285813a9f20f42c08c1b1301f104c0e6580d8b961ffac05c369070e00a41048288ae0f03e4b8386210c4a) (ReplayFast.packedGroup 6 0x536c03797f5242d0f7604c83dd02b605646a0814b299634da4fed3572afe340a1eec6392c4205bc90380db120a237425a85530a660f743a18cc48d870c8c23443dd82de481c06d942108361b0a0adc09902b60f7452889fd23764ba24fec16f02b650849ab8099240e036c20d863919fe17dc95f8d470f9227f44b452bf88361b0c6628d0b23e71f54c494cff82b618e404c83dd2e024d5c65c8cff1a1e34d43ea8d2d2842106c3a1846f300214d4296446f8a9a34aa1eed4210c1a4afc23781c682b70264528816f240e036ca10841b0362056c6908d251a521f243618d1d27b62b5c65b81c90ab61d0c319853507b91b0e2a985352d2a58aa29ac5f90f9218444b4415b813229440b7920701b6508420d91f302b6350c6a88cc11a6234ec3e48743096a13f429a415ba842106c5288099036258649f8816f240e036c2f7815b1a8e34fc3618d3482b718d42f781b12c3202640b7920701b61f249ff8d371a5a157c0ad53ffa7fe32ec65c86c38a9a1b0cb7353ffb126622c69553f19a7235346a48d41197e1f2439f52e994a236fc6a451bb8b46350c6a88cc11a7656b46988743237547ce52894210836183495f81c7075636fc20291f325fe4dd46a851f39a9a50e46a449fd8aa6157c69b415bb12a485204cca512842106c0d8809902b6341c3ea880112da25bc96788f913fa113c6928d3b25ae320c20a92e91aa26134ad6909693fb05bc528815b240e03eca478a2714464b54a1080990836341c3ea880112de23e44b692130cfa352431e8d51309a56b4a9d93f10756310c0cf80a3312e34ea0adc09913fa05bc32281592efa446c0ad867d2e521f0a4fec09902de481c07c9421083647cc5728d0b1a9a1f542f7863513fa25a28f9d421083650dc4b9931923e647bc0b7920701f22b7c2b38d38a3e7508420d8d57a86e25cc98c86568cfb19140ac8607305914e620d943882930c8c1d7975a813305bc90380f914a2508420d81b125ca626404c86750cfa1a0c3438a231306278c50191f3064641f4afd84050c6a4ba450e40999aae05bc90380fb291e2944a10841b036214e451392d5257e06846a883ab070a5d446df8149309a00a49ec809927fd14e66ab989925ca5084224816f240e03e407d948f14a2106c0d8864b2dca4afc0d083ab070a0e440a49741005236fc04c81c90c3e17ac407853930862b7c57285f92811610ec219028adcb056496a8a05143e62745194d57b1324b940b7920701f203eca478a510c1a355c96a8a27130e28445028a330ada60da6abc60d313205bc90380f914a2508420d8d571aa233145728d352dca5fb26abc60d0c0e62649728a511aae34bc6988d0f313b18d4afd4d578c1a181c0b7920701f22944a10841b286e25cc98c989d15c22b7ca8d8d5715b562764b993190c0e626452897ed1a9234ec52892e52e1e345ac4cd421089205bc90380f914a2106c6928ad71a5250dc4b993193132181c3068d231a3a15b4a8d5899a84211245288d2502de481c07d948f141a282496a8d290bf2106c0d892bf03420eac1e4838527b230e40a486dd0052026468e56e5a5fa5b929c4c3af27115b9619196e508d1525e903801d0046040aa0dd2e51a152946b4085490c86182c0b7920701b6508420d98990afe1614bb4949728360eac95f814b19b2294469f54979a9a525c69c541bad0262642c294210836506c69a989b8be65022a0dc60b02de190cc4c96810b0a5da42bf8549240e036ca10841b036217c4a048d3f28362942a04c7b30f925022c4cd36d310d625e2d595310fca052c69883ab0c164afaa4bcd411a5e12d427e87c9292e1d0c65f58958f66350469784fd096a00bcc24942102de481c20d80db2d2a14ba528cd4d1a8e34d425a84fd14a1624eb108743120a4bc43ff58918f664b62a33c3470905061e18984828307519c0a5818703121f7c0c1588f81c2110c0ec588d8086067ac45c42d0e7d049e03b8126b11323e4a9d52b5a66e4ad2c43c80d158562160d79340a8bf18dc2a6945ea95f52bc0d2573dab125cf2c00c4390e86201ab20c05911294e2e0fd81f7073d19a6348980083e70024002837b03e619a411052398d7e1c0c180938a921f48ec43d92390cce243a36fc21f2c821b7ac41c42f02c64e72c40ce9723a213448de587f8d421c9a9bac63d0f664dd2c3ec40d20f961ee051921686230c7c188548f82e2523a9eed3dd0ca561e691f870b01820a9ac3bc4091a3561d62048bdab0e72f7c24d8be48b3f167c1b9587182965b92c37c16f240d61b60b781e2b0d702246624af5953e002c57a5869ac7628cac33c0bf02056196759810d1c55618e31f8a42ad535aa452a58618016316ac2ec6db1a6902ee05d81b102016166c2c8f92acf30b4434c9678b0b70afc824567f8cda59fac2ccfbd056e3acac2bd49b15c961568bf8d28b0931ecc5f256f1af22354aa88ccd5179a10cc66454b78e761d0c6544df38db20ef46f9507da17611a2361c637296d137e36184df0df1418e83195a92a22431a831d06320fa0acc827561d81f25872a1ec16f034a5bc4094943ca40301d42fa92012d09611e0dd81e2afbb5f748e9583b84ea494a98ec14523ba11141b9489789364c723a3c74729bd0f0e1e1889728395db6bb686e2afb3065cbec52878062598494391dab03306dc1f990b4b01b0b7482557d98082)))) (q (q (ReplayFast.packedGroup 6 0xd9438f9642845f2404370418585560832008c1851f823e1c7e3868b104e3e4438b82ab002208bc1388a18845f3f3434b84c7041a083c006804700863ac433686a71f0238a428e8fc91fd622dc42a8fcd187a091c7d4822f06ee0e1c9f58fbe830b3e1c34588271f220aac1d58dd1041a083c02380430d4e3e0471496b71f92096c0c28b369ba3209c7c88717002237447e187f11f9937461198f871f8e1a5c4138f910e2e0aac75580113076603412e8fcd1f9238a43ef8dd11d613fae01e927c9f0f209c7c88a0f8556486a345c8271f220aac345921b1f8d1a2e4138f91141e3aac7f5827104ea3f2471484d109323e1c3458eb09fd73aac4138f9105563facc1d8fc89fd7283c71488271f220aac9208fc709a23ac428e8d2a9f0f3e047148fc1033e06145b14eab8e2e2862507c717141e28626bfc0430419283e4138f910556412a413c2b905a23ac209fc13f2d1900ae38e8b6c80230aac921959f198e08cc015804b00863aac507917d3076097413891bb1f963e1c80d8d7f20565f2c7db81f1016a123c35d805300fe209c91d88172cc204fc1bb80111fd546ee15f8f811f8e3f247e08fa909a2600c0c28053118220bc03f4eab84660aac75589fd1d823aec706983b04ba09c434b8ebf1d5e3ad426886bb00a6061403f8829105e22e448084a10e3e1b82510ca211d6e3ac415e8ec08dbf1aec36f517d9c760afc7144f8380865b02721d67d246a07226b3cd671f220b347e14d6785760adc7cb468b8556567c444868b0d5a0aacc1d802d008e359c106823304ba374415f902b203635fc7db86bb00a61b8c48e8921117220b425080cd00f937467e58fc91f8e3ea4c0184d10d765db26bfd02b09a2406a6b3c2ab1ace011c44486a70d5a08341388a429acf011c15582bf1f9a2224353820d1f9209c43ef8fc0948740d4a63902a944328847e582bb2005288616982bf1f8523fe81e90310fbe3ff22d2c2ab143223fc67f86ad14862224025804314420ac47c08fc71c5204646b38fcd0b4a5eec56f4d678d5a34b2510c8ff19fe286435682ab14423b14696d7930e5d288647f8cff1486010c706804b1d760aac50c86ad11123aac2d28d2d15be0cc408f8ebd1442352a696c7ad0d5a2224bdd4cff99fe3ac41568eac99ff0b0c1588f9094870aac4518a1894431e2c76348ff94320aac7de8eb3056e3e4c47f8a210096228a510c2ab056e3e4c35688891f061cbcbc98fe31fb216943228adf019a34e247fceb3056e3e4c15586ad11120724396872f0cfe1c147f087bb1d660adc7c982ab11463f8c75982b71f260aac35688892f761d540db8f83001a012c0218fd91c56169456f80cd30ca046c8ef8d7f1e663f6c45b829301761e1c47f852723f63f7250ec4c7014d28664fe8a0f941e0b2c15f8fbc941f3f2c1588fde93fb3acc76082b31d61222e3e6888a91cf01dca6d44d989b24c6a441c6092916203496945b982ca16e242ed3ab08c517262e485c72721201e430897510ba238c07194a887fb623c1fe935a8b7f25b442c920b259916ae46f8859282914d6a3581c88a673f5c23f8ffe899750ec2f544b7885e61f2188c42f258210249ef415baa1e20f4a8b4121896a13f46b340f5869a02740984099a84205bc903841b01b6294404c815b01ea289c5118d432982330457081211a4a4d5c68387d50e86201c4b888e311060c44621805730f634c410bc4b50aae14ca090c0f514a2056c5138a2329822b8404c8d43042e294404c80f51a86132c25b85cb0b7e14d40ad8a2714465304570816f240e330419181591a9228840a580db0c7a1d0cc199499107a23ac27e85030b5216ac34d87b108be00e40198120899703d4528815b02de481c0ac8d490132350c0a580db11ce14cc46f92130995239e52880f50132350c3a18cc08a6b03d4528815b144e288ca608ae102de481c66080991a86036ca10841b096a155c23744cb9af63542237c743288d0f768be93511989049627e8a4281eb27f40ad815902de481c06d812501ea156c1ee8d23196e1d0cb02951a87bb50849ab89fd01ea156c0ad815908360f746a68d0b0bde18d4abf43dd8ab617e43e485352d76156ca4c40f5824a0f740ad815302ae05bc903942111ce17bc23781f7004207d44c18a09141e4e0c04f80f52e020eac02b8475140628bc4e48e4311f911be1ee815b08de2844a608ad888df0494237860d02b605bc325809f29825ae43428a0d2e824d5c265446f824a11bc47386350bde27f4a10841b15ae4d5c56987d50e7e25a42a48a1888df056c0a9815702de481c23794c1159111be01180f5130d04964fe83dd024a15242a6855b08de285450cca192d62261a50cc15b29822b6a092c9fd07ba05bc90380db024a239ca8d890530661d0c56489e313ce2c4465c48e782b6056450f8a1d29822b7a092c9fd07ba056c0ac816f240e036ca10841b143234bc65f8743064604944738dd0943327f41ee816f240e036ca10841b0bde18d4a8d8905122260cc3a18cb914320ccc0924a199852550cabf8cb2824b210c459846b257e04924fec3dd02b6056404c816f240e036ca10841b143628646968d41298232f456e91bb13fa34841918cfea57f0eac037921693fb46ec04c815b02b2350431a85ef2842106c4fe51bb8132056c50d8a1929822b742b38d3699ff546c48888b31086) (q (ReplayFast.packedGroup 6 0x1744669816519f20d4c404858b2a9e33c42d6866519ce33b43ea8cf50bda04822e8c9ef0c021654224841b0ba20ed44648473101227cc4fa9409176651a467948c98b5a4d7ca048cf28ba35fe468445959b9e11242ca8ccd19a6190c0398cca8b2b5bfc66289ef083618041da93d90dae32e2090c4b50b2a126c47a85d11192238c0904c958e7240ea4f7c09916950bc604c8b4b0bf627bc20d86390faa4b0c4b489730a924c6417895f5197a556c65d42f1869a0d1c1784b418bf657824f7c449196527b64f6855313dd0bc6223841b05e232d43ea880112da4b3c4628cba91fb17bc4b442f185e231b21f3c3e7054a19fc1b842f1984a0bc447e837713ae0c0c64a82191f5a0bc41bb83d291fb3094178841b088e2d0447e8c9587622cfa5a0cb4102ca5f44588c89312de4b0a47ec41b184a086417887d527aa25bc449838302ca2cfa178c2f111fa5ab458848fd984a5c046368c97190e31dc64a8c7b0bfa23f264ac6dd18f50bc64ec8c252e0205bc636821926060a8464a8c9905e22c464eb8b1085e31be461390a1217a11dc24090b305e2429264cc3771bb661ba64acc25192e05bc9c186f9184e3254305880b22e5325e1d98c86992b05bc9c186f9184a0694048820d13ae05bc0d1943d30412efe1d69312977b0c945224bbb887e1cfa4a9c97111c628da429c16510a52546bb1876c9117222c456485380ee17fc1d692b5031d136603b86d70ade4d744a889532452214c26c4ac5846e44324edc00b13b52b062b7842d2b392afe1dd943e9533052cb534a718b161cc24fec3c729c1201e305880925a50d6e96093de862323044fe880718f20d6c321970d2dfe522c5dd96810a920c446528ac11956328a188d6810a920c4464c8ac5245632a2188c311157e4b044ad80de86230ce46558311192d201e1ad96810a92190cb8696ff158619345df8a991d562edc5de880714e232540058c9a977b2ef46514eaba842318623995f895331934630936d153137466308a9886b75bfc55d948b190a06dc321835b301e31e21add6810c865c34b7f948b15860ce422c835b18fd32ae21788c6993b153c38d87fb0e72324e92d895a98c32b040058ac6977f1934a458cb1194a002c9b68bc2977b1934655936d00162efa5ddca51176d2d0ea45988693fb23044fe8a51177527f6650864d00163272463c739100e038ca5048c18c86231c63c88c11686328430083bb0c9a32740058bbb036227f464592e519262d16204938693fb05949b449218bb647b248dc5f30f665762460c91b118e24821adcc6d2c960d6c4608fe092435bfc3aa872d12422b0463c89fd064a31b24fec71b0eaa50d2490c7550e5a5bfc63c833918fa1c6ca1a491ba9163212463cc7b118e31f2254d47909fa1ce4254977b12e2043ca3848c7918e1824321948b2dfe5c3432f8549123632a465887c9158a13f4a4c8c6c923718fc9ab871b12362b1c6488cab2ef660bc3ea8c9b095210d40878c609237190c63f80738e3618fca3c896d259e01ca463c8c7177a190ca45863f2e1a2f145e1970b177e12e4a3c8bc112da1eccb7048c78c12231c32196ff29165c3432f8ca71582329465185491241231e48d88c69243038ca3c880712e2238ca56491b8c12193432196ff2916002cb86865f158e32c4655854901c6201cbbd9455293a0c4c19b8c91193630941e29358918f19345a2800b1691230629394b68243135c03781208c2f01d473044c98992231c30b94fa917317fc9a448b7896a620a42ec0e30aae12d40b19491263520fe9f18cc6907b17fc03b9488905f49a4a7840838be2126c2a584b5010509be137966e905b3ed41288f8e904f0594be847d18296071a3e3ce2f2ce23eb21d1c6790fb20dcc1d1478386a61222345c445090919a631b94c48b8b217498d4531a15a093485145118c560732248c049095d123e0b297c486cb1714ae2945086c3066c0ca85ea860708ac6ed82290cf6003427c407f8af6537a008c82700220afc03f8eac852b1c8c5b2407f80fe004415f8a0f1d7501fe00882bf104e3ab403f8011057e3afc00882bf0e2e0aacc1d89fc80ff209c008807f091d048e3cb881480ff01fc268868b00220afc1598eb3301a383203fc011057e0acc75981230d16004424882bf055601fc106980d041e0034706866d045a3abc123836480ff0a5415f8701056607c415583031d7211c41aa835706c23abc35d82ff06023a6c0948e0d0066091c03f436186063ae41b08e9b060e3b0c36487832d2208b21b0c6cf0932376c094812d071a38342798ebd06c23ad2181c2fd060a0c0c7578ec32c7a3a6a1b0c25b2c89048e00882bf104e048c0198ead06c20afc1398e0c86c30afc1598eb28247209c00882b3057e048c7598ead0d760d82091c011057e0acc759812300220afc1b08491904e0044247c2bf1d590d8612e8eae824708cc1b0836500220afc159882702450d861198011057e1c0415981f1104e0a5417f830105fa01fc091ce0d1d6609cc756407f8d2e123c029836112362474490923b0cd622e441696610b2e55ac33484a300fe01f40b287d10e3e14442fa8123107a210446e8531092217421b0c0530d2e123c37186e130821c7c334845f116e23043e3923b102e20bcb30807f00fa05941b083b502460e04449883e8d171c5c51043658d7613440198697307e) (ReplayFast.packedGroup 6 0x4d5c325860f0dda1a0433d874907ae009c3428375002a19cc00e814d0f7e202c3938597069a5ad4118962713be49642a98285026e13b43784597829a4d5c50d85910b2e16645aa90288b3329042cc89908c1f037c9ab83d7002a1a04011867b0ce600742ed92070e9208c40818883069a25ec307814d01420a1440596b524b125ee0d8864b0b3a25ea441c1b10c961674441897b8c8a5b32441d789004e00540af86730cf61bcc9ab8681125a202c39389df0aa75474c349175245a5dd206fd6c9141a286c2a980df01c65fc443089752df9037e2a9810b01be32ac4da4857937a270c34086850ce6259c3dc8727137e1eccbe9455381be2cd453b96c90aa6286c340867b1bfa215c441874910263252441d6d9195625ea42bc00b14ea5b644c740df966a29dcb648553141a286c06f8883001629d4b6c8989075e215a441ca2b035e10842048f6c81bf2cd453b96c90aa6283400a80270046007406f8d09136e2904b6c8ccb1312268419c8a3d07765d5206fca77145628342a996c914ee2cd406f841d075e1f346e288ad11f2220c536953b0bda5b3c53e40df9bfa4e2445592cf16b25b6406f8a749bfb264cb6c8a829b8b0ce42354c65abfe546c5394bb9813226d25aac55b0ab2264a53bca77166b2834b648a1b306e153450b4a778aa629dcb648553141a522c8fa96ad13a226441dc83332e9529de2778a2694db1f342499389115a23e484b953b0f5a207453e44efadfe13ba40ec60525e913c63d9881c89df124c00a8495003a1824277858509e1291e0b79382938310745dc490388461ce452245c9938215560058a748aa728cc34286730aaa28342e4881512061ee49d385532c025b5c53e4553943628342e485551206154c2ac8139081218e4328890712224b3c45993110f662d522a9ca6d150e2a0c53f85532a361ecc59a8906920728ac50d8903150a29bc2ac961f120e4b3c06f8a789207191448196d1133d240e32283bb144e240c50849c582de1bb22aac64707ae16743218555135b06c4b6645558c9a17242aa89c3150e002c53b4555941a286c2aa8a6f18ca25c4471921d14f1155650d89ad13761554a7a89bc935b1a042e4867b0e924e9c4d68a1b0dae1ce481649ad8c9a002c53245c9941a286c4d685c90c86286c1eb86810d0a259c3f79527148e29e44cb922b1389291e321868507ae1a043f79527005e37144de45c98b16191c1eb859d148e13f432196cd0e6206a40d88dfd150217244e24dfd81123716b8789be948f0f5c323859d0c865b3453c8089036226f24fbd2c50ff526b65088a27142e286c2fb955b120a2374b7380db246e18dc27e8553141a37f44fb8a47083a26b4a5889c4935b61bc9b289ac93ef27dca4389c493ef06bc6e289f69bfb17dcc1a955a9af70ac47634cf98ce6005492c81ed13b113c605284f099d31814b674ccf8f662972666d1012b3e5b6a4b3c6032d9d20763fc92cf27d11cdec4989ea89df124c24a86090b0a13ba2cbc01d0046165a39ac5ef242916660858a1b0d02008c33d801d024203943a18753020608c46664501835e14022cbc103304503a6bb5897e81cf1c6c91b86390ab206bc0ea80e701d253544b3900d0b2e16646fe87350e6e00e440e4ccd9eca3d9c1bd8f50907b20f4832905105623b42665c16f292d172631d85c898cb108c6324cab82f6525a2e4c4230b7e172447b4ca9aa9640c2652c3ad031d319639c8802977306bc8f44b599326037c4c74b55ae0e27c259ad2cf18c92b3e21495e095971ecc31c85f91f89299e2fc989083fb09ecc1541ed83fa07b2528c43f2bc1247e2a496b114cd20f641e82c3056e432241ecefd055a3baa3f0cecd1dce0ae47864665b04a19422e8d5f726a916e60b1883c87cb437c1f2915289b709dc35841218892106c09084da89c319fc89294ce82430264332407380e633042e886390bf2048420d87c912d215c456444db998201ce26d8cc50892106c03985ad08ee174427087310af21f842dc8ccb09723332270c7310c12192c0b794b509c2139cae6891e8fc32d4425c8b528b7350dc4b786410c1216e22e8cbb9198501ce6628bb90892106c0398d0919e617cca0483b514a101ce66284db083650dc4b69213259e01cc6bd863d0f66052c3fc84052f3101ce674864300e65c3467744db9972136c5dc8449083617446848cd3286e1f24990867c8ba32ee43f085d127aa25bc47c84db19f21ecc8f88a51a6da2d623f0c5d127aa25bc47c87d50fc25c5466247e18ba24f544b788f90faa136c33e8a5116b519f62f886d72e2d136e26d85d1177211246798ccf0cfa4db45aa467d8faa4f544b788f92e2a33d226dc5ad08f211dc5dc81210892106c662943709b625bc6848acf266e19f4a9b8b5889b71cc42a48603098e50dc2fe87c90dae25bc9ec88f9119a1f843d696db1bd6126402484db00de52d459a8b4d00ee2b2a59ac3b3076a556459a4ca38c8646ca64dc10f1c1932663218662977316544048ac31771325e77c8ecd055a3b9a5dcc595101216b409081b10c864b4c8d985db240e55b40e449f3882e2ee24f7c491039114be25a849b09fa135c9e5852e91eb0ed4a04459581321652464d43725e609b22caccc1169611242ca466599661f54bab8b4a8ba3111c65a459588362d0465942f1abd64aa2090c2f1198227bc2248dcf0b2a))) (q (ReplayFast.packedGroup 6 0x6b45498b9f0ad22e423dfc1f9001e008c05e84f883775c140dd4795a046147480b47838d3258e2092c55102491d4e81987530eb61d7c81547539fbe1d5c7ee41bb83ce06ec150473782f65f9a33dd03b20521d6481b4599980e1ecc60445958ce250120eac42d261d06f6aeb836d1fcd04e622193e680e706f403981d5082600540138083b00a071a039c59903aa28cc50d8d8700e61f040a696ef2c7604e453e8a7513a229ac31f86dd010504e60ea8d871466166403987c1029a5bbc09c963b0756247c632890911f25412039c1d50b3201cc0e98a331436008c00e81010b2a26444c785f92ab6241497886e512fd165634286731b0e1ee4b1d85948b3342040ea41bd80e628cc0de85990016295a2ccc073005e28ca0deca330c9a01cc0e98a1b0046007404481010b32203c79f40df8c124b4a039c073140a06f406f8a26837b26d497289b50cf61cdc2ed81bd002a009c32196cf02be072239bc9b50cf6192c51986ed0bda180c39b934523ee268c51d8a5d083623d239bca33136a192c37686030c1217b433d8a1b23ee106c39b8a3f13420eeca04473788360ebc3e6940914d227c4a928a728cf726d4325816f0cf61cdc30592e50dd91cde4da867b2e0205bc06f864b1466297c97292b114821bb420d83af0bda181ca048a7c8cf726d406f8073149e190c33d816f0c96182cba086850fb6197c0d8816f0c96182cba08023003a07940f18391020604aca5a40e792de51e206fc9b50c9601cc39b87532e02039c524860d0362037a073c0730ea65c04263864b1466286c249878303624d5c88d94210f82037c52684750c6a039a3c1cccb0ea728cc0398a1b0f2a1d4c5249357146a1f344f4863931251d4e2238023003a57bc081844725ca19345198681004619ec3df97892a3a58ec3c1880b06a6120c3a98411054a43ac4f34783888e286c340867b0f061d4cb5e91d88f7f4d142ed96ce8f2b28cc3ca8ce92c751e5667481d51466286c2098795134e26942a687d127e91e569ab8a3314361e5451f87cd076a18e43df8d5a8f2b075451984130bf21f4496c4737936a28cc50d879510ae1f2431c96cf0c0a1cdc52a48578f2a5b3c30285db146617e450d87c90c72215c4f6941912d1215ec49988b14c91e5642b8a330f92286c441879490af28cc34286730f7219344078a5d0f66215c4f5488394661ecc31c87c90bf2194ca1c93731212116cc44485794361a0433d87430ea64762402c743085a201240ed34312091e56539988b13e11d263d98a688e570f2ca5f460f885a4dd22d5ca530ff516762ae88c68aab00447ef4553819a3c6a296c5fb177e4bf4ae44501b0665f82277c63709fa14b492d87ff120a170432841d580e628120cec8090b1654e2039c0732d9106363d98a7c81d31f242fc958281cf007433d8231002a19cc1e5819d0dee49ac45a89cf138e1f24c4940dfa6122712039c0df07ae286c039818d01ce03a40ea86850ce6259c3dc84ef1716005401385010aa6057c0e345538d0a19cc3dc80150d02008c20b82a70e5e61a492c941313b5140632188090cc615249af80150d02008c3398349069e1e3c3ca82a70422140423d88fe8a03071c0f6814b11822664a49897c891b058c90041d581d2155403940e980e64b044828a1281cf063403981af0aa6039c54189ab268210dc4fa40e7831a01cc50d859d01d21564249848d0d0219cc39381d502c6195c4828907246e4b3ca598977147a18dc073924683ab06bc4d289a1086605ac62e899a81d303a450d859d0ab201cc2a9818d0d0219cc32b8905120e48dc96781d5134a13f431b87272e3e1c6c6f441d5943615640d780df09261a0433981632d0a5dac0ea841b01b614042c687270b56105c4ef95cf206a2074c3445ab87ae16ac241834701e627522d5c0150d02008c33983c524d62dcc1538cf88a031a0433985010e56277c8114501868e04da074ca1b0b3a15640398553031a074c011801d0202164479b80e312f2156432b8905246e1404074459d944e154e0398967031a1a1433987b90aa61f249cc87b3134d165e3d98a7e8aa706340398a1b0d0219ec3a490390f921ce49cc89aa831b01cc06f84930cf619cc88d85530b2e1f041e586f32dde5e240c6864d30d26184817418d8926446c06f85970f820f1c1d585531436289cc348a1f0c6a28ac4ff85590319165e03981d31436008c00e81010b2d166607189868b2f124c88d978930d2261c2cac0e31e79154e06f88070926446c03981af143610ec2ca85532c5e10ec4038493223606bc53e8a7501c613f42a888cb0b55165606f88070926446c03996ad0272289c48f96dd25e631922a9c9911bea2b7a039c9b50aa6037c50d8023003a4d5c5dc85990b2a0d4c08192073046176c03996cf0c1d16569ab81b10c960f5c2ce85952d9a19142cb4595a6ae06c432583d70b3a5b3431986451732183c2ca84830756215c5208a7d086a502242bc857086a28fc5658a3c90af1f24a0489690f7f1534539460f8f92600421c896f12e623e498c860f1482517c51e460f9732285caad89a9276e29f22ccc1b10c960f5c2ce86432d99154e1eb859d0aa6191c32189ad10ae154e4da8bb90aa5165e202986913fe289c4cf87cd076a253a2a9c0df26ae154c1e9867b0aa619cc379860f0d0a202cb6787b911fd154e30796cf01be) (q (ReplayFast.packedGroup 6 0xa8c150866f24bd29b645187198e3229b241fc83f0b650ab615682c31ded3b2e7b6906c9ce739cc76582d130b53b2e76582b91dc93e1e7c38cb5086a32ca7c3c439087e33ea7a8cf5120c93e06b598f809db73b6c158905a9f0341341599074973f02d45cf96309edb434415b8f089ecf45141688f089ecb156c61f4f51a2460ae48644f3d9dba41b4158905c9e3f3c7c84182ad21d13c7e15995e89e23098c9294f0dac26431277ec057051d3bee189811f02263d82162c313269a0b141618f2a9df340dc23f8fde9dd706f424146f38d4e1bca200c1b7080110de36396731dd5076621b81d8905b3be44168fac9df33be47fa82371f3d3be611d82451f293bae0b992170df137762b8877098931b34b39465789fa52620decddd037a195c222834706920d046228aad185230d46218c490c7253626eec1bd0cae11e41a483410b5a190ca51814b02d930ae39d8eea8caf30ac1a38349068231145568c290cae30da6d3c5ad1586057a624c569187930b607d920c985706f40908449088e11e461583490682311439d8c351ffa40ec6ee8fbb06f63fb41b7867924e506f66158341037a30a46168ba725624b9459b8c35188e0ed421f8ff0985b0d046148347155a0d246228313187a1c6c2b48861aa1e1cec49a876c88630fec9448400837b30ac1a38349068206f2181c0472cfa19c493541bd988a2ab461489c9186e10c46168c3510c22e9c1818ff11b4e06f2430c0e1308a21844ba9220985b30dc6148c450e6e195e5d383fd835e0ff2218cc37185210c421b8c350e6e2e9a0ecc0e1035e076498686568e6f575c0bd81e90e6e0e8c9334c2b98ca0d0477c83c718565c045d44c2b989230ac21a8c2c9df30d046328ef91df6110c5d34efb868230a2624c439087e312277cc34126ae0f4a775d3b328613196240916097532ea46328c2a812302440cf4ed181ca11ba331c80d0cc521ce34a88729d9b02741a690d5050a1a9c1464ebba7ee3ac60d894009d572414c0b476b8ffe4ecc3b54e7394d241a486682b71e05398631e83bb1caf1f243d98e55a7de54ea458c46905e322a445892f126320bc26aac323084a4eba5f7c32317db10b483e443d87e2439a069c2d101a503265f680c917de10c421e8bf697df35545f742bf8fc20afc168904c9bfb06bc210931508cd37d6b6d922f1bd537a6963818e9b8b1d5cb3a4dab817a040a6d4cfdb1c6e046475e4b9d8a76163a5ccc69304a6476a14cc70306020a62437c247060200b4437438f871e17aa3cac7951d790b8635682e1111117d65ce8b990bde17d45d04da786f63eba1d8cb4b18520ec46594d938aca483caae4cff886e331267cc71b1b4d33a6bcf95e6999746b48b2847d230132ae35286a30b65325e0b99806992b4e6c3fd4c679b262b2419c8cc28b3f16842cf4c6588822e9262ec3d717592efe273945697731d6c37f851d0e490bde12082f691330904b6982f690eb226443a4b9fa51637da5acc53b2c951dd63ba962496ab1a7410342f585ea596a59ac27904250bde35d82f68dc31a4c11d86bb0dc12c3626380ac95fb0be46334acb990e1ecc6404ac58f2e14fa55cc051022601f253fcae50646331253dc59b095d21de1bd89fa8bab174c2ea45b78d7e595c2db874481df21dc41d80ee94ef0abc7884a7394e629dc77282bd1df529de16982bf218d29ce78190cd0576447238cc7192d5e0ac486f4a6d8e32443a534ca6905860b2c158905694d329a476b82ad1de129a615982c51d91294e92a87fd0b65293eb1c84d32be529061db8c46947f19b4a534a3d8ada15c46d54a3b8b365ee250dd0c123a6091c74c49f5803a008c07f49f18be24dba4f6cc1300ee2cca4f5c9eb0ad2159457e49eb95f615c46d449e993d23c5c8d88519237114f632485dd0a7a18c24f4c9e9238a145c79549e98a2a147478f49db91f24cdc9e449d588d64acc40149d1ab5a35424e7c6bf250d219643281ff806207fa1fcc703060202d4b28926505310fde1fc83f6938f325c4e39061056241324e3c2c3056e43124e2ccff30b1264e31c85f92b2651ba4c5c7b32a6125fe4bf8a6113d60c9c4c5497f92fe27d4191899292ff0c9419c897e938710bc99649b7860e4eea064cbed2a2100ee01d80c8935b00dcb3c473d864e1cf24bdc64512f525e631e8978918300fc460418b8c02062a092c63f024926ae34b956a8e6b18dc39a45df8b42177a492c2bf12491d1e16d92708a0b14143a349a98d363faa4d3c0433051253e24b894e934b5b0c03949a3ad8a01ca26dc04309b5030e06196aa9343499c33b928c842b4e2c10a499b8e222ae24ccc5f326f5262631f8a7a92fb17ec99d473d81ca1cf24bdc6072ed125e62f99396815f17ec05745df8bc2177a4bbc63b289124963808924929f5f0c039491fa7a25ba247ac3c70905232e0d7863908124f12463c16f2c364fda259c6450965230634f95df040514c68e7909904a63a52069c0d32b6258c2069c0370a3204440694257858a0b2c756425596da2dbc5b18b67096a5fba11ec23d0a62480c12b82551cad14c611e8e5521460964856423d847a14c411f82411ce514c611e8e61048e443211ec23d048a090c735424984922304c13823d048a419a124c8c70a62092412890a4918f410481f82572085230611a823b1589220e73d823920f1215e2a68b0c835b) (ReplayFast.packedGroup 6 0x159ca3a4fe780e6160c7804fcd885a2f1a7cac54b28b93d6e2168bd29e43163409b439b88520e6a6acc42d1ab1170697084670b9e17049d649578e86254cb1645f1a436255a1c1c71b070514be2f8854b0a5d39be216842319b937d65e28c19044a305a6e9cb49044a2e526e4c42d085e2f5a4a2c423085e2ffa215c42b062e25121adc42f06b519062af93c68aab0c5c2aa450385a23ada10bc557096a517410b8dd30a061902361c42d0d853586216962c9ab30c8c4584d5582e202140d246cdb0e62f82035c5eb0d9a01aa64ad2f92c6d2ef639d842d1779313e24d8c1291a7234c191832d18e5234e5688317158d223e7d58fdd048e38aa43bc8771eb50dfe8a690a906fe4572429c5c3189d123ec258d06870715943b6422f864a1c6c64a421b8f9210b4970413f864618041dd842502ca1f34429846b1aaa233c45488ad112223e499b83832e8e4cfc247821b0d1e04fc117888e904b20944694cf38b965212677c73b0ed933a636c926098ff30fc3a791d498fb05c40d246f18ce21bc2254c7c90ad21c6c31f84a890c30c9c4304c618eca408261fcc3f1b921cec6774c3f8e861ce46794c2780860b8a5ddc7d51775231ebce8590905f04ec3c582ec8fd7173ca8142fba8720beca3747db8ade35623dbd50d2f451e8e20f86c288df108c204846e8e83027cb76472b82323f4a358c7c920dd1a562fc87c908864d8a320c74110e518569e185cf20dd16d60a588b88a17110c39d97e489ab44c42688e6c88df563431c85fb25b64aa49b18905120e1f3c3e992f1259e200c3fd86950dfe1eda1cdd2ef075a4f92112c12527f64b5a073cd610c06190407386b11ac219049c080e70df21cc42c085ad044a1204097847f068e1cb423784b909aa0e6a25cc4b90a1641ec1698ed48a170b3c1688f0e89ab1be426a850b04a2094c1678e6e8a173e5412d8e2489ab39d412d82511c9912e6790908f059a4632237c6f9184a309c71c8ff5049e3e7a1cdcc3b188a30f46238c3f18521ceca20422589aa57b46b084d50c824e044d187310b0215242cd8647044a3f24bc9819329ca2dcc23784b90736142c0db87ea844b135439885810a9219049c0866f0d52089226ac7310b0219049c08d611bea180c29085490b36191c5b9846f09aa104cc288fcc89ab19bc2cd968b073612e60da90b514d10e6e1538a68844b2dcc23785cd14d2104c151417f87360e7441740e79ac219049c0834d00ae37ec4d188d501ce05fc147828d24aa3334112841728d105fe0738d610c824e040bf87311f920d3402b8dfb134616042a4859b0c8e4d645b9951908de29a4c0d90b488df31f4642885f18fd039e6b086030c82015c1a6938111aa40349f687310b0216b42cd864701ce04ac0bf828708de12e4ad08c61304512e641786cd0fb511be33c946c82ff35843208057069a4e046fd89a324aa333420b95190399039e6b086030c82015c1a6938111aa40349f680e70e6216042cd8647051e0a3492a8ce9199a5b6c3d1882f02aa105c03495f902fd039e32093810c06358446a80e7069a015cb8d872b013a3bf40b88fe681cf180c2d687310c824e044d18d611baa231c2c080e7075612041e385b511aa19047e487310a9211bc25c90331a7d12e630186410d621cc42a48615097251e469584d512dd185661f8d370e363faa237cc451aa62fa46998d090dba17f422093d881cf358430186410b5a1cc49c089a31baa231c2c0854901ce35145f48d33096a11bc66140e79ac219049c087310b02180c2a4902d1a7e316c6958d370f92039c39c84b50c2940b639885810a9240b4819c85f1a8d40b66b0864127021cc42c08fc911aa180c3588e45097230fc38d916d0766340c38d89fd211e04bcb71500da7c6525239bd2e50e6d3fae36c913d1d16092c8474fe7851a5ff46744fcd834e0aba7e5c395072620ba46ac6410c0647e46558df488df110c075846e90bf1ce431f871b09fa496c46a895b10bd294e06186308d634f8c52986b12f09375633a95ed1be9231e46384771ba93f2630193930a4237d229ec0670bba18c429e98669f8f07e4ad282e313ad3f16124823d008649b27e1c5fb27b91f867e28fc701f2160c09b83510f02481c0bd816f079a3f0c7fe42bf857e437c3f082b720e93f1e07c858306a604da7e2c0f90b06150c48c862d30113f0e48f91ea9483247c5b78a411a51189631284028b6b181c0cb85b49f83310c61d855f18793ea61e594c29cc7376cb3881309cbb398c15a8e5c9c2b125c70a4f818c4218940624f01892a125c29f8072855f418c7808f81055e0b2482b4f81a0d20af48244f01a0c656a416797429de3015c2454ee9892a125c03985831dbf14fc91e950b0a8127c631d89f09c2b12547c080729c1f3ea4a7b843917a929de53b8241047e385253bce0f04b23b82539ce111dbe091c78042b394e60acc77482b114ed3ba615990e5058e3bc2159c2c905960acc7744fbf966e310c5d3852b188d3ed6abc8fe49f5f083402181309f03160c2a04f0d9f023c327d6c0111fed3ea6a7b8bfa9ea34e2cb0e807327ed3c367869060874f5f9c1d3814529a13c7e78f8f5081230834a1480909ce700447e542579ce6095c7d082c31d8139ce7c994451d6529a65348e729f2317e43284f6d98ee520c5db4ef7808609841064ef5a19e3bd416590fe9dcb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dc03580d31de62abc02890f904a64162069cf791eea3aa47a4811b04a62aba035c2ab0eaa19342b9806b060e30bc5668115021a3b4c1298f1880d7034c566830100d5034e0698f7102363a92069c70303e21adc0698f731d463d0c346802d016a094c15c89ab22fa2734b19830510c61f24a1b807110f6205c335896d28960d8c3d787a081a7134c08d8e9d1d4e094c3499151135501ae3238aaf15f22b343a18af725a2151457985d70bce17942ee86dd00d63d3a05bc2dd05ae0d2c15587970f261e343c087550c9a03b402890f920b2094c069405182a202dc7798051211a47048a98f1c80a301442ba8ed91e4615de018825309a65a0c4d54575816e00b48738839103e23a42ba91cb21221a6428c87010e4915d626991530aee146484a41519ef23dd47548f49016a046c8a940ed8f2e1e4c3c687810c9a15cc0a88051253e21fc43380ed022a043478d8ed31e32094c3c140eda53e220441d80b7060e26dc5558ad101da149cb4093a3151505463cb87930f1a1e043aa864d0aea20cc0a88e9d1d4a094c2698aab0e862ac20a8c02d016a033c41a883910ce207c474890d1eee3d1434c851902a124364d584d31e8e14642bb48339d463d0c7b880b522a515d63c9878d0eaa15d408d8e9d1d4a3a9c129868d0d6e293a2bac7971e6d15ce3aa8ab5121a20cc29485731d923bbc12984d3156115ce01690e7107223a42ba857309a6146487b4833a0a643c44198eec921b3d5c7aa8f531d3e14644864ef3822a043478e40d3a1fa3d6477990f501a6416255acab51dda045474f4ab5821a046c7a94ab195624e7c55a422d8e160b641168728877f21d41df4d6f85b6538a052c3c701490e563368d6e87270e4c1ca4b1390ae2c4a6b7c6770e5d20ce059915289f307e427c8d6f1066113a0a3c14706d929ee021926a837305d40dc44eb802e54d226fc4eb008a1bd453d962309bd01860308546a403004c012815ea3f7359c75b51f785a23c4a116c66d0cde5a1c11651e985560a923bdc77b23d117a62f4976ea3eb1e0c0299682a3e3131c2c951e98d824332113c75b044d477e000821ea377014c8b0420d841e0834337956ea0e32254838507ba71a2252838d1550ea127ae2b789ea9c8f1acc025926b068a496212dd07b1c8e096c838518da852071a8c0c2290456005cb4c517d8d26094cb4b89aa8e231c449da516d8d824aaa055c017001e02aa419c29d2875132e32584ca82ef50ec90340d982ee0e9206ac8330007035400180d8a2c300b403e510d823a38da29bc6490a6e0fdc7674b998366057a57ecac301be02b2080c06302010be643d9238844f2bf417c82268b1f131c2c744b1898e12c2494c10b01fd0ade15b803724fd24363468b99221a24a4001883701a913b6276890ca2bb065cb045153806259a44d5490d8ef624321cac3950bd54546436890122a115ae2b58a3d8ace28f242bc857160d45463ab96589573439c3f48ab8a29b09cc44246e184761b84af896309f071ab416f8f8295f702cc57d513da9fe036257dc11115f52bfe487886304050bde15588a281df02cc17b805501dd2436360827b121915ae2b5856515fd227e310889ea21f065c0e34afb899a2bea886c0d924960542874c12f0b252bee28b869101a115ae583856b15f5439e059966ca1cb0df4a1150dfa0822faa86ad7611a692a7e54f8b26a19f2dac1d68d068f970284ad786ef0f9533ae675800b19ed433629d921ea16b19bcb924c6b8b7a4642467d185119e3c4a389c7131d9d2e261dd932e953f2e245c740eb953e59dc07080eb15ed2a7e54f8c0501ca2f325bccb7b00162de2631cc6318d542ce58a90ad80162c12627cc17189e307a854cb7f00162e1a547ca9700162a3a852cb5100162d6a851c2b71e254286385871501820aa284bc71b1805420e8418bf90846300a841c42f087635ca67cc1af244d0bd692b82f4974333e46cd4b9197222cbc0058ba08a670cc421d85328cff19c433f872889e31f242784d799aee395c6bc4f978022400a161c2c31f2d140e80185031f2d420638e87231b8541d66bf820d008e067a2f8d2430be20832837c43f258541b69fc898a9b3b1c743918d9ca0d3594c2424ce9888633a2833c411088a120a832c71b1a71314e6298aaf00f62bca629c07700ea314a831c73b0e723382498c96f112624c2830c481200d416e82d8cc30e7232f282dc73b0e86351282bc44728cd217e21c89568a9f153c42f50398af640e4bd750518e86154407297209bb33764ae94fcd885e3f325a3c07301f238544d249278b364544b9d85ea919f14748cb48cb8f9a0ebc46747e58f9a0ebc5a387e4911710a44938165027e222a2a6c421119513be2a684ee993b18fc64e4fc7b0922faa6e2c45914812e7e0fa8fc697331a346e242b985722e7a069c0b301a5144630f8510935700c45cc4033806626aa282c57b0a0917f6a75980a830717f40c1491b8c7a246a0a4c42d0291413620a98189a5b1aa469645bf887616fa2dcc5570b7141260178a9c993700bc5444113aa9261940898c9aa0830eec58f503f84362f2a81cc5e50fae51ca2dbc529061a16da7cac8e31f2940ce65594dc999b486c666502dafd6254e5eb80e5183120163a18953100940363a1842d064629123ecc46707560692260c6490fb213027cac4fd1f293fd61a181309fd7) (ReplayFast.packedGroup 6 0x2b9438789451a7e05fc03889ef092206d40d0811280e31704191833300e105fe24d8dcb096a069c6274071a012406c6f38e3520321144390817f00e21b7c7d8470f982635f46d6922b1b5d1b56b4085490c860cfc3ec8419167a1ef420c86d5036e27ba36ac5c1065a1ade6578ca71596555a2e0ce2b1fb213447ee433f96022c3c5848ac709fa18fc96b872312ca236c28f84990936446c56f40bb80a2086c19f81b12916190c05b80511012191c2028b6f0e1e15fc3bf878b0f22196c3c180bb0b3607240a586b7082a39bc2e083ab0daa371235bc7250fb102ee32189ef01760aac69a80771c5638d471e8e3b1c720ccc34b86b724de24744898bb91c1902ee3ec8077017638d4657849b194d1f661888dad044a36ba3c1cb0916022c3c3c18adf0fb21054578842312ae2b423ecc59b0c86191c56387a1999a10648268a688f0706c43218dd711be5fdc51b470fa91602dc3878d3500ee38dc2b18d3e8e4b01dc4698e2a8e1f02dc572433f816e014410d833e8e030cb42d283ed1fad127e42c92cf1a7e4b5c643433f95ca2fac20282dd85ba33120d3c42f2f824e7445481610fb102de05b809900a2086c05b948b00a220243aa84050e0215fc3c58791067e127c1eb841525ca607c1e8870f0da2398444581a7191d1c3e666828f15223f4a368c7c916ca2da4ad38b62893f1f2436883bb270e222c970841b2b7e0f4424f8e2e8dab607c146817f2b7d1b465b287c916be2d9c2119051169511965b28b692e1e2d7a19fc405067e1054972981f07a22a347308adf199a0a3c56d8abb155a1c8c73a433f8f92101420c82ab151a18041dd8ad508465bf49ec896d12e225d456d8981130a2b6456e86d10dba1b5496788e31166201466d8a59146e11943d786ff067d1c0639880eb08364dd4ac68b688d1b41b42b940bb865a4d3a05bd48b00a202dcb40858b0afe02ea2f2cbb717c208945f140bb805e41242f2897b2c3205c405d81128bcb1ef4c248e3f1fc6046476241a1820206822bac63f1a7102de02880b70437162c09d40f18d9a407205bc405005e41049c380b7082a2f6a05bc405005e410410d904901e202da0d3c7bd1fa63fec1969856827317ccadc4105822e047470540f1865a31b2035c11b1d41014608288091a52041402887970f1a202432384052d02190c2ba81b101d61cc432f841b0ba6175c09c8351069603c40e48c79034e0f54a1482bf077a01aa09cc4052d021cc4075841b0bae522c09c83450bc919ae03b8e788c1f50dc4b692cf0ae6348a2f2c6430cbe174c398864718f21064c2a87bd209a004481a45d7a6ea2e0a2bac105077320241aac64d060f2f74182c00b1a3d04e662983d5123e61543de8e78820b01443c087970f261e3440486472d02190c09c8105291606c432f85d3060a0d441a58dcf01e207240d3942907aa0c1c6e282bf184a31b4650969f00f639da183cb491b8a0afa182c10501d6106c0d8948b0c865a042028307060a0d140e48dc502961702182c0eb060e5a04182840508360c4c23288a9115a4bc499b92ef1002173c1aa931b0832112c6b1435591564b3c56392d716110c1eb408b6e860b106416bc44b303d0416b40810506a20d2cb7f942d0bda036c18984051b920b5c23488a9115a48dc97893372f6a20045da8c130b9e0edc49542d79b9210145a482d71b8a119216bc8ab259e4b5c5ca410581b604149688313080a372418282d7068a2b942ee8469178a22ac96792d7182d0b5e1aa841507aa37142298e7105ae317a182cb33085e11a4b7c88a882731e5c09c80eb08360c4c202907c82730c4c09c83510aea02de20280b717de2f1a09cc79710125a0418984050f9204e4b7f942d302a1cc42f6830707720c143f38955116611942168b1d1cc22f4a09cd681062610141aa84151b8a15d405b938717de2f2a075c64323da176c32f40518f2e2024028835101d604e22b9c63d1f1904e6b4085450bae339457c8c09170e058c07081391b4248146cb857300ee387a2ebcad70a8a5a0432685b717ba1f24ae88cb68b6f42a459245458c8650bc32f42ddaa1e22a436140eb80a20d443cb878106261014b4086430a8a1cc4a4580eb0cbe176c90382dd15ca17744f642dd85ba00bc2eb80770776459c5e74575880a02dc2ba45458c861e5cb40805106a21e343c083130eaa101439880eb0cbe176c90385b7080a38dc70d85e512a615122dbc2dd046638f471b8e3b1c3614a437f85b71c4e099471783bb0e1e2d4a2f2cae50bbb10146e484691152543c66245d7963a4034595457597da2a6a180c6010776058c6f440b7885e41f2028c7971012014405b9681060115165878aa91fde14a470d430187aa371471742dd9936398456f40eb8602151205bc80918721e5c40487810f26014409984052916190cb4087310cbe175c2ed8545240e03ac7118e21016e0b722b9caf91b2e158c6cf40b78dba05441de8b7c80d702dc0354363802238ea183c089174a183c5d7430581121b745938e6118190c062a185d70c42197a16ed69d19c90b5e16b807500f22e3a16bcb0100f62a5a15cca8f151105466ca8d9701db18f472b40d38be613c205bcc59185e02243a18bab1b9e3152035cc5918ae5a8ca37863d2dbd0146028879702650146028880906a901463cb87930f1a1e0440487550c9a0aac1a582d705ba)) (q (ReplayFast.packedGroup 6 0x34d202ec4170826190c404847d08fe11cc015840502fe10f4278805d2e1a1c240838adf1a7212a46a0405d8c86191c02e832f1a2a571c5f244f18b461ef439681ba887b11cc23f847d101205fc20b84130056101427841078c86191c2cd86030e62333408384c709ce0c44b6d97930f4a10f453444f18c8614cc02e970d190e2b941988d3f2ef6351a197c603199a041a02ec643036247b402e853482ff105c3268405284205fc38486af0f7a06ec69c8cad15be002c7e38c4b178106ee2f9863d0f6615cc278895b0dae4bc4188946f0e3a1d7c8a1417f882e1c243578c872842104c38e817f037610ec6c2916f15e106ee3de8aa91f8e312a0bfc7bd224646941989856820f257c2cd80ad014e4abc02e903280a30c14694402b82fe041c028864d080a11cc209847f082e00ac0738709065e06ec3d795bf0b5506ee1d5864d037656fc4108255202220ecbd24255963e002c5b241bb8f7a5bfc3268841108a373c07598231bc21d3c0dd854901b643acabd83b504a9211642283b510b334040058bd8908b2e2c5b4863d0ae613c44ad922525e25b745bc484187561934a10819f1077052c09c838f9a72002c5f2432f9aa60eac1c78b6f2dfe1014643871d2f4a052c09d81310a921604197438fadfe1014b40819f0a9216040a58131065f036cac28c870e3a1fec4ad8965295623cc1c7402b882e11fc2098473020e0eac028864d0e120cbc01587af2b7e208438c47afaeea50842d5cd3d00162fa2015c64d00560ed480885ab2b7e1e849bf880518ee10ec5db47a195b6002c54e45ab98ea4dfc569402b8056131c18885ab281a2a322d5c3ab0f421eba015c3ab0b561934adf8821057200ac40fd521163516ae1d585ab151a1ebeb88819f15be052c47645ab8c8610143d0881f0b551e861d584052e22067c0a581391a721e84640432f882e104c028832f1962363c6e388c512b64bc49ea8d6d2582308a197c0510e12105c23f832f098e0c4438e937f15c90cbe0288107075611cc209847f082e1c241978181080a210441d432f865e1eba3d0c71b26fd0cbeadf8821172a1e84197871b2245208630594e08f5f2dbca108ae5100a208438e87ae908356fc299cae51a36321c2998bea90772b9468d8c871a1648cc21a83311cc916ae5b7977516d216ac5b1856f151916ae5b18a8d167e1b5c2d54839aa2a2f32419c95d23d500ae015937e9043403c9bf87ae860f0c1c694481f8e62044c7e488d5173a1d4a40bce2b1fba094c7c948059fae3ae408c8e328f77367c0448c028e572bd457c46df9c5e1cac75a467fa09a0afa2d5c71d0c7a16acbae410782fe0144239841308fe11f420b81070dbe19fc66681bb138e321236fc05108e611fc23e8107102e104c36f871996da5f345f446df80a211cc23f847d020e104c30b8ff08cff1ef4b788ffa8c2f363c21d8c2287cb354c0768d4a820f0f940738817082e104c083861726ae20cc3e4951f199a052c0dd89c715760c443638b3e8c2f101430b881e820f105c66687310c06166c20986430c8e3bf40838cab2db61eecbc987a523f219fc21e84c70e320c4230bc405100a180430b86df15aa5f545564617953a2edc5d383310c2d20165af8805163d0cbe1978b3287cb205c20b841310425bfc41c935723da06ec0a3870920221c641f28c7690731ef441c8b8b28f62f9468a97df1a5d20e668d880517d5208620b8405104120ce6858d1b086a3fc2410c7bd103e51ec56f86df16d1207e57286df16dd205e202860b284227f40cf81590f7a205c68496f1199611045f44817882e1c249dc46dfaff61b7c717480588763fc2363c56f0dae01dc410935c87cb0f948b14107851e0a1427286c7020d1ebe6448bc48f432a5c1988b488dbf0cc436f46fb982601dc554432f88762dea0ebc71d065e539c37d81d68d871c6c36147838f6634e23b9c17b1a111c966c78d8300162ff2387c339085e058c0eb88450df7184c74246df80ee0c4236acbbd16a11b0e9678a5887e70fcc529468d82f6113a335c6fb22e1069e0d38ba28caf2c5c0058aa6894f0ee404c92e5177a129c659455395c62fa4642842f065a11a445592cf25ae34f229ecc2d09951316033853d098a19dc33c87ee894f4ca49c2833915190ee60d8864316da2b8c9948d0902f6078c66180db201a1b0c6a288af2e1a21044738d32871f36bc6e596371b790d565f480891aa50cce5f5835b1a35086e1558418842f0e441c741a79662002c5c941a18ad21c7c2a9417f80a2203205dc4a7207101c63b98f0080a301c44048d2900e22024028809906a90146028821b017504060448c01180e1a3460140bb8f9201c44048755080a02eca458b6102020aac20a8ad702a21cc42a4857f02fe34740d081a7286e54ac9ea841b2b7e33220d3c63f12da25c496788e314b21fe465b8a07141634843d780e5042d06866ba865719a905fe6b98d911b32337c25a84391da105463079855083656fc67e83b52aa235e46b9863b1aed04064048071017601445b0948b0c86191c63c8ad702021e2c0a8859b0f410546202841930aa1ef497283d119fa0ed433581508203101407587310836183a05dc071077102de06d97b480e302dc02888090eaa522c05d96810b1615fc3c5879101325a042a4860b0c86191c20286d5082a2b94038961912f606d4080811280e3) (q (ReplayFast.packedGroup 6 0x1c3c37d82d683af042c65381d7182d05fe02880e31a8e354c01581da80a31054071802b080a07743aa872d00a2504436a40518776583c45592cf00a2190c0bf955d0cba34aa0eec1dd16da076c5b341dd87ae042c445817f193215fc2a992e51a11076e2bf8c9881c7105420281dd1ba640342939329044a37d40b180e3085e127c0ed4225a5ca334a0eec41500561014293864d02fe077496992e50c061824c0f86d083bb042c40f83e5096e0894594417f9712563420d85e512424b4a083d6f1207903c63d9863d1ca9014603b85ff07760142075c423148902fe0b188b8814f12d42ab860102c6038c42e85b9282e1f74264405d875a059420e85c480a315bcb0784d90dae33cc456402b814e1014015805d01e2014405f915b2d0102feb7f8b7d16fe19342db8b8701d6373c20d8b81096a373c5c087c903ba2e1453885d6814f029c0bf80bf014e5a0430580f10c86017401586470c9a1014c438b430f2e15fc3c5841930aa098419987f912b6259497888f3020e0b9c0059083286d0b9e6cf8d9713e23692130d8552842106c19987f912b64bc413094372586357a130d421083661bc02d816f0362040c6d584c510360b9c1e482610bbe17ac092c7c5100102fe078805d082a31e401580a72d022efc32186470c9a1014c438b4330aa1ef43aa87970afe1e2c05f872b06661fe44b288db11e6041c1828d9f024a3682083c301180502fe0db83d730de508402d83ef07da040c77a80bf0c62377c70289251bfd029e02880f100ba2d82028c05d101a0144b7f80f100ba1934202858b0e620cfc3dd80a7020d0cfe028858b0e6203c402e802b080a03ac20d860f1a51041e0808c0880c30224694405181e20174326805100c1029e0058d2880c303c402e8ad7067e03c402e8405020e0ea4601909714b2256c978806110722fda030c40501e2017419f81070752300c84b8a5912c624ec4b288db0a9e30142b486430c0600ac4af8181082a31e4198986318e25c3427d8733014e520403043a980ba190c015818101e20034b868d1f0a9e3482083c05d020e03c4693433f8666041c0c080f10c860174015840517ba347c00686632e1a1524693871b1a421fec8318c92866718f42ba4107830203c402e802b0c9a041c18343018b32301c4f88c0081b35cbcb2a80d885af2fac19c83bb0602583c45586c317c109ae32b8b06837700bc6a9417590a6256a083c64329160032078c0f100ba2032078c107037603c402e858b2d022fac217817504d611448f5887884d703c40dd858b2d021cc4083805d17d610bc519802b2dfe190c0ba84191046016ca1684530bb617641d482d700825604b04826b2fb50b5e0e495191b8a500a0bac0f1020e06ec2c5968100ba2fac217942d0ba6190c0158647082a321c16b817523d60f44abe42d7882a1e3482583511b8a0f5433f4175837603c42c596810e6250b42ed85d90ba65bfc321802b0c8e413420a8c87036e04dc0e4805b00825604b0483331389041e0dd802b020e5a04095986e820f00ac0dd8dcf176606c4b7f80f10c8601740378405020e105440681c90b1629c41a580412b02057cb04942d0a8a05d42ec80db077260f4ac282d70ff61c5c19982e701861c4c2ea433384ee269c1d242d792b64bc46b08d46820f06ec01580eb036203c4321805d101a10642c592e505ae0fb42a283d1025207240208107190d06ee02e880d066606ecb4080f10afe0cfc68d8ae517d634fc1f9d22b1a8d0cfe01580f1066606eca4596810afe05fc5df87970a92105419f87bd0fb237d421787010d6d0ee66768cf519ce14bc6784333813206ee1dc81bb01e2101453f8332877300ac321800d0c12197c2a4948b2e1a10141dc8bbd1976327465e41d7885e4df445492f11002173c0eb8552837706ec078841515ca321c19685dd17d506ee321802b080a0034304948b0c86197c2a484a681e306ec078817fad02182c321802b2efa446c4af84e70f8503c60dd817f00ba00ac5a187bd28ae00bc7e380f0837701740dd808902fe101440690410b1650b439885ed1f8e54144a492f101da3d6ca1b41bb837605fc202802f20824e1c81f43e5903e0cb415c41bb82fe190c02e802b0c8e19340db8415101a522c29a80ad00be06ec2cd8731199a1e5c2bf878b0f220a1c1f983ab14d23744197d16718d906ee01581b70c860174406948b234207220bfc09900ba2034015817f01d6106c6e796ff080a162c538854501b650dc9ba89711a5e34e47ca8d4082ff190c02e802b001a522c406410794da271a006c1b1001a007429a400d836214d4275800d0036016c0bb405d80ba104c40484730056101408380eb1aa6039c6a5864d0ae6256c97887252dba2fa2083c17f00ba2024209841708fa11fc01584050376041c38c93572eea0f920ddc8091aa505fe23e86af0f7a202402e96f108e65084209840502fe06ec6c48c1d0876404a0ddc1390ae6052c4ad96fb25e23424ad5943682ff11f435787bd10120174b7884732842104c30b9012820f1cb4083405d805611cc02e80eb01ce1ef420b880908fe1934202817f0e1206ec1c7417f805611cc02e80eb01ce5bfc20b841310121014643871d0e12515cac287fb12b623740bf40ebb04604ac075417f8e3a05fc69c8db51b16307c2b0921d0876372c2c0919e82ff34fc5f58d1b0c52) (ReplayFast.packedGroup 6 0x65661397e2809b0da402681b700ae10441b88347125a5d940ca8445078e4e3402c8487028a0e1c14f92910c2e0104023813b05da22d43c5987e832b015c02683710822185cbb286450c3e187449683470fee0eac1e9983902a606540cb819b2fc604c4376829d0052019c2f59573271a106c2eec6650bba33aa1b8c67f088a106c1b88645009a015c1d586570ccb3084c4d8c1a8caf33ac30b85dd8bba35c4c4d8d6a86e3013402b867f088a11d4ade861706e219945978bd5154a2fcc6c386568ccb052c1d583d31b0e33ac2ee86651ae119fe0268057188601345f3804d0cfe33ac22190148cff01342408ceb08863f5c18f90b28ccb1f24005955f1a71185e6318bb0809b0da402645579e561fc47974369a6ae5c04a7c404d8aae10440268445128e0f1c30b836900ae2e9c5f583ab0c7217ec54e80752552213c7e18909029623e499b93c30cbb296c3d6984924922f7a30bc557075624b40a596f68aaf01341e38b1f082201342228947078e155c5468369868e24b4bb284872c8219149c6880b053a5f5ca07836900520104023882e8aaf2d2c29885568b2b543c48245578d2a2e52298d50f1d55013602b804d06e306041e9404d80ae0eac0268557037a0d242408475036e015c2088d870c2e1ef43d581970336054c16c82d5200e381c44a861f271a55841b885950a621fc450d46178822071a026c0570c2e0f4cbb286450c3e1874496814b08221fdc02b83ab307201340ca819703365f8c09d8131053a152437692d500ce17ac3e2865d1a1655ec6ae465d8c721974332947517691996aaf8c408cbb19743328fc7183e305c39a8c128ccb18e422085dd12d217bc67a465d8c721f34aaf92230dba34ba2abc557169a2c8434a8b768aaf155c59d8de51631155e2ab8b330bba2d6a2abc5f91bca155a314c5dd087e626c596461780ae0eac1e98d870c522ea430b865d1899185e961896f12e623e495d861718662ed4a288ab68c530eac3148d0b0cbb18e42fc957b257118a61d5860f0c52195c5eb92f719e9195e3de83ab0bba10fc18f8fc70c63449c23b914a8c532b442ee8aa88c1f1f5431c85f90c1e18a49a895051ab625242b392f125ce2f42314c5dd087e626c5f2460f8faa18e456f9857313625e43078d5b088210fc28a8bd08c2f1f34a9d8c408c2b15c468585f92af61b6432892b70fc5183e3e487b3074254ea2f2c16b08824cf497345df904e10fc58845dd82d624c4973424d904e10fc449896f286d092e40b824d049638e22ecc0750b55175e32298108bab29445eb45d395da543c66945c596ee2e547f58a968b7327d44d245b79c8a311cc2e8d528b5717ec0b1940b25c516662fd816326724b8a2bad2f117b654545e345579642294458e45018abe587a072c0e50a01154e38d876a88cb3e1c464444995ca2b4c9ea85f92f8d0e8e69a91f31a8d0dee7fe8fed06f63eea1b9c757226d0c16b0a8130834b1124aeb83c727165c040b78a47060a119439b83a3034a067c023834d2fb60a3c244813b06e61e44378454f9c823f9408c8ec68a8b232421c8cb68a6b346c68c8615186d14062ad87430a010f9e1f3843085cf159c17345338e8613ba15fc639057d14be31d8896844f08fc11344fb86a21f2a077c10f01dd13c6c0f883289d7042c4f544d982fa548a26bc00d038d13260069300898b30941a78c78845f18fc1174437886e5a3a25bc00d1ffd12d60068fd4894f29dc539449f84663f12232c4491ea110f61e58ecc8833568c76d43ed8472273a1f2c3271bb90f46008900e87874d849ea43b98556271486e8256858b0aac1dc8915058a3d9c9a643b99d960ab479e43a985563ef448a8256867f108c9414315a40e1a34c114305a6062d1c9bc430187d2170c0b383c32579060e03b818285cf18dc066866485bb1eb4bd442d785260c5482f90c5046e427215fc8bd142509862fd8d92844b1bac07941e58e463ca20eecd390f6634fa0bfc17f15b5075e1e88833057d07061e8981f057d05fe54e800b15c9029e69f8d2b17c22b6c5b280a71a6d01467848051228905464a8846c81c717fc41284d680a31474898402b8476396a006c02b080a014400695cb26be34fc6a98c9d1a8d00360068ae500a3014401585ad082e0034080935f2b961c240718d39195a31fa071c5ad01c504063de98572079014601585ad0f7a0144321802b1586003432684050f425bfc044810117164104c24950512924bc4b7e8bdb036e27bc36691be80a306c4321802b25a6176c02881c90296572c9af81e508361824301840502a24dd461f8d4b1a5e51046a0415199b234e2028c02b25a6176c0d881e50836180c006840526ea2b7a006c02b0b5a014400684171a7e321c6a680cd0e4600ac06f8ec1095a53a469a405180a20034015864d080a054496984170016176c0bf895b25e250dc20d91ed17c905fe31f87fb0ff21c8c56541518056038e3de955280a300ac3de95531a7100360158ac3001a34a40068b61005616b4028800d1a3e0704202815117b900360718b6f01c600ac20280df001a0b745f5400d8c86042c00692311c81038e02880e300564b4c301846481c7014401584050b5a0eec9c38e611a2901460288d2900a200ac2d6917f2b7501460288b6f0056038c20a8051080a05fc19c87550c86042c5de9385044a075c6a3871b0cba)))) (q (q (ReplayFast.packedGroup 6 0x17e43e489690ace2f822f9d4390be635942988cd28be71f540b592f72ad117ae56f98570c7217bc2f5896d12e6484c96793190b4e1fd4328851515b5177602697011b0e105c3078349037a202c242841b0c2a17cc2ee46158f7a3f1c8bd8bd907662faa307c04d082e120c20d97011b0e183c2eec6170bba37e46a8460f809a105c24185f317b22e9c5f583b30c1d17ce20d94391a164bdc6a645eba58650dc57645d999f25a12254cbe109522f8a2e1c08b18f9154e42688b88a6b08dc728448da12645cc1278e8e88eb0134208868a88831cec3b793b30ffd10ce834848286d700341b543d38be610cc1e98d0888670eccc4d43d38db207621c3c73b0ad2154a0ecc7c90f664a3ca1b419b97ce36cc6a84197a15a2a92083cd1b1bca33ea053c4173071013602b843300ae0eac083804d032e5fe4053892d029611d20cbc349079624b420b8196809b029c0ec83c5174e029c0ec83c5078e01341c38b370336311a0ecc057014e041c02683d3100e07645d343878c72541c61b41d998862ab461b8c3d188e30a42b381d886cb162441140a7814e24b40a581072ff208cc02683ab06ca0f1c29a8441070e3f1c5f2949f17d51106bfc814b088212345c8843b1a92626c2ec448d82965bdc21d848c8a6b105c2888349125a01342e1448d96d2626c5b744418d6e5bdc5af4365814e041c119836507a50e1e6108e0918350d961a48417125a08cc0cbc04d032d0c7e40485ac814f0d940838349009a110424683c702fe029c1198d5116de202457e97be814f05fc0538be7101216b418f40a780160e1c32191b32e46029a1c3c38717211236220823307a6201c6a88807089336cc5f344418c7219341d58449078e12342fd853500ea3f0c2d592a90296242499b818f088217ec954890911f218e4427865c8a6b59ac54e448dacd62c7a224c23307560f4c224966b17d5112631c85f908922a743e48bd917c256ac575429f82b254fc14f431f8f7a61248a5831f178d11262248a13120a48dca5997b088932b9c224977f0bd50d961b281070692105c026823303020f4c24686b72e46202405685ad090e1ef468d978f071a452c74c823f218112362fd92a912124cdc68d8ad52f162f6a1b2c04d06ca0f1c5af4365809a33ec1d58d1b15aa2f6c3e68365196911d630a8b36820f041c04c9357302510ce9ab809907a5041e2198107078a311c29a8433020e0f141e3804d091a105c3219155068e24b407396ff08e912366a983c716de12342d684770902186c5f58ae5066e10ec7eb461b8e6215245788bff00ea056c66e448d8756346c5f58ae51a9a33fc246453588660eac496814b0a6a17666a896f717d514d608383c708662dba220cd5117d617645724433888210cc4968347020e0f141e385348c2b2e9cb7b8c42888310cc4968347082e041c28883c5009a11042e1c64503a261440e697e30c4e18bc2e183c52cca5c922e1d0a116e51106220892d02960eac22c85c30bcb211c69e45c38b862f9c5f28be10aca4fd22e1d6f71b6514d607396ff2b3611d6a07915d026256dc09d443388ea10cc08383c5009a0eac29a87310b8617942a486010c36250c5f486d9066e1f2430a89388c372a74300864d00165e6c36c8b068b872b5461b85490c02170c5fe86d9066e1f2449c871b17f1170e326800b1a2114d623a8107078a013429a85c30bcb250c5d345c3809a041c23a8433078e170c38c85e5309253f44a592cf17ca18f43fa86158e362f822f2c64d02c6002c0ee95008b8719343d0453597b6346461b81632f1e540456a44758866041c32683c704a910ce0838441075601341e2843317ce0eac02683c51b6610ce31c8433153a2e9c5f486570ae21faa219c6392a0e18e421992e288830eac0268107078e0f145af85c3166d10ce48493370a6a2b521b8d42b0c35041e02b83d3082e4ff4083429fa2ae4862083c3cb082e013436183cb009a0eac0838cfb2b1e2f6468586311a09041e08387bd0796105c02683ab06e22b9468d8c471aa22fac6a99465066e190cb408ac302d61b342a4847709020a7c9ea85e5222a25bc4b883df0fe2224c49d90c9224660743b8874727e50dc608387bd082e01341d58371086611d42408ac3264a56b48d644338f7a0f2c1d584410c862b0c366847708662a74c248ba717d20cdc14f44338866002c30a989b1a9518563de86148c6317ccbcd46158bd61854c4d8c408c2b0cdc0ee829e8bd7626c56f44418796310c6a78be715c256b419b84330c610dc668a8bdb0882626a083c3cb082e013436186390756041c5698d090c2a30d2083c6390da2041c5728d4d17d654f46a941078c721b441d587cd06e210cc632810686e318e454e98490bd62fa2083c7cd0bf218e41d58433020e356cc2b87b72f21041e3de86eb020e15c456f8aad0daa0dc2375c7bd08ee1bacb7890128dd71ef42b88aad30ae449c36ac32115911b4668d8c3719f6562c68c46cda62e57041b646c3868e24b40cbc19706091ade5fd8d8d0016360234ac43516811a3659b83c7186919fe1e38c4c8ccb43b48ac45c396da2c7c36c843b27b2170ca1246578bf21b649eb97a28bd715c46ad4387a93a058c42d437184661ecc36c914b280e44fa1b4c7c91be50a7e893911f07b2442a125c8170496389412c8f9e83371f240058ab32ba230c2026d7a10099) (q (ReplayFast.packedGroup 6 0x5ac20b935720ce120c20d80a701b202b40bfcbd717fe305c1358c2281b32cc45948b2304d62c72056d3572df64e3c0a58fc706663364a528d390e363072053c04d02da27cc0b5841726ae16e4321915515522a24553818315422a8c9c7985714722b7a046c04d02da27cc326808d015a5e840538d3f1a3633141358d52815b05b40b593570c9a05fa053c00b12863442046c16b009a05b44f9864d26ae0ffc0468341037a017c0d380a70df22a7c05686db00f23a3c23c8e8308864292053c6430c9a1824b86865f0a92029c0058ce916a1029e5ad97eb172e2e542218dd880bf105c0b6864322aa05ac02689f326ae5bec0b98ac31042054c23c85b927164b5402f8432811b0ffc0b5804d02da27cc326935720ce02340e1804d02da27cc0b5841726ae16e432191552df6029c6fd83b2814f05ac9c7816d2df6054c0a5804d104205cc05389f3082e4d5c24185b920ce193406c87c504aa346c66283fd1aa50956199800b18b607744cc8d38811b01340b5935702da27cc1ff90670b72193404681c3834e09545ad8b7b04d62e52046c4170c86455402689f3014e5becaa1808d02a64b54a66867503f2070a1ffc41702da190c0b5804d0c8e19349ab83ff06820ae435796fb02e6182c561882130ae1ef40a984791bda3124219c8952fcd0ffe20b816d02d60134241841b151a5bec9c7814b0bba2b7a1d9c60b0b864b520c1c64d26ae0ae4b7d86af011a052c56f92d519b2265206cc16b082e013440d80d9263a0c0c270416d82da05ac9ab818317d50d262758db70ac6370a135c5d32a29060e0c1816d1aa1060e0c1816d035b33140c3c5311a7d060e0b68ae482e349240c18bde82db05b40b5804d26ae116431881ad06924d6435b818702d64d5c318804d08b205b40d6834926b2383ca1b896d242605c49c7826b181e30544c58c1a84d718c46d941ad908e370a0cbc5670ada302a0b8c16b082e01349ab84330836111431886b702e2061e5c8894317cd05c60b9938f0c1a068c0a58cd91a9105b63aa816b26ae105c026816d0b26202c24583ff06821b6437c91c309d615ac0cb416d8eaa05ac20b804d26ae202c219848b07fe11d420d831302da5eac5c881ad1aad05b69ab81730c1a4e3c0d18333029605b4ad688ed20ca52920b6c6d90bf2183c2b8885127ea242c69c893b0e3637720b5c41702d6190cafc8171009a05ac4f9816d1a12190c20b826b15da2fd40c38d6300ee15bc0ad8cd2830f5c346b28d692ef6061c2ce426b82d605b4326885882e305b4685816b02da01344f98d090c8619341d980a70d5e09ac476814b2c5256f40b88161146a50944dc426b9a72002c5f84171ac5205c413543b39642002c5b8426b899227ec90c416d882e05ac32195f902d609ac0b68643082e0ecc25497a117d60594973933112de520c0d493371afa16d40e544a9876605ac135816d082e071c30083b50f9a01344f9814b28ee2f7c3638be8876705ac135804d13e6190cb8683b3205a515460b8c2318321cf45eb43b382d605b4321970d07650f4e254871887670ed402689f30e9e416c7fc436ba3fe22e20b6c16d06d62dba1c7c7d12c6d0dae0b5864d04aa05b60b584170c86455402680a70d5e05b41c7836b029634fc2f58d4d192a34d21b5d62902e228cc1b5438f8c865c34046807306d628bc96a436b899228bc90c416d82d60134357841713e619340b683d306d6052c3de83b30b8a106c66c838e876708cc1d985f286d701340b589f302da0f4c357962902e20dac5088a17143e5afc51543d39586013435784170c8645544f9970d011a01cc1b592d50f7a19d40fb81f503f21a0c39382e52b5606f423c861a86d70134357860b014e1324b9b92192bda0daa0b6cac3009a1abc30584170c8645544f9864d2b7a16e40a587bd07a64b5404685c30be60ecc0b645f38df2382469c800b309219aa1e9c67503ea07e434189470e4e11e4172436b8c8e01341b5845717920d040de95610c3509ae026816b13e619342f983d3057209ac57283b50c0201341b58bc92b2a06f21e9c16b2d02152402686af15be17cc4f9836b17920c4c0de92c307a625c45848b1715a224ec38d8cee8be75e840b545dd99b22b921c1c3270e760e0a0c3c41b030d17562b2951a8ba70c9c61545c5809a3baa1ffc04d037a122a1e1d0b11cb6093c823416b882e0f0c32295f902d617742ea85dd02d618e41ff85fb0b8a17ec954890511ca174a2eacb151ae256443ea85f28b8b17545fa43ff8b8a2cca0b5c3c30c8a105cafc86310f9217741ff863117ce05ac3188ae102ca1f245a7416b8c621f242ee8a93165e05ac5ab4433809a10ca318c417009a50e420d84328be730848fe8cf687ff2ba45f98b7502c60ffa2eac8e50ba917ae5f592e71a150f0e2ee8417009a0f0c1a481bd101612142f581210be62dbc2ef8d0a8be718547fe43c38bba105c0268483083617cc22383c30beb3544ad68d171a0e55445b543c38bea18e4a1c8d0b0786346a2f9c417009a17ca30ac3bd07662d72224cd5101321122307c5f915be2b6c54e8ad52b925e3448345dd8bba105c02686150692202c30784848c370ecc8b290ab04324d4230ac417009a120c2ee860f8132115a2eec417009a361cb8085dd068217ce24185eb8836066c2f586390be6183c5fa8c17183e1f542b388fc8c1f) (ReplayFast.packedGroup 6 0x320416083a502d617ec0d8817b070e079c20d95e118e90e1e0e981e1070d0e9e0d881252c2e32021d2c3a502d7074c0b543a5824a320432283a3302231dc1d1935713b2275c16085fb074a2af46378439074e322cbf6890525e250dc64843a7824a32042cd86052a7e0e9c48292f12c5a20044018c8d0f8a1ccc25d853c874f4aa416043a58d2a0b021d1cc79190e0b049d89438870f2edc4ec89d71d750d262fc96c682d70d2459f412587462cfc0b5812525ca0e1a1d1c099024b2edc0928c79005e321a1c3c2c1024a31e463a837388522d020b5c2c10bde18d4329890525e2049463c8c772dfa321a092c12518f60e1c1b98c9726ae0b042f786350ca605ac482437386e60b046438b3f2a5a14aa1b9c373070f31d41c3890525e241bc6364387a3de0b021b9d357176d04961b982c10c6a0494327890525e20e1c160812506e618d4327890525e24d5ca898bc4870f32449108c7286e70b0431a81250c9e242447c87c90cf904961608635190a321c092835306ca09b2188c7c911d6484c47792f11296258418843658f922414483890925e24b3c47c831186220eaca9d4125824a2aec6438c8508b20b0431a85a30ada478c4828907109e4bc49678c25098a05341884125967e0d240928365058217bc6368a670886052c0ec8fa92c190d962d182c1194e2b2c39a412586920b0431a8abb268e04944824311a86e5d4c2b942c1990600341b28c790622321c16087b30c7a0dcc0a587c919b223b4704899908360eac36e8483098a31b4221843f1ada2f0a1b9c4d719050dc6321800d2bf10d9664383650776320c16093b131350d9659f802f069302645db43478f6655421a0cf7f0fe23df2197c639081237f218fc63912d10b462ad85fb30664a8a072c55b085a03943088ed10b965262160cc8105a20b046e780730622131c0068dd5060b2ecca3442c185822aea168c2d119010c0eba692ad12de1eb499b8a991bd50b46160864d1ba2039c0448bb6858300349fe831105822cfc642831f18f20eec19742c18ade1b5c3e4844118d9075e00693fc838307040eb42ad83f25592135ce8f047242f212ad767229247443b491c6847f08fc3b1875d228108fe1b99134846b270c5f541c39c323b741298f24837b06f416782cd1d8106f675682d31f41069e7648ee704a23bba0cccd7b1f9d06567d382ad26cd060e6bf89f924a6060a0c4c2d32289060e15981311342223c25382c70596400a0bfc9f9143105ae55d8bb7024b543c63640af9d663adc1608eac815759fc3508740814f486c41f409b9ace561c8fd40959f4e40dc1688ec680bf426c8eb82d11e5d0136055805f014e0d1c0268417125a1fdc04a87e126ae2ecc057807328d253042fa4095809a02ac0cd404d882e029c02f804d2f6e106c496814b068e1fdc04a863901361f849ab8bb3024201cca3494bb016e33641d18d0a816f34146a08bbb1a71026e31c8417014e017c02697b7083624b40a583470fee025404d85fb016e26d45f58cd90f9225a40bf8be4813705ac31c8417014e017c02697b7083624b40a583470fee026c04a8b6f133e2c7c0928b5f0bf21f24bb9817fb0a205541b8416b8c72105c053805f009a5edc20d892d02960d1c04d80952ee25d94057816d0c8a049405b8cd917c9049666c8b6881370254053805f068e01347d4809d30be105c24587c1013603d43c8878b051a461c03280bd25a90256055809481d305cc1d3839e8157029c02689f2812b02ac04a819a815f10440b540ab814e017c1a3804d01d2105c4968095015e419cb0a83650155025602f8347082e1fdc053804d2f6e24b42238b47012902be02f83471cc6029c02684172f6e106c496814b08ae5d943228fbf0f7a05b430a8125309255ec9a880af0c5104968579111046a08fc12090771cf207f48b840e9882e017c1a3804d090603a449687c102b21fdca60845702fe060a074c05f068e013424180a7088a049449681592c2a18e441185491a2a35340748cbe824b05cc02f8347009a120c222841b014e4ddc49687c10fee0c14b0a93530332208c30e861f0a921e2c624951b16e6241418192f1024a0e920c1c05f068e0134241841b014e4ddc31c892d30721f040a987f71cc65f8c14e92d526f2355409d85ed0a921e44328823d120a5d24634417f80be0d1c0268483014e115c20d9377125a60e43e081530fee398cbf1829d26f204ec2a487912a3608f448292f1258630d20b6ca2517d505ae02f804d20ad050e4d889b50051029e20b80a681b317ec4284095a9822ecca34959b060a5824b0a809502ed02ae0558304816f17ec42592e302c60624482806f246e02dc09840ab81560654154870b0cde29ec17640ad9a6a532c6a640a7815a013402f892d068e1fdc4d18643039a18b431780d902865bfc07380a702be011c0208b73060a2e6c14740d98c86182c9a985e2815b017c02683470675029e02f8347009a516419d408d811a15ac570408d947a0d2202fc16b26ae02345f5816b26ae05b402689f3011a017c05381bd030218041de97a10e321f2436c87e70aea2522053c05f011a01340b5816d082e27cc321935720ce120c20d8a9d02fe0604053970d07a5029e5f48bc70fb62f7a02fc08d009a05ac0b689f326ae029c0de805f16662cc45448b29163a1b643e48386814f0234026816d13e6))) (q (ReplayFast.packedGroup 6 0x3961888d4b03ca349c51480e516da02646e0958903a22fa40b98d3311e2101468485f707565512072c1d9002a03946a281e51a4e0c446a58a2917665eb4a34817b080a4ca468440e5802a079469383111a961914661864d1452149c072831318ce0c5c092832916da06ec5f481b117660724bb2974f1a324d943b9930286530264b9e95892d423c82072c0150622352c0f28d27145203940dd8be906523aec5d988a908365fcca3440e59986079469380e515c50c461888d4523de2414194d2f1198607946b08d26862307648f78311122222cc66181e51a4e02645b68d5307764e92188c1e51a4e319c1aa81e51a4e319c18991ef12124cdc2f780992f5a03e45b6813102c205ec0378ca51a110a9623583bb1aa50a3633693cc84af02640eccbe9037706ec0ec41e588b2076632681a18bca354a0c6c01503f254ca0a1c9f9056502fe04f809d1afe16dc37c90ca80e31054092405f8b165a02013d4cb1fb2052c19497330249008e0268394803b0a34ae18284802b017c4b38a27002a28cc1d289e6802b283400a805f12ce01c41e9401580be124c88d899f00e2017c3228493002a009c011801d031a242499b81a103b2573c2dd814b130e02fc0a141d9a532017a0d0c05f2d9e18145088a33031a2424026812500be276c99b86450926573c2dd814b0316285c4e589ff2e3a5dc4502418d942628ca03fc04d024a095c23f809480e7102c95e407180be191434086850bae1fbca93405fb0d2017c33986850f7240f202fc05f00e601fc0c6857f00e101fe03f8459101a017c0d0807f0d0a19cc3dc8073092615fc780877925da076420482a503ca0c441d3955728b2292a1d3d45914910c4602f945914990a96039805f0afe042c1b8894e83b301cc02f857f1e02279c3bc8781034201fc0ec832303ca19cc02f807325da003434287b9092646248c79183099a299428a919483cb01cc02f857f1e02003432181e520e233420f2d49b132d076602f800d0d0a19cc3dc8493223e446488e91170a2a0e9a0d0c07f00be19cc03984970d021254092872f031a15fc76f8f010f0215544f3418d80fe1164406407f80fe07940c6805f009a1a043398729074e0764092807313460a944cb83fd034215e453742a580be19343d9800b06e226fa0c6c1e500be20240c641e580fe333c531418d80be076c039407f80fe063402f800d0d0a19cc3dc86810046295c026812510120a94397919b220a0af48eb418d80fe079452b407f8ce61a0403f872700be1a143dc807309260794530818d0e365b6494092ed12fe3a4c140914283cb19cc340872700be003434287b90046013409289df054a465487f82bb1e5106365318a5d14aa5afc530407f80be01cc2bf8f010e6601fc0c6880914c6297452a946f25f2262a0c6c07f00e6017c2bf86850ce61ee42498681237e472428a91d70e5e0134b54407fa916017e039849700be06340f28a6314ba295c3d9873514aa0ffc03f880f0e660c421ffc05f03ca298c52e87b314ae1a1433987b90d021c9c40a933514c107960f289e6874f1e0c53c41e583ca06341d2c5f925520e8e48292f1085a50da188c18d1326124c34286730f7246fc28b8f2e83cb06345408a790bde079454395c9120a4bc40ea41e5831a2a042f78a7900e6125c954890525e2079403f8a6f30d21cd20f2c733085a200a0c6c05f14fa07944c88a85031a297c34286730f7229d418889e706460e941d1880f00e6124c8df8515093647242bd8a6a874b017c34286730f72203c1d3914a8747017c34286730f72203c8eb431194ea2a140c6805f0d0a19cc3dc868115061c9c40a933483cb2a14039849707a629d407c93231c2a29acb5f8a8280bf017c0f28b4707a5079602f899103ca2a140c6804d024a1a1433987b90d0229d439780cd1e51079602681250e4629d20ecc597150d017e026805f00461a043398729074a017c02686810ce61ca401189df03b2049423f82a51441076634286730f7261a48eb405f83b2013409286850ce61ee40398015092e1a0401181e500fe15ec152872f07fe0e8c53c8d390f020d3c3d9821100bd07960f2804d024a1a04339872f06220ff62498a8114f20ff44cb431186222b7ca31898e86235b2c31c856d0ca2241c96783111a721ecc9fa98712ef10c46026812530d25e1a0f2c04d024a1a1433987b90d02263453787490e5e299406681e483b301cc5a389e71fce1ccc0268ee906a6160c09286810ce61cbc219841114f234e44de8a650bf21ecc18889930886169c26681d8882318e4026812509261c8c208855f2e3a105c8798413149910ce77486850ce61ee424980152b5e0844c349412882f157ca5e441194de26ec3a48b3887ff01340398493092e12547808edf13d21e041d143fd819a5b521e9c5c91509095e026825702490ece20487a280b3111c02c43a78f1e1ddc78043a5854a0e8e0268125002a19cc92c8a6885d30034a4642b385660ba409242eb85d607b409241d183a25cf20f3ca3b2b3505ae97d92a8824b0e8c0928c8103ce05ac9c78b3e82d7079c1d1816b024a320459f8c751b0e3db21c3c34f26b10b064e1846683cf0e1c0f382c10a56321a1c3c16b176d079e0b5952d176d05ae0928c8105820e945d9816b0bf64aa448292f1074e079cbd6930323da01ccba7841b13a658b44ee41e7824a) (q (ReplayFast.packedGroup 6 0xcec048c4830916013418d88a323c241d407782b280ff17341599075031a03d2011c0150ce219b404e94c302a60d4cb3e802329c21274b4580f5056607146084023a98602741a9804d003a532407a402180fe008405590610156025c03f8021004608cc0269075012211e405f825b01d2457c1278e7e81d30134119907500460692055c0e90156025c03f8021004608cc0268125032a05fc2408479034b16dc04b80230466013464b8a4703b2563c39690110db239d45f588c31c9106561198183809a46320bfc23303860a7c13082cd1ca24174123822d208d03a603f8021004608cc026812530765e5c05f92a504c102fe01182330df25bfc40540ab812e01fc01080230466013409280ab090241d425c80e905760b3482a8e4b20e608b41219042815701340928f2505a60b348e789f92125025e03f910f0042008c119804d017e3e0c055967f012d02ae05f8023009a02aa074c2331e1e3b5478582b5046e069c1168ee0817f0134092807f033e0084026904a812f59cc416409184660abc21b848d012209441298e7a81234f0483c4021804201fe01180428043008c119804d00425cfc02682330042494c1514021804208cc026820d004201fc119804d221e22d44d08130804301fc1e38023046601340a18021012259fc1154091809a08cc0a1802300425cfc119804d0286049401180bf116901fe119804d20ea01fc02681250b9a008c026872c80ff08cc026809100fe008e119804d06a6008c1e39075065212240748791012d03a60268023078e08cc1a990753041025e01183c706a608cc026907506524d64074938f0f7a069409281371342065441e8fc7012e33fc68d409788765e3a011c02302fe025c1a9804d2b4a04920bfc09706a608cc026817f0249025e1a98233009a04940118183004609241a9804d024a0b1404b8486858b11dc1a9804d21860492124c3530466013483a82488047104c1a9804d024a008c1aa847d058a01341a98233024a5a4c0bf435586a608cc026835506f35a4c0a1435586a601340928331122a5692198c04d054717340924249a6ee0c6c2414023804608cc1a98e6280470134119907506a60924aee804d046641d4b9c82a306621a8401186f686630d4c0268a6902490ca618d804d024a1114162431b88e6013409295a5012f1734385878b012d0c5e26386f486234a2c14b42e58826003468b843b086a2f9c9ab8d0685c300344e8419983323f92102c69f007e094426695df040900c6018823923e90abe1e18883048614d214fc29f056a428a14fd07f05763b72130c1bd20fe3b741699098837b06f48fb9196837b0b3c0de41fd83fa067a12bcfa7056a3f3a0fed703013506f61668f2a833f06f4281415da0020b4c75e40efa51a03d2021c04d024a0764808807f0e1203bc921959f198e015c021815d0636067c14f415d809a404477c40ef8e1201340ec901104ae3f7c384807f03b2057423e804d024a0c6c077826105c207f415742e1809a5fa2157c04d03b2404403f87091e22570c929843d053f5f2c5a540ef83b2013409287092022095c50c81d90e1203bc02690111d8109860268125066200345708413053e0982077c1d90ed21b3c026812506620c6c384807f02ba11f480882570ea6290c811923d15ca3ce400681311f5e3bdc0508fb70b1a149c077415d809a057203fc70900fd0a7e00a8013080a2b6c56a971d1b262b642f78adf0c8a056414f81c884c300342028ae115b6098454642a5809a0494209800d29ae3ea4143cc3b188630f4b8e8c3684af0c4c77c421985c2623445141fb843207ec12b85510ab6370a12bcb1304332c2c10c85590aba2c1210ccb0b160608562b88db883f7373442b85671b75065620c8f0720d5006e00a8bb326065d3a009c01b0026282207fc41b29dd004e00980ff140606544d881bb835e57f20cac0ff1406108c0098099133a17ec0b58099133a0eec51740ff81fe004c04c899d0bf64aa448292f125de4b944fd40a5864a10b49f081d48027006c0098a08804b1e3c1754013814a288c00989b1145e002c50a4013837602649008731004a004c6d3879703b226744f18abf145d029651181f903ea00340108643003602943058603240206ec50480ff945e00bc4d840a58d0619d432f96eb0cc1008617282af0249006e341801b014a11f433a847f009a07d40fb80210e521e14143849f1391008600a8683004a006c052847d0026008433a868708e6085423f804d024a07e40fa81fb1e1a380478f837913f5029600a8683004a006c07f847b0026008433a868708e2085405289fa81ff07d40fb80ff1f6a272207fc057009a006c244841b03ea101409281f9032902960fb81fb06f5006e00d804d024a1a0c0fc81f50cea1ca40f6401b809a049434181f903ea19d400d83530e5e0aba00dc04d024a00840fd801b1306278c18c80a514061ae4222844713f626c407f80e104ae08644e48057069e21dc7ae425783f207d40fb8f4b1e9a0ad47a040a59306013409289e3063207e40fa801303ee006c2058293213e413c863834f1392086411b823913f643640528e5e83cf0054118801700ca05da0f2d23f3036079c15041d983b22fa407283711a9d07660728d53001634f20ddc643001a5752072c1e51a4e330c0728c6704ae2db421682a519860794693842d05e1) (ReplayFast.packedGroup 6 0x3312153c2a7013203fc22c800d080a086c1ac81a3145a28c45b78d1b101e3534bd9842325fe22c496d93a926c6241448483b71b8a0c4c3d887b50e2e172c3e992f1119a200c399875b0dfe0764a2d88730f3219043778d3486b30a9c04c80ff0b4628b45188b6f08de346a160c44b23d90a9e04c80ff080a2dbc994941a81ff0a9c22c800d01fe00bc0cb809925ca604c28740ff854e101407f83590132065cb9682c081ff0a9c202932911c24e1c0cb8cfb02f603fc8f64359854e10149c38b5e854f11641dd8359013213c40bd82a7151a5eb45b38b4b0f92622c5b242a787760d6404c810b054d0d660178196854f10145a58d59151907065008cb6834717bc2fd8b68832f00342028be717d6065c0f09372832f00340e08be680e700345f381c100e600345f38639080a4e3c1e38173003a2f9454e85ef17d615cc965896502964c640d188510c1a065a039c00d17ce01cc0e0c19d17d501ce0398bdd17b200345f387d508520704b238be483832f640398bdd085200345f384052efa1eb496d4073838200345f382a717ca17bc2098bdb1f8e01ca153c00d17ce1014bbe8beb0f5a4dca0e0cbe1009a2f740068be717b201c45ed9365163e20740e041e18f5a5df47e341c1801a2f9c009850117be0704ac4835917ca17540ec41c1801a2f9cc0b8a9c833b17e400684050f920704407819d255250e415f890512122444217871725e223e44598b1f21be1ffcba3846d0e661b3c3af83130f3207620e4c7c917b61af446241c1809a17e420281c127521c8c5f041c1882601342028639127a0afc3918d10833b2f745b088d10a55030e77d8f61021a3bfa053c7e92375006e07a81e2802b004c00a81b12c3219145d987e10c96072400d80e70bb605ec0f080a707de004c00a86450362072400d81e11766039c3f08eb12c32176c0bd80a7018a01340ce40a78026039c32280c30a120704053804d089d029e053821b054e0d4c53441c18c8a104c03882a7014e0702153c521054d0fbe51d80c507de0e3a155c00d219e34920f2c6351191050e1558142834f0aac0f24125834e0492053c2ab014d0fc6ab1812487cf0aac83a404d809a04921e9c2ab07cd0836155820c87970aac8c0419d833a04921e1cff5024906461558190874f0aac77243a5855661e21d0c2ab28510e5615594e2871f0aacc0d40ef81de04921bdd61502490de6155950a86cb528c0924359ae8a04921abd45902490d561558a9486970aac48a434585565a4a1a1c2ab22110cee155923c86670aac8084331855627e2194c2ab2e090c6e155959e860b0aac44442f98556490216fc2df02490826104812485b70b6c09242d585aa049216cc2d90249083e155820e84230aac10842ed85560d5a171c2ab06b10a8615582a0858b0d2c09242b5868a0492156c2ab0e590a9e155872e854b0aac15342a385da0492105c20b02490a7e1718124853b0d0c0924287853a0492130d529311d096ec18830315bd0936196840708d90926c23802884870aac1bc422d9d660b247604219a4760be20f3c04d024a015c0a185cc838b01341988143841a050a0e1c40b16bd005600a8eba837f005418241a7802a0ab20d2c0152acd02ee00a80ba833b005427c4195802a132a0bbc01502ed05fe00a94ae81eb0054a1d40ef802a17f2074c0150d11039e00a974e81cb00540df40bf802a4b52055c0152499025e00a9218812300543f64029802a00a2042c0231a76005402687c9012218e43008085012e2f849ab801301ca34043f08cbb06a602ac1da8d37049a10fc05b93d9312630f418f83051d763ac43678d2b09f61524239879b0d92079a055c35306ca47ba04bc0910a56110c65d4091803a2d92042c7550046202c03fc07f009a404203fc04d0eaa55da011c0e7010a34e403f8023009a049438e83331a7e1f243d983a10cf9021603f8023010a5afc011807f010a003404b88df243a126c2b0804d024a1c7c0484097a4260e3a048c0e7001a5bfcbe797f9009a1cb48d785811a8d02160738d4d004601fc36b8561009a049438f837101ce19343e4800b0ed61cec5e9407fadfe34ac1b896ff17be193400596ff1a69010e27e89f109361c8c46c4023aff20762010c63d2a99007601083cb003900860118021188d008e011802103020134092801d0756004c3468c4500861c74620891b30e256d2021c02300860742011c19d06a60084011801d2bba0eac026812500fe5c0430b80850f9231043d98fc11ab9021633f8c6925ee2ed203fc0990155008e3038353009a049400985f103a25df4b0c8d2d2f260fc4534401d802a00840268125012e02fc0a981570026530400e80232432073431980850e5a01fc1a68c37174e30a428681d880ff013403f8124810b0d4c0484023803a008c00b80bf02ae025c02682a10566013409288a32b65008e00b801d012e01341a68353054241d439682ea803b03a40118085002e02fc04b804d024a04c41508065003a50a40778a68804703a404b802301df013410c8125122a2712011c015008603a405f801325aa055c04b804d024a03bc07a80bd14d2008c44440ef81d2010caee800d012e00840268287024903a61a98042817f071c01082a48157066c61b8c3d2e3a30ea04bc413038e104c0db82e9012e01341a9872d069a41d4092826106a6202a04bc4133072))))) (q (q (q (ReplayFast.packedGroup 6 0x36c00a8cbb01324d5c02698132f6e120c564831330a5063e0c78cc503ce32d40ec864d002a37946598445040a2b2411283c72e4d089622281d9002a2d2c1b48c2910160f142424205803a5dc45a58cbb185218dc35841e7809a08940ec418f998a37946598cc50bf2013400a820515920d4c00e8b4b010a058c29589432eee106c65a89092f6e438c16093370756079c6148143031e1e14037824a840b33141028cb52a0e250c31a8b4b271e32fa102c2c1185208141d583c7169601d415385aa840b33141608c29088a013400a9359090a1e4c3cb8a13120e242496793372f162d2c6c383e70f7a4d4465f8fa51ff640bc81393cf13120812160c3c5070d0ae615c82bfb0d62b2215cccb7085e270c9be42abaa0e0a9e31b8cba81d3005480340bb8a0a166c30297af09821f5c05d80e912d50a8e31b972a84b7613c0ed4245848a4392120c03f2655086e8f4804c83b7569414f41d7871655ca0cec4ad297205d2052c05d26be0dc4561864d014a0ae4572825b1539029602e8371158619340ce81d700160294374916683af437c8b38bc6833b0dc45f5805d0c864b7469a8ac31a7e2dbc0ed88b71a8d05d62e682a280bb0034321889506e201740ba819d1a36075c0ba972d0b7e4dc40d7800d08120fac148835b06264b044ad8a590e2e0aca0ebc17500ba5cb40ce845917fe102422984b6833b19340058b1f07762d14326800b17b501760ba84590c9a5a04a45805f0f2215fc3cb81d706e2017410d80c908a21ef40ce90128437116400683c908a6117202ec1d700ba1ef4006864d033a5d7c802419d9f8e615c00583f31a35017600681d708b2017422883cf08b90176305864d033a3f1c0058d1b30ee01720cec7bd001a191c3268ffb200a3f8c6f6902f30ea3f2c0058fb908120904628413f827e0a7a0c5c6230c4905d60ba800d1a721f4409c8d3e82eb0dc40eb8be11a7e0c0c5b240a58c9a02946768bd130620c0c69c413999b204e422d8e0882cb004c0d8986d2b3605da0a8d5a5027f1e34175411d881a34a208bc2b306aa5692082c23b2ae902e67408e990fe23a52039c07301723a6c08e8f328173045c252406b80d638dc08280b91c3902968528b1c80d702940354115822a02bc16382c2822b02bc7ea82cd1f25043e140812906b904160828efb1c6d041677d8104820f1a9426f40fda0023af41668f9c81e303c43b0876723a903c68e2875b238d03ae84484d11c9d038e2d787bc8187046406740b9822e044470840a5822a030a035cf61023e01aa03dd66923b501ce7ed8ebd021e3cda038c56903b101762109304802b01cc0068d5100e6003405c8d25002a00bc5f34015801a01cc05c8d2501322dac00a8ae1014a0aac6838165080a01ec02e8d4319820c8c2128463115a4cdc98d8d3101f603f40098d510316052c45488910f9a0e041af93d3005254fc30082e10fc901760068073002a2b8405c8d2500ba076419c80711a2e1014481407180ba0764006807301723494038871d002a2b842ae833901322dac2028d5107761ce40a8405d80e6003405c8d2501322dac00a8ae10eaa0294683805d07ae354409f8cc080bb02e400680731a4a0054570975900e6003468b80a51aa21014039800d0172349404c8b6b002a2b84683841d0556118c456933700ba34c430087cd01e2062c46582dd1a910296039800d0172349404c8b6b080a05ec6a883bb270e0b0468b407b80e602e404c807b290e0aaa03dc073001a01ec05c8d2501322dac00a8ae1080a0294683817b03d2106c660832308c622b499b89d5201a4b843998d430b9e4e7c98d8d30814b003403980b91a4a029468b841d00e6003405c8d25080a4b7a052c073001a02e4692801515c2101403881eb065a4e14683407b80e6003405c8d253046481c0bd8d07080a026400a8ae10836076419c82ab08c622a49788106802b029405c800d00e60264075920702f60aac0b08b6b002a1f8469d8d491a8605d42c48d310936038c037807b02620d446214175817201cc155800d026e04cc1a8806f19820f3424787c681d701cc0068cc101723494202817501d62ef40ec4175801a01cc05c8d2501322dac20292e52652341a075c00d00e602e46928d3b198203e46a18743080a345c10d82c510be03ac698831d0b1248246214107801a01cc05c92ef1a49029600680730172349464f8cc1020e01c40ec809916d610144088315014a1cec07c83b70e9e310c14e9148820f076400680730172349404c840504364b9415580a5198102e6039800d009a354420982e5286e345c4b692cf118a34ea039c107017234a405c810700e6101415f80710e46347a083c41300e70bcc0398175054e101468d819d271e5e3c9b9407382ea0a9c039810705e705d4153966b00e50a9e0ba809926ae0a9c68d8d0b0d2a2dba153c17526ae18e42324197a7aa25b496788c482eb02e468680b91a5218e42a241678bf64c2a07fc5d1268d02e605c807101fe18e41538197080a059c6a685ef06b1059e07f82a7032e02e403884050c720d6400985f70bf634d4ac48b6e817303fc31c82a7032e1164202821b1a361084c428b6f01723534bbe87ad257a05d43fc40b98a9a06bc21086390bde47bc4e093a9257a241491b889b2de64b34bf883e907d602e40b382f3283a22346fb43ef9a9a599c68d43598856) (ReplayFast.packedGroup 6 0x2c0109439083607a406d808500c23482042c027008633f4694805f17ba05eca1c841b03d2036c04c8b610c9a002c0108013101e284c482891125e2210c17d93551a3a02ec2bd8d1f30aa1ef42b391c880c31d0c168405f8016008422180dc8087009c69485f9001600840218bdd28a248dc48292a88087009c1bb8021002a02645b084f11a3e1f444be402180160084021802700be162c2c18d251a4214cc68f405f8042009c030805f1a49018603081b70042009c00a83570c86347c3918731039634a48ce8d2280c3002c0108043004e34340308d250b16347cb7f87311a3a34a4691978313150186013802100bf017c5ee80610085017e0108043004e005400981bf01321f840d18d1f1a42556c0e089048043010cbfc801d002a004c02f8089037e1f849ab800b30265edc20d85f5009a007401080b7010a342c69f8bbb1a8d021604287c90e7e340c1a38d1280432dbc14a802116d1022602f97f9003a01340cd8639014a02245b78b5f03860a544fb96dc814b01345f581c917c10226bfc819b0c724b8c48292f100be541c68d86e50015017e0268353002a016402f82c102d5017e00a97f903360074c09816d0a725eda02cd5db00b1010e02f8043153a009c56b95db15aa4d5c569804d032e2b6a02fc02715ae010c54e81b10132192c026801500b2017c0d381c680bf009c56b804d00862a74005801500b22b54149935706da2b4c04c87d5151a22742ef840b155a434c02b83e1076a2b9202cd35703620134c08844700b21efc1e94043804e2b5c026805f15c2202456d863f01be328c56c85ad30ae2b742a5804315bd017e005844328722b92013c0a5004e2b9402f808928710376a87890504da184c13040a5814a017c06e81ad17d5037606e80f300be029401781e12872116c9b940f380be193422c880f002a401c20680f30a1e0f5415a80231fc903ce6e282b511f50296052845900be193404c80dd00463714407811d122222cc005842d01e64df422582b52251047604c805f007a4aa2079c90512224bc445983b3286e346a06ec05f00160c8c21682f108d5029602f802701ba2b942fc80a481bb002c02f832301ba342c21690bb08d624cc68080990a622f6206ec00b0646116421280dd013213c423593431151037602f8149030e2faa056c099151902965678ad2811310b4005405f80be009c0528d5115c202645b583bb22ce002a02fc0a50335009e01380f301ba017c5b78beb014a10bc6a897c912e634fc40197770e662414b8c80db011202b431097bd28a502b60db809f802a072a044c05f01ba2fac0528d51004e2dbc69f9777120a5c6406d842f2f9225cc40187330026052ca29858309d224642a184c30a0e039c056405f80be605406e812080bf03747e69438804f037422c80150026017c0e88027033602245f28be1023a2f7caee809f0c1a0d449df814b027104767e38734804f017c6a8816901ba116411a842f004e0c4c162811d08d1009e009801503a235340798d3f029e311caee819d1a6a126c013416b838e0e8408a416981ba2faa0a7c05f01ba0d44aee819b17d6004c00a81d10c7234fc6a68d35299617bc0a592632e26342a079c0dd002a004c0a7805f03a203cc5f583ef1aa103ce06e814f002600540e880f3302a5bf45f2896d259e53b20a7c0dd014a03cc0a78b6b17ce250c6a8414f81e603740a78b1f02d22f9431a95fb17d505a606e89af1366168c237414f837603ca090c0a517cd03ce22c80dd17b6022468d40dd8fc2037407981211a22344c27787430015048607980150812193422c880f200d03ce06e8015002606fc0528d171a9234ecb878d5081bb0dc404c92e530261164278850e807b17ec2fc8b6e80470c8c005c00b1592008c5a5801d196e026406e4023807a33040058ac901e6008c65b40f3807a33041b8800b159203765e39815198900f665d80f3196e17ec0058ac9035618dc1eb84230ca6541c4828bc711ba4bc418a880101b603e42e581691979002e0908cb50016330401e8b4b01320aac5e3403d824232d401e804d196e002c660842301b904860a78cb3001633040b5812125ca2f1a0a7c00b198205ac01e804d06e632da090c00b03ce330201ec10b1976002c660803d23ca2444459818f178e04840a78cb480170dc45e3864d1976002c6624117822e071a090c12106e23302090c0f3196e0cb404c8b4b1976605cc29891101b622cc0f58121196506ae31b80f3196e32d40b585fb0ca6241497881ab1f9a081440041ab996e4b949778cb282d703cc5a58099178e32ec15f803d81e62d2c04c8cb7178e605c01e9719120903762fd80dd02d5053e56480f3196e02645a5824d01bb0eec662403d969600f40a785670356056406e41ab81e606bc65a82b90ace06ac24c9443197e19141b241ab8ace446c06ec3dd197d00f6c0b890711ae27944f0814f0c3206ac06e80cb007a479a0a7c0f32bfa32da06ec0dd029d08163e48cc483cf03cc65b8cbb2eee242499b890711ae241431b81630bf627944f080150ace10bc983831f2e3251f4bf286190f9e1f4c0f38523021a4e540e341e78e361bfc390892f0e89063e07982b8824332dc1d6840d08d903ce00a804d031e2f1c0909357013206c4aeb8b4b197617ec0f381d92b92241c96780f3196a0f4c3df843083cf063c5e381213046)) (q (ReplayFast.packedGroup 6 0x39c0e34021838e2e640e6400d801a14443218027009a191c0e381cd112a0c1401040278022009c26b804701b9009e044801100ea16b4321800d0a221ef435a801f004d01d62d686432aaa0034be74027802216b4aaa804d001a191c37c814d00ea009c0f64059827201620bbd1b90eca46d20b9c40b1a19009e013804c802300540268011011205c60b890031fbe0b1c760417182e20b4c11641719faa0b2c75b416d8c3a187c94a416b9e363c643ab8f1c82d305a43b1875d212905a684587572119043e3be810e82c306c40bb8f810399053e0eb94d2818700b40614149803e076209cc13905960b1c00a919682733cac1648127802a3c4a078c0f1228a45243ac913a82430a7c8508174823b007cc4341178c86073a08ac66f054903fe79f81111d8d03ce72c823b1d1503b68499047048e394206fd045211e091c72640dd9b4e06cc17440d385763f3a066c01f051903062048d0e8177058c1b597b4816f005489040af8b3652e2052c0150399026e13f92a6811b41e484d87df212502260268083803e0ab203ac0750022121200ec015022d0046008804d003a0ab2008c04d002211fc0cf401d802211fc026878d033d004623f80110f1a0224026834f04190046026801d010609cc046836308fe120423c801d01060234052825d04e609d4119804d015e02dc15e8fad1f6e01341e88053009a1164008809a816f0234026847f003a3e5a057c01d011a39cc02640a584ea0134739804d1f2e013415e902a81370df41df8244811b11fc02f82f700990046046831b009a11640088ff707a20d8c7db8e732056290c1be80530d760bf41e088750445023600897ca81132884026408388fe060a00ec47908fe0134041801d069a0d140e3808d20f5020eb01925108f2120423f804d05c609cc0e3809b0106054c1d38305250a41ea041c089038e0de4046907b06860ca4463808302ba022419483790686020c46390228113190c04482e8813701341cf924f13fa02360238145300a0e9a044c895036a0a82041c54903f613a4046405f808e071a02bc6ad008e0842021cf2723260b3484a402786f20fdc0134025804a076a013c379071e030415040218c5e026c1d2819e803f0054013804d003e2024010804306620614107800f0cde086c5104043802a0d3c7784021802a009c0268021003e2024b918043033e009c00f88090f1e3262021c10b002a122c0ed817500ae010c05e881b0225010e385821a803f009c026801f0086005402f4043804e0134021835500c300540e34043803e009c02680151441007e013804d00c2015c106801f007b00540cf401f803e009c03080570302010c010803d18861a345d38c470bf230f4334800a807b009c0308057009a0cc401e878d010500f6013804d00c2015c01e83cb004e013403080570662007c00a910f27410186013804d00c20d3c106803d07960de400a819f2c6a009c1a7804d004200543c787770f12150c41680fd1eca310a030c027009a020c010801500160c6403080858322003cbff4083804e013403cc015022901d600a848280b344840c48f08803f009c026802100160c6400a805900c20644007801f01050186026819f041a0d3c7ea8eb305a63f7a02cc3a70696067a021c015004e0164026802100160c64085804300be060c1a785a480bf07b46b380af0f1a095c803404385220e9c0fe83a8807b009c9ab803d0086009c010800b01c220240858ca3266500f60cd8043004e00f49c7800b0c72017c32991ef0bf2353202fc595004100f60058043004200f42ca92a88087009c0218be71012037c0218be7004e20245ef85ad00be2e9c010807917d61b745f0856317ca3f1c29740438042009c02f8ba700c20eac1e38b1f00ea010a030c05f174e0184052802700c2022420d938f17ca07945f54061804e02dc030800b00be013400a80850086111423c8b1f17b60f9c14990e120f20d2c0de40b780be2e9c010806f00ea01e458f954117bd022602f8ba70112029658f83bd17d50226013806100be2e9c0268015271e0f9c2428be50c721e4c3c68beb03c21ef47d2825101a60b3c8e64085804e018402f804d002a010c58f938f07ce12145f2878d17d607843de917501da0b3c83b404380be2e9c5f580210bf6010a030c0270042013402f8ba70656005403088f5163e2fac01e8075077a010e31c92a91f8624240a5933700864f0a030cba7009a00542228bdb038a090c00582930696431482f82d7049e094472e826f2c15017e0138021002a0d3c02b806117ce017c58f88f502e661ec20d8bdf0c722fac2b6834880c300540138057069e2024245405f8bf62fac0058027009a008418c87c9142650e448292f10ffe2f8418782e68087058c0b0802726ae004c5f5805f17ca19140308be3008602ec5ef4061804e4d5c010855b0c8a058c2e78a131aba24243d688cd02e1017e0b186350b46009c9ab8beb0bf609b448488f91f8e5412021c021004e0134021805f0016058c18c80e101fe513c9aa405f804e4d5c010804d2fda2444421800b0632049c0668be08087010c00a805f2bf22faa02fc02100865184013802117b2342cbf698110f922414005978119f5010e0218d0b1f3214aa021c1d300420604a30816c804f009c0218d2506e2009c1838043804e34a40218cfd00be2f7404c8b6102f6) (q (ReplayFast.packedGroup 6 0x15e404f40858bfe154c2d440598322021402c4095803e06c41748095014a191407c81610f7a1d3c15d81a105e20c0c8ec4095836202943228061012a011c0b240958362093418781cf240e05ecc3681b905d20aec0b0806103fa2ecc04a80c500820f0c1148251055e0b2a0b0c1b1014a1914174806103fa0c94bd680f90fc20c8c2f385410a8e0aec04f8491147e589419790e902c20cc40de4161864a1f840d882e903fa5eb42f380f90a82029432283230576151c51f832f21d2093418781cf00c2124404f804702c20cc68b6826e865f008402b824704ee0402192c01f03620ba415d874f20b640ea04ac2ad01290c6e263801f0b190c661238b350f3103ce306809e81bf03cc06f426f9952390212bcfe520521da481841a7836e069a11ece1305a63a1a11ad60701d1084e18d8318842306c40308041038d079e31a944c82cf0b0c13082bd02ce0a9a0e9c0dd029106ee1378e5a830f44ac268913282af0c9420740a7814e000a072c08301ca04e20a9c4f5013d053e25a81190375045619b83390595008600f811500c2008415d8247029e05643de82f12079053e08a831d1ff9050e0ba86a9020101ce09b80730159045608a8131846a0b0208ac1310582015c030815302ae04540c680670286074c0f481b70c3a061c0a782250722095a0e9c1fb216a3b3a098c05700c2045409881d28287050c1ca817483a70ca40e941318262084c0ba801f0d8904c60f48645022a015c0108061040a04c4125824682631ef405e82f1059608f403280bf063a092c8bd4121986a0ec40a482cb187a2cdc2968c42822b079c02f81ca822705d45d681ca80af04c4089402185d218ac02b81b70c86191c31780210241044e08980ac8043018402f87fd24d6017c00686430d665b6c0104057836e06d403083b900be015c108811503c9092635d823b2bc905be0b78248865b1c6c1644173881a05ca195c589013d0c8e0fe9322849306e4124431f8e6252e215fcf35021a3ae2150c2b9202904060ba8db10395023e047809e815b2b9415f802f153a0afc056810105420e6a080c10115a508be204841f045e0522080c10115c907560ea814882030afcadf841b28720402149c4bb013d0406149801f030a16b40804293805e2a949728aef04960a4a08ed2e53025043e304809e8183047406040118022043a064c011019105b6008816c809b00440264173802205ca183c011060d0c760088a4082470044091431b80220cfa18cc01128650c56008850e861f004418a4305802213c2181c01120c50c06008909685f700445d042f780223672179c0110cc50bc6008985485db00441ae42eb8022347a173c01118050b960088d9a85c7004469042e18022338216ec01118090b5e0088b8285a300446d142cf80223692165c01118710b260088b7e858b00445c342c380223432160c01107a90afe0088ad6857b00445b042bb8022204a15cc01108a50ace0088ce28557004460342a780222f72152c7f1206d034e0698ec6804f191401342a1803e319a072c3330291031601480e5050e031214fc4f3013d0a568189029099a407a051c0a3013d0a360f281cb035f1ab4393411d884e5a92060c54d084206bc204832f066a621498f923711360c04966409f802203040db828d0c86027c0a5811d003e0a8440685ad21aa34bc7048d34851b34c4150828d02922d8cbd9890525e20a7a146c0c1052a0a82060c0c106e2004400f880d17be0a8401782a501d1030615080c105190a9615084091af90a36008801f05190a860088d1c852b34c414a91ef120a4bc40a4829f83aa32e214ac1b72c3234ba149c40901d10a3640a80e884df42f426890b88427017c109426d836e0242130c0111a49096e00882ec84af00441e7425180220f32127c01108990936311862f0149092e00f880a8317062c0f44015802a233a012c015004905c600a8170804f00540134021802a00820b0c01502c1091e00a952e824300540904245802a4ff208bc015022d090e00a925c8087005402140fd802a03f211ac015221d02e600a80b8845b0054afc405f802a017a0c5c0150315089600a907a82a300540a8413f802a04fa111c01518d5086e00a8400841f00548aa4143802a050a0aec01502b9083600a8fd0840b00545cf41fd802a227a0fdc01507e107b600a907083d700541bf41e9802a22520f3c01504b5079600a82b283c30054b2041db802a60120ecc0150b79075e00a970883a700541bd4175802a05d20e8c01508b9073e00a969a839b00543d541cb802a076a0e4c01525d5071e00a9290815700540554091802a02420e2c0152309070e00a8e7c838300548cc41bf802a41fa0dec01505d506ee00a8eb6835b00547ea41ab802a38c20d3c0150805068e00a83fa833f00548c5407f802a4642008c01100fe05220cec0152001032600a841b07f603220cbc6bb10ce20648ef942683230054861418f9d2a473c12390be83133c5c15d90ee830f00540e381cd0c3e0d820c2c01110190446432887080034a7c4408837016614a408880cf000226da0c1c75d029105363b481488273005480140d581aa20a202cc01500b1030e05a80c2821309dc53d40dd81ba47448e7875b227d01ee01b807a81bb04248a287570eca4522044c047166901d63748d3e809b20441b88454801b003408e4027a2aa) (ReplayFast.packedGroup 6 0x2b671d81e51c5600cc02b80ad0ef60d7409a40ad9c7638ac1888e38813738e471580331c82015c0a4875f16b204d201fc0211c4e38ac0d58e0d058e00cc02b834f03960a24712877b029204d419386bf2352218c91d821f009e00841428e2b00ae072c05e8061035638341638205017e24a408e81fa8067035c1af81b9023e02b2008c09f053e0a2419194b88003035c64c800106c2008400882571fca047c720834f04f60a0cb088fa7048e407c101869f007e21ac45f803309420ccc03840338ac615b41724011800200846f880d71d8e018412681fd040a02b409b804100b6028404b8a3b06a6407c14a85170506091c17540018022007c0008e4100663b1c099802d2c6a3f3c06980b5047a0b7c0678fa7106a20c48a9882b20621a8494e8fbb27420864029916120761b0418b403381ae00440a490370ec640c40008e4101d23b1c030802d05a6146411e8003106a219c45d8033203e01242d886a5207a49ac5aa8fa68003004400f81491be203a406b81291d8e018479f80b3000219ec81b876305a61464818823d0d82041c80f869701a2036c18b40019d8e04a479f80b31f063e9c11a803705b2033c7e788351062000481d96631f760bfc0a8890f206208dc360809b1ff900460a480d701fa19ec81b876320623b1c07f811b0022390207ec0d70ade15a42b88c990aba36e414980fd05be0b647638fa71f9e01840fe80ff023600dc15b853f1c8220d4b3180112fb2219c4169427206103f664c80d7003e05242b882ad210240da06dc0e90d421a8c1ab40d7a05202a600f81848117565c030407385361bf4393405583160262026cebd029202a47ce80fd009a0b641a78fdb00e607ec8d48869114a0f5c0ce8157001501360a480a91f3a3af48118175009a38dc02a8f3701b658c40a490230e360184045886b117e20dc43488a510c6215491d814901523e740ba804d1c6e3af402a8f3701b602f48118699006e03f406b81051f66042c810827f1fe607cc7f48145027a40941f6830b06ee248c805413d833a052405480fd0ea20fd41eb92932015042e43588bf1d7a01840268e3720460674c0190170b621fc4813410580c2052c0a480a901fa05d411e8ebd009a38dc02a8f37017a408c0fc806504d224a4073902106e234e4c0181971a75022e4358837029202a40ba8ebd01fa1d5409d808b0005036e11c82531f664a74810408b82921c6c811405581b60434099404d829202a40ba90231d7a3e7401b80fd0eaa013409d81291e6e02ccb34814901523e7434c8ebd006e03f4103404d829202a40ba90231f3a3af4119828104ce58c48108fb310c648ec02686bb1e6e0154b26822106ee022a026c149204602a40ba8281204240a43ab9025033a03f411e8755017a016cb24892925ca1fc48138061049a0134ab8824281531d5405482d505b63f6c1b49023004209ec1b240a982ba1d1c811408b9e6e01cc04582d524a205747d99023061a1d1c3bb902481173af40598f9d01fa00dc16c9023135a1a6408682071c6e21ac41b80d70f2a58440229021011602a415a82671f660c24814804d201502a6176813b2ce21d543708fb28117022c051c01f0275022e04580a31d7a3e7401b80fd03f202a4085813d050e02f40398f3702de099c1408fb320420154124810506120ddc127900a827b060411980fd1f3a3af40fc8029027a0dac05f8f8486d700dc94b43699b5202b21b2c76718c10d8e00f874c84af095c0a4436182e200741ca8072821f190c087865e86bf3834715910d01590d763ad814886b75e7c7f141b9837202b21acd6490a7d0d5e81b83558fe240f21a7c23300410c463b2814885871d4c0a442a1834602620b9c643069d032e2b28148818f1c6c0a4409982921d540c28099012a0b0c06389450541031e04a817281330b0c3aa81851a3602641dd860101d2103419c8abf0f92335c7f2871b0ad240dc763893905be0b6406380cb0da63e9c7e78311040d0d4e0228346869f043c1a74351855e1cc204ccb5f0586026468d8173805e2f6a072c17301c90d3e157865e869b0a4c2a0410b82162872054c10b01510d2e085858e8693042c8f8433782161642081c10b02050bb60858b0c8277042c17640ad827602b2099c133015904de09b80ac86570cdc05642b1865602b2050c0a101590a762c080ac825b04b4056412b825602b2097c12f0159024e04980ac847b0a740564087810e02b207bc0f7015904a609480ac812b025405641c3847a070a069c0d301d106260c481c480eb01d417541e783d2390a093c557024d065e2f781e682a308ec0cb40c38562030a09fc151027d02a626380a8868f131c257409f89ee027a1a2c57b013d0d0e272809e867f139c04f43378afa027a19ac4dd013d0cce377809e8143028404f43318dce027a197c4ab013d0c96271809e8647181404f430f897e027a181c4bd013d0afe21d85d884d75974386417f802605fa0c8c40d01c903b60c88e88805703b4135825300550abe04f85870159096e2c2809e813b0274056413584b63f82035c06b026a02b212dce3d02323b0a0e7c38b071106e67158da902363aca0c3c4f3013e06e40e781871cd1073e26684d31ccd06e6279809f226639ac267912c83430afc7194191a38613448d8416b9d2a13448dc4165821a05aa0b0c01f04b503e6a0f81e4818b)))) (q (q (ReplayFast.packedGroup 6 0xcfc15d801b01d1003e00f8017066e003c045401b8172049c0868340801f06c40578675065e003c2f085a1034a078a007ca3f002202bc192833f066a0d0c00b801905760cbc0078675036230b400d400f8cea14ec0d280fb03a6065409d802500620a2c1ce8399001d00c61c58391001f003c9e940258cea065433895988033009400c80af068a0aea00cc0192f4e018200cc031004a02bc19a809f0c5a00642a34031806202bc0128345002e04ec16c859b067e03a43248343066a0c9400880270516012404f81b500f206dc0d98929019e4a6c3d481cf06e90126322822c804f01940fb8026806302bc01283450d5600440804025815e0cfc00b83370f1e1e2c1a18011171a009405e810300ca02ea015d1a323561d5c8d340198d561dd200bc0af06560ac419a833f064a004404a8061009200ac00b823d00ce072a00bc0210062005ca70831d02463ff200bc061045208ac00b801900d21b2c0bf815f038e189c493403182da0294315862707265582015c0af00c20d0c19a833f002202ec11e812d019203a4015806d037a02fc06d831d22ee38bc83c8031216102fe0fc9735017e0a1c04c84090595036e057834300220cfc05d823d0581032605782b1057501b600880af067e0d0c05d812d047a01840248095066a1aac16c97a7096605640aa820f03d2004c014806d02fa051c0648c350242094412780db03d502ee1448020815f00440308049015e06f406e820f03d20aa433780ba81bb19141a340bb80c2012425840af8d5612c2055c1b7013f19140524079836e06c415c4033803e00ca038c30700163f345608beb16de038405d406384aa0522019c1850b59004601980112c06012c35984b3003e44940f480a503ce02640d882b905762122019d4b90d66012c258835106e2004416f888503ea009c18f808f018a597c02b40118d66012c25894b900660d444428033047a079407c81f500961acc25994b9015612c4038818d01ee0c3c032801106620ccc1a182bb243e03c40a4401180220ac40314071910a03e4019823d00ad018e0a482bb01b900ce07c81f500961acc25994b9015612c41918885015e03f472382d504ea0974082806300665cc4149802909b217a40ca80fe806705240fa833700e2027c0198e37061e025c135807880c7018c116965e80c702ac1918649034a009c0f48062820b012c35984b303ea2214a5c84b101f203f413a80ab041e0412055c01902aa02aa082c371064600a4187809f018a597c26c80ff83d2093c5e481a081fb001c07cd4b90d66012c258888503ea03d6047802681bb1d3c06e406380ca026415c824b00c6212203cc16500f1036e06d90da81db0d5407440db8522068c04c83df07b6453a023c26d0131003ec1180db013203b41b8800f23da05e40bd81410bce508404a818d049a08440248047039219e411880f5003e19c42f385db003a040409d827f060a0c5207ac2bb03fa03d40ba80210f0a0a2207ac7811589036e0768371001e47b40bc817b0282179c1eb9823031a0ca402380db03f6048c7c39014802b06fc0e28015118103b61b880ed001e47b4009921101ea011c09f82ba81db47b40bd81b1039a051c4248098801f47b40bc8141284206c404a98230206003c0e340cf819e0a8206dc71506b100b6016829e81a7007c89240cf819e1992068c3270015033e1ed83d921ad02b68bb91730eae45e2038c14900e2157410a40799eea3dc43ab8f7280cf451c02b405d9d221d8c746403f88120c1a019c303013d00b62b780ec803b05240a9856f069203b2003c0330042001c01f8079019e04d400e802d02e2082c104805d01f2096c25885c10f22153a02ec02102e2082408c8ec11d5e089c18c805d049500b600e80db006500760688021000e00cc2a7814f0cb2052406980cf026a01e401f8057003a07940b887530416082413c80671f563acc7ef81ef0d7e00b437f934b1fb2147434b80ad08be1fc43ce835a815b378c1a58e530cee064c29b8fe30b660744178406782321d6c760401d829200843a3801d0412019c08c8339015a4d2c9c98ec52db60bc2033c01d069e019a069c03301a603e600f80d081b71e2c2a740d38cb6153a068c2bb0a9d019e7de8fab07f23aca031c59f0032019c031836d039e5f9a067c03300ae2d642a740798066015c2a780790a761dfc99380f880f3008401f8263000e04d4019854f00f21e2c0a480ad00ae35bc0d68fbd01a2033c106805481a320141ed81e10131033e0328397114208c2056c1190ebe3afa03cc021007e098c161403f8066015c03c81cb017a00fc03281fb12524b94118866d0a9e05d43c58100807f015c0e58033069e0084144877b026a00fc7d586bf1f2606b40ba8149050a0eac367871700f2001c2a48771128222cc056886310d248ec45296512cc24c4c95081fa815b0d3c0ff403f80ae072c019834f00420a243bd8135029201e40038119064e3ab475781112ca1001e003803f00ae008400381cb017a05d471581ab1c1a0b1c019932700ca04d40fd892925ca49d471c809b8ebe0522003c09b1c1a38ac0d582c7015a0b6c71480b503e20824019834f04f2098c36f8e2708c20bbc06781350d7e1c0c14c887f1032087c10e800706ee38b49a58e3501a21e743d389170d3638fa068c1ab06de0f5c4a640cf8f0e015c29d87052769) (q (ReplayFast.packedGroup 6 0xee02c81e502ea004402889e9007605dc8dc835d237a1dec2768056807701640ba801113d201440f2803b1e560c441ae8f251e5a1a9c36080ab02220caa01dc51d206d007e06b806f012a04bc09582050042018411980a1013a024c043814b012e0ba4052863301ba191400f803b203e00f424d82e70b320b2201ec2d70b320aaa01dc06f05a20b94964849b12ee51fc00291311ede062427f887d21dd007e0bd81670b3203ba004c4a30f661b8a002c03b0012001400f80830d2659ec04d8ec28077001404d803b007a04ac00f8f3a807b020c16c805701060b6436780210106580c16c828918ba019414780bd00da08c41c6808b01f900ee01e804c801300f402680050136580c7d1870b02fe580c7cd80f1000a020cb0180091f1e010c7564009ac0600240958f308013001404d80832c060b6436780090076003c0758057264e02ea01dc0092c061c2c01e8e3709a205fc84240098e161b3c004817f053d002600280832c061b3c007832b0012050c01d40438072226493d403b813642247278f491db200e412c8ab88013020cb0182d90089001604182d9000a580c7c9400581060b6475980830e160b6436780090086020c01d80b101060b64004800f0166012c0028fd88097580c385808305b21b3c1198253024622d470e832b1bb6451c0188016800b02cc00286cf01060b64004804b09a238aa025c0832c060b6419593bd1c3a01160108289012a451a004d60301060b64085800880771a4cb4440098d26020cb3d803d01060b64385817f008a1a4c79980370106580c16c81f9025602f489c8b552d12218c002800910aa016c01d8f89008200a40a291070f3e041c1b34045a25604ac7af403d829a04f401e808305b21c2c0bf8fd8808705fc0c3403d829a04f409b8043225e00f400881748087043409e803d05aa010c09b80451e2a421c349804b0252598c7b590b7016608ec03d404b826e1524367806b1d0d011601e823d05aa010c09b804b1dae011470b8577009e014c4438ee2808b00f416a80430a92011409481ed03fa19142598347069a0332025c03d00960174349967a80bb00f416a81371f41012e01e82d5008604dc02590991e8e02fc0be824a809700dc349803d047a0b540218137040e5a244358005106e15dc001813b01963ce409b85490d9e04a4b1e80df012a043c30b4043830604dc2a486cf1e4e05a408686932cf65a247bd8005025215dc02e403d821a04dc0c1813d007a0cec0218a0f236d00f60258137027204f42a486cf02c200f478a82cd210e09cc0e1806b89a60a7a01ec5490266453401e404b827a053409b854902e244bc19d81750d66012c17c806b021a12c4050413d829a04dc2a48185027a062c0b8833b1ec62bec781418b821a1b3c24c8549099a0a7c09e80a102c104f60c28549099a1a4409b813d1e56043c1254185899a1a440a6818301060b6409e801f1e0904f60868517007244f200fc70b003e04f20bfc6ab027905f632180ce827f008c09f8151276607520a9c29302a505260068d3a815702ac0a440ad815a0522038c071029103460688148822f045c0a44115822a0522089c113029101ce039814880bb01740a4402d805a0522088c1110291007600e81488217042c0a44101820205220bdc32d029104160828148818303040a44103820605220b4c169029105de0bb814882f30a8c0a44171847e05220b7c383029103de07b814882db0f940a440f181e205220b3c301029103be077814881c303840a440db81b605220b2c50b0291057e4308148819303240a440af815e05220adc15b0291027e04f814882bb5dec0a44159a9e605220abd6f5029101b6036814880d301a40a4406780ce05220aad54702910546a188148829f593c0a44147a43a05220a1d63f0291050636c8148827f1cec0a4413da4f2052209dc561029104de3b18148826b15a40a4412d8eda0522092d2770291048e36d814882430c840a4411f864e052208ec771029100ae0158148821b05242a485710ade15a40878d3a81230934030810d028a024202cc059033102de8a580b70fe2451208dc30f02a5006e1eb801a81571d5438840998156026208bc755062d04563aa834882271d5419b40738eaa01ca072c3d701c904463aa8e52803b1d5400e410d834e0262085c7550285041e1eb811282031d5408041058eaa0a32081c755035d03fe08b809881fb089404c40fb8436026207cc125013103de3aa86f281e31d54bca40ef8eaa0bea070c7552199036e3aa82f6819f07a404c40c98eaa0bca05fc3d72c9102be3aa833c813f1d54c3f409183b60262045c0ef013101e60eb809880db1d5445040698eaa4e4a033c7550a490126048809880630f5c154402b8eaa1d2a013c1b701310096bee807e803f007c51f401b813210240b34019850e0262007c0af001e096c1928643030a198200bd2e50131003e00782450032005c00f81490276045416082bb063a444a00cc011015e0cfc19a8343002e006400786450b3605d40de82b5066e006c1458027013e1924316862f036e266c2a3401b801e004400c8175056a091400b800f015e0cdc3248149002200640de86450b360d0c19a83253026085c055804903da084c15d802a801f1ef400d80af001e005cb2f853b003e00641a18149057603a4152922c8037007c00b8019015e) (ReplayFast.packedGroup 5 0x9941008863247621ec0748009220a46fc860923915fe47647bf87050a760d8a015c015003204348e48009033d0096012827d005a076408a864d001a0dc401f80ff029601c2012c025022a0002012c00d0581002600880091f4d007609882c1001a03cc0a9811280133b1c0048005006240dc16c8fce801300dc5aa886d120221ac45f883710d22294431887b0fe60054009803100220014189903700da0b6400c801b016a0adc00484090626028c005823304ca00740a882191f7500760868935127e48dc98c95090caa0a9c1b8826080131fcc347810d06260eac14d8073052e103c33384ff0e061aac09680a3126e2504119827d04ca235c459851f08d6002417e81ba803704348e9807f2126380c79290fb003604743f98037016a003c49a8b55236a218c435887b106e0adc28988a707c60a6c37e87030056474200cc0150022004c0188005206e0b6400c91d321263c9487d869d003900660028031002240dc16c8ec71f4e3f3c349801c800b004c01e80110026072c00c80052061006e08691c2803303447f240118062004c00a80450022009489f86ad2c06053c0848f2521f6474474780b505ea030a008c015002600c4022801100721ab4b018103029e042437e80630076006c8a591491cda001c8688f09003221bcb92825f214d006e2a4809b1e5a07048818e97016a030c12c8119106a20c404a82af105621ec040829b03020f6c00d403b89aa026cc404039808a004401c816b04ee008201cc127002246e401c8045016e011c119827704be02e485f81190076029a023c12703ca074c05b80f10262063c85f80b900a6046403e803b01a9011616f9036806b4bd4b6d81150645004e0098031802a03b2009d03701d2027c385806d0d9e00c4009840905d600d413080cb02f2242c49d811d008a09e407b40458626072a01ac5ad05e1004e03680130d42027c385804701a61c1c07d838523ba0182018c0152079007605a968880333c248688f8b226202d44d492450069005600a86a3003209fc0c98124803300543518193024a09e40854015802a01143de8019047a039404c4019af26064c015806905850056054801d002a25643de4015803208d400780148033011426d827100d2064cbc98105171a03840e94015803a005400c910101fe578c03380310379006600a8045021609f400e8371001a19340a580e300261ef4073807102350056022810b04fa00741b886430c8e193411981b5009606f400a803f00310076030824b008a16c407180130f7a00040898115052603d400e404b8d52019c2cd80ae808b0b04021c2450f7900561118014807b40dc7f283112061))) (q (ReplayFast.packedGroup 4 0x3a4204864500c23b1c00a8003106a219c1208fa71ed20154b0182d5007a0224123401585d6008c7f280a30026060400282eb00463f9400081150322003c80f80e90812005200bc005002606041758191012a008c08680d7001e045412580e91fca407c20480a3002b08cc4608fa700be0b5404840058066004c0c080050f7a077403a8ffa80272d940a4864d05d6092c00980e9081200645b880170029006617581910002003c88d804303ba40f200ac2eb165200bc5ca40138c9a092c17580051ffa0ebc69f401180223544063824b000a00548bb80d300260644008819b03be02548bd81352b5a45ac0078034802b00446a88013077600442248b6a80270984008c00b002205e40b289048023002c065801100262fac09f801501b2546c1628dbf059d0056485893b02dd004e008809517d5004606380cb0c7e3e44485893b002600141258011012a047c0a8816d02ae1ccc367801511fe02643de40158d9e18fc0658f91120e4b3c06388c50fea1eb43d987df015a05548b582df001e02349b591688023004415340138242050408e40118c7e032c1d18f9080130b5c15582b300ee056a002c0a9006200140419036800b00540088005037e002484d4005802a004c0188011000a0c4c81b806d05b2006400d86930056003c012801d0466) (q (ReplayFast.packedGroup 3 0x574189820f040a01841748007004206cc020808f0051001600080030276001418d80d6800b000c000863f05c6000427e814702b2237c2e388f703520ba2001c2a7000a000c004c011000100163248005000204ec1258009003e060406b8def049a07f40308ec70026003c80f826f0a3a146c2899037057e01b406986a1004e01e407c8049022e28ec7b4823d0201004e04180db206d0026000813b022a035a002c1810c86032414e80050066000409d8008800b00040b1863b093602140a58060800703140874001802e2f841758003000200bc06080ce8007001469d4001800a092c009818105d60644000800f203e) (ReplayFast.packedGroup 1 0x48643019e000c000822f0015000e00182bd00020034008400380120dc40008003000a00240b98135018e001c16e815f05c1001e00081730c86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35918 : (runProg 6 (evenMask 217) (s35918,get4 s35918 0) p35918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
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
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h62 h63 h64 h70 h78 h80 h87 h90 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u62 (R u45 Z3108 45) 62) 63)
  have good : Claims4 f s35918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7364 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z905 u26 26),(R (R Z4425 u26 26) u90 90),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1516,Z5268,Z1516,Z1516⟩,⟨(R u43 Z2252 43),(R Z6649 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z166,Z3524,Z7463,Z166⟩,⟨Z1034,(R Z4684 u124 124),Z1034,Z1034⟩,⟨Z1669,(R (R Z5437 u26 26) u90 90),Z1669,Z1669⟩,⟨(R u113 Z2516 113),(R Z6855 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z348,Z3737,Z7630,Z348⟩,⟨Z1161,(R Z4873 u124 124),Z1161,Z1161⟩,⟨(R u45 Z1899 45),(R (R (R Z5590 u26 26) u90 90) u102 102),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2688 49),(R Z6977 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z565,(R (R Z3997 u26 26) u90 90),Z7774,Z565⟩,⟨Z1383,Z5014,Z1383,Z1383⟩,⟨Z2084,(R Z5727 u102 102),Z2084,Z2084⟩,⟨Z2875,(R (R Z7175 u16 16) u80 80),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3335,(R (R Z7383 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z960,(R (R Z4449 u26 26) u90 90),Z960,Z960⟩,⟨Z1575,(R Z5304 u124 124),Z1575,Z1575⟩,⟨(R u109 Z2315 109),Z6743,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z186,Z3598,Z7496,Z186⟩,⟨(R Z1089 u87 87),Z4775,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1754,(R Z5478 u124 124),Z1754,Z1754⟩,⟨(R u113 Z2549 113),(R Z6889 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z376,Z3799,(R Z7659 u64 64),Z376⟩,⟨Z1208,Z4925,Z1208,Z1208⟩,⟨Z1965,(R (R Z5610 u26 26) u90 90),Z1965,Z1965⟩,⟨(R u62 Z2751 62),(R Z7027 u70 70),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z613 u80 80),Z4076,Z7808,(R Z613 u80 80)⟩,⟨Z1408,(R Z5048 u124 124),Z1408,Z1408⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5771 u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2916 u61 61),(R (R Z7303 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3395,Z7401,(R u65 Z63 65)⟩,⟨Z996,Z4496,Z996,Z996⟩,⟨(R u63 Z1591 63),(R (R Z5346 u26 26) u90 90),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u109 Z2356 109),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3641,(R Z7566 u64 64),(R u65 Z237 65)⟩,⟨Z1106,(R Z4805 u102 102),Z1106,Z1106⟩,⟨(R u107 Z1827 107),(R (R (R Z5516 u26 26) u87 87) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3832,Z7682,(R u65 Z434 65)⟩,⟨Z1238,Z4955,Z1238,Z1238⟩,⟨Z2044,(R (R Z5632 u26 26) u90 90),Z2044,Z2044⟩,⟨(R u63 Z2804 63),Z7068,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u109 Z664 109),Z4236,Z7834,(R u109 Z664 109)⟩,⟨(R Z1435 u26 26),Z5216,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2213 43),(R (R Z5825 u102 102) u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7322 u16 16) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3467,Z7424,(R u65 Z118 65)⟩,⟨Z1018,Z4576,Z1018,Z1018⟩,⟨Z1636,(R Z5391 u102 102),Z1636,Z1636⟩,⟨(R Z2484 u80 80),Z6819,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z308,Z3683,(R Z7596 u64 64),Z308⟩,⟨Z1139,(R (R Z4833 u26 26) u90 90),Z1139,Z1139⟩,⟨Z1870,(R Z5544 u87 87),Z1870,Z1870⟩,⟨Z2651,(R Z6954 u70 70),Z2651,Z2651⟩⟩,⟨⟨Z512,Z3876,Z7743,Z512⟩,⟨Z1270,(R (R Z4981 u26 26) u90 90),Z1270,Z1270⟩,⟨Z2061,Z5676,Z2061,Z2061⟩,⟨Z2850,Z7112,Z2850,Z2850⟩⟩,⟨⟨Z767,(R (R (R Z4369 u26 26) u87 87) u90 90),Z767,Z767⟩,⟨Z1472,(R (R (R Z5239 u26 26) u90 90) u102 102),Z1472,Z1472⟩,⟨(R u107 Z2234 107),(R (R Z6245 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3073 u64 64),(R (R Z7340 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3310,(R (R Z7370 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z921,(R (R Z4430 u26 26) u90 90),Z921,Z921⟩,⟨(R u62 Z1523 62),(R Z5274 u124 124),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u107 Z2273 107),(R Z6712 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z174,Z3553,Z7471,Z174⟩,⟨Z1038,Z4734,Z1038,Z1038⟩,⟨(R Z1676 u80 80),Z5443,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2521 113),(R Z6873 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3760,Z7639,(R Z352 u87 87)⟩,⟨Z1165,(R (R Z4880 u102 102) u124 124),Z1165,Z1165⟩,⟨(R u109 Z1936 109),(R (R Z5594 u26 26) u90 90),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2713 113),(R (R Z6981 u64 64) u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4004,Z7785,(R Z587 u16 16)⟩,⟨Z1389,(R Z5021 u102 102),Z1389,Z1389⟩,⟨Z2094,Z5739,Z2094,Z2094⟩,⟨Z2879,Z7232,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,(R (R (R Z7387 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨(R Z983 u87 87),(R (R Z4454 u26 26) u90 90),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u63 Z1579 63),(R (R (R Z5327 u26 26) u87 87) u90 90),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 Z2323 109),(R (R Z6766 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z190,Z3614,Z7522,Z190⟩,⟨(R Z1094 u87 87),(R Z4781 u124 124),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1772,Z5490,Z1772,Z1772⟩,⟨(R u113 Z2553 113),(R Z6898 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z385,Z3816,(R Z7666 u64 64),Z385⟩,⟨Z1212,(R Z4929 u102 102),Z1212,Z1212⟩,⟨Z2006,(R (R (R Z5614 u26 26) u90 90) u124 124),Z2006,Z2006⟩,⟨(R Z2782 u126 126),(R Z7032 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z618,Z4104,Z7815,Z618⟩,⟨Z1412,Z5196,Z1412,Z1412⟩,⟨Z2177,(R Z5791 u102 102),Z2177,Z2177⟩,⟨(R u113 Z2934 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3417,Z7411,(R u65 Z70 65)⟩,⟨Z1000,Z4520,Z1000,Z1000⟩,⟨Z1604,Z5352,Z1604,Z1604⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6785,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z257,Z3652,Z7570,Z257⟩,⟨Z1110,(R (R (R Z4813 u26 26) u87 87) u90 90),Z1110,Z1110⟩,⟨Z1843,(R Z5522 u87 87),Z1843,Z1843⟩,⟨(R u113 Z2614 113),(R Z6933 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,Z3858,(R Z7686 u64 64),Z455⟩,⟨Z1242,(R Z4963 u124 124),Z1242,Z1242⟩,⟨Z2049,(R (R Z5638 u26 26) u90 90),Z2049,Z2049⟩,⟨(R Z2834 u127 127),Z7079,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z4262 u26 26) u90 90),(R Z7842 u64 64),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1447,(R Z5223 u87 87),Z1447,Z1447⟩,⟨(R u43 Z2218 43),Z5839,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R (R Z7327 u16 16) u80 80),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3493,Z7430,(R u65 Z128 65)⟩,⟨Z1022,Z4600,Z1022,Z1022⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5405 u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),Z6823,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z318,Z3696,Z7608,Z318⟩,⟨(R Z1145 u70 70),Z4844,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1877,(R (R Z5560 u87 87) u102 102),Z1877,Z1877⟩,⟨Z2666,(R Z6962 u70 70),Z2666,Z2666⟩⟩,⟨⟨(R u43 Z530 43),Z3880,(R Z7753 u64 64),(R u43 Z530 43)⟩,⟨Z1292,(R (R Z4985 u26 26) u90 90),Z1292,Z1292⟩,⟨Z2065,(R Z5690 u124 124),Z2065,Z2065⟩,⟨Z2859,(R Z7136 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R Z775 u80 80),(R Z4380 u87 87),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1489 u61 61),(R (R Z5243 u26 26) u90 90),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u107 Z2240 107),(R (R Z6277 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3078 u64 64),(R (R Z7347 u16 16) u80 80),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3314 u126 126) u127 127),(R (R Z7374 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z932,(R (R Z4436 u26 26) u90 90),Z932,Z932⟩,⟨Z1547,Z5281,Z1547,Z1547⟩,⟨(R u45 Z2299 45),(R Z6719 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z178,Z3572,Z7480,Z178⟩,⟨Z1042,Z4744,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5451 u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2525 49),Z6878,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z357,Z3764,Z7650,Z357⟩,⟨Z1173,Z4890,Z1173,Z1173⟩,⟨Z1949,(R (R (R Z5600 u26 26) u90 90) u102 102),Z1949,Z1949⟩,⟨(R u113 Z2720 113),(R Z7005 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4032,(R Z7790 u64 64),(R Z591 u16 16)⟩,⟨Z1393,(R Z5031 u102 102),Z1393,Z1393⟩,⟨(R Z2099 u102 102),(R Z5753 u102 102),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2883,(R (R Z7294 u16 16) u80 80),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3372,(R (R (R Z7391 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨(R Z988 u87 87),(R (R (R Z4459 u26 26) u90 90) u124 124),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1583,(R (R Z5332 u87 87) u102 102),Z1583,Z1583⟩,⟨(R u109 Z2328 109),(R (R Z6770 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z194,Z3618,(R Z7530 u64 64),Z194⟩,⟨Z1098,Z4790,Z1098,Z1098⟩,⟨(R Z1780 u102 102),(R Z5503 u124 124),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2557 113),(R (R (R Z6919 u16 16) u70 70) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3823,(R Z7672 u64 64),(R (R Z400 u70 70) u80 80)⟩,⟨Z1217,Z4933,Z1217,Z1217⟩,⟨(R Z2020 u47 47),(R (R Z5620 u26 26) u90 90),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z7053 u16 16) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4202 u26 26) u90 90),(R Z7822 u64 64),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1421,Z5203,Z1421,Z1421⟩,⟨Z2201,Z5802,Z2201,Z2201⟩,⟨(R u62 Z2952 62),(R (R Z7313 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3436,Z7415,(R u1 Z89 1)⟩,⟨Z1004,Z4540,Z1004,Z1004⟩,⟨(R Z1621 u127 127),(R Z5370 u124 124),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6792 u64 64),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨(R Z269 u14 14),Z3658,(R Z7577 u64 64),(R Z269 u14 14)⟩,⟨Z1114,(R (R Z4823 u87 87) u124 124),Z1114,Z1114⟩,⟨Z1853,(R Z5527 u87 87),Z1853,Z1853⟩,⟨Z2636,(R Z6938 u70 70),Z2636,Z2636⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3862,Z7692,(R (R Z484 u14 14) u26 26)⟩,⟨Z1246,(R (R Z4971 u87 87) u102 102),Z1246,Z1246⟩,⟨Z2053,(R (R (R Z5644 u26 26) u90 90) u124 124),Z2053,Z2053⟩,⟨(R (R Z2838 u87 87) u127 127),Z7092,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4296,(R Z7847 u64 64),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5227 u87 87) u102 102),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z5847 u124 124),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u43 Z3015 43),(R (R Z7332 u16 16) u80 80),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨Z148,Z3500,Z7444,Z148⟩,⟨Z1026,(R Z4624 u102 102),Z1026,Z1026⟩,⟨Z1653,(R Z5424 u87 87),Z1653,Z1653⟩,⟨(R u113 Z2508 113),Z6840,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z328,Z3712,Z7618,Z328⟩,⟨Z1150,(R Z4856 u124 124),Z1150,Z1150⟩,⟨Z1885,(R (R Z5569 u87 87) u124 124),Z1885,Z1885⟩,⟨(R Z2675 u124 124),(R Z6967 u70 70),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u107 Z547 107),Z3884,Z7761,(R u107 Z547 107)⟩,⟨(R Z1304 u90 90),(R Z4994 u102 102),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2069,(R Z5699 u124 124),Z2069,Z2069⟩,⟨(R Z2866 u64 64),Z7158,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4400 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1500,Z5252,Z1500,Z1500⟩,⟨(R u43 Z2244 43),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u62 Z3176 62),(R (R Z7354 u16 16) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3322,(R (R Z7378 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z941,(R (R Z4442 u26 26) u90 90),Z941,Z941⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5295 u124 124),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2310 45),(R (R Z6730 u64 64) u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z182,Z3585,(R Z7485 u64 64),Z182⟩,⟨Z1065,Z4769,Z1065,Z1065⟩,⟨Z1731,Z5460,Z1731,Z1731⟩,⟨(R u49 Z2529 49),(R Z6883 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z365,Z3773,Z7654,Z365⟩,⟨Z1204,Z4921,Z1204,Z1204⟩,⟨Z1959,(R (R Z5604 u26 26) u90 90),Z1959,Z1959⟩,⟨(R u62 Z2742 62),(R Z7022 u70 70),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z606,Z4064,(R Z7795 u64 64),Z606⟩,⟨Z1401,Z5042,Z1401,Z1401⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5761 u102 102),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2888,(R (R Z7299 u16 16) u80 80),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3380,(R (R Z7395 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z992,Z4475,Z992,Z992⟩,⟨(R u63 Z1587 63),(R (R Z5342 u26 26) u90 90),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6774 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u1 Z213 1),Z3633,(R Z7551 u64 64),(R u1 Z213 1)⟩,⟨Z1102,(R Z4799 u87 87),Z1102,Z1102⟩,⟨Z1807,(R (R (R Z5512 u26 26) u87 87) u90 90),Z1807,Z1807⟩,⟨(R u49 Z2578 49),(R (R (R Z6924 u16 16) u70 70) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3828,Z7676,(R Z404 u80 80)⟩,⟨Z1221,Z4945,Z1221,Z1221⟩,⟨Z2029,(R (R (R Z5626 u26 26) u90 90) u102 102),Z2029,Z2029⟩,⟨(R u63 Z2795 63),(R (R Z7064 u16 16) u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u109 Z657 109),Z4208,(R Z7829 u64 64),(R u109 Z657 109)⟩,⟨Z1431,Z5211,Z1431,Z1431⟩,⟨Z2205,(R Z5818 u102 102),Z2205,Z2205⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7318 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3462,Z7420,(R u1 Z104 1)⟩,⟨Z1008,Z4562,Z1008,Z1008⟩,⟨Z1625,(R Z5379 u124 124),Z1625,Z1625⟩,⟨Z2475,Z6802,Z2475,Z2475⟩⟩,⟨⟨(R Z273 u14 14),Z3675,Z7588,(R Z273 u14 14)⟩,⟨Z1125,(R (R Z4829 u26 26) u90 90),Z1125,Z1125⟩,⟨Z1862,(R Z5535 u87 87),Z1862,Z1862⟩,⟨Z2646,(R Z6943 u70 70),Z2646,Z2646⟩⟩,⟨⟨(R u78 Z498 78),Z3868,(R Z7711 u64 64),(R u78 Z498 78)⟩,⟨(R Z1250 u87 87),(R Z4975 u87 87),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2057,Z5657,Z2057,Z2057⟩,⟨Z2843,Z7104,Z2843,Z2843⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z4320 u26 26) u90 90),(R Z7852 u64 64),(R (R Z748 u16 16) u47 47)⟩,⟨Z1467,(R (R Z5235 u26 26) u90 90),Z1467,Z1467⟩,⟨(R u107 Z2229 107),Z5972,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3045 107),(R (R Z7336 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z160,Z3506,(R Z7452 u64 64),Z160⟩,⟨Z1030,(R (R Z4640 u102 102) u124 124),Z1030,Z1030⟩,⟨Z1660,(R (R Z5433 u26 26) u90 90),Z1660,Z1660⟩,⟨(R u113 Z2512 113),Z6846,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z335,Z3721,Z7624,Z335⟩,⟨Z1155,(R Z4865 u124 124),Z1155,Z1155⟩,⟨Z1889,(R (R Z5581 u87 87) u124 124),Z1889,Z1889⟩,⟨(R Z2679 u124 124),(R Z6972 u70 70),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u107 Z556 107),Z3976,(R Z7767 u64 64),(R u107 Z556 107)⟩,⟨Z1361,(R Z5004 u102 102),Z1361,Z1361⟩,⟨Z2080,(R Z5714 u124 124),Z2080,Z2080⟩,⟨Z2871,Z7164,Z2871,Z2871⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4421 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1507,(R Z5260 u102 102),Z1507,Z1507⟩,⟨(R u43 Z2248 43),Z6622,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7359 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7366 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z906,(R (R Z4426 u26 26) u90 90),Z906,Z906⟩,⟨Z1517,(R Z5269 u102 102),Z1517,Z1517⟩,⟨(R u107 Z2269 107),(R Z6685 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z167,Z3540,Z7464,Z167⟩,⟨Z1035,Z4696,Z1035,Z1035⟩,⟨(R Z1672 u80 80),(R (R Z5438 u26 26) u90 90),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2517 113),Z6858,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3756,(R Z7631 u64 64),(R Z349 u87 87)⟩,⟨Z1162,(R Z4876 u102 102),Z1162,Z1162⟩,⟨(R u45 Z1904 45),(R (R Z5591 u26 26) u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2694 49),(R Z6978 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z573,(R (R Z3998 u26 26) u90 90),Z7780,Z573⟩,⟨Z1385,Z5015,Z1385,Z1385⟩,⟨Z2085,(R Z5728 u102 102),Z2085,Z2085⟩,⟨Z2876,(R (R Z7176 u16 16) u80 80),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3337,(R (R Z7384 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z962,(R (R Z4450 u26 26) u90 90),Z962,Z962⟩,⟨(R u63 Z1576 63),(R Z5307 u124 124),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 Z2316 109),Z6745,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z187,Z3601,Z7502,Z187⟩,⟨(R Z1090 u87 87),(R Z4776 u102 102),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1755,(R Z5481 u102 102),Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R Z6895 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3800,Z7663,(R Z377 u16 16)⟩,⟨Z1209,Z4926,Z1209,Z1209⟩,⟨Z1967,(R (R Z5611 u26 26) u90 90),Z1967,Z1967⟩,⟨(R u62 Z2754 62),(R Z7028 u70 70),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z614 u80 80),Z4084,(R Z7811 u64 64),(R Z614 u80 80)⟩,⟨Z1409,(R Z5051 u124 124),Z1409,Z1409⟩,⟨Z2155,Z5774,Z2155,Z2155⟩,⟨(R u113 Z2921 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3399,Z7406,(R u65 Z64 65)⟩,⟨Z997,Z4498,Z997,Z997⟩,⟨(R u63 Z1592 63),(R (R Z5347 u26 26) u90 90),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6779,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3642,Z7567,(R u65 Z239 65)⟩,⟨Z1107,Z4806,Z1107,Z1107⟩,⟨(R u107 Z1828 107),(R (R (R Z5517 u26 26) u87 87) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3835,Z7683,(R u65 Z437 65)⟩,⟨Z1239,Z4957,Z1239,Z1239⟩,⟨Z2046,(R (R Z5633 u26 26) u90 90),Z2046,Z2046⟩,⟨(R u63 Z2807 63),Z7076,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u78 Z703 78),Z4240,(R Z7836 u64 64),(R u78 Z703 78)⟩,⟨(R Z1437 u26 26),Z5218,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2214 43),(R Z5828 u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z7323 u16 16) u80 80),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3488,Z7425,(R u65 Z125 65)⟩,⟨Z1019,(R Z4580 u124 124),Z1019,Z1019⟩,⟨(R Z1646 u16 16),(R Z5392 u102 102),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2485 u80 80),Z6820,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z309,Z3684,Z7600,Z309⟩,⟨(R Z1142 u70 70),(R (R Z4834 u26 26) u90 90),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1874,(R Z5545 u87 87),Z1874,Z1874⟩,⟨Z2652,(R Z6955 u70 70),Z2652,Z2652⟩⟩,⟨⟨(R u43 Z519 43),Z3877,Z7744,(R u43 Z519 43)⟩,⟨Z1273,(R (R Z4982 u26 26) u90 90),Z1273,Z1273⟩,⟨Z2062,(R Z5677 u124 124),Z2062,Z2062⟩,⟨Z2852,Z7114,Z2852,Z2852⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4370 u26 26) u87 87) u90 90),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1474,(R (R Z5240 u26 26) u90 90),Z1474,Z1474⟩,⟨(R u107 Z2237 107),(R (R Z6246 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3074 u64 64),(R (R Z7341 u16 16) u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7371 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z922,(R (R Z4431 u26 26) u90 90),Z922,Z922⟩,⟨(R u62 Z1528 62),(R Z5277 u102 102),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u107 Z2275 107),(R Z6713 u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z175,Z3555,Z7475,Z175⟩,⟨Z1039,(R Z4737 u87 87),Z1039,Z1039⟩,⟨(R Z1677 u80 80),Z5445,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨Z2522,Z6874,Z2522,Z2522⟩⟩,⟨⟨Z353,Z3761,Z7641,Z353⟩,⟨Z1166,Z4884,Z1166,Z1166⟩,⟨(R Z1939 u102 102),(R (R (R Z5595 u26 26) u90 90) u124 124),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2714 113),(R Z6996 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4012,(R Z7786 u64 64),(R Z588 u16 16)⟩,⟨Z1390,Z5023,Z1390,Z1390⟩,⟨Z2095,(R Z5740 u124 124),Z2095,Z2095⟩,⟨Z2880,(R Z7237 u64 64),Z2880,Z2880⟩⟩⟩,⟨⟨⟨Z35,Z3353,(R (R Z7388 u16 16) u80 80),Z35⟩,⟨(R Z984 u87 87),(R (R Z4456 u26 26) u90 90),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1580,(R Z5328 u87 87),Z1580,Z1580⟩,⟨(R u109 Z2324 109),(R (R Z6767 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z191,Z3615,Z7523,Z191⟩,⟨Z1095,(R Z4785 u87 87),Z1095,Z1095⟩,⟨Z1773,(R Z5491 u124 124),Z1773,Z1773⟩,⟨(R u113 Z2554 113),(R (R (R Z6901 u16 16) u70 70) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z386,Z3817,Z7667,Z386⟩,⟨Z1213,Z4930,Z1213,Z1213⟩,⟨Z2015,(R (R (R Z5617 u26 26) u90 90) u102 102),Z2015,Z2015⟩,⟨(R Z2783 u102 102),(R (R Z7033 u64 64) u70 70),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u45 Z631 45),Z4108,(R Z7816 u64 64),(R u45 Z631 45)⟩,⟨Z1413,Z5198,Z1413,Z1413⟩,⟨Z2178,(R Z5792 u102 102),Z2178,Z2178⟩,⟨(R u113 Z2937 113),(R (R Z7308 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3432,Z7412,(R u65 Z71 65)⟩,⟨Z1001,(R Z4524 u102 102),Z1001,Z1001⟩,⟨Z1610,Z5356,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6788,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z260,Z3653,Z7573,Z260⟩,⟨Z1111,(R Z4814 u87 87),Z1111,Z1111⟩,⟨Z1847,(R (R Z5524 u87 87) u102 102),Z1847,Z1847⟩,⟨(R u113 Z2616 113),(R Z6934 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z459,Z3859,(R Z7687 u64 64),Z459⟩,⟨Z1243,(R (R (R Z4966 u26 26) u87 87) u90 90),Z1243,Z1243⟩,⟨Z2050,(R (R Z5639 u26 26) u90 90),Z2050,Z2050⟩,⟨(R (R Z2835 u87 87) u127 127),Z7082,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z4264 u26 26) u90 90),Z7843,(R (R u78 Z720 78) u80 80)⟩,⟨Z1456,(R Z5224 u87 87),Z1456,Z1456⟩,⟨(R u43 Z2222 43),(R Z5840 u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3007 43),(R (R Z7328 u16 16) u80 80),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,Z7432,(R u65 Z130 65)⟩,⟨Z1023,Z4604,Z1023,Z1023⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5409 u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z6824,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z320,Z3707,Z7610,Z320⟩,⟨(R Z1146 u70 70),Z4845,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1879,(R (R Z5561 u87 87) u102 102),Z1879,Z1879⟩,⟨Z2667,(R Z6963 u70 70),Z2667,Z2667⟩⟩,⟨⟨(R u43 Z531 43),Z3881,(R Z7758 u64 64),(R u43 Z531 43)⟩,⟨Z1293,(R (R Z4986 u26 26) u90 90),Z1293,Z1293⟩,⟨Z2066,Z5693,Z2066,Z2066⟩,⟨(R Z2861 u64 64),Z7154,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z776,(R Z4384 u87 87),Z776,Z776⟩,⟨(R Z1490 u61 61),(R (R (R Z5244 u26 26) u90 90) u124 124),(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u107 Z2241 107),(R (R Z6278 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3150 109),(R (R Z7349 u16 16) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3315 u124 124) u127 127),(R (R Z7375 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z933 u90 90),(R (R (R Z4437 u26 26) u90 90) u102 102),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u78 Z1548 78),(R Z5282 u124 124),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2301 45),(R Z6724 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z179,Z3575,(R Z7482 u64 64),Z179⟩,⟨Z1044,Z4746,Z1044,Z1044⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5455,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),Z6879,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z359,Z3765,(R Z7651 u64 64),Z359⟩,⟨Z1201,Z4894,Z1201,Z1201⟩,⟨Z1950,(R (R Z5601 u26 26) u90 90),Z1950,Z1950⟩,⟨(R u113 Z2725 113),(R (R Z7008 u64 64) u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z593,Z4036,Z7791,Z593⟩,⟨Z1394,(R Z5032 u102 102),Z1394,Z1394⟩,⟨(R Z2101 u102 102),Z5754,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2884,(R (R Z7295 u16 16) u80 80),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3373,(R (R Z7392 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z989,(R (R (R Z4460 u26 26) u90 90) u124 124),Z989,Z989⟩,⟨Z1584,(R (R Z5337 u87 87) u124 124),Z1584,Z1584⟩,⟨Z2329,(R (R Z6771 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R u1 Z195 1),Z3619,Z7541,(R u1 Z195 1)⟩,⟨Z1099,(R Z4791 u102 102),Z1099,Z1099⟩,⟨(R Z1782 u102 102),(R (R (R Z5509 u26 26) u87 87) u90 90),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2558 113),(R (R (R Z6920 u16 16) u70 70) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3825,Z7673,(R (R Z401 u70 70) u80 80)⟩,⟨Z1218,(R Z4934 u124 124),Z1218,Z1218⟩,⟨(R Z2021 u47 47),(R (R Z5621 u26 26) u90 90),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2787,(R (R Z7056 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4203 u26 26) u90 90),Z7823,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1422,Z5204,Z1422,Z1422⟩,⟨Z2202,Z5803,Z2202,Z2202⟩,⟨(R u62 Z2958 62),(R (R Z7314 u16 16) u80 80),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3437,Z7417,(R u1 Z91 1)⟩,⟨Z1005,Z4554,Z1005,Z1005⟩,⟨(R (R Z1622 u87 87) u127 127),Z5373,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6794,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z270,Z3660,Z7579,Z270⟩,⟨Z1115,(R (R Z4826 u26 26) u90 90),Z1115,Z1115⟩,⟨Z1856,(R (R Z5529 u87 87) u124 124),Z1856,Z1856⟩,⟨Z2639,(R Z6940 u70 70),Z2639,Z2639⟩⟩,⟨⟨(R u78 Z486 78),Z3863,Z7693,(R u78 Z486 78)⟩,⟨Z1247,(R Z4972 u87 87),Z1247,Z1247⟩,⟨Z2054,(R (R (R Z5647 u26 26) u90 90) u124 124),Z2054,Z2054⟩,⟨(R (R Z2839 u87 87) u127 127),Z7101,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z724,(R Z4314 u87 87),(R Z7848 u64 64),Z724⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5229 u87 87),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2226 107),(R Z5854 u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R (R Z7333 u16 16) u80 80),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩⟩,⟨⟨⟨Z152,Z3501,Z7448,Z152⟩,⟨Z1027,(R Z4628 u102 102),Z1027,Z1027⟩,⟨Z1655,(R (R Z5428 u87 87) u124 124),Z1655,Z1655⟩,⟨(R u113 Z2509 113),Z6843,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z330,Z3713,Z7619,Z330⟩,⟨Z1151,Z4859,Z1151,Z1151⟩,⟨Z1886,(R Z5573 u87 87),Z1886,Z1886⟩,⟨(R Z2676 u124 124),(R Z6968 u70 70),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u107 Z548 107),Z3885,(R Z7762 u64 64),(R u107 Z548 107)⟩,⟨(R Z1305 u90 90),Z4996,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2073,(R Z5709 u102 102),Z2073,Z2073⟩,⟨Z2868,Z7159,Z2868,Z2868⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4406 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1501,Z5253,Z1501,Z1501⟩,⟨(R u43 Z2245 43),Z6296,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u62 Z3177 62),(R (R Z7356 u16 16) u80 80),(R u62 Z3177 62),(R u62 Z3177 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3323,(R (R Z7379 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z954,(R (R Z4444 u26 26) u90 90),Z954,Z954⟩,⟨Z1572,Z5298,Z1572,Z1572⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R Z6732 u16 16) u80 80),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩⟩,⟨⟨Z183,Z3589,(R Z7488 u64 64),Z183⟩,⟨Z1067,(R Z4770 u87 87),Z1067,Z1067⟩,⟨Z1742,(R Z5461 u124 124),Z1742,Z1742⟩,⟨(R u49 Z2530 49),(R (R (R Z6885 u16 16) u70 70) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z366,Z3793,Z7655,Z366⟩,⟨Z1205,Z4922,Z1205,Z1205⟩,⟨Z1961,(R (R (R Z5605 u26 26) u90 90) u124 124),Z1961,Z1961⟩,⟨(R u62 Z2748 62),(R Z7023 u70 70),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z607,(R Z4068 u87 87),(R Z7796 u64 64),Z607⟩,⟨Z1403,Z5043,Z1403,Z1403⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5763 u102 102),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2891,(R (R Z7300 u16 16) u80 80),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3388,(R (R (R Z7396 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨Z993,Z4476,Z993,Z993⟩,⟨(R u63 Z1588 63),(R (R Z5343 u26 26) u90 90),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u45 Z2334 45),(R (R Z6775 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3635,Z7557,(R u65 Z231 65)⟩,⟨Z1103,(R (R Z4800 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u107 Z1815 107),(R (R (R (R Z5513 u26 26) u87 87) u90 90) u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3829,(R Z7677 u64 64),(R (R Z405 u70 70) u80 80)⟩,⟨Z1222,(R Z4949 u124 124),Z1222,Z1222⟩,⟨Z2032,(R (R (R Z5627 u26 26) u90 90) u102 102),Z2032,Z2032⟩,⟨(R u63 Z2796 63),(R (R Z7065 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u109 Z659 109),Z4220,Z7830,(R u109 Z659 109)⟩,⟨Z1432,Z5213,Z1432,Z1432⟩,⟨Z2206,(R Z5819 u102 102),Z2206,Z2206⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z7319 u16 16) u64 64) u80 80),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3463,Z7421,(R u65 Z115 65)⟩,⟨Z1009,Z4564,Z1009,Z1009⟩,⟨Z1626,(R Z5382 u102 102),Z1626,Z1626⟩,⟨Z2478,(R Z6805 u64 64),Z2478,Z2478⟩⟩,⟨⟨Z300,Z3677,Z7589,Z300⟩,⟨Z1128,(R (R (R Z4830 u26 26) u90 90) u102 102),Z1128,Z1128⟩,⟨Z1863,(R Z5536 u87 87),Z1863,Z1863⟩,⟨Z2647,(R Z6944 u70 70),Z2647,Z2647⟩⟩,⟨⟨Z500,Z3873,Z7723,Z500⟩,⟨(R Z1251 u87 87),(R (R Z4976 u87 87) u124 124),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2058,Z5663,Z2058,Z2058⟩,⟨Z2844,Z7107,Z2844,Z2844⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4340 u102 102),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1468,(R (R Z5236 u26 26) u90 90),Z1468,Z1468⟩,⟨(R u107 Z2230 107),Z5976,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7337 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z161,Z3517,Z7456,Z161⟩,⟨Z1031,Z4658,Z1031,Z1031⟩,⟨Z1662,(R (R Z5434 u26 26) u90 90),Z1662,Z1662⟩,⟨(R u113 Z2513 113),(R Z6847 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z341,Z3722,(R Z7626 u64 64),Z341⟩,⟨Z1157,(R Z4868 u102 102),Z1157,Z1157⟩,⟨Z1890,(R (R Z5587 u26 26) u90 90),Z1890,Z1890⟩,⟨(R Z2680 u124 124),(R Z6973 u70 70),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u107 Z557 107),Z3984,(R Z7768 u64 64),(R u107 Z557 107)⟩,⟨Z1362,(R Z5009 u124 124),Z1362,Z1362⟩,⟨Z2081,Z5718,Z2081,Z2081⟩,⟨Z2872,Z7167,Z2872,Z2872⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4422 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1513,Z5263,Z1513,Z1513⟩,⟨(R u43 Z2249 43),Z6624,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7360 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R Z7368 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z907 u26 26),(R (R Z4428 u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1519,Z5270,Z1519,Z1519⟩,⟨(R u107 Z2270 107),Z6694,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z172,Z3545,Z7468,Z172⟩,⟨Z1036,(R Z4700 u124 124),Z1036,Z1036⟩,⟨(R Z1674 u80 80),(R (R Z5439 u26 26) u90 90),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2518 113),Z6861,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3758,(R Z7632 u64 64),(R Z350 u87 87)⟩,⟨Z1163,(R Z4878 u102 102),Z1163,Z1163⟩,⟨(R u109 Z1930 109),(R (R Z5592 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2708 113),(R Z6979 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z579,(R (R Z3999 u26 26) u90 90),(R Z7781 u64 64),Z579⟩,⟨Z1387,Z5017,Z1387,Z1387⟩,⟨Z2092,(R (R Z5729 u102 102) u124 124),Z2092,Z2092⟩,⟨Z2877,(R (R Z7182 u16 16) u80 80),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3339,(R (R Z7385 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z970,(R (R Z4451 u26 26) u90 90),Z970,Z970⟩,⟨Z1577,(R (R Z5314 u26 26) u90 90),Z1577,Z1577⟩,⟨(R u109 Z2317 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z188,Z3602,Z7507,Z188⟩,⟨(R Z1091 u87 87),Z4779,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1756,(R Z5484 u102 102),Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R Z6896 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3810,Z7664,(R Z378 u16 16)⟩,⟨Z1210,Z4927,Z1210,Z1210⟩,⟨Z1969,(R (R Z5612 u26 26) u90 90),Z1969,Z1969⟩,⟨Z2757,(R (R Z7030 u64 64) u70 70),Z2757,Z2757⟩⟩,⟨⟨(R Z616 u80 80),(R Z4092 u102 102),Z7813,(R Z616 u80 80)⟩,⟨Z1410,(R Z5194 u87 87),Z1410,Z1410⟩,⟨Z2175,(R Z5776 u124 124),Z2175,Z2175⟩,⟨(R u113 Z2924 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3412,Z7407,(R u65 Z65 65)⟩,⟨Z998,Z4500,Z998,Z998⟩,⟨Z1599,(R (R Z5348 u26 26) u90 90),Z1599,Z1599⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6781,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R Z244 u70 70),Z3649,Z7568,(R Z244 u70 70)⟩,⟨Z1108,Z4809,Z1108,Z1108⟩,⟨Z1833,(R (R (R (R Z5518 u26 26) u87 87) u90 90) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2604 113),(R (R (R Z6930 u16 16) u70 70) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3842,(R Z7684 u64 64),(R u65 Z440 65)⟩,⟨Z1240,(R Z4958 u102 102),Z1240,Z1240⟩,⟨Z2047,(R (R Z5634 u26 26) u90 90),Z2047,Z2047⟩,⟨Z2810,Z7077,Z2810,Z2810⟩⟩,⟨⟨(R u78 Z716 78),(R Z4244 u124 124),(R Z7839 u64 64),(R u78 Z716 78)⟩,⟨Z1444,(R Z5219 u124 124),Z1444,Z1444⟩,⟨(R u43 Z2216 43),(R (R Z5829 u102 102) u124 124),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2999,(R (R Z7324 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3489,Z7426,(R u65 Z126 65)⟩,⟨Z1020,(R Z4592 u102 102),Z1020,Z1020⟩,⟨(R Z1647 u64 64),(R Z5393 u102 102),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R Z2486 u80 80),Z6821,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z310,Z3686,Z7601,Z310⟩,⟨Z1143,(R (R (R Z4835 u26 26) u90 90) u124 124),Z1143,Z1143⟩,⟨Z1875,(R (R Z5548 u87 87) u124 124),Z1875,Z1875⟩,⟨Z2660,(R Z6959 u70 70),Z2660,Z2660⟩⟩,⟨⟨(R u43 Z522 43),Z3878,Z7746,(R u43 Z522 43)⟩,⟨(R Z1278 u26 26),(R (R (R Z4983 u26 26) u90 90) u102 102),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2063,(R (R Z5684 u102 102) u124 124),Z2063,Z2063⟩,⟨Z2853,Z7125,Z2853,Z2853⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4371 u26 26) u87 87) u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1477,(R (R Z5241 u26 26) u90 90),Z1477,Z1477⟩,⟨(R u107 Z2238 107),(R (R Z6261 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3075 u64 64),(R (R (R Z7342 u16 16) u64 64) u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7372 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z930 u90 90),(R (R Z4432 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u62 Z1534 62),Z5279,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u107 Z2277 107),(R (R (R Z6715 u16 16) u70 70) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z176,Z3557,Z7476,Z176⟩,⟨Z1040,(R (R Z4738 u26 26) u90 90),Z1040,Z1040⟩,⟨Z1678,Z5447,Z1678,Z1678⟩,⟨(R u49 Z2523 49),Z6875,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z354,Z3762,Z7647,Z354⟩,⟨Z1167,Z4885,Z1167,Z1167⟩,⟨Z1944,(R (R Z5598 u26 26) u90 90),Z1944,Z1944⟩,⟨(R u113 Z2718 113),(R Z6997 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z589,Z4016,Z7787,Z589⟩,⟨Z1391,Z5025,Z1391,Z1391⟩,⟨(R Z2096 u102 102),(R Z5744 u124 124),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2881,Z7283,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,(R (R Z7389 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z985 u87 87),(R (R (R Z4457 u26 26) u90 90) u124 124),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u63 Z1581 63),(R Z5329 u87 87),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u109 Z2326 109),(R (R Z6768 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z192,Z3616,Z7526,Z192⟩,⟨Z1096,(R (R Z4786 u26 26) u90 90),Z1096,Z1096⟩,⟨(R Z1778 u102 102),Z5495,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2555 113),(R (R (R Z6917 u16 16) u70 70) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z389,Z3818,Z7668,Z389⟩,⟨Z1215,Z4931,Z1215,Z1215⟩,⟨(R Z2017 u47 47),(R (R Z5618 u26 26) u90 90),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R Z7035 u64 64) u70 70),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4112 u124 124),(R Z7817 u64 64),(R u45 Z633 45)⟩,⟨Z1419,Z5199,Z1419,Z1419⟩,⟨Z2196,(R (R Z5793 u102 102) u124 124),Z2196,Z2196⟩,⟨Z2946,(R (R Z7310 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3433,Z7413,(R Z87 u70 70)⟩,⟨Z1002,Z4532,Z1002,Z1002⟩,⟨(R Z1619 u87 87),(R Z5360 u124 124),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2435,Z6789,Z2435,Z2435⟩⟩,⟨⟨Z263,Z3654,Z7574,Z263⟩,⟨Z1112,(R Z4816 u87 87),Z1112,Z1112⟩,⟨Z1849,(R Z5525 u87 87),Z1849,Z1849⟩,⟨(R u113 Z2617 113),(R Z6936 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z474,Z3860,Z7688,Z474⟩,⟨Z1244,(R Z4967 u87 87),Z1244,Z1244⟩,⟨Z2051,(R (R (R Z5640 u26 26) u90 90) u124 124),Z2051,Z2051⟩,⟨(R Z2836 u87 87),Z7086,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4275,Z7844,(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R Z1460 u90 90),(R Z5225 u87 87),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2223 43),Z5843,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3009 43),(R (R Z7330 u16 16) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨Z139,Z3496,(R Z7433 u64 64),Z139⟩,⟨Z1024,Z4608,Z1024,Z1024⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R (R Z5418 u26 26) u87 87) u90 90),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R Z6828 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z321,Z3708,(R Z7611 u64 64),Z321⟩,⟨(R Z1147 u70 70),(R Z4846 u124 124),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1882,(R (R (R Z5563 u87 87) u102 102) u124 124),Z1882,Z1882⟩,⟨Z2670,(R Z6965 u70 70),Z2670,Z2670⟩⟩,⟨⟨(R u107 Z542 107),Z3882,Z7759,(R u107 Z542 107)⟩,⟨(R Z1301 u90 90),(R (R Z4987 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2067,Z5694,Z2067,Z2067⟩,⟨(R Z2864 u64 64),Z7156,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4388 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1494,Z5247,Z1494,Z1494⟩,⟨Z2242,(R (R Z6286 u16 16) u80 80),Z2242,Z2242⟩,⟨(R u109 Z3151 109),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3316 u124 124) u126 126),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u65 Z23 65)⟩,⟨(R Z934 u90 90),(R (R (R Z4438 u26 26) u90 90) u102 102),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u78 Z1553 78),(R Z5287 u102 102),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2306 45),(R Z6726 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z180,Z3578,Z7483,Z180⟩,⟨Z1045,Z4747,Z1045,Z1045⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5456 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2527 49),(R Z6880 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z360,Z3767,Z7652,Z360⟩,⟨Z1202,(R Z4895 u124 124),Z1202,Z1202⟩,⟨Z1955,(R (R Z5602 u26 26) u90 90),Z1955,Z1955⟩,⟨(R u113 Z2726 113),(R Z7018 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z594,(R Z4038 u124 124),Z7792,Z594⟩,⟨Z1395,(R (R Z5033 u102 102) u124 124),Z1395,Z1395⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5755,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2885,(R (R Z7297 u16 16) u80 80),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3375,(R (R Z7393 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z990,Z4472,Z990,Z990⟩,⟨(R u63 Z1585 63),(R (R Z5340 u26 26) u90 90),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u45 Z2330 45),(R (R Z6772 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3620,Z7544,(R u1 Z200 1)⟩,⟨Z1100,Z4792,Z1100,Z1100⟩,⟨(R u43 Z1789 43),(R (R (R Z5510 u26 26) u87 87) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2574,(R (R (R Z6922 u16 16) u70 70) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R Z402 u70 70),Z3826,Z7674,(R Z402 u70 70)⟩,⟨Z1219,(R Z4938 u87 87),Z1219,Z1219⟩,⟨(R Z2022 u47 47),(R (R (R Z5622 u26 26) u90 90) u124 124),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2790,(R (R Z7060 u16 16) u80 80),Z2790,Z2790⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4204 u26 26) u90 90),(R Z7826 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1423,(R Z5205 u124 124),Z1423,Z1423⟩,⟨Z2203,(R Z5804 u124 124),Z2203,Z2203⟩,⟨(R u62 Z2963 62),(R (R Z7315 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3439,Z7418,(R u1 Z100 1)⟩,⟨Z1006,Z4556,Z1006,Z1006⟩,⟨(R (R Z1623 u87 87) u127 127),Z5375,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6796,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R Z271 u14 14),Z3671,Z7584,(R Z271 u14 14)⟩,⟨Z1122,(R (R Z4827 u26 26) u90 90),Z1122,Z1122⟩,⟨Z1858,(R Z5532 u87 87),Z1858,Z1858⟩,⟨Z2642,(R Z6941 u70 70),Z2642,Z2642⟩⟩,⟨⟨(R u78 Z492 78),Z3864,Z7701,(R u78 Z492 78)⟩,⟨(R Z1248 u87 87),(R Z4973 u87 87),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2055,Z5653,Z2055,Z2055⟩,⟨Z2840,Z7102,Z2840,Z2840⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4316 u87 87),(R Z7850 u64 64),(R (R Z746 u16 16) u47 47)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5230 u87 87),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2227 107),(R Z5857 u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R Z7334 u16 16) u80 80),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩⟩,⟨⟨⟨Z158,Z3503,Z7449,Z158⟩,⟨Z1028,(R Z4632 u102 102),Z1028,Z1028⟩,⟨Z1656,(R (R Z5431 u26 26) u90 90),Z1656,Z1656⟩,⟨(R u113 Z2510 113),Z6844,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z331,Z3716,Z7620,Z331⟩,⟨Z1152,(R Z4860 u102 102),Z1152,Z1152⟩,⟨Z1887,(R (R Z5574 u87 87) u124 124),Z1887,Z1887⟩,⟨Z2677,(R Z6969 u70 70),Z2677,Z2677⟩⟩,⟨⟨(R u107 Z551 107),Z3886,Z7764,(R u107 Z551 107)⟩,⟨Z1306,Z4997,Z1306,Z1306⟩,⟨Z2074,Z5710,Z2074,Z2074⟩,⟨Z2869,Z7160,Z2869,Z2869⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4408 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1503,(R Z5255 u124 124),Z1503,Z1503⟩,⟨(R u43 Z2246 43),Z6304,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7357 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3325,(R (R Z7381 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z958,(R (R Z4446 u26 26) u90 90),Z958,Z958⟩,⟨Z1573,Z5299,Z1573,Z1573⟩,⟨(R u109 Z2313 109),Z6736,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z184,Z3591,Z7489,Z184⟩,⟨Z1076,(R (R Z4771 u26 26) u90 90),Z1076,Z1076⟩,⟨Z1748,(R Z5473 u102 102),Z1748,Z1748⟩,⟨(R u49 Z2531 49),(R Z6886 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z369,Z3794,Z7656,Z369⟩,⟨Z1206,(R Z4923 u87 87),Z1206,Z1206⟩,⟨Z1962,(R (R Z5608 u26 26) u90 90),Z1962,Z1962⟩,⟨(R u62 Z2749 62),(R Z7024 u70 70),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z611,(R (R Z4070 u26 26) u90 90),Z7799,Z611⟩,⟨Z1404,(R Z5044 u124 124),Z1404,Z1404⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5764 u102 102),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2893,(R (R Z7301 u16 16) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3392,(R (R (R Z7397 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨Z994,(R Z4484 u102 102),Z994,Z994⟩,⟨Z1589,(R (R (R Z5344 u26 26) u90 90) u102 102),Z1589,Z1589⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6776 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u65 Z232 65),Z3637,(R Z7560 u64 64),(R u65 Z232 65)⟩,⟨Z1104,Z4801,Z1104,Z1104⟩,⟨(R u107 Z1818 107),(R (R (R Z5514 u26 26) u87 87) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2587 49),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z406,Z3830,Z7678,Z406⟩,⟨Z1223,(R Z4952 u87 87),Z1223,Z1223⟩,⟨Z2035,(R (R (R Z5628 u26 26) u90 90) u102 102),Z2035,Z2035⟩,⟨Z2797,(R (R Z7066 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R u109 Z660 109),(R Z4224 u102 102),(R Z7831 u64 64),(R u109 Z660 109)⟩,⟨Z1433,(R Z5214 u102 102),Z1433,Z1433⟩,⟨(R u43 Z2210 43),(R (R Z5820 u102 102) u124 124),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z7320 u16 16) u80 80),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3464,(R Z7422 u64 64),(R u65 Z116 65)⟩,⟨Z1016,Z4568,Z1016,Z1016⟩,⟨Z1627,Z5384,Z1627,Z1627⟩,⟨Z2482,Z6806,Z2482,Z2482⟩⟩,⟨⟨Z302,Z3680,Z7592,Z302⟩,⟨Z1132,(R (R Z4831 u26 26) u90 90),Z1132,Z1132⟩,⟨Z1864,(R (R Z5539 u87 87) u124 124),Z1864,Z1864⟩,⟨Z2648,(R (R Z6945 u64 64) u70 70),Z2648,Z2648⟩⟩,⟨⟨(R u78 Z503 78),Z3874,Z7733,(R u78 Z503 78)⟩,⟨(R Z1252 u87 87),(R (R Z4979 u26 26) u90 90),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2059,Z5665,Z2059,Z2059⟩,⟨Z2846,Z7108,Z2846,Z2846⟩⟩,⟨⟨(R Z750 u47 47),Z4342,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1469,(R (R Z5237 u26 26) u90 90),Z1469,Z1469⟩,⟨(R u107 Z2232 107),Z5984,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3061,(R (R Z7338 u16 16) u80 80),Z3061,Z3061⟩⟩⟩,⟨⟨⟨Z164,Z3519,Z7457,Z164⟩,⟨Z1032,Z4676,Z1032,Z1032⟩,⟨Z1664,(R (R (R Z5435 u26 26) u90 90) u102 102),Z1664,Z1664⟩,⟨(R u113 Z2514 113),Z6849,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z344,Z3733,Z7627,Z344⟩,⟨Z1159,Z4871,Z1159,Z1159⟩,⟨(R u45 Z1892 45),(R (R Z5588 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,(R Z6974 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u107 Z558 107),Z3992,Z7771,(R u107 Z558 107)⟩,⟨Z1365,Z5012,Z1365,Z1365⟩,⟨Z2082,(R Z5722 u124 124),Z2082,Z2082⟩,⟨Z2873,(R Z7169 u64 64),Z2873,Z2873⟩⟩,⟨⟨Z883,(R (R Z4423 u26 26) u90 90),Z883,Z883⟩,⟨Z1514,Z5264,Z1514,Z1514⟩,⟨(R u43 Z2250 43),Z6637,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R u62 Z3184 62) u64 64),(R (R (R Z7361 u16 16) u64 64) u80 80),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u1 Z11 1)⟩,⟨(R Z908 u26 26),(R (R Z4429 u26 26) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1521,Z5271,Z1521,Z1521⟩,⟨(R u107 Z2272 107),(R Z6700 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z173,Z3546,Z7470,Z173⟩,⟨Z1037,(R Z4712 u124 124),Z1037,Z1037⟩,⟨(R Z1675 u80 80),(R (R (R Z5440 u26 26) u90 90) u124 124),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2519 113),Z6865,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3759,Z7637,(R Z351 u87 87)⟩,⟨Z1164,(R Z4879 u102 102),Z1164,Z1164⟩,⟨(R u109 Z1931 109),(R (R Z5593 u26 26) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),(R Z6980 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4000 u26 26) u90 90),Z7783,(R Z586 u16 16)⟩,⟨Z1388,(R Z5018 u124 124),Z1388,Z1388⟩,⟨Z2093,(R Z5735 u124 124),Z2093,Z2093⟩,⟨Z2878,(R (R Z7184 u16 16) u80 80),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R (R Z7386 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z982,(R (R Z4452 u26 26) u90 90),Z982,Z982⟩,⟨Z1578,(R Z5324 u124 124),Z1578,Z1578⟩,⟨(R u109 Z2321 109),(R (R Z6765 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z189,Z3613,(R Z7511 u64 64),Z189⟩,⟨Z1093,Z4780,Z1093,Z1093⟩,⟨Z1771,(R (R Z5485 u102 102) u124 124),Z1771,Z1771⟩,⟨(R u113 Z2552 113),(R Z6897 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3811,Z7665,(R Z379 u16 16)⟩,⟨Z1211,Z4928,Z1211,Z1211⟩,⟨Z1996,(R (R Z5613 u26 26) u90 90),Z1996,Z1996⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7031 u70 70),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R Z617 u80 80),Z4100,(R Z7814 u64 64),(R Z617 u80 80)⟩,⟨Z1411,(R (R Z5195 u26 26) u90 90),Z1411,Z1411⟩,⟨Z2176,Z5779,Z2176,Z2176⟩,⟨(R u113 Z2928 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3415,(R Z7410 u64 64),(R u65 Z69 65)⟩,⟨Z999,(R Z4504 u124 124),Z999,Z999⟩,⟨Z1601,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1601,Z1601⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6784,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z251,Z3651,Z7569,Z251⟩,⟨Z1109,(R Z4810 u124 124),Z1109,Z1109⟩,⟨Z1837,(R Z5521 u87 87),Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3854,Z7685,(R u65 Z446 65)⟩,⟨Z1241,Z4960,Z1241,Z1241⟩,⟨Z2048,(R (R (R Z5635 u26 26) u90 90) u124 124),Z2048,Z2048⟩,⟨Z2816,Z7078,Z2816,Z2816⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z4260 u87 87),(R Z7841 u64 64),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1445,(R (R (R Z5222 u26 26) u87 87) u90 90),Z1445,Z1445⟩,⟨(R u43 Z2217 43),(R (R Z5832 u102 102) u124 124),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u43 Z3002 43),(R (R Z7325 u16 16) u80 80),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3491,Z7429,(R u65 Z127 65)⟩,⟨Z1021,Z4596,Z1021,Z1021⟩,⟨(R (R Z1648 u16 16) u64 64),Z5403,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2495 49),Z6822,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z315,Z3688,Z7607,Z315⟩,⟨(R Z1144 u70 70),Z4838,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1876,(R (R Z5556 u87 87) u124 124),Z1876,Z1876⟩,⟨Z2664,(R Z6961 u70 70),Z2664,Z2664⟩⟩,⟨⟨(R u43 Z525 43),Z3879,Z7749,(R u43 Z525 43)⟩,⟨(R Z1279 u26 26),(R (R Z4984 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2064,Z5689,Z2064,Z2064⟩,⟨Z2856,Z7134,Z2856,Z2856⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4372 u26 26) u87 87) u90 90),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1483,(R (R Z5242 u26 26) u90 90),Z1483,Z1483⟩,⟨(R u107 Z2239 107),(R (R Z6266 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3077 u64 64),(R (R Z7345 u16 16) u80 80),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7373 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z931 u90 90),(R (R Z4434 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5280,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R Z2294 u124 124),(R Z6717 u70 70),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z177,Z3561,Z7479,Z177⟩,⟨Z1041,(R Z4743 u102 102),Z1041,Z1041⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5448,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6877 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z356,Z3763,Z7648,Z356⟩,⟨Z1168,(R Z4886 u124 124),Z1168,Z1168⟩,⟨Z1946,(R (R Z5599 u26 26) u90 90),Z1946,Z1946⟩,⟨(R u113 Z2719 113),(R Z7004 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4020 u102 102),Z7789,(R Z590 u16 16)⟩,⟨Z1392,(R Z5026 u124 124),Z1392,Z1392⟩,⟨(R Z2098 u102 102),(R Z5747 u124 124),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2882,(R (R Z7293 u16 16) u80 80),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3359,(R (R Z7390 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z986,(R (R (R Z4458 u26 26) u90 90) u124 124),Z986,Z986⟩,⟨(R u63 Z1582 63),(R Z5330 u87 87),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 Z2327 109),(R (R Z6769 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z193,Z3617,Z7529,Z193⟩,⟨Z1097,Z4789,Z1097,Z1097⟩,⟨(R Z1779 u102 102),(R Z5496 u124 124),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2556 113),(R (R (R Z6918 u16 16) u70 70) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z398,Z3820,Z7669,Z398⟩,⟨Z1216,Z4932,Z1216,Z1216⟩,⟨(R Z2018 u47 47),(R (R Z5619 u26 26) u90 90),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7036 u64 64) u70 70),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4201 u26 26) u90 90),Z7819,(R u45 Z634 45)⟩,⟨Z1420,Z5202,Z1420,Z1420⟩,⟨Z2197,(R Z5799 u124 124),Z2197,Z2197⟩,⟨(R u62 Z2947 62),(R (R Z7312 u16 16) u80 80),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩⟩,⟨⟨⟨Z88,Z3434,Z7414,Z88⟩,⟨Z1003,Z4536,Z1003,Z1003⟩,⟨(R (R Z1620 u87 87) u127 127),Z5367,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6790,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),Z3656,Z7576,(R Z268 u14 14)⟩,⟨Z1113,(R Z4822 u87 87),Z1113,Z1113⟩,⟨Z1850,(R Z5526 u87 87),Z1850,Z1850⟩,⟨Z2628,(R Z6937 u70 70),Z2628,Z2628⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3861,Z7689,(R (R Z480 u14 14) u26 26)⟩,⟨Z1245,(R Z4968 u87 87),Z1245,Z1245⟩,⟨Z2052,(R (R Z5643 u26 26) u90 90),Z2052,Z2052⟩,⟨(R (R Z2837 u87 87) u127 127),Z7090,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4280,(R Z7845 u64 64),(R u78 (R Z722 u70 70) 78)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5226 u87 87),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2224 43),(R Z5844 u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩⟩,⟨⟨⟨Z141,Z3498,Z7440,Z141⟩,⟨Z1025,(R Z4612 u124 124),Z1025,Z1025⟩,⟨Z1652,(R Z5419 u87 87),Z1652,Z1652⟩,⟨(R u113 Z2507 113),Z6839,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z323,Z3710,(R Z7617 u64 64),Z323⟩,⟨Z1149,Z4854,Z1149,Z1149⟩,⟨Z1884,(R Z5566 u87 87),Z1884,Z1884⟩,⟨Z2673,(R Z6966 u70 70),Z2673,Z2673⟩⟩,⟨⟨(R u107 Z545 107),Z3883,Z7760,(R u107 Z545 107)⟩,⟨(R Z1302 u90 90),(R (R (R Z4988 u26 26) u90 90) u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2068,Z5698,Z2068,Z2068⟩,⟨(R Z2865 u64 64),(R Z7157 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4396 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1496,Z5248,Z1496,Z1496⟩,⟨(R u43 Z2243 43),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3153 u126 126) u127 127),(R (R Z7353 u16 16) u80 80),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,(R (R Z7377 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z936,(R (R (R Z4440 u26 26) u90 90) u102 102),Z936,Z936⟩,⟨(R u78 Z1559 78),(R (R Z5289 u102 102) u124 124),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2308 45),(R Z6727 u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z181,Z3581,Z7484,Z181⟩,⟨Z1063,(R Z4748 u124 124),Z1063,Z1063⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5457,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6882 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z363,Z3769,Z7653,Z363⟩,⟨Z1203,(R Z4898 u124 124),Z1203,Z1203⟩,⟨Z1956,(R (R Z5603 u26 26) u90 90),Z1956,Z1956⟩,⟨Z2734,(R (R Z7021 u64 64) u70 70),Z2734,Z2734⟩⟩,⟨⟨Z605,(R Z4040 u124 124),(R Z7793 u64 64),Z605⟩,⟨Z1397,(R Z5039 u124 124),Z1397,Z1397⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5758 u124 124),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2886,(R (R Z7298 u16 16) u80 80),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3378,(R (R (R Z7394 u16 16) u64 64) u80 80),(R u1 Z41 1)⟩,⟨Z991,Z4473,Z991,Z991⟩,⟨Z1586,(R (R Z5341 u26 26) u90 90),Z1586,Z1586⟩,⟨(R u45 Z2331 45),(R (R Z6773 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3632,Z7548,(R u1 Z206 1)⟩,⟨Z1101,(R Z4796 u124 124),Z1101,Z1101⟩,⟨(R u43 Z1801 43),(R (R (R Z5511 u26 26) u87 87) u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2576 49),(R (R (R Z6923 u16 16) u70 70) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3827,Z7675,(R (R Z403 u70 70) u80 80)⟩,⟨Z1220,(R (R Z4939 u26 26) u90 90),Z1220,Z1220⟩,⟨Z2026,(R (R (R Z5625 u26 26) u90 90) u102 102),Z2026,Z2026⟩,⟨Z2793,(R (R Z7062 u16 16) u80 80),Z2793,Z2793⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4206,Z7827,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1430,(R (R Z5209 u26 26) u90 90),Z1430,Z1430⟩,⟨Z2204,Z5807,Z2204,Z2204⟩,⟨(R Z2970 u26 26),(R (R Z7316 u16 16) u80 80),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3460,Z7419,(R u1 Z101 1)⟩,⟨Z1007,(R Z4560 u102 102),Z1007,Z1007⟩,⟨(R (R Z1624 u87 87) u127 127),Z5376,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6801,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R Z272 u14 14),Z3672,(R Z7587 u64 64),(R Z272 u14 14)⟩,⟨Z1123,(R (R Z4828 u26 26) u90 90),Z1123,Z1123⟩,⟨Z1859,(R (R Z5534 u87 87) u102 102),Z1859,Z1859⟩,⟨Z2645,(R Z6942 u70 70),Z2645,Z2645⟩⟩,⟨⟨(R u78 Z496 78),Z3866,Z7708,(R u78 Z496 78)⟩,⟨(R Z1249 u87 87),(R Z4974 u87 87),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2056,Z5654,Z2056,Z2056⟩,⟨Z2841,Z7103,Z2841,Z2841⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z4318 u26 26) u90 90),(R Z7851 u64 64),(R (R Z747 u16 16) u47 47)⟩,⟨Z1466,(R (R Z5232 u87 87) u124 124),Z1466,Z1466⟩,⟨(R u107 Z2228 107),(R Z5863 u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3041 107),(R (R Z7335 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z159,Z3505,Z7451,Z159⟩,⟨Z1029,(R Z4636 u102 102),Z1029,Z1029⟩,⟨Z1658,(R (R Z5432 u26 26) u90 90),Z1658,Z1658⟩,⟨(R u113 Z2511 113),Z6845,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z333,Z3719,Z7623,Z333⟩,⟨Z1154,Z4861,Z1154,Z1154⟩,⟨Z1888,(R (R Z5578 u87 87) u124 124),Z1888,Z1888⟩,⟨(R Z2678 u124 124),(R (R Z6970 u64 64) u70 70),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u107 Z554 107),Z3926,(R Z7765 u64 64),(R u107 Z554 107)⟩,⟨Z1360,(R Z4999 u124 124),Z1360,Z1360⟩,⟨Z2075,Z5711,Z2075,Z2075⟩,⟨Z2870,Z7163,Z2870,Z2870⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4412 u87 87) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1506,Z5258,Z1506,Z1506⟩,⟨(R u43 Z2247 43),Z6356,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7358 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3328,(R (R (R Z7382 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨Z959,(R (R Z4448 u26 26) u90 90),Z959,Z959⟩,⟨Z1574,(R Z5300 u124 124),Z1574,Z1574⟩,⟨(R u109 Z2314 109),Z6742,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z185,Z3596,Z7492,Z185⟩,⟨Z1077,Z4774,Z1077,Z1077⟩,⟨Z1749,Z5477,Z1749,Z1749⟩,⟨(R u49 Z2532 49),(R Z6888 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z372,Z3795,Z7658,Z372⟩,⟨Z1207,(R (R Z4924 u26 26) u90 90),Z1207,Z1207⟩,⟨Z1964,(R (R (R Z5609 u26 26) u90 90) u102 102),Z1964,Z1964⟩,⟨Z2750,(R (R Z7026 u64 64) u70 70),Z2750,Z2750⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4072 u26 26) u90 90),Z7804,(R Z612 u80 80)⟩,⟨Z1407,Z5047,Z1407,Z1407⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5765 u102 102) u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2902 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3394,Z7399,(R u1 Z45 1)⟩,⟨Z995,Z4492,Z995,Z995⟩,⟨(R u63 Z1590 63),(R (R Z5345 u26 26) u90 90),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6777 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u65 Z233 65),Z3639,(R Z7563 u64 64),(R u65 Z233 65)⟩,⟨Z1105,Z4802,Z1105,Z1105⟩,⟨(R u107 Z1819 107),(R (R (R Z5515 u26 26) u87 87) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),(R (R (R Z6927 u16 16) u70 70) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3831,(R Z7681 u64 64),(R u1 Z414 1)⟩,⟨Z1224,(R (R Z4953 u26 26) u90 90),Z1224,Z1224⟩,⟨Z2043,(R (R (R (R Z5629 u26 26) u90 90) u102 102) u124 124),Z2043,Z2043⟩,⟨(R u63 Z2802 63),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u109 Z663 109),Z4232,(R Z7832 u64 64),(R u109 Z663 109)⟩,⟨(R Z1434 u26 26),Z5215,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2212 43),(R Z5823 u102 102),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7321 u16 16) u80 80),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3465,Z7423,(R u65 Z117 65)⟩,⟨Z1017,Z4572,Z1017,Z1017⟩,⟨Z1630,(R Z5387 u124 124),Z1630,Z1630⟩,⟨(R Z2483 u80 80),Z6809,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z305,Z3682,Z7593,Z305⟩,⟨Z1134,(R (R Z4832 u26 26) u90 90),Z1134,Z1134⟩,⟨Z1866,(R (R Z5543 u87 87) u102 102),Z1866,Z1866⟩,⟨Z2650,(R Z6947 u70 70),Z2650,Z2650⟩⟩,⟨⟨(R Z509 u90 90),Z3875,Z7736,(R Z509 u90 90)⟩,⟨Z1254,(R (R Z4980 u26 26) u90 90),Z1254,Z1254⟩,⟨Z2060,(R Z5669 u124 124),Z2060,Z2060⟩,⟨Z2847,Z7111,Z2847,Z2847⟩⟩,⟨⟨Z764,Z4356,Z764,Z764⟩,⟨Z1471,(R (R Z5238 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u107 Z2233 107),(R Z6094 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3067,(R (R Z7339 u16 16) u80 80),Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z165,Z3521,(R Z7460 u64 64),Z165⟩,⟨Z1033,Z4680,Z1033,Z1033⟩,⟨Z1666,(R (R Z5436 u26 26) u90 90),Z1666,Z1666⟩,⟨(R u113 Z2515 113),Z6851,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3735,Z7628,(R Z347 u87 87)⟩,⟨Z1160,Z4872,Z1160,Z1160⟩,⟨(R u45 Z1898 45),(R (R Z5589 u26 26) u90 90),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2682 49),(R Z6976 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z559,(R Z3996 u87 87),Z7772,Z559⟩,⟨Z1371,(R Z5013 u102 102),Z1371,Z1371⟩,⟨Z2083,(R Z5726 u102 102),Z2083,Z2083⟩,⟨Z2874,(R Z7172 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R Z904 u26 26),(R (R Z4424 u26 26) u90 90),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1515,(R Z5265 u124 124),Z1515,Z1515⟩,⟨(R u43 Z2251 43),Z6646,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7362 u16 16) u80 80),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35918 ok35918)
