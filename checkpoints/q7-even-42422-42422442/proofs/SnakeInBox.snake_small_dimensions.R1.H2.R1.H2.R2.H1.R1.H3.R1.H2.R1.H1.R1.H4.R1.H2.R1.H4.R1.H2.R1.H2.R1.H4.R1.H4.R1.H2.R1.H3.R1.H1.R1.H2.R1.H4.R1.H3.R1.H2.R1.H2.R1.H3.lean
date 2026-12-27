import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s28395 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837769597188259894) (lf 57349) (lf 57349)) (node (lf 6936768500368374268044) (lf 7084387493895012302902) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1495254455082844172) (lf 1153049057485979662) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 141303956283577)) (node (node (lf 13490135177) (lf 136352529055820) (lf 13490135177) (lf 13490135177)) (node (lf 846777896962130068) (lf 1116994970223018042) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 193520556818520) (lf 114361961283646) (lf 193520556818520) (lf 193520556818520)) (lf 3522841)) (node (node (lf 2080579607) (lf 8855301930079440338968) (lf 2080579607) (lf 2080579607)) (node (lf 94905178124558541550665754) (lf 136347495694420) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642313) (lf 936853187506716714) (lf 66528037642313) (lf 66528037642313)) (lf 3391829)) (node (node (lf 1315106069256880132) (lf 5637767198) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 9445602264933595545760) (lf 792721504743063564) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507192107217) (lf 1153051259730493502) (lf 132507192107217) (lf 132507192107217)) (lf 107212584501272))) (node (node (node (lf 1335435) (lf 100063880175670) (lf 1335435) (lf 1335435)) (node (lf 2886000655) (lf 7600959378354602573878) (lf 2886000655) (lf 2886000655)) (node (lf 131955422773448) (lf 855774099891798052) (lf 131955422773448) (lf 131955422773448)) (lf 1711436586065756268)) (node (node (lf 11610988677) (lf 13087244384) (lf 11610988677) (lf 11610988677)) (node (lf 135802505339063) (lf 105559559340096) (lf 135802505339063) (lf 135802505339063)) (node (lf 1892547) (lf 1099008062188847212) (lf 1892547) (lf 1892547)) (lf 3244331)) (node (node (lf 10330573011789929414664) (lf 83571205996568) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953559227) (lf 1152998479547695112) (lf 12953559227) (lf 12953559227)) (node (lf 1925227) (lf 1044949474571255856) (lf 1925227) (lf 1925227)) (lf 3490145)) (node (node (lf 11208532105) (lf 136347764326430) (lf 11208532105) (lf 11208532105)) (node (lf 125357748953282) (lf 1153024868095590412) (lf 125357748953282) (lf 125357748953282)) (node (lf 141303419117745) (lf 1153055660595642472) (lf 141303419117745) (lf 141303419117745)) (lf 1080971123154092056))) (node (node (node (lf 10000343173) (lf 1080971125435793466) (lf 10000343173) (lf 10000343173)) (node (lf 7583834161) (lf 100063880314934) (lf 7583834161) (lf 7583834161)) (node (lf 103367511432038938879508502) (lf 846770199171924010) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 141303889133760)) (node (node (lf 1006739465) (lf 819749700382408728) (lf 1006739465) (lf 1006739465)) (node (lf 66524816023577) (lf 927851479636213832) (lf 66524816023577) (lf 66524816023577)) (node (lf 6778560549) (lf 7010609514903689986084) (lf 6778560549) (lf 6778560549)) (lf 3326265)) (node (node (lf 7969822190145161576584) (lf 900819985864507422) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4362592287) (lf 140748226887688) (lf 4362592287) (lf 4362592287)) (node (lf 68726792429645) (lf 8707709980683172020280) (lf 68726792429645) (lf 68726792429645)) (lf 3162479)) (node (node (lf 1044936280432230564) (lf 102266124894266) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729259987013) (lf 855771899660582926) (lf 57729259987013) (lf 57729259987013)) (lf 68727597867109) (lf 113262784528414))) (node (node (node (lf 11208302727) (lf 105561438289955) (lf 11208302727) (lf 11208302727)) (node (lf 16308986035) (lf 900822185693216826) (lf 16308986035) (lf 16308986035)) (node (lf 8120901705) (lf 855781796473192498) (lf 8120901705) (lf 8120901705)) (lf 3244301)) (node (node (lf 97866602414227) (lf 819738701508034584) (lf 97866602414227) (lf 97866602414227)) (node (lf 16711688377) (lf 1117002667073142856) (lf 16711688377) (lf 16711688377)) (node (lf 7449927719) (lf 936845490656772134) (lf 7449927719) (lf 7449927719)) (lf 3211591)) (node (node (lf 10551960982613777399822) (lf 102262903357470) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702584) (lf 936853185225015304) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16175194343) (lf 1044949475376562236) (lf 16175194343) (lf 16175194343)) (lf 3375481)) (node (node (lf 8633913990596238000266) (lf 113261241024588) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7969930299079227113608) (lf 7010591488410552565774) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2023667) (lf 107214867365946)))) (node (node (node (node (lf 155659) (lf 100060658950198) (lf 155659) (lf 155659)) (node (lf 8707709976289488437388) (lf 837769591886659638) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920488879339945998) (lf 738678309751390228) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 9445854497302812360920)) (node (node (lf 2885787659) (lf 1080977173353726030) (lf 2885787659) (lf 2885787659)) (node (lf 1098981675520786580) (lf 102262903668794) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 193520556818520) (lf 114362363936836) (lf 193520556818520) (lf 193520556818520)) (lf 3473695)) (node (node (lf 3691241495) (lf 900803494800850968) (lf 3691241495) (lf 3691241495)) (node (lf 105016045559979) (lf 1117024657037197408) (lf 105016045559979) (lf 105016045559979)) (node (lf 136905372803303) (lf 1153051258388316202) (lf 136905372803303) (lf 136905372803303)) (lf 3539285)) (node (node (lf 1351813) (lf 8322121758) (lf 1351813) (lf 1351813)) (node (lf 565315) (lf 1071944681640542220) (lf 565315) (lf 565315)) (node (lf 141303419363537) (lf 1153051260133146692) (lf 141303419363537) (lf 141303419363537)) (lf 107213927677976))) (node (node (node (lf 1089541) (lf 900822190994817082) (lf 1089541) (lf 1089541)) (node (lf 7449436175) (lf 9150485880549023481910) (lf 7449436175) (lf 7449436175)) (node (lf 679955) (lf 1098968479770247204) (lf 679955) (lf 679955)) (lf 17249001711)) (node (node (lf 2080497671) (lf 94568200781848) (lf 2080497671) (lf 2080497671)) (node (lf 100617327796375) (lf 9150512907644345892928) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990851) (lf 140753864228980) (lf 1990851) (lf 1990851)) (lf 3522863)) (node (node (lf 10330573028832560971784) (lf 102266124582942) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548475) (lf 936830095480487944) (lf 1548475) (lf 1548475)) (node (lf 7449960491) (lf 140751448440880) (lf 7449960491) (lf 7449960491)) (lf 3195235)) (node (node (lf 15637815463) (lf 100067101474870) (lf 15637815463) (lf 15637815463)) (node (lf 125357547602052) (lf 1062963870664851468) (lf 125357547602052) (lf 125357547602052)) (lf 9445818463007429755056) (lf 13087637534))) (node (node (node (lf 13221601413) (lf 102265521143866) (lf 13221601413) (lf 13221601413)) (node (lf 16174817457) (lf 9150666024534118629430) (lf 16174817457) (lf 16174817457)) (node (lf 2023623) (lf 1071950180540858410) (lf 2023623) (lf 2023623)) (lf 3219847)) (node (node (lf 1225005487863463944) (lf 927836091439497240) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 12953526455) (lf 927851480844189768) (lf 12953526455) (lf 12953526455)) (node (lf 15638241445) (lf 936853187104063524) (lf 15638241445) (lf 15638241445)) (lf 3277117)) (node (node (lf 3959676955) (lf 100062001020958) (lf 3959676955) (lf 3959676955)) (node (lf 4228309023) (lf 7231871349203642138632) (lf 4228309023) (lf 4228309023)) (node (lf 132507057873069) (lf 1153029269094957112) (lf 132507057873069) (lf 132507057873069)) (lf 3482023)) (node (node (lf 1044936280432214152) (lf 900825490133680192) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12101532535098123534344) (lf 1062937482520002574) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 13724936103172250681444) (lf 13087014942))) (node (node (node (lf 13355835527) (lf 927851485340483656) (lf 13355835527) (lf 13355835527)) (node (lf 12416606357) (lf 900822188377571386) (lf 12416606357) (lf 12416606357)) (node (lf 14564270233) (lf 855785095008075832) (lf 14564270233) (lf 14564270233)) (lf 3457297)) (node (node (lf 1243006692703223812) (lf 7084387477402337886232) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16711688377) (lf 131948912214092) (lf 16711688377) (lf 16711688377)) (node (lf 15638257863) (lf 8707745999584586399782) (lf 15638257863) (lf 15638257863)) (lf 3424585)) (node (node (lf 12886220952) (lf 105558753935390) (lf 12886220952) (lf 12886220952)) (node (lf 106115691421857) (lf 1044949471886901256) (lf 106115691421857) (lf 106115691421857)) (node (lf 1080995317913796814) (lf 8707908141265799938108) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3506553)) (node (node (lf 97318390292621) (lf 113261241172046) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443753096) (lf 8707709957593427836942) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16577781943) (lf 107215270019136)))) (node (node (node (node (lf 1204357) (lf 100062001127478) (lf 1204357) (lf 1204357)) (node (lf 7449485355) (lf 837769594571014198) (lf 7449485355) (lf 7449485355)) (node (lf 131405666967695) (lf 1062937482922655764) (lf 131405666967695) (lf 131405666967695)) (lf 9445854497302006923448)) (node (node (lf 11476770955) (lf 13087014996) (lf 11476770955) (lf 11476770955)) (node (lf 34638441930791) (lf 900825483691229248) (lf 34638441930791) (lf 34638441930791)) (node (lf 106994141370981130044981282) (lf 127557308776552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195173)) (node (node (lf 12282159251) (lf 1080947480969445400) (lf 12282159251) (lf 12282159251)) (node (lf 104466222637234) (lf 17181179987) (lf 104466222637234) (lf 104466222637234)) (node (lf 16175145189) (lf 7010609521500759752752) (lf 16175145189) (lf 16175145189)) (lf 3359067)) (node (node (lf 1368103) (lf 131948912214046) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 1153011673955860492) (lf 1630403) (lf 1630403)) (node (lf 132507057856721) (lf 140753059315816) (lf 132507057856721) (lf 132507057856721)) (lf 837759151089598488))) (node (node (node (lf 4630585349) (lf 102259682205754) (lf 4630585349) (lf 4630585349)) (node (lf 7449600015) (lf 1080963973643862070) (lf 7449600015) (lf 7449600015)) (node (lf 12544308436063486623764) (lf 114360350670886) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17181884606)) (node (node (lf 2080497675) (lf 900803493189894168) (lf 2080497675) (lf 2080497675)) (node (lf 9076653869361651925158) (lf 1116998268757901376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7315726437) (lf 7010555471708161441828) (lf 7315726437) (lf 7315726437)) (lf 3309875)) (node (node (lf 101715631349911) (lf 113261241024542) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953559213) (lf 846764700003172360) (lf 12953559213) (lf 12953559213)) (node (lf 130857723322538) (lf 1153024870645727282) (lf 130857723322538) (lf 130857723322538)) (lf 3211625)) (node (node (lf 11879620745) (lf 1080963977670688822) (lf 11879620745) (lf 11879620745)) (node (lf 98531217785703672605851654) (lf 1153051256375050252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577896691) (lf 102259078152222))) (node (node (node (lf 1105927) (lf 105558217064483) (lf 1105927) (lf 1105927)) (node (lf 11289668611578869858322) (lf 864793388137316410) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1777753) (lf 855780696961564720) (lf 1777753) (lf 1777753)) (lf 3293443)) (node (node (lf 149536802717704) (lf 1116987275789402136) (lf 149536802717704) (lf 149536802717704)) (node (lf 12953526455) (lf 109957605916744) (lf 12953526455) (lf 12953526455)) (node (lf 16443547845) (lf 1153029267752779812) (lf 16443547845) (lf 16443547845)) (lf 3440961)) (node (node (lf 1319061) (lf 864793387331960862) (lf 1319061) (lf 1319061)) (node (lf 12819325111) (lf 1153018270757289992) (lf 12819325111) (lf 12819325111)) (node (lf 131957302050988) (lf 9003083065844430651448) (lf 131957302050988) (lf 131957302050988)) (lf 3424627)) (node (node (lf 10994736881380117200906) (lf 105564659777600) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912455614601) (lf 7010501416418004992014) (lf 114912455614601) (lf 114912455614601)) (lf 16712114405) (lf 136352529055774))) (node (node (node (lf 1677795333) (lf 109964249792584) (lf 1677795333) (lf 1677795333)) (node (lf 12013838485) (lf 1080966172667117626) (lf 12013838485) (lf 12013838485)) (node (lf 679963) (lf 140749837697080) (lf 679963) (lf 679963)) (lf 3178773)) (node (node (lf 10268876947) (lf 837753099212242968) (lf 10268876947) (lf 10268876947)) (node (lf 34638710399027) (lf 136347495694412) (lf 34638710399027) (lf 34638710399027)) (node (lf 16577781927) (lf 1153051258119880742) (lf 16577781927) (lf 16577781927)) (lf 3342667)) (node (node (lf 417827) (lf 105561438289950) (lf 417827) (lf 417827)) (node (lf 141300197744817) (lf 140751448113160) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129856913457) (lf 1153052359107919932) (lf 62129856913457) (lf 62129856913457)) (lf 3375485)) (node (node (lf 130303739125901) (lf 136350985551956) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214667) (lf 8707718964792682594318) (lf 5302214667) (lf 5302214667)) (lf 13872496543863466164312) (lf 11544060000)))) (node (node (node (node (lf 1204359) (lf 1116992771199516707) (lf 1204359) (lf 1204359)) (node (lf 4228259855) (lf 864791190456238134) (lf 4228259855) (lf 4228259855)) (node (lf 130855776862350) (lf 1062963871201722388) (lf 130855776862350) (lf 130855776862350)) (lf 8389615675)) (node (node (lf 5167489035) (lf 131952334995552) (lf 5167489035) (lf 5167489035)) (node (lf 93696104730988573316399126) (lf 9150485886046581620800) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1876163) (lf 17181573280) (lf 1876163) (lf 1876163)) (lf 3326245)) (node (node (lf 13745439023113) (lf 1116976278525345816) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723839311931) (lf 17181573203) (lf 68723839311931) (lf 68723839311931)) (node (lf 16712081641) (lf 9002866888664269963312) (lf 16712081641) (lf 16712081641)) (lf 3375457)) (node (node (lf 15503646887) (lf 136347495694366) (lf 15503646887) (lf 15503646887)) (node (lf 46734412128261) (lf 1153018271025725452) (lf 46734412128261) (lf 46734412128261)) (node (lf 132507057660081) (lf 140753461969006) (lf 132507057660081) (lf 132507057660081)) (lf 107212584878104))) (node (node (node (lf 2483200005) (lf 107214866645050) (lf 2483200005) (lf 2483200005)) (node (lf 1450033) (lf 8855364996966898057270) (lf 1450033) (lf 1450033)) (node (lf 679959) (lf 140748629737510) (lf 679959) (lf 679959)) (lf 17249018097)) (node (node (lf 113259295359110) (lf 83569326407704) (lf 113259295359110) (lf 113259295359110)) (node (lf 1515577) (lf 105561438552128) (lf 1515577) (lf 1515577)) (node (lf 7852630117) (lf 7010564478907416199204) (lf 7852630117) (lf 7852630117)) (lf 3506487)) (node (node (lf 6789122479188201341064) (lf 136350985551902) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362592315) (lf 1044923083607834632) (lf 4362592315) (lf 4362592315)) (node (lf 68726792478797) (lf 140751448457266) (lf 68726792478797) (lf 68726792478797)) (lf 3195245)) (node (node (lf 15637881009) (lf 900822191598796858) (lf 15637881009) (lf 15637881009)) (node (lf 15503843527) (lf 747685508603494414) (lf 15503843527) (lf 15503843527)) (lf 2007157) (lf 107215269134366))) (node (node (node (lf 2617368583) (lf 105564055797824) (lf 2617368583) (lf 2617368583)) (node (lf 12550856883) (lf 8855301948771138011194) (lf 12550856883) (lf 12550856883)) (node (lf 5973385241) (lf 1071953479075741744) (lf 5973385241) (lf 5973385241)) (lf 3514795)) (node (node (lf 82814444134824463330082835) (lf 7379517368183718068248) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16711622839) (lf 1080973869248675912) (lf 16711622839) (lf 16711622839)) (node (lf 7449944167) (lf 1153051257985663012) (lf 7449944167) (lf 7449944167)) (lf 3178821)) (node (node (lf 1220749) (lf 102260219002910) (lf 1220749) (lf 1220749)) (node (lf 35738356260913) (lf 936852085713371144) (lf 35738356260913) (lf 35738356260913)) (node (lf 7584211051) (lf 1153025970828460092) (lf 7584211051) (lf 7584211051)) (lf 3228021)) (node (node (lf 129205167022219) (lf 109962706190408) (lf 129205167022219) (lf 129205167022219)) (node (lf 128106595131529) (lf 7010555459613533536270) (lf 128106595131529) (lf 128106595131529)) (lf 8121147495) (lf 107214598930486))) (node (node (node (lf 110511187370119) (lf 10939433036) (lf 110511187370119) (lf 110511187370119)) (node (lf 16443187349) (lf 8855364999165921312826) (lf 16443187349) (lf 16443187349)) (node (lf 12765696389844098957338) (lf 1044938478381236284) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 3375385)) (node (node (lf 10268876933) (lf 837753101896597528) (lf 10268876933) (lf 10268876933)) (node (lf 67624059232307) (lf 113258019848270) (lf 67624059232307) (lf 67624059232307)) (node (lf 66528037642343) (lf 1153022671085568042) (lf 66528037642343) (lf 66528037642343)) (lf 3408207)) (node (node (lf 1466531) (lf 109957605818398) (lf 1466531) (lf 1466531)) (node (lf 141300197695649) (lf 720654015100207116) (lf 141300197695649) (lf 141300197695649)) (node (lf 1657386792662171696) (lf 1044949475510779966) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3473789)) (node (node (lf 103915728511117) (lf 11543740512) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551661581) (lf 1044949472289554446) (lf 59928551661581) (lf 59928551661581)) (lf 13872496543862660726840) (lf 131952938975299))))) (node (node (node (node (node (lf 90119) (lf 878304194132918326) (lf 90119) (lf 90119)) (node (lf 8707709976289488486564) (lf 7379535399074901999670) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 1153051256509267982) (lf 1695823) (lf 1695823)) (lf 136905641107641)) (node (node (lf 900803497552822404) (lf 13087244364) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1098981675520901284) (lf 102262903570490) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 193520556818520) (lf 1062953976402378814) (lf 193520556818520) (lf 193520556818520)) (lf 3359007)) (node (node (lf 3691192343) (lf 864774699660869656) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 8322285652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13282196226605860044900) (lf 8707718980185845383210) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3424597)) (node (node (lf 1315106069256880132) (lf 6443073566) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 9445602264933595480224) (lf 846764700271607820) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 132507192107185) (lf 1153052359242137662) (lf 132507192107185) (lf 132507192107185)) (lf 94568200822808))) (node (node (node (lf 1597579) (lf 107214598537270) (lf 1597579) (lf 1597579)) (node (lf 7449436199) (lf 900819986669961270) (lf 7449436199) (lf 7449436199)) (node (lf 16107839688) (lf 882795697656070180) (lf 16107839688) (lf 16107839688)) (lf 1711436586065756220)) (node (node (lf 94567463469188) (lf 1117024662070427760) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015642841255) (lf 1116998268757835840) (lf 105015642841255) (lf 105015642841255)) (node (lf 1990891) (lf 140753327358060) (lf 1990891) (lf 1990891)) (lf 3309867)) (node (node (lf 10330573028832560988180) (lf 1080947481775046680) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115557187757) (lf 720654014831771656) (lf 106115557187757) (lf 106115557187757)) (node (lf 7449976939) (lf 1062963873080770608) (lf 7449976939) (lf 7449976939)) (lf 3514795)) (node (node (lf 15637733541) (lf 837769597792239670) (lf 15637733541) (lf 15637733541)) (node (lf 109964384813188) (lf 8560145011103226118156) (lf 109964384813188) (lf 109964384813188)) (node (lf 9445818464107210014896) (lf 1153055660864077932) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 1116999920173121560))) (node (node (node (lf 11074084997) (lf 1116994970222805027) (lf 11074084997) (lf 11074084997)) (node (lf 12953460909) (lf 1080963973644025910) (lf 12953460909) (lf 12953460909)) (node (lf 1777863) (lf 855777398426681386) (lf 1777863) (lf 1777863)) (lf 3162371)) (node (node (lf 3288457229) (lf 837764098891923480) (lf 3288457229) (lf 3288457229)) (node (lf 1405158271937331224) (lf 109957605851208) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 15906709733) (lf 8707709969688055742500) (lf 15906709733) (lf 15906709733)) (lf 3359035)) (node (node (lf 7969822190145161560200) (lf 100060658843678) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228341815) (lf 7010501413119470108680) (lf 4228341815) (lf 4228341815)) (node (lf 13429788193594314408036) (lf 1153024871048380472) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3285391)) (node (node (lf 1044931881714614408) (lf 1080966176693944378) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729259970569) (lf 882793497424855054) (lf 57729259970569) (lf 57729259970569)) (lf 68727597867093) (lf 13086916638))) (node (node (node (lf 13355786375) (lf 105561438314560) (lf 13355786375) (lf 13355786375)) (node (lf 8929061901273685835922) (lf 900822186498523194) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973286937) (lf 114361155977266) (lf 5973286937) (lf 5973286937)) (lf 3293453)) (node (node (lf 1220629) (lf 8855256894083166552088) (lf 1220629) (lf 1220629)) (node (lf 1515673) (lf 113255335444556) (lf 1515673) (lf 1515673)) (node (lf 6912794663) (lf 936852087726637094) (lf 6912794663) (lf 6912794663)) (lf 3293511)) (node (node (lf 10551960982613777367054) (lf 900825483422728222) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047702576) (lf 1153025967338799112) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16175194319) (lf 1062963873886076988) (lf 16175194319) (lf 16175194319)) (lf 3408249)) (node (node (lf 1053944578863022218) (lf 11543412812) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560226109437932765320) (lf 936849887092736014) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577880247) (lf 105564659515427)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214598144054) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288686631) (lf 837769592691966006) (lf 3288686631) (lf 3288686631)) (node (lf 12322920488879339913230) (lf 792721505279934484) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 9445854497302812360888)) (node (node (lf 2885804043) (lf 1117005970372755534) (lf 2885804043) (lf 2885804043)) (node (lf 1499191) (lf 9150666026733141884986) (lf 1499191) (lf 1499191)) (node (lf 876647) (lf 1062957274937262148) (lf 876647) (lf 876647)) (lf 3490079)) (node (node (lf 10268893331) (lf 900803496679899160) (lf 10268893331) (lf 10268893331)) (node (lf 103916399648939) (lf 131949717749856) (lf 103916399648939) (lf 103916399648939)) (node (lf 16712016103) (lf 7010591507102250238000) (lf 16712016103) (lf 16712016103)) (lf 3359063)) (node (node (lf 1876133) (lf 113256140750878) (lf 1876133) (lf 1876133)) (node (lf 581699) (lf 140748226920460) (lf 581699) (lf 581699)) (node (lf 141303419363505) (lf 1153055658179723332) (lf 141303419363505) (lf 141303419363505)) (lf 819738698689306648))) (node (node (node (lf 872488965) (lf 900827140340645946) (lf 872488965) (lf 872488965)) (node (lf 4228177935) (lf 900819989354315830) (lf 4228177935) (lf 4228177935)) (node (lf 64327135043605) (lf 140748495519780) (lf 64327135043605) (lf 64327135043605)) (lf 17249001663)) (node (node (lf 253967) (lf 819738698689265688) (lf 253967) (lf 253967)) (node (lf 135801968418983) (lf 927847084676726848) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990819) (lf 6272640672762163413028) (lf 1990819) (lf 1990819)) (lf 3162419)) (node (node (lf 88520954929301) (lf 105564659515422) (lf 88520954929301) (lf 88520954929301)) (node (lf 12685107373) (lf 738678308946083848) (lf 12685107373) (lf 12685107373)) (node (lf 16040960235) (lf 1153051258790969392) (lf 16040960235) (lf 16040960235)) (lf 3228003)) (node (node (lf 12416508041) (lf 927841590339813430) (lf 12416508041) (lf 12416508041)) (node (lf 1630279) (lf 140751448145932) (lf 1630279) (lf 1630279)) (lf 1990771) (lf 100066497314846))) (node (node (node (lf 13221666949) (lf 107214866972730) (lf 13221666949) (lf 13221666949)) (node (lf 131954281685164) (lf 1080963974449463350) (lf 131954281685164) (lf 131954281685164)) (node (lf 1630359) (lf 140748898172970) (lf 1630359) (lf 1630359)) (lf 3227907)) (node (node (lf 149534520999944) (lf 94568201224216) (lf 149534520999944) (lf 149534520999944)) (node (lf 1515703) (lf 8855365006862502707272) (lf 1515703) (lf 1515703)) (node (lf 16443613413) (lf 8707718976887310499876) (lf 16443613413) (lf 16443613413)) (lf 3350935)) (node (node (lf 3959644179) (lf 1080963973643681822) (lf 3959644179) (lf 3959644179)) (node (lf 106115691405495) (lf 936839991085285384) (lf 106115691405495) (lf 106115691405495)) (node (lf 132507057823917) (lf 1062963873617641528) (lf 132507057823917) (lf 132507057823917)) (lf 3506545)) (node (node (lf 1400875) (lf 105564659613760) (lf 1400875) (lf 1400875)) (node (lf 12101532535098123517960) (lf 1071944681774759950) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 13724936101522781798484) (lf 131952334995486))) (node (node (node (lf 11208417415) (lf 927851487487967304) (lf 11208417415) (lf 11208417415)) (node (lf 16443187379) (lf 927843783054819386) (lf 16443187379) (lf 16443187379)) (node (lf 16711884953) (lf 114361558630456) (lf 16711884953) (lf 16711884953)) (lf 3490065)) (node (node (lf 1243039678052057092) (lf 7379535382582227583000) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 136902151184537) (lf 136347495596108) (lf 136902151184537) (lf 136902151184537)) (node (lf 15638257831) (lf 1153029267886997542) (lf 15638257831) (lf 15638257831)) (lf 3457353)) (node (node (lf 303139) (lf 105559559241758) (lf 303139) (lf 303139)) (node (lf 106115691389105) (lf 1062963870396416008) (lf 106115691389105) (lf 106115691389105)) (node (lf 1974385) (lf 1153049060572987452) (lf 1974385) (lf 1974385)) (lf 3539321)) (node (node (lf 130304007577771) (lf 1117005968829251662) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302231115) (lf 1153024868229808142) (lf 5302231115) (lf 5302231115)) (lf 2039929) (lf 11543347235)))) (node (node (node (node (lf 1335429) (lf 107214598307894) (lf 1335429) (lf 1335429)) (node (lf 4228259879) (lf 7379562420672666271798) (lf 4228259879) (lf 4228259879)) (node (lf 130855844044998) (lf 7231862348601457147924) (lf 130855844044998) (lf 130855844044998)) (lf 9445854496202495295672)) (node (node (lf 11476787339) (lf 131954482479188) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 7600959383852160712768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892581) (lf 129756332032108) (lf 1892581) (lf 1892581)) (lf 3227941)) (node (node (lf 12282159239) (lf 83571205832728) (lf 12282159239) (lf 12282159239)) (node (lf 104466222637226) (lf 17181179999) (lf 104466222637226) (lf 104466222637226)) (node (lf 16712016101) (lf 936852088397725744) (lf 16712016101) (lf 16712016101)) (lf 3391835)) (node (node (lf 6912663591) (lf 136347495596062) (lf 6912663591) (lf 6912663591)) (node (lf 1613893) (lf 7010510422517748121612) (lf 1613893) (lf 1613893)) (node (lf 132507057856689) (lf 1071986467645800556) (lf 132507057856689) (lf 132507057856689)) (lf 837753098071392280))) (node (node (node (lf 1409392645) (lf 107214866579514) (lf 1409392645) (lf 1409392645)) (node (lf 11142112670088564097038) (lf 1116992771199696950) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 729159) (lf 1062940782262845478) (lf 729159) (lf 729159)) (lf 17181819070)) (node (node (lf 5301854223) (lf 83567984230424) (lf 5301854223) (lf 5301854223)) (node (lf 9076653869361651925142) (lf 105561438453824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852597349) (lf 936845490522554404) (lf 7852597349) (lf 7852597349)) (lf 3326259)) (node (node (lf 101715631349897) (lf 11543412766) (lf 101715631349897) (lf 101715631349897)) (node (lf 1548461) (lf 855771899257929736) (lf 1548461) (lf 1548461)) (node (lf 1941613) (lf 936853188043587634) (lf 1941613) (lf 1941613)) (lf 3309929)) (node (node (lf 15637815461) (lf 1116992774689718326) (lf 15637815461) (lf 15637815461)) (node (lf 13893181639) (lf 1153055654421626892) (lf 13893181639) (lf 13893181639)) (lf 16443662515) (lf 107214866432030))) (node (node (node (lf 1006706695) (lf 107215269232704) (lf 1006706695) (lf 1006706695)) (node (lf 11289920815357227327522) (lf 7600923351756606799930) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6510288981) (lf 882802294725836848) (lf 6510288981) (lf 6510288981)) (lf 3318163)) (node (node (lf 149536802701320) (lf 94568201551896) (lf 149536802701320) (lf 149536802701320)) (node (lf 106115288719513) (lf 1080973869248577608) (lf 106115288719513) (lf 106115288719513)) (node (lf 16443547813) (lf 1062963872275464228) (lf 16443547813) (lf 16443547813)) (lf 3506497)) (node (node (lf 1319053) (lf 900822184887795742) (lf 1319053) (lf 1319053)) (node (lf 105565935583414) (lf 936846588155150344) (lf 105565935583414) (lf 105565935583414)) (node (lf 130307833233580) (lf 1153055657374416952) (lf 130307833233580) (lf 130307833233580)) (lf 3506547)) (node (node (lf 102815948431499) (lf 1080969475228827712) (lf 102815948431499) (lf 102815948431499)) (node (lf 119311039013061) (lf 936838891976294414) (lf 119311039013061) (lf 119311039013061)) (lf 136355885498596) (lf 13087244318))) (node (node (node (lf 4899151881) (lf 1117002671837872200) (lf 4899151881) (lf 4899151881)) (node (lf 16443138213) (lf 1116994970222952506) (lf 16443138213) (lf 16443138213)) (node (lf 1007691) (lf 855787294031331388) (lf 1007691) (lf 1007691)) (lf 3195157)) (node (node (lf 1220755) (lf 837753100017549336) (lf 1220755) (lf 1220755)) (node (lf 34638710399019) (lf 8322285644) (lf 34638710399019) (lf 34638710399019)) (node (lf 15503777959) (lf 936845490925207594) (lf 15503777959) (lf 15503777959)) (lf 3391821)) (node (node (lf 1351843) (lf 109956263641118) (lf 1351843) (lf 1351843)) (node (lf 141300197744801) (lf 1153049057083326472) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129722695729) (lf 1153055657642852412) (lf 62129722695729) (lf 62129722695729)) (lf 3391869)) (node (node (lf 103915728511141) (lf 11543740500) (lf 103915728511141) (lf 103915728511141)) (node (lf 99740291179273090748661770) (lf 9002866869972572291086) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13872496543863466164280) (lf 11543511107)))) (node (node (node (node (lf 1335431) (lf 1116992771199623222) (lf 1335431) (lf 1335431)) (node (lf 7449600049) (lf 8855301946572114755638) (lf 7449600049) (lf 7449600049)) (node (lf 132505178595529) (lf 1153051256911921172) (lf 132505178595529) (lf 132505178595529)) (lf 8255266875)) (node (node (lf 5167489029) (lf 131954482479200) (lf 5167489029) (lf 5167489029)) (node (lf 105015777091763) (lf 900825486912454720) (lf 105015777091763) (lf 105015777091763)) (node (lf 1876131) (lf 1062977066146562152) (lf 1876131) (lf 1876131)) (lf 3162407)) (node (node (lf 31337759301653) (lf 83571205898264) (lf 31337759301653) (lf 31337759301653)) (node (lf 173727132655674) (lf 17181573215) (lf 173727132655674) (lf 173727132655674)) (node (lf 16175145161) (lf 936856486444302384) (lf 16175145161) (lf 16175145161)) (lf 3408225)) (node (node (lf 1035927981061849222) (lf 8322285598) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681079912863791333380) (lf 1153019370537369612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141303419314385) (lf 140753864622196) (lf 141303419314385) (lf 141303419314385)) (lf 927848735823216664))) (node (node (node (lf 4630683653) (lf 102265520914490) (lf 4630683653) (lf 4630683653)) (node (lf 532529) (lf 927841587118587958) (lf 532529) (lf 532529)) (node (lf 974919) (lf 792727003643379754) (lf 974919) (lf 974919)) (lf 17249018049)) (node (node (lf 13825597578) (lf 1080947480969068568) (lf 13825597578) (lf 13825597578)) (node (lf 35737953558553) (lf 9150666030031676768320) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315693637) (lf 8781451909986754379812) (lf 7315693637) (lf 7315693637)) (lf 3178809)) (node (node (lf 7969714099905612644488) (lf 11543740446) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356244511) (lf 1062937482117349384) (lf 35738356244511) (lf 35738356244511)) (node (lf 68727060930661) (lf 1153055656971763762) (lf 68727060930661) (lf 68727060930661)) (lf 3244397)) (node (node (lf 15637815433) (lf 102266124730426) (lf 15637815433) (lf 15637815433)) (node (lf 13893165191) (lf 792721504877281294) (lf 13893165191) (lf 13893165191)) (lf 68727597867123) (lf 109962102112286))) (node (node (node (lf 4764852231) (lf 107215269396544) (lf 4764852231) (lf 4764852231)) (node (lf 12282388627) (lf 9150449853951027707962) (lf 12282388627) (lf 12282388627)) (node (lf 6510288969) (lf 1098975076840013872) (lf 6510288969) (lf 6510288969)) (lf 3547567)) (node (node (lf 10134659219) (lf 819738700165857304) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297241) (lf 1117002666804510792) (lf 136901614297241) (lf 136901614297241)) (node (lf 7047274567) (lf 9003083054849314373668) (lf 7047274567) (lf 7047274567)) (lf 3227973)) (node (node (lf 103364831641740) (lf 102261024309278) (lf 103364831641740) (lf 103364831641740)) (node (lf 35738356228145) (lf 8707709954294892953608) (lf 35738356228145) (lf 35738356228145)) (node (lf 7584211023) (lf 936856487249608764) (lf 7584211023) (lf 7584211023)) (lf 3277173)) (node (node (lf 837764100167843978) (lf 109962706288712) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107668971721) (lf 936845489046159374) (lf 128107668971721) (lf 128107668971721)) (lf 8121147447) (lf 102266124582947))) (node (node (node (lf 13490004103) (lf 13086916684) (lf 13490004103) (lf 13490004103)) (node (lf 12684927125) (lf 927843786141843514) (lf 12684927125) (lf 12684927125)) (node (lf 794719) (lf 1062952876890751036) (lf 794719) (lf 794719)) (lf 3408153)) (node (node (lf 1220741) (lf 864774696439644184) (lf 1220741) (lf 1220741)) (node (lf 33539064422427) (lf 1080977167783559246) (lf 33539064422427) (lf 33539064422427)) (node (lf 62129454243913) (lf 936852087995072554) (lf 62129454243913) (lf 62129454243913)) (lf 3457359)) (node (node (lf 160531180961796) (lf 1080973869248479262) (lf 160531180961796) (lf 160531180961796)) (node (lf 141300197630113) (lf 1152999579327774732) (lf 141300197630113) (lf 141300197630113)) (node (lf 1657386792662138928) (lf 1062963874020294718) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 3506557)) (node (node (lf 130304812916909) (lf 1117024660526923888) (lf 130304812916909) (lf 130304812916909)) (node (lf 1495254455082893380) (lf 1062963870799069198) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 13872496542763149099064) (lf 136350985551907))))) (node (node (node (node (node (lf 155655) (lf 878307492667850806) (lf 155655) (lf 155655)) (node (lf 8707709976289488486540) (lf 837769591349788726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920488879339946054) (lf 1153052356020912142) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 141303956185305)) (node (node (lf 1138699) (lf 113262784577614) (lf 1138699) (lf 1138699)) (node (lf 1098981675520901268) (lf 1080966172667281466) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 193520556818520) (lf 1098982773421408318) (lf 193520556818520) (lf 193520556818520)) (lf 3408159)) (node (node (lf 2080563219) (lf 7600959361861928157208) (lf 2080563219) (lf 2080563219)) (node (lf 94905178124557991190806554) (lf 131949717749844) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 13282160193960349040712) (lf 1153025969620500522) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3473749)) (node (node (lf 1417381) (lf 131948912148510) (lf 1417381) (lf 1417381)) (node (lf 9445602263833815416992) (lf 855771899526365196) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132507192074449) (lf 1062963874422947908) (lf 132507192074449) (lf 132507192074449)) (lf 94568939978776))) (node (node (node (lf 1597587) (lf 864793393975787578) (lf 1597587) (lf 1597587)) (node (lf 4228210703) (lf 900819987475267638) (lf 4228210703) (lf 4228210703)) (node (lf 696403) (lf 114360216453156) (lf 696403) (lf 696403)) (lf 1711436586065690684)) (node (node (lf 1171471) (lf 131954482577520) (lf 1171471) (lf 1171471)) (node (lf 105015642841239) (lf 105561438388288) (lf 105015642841239) (lf 105015642841239)) (node (lf 1925315) (lf 1099009161700474990) (lf 1925315) (lf 1925315)) (lf 3359023)) (node (node (lf 84628054252196339615170568) (lf 1116976278794076184) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953559227) (lf 936826796945555464) (lf 12953559227) (lf 12953559227)) (node (lf 7315742795) (lf 1071971072335527984) (lf 7315742795) (lf 7315742795)) (lf 3539297)) (node (node (lf 12416589991) (lf 864791195556511798) (lf 12416589991) (lf 12416589991)) (node (lf 1026930679425286276) (lf 1153025967607234572) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8892402629997261095088) (lf 1153055660998295662) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 107212585271320))) (node (node (node (lf 13221568645) (lf 1116994970222878778) (lf 13221568645) (lf 13221568645)) (node (lf 16174686381) (lf 1116992771199860790) (lf 16174686381) (lf 16174686381)) (node (lf 2023641) (lf 114360619106346) (lf 2023641) (lf 2023641)) (lf 3187075)) (node (node (lf 3288457225) (lf 864785696656195608) (lf 3288457225) (lf 3288457225)) (node (lf 1405189058732695606) (lf 1117002666804346952) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 16443580645) (lf 8781496945983028166692) (lf 16443580645) (lf 16443580645)) (lf 3391803)) (node (node (lf 2080595987) (lf 927841584031383582) (lf 2080595987) (lf 2080595987)) (node (lf 34638576148511) (lf 936838891573641224) (lf 34638576148511) (lf 34638576148511)) (node (lf 13429734148749317144652) (lf 9002866893062316474424) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3375473)) (node (node (lf 1044936279761125512) (lf 1116994973712973882) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12101532535098123534404) (lf 114359947870222) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 66528306045013) (lf 6442737694))) (node (node (node (lf 10134610055) (lf 107215269625920) (lf 10134610055) (lf 10134610055)) (node (lf 12685090995) (lf 8855337977568157040698) (lf 12685090995) (lf 12685090995)) (node (lf 8120901657) (lf 140749435043890) (lf 8120901657) (lf 8120901657)) (lf 3375377)) (node (node (lf 46730922074131) (lf 9150404799263056248856) (lf 46730922074131) (lf 46730922074131)) (node (lf 2039993) (lf 113256140750924) (lf 2039993) (lf 2039993)) (node (lf 16040927463) (lf 8707709970787567370278) (lf 16040927463) (lf 16040927463)) (lf 3342663)) (node (node (lf 86441664369572064459407374) (lf 105558217064478) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047669808) (lf 936856483759947784) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16040943823) (lf 1071971073140834364) (lf 16040943823) (lf 16040943823)) (lf 3424633)) (node (node (lf 97318390292645) (lf 11543511116) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262138234951729288) (lf 1153022669206519822) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 2023655) (lf 105564660326464)))) (node (node (node (node (lf 1106053) (lf 927848737836482614) (lf 1106053) (lf 1106053)) (node (lf 4228259883) (lf 8855274924974350483510) (lf 4228259883) (lf 4228259883)) (node (lf 131405666967751) (lf 855771900063236116) (lf 131405666967751) (lf 131405666967751)) (lf 9445854497302812229816)) (node (node (lf 5033287691) (lf 113262784905294) (lf 5033287691) (lf 5033287691)) (node (lf 31339772796967) (lf 1080966173472718906) (lf 31339772796967) (lf 31339772796967)) (node (lf 942183) (lf 1098986071956291652) (lf 942183) (lf 942183)) (lf 3522847)) (node (node (lf 10268893319) (lf 83568521478168) (lf 10268893319) (lf 10268893319)) (node (lf 105015911276715) (lf 136347764326496) (lf 105015911276715) (lf 105015911276715)) (node (lf 15638257865) (lf 9002839867066505691184) (lf 15638257865) (lf 15638257865)) (lf 3408215)) (node (node (lf 11611185285) (lf 113258019799070) (lf 11611185285) (lf 11611185285)) (node (lf 614467) (lf 7010501415318493364236) (lf 614467) (lf 614467)) (node (lf 132507191877809) (lf 1062977069367787624) (lf 132507191877809) (lf 132507191877809)) (lf 878301993096364056))) (node (node (node (lf 1409359877) (lf 102259682132003) (lf 1409359877) (lf 1409359877)) (node (lf 7449600039) (lf 100061195894838) (lf 7449600039) (lf 7449600039)) (node (lf 12544308436063486623812) (lf 792724804620124198) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 17248936127)) (node (node (lf 5301854223) (lf 837753097467183128) (lf 5301854223) (lf 5301854223)) (node (lf 105015642742935) (lf 105559559405632) (lf 105015642742935) (lf 105015642742935)) (node (lf 8929278100447367282850) (lf 7010528450110397169700) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195187)) (node (node (lf 84122774184073) (lf 109962706092062) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 747685508200841224) (lf 12953559213) (lf 12953559213)) (node (lf 15906726059) (lf 1153055656837546032) (lf 15906726059) (lf 15906726059)) (lf 3309923)) (node (node (lf 15637733513) (lf 100067101540406) (lf 15637733513) (lf 15637733513)) (node (lf 5302198343) (lf 1153049057351761932) (lf 5302198343) (lf 5302198343)) (lf 7852679219) (lf 107214597963806))) (node (node (node (lf 13221798021) (lf 900825489529700416) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 1116992771468492854) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 828759099197292592) (lf 2023575) (lf 2023575)) (lf 3252619)) (node (node (lf 1225005487863463944) (lf 94568201322520) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 12416639129) (lf 9150512912042392404040) (lf 12416639129) (lf 12416639129)) (node (lf 15906676933) (lf 8781505953182282924068) (lf 15906676933) (lf 15906676933)) (lf 3375425)) (node (node (lf 3959644171) (lf 1116992771199516702) (lf 3959644171) (lf 3959644171)) (node (lf 12953575611) (lf 936842190108573704) (lf 12953575611) (lf 12953575611)) (node (lf 131957302051044) (lf 140751448506424) (lf 131957302051044) (lf 131957302051044)) (lf 3539313)) (node (node (lf 3959775243) (lf 927847087897952320) (lf 3959775243) (lf 3959775243)) (node (lf 114912455614661) (lf 1098966279539032078) (lf 114912455614661) (lf 114912455614661)) (lf 13724936103172250566740) (lf 131954482479134))) (node (node (node (lf 1122313) (lf 109964249694280) (lf 1122313) (lf 1122313)) (node (lf 12685041829) (lf 102260219150394) (lf 12685041829) (lf 12685041829)) (node (lf 136354006106264) (lf 1062950677867495480) (lf 136354006106264) (lf 136354006106264)) (lf 3522833)) (node (node (lf 1243039678253408260) (lf 837753098675372056) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 16711622809) (lf 8322187340) (lf 16711622809) (lf 16711622809)) (node (lf 16040911047) (lf 1062963872409681958) (lf 16040911047) (lf 16040911047)) (lf 3244363)) (node (node (lf 319523) (lf 1080969471201902622) (lf 319523) (lf 319523)) (node (lf 106115691389089) (lf 1071971069651173384) (lf 106115691389089) (lf 106115691389089)) (node (lf 62129856946281) (lf 8781713131959281877052) (lf 62129856946281) (lf 62129856946281)) (lf 3187075)) (node (node (lf 95119232770189) (lf 11543511124) (lf 95119232770189) (lf 95119232770189)) (node (lf 7181279307) (lf 936853185627668494) (lf 7181279307) (lf 7181279307)) (lf 66528440393785) (lf 11544059980)))) (node (node (node (node (lf 1597573) (lf 1080963977066709046) (lf 1597573) (lf 1597573)) (node (lf 3288653839) (lf 864791189114060854) (lf 3288653839) (lf 3288653839)) (node (lf 114363102445710) (lf 936845489448812564) (lf 114363102445710) (lf 114363102445710)) (lf 8389615731)) (node (node (lf 93468018966667) (lf 136352529055828) (lf 93468018966667) (lf 93468018966667)) (node (lf 93696104703966975552176150) (lf 900825485033406528) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1925349) (lf 130855843659886) (lf 1925349) (lf 1925349)) (lf 3260709)) (node (node (lf 819738705199775878) (lf 83569326850072) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103366643826858) (lf 140749837066296) (lf 103366643826858) (lf 103366643826858)) (node (lf 15638241481) (lf 8707709976285125509168) (lf 15638241481) (lf 15638241481)) (lf 3539291)) (node (node (lf 10847144912192639614982) (lf 8322187294) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734412161093) (lf 1153012773467504652) (lf 46734412161093) (lf 46734412161093)) (node (lf 141303419347153) (lf 1099008065410072684) (lf 141303419347153) (lf 141303419347153)) (lf 878304192119652376))) (node (node (node (lf 2483134469) (lf 927848738104918074) (lf 2483134469) (lf 2483134469)) (node (lf 11142328842870677880846) (lf 100063880249398) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 974937) (lf 1071947981517602854) (lf 974937) (lf 974937)) (lf 140753999085758)) (node (node (lf 9597698182) (lf 927825091356770328) (lf 9597698182) (lf 9597698182)) (node (lf 9076626847213796245654) (lf 1080969471202164800) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7047258181) (lf 9002803831672416895012) (lf 7047258181) (lf 7047258181)) (lf 3359031)) (node (node (lf 119307817394313) (lf 11543511070) (lf 119307817394313) (lf 119307817394313)) (node (lf 1564735) (lf 882793497022201864) (lf 1564735) (lf 1564735)) (node (lf 68727060930667) (lf 8707718984583891894322) (lf 68727060930667) (lf 68727060930667)) (lf 3342697)) (node (node (lf 15637717129) (lf 100067101868086) (lf 15637717129) (lf 15637717129)) (node (lf 15503794375) (lf 936830095883141134) (lf 15503794375) (lf 15503794375)) (lf 16577880243) (lf 105557411520542))) (node (node (node (lf 2617319431) (lf 927848738507571264) (lf 2617319431) (lf 2617319431)) (node (lf 11289920813158002606098) (lf 864793388674187322) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5973385289) (lf 114361021759536) (lf 5973385289) (lf 5973385289)) (lf 3326211)) (node (node (lf 1204243) (lf 6863008534118911098904) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 1117002666804412488) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369543845) (lf 140751448342564) (lf 15369543845) (lf 15369543845)) (lf 3522881)) (node (node (lf 1548449) (lf 102259682131998) (lf 1548449) (lf 1548449)) (node (lf 1581121) (lf 1153019370268934152) (lf 1581121) (lf 1581121)) (node (lf 131957302001836) (lf 936853188714676284) (lf 131957302001836) (lf 131957302001836)) (lf 3178869)) (node (node (lf 129205167038635) (lf 1116998272247857216) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035269) (lf 1153011674090078222) (lf 128107132035269) (lf 128107132035269)) (lf 2023543) (lf 100067101294627))) (node (node (node (lf 9740205143286557491204) (lf 109964250021960) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16443138197) (lf 102262903504954) (lf 16443138197) (lf 16443138197)) (node (lf 614427) (lf 882808891795603516) (lf 614427) (lf 614427)) (lf 3277077)) (node (node (lf 10268876933) (lf 8855274908481676066840) (lf 10268876933) (lf 10268876933)) (node (lf 33539064487979) (lf 131949717749836) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076870068535266164902) (lf 8707664936990316838954) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457357)) (node (node (lf 1368227) (lf 927851479636181022) (lf 1368227) (lf 1368227)) (node (lf 141300197728433) (lf 1153051256106614792) (lf 141300197728433) (lf 141300197728433)) (node (lf 1657386792662171752) (lf 936856487383826494) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3416479)) (node (node (lf 97318390243469) (lf 131952938975328) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710789) (lf 1153025967741452302) (lf 59928551710789) (lf 59928551710789)) (lf 13872496543863466033208) (lf 13087637600)))) (node (node (node (node (lf 1597575) (lf 1116999922186387510) (lf 1597575) (lf 1597575)) (node (lf 7449485327) (lf 9150449851752004452406) (lf 7449485327) (lf 7449485327)) (node (lf 14027440328) (lf 792723705108496420) (lf 14027440328) (lf 14027440328)) (lf 68727732019261)) (node (node (lf 1207006482449645572) (lf 136352529055840) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 101717107957927) (lf 927847081589702720) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925351) (lf 1099005863165591656) (lf 1925351) (lf 1925351)) (lf 3211559)) (node (node (lf 31337759285257) (lf 1080947480969609240) (lf 31337759285257) (lf 31337759285257)) (node (lf 173731159187514) (lf 720652915320127496) (lf 173731159187514) (lf 173731159187514)) (node (lf 16712016073) (lf 9002893910262034235440) (lf 16712016073) (lf 16712016073)) (lf 3440993)) (node (node (lf 11879637157) (lf 1117024657037197342) (lf 11879637157) (lf 11879637157)) (node (lf 97926681115941660810297348) (lf 1153022669072302092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141303419314353) (lf 1153051262549065832) (lf 141303419314353) (lf 141303419314353)) (lf 107212584943640))) (node (node (node (lf 4630814725) (lf 107214866743354) (lf 4630814725) (lf 4630814725)) (node (lf 7583834161) (lf 100062001266742) (lf 7583834161) (lf 7583834161)) (node (lf 581655) (lf 801734202898137130) (lf 581655) (lf 581655)) (lf 17248952513)) (node (node (lf 13825597574) (lf 1116976278524903448) (lf 13825597574) (lf 13825597574)) (node (lf 66524816023607) (lf 1080969472007602240) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315693605) (lf 1153019372147982372) (lf 7315693605) (lf 7315693605)) (lf 3211577)) (node (node (lf 7969822190145161576596) (lf 837769590141796382) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4362592311) (lf 1071944681372106760) (lf 4362592311) (lf 4362592311)) (node (lf 62129722662989) (lf 7231970454783723536440) (lf 62129722662989) (lf 62129722662989)) (lf 3309933)) (node (node (lf 15637880969) (lf 927843789363068986) (lf 15637880969) (lf 15637880969)) (node (lf 8486430125394151096454) (lf 828750301896310798) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66528306159701) (lf 109964249595934))) (node (node (node (lf 9597689991) (lf 1080971125838446656) (lf 9597689991) (lf 9597689991)) (node (lf 16308953267) (lf 864793391358541882) (lf 16308953267) (lf 16308953267)) (node (lf 8120967257) (lf 140749300826160) (lf 8120967257) (lf 8120967257)) (lf 3293449)) (node (node (lf 12013707411) (lf 7600878297068635340824) (lf 12013707411) (lf 12013707411)) (node (lf 1581241) (lf 109959485063240) (lf 1581241) (lf 1581241)) (node (lf 7047274535) (lf 1153052357497307172) (lf 7047274535) (lf 7047274535)) (lf 3293509)) (node (node (lf 10551960965571011592206) (lf 1080966172666970142) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738222010417) (lf 1153024867827154952) (lf 35738222010417) (lf 35738222010417)) (node (lf 13503521126143666995278) (lf 8707746011679214305340) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3309941)) (node (node (lf 1053944578930204834) (lf 1080973873275338824) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128107132035209) (lf 1153018271159943182) (lf 128107132035209) (lf 128107132035209)) (lf 2040055) (lf 102266125443130))) (node (node (node (lf 10268778629) (lf 10939531340) (lf 10268778629) (lf 10268778629)) (node (lf 16443220133) (lf 102261024522298) (lf 16443220133) (lf 16443220133)) (node (lf 778319) (lf 1071960076145508412) (lf 778319) (lf 778319)) (lf 3424537)) (node (node (lf 1237015) (lf 864774696976515096) (lf 1237015) (lf 1237015)) (node (lf 67624059232299) (lf 113258019946574) (lf 67624059232299) (lf 67624059232299)) (node (lf 66528037642341) (lf 8707709972986590625834) (lf 66528037642341) (lf 66528037642341)) (lf 3490127)) (node (node (lf 160535408844834) (lf 1117002666804314142) (lf 160535408844834) (lf 160535408844834)) (node (lf 7121298999747529801888) (lf 6051198665889813790732) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1657386792527921200) (lf 140751448555582) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 3539325)) (node (node (lf 130304007577741) (lf 131952939073648) (lf 130304007577741) (lf 130304007577741)) (node (lf 1495237412451287052) (lf 1071971070053826574) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 141303956283625) (lf 11543740451))))) (node (node (node (node (node (lf 548871) (lf 100060658843683) (lf 548871) (lf 548871)) (node (lf 8707709974640019669132) (lf 7600896327959819272246) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322848423038629232654) (lf 1153055654555844622) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 141303956054201)) (node (node (lf 1006739467) (lf 113262784675918) (lf 1006739467) (lf 1006739467)) (node (lf 1098981675118133396) (lf 1116994970223116346) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 23623114846) (lf 140750240350270) (lf 23623114846) (lf 23623114846)) (lf 3440927)) (node (node (lf 2080563207) (lf 900803493995544600) (lf 2080563207) (lf 2080563207)) (node (lf 105016045559987) (lf 136347764326484) (lf 105016045559987) (lf 105016045559987)) (node (lf 13282196222757368004680) (lf 140751448391722) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3490133)) (node (node (lf 15369347237) (lf 136347495530526) (lf 15369347237) (lf 15369347237)) (node (lf 1597507) (lf 114359947853836) (lf 1597507) (lf 1597507)) (node (lf 132507192074417) (lf 140751448604740) (lf 132507192074417) (lf 132507192074417)) (lf 94568201084952))) (node (node (node (lf 7158066364012550996100) (lf 878307492936286266) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449600043) (lf 8855337975369133785142) (lf 7449600043) (lf 7449600043)) (node (lf 942163) (lf 1062939682751217700) (lf 942163) (lf 942163)) (lf 1711436585663037500)) (node (node (lf 2080497675) (lf 136352529088632) (lf 2080497675) (lf 2080497675)) (node (lf 135802505322675) (lf 927847082797678656) (lf 135802505322675) (lf 135802505322675)) (node (lf 1925283) (lf 140753461575790) (lf 1925283) (lf 1925283)) (lf 3457327)) (node (node (lf 10330573028832560988168) (lf 100067101294622) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12685107373) (lf 1152999579059339272) (lf 12685107373) (lf 12685107373)) (node (lf 7315742763) (lf 1098992670099800112) (lf 7315742763) (lf 7315742763)) (lf 3162467)) (node (node (lf 11879637129) (lf 900819992575541302) (lf 11879637129) (lf 11879637129)) (node (lf 1026930679425286276) (lf 936856484028383244) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 9445818464106941382832) (lf 11544059934))) (node (node (node (lf 11074117765) (lf 1116999922454822970) (lf 11074117765) (lf 11074117765)) (node (lf 132504104607917) (lf 100063880413238) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777815) (lf 1062942981286101034) (lf 1777815) (lf 1777815)) (lf 3195139)) (node (node (lf 3288440841) (lf 900814493675225112) (lf 3288440841) (lf 3288440841)) (node (lf 1405189058262908952) (lf 927851480038883400) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 15638241477) (lf 1153024869706203172) (lf 15638241477) (lf 15638241477)) (lf 3244349)) (node (node (lf 2080595979) (lf 100061195714590) (lf 2080595979) (lf 2080595979)) (node (lf 4228341791) (lf 1153011673687425032) (lf 4228341791) (lf 4228341791)) (node (lf 13429788191944845590604) (lf 1153025970560024632) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3457393)) (node (node (lf 1044936280432230536) (lf 102266125123642) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12101460469257547055112) (lf 1044923084010487822) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 68727329300565) (lf 6442999838))) (node (node (node (lf 11208351879) (lf 109964249628744) (lf 11208351879) (lf 11208351879)) (node (lf 12416606373) (lf 9150485882748046737466) (lf 12416606373) (lf 12416606373)) (node (lf 16711885001) (lf 846777895753318456) (lf 16711885001) (lf 16711885001)) (lf 3408145)) (node (node (lf 46730922074117) (lf 819738703387082776) (lf 46730922074117) (lf 46730922074117)) (node (lf 16711622809) (lf 6443139148) (lf 16711622809) (lf 16711622809)) (node (lf 16577798375) (lf 1153024869840420902) (lf 16577798375) (lf 16577798375)) (lf 3408201)) (node (node (lf 12953329817) (lf 927847081589604382) (lf 12953329817) (lf 12953329817)) (node (lf 1441187618913452080) (lf 1153029265873731592) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16040911055) (lf 140751448539196) (lf 16040911055) (lf 16040911055)) (lf 3449251)) (node (node (lf 103915728511147) (lf 136350985551948) (lf 103915728511147) (lf 103915728511147)) (node (lf 8560262142083443769480) (lf 936852086116024334) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 2023607) (lf 105564659540032)))) (node (node (node (node (lf 1138821) (lf 100066497658934) (lf 1138821) (lf 1138821)) (node (lf 3288686607) (lf 9150422830154240180278) (lf 3288686607) (lf 3288686607)) (node (lf 114912858267791) (lf 114359947919380) (lf 114912858267791) (lf 114912858267791)) (lf 9187586568371679461560)) (node (node (lf 9597722763) (lf 10939531348) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508531) (lf 1116994970491748410) (lf 65424767508531) (lf 65424767508531)) (node (lf 942147) (lf 140750643003460) (lf 942147) (lf 942147)) (lf 3178789)) (node (node (lf 12282175639) (lf 83569326784536) (lf 12282175639) (lf 12282175639)) (node (lf 855787295844221098) (lf 1117024657305698416) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 136905372803301) (lf 1153022671488221232) (lf 136905372803301) (lf 136905372803301)) (lf 3424599)) (node (node (lf 15369347237) (lf 6443139102) (lf 15369347237) (lf 15369347237)) (node (lf 1614019) (lf 7231862344203410636812) (lf 1614019) (lf 1614019)) (node (lf 141303419347177) (lf 1071984268622545000) (lf 141303419347177) (lf 141303419347177)) (lf 837753097467224088))) (node (node (node (lf 2483101701) (lf 102265520750650) (lf 2483101701) (lf 2483101701)) (node (lf 7449403407) (lf 100062001201206) (lf 7449403407) (lf 7449403407)) (node (lf 12544182333624451366932) (lf 855775199403425830) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 17181884654)) (node (node (lf 647183) (lf 864774695634059288) (lf 647183) (lf 647183)) (node (lf 7010591510958326464662) (lf 1080969471202066496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876069) (lf 1153014974101405732) (lf 1876069) (lf 1876069)) (lf 3227955)) (node (node (lf 88520954929289) (lf 11543347230) (lf 88520954929289) (lf 88520954929289)) (node (lf 1581245) (lf 792721504474628104) (lf 1581245) (lf 1581245)) (node (lf 16040943787) (lf 8707709977384637136946) (lf 16040943787) (lf 16040943787)) (lf 3178857)) (node (node (lf 12416589989) (lf 100067101638710) (lf 12416589989) (lf 12416589989)) (node (lf 4899528711) (lf 9003074034455920082956) (lf 4899528711) (lf 4899528711)) (lf 111830139851395719213236274) (lf 102258473984030))) (node (node (node (lf 7231862348606289805445) (lf 900827140743299136) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 63225878470707) (lf 7379562422871689527354) (lf 63225878470707) (lf 63225878470707)) (node (lf 135254427353238) (lf 846773497706807344) (lf 135254427353238) (lf 135254427353238)) (lf 3260675)) (node (node (lf 149536802717708) (lf 1080958478770372632) (lf 149536802717708) (lf 149536802717708)) (node (lf 16711622839) (lf 927851482723237960) (lf 16711622839) (lf 16711622839)) (node (lf 15906676901) (lf 1153025969217847332) (lf 15906676901) (lf 15906676901)) (lf 3408193)) (node (node (lf 10805747853) (lf 100063880069150) (lf 10805747853) (lf 10805747853)) (node (lf 12953575607) (lf 936845488643506184) (lf 12953575607) (lf 12953575607)) (node (lf 1080994218402152620) (lf 1153051259327840312) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3359091)) (node (node (lf 7181131819) (lf 105564659679296) (lf 7181131819) (lf 7181131819)) (node (lf 128107132035271) (lf 140748226936846) (lf 128107132035271) (lf 128107132035271)) (lf 16712114419) (lf 136350381572126))) (node (node (node (lf 1677795335) (lf 109962102308936) (lf 1677795335) (lf 1677795335)) (node (lf 16443220147) (lf 102261024456762) (lf 16443220147) (lf 16443220147)) (node (lf 680011) (lf 1098979474886524984) (lf 680011) (lf 680011)) (lf 3522835)) (node (node (lf 10268876947) (lf 7600896311467144855576) (lf 10268876947) (lf 10268876947)) (node (lf 1531963) (lf 131948912312396) (lf 1531963) (lf 1531963)) (node (lf 16040911015) (lf 140751448358950) (lf 16040911015) (lf 16040911015)) (lf 3293515)) (node (node (lf 352291) (lf 1116998268757737502) (lf 352291) (lf 352291)) (node (lf 106115691323553) (lf 1098992667415445512) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129856946225) (lf 1153051259596275772) (lf 62129856946225) (lf 62129856946225)) (lf 3219847)) (node (node (lf 130303739125925) (lf 131952938975316) (lf 130303739125925) (lf 130303739125925)) (node (lf 7181295691) (lf 8560145012202737745934) (lf 7181295691) (lf 7181295691)) (lf 66528306077753) (lf 11543511075)))) (node (node (node (node (lf 1138823) (lf 1080971125167358006) (lf 1138823) (lf 1138823)) (node (lf 7449485351) (lf 864791189650931766) (lf 7449485351) (lf 7449485351)) (node (lf 130855844044942) (lf 8707709960891962720276) (lf 130855844044942) (lf 130855844044942)) (lf 8389615723)) (node (node (lf 1155085) (lf 13087244372) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 8855337980866691924032) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990885) (lf 134154378543220) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 1253401) (lf 1080947480969510936) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 140749837164600) (lf 1548349) (lf 1548349)) (node (lf 136905372803273) (lf 1153024870511509552) (lf 136905372803273) (lf 136905372803273)) (lf 3318163)) (node (node (lf 12282290311) (lf 131948912312350) (lf 12282290311) (lf 12282290311)) (node (lf 55531042086981) (lf 936845488911941644) (lf 55531042086981) (lf 55531042086981)) (node (lf 141303419347121) (lf 140753327751276) (lf 141303419347121) (lf 141303419347121)) (lf 878307490654584856))) (node (node (node (lf 4630618117) (lf 102265520816186) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567661928462) (lf 927841585239539766) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 729111) (lf 1098969579281874982) (lf 729111) (lf 729111)) (lf 16510730430)) (node (node (lf 113259295359110) (lf 83568521101336) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076653869361651826838) (lf 1116998268757999680) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258149) (lf 1153018272636338212) (lf 7047258149) (lf 7047258149)) (lf 3424567)) (node (node (lf 119309428072601) (lf 131952938975262) (lf 119309428072601) (lf 119309428072601)) (node (lf 35738356244535) (lf 114359947821064) (lf 35738356244535) (lf 35738356244535)) (node (lf 62129722712141) (lf 1153025970157371442) (lf 62129722712141) (lf 62129722712141)) (lf 3178861)) (node (node (lf 12416589961) (lf 864793394579767354) (lf 12416589961) (lf 12416589961)) (node (lf 13490512007) (lf 738678309348737038) (lf 13490512007) (lf 13490512007)) (lf 135256306770098) (lf 105557613084702))) (node (node (node (lf 4764803079) (lf 107215269298240) (lf 4764803079) (lf 4764803079)) (node (lf 11289920815357025861650) (lf 864793389479493690) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120901717) (lf 1062946279820984368) (lf 8120901717) (lf 8120901717)) (lf 3350935)) (node (node (lf 3422724115) (lf 7084369463003828371480) (lf 3422724115) (lf 3422724115)) (node (lf 12416639129) (lf 109959484964936) (lf 12416639129) (lf 12416639129)) (node (lf 1892455) (lf 1153049058962374692) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 12684796045) (lf 927843783054671902) (lf 12684796045) (lf 12684796045)) (node (lf 35738356260921) (lf 936849886690082824) (lf 35738356260921) (lf 35738356260921)) (node (lf 1957999) (lf 8707718990081450033212) (lf 1957999) (lf 1957999)) (lf 3195253)) (node (node (lf 129204227498123) (lf 105564660006976) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912455598217) (lf 7010510423617259749390) (lf 114912455598217) (lf 114912455598217)) (lf 8121147507) (lf 100067101401142))) (node (node (node (lf 10268778631) (lf 113262784528460) (lf 10268778631) (lf 10268778631)) (node (lf 16443187365) (lf 927843783457488954) (lf 16443187365) (lf 16443187365)) (node (lf 1007643) (lf 114361827065916) (lf 1007643) (lf 1007643)) (lf 3293461)) (node (node (lf 1253525) (lf 9150422813661565763608) (lf 1253525) (lf 1253525)) (node (lf 33539064487963) (lf 136347764326476) (lf 33539064487963) (lf 33539064487963)) (node (lf 1908841) (lf 1153019372550635562) (lf 1908841) (lf 1908841)) (lf 3359055)) (node (node (lf 1400995) (lf 109956800512030) (lf 1400995) (lf 1400995)) (node (lf 141300197728417) (lf 1153055654153191432) (lf 141300197728417) (lf 141300197728417)) (node (lf 13577312605488510992432) (lf 8707746012778725933118) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3441021)) (node (node (lf 130304007577765) (lf 136350985551968) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 936856484162600974) (lf 42336231399437) (lf 42336231399437)) (lf 113643491687329514818043960) (lf 131952938975267)))) (node (node (node (node (lf 1204363) (lf 100063880069155) (lf 1204363) (lf 1204363)) (node (lf 4228210727) (lf 864791192335286326) (lf 4228210727) (lf 4228210727)) (node (lf 16107839694) (lf 846766900637040676) (lf 16107839694) (lf 16107839694)) (lf 68727329366077)) (node (node (lf 11610988683) (lf 10939760736) (lf 11610988683) (lf 11610988683)) (node (lf 105015777091735) (lf 105558754033728) (lf 105015777091735) (lf 105015777091735)) (node (lf 1990887) (lf 140753058922600) (lf 1990887) (lf 1990887)) (lf 3162411)) (node (node (lf 10330428896601853558792) (lf 1116976278525444120) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 173731159212093) (lf 936825697433911304) (lf 173731159212093) (lf 173731159212093)) (node (lf 9150666052579048063176) (lf 1153029268558086192) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473761)) (node (node (lf 12416508069) (lf 131949717749790) (lf 12416508069) (lf 12416508069)) (node (lf 97926681115943859833552900) (lf 8707709956493916209164) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132506789224625) (lf 1153052362060709992) (lf 132506789224625) (lf 132506789224625)) (lf 107212585041944))) (node (node (node (lf 9463472261) (lf 1080966176089964602) (lf 9463472261) (lf 9463472261)) (node (lf 925745) (lf 1080963973643927606) (lf 925745) (lf 925745)) (node (lf 974871) (lf 828755800662409258) (lf 974871) (lf 974871)) (lf 141303956250817)) (node (node (lf 113259295359110) (lf 83571205455896) (lf 113259295359110) (lf 113259295359110)) (node (lf 66524279136281) (lf 1116998269026631744) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852564517) (lf 1153022670682914852) (lf 7852564517) (lf 7852564517)) (lf 3309881)) (node (node (lf 7969822186296669536392) (lf 864791188308672542) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356211743) (lf 1098966279136378888) (lf 35738356211743) (lf 35738356211743)) (node (lf 68727060930637) (lf 936852088934596664) (lf 68727060930637) (lf 68727060930637)) (lf 3342701)) (node (node (lf 828759099600830600) (lf 102266124795962) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1646665) (lf 846764700405825550) (lf 1646665) (lf 1646665)) (lf 68727329415253) (lf 13086851102))) (node (node (node (lf 10134560903) (lf 1116999922857476160) (lf 10134560903) (lf 10134560903)) (node (lf 12550824083) (lf 7600959380553625829434) (lf 12550824083) (lf 12550824083)) (node (lf 6510288921) (lf 846774597218435122) (lf 6510288921) (lf 6510288921)) (lf 3178765)) (node (node (lf 12013723795) (lf 819738700702728216) (lf 12013723795) (lf 12013723795)) (node (lf 12953526425) (lf 1080973870054113352) (lf 12953526425) (lf 12953526425)) (node (lf 7449927751) (lf 9002776811174164250662) (lf 7449927751) (lf 7449927751)) (lf 3342661)) (node (node (lf 10551960982613777399830) (lf 1116994970222805022) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806208975238779568176) (lf 7231979435594699227144) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16175194347) (lf 1153029269363392572) (lf 16175194347) (lf 16175194347)) (lf 3252619)) (node (node (lf 1053936882281627786) (lf 109962706518088) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443769540) (lf 1153019370671587342) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16712130743) (lf 102266124656698))) (node (node (node (lf 110511187370117) (lf 13087014988) (lf 110511187370117) (lf 110511187370117)) (node (lf 16443023509) (lf 1080966172667183162) (lf 16443023509) (lf 16443023509)) (node (lf 778271) (lf 140750106132540) (lf 778271) (lf 778271)) (lf 3490073)) (node (node (lf 1677910035) (lf 864774697781821464) (lf 1677910035) (lf 1677910035)) (node (lf 34638576115755) (lf 131948912312404) (lf 34638576115755) (lf 34638576115755)) (node (lf 62129454227529) (lf 1153024870108856362) (lf 62129454227529) (lf 62129454227529)) (lf 3375445)) (node (node (lf 1315106069256880132) (lf 109959484866590) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 9445602264933595545776) (lf 7231790286609372577804) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141303419363565) (lf 1153049060707205182) (lf 141303419363565) (lf 141303419363565)) (lf 3383707)) (node (node (lf 130303739076749) (lf 136350985584760) (lf 130303739076749) (lf 130303739076749)) (node (lf 1495254455082893324) (lf 140751448162318) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 141303956283609) (lf 11543740483))))))
set_option maxRecDepth 524288 in
private def p28395 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d560bc8ddf033600640338263164a128c10787549bbf127427781e316da08445a6420b969e05e45a582150416085c1098b2516da2d840498dde9bd709945ac4157807200d45948157163d19360008b451bd209ac5b74029899600045a28029007a19326f4c16b097e05f26eec5230a851fb6177830d16c21d761ac831a8eaf1a4c3af86c706351d560f18b4c8e7f15ac2a6472f806a1aee0b5817a8d5b00d4309c16b096e060a305c04b1b89067e30584450c2500060008b4f033e2d341068b61033e2d340008b4f0d5708446f3468180ce066a32bc62d16c1190e6f38b608613190c005419f833e2d5c0008b4f0cae0d6c5b0835d16b20c240c281730d56076a32bc001169e1aac32b8b610d022d2c0d1818500022d3c0b986bb03b6077c296852f16da16944e9834b043a1ab459246bb83462da40c28001169e05cc2b9804d16d51ab603381df093a066a32bc65700022d3c355c09101261aaa32bc001169e195c297821b16d9195e0c286568d572c940618b1e8d3b1d7c363419f833e2d2c340c001169e05cc10a8217164a2db4049852f030a077a32dc61f0639195e0b981de8c9b0e7c5b246498eda1aaa323c1270cb61a02322c5cb01d6194c3ae4555885613561d48b6489732dc42948756891f2db45928093028509f61ae831a84f7195c39f426d8eda1a6a0ecc08907f215540e841af82260ada000c19d0001013629681de800300045b7804d0c89063610f848f169901360268b6100022dbc0c682f104d906360c6804d04fa2d340008b6f09722d2c0d78b57009a2d84148800116de05b413d8b2901262c940d9827300b22da45a983e901ae076225cc173062e076c1398310891f08b41158ddc84fb01345b0821f1695076625c8250809b00045b784d504fa2d645b5804d169a149c5a5816d04f62ca40d78b5704e62d4c06b828d05ea0944357864d0d421fb40e8404d80022dbc26a8b4b02da09ec594818d035e2d5c0b9804d036609cc5b48b5301ae0a340ec8085012602445928b1f00b200cc1f4869d0c92191c356800b091e09520eccb2916a6035c0b681df03b6129429782ef16da094435686490d3a0fa41178051164a009c070844b082602fa026cb6b02e6003c023804d03be2c7c5b2852f07f207645b6464584fa2d622e6c59716e1153e355876d0d7513565b8818d0a9d09b61398b5280032d2c000826d03662da2136c18d0eaa2d4c0d78b5705222d841368b5909aa187c5b58b710a9f0dc432244d58eaa2d4c13681af16ae17bc259827b165213742a78507077e13542e687590c9a1b1c281818d035e2d5c1488b611bd21cbc5b54de98ada379e5b887578c5a2db226ac42b16ca0e9e1c7804d09aa0e9a2a7c1af16ae17bc259827b16521cc432487570a9e17326efc30d02851cbe5ac831f06aa2dc4322c5970495000613d8b290002153e2158b65000b0e3c02684d5075100065a581b316d213740d78b570bde12cc13d8b290a9e2d941c7804d09aa000428383bf074d00060b6872f0e621914324869b0ce60fa400080048a9f06cc5b484dd035e2d5c2f784b302da09ec594803b0a9e15ac281872f0e621914324869b0ce60fa4002c00501d5153e0d98b69031a06bc5ab85ef0966377c35e86490eae153c2e64ddf96ae0b1433bc3550495153e0c6875516a6153c5b5861f04da2d622a7c4cf0a9d194e32986769b9b1db434f4755831a06bc5ab828d02da16b413d8b2901ae095435586450e5e1aec0d98b69096617bc26e82c50a060d542b5824a84f7063413d8b6b099e06745a58b710b2e153e2a7852b0a5a373225cc69d0ede1ab213dc1af16ae09ec138827f16b22d4c5b7861f02e216b425c819d03662d2c5b4828d0bde17243aa86450d361aac1f4800504a907ce00b81de831b07cc5b284d5031a0e7a331c7170cc50e7e1c783a883e707d458f81e5169a02240fb8b6b0a4e05bc0f98b5909760fe401b839f16a60bd40e88ddf0d3d0e7e01b838904e209cc5948b6f085602741cf8de58cc21b6e3af86da9bbf191432f47ed84462db43f6858b16e11fb610f8b6101122c7c0fa87eb84960dbc59b41d98fda088c1178b4d164a076404981da83b314bc5b6852d16d614840ec8b4b1bbe08b45a78b61061a2d4c3f5835113511fae3f5828d16ae06bc0dc8b4516d212f42b6854502fa378e39d89e18ebe1a4a0ecc52f13c207646f0c06701692786592841713c202cc497465f8cbe0272395c64d0e5612426efcb4b0fda08e41058215042e37765928b6d01261cde29781de8aab151434f876d0e6d15462a884950aa9376e33280bd8efe1a0a05dc0bb002e02f26d2cda51b4137662808d8c9b4b368c2b68da49baf147c0d984c3040d3756199818d01f60a226e9c5b3098a174a6e8c0930a5a078a6e7c3650eca1d9c36846eb8e921baa105cb4b169e082c5a64dcd969a088c5b64dcb847e274a655c16d02d605bc6554dc98a5e15a26e3c30d04c6128c0f143e989ba06521f1c3e908860f8a6e2c38f1b8713441d44dbf815636fa6e0c469027d36fe05788b49b7b1c6c6ddc7750e0136e63ba871a87fb0fac1fe46fd82e605d40e246598cb21bf20a1c52f03c504e60a18447027136de29385429b6b061c28a81c09b6702041f24db188ca0afc2fa4daf867e36aa6d6c47b08a612126d5c10902bd36a623d848188be12026d3c16b02fd) (q (ReplayFast.packedGroup 6 0x1a4a0abc4d516c2060c0bc8157031a2d2a0abc1f3169a055c12c8b6102f20dd40cd84ef044e2db21bacb6100ce089459241f382ae2d840c1800716ae05e41858b5906ae09644d28291169607cc5b68637046213c425c41f389de14bc0f9819a82af2d840c1800716ae055c5ac835709aa26dc1a3892a82af2d8426b8375000e2d5c5b4826f16de17bc0008b45096e055c348876f0e6206045b88001168a12dc2b5858b0a0613645b641818306092a0abc001168a05ac0ab818089af06a45a58179030606321bac37516e1135659b837b16e112e63408b24891711ac162c5dd0c1d07ee177831a83f308a46f3418382f2122c5a584b900ce060c5a6800716ae07e45ac80290d221dbc35e8243048a07ec0cd828b05462d841ab82c50bd619045b841fb80ce00a4347876d0d3e127c0cc84ef16da14a40fd801f016907ee0bc8001168a05ac13182ef03a2021405a41f983062d340fc8b1f011200045a2803503f62dac29384bd09162d2c0b5817f0d1e1a443b6876f0d3e1af40e884d516c20d0c19c81a916d2001c5ab826f058a17bc5b744d583062d340fd8b6b0a4e00045a2816b03f22c7c044869f03a20bbc3a0848b169612e403381790546066c0d4849f09ae13bc5b4826316da15b400f855d080602e225cc183169a2c9411282290c8500a60008b4502d600a2245c183169a122c10f8b60805305f46f4817b097a2dbc0148b6a8917060c5a682231bcd0dae032844e860f1d0c36442ab8cea1d0c34a429b8bbe079e233851d0c1d060e003817900022d140b581e703d607a45ac8b6b163e12f401a81830d261d7c39d830706d62ca4155829b04c6007c00880250512078c0a184950a422db424585450ada174c5b885fd16d1122e1fc84d4855700045a2816b097a00d40c186950e861d6c0bc8497094612a42d585b303c62dbc007861f0aaa172a14dc1e9163e079c0008b4502d607ac5b584bd006a001c0c186930ebe198414d800f0046021404e828907f2370c5b2429b83d22c7c0008b4502d607ac5b584bd006a060c347876d0d3605e40a18b6d09162d8414d8b4b055618da14dc1790535122e1458001168a05ac1518b4b09c206541178051016a2c921b5c001168a05ac0f58b6b097a07a458f803503ce2d640c1868f0eda1a6c18386950e861d6c349875f0e7605e406e827516de187c1b584b916c214dc5a5864d0516097424581e3028612945b6802709c201440ca448b80022d140b581eb16d612f40f48b1f006a060c349875f0e761a3c3b6869b02f2008c0eb872709ae122c26e84ad0a8e2da41fc84c716c9193606e817904c616ac2e485eb16e219341b886408a6f05e415182631b8e127c00b819a8973187c0008b4502d612f401a800716ae060c349875f0d8e0d5c18f436b80022d1425e800f00962d941fc85470a42078a183c001168a05ac25e8035000e2d5c0c186930ebe1b1c177830d16c20a761ab831a8417024c0ef40079bd600045a2820b163e00d425c8b6b04d62dbc25f800705de05ac30f8536841712e45b58001168a09ac5b784bf000e0bbc105816b053a07e45ac861f0a6e000432b8b44853b00045a2865709722dac0008b4504d62dbc25f800705de05ac0c186930ebe1b1c14e8b4d0616196c5ac429d8d261d7c39d84b916d600045a2826b16de12fc003820b053a2d841b5830716b2092c30f856b1b6d1b7600680b48b9b1c5c36e44b9800e0bbc1058001168a05ac2e681fb03d607f41898b4d163e02243f684b903a11fb60008b45006a05ac350875f0d2609ac3f645cd841617342a84ddd84da1a3a3f6cb6f097e060a32bc03904d22ca229bc18307531a4c3af86c706390a7610f81a516950a6e10f822d169a050c5b6426589ba141a003c26b16de09a4594826516b2082c0bc8537000e0ea4131829b053a2d845a5821f169a07a41f4c09103b50ea60008b4502d612fc01c81830d2a1d0c33a817901aa03ac0128011003e10ac5b283e907522d321f4c65707d10ea62158b6500022d140b584bf0072060c349875f0d8e1cec1d484c7099a2da45b5861f063a1d541798642875310ac5b2802500220ea2003c007163d1c9e0bc8001168a05ac0f1801f0126098c592828b00b20652003c269165209945ac853700022d140b5826b16de12fc01c81830d2a1d0c33a820b02f206e40d282cb16d22d2c1318011004a035400380ea8caf12541d4400788562d9426e8001168a05ac25f803903061a443b7873107520e8c26683bf16d6141c282861f0b7a001c5b8453780022d140b5826b16de12fc1348b290072060c349875f0e7609945ac820b092e128c25485ab037206945b48b4b16e2193429b854d16d514de0008b4502d612fc01c818309ba1a543a1875b0d221dbc398861f0b9610ac5b287ed000e2c7c02483a887d307a40f0400780022d140b5803903061a4c3af873b0eaa2db426e86c70cc21a3c3b687270d360c7418f83e9000e000c248853701390fa60008b4502d60fa419b86568fdb14141df83a08eab15b46ee464d80022d1425f856b0b16165c5b68b6b0c3e3772105cb4f04161d5414e81790c9a066c2778b6d04222d34186821b16c119360338b2504ca2d6432686930ebe1b1c3f6820f16991d56105829d0eaa2d3a6f6c179093a128c0cd801904c5377e0bc8dde8eab05e43aa8ddf802e007c0cd849f04c5) (ReplayFast.packedGroup 6 0x1b5c06c466b8e4619aa325c75f0c951bc63b786f08ce71dbc33946918ede1a4238ac76f0e711bd63a486f48cd31d2433445af8ece16ba220c76708811c363b387648ddb1dd437646f38eea1bca377c77f0e191b863bf86ee8d871dfc36146a58efe1a92365c6cb0dc1195636586548e271b2c39a46df8d961b7a1f9c71707e50ec638b83b08cbb1c5c32e46758e8619d2184c76d06111c463b687408b5f1d442d7470f8ea616ba386c74f0b5d124639684908de31ca424844798e2a11e2377c71108f11bb6389847888831c3c22046e58e1a11021f9c6ef07e51b8e37683f28dc31bc41f943b18dc60ec2337c6e10761195637283b081b319bc06c400b8caa002a327c64f0015192e325800a9ca713740cac16d0329120e23d84829ca304240afc47f02bd36c62ed8db09b5f11fc6d7469385b61a4a0c1c1750305082e0bb820a85370b6414d418182ee06026e8c1771ba1393e2778dc8828705dc0a143a1871e0e820cdc17503350e8e1c783a2874b0e3c1d243bd87220ef20f1c17703c507760bb81dc83c305dc0f041df82ee077a5a9c00716a5098e0bc82629c9b17842db4e4b804e03bc085813a9c93003c05b4e478c721842722c395078d390e29f8d969c83057423a84069c7f14fc6514e3d87d60fea71dc9a5020638e622f848188f612040934e3788be191c6d6467d88f6047c240c67d0ece1c7424046478c8e1c92717c317065238bc3114e3582060a5a719c3b3089d38c62dc860e9c5f18644db4e2d8dee1dea715c10f027d38a630686110b9e12e2242c47b0909389e23f810102bd1ba63b386e88d5f1d7c3574e258bce0d4a711c5db0bf110be212842e9c4302b44e64e1f8bba183270ec3950789194600587170ca107ce1a881f2969711fc5a5473782ee1cda70dc1010245386621280e30861385e2ea85db089e043c4d24dab88fe0d246d5470787661a7237bc7230e0d19b636b866c82531dfc37b404d82ee013208fc129086e047a70ac6b50d99384e5ab86d086cf1c9436a83668e8f1d243a34e11888e113430641f384b207ca707c5dd0c613836643835918fd1aa636b86a88d4f1d2435341f3859a07ca0fcc33b02020d840fc85ca861711fc11d80ab06160d8a705c6430d9d0ac623282b09bf337e42fa42b18246055c2fa42af855e11341584e098c7a0e026dcc5011b7217c2703c4250b8610c2702c31906c1380e1a8817a9b6f043c1668db69c0307e41b24dff882202ea6fec259059a0a126fdc56d0c4137e66dd876289af11ec22e84d68d8b1dd43624df7884a0e5421646b58efe1ad26fac7630be9122623d87650ece1c74244470b8efe1c2c2204df38bc2179425640f5867e03d45a24df19b521a0e33f836481eb1a0c18c80f48dab1b5c36a4def84760d9237dc7490df537ae03981269bcf0b7c09c4dc386960c941be4db988760f226dbc0f7027931462ef860c8eb701cc090448388b6120a390c6cd0da61dfc39186830e421d6c0af468d8dae1a325b7c68705261ade3b386b696db048c5b4c71d16af1d9c33e4b4d8a7e368a3acc6d30e461c8424245c9863a1724363875f0eb12d2e080815f0d16120234ec56308251a6e23d814909061c643bf8101068e1a6a345c69d0d05196e345865b06c52d1608485ca965311ec38c848686171b4c1858160963f31a41ae8c508fdb1c8c390450f8202172a25cc50f09711fae15d83648ee7155c2bd475b886e121239dc5cf0ba212b2393c23d06c91c0e341877f0e031c646d446e784b20c3a36ec6190632188a364c25906211aae2af856109591a7e235813c8d3b1dfc38c469b8d06057a349c46b091d14de22c84250a6d1a066d683610cff1c8432dc7230da5195e23385170c2103d63bf86cd06c103be07a80ef004d193626a86228c871dd43b945cb88fe0cec0a4815e8b571c043ba86e68b071d9c3814555884a114c21885479b7a36b229bc431024614a638087750cf514262ee863b0a070d3431844f18e021dd434244d78c46121426acdb90ee512e62ee8509095a157c317448f821e04f21f4c35106eb0964159430b8e461a2a10dc06d01a1083639087230ed107e6341877f0d9907ce08785e7056505fe01e817e83b70b0423281268303024439b417b8bce18c20abc76900531c8c33f40078002055c00381bf0052055c0038179000205ec5b082a31bda377c0c081e3164a07e45a64181830607220bdc157169e05ec1068b4c82f700a40ab8b4f02f2086c10c848e8053001c5ab8157169e0bbc0bd8b6106b606045a6830b16b21d5c014418389d61a020c0c157169e05ec1068b6082f7055c5a7830d0d562d320abc001168a07cc58f803502ae060c0b5818105de0c345a6817b01121a3c3b6869f03a2149c2948b6b09722db20c0c1db169a06045b841db82ae060c0bc81db03ba007c049852f0a6e2c945b6822f169506060ab83710302162c5b6822316960a8c1a9418182ae0dc40c041f382f2060c0f983e906ea2d3225cc5830fd50dd60ab81790972060c1ba8157030605e41108b4b04520a8c5b684ef0336003405141f382ae060c0008b4502d60bbc1868b4d00521a3c3b6869f03e62dac29381d1010a022c1bac375164907ce0ab830d169a060c0bc81f30973005c0478b25045208845b68b4b09de0a8c0cd41f386ea07cc59243758dba028a0f9c22916da160c2a8418d8d3a))) (q (q (ReplayFast.packedGroup 6 0x4e23bec66d0ef939f60568bc493af0ecc20949d588e60ffa4d2c53f134a0fea4e8c077021a27324e7c0490745272e226813c939311ac28c82ed0c2124ae22983951cbd1fa6033819a8fcb0eb4396472b88d60b9c39a4673887e19ca046c9d1139e114c39589c913ae02344ea8e7713951af61a886368ce71c7438687190bea1c2c0848105058603a433986bc8e6b177439a408d925639f42ee808d08d61f943f487349d6717743174eb18886112c09f4eaf8d96002a495c08d01ee24aa4e9c14913a5399e28984ac93a70d1c0b04773814a03143b9841892570234495872b1392274c4e789d71cce01f44e5855108460e8c29f83951b0939a6374870d1cd1399e4e889d313ae1cac4e489cf08a6121438d86f30e3202f404689cb084639dc29f83951cce275420083fb139a030423a80fd02b9273623582ed027d1cae04689d10e5602044e64e798502374c1444e739cf210ba736c6fb0e3d388621e8406939b273c4eb808d08d2114c49589cb090a1c6438e81290e1a39cc75789d50b8639941c98e2107c20f9420d84f7139a17c405683eb0876101a710c3b31c4239b2757c71b1b76023428b82e70e7139e61c983e49c970d140a48e509c2f043472547e787f215f23f1c23f0af91cae4e889cf13a639e44ea8453090a1c74386871b0c86023423487e70fc6275c32085c31cca272c2a8853f072e365c3108627083e186430a861707660c6c70b86c70be213e43954ead8816102421e8e7f88ea057273cc08d0102274422984850e3636ec04684690a3a39fc21683931cf20f9474fc3b3083d39fe04685b905ce0b1273cc9d313ae272c29f855113a2114c242871b1b7639cc73c8d969cfb0b9c0464e7993a2114c0468e790c0217f439cc7391b8139e604682e7075d39ce07b808c9cb701840e04e3f80e639f2717cdf9086138b632884f9092123167168620811b23140468459139d023604689ce8ea31ba41e5408d93ae023449589d1118a1d440808e3f0a52038c242871b0e4a36ec321866d085a38bc72d89c9072a272a72dc16902b6025c74f80cb139a029420d8e789c7f16e42e189d5136f14644db475193a21d444954e3b85ca391a4dbc2e51ce51d464628073139226dc3a889d50a3601b42428e651b8e1c6438e8393023a02f4094870d07c617d420d843b1d3227323a8c8c500e6272428d806d08ce0b944e884850e321c6c0948dbb085a1d441c9841b07ca27344e580ad1cd926de28d85b90b86275423386d785ca0b12294c5290861023604681691c7d02364e8808d12550ebe233851d0589023646289d7090a1c6c38e8b570dd2190c38c86d71c76274c23d81690202048407180e501ce3ab44e4808d02b639fc72d408d817a10943f387e3062e38bc19485bf0b8e10ac4db83cb078e18640a484fb075e1b84312815d011a14940034ead8e36190c379816908ce14742ee860f0b7238bc0ad89cb012e3aae29f8ea987fe269623986208daf27444eb8169118a121438e870d0dae27543208dc70ece04744d28ea7859631c236bc8c5090a1c6c6dd8073139205a4233851d05ca1774125860f0dae31342dc811d08611ce6233844b089a0f9439c860e9d4b0c1c3274ea3887a049a750c5330b453a7e05780ca9d3b02ac0ae4e9b8ab6102274cc1010e5b02b43964e978c6218bc19a855702c6102474ac6fb0d1138662dc8e189d2708fc2bd4e9185ca183a747c43f0be93a3628e819e9d1714742ee86108bc7178c12e85b68e2b1c543984e899b7610b20abce7102ae388a743c15d08ee188272ac49f0ba516ae1e585ab085904460888e549d0b39c40ab8db09d0714ec3104e81887a0f1a73fc03f0146005c0414e7d88be14041e583c9087a10ec090842b0be1388e15f8e229cf70ae415b4e798766105273bc3951cc9391e2ee8e469cdb0eac1d98e6c9ceb066c0e04e738c72067a39cc5b90e7139c608182bf024d38ee46282b905b238ea737c3ad080d38c637887308ea3119c3a883e707261124718842c9cdb38a44e64e6b808a0e8a734c5c31b71399e12586d7169d1ce61c9842c8227044c39c4e658b8636f66d68dbd0859398e37a87049cc306440e14e5f885e36ec38d84848cb319643a54e3f93ae272c4e985510c8238fa72ec53f0af11d4e233851d0ea60f9272dc9cb13ae274c2a8853f167539661a2815e9caf13dc3074e5584b60382720c3ad081537d622c85c3086214dc6dd843f1be938a61f584069b9711d42034dc78b8612146de84308eff13bc0cd477585f21b823b7c9e10d75001e32884908003001c00082828edb0ec424845298a5204820d7c197035d0f161e285f08ecf170c6d843c588760f123b2c5010bf51d7e05e871909091d661f584048eab13dc0e447538892183a3a8c51d07c5198632586608e9f177c307474987660f7a3a1c5b90c411d06031844e8e73044401347358c7238a2396c47d1c81076625d81d88e5311ec3ac472188f61c8234dc45f0d3512e631c84b88e4705e46e3470788361c1a0bfc4c102fd1c5e25887548daf08ec6e5416188fe058212ac17104a9094e0b8825284af05c412b425182e209420e8c16f03a10e6e1c4839a873b0e241ce417d82d605f2203c47d080d10c62128430885b1094216448788f6121a0b2c47f02c9057623f815c82c711fc0b1440b88fa102a202c47d0809102623e840881b3) (ReplayFast.packedGroup 6 0x279e0a483451c4d19ce0468467088a0c941a6863106f6279c33987d78faa249a339c6731b591f560808dad0e36190c3798719017a26d43ea87d70b8639946e3803b01ca35124f3c445069a18dc2ab8dad0e3e1d1c4ff89e70de314fc11f85788a1b143428a84ac8cab195400545758156058a08dc08d05ba046c2ba466f8c76387a2bac8cb13da36a438e870d0e36190c4f98ec50aea19bc37889bf1c060cbc1b986c88de31864310853f13c519be46589ad1b6219bc4f84575865e24cc4f68da90b721bc42ba89f116be26b46bbce031aed1bc62dc832f126627b46d4837b06e61bc44d686c91aed396614282591aef1a6c4df46f18ce618ec4f8411b811a3b1416e811b11a627e46d6871d0e1a24ec3788d771d8626d46d88e8b13fd35de49d83731cb235dc4da4e599b6218ec4ff46f1865e27e46d6893b0b721bc44da8e591d853b1e157819d05053b0e7018e8d8d36271a72cc93b13f20dcc6bbc32f0d361b244e346f18de2387c4ff8b5f857e19cc1b783491a8d1bc61bd863b13fe19ce38e870d057e176c71184f71d9919be28e8ec68237023476282dd077e046c46688a90cde2304339817b869e05ea371c6db0dc519ce1df808d115236b438d8dbb08f610943788d3d085a10c401d8719017a023431d88d10156057421e8672935712442e6839a8de3170c31d88d08cdf36b438c80bd0e361e1c3c1808d02120ddc468863b0bba183428485b9118634f472c4377821236b438e870d0e3202f438d847b084a170c73285db1a7a2d7c2f8870b02be02b405484b509f20d143378ec90c2a185c378411b811a3b1416e811b06ee0cbc49a89ab1d1a0d3c1bf8ec3020208e41df80ab01a2199433380bd1aed3b0e1a78935020202ac761811d08621bfc05e8163068e380c4e04ec39a9a2f9405d84110c653a3604689ab126a04041b9808d065e3a34342864313ca14fc76186209d1b023419780ab02ba05247464ec38c323a3636489c0969300a409349ab8b72170c4fb85df0c7618321bbc11b011a3b146d6871b0c860ddc4d58b4918a30234197834f1d192d266d6871b0e3202f41df89eb820239fa4d5c2dd0b72170c4d58c51127126ae2e185b91b5a1c745ab8ec505ba15ac080832f0aea26aa1bbcdad0e36190c08d808d06ee0dcc4f58b491272170c746ce8d0c4214fc4974e8d8c321b2449449eb811a0ddc6d6871b0e3202f408d8ec505ba0efc0808b4913d639fe69e8e9c8cbf0c2432f4d89815a39fc20449eb820236b438e8b570b72170c74689eb1b120482746c5b9020236b438e8b5702463626071828519d309640c4c69b1389046e0468ec505ba046c67487ef0fe626bc08189351b123a2c0c489f69ce714743084d898b72170c70f89f699d3046c04682dd1b5a1c743868ce9124e1d9c745893899d336b438d86431b761bcc38c80bd0236023476282dd02023a2c674842d08620e2401d80e50ff639ca6bbc15d1a7b11dc0a48ec88ff736b438d8dbb08620394216803b0712040438e870d0c861bcc38c80bd0ece1fea674c32f020236b438e8b570ad616e42e189ab935627ac09080e308560a242a889e7000a14fc6c449eb9b5a1c6405e812913d6040438d8dbb1aee13dc67449ab8b7236b438e8b570246038c2158289000a35222bac5b91d19046e762808d02361fbc3f989af020624d431d89f70b86062615f8e850a6e36c403880e50ec21d8c05e86f30c8626ac4f2411b811a3b1416e8dad0e321c6c05e81890aea046c49382bf0c7624e208dcdbb0862046c072842d00760e2432186f3169234f4739c7d51a8b26ac4d44d3d9b7610c408d80e5085a00ec1c486430de60afc3fdc7fb1356279a5afcb5f02c526ae29f86270c4211dc239861902ba0ffc18d808701523a922bacdad0e3a1c34046837306f62d242ba89270ece24e22bacdad0e3636ec21683930e3a2d5c3868719025202f4080812700da15d44d985fb0bea13dc21d83e51d320ecc4d545759b5a1c745ab8101024e01b438d8dbb085a0e4c38f87470e1a1c6409480bd077e1d9c4f583e509ee145469e85d30b6218dc2ab85750a7e279a69ecd0d1a8a03145afc34502ba11dc7644b498c7602320c4c08d1d8a0b742e18d3d031218ec4d941898b8616e46d6871d16ae1c6c6dd8719025202f41b983771d8a0b74081863b127227ac0c484f719d20484071842b051206d40d1800107aa2d7c1488b4899d336b438c80bd0e3e1d1c38d86f313ce14fc761857c8313040c2e185b90ad635dc09080e308560a240c4818b073e0f940d0855119d2279a6bbc06d023a39ca4f5c3ab07663a644f54ce98a7e35dc1488ce89d9f02b40654d3f815a057269ec5c30b7236b438f87470e3a2d5c1bd83770c7626cc0818939024610ac76784f71a7a187c3f14d3d9a7a0f5469f4ecf8e3a2d5c081812301c60a240c58189024e01b438c8129017a3b3421d8e9913d60ecc1cf83e49d9b1c745ab87190d6a040c091812701c601b414281c7049a064414a4ecb869e18c2764c6431b7610b421886230c4200ec18d853f0a761b1c36d839a9d8f177431d86109d8b3b14465845f13d93b1622c845311993b0e06380c51cfe0ffa36fcda70dbe1a62760c519033d3afe2b3856509593af63b886209cc710b473184009d7718643704e219c420572744ce890d093ae6346876a9d6f1fb42424eb585c6)) (q (ReplayFast.packedGroup 6 0x5925a9c3951cc52c8e0628bcc93fb08046e8820893f7036c08a43db88ba0f6a025c04b073d13a60398e3887b7115c2328914879f0f6c1e7844e89cf13a4273844e9233246422f8b00863f1bcc1ff418d82fa063418f49ef96da36a24f5c103024527a61ca842e93bf12242fa41f182022532026c1f1009927661218208919f115c2e18e2e91930f0c64747f996f22c8c0638bba8fef0cfc394836086ef04241bb47f381760d240558bf48fdf170c2fa44eb89d6066a3c1c093004d19ee27b82390af917de11f80d08a6f38c428345259d2a102a1f8c5b90e1a36c20efc09103bd0dd608085748237134c2e9400b86ea0234762811b00160d3c2f383f1119e22a431e8e030c6a230c2b1852511910fc62f3808d069e0fc44fa89350c7a380c31a89c10ac627a4292c0bb015a0d1c5fa43f187e224cc4f7863d1aed0fc62f3834f07e2149449b43f187e227f431e8ec287e3179c1a783f10a4b18f4318444185a22d7a1f8c101084a11ec1a787f70ff227ec2e18e651b5a1c6438d80bd1b76190c21880e701ca0cbc36489c3029218640ae86e10c42029c05680a90a4a0fd4757400b8016232c46688a91182005e08487831b59002e0058935126624ec49c86c1124d002e762847f0202002c00b89ed13f226bc4ed89f70783109415f85db00e6170c09386790cf600a43858dbb0ed210b41e085f6802f002c0808ec5002e27c44ec83f11359005e08089eb0c7a005c67489df136a27fc1f8c073057e38e200bc63d02020c941a6863306260c442af8563049a077c00b800f010610742428b530e3201cc05e8377134d002e080847f1d8a0efc62887ef0fe627d44f689f9135e27dc21282bf0bb6170c29b80e701ca2f844e081490c32392c34286871b761bb43868b57088210b42fb812700ae1c1c25a84db13d214141f8871300152f86197863d069a18cc1888563017602ac1a48be104d62fca628cd3d135a27bc6288189137d34f64f58c511a7a271c0c489b49a7b18f4674c2dd0202121438c871d017a1c346a2876713460524197824902be0cd41bf4c518c7a0c941a682dd16bf09241bf49eb93fa26c44fd86c18ece08346d64375811a3b1436088cd11521d7c1ba49e78e4a19b406849d38c7e195a3ebc3f901951b0604687d7011a18ec2ee811b137a1b043d387a9126e0ba428c819f0b9e1744355862e8d83023428486c113da27644d689d3137d1b0604685090d82277616189ae8d83023428489dd0a120b8431d86c11c961a1405e86430e3236b43fa87f113f218641248519033e16e42e785d10c421aac75046c1938236b438c80bd0d8127764e189f513ba274e72580bd0e32120a4dec4670c761774498c2e11ce5231e3458dac8fcb1c64371c1090dc506263af8e4a823706240468ec5119a27b44fc811b13b624d43f289af119a27e403989ed1d8a1f5c4fb85c30a0216ac1ca89e48fcb01cc04687fb0fca27da3fdc5c31d091f9628489c11c961f7634486690d9708fc236c0ab01a10626046811b031211b422286ca8f0f0c6c31246cb8c7618c42b5836f047e108c69446c182020ddc161c69b1345062623d811b1d8a02340c487dd0f0e231c46588d3115239dc28084251b5a170c38c871b0e3a02f409486430e1a17ec2f8843f0bb61f9446087e11186052430c82c302ba188437086c1014e14d436547e1869e0c9436447dd811a046c76287dd0fc224cc4ec8da9020201cc280871d0e1a1ba45ab82d10792048421d80e3065e17c42dc8e588fc33b1408d8dad0e3a1c343748b571c7e277c4968dad0e3a1c343748b571c7e1c6c38c85c3017a27aa3eec7dd13b226b40abc0730a02055a3eecdad0e3a1c343748b570fba38fc4ef47dd8e1a1d9c4d380731cd10626046811b1d8a062446588a911a236b438c80bd06eb18ec2ee85091186392c76588c0831302341ba834f0fae24e419786c903111f5e1a785e70c7618c21bac08d06ea24e44d987d59b5204043c1c7190dc702f41bbc3490ae90dd66d487190e3a02f409486e90bba18ec174860d0c2213dc1ba87a70f5224b403983c90a160eb439d89310aca18ba1bac69b0202131428485dd0c7626e43f087dd0fca173c4de8ebf0c5d073611f8d0e8237046c2338447088a0efc762808d05ba0ddc3f988cd13da27e44fb85c3126a1e0c4d7834f056e0acc0c8824d047e02ac0e6837513810736080847f084a18640a4834702ba1a1434486c51b76190c37686a7060a10c42168621046e073429380e70a7e14ec2ad86e307351e0e2e183bf1b621d843b18d3d0ce702f46d54377811a3b1416e837702350dd6223844506960dd21bbc08d08ce111c22283bf0ce6232c46988a911a236b438c80bd0d4a0ddc1a782b7032202ac11f87d713a6230a1bbc7870f060ddc4604673811a119c22384450ce60d3c15b82b303221f544998da90e321a9434d80ab047e26fc3ebc325062618dc0e5855704691f566d6871b0c861f543eb893b0b8631423ebcdad0e361c6405e83bf0202096474685c31cfd1f5667489388ce702342338673135a24cc4f88da9057e176c38e870d1c4636c427b85b9065e2d7c1bd8ecc8ce7119c6d6871d0e1a1f5433985b90ff636c43eb47fb93fe24e43fd89b28fab36b438e870d0e3202f46a287d512761d9c49347d59b5a1c743868719017a1f543b389e7138d351649c89b3138a) (ReplayFast.packedGroup 6 0x4042328db516de2a1472583450d0e1c3435b85f5052616e412682dd050936d60718df515fd2dbe1978a43069a0c4412682bf0bb604041bb834916dd33a66da8f7b08ba121438c871b017a36ec67480e31c0e245c0bf8f7d14fd33a67c3817f11ea3e3c48b425b85920cbc1218185035e0a0410189d904b602446744f8f88ba1214212870f0b863e2a7c3cf8702fe1a6c53f4f8788ba1214212870f0b863e2c164832f0bd60d3c0bf8f8713863e36121837c9f171c6c321871908fe052430c86e11f130fd43104f878592002c12181851e9e0a2424a84cb1e5d36d67bd845d090a1c745ab8db501c6371c48b8a3f057e386a6dac2dd1b693e1634d8a0c9b6b11742428719017a36d41bb8a3e9b6b0cbc22e84850e3202f473b8db51f070ddc4714db58bd61b0451389b1048606147a78e79092636d47388f8180c2066a7bdcb0b133e3dec4918f8102ce2c141978db708d22b7c4e78395084632227c0ca4b08ba121438c80bd1c962a347bfc34d064a0c4c0b380f705be3b844e5837d012218dc0f487369ef72c2c6d48719017a1ad47bd8a4b02fe2a347bec3471c4d3dee08085db057e392c5468325069a0c44126834905253de60b982809eef05247b94f7588ca049c2fc806d09ee071a7b9c0ab02c1340e5b48da8939f273c68183a29ee3052418c830a83f30c640fc46598ab63dbc32c8e5c9edf156c5f04f6d9c160d8a7b5c00d001e02d27b4c0ab068238040b14e1586ca38541494f67867e04041608e851b621d843b580bd0daa058c0628364824b061408185db0e1a1adc0928db10526038c2dc824d050d30666ca8c1908563612313c53f0c4d3d9623282c10bf13d8e1fc8d1a987f31a463382f3187d3d86791893a8cf706fc33d81c49a6b03dc7ac4d2f81420ccc681c0fb02b533d667a8d031a6a0bd46ab4cf59a5e33f41788cf49a5f0bfc1798d2e9ebf0e442274f5d800a072270bc4471c2d038612f810b01c1272e22289ca9eb705e40ba82b49a73131c1cf46ed9a0e34e417a8d668bf7109437645f38be610d42fd4ebb82923aea79dc4571e751eb614482810b66098a3d5c7ab0f5a009a03cc10d00f204ea7acc0811d693d4622e84850e363cce32186f30b86371c0718f469e4714fc49b41258206176c232870d16ae1adc3778125052e13dc0368191030a070a742c4651d0939de22d8e768ecb116c3b2430b86820c2a764c2e91e6539c616e8f229ccb0cb47644e23896e05f248cc3db12311c3e2298e648d930d4436446ef88ca388a214c4651ce1036621480d8884f109c37745af884e1c3a1f9c4270b5d0e361c683f287630e2c1d84edd80d63b72774c05f1dd105fe1a88f5082d705ac0bf4e5f88a6397a726c2611c993d5e32d81609eab120c38f87470af93d4e12486ab8c7a0dfa2f0c5e10d5618ca202c3ad080910e605e847f0c32172c0a484390dc13d4619486c887d3179c1f44f4f85120a042d985d29e9b01cc2fb4e6f87d639ba7a5c39108d63d262ee844e963f0c645b64359963e0d5c1ac8c4c9e8f18843138473062e0ffc7a2c09702b53d0e192834d06211a4e07b86929e83170c6d14f3f865a0e1279ec2eb0bba18ec7754f3b8b862312337c2eb08d619ba79cc0811e693cde07b815a9b1f3634690856f1b1d3cd61c7839108d20f92799c2490a32071a798c24907093cbe76b82029e5b11a41c783910a3636ca795c3911e4b179c792431f87d60c7c6d64f2987221a72793c46b0722177c792c10f089d3c8e0c2824303913c86429839510ad3c7e193818505053c7631c8eb29e373b6c31748c5918a10c23a4c41b0e91399e2858e669b8f11746e34f19815a058a78bc47716953c560248f13899a0e7a788c06d01a53c3e057898c9e1b05e40bb8314809b02440264f0b8b6e12b2322c5ad0c893c2639483649e0f069c15b42ab855603a2782c65d1b4d3c0e2d682569c4f05247134f0181d20aac397465d8cba1a5a129c6c70d5e094a138c2711dff053c1004efd81aa1924128427b8d3209ec2a14efb8a4615123bac2f70ee93be607b81689def01540ca4ef58ae23bce26c85049de315ac76d4eef8126050a776c0f7027d3bae23586109dd304b44fd4ee7805e369a105c52d03d6082a772c4bd1dc6378c2a24e1f89b212dc70f8ee3806a369a770c16702b53b7e056875f02c13b76226862f0c6213bc156819a9db714ac2a64ed98846104a5a9c45516a5182626184cb0c113b5e0ee81e30122082276ac5130c1d0f6602284c707b20e92769c7470e3d3b461448ecb81ba098a4efc45d13bd2dfe01c803d006a2dfa764c2dd1d8b090c1bf4d0585ea3412761c66d0e493abe061875f02b93a5617f8c4a9d1714bc0ee4e7f80ee009a3f4c4ef0fd1398e22e84849cc303145e7473388be01cc2428b691ce116a639985048b4716a420885a29cb338c42824e51894212942b44e3f892a15a214ac19b0bca13bc31b417182da05c414a431f863e1c6a717c4650245055e23281569893083c10e8c48986b085461a45a78c32188a237c41b0ac6169a1f6c46f07d60fb4385849100ae0ec270fc5051bf31c4c34c4dab8d0a392a6bbc44708960f92463c8c71ca1351627b8e609a7b13441f24ce98142009a628c191052d2fce208841e97c30fac20441f1820607c25bcc2430aa12d7e2e18b5e96db14fc30c862496bf37e421645258a4a)))) (q (q (q (ReplayFast.packedGroup 6 0xb7415f85db08ca0cbc1a1863d0c32040c3e387c51a862c542d484db162e1ddc6d886210ec21da42a086b50e1600a4149829709c6093c3ba812700e60fb21b6c46f0706095e37282570c7a0d341b68fa08d5f1b8c3b045bb8996174a1b6c5630fe5095e12b892106da2a222d4c2bf0bb61c3435b8db1052616e4126828486db0d1415f81090bb6092416e8e4b0d0e1c345ab86b718a23dd212bc10908fe095c47983450292186405581650d0a2dbc48a42578b520afc23281090bb618f44e08f97066a0db41bb831b0d0e1b1c3868b570d6e1abc6d88e1b052616ec06b82568b530afc23281090b52392c343870d16ae1bbc09386ab89ee17860368e7086db0cbc1b645a98c3205241a2810908fe02ac0b2868516de27b21b6cd4306da31fa237c3830dca11bc281ce091291136e2e1898e88df0e0c23788e10dca0b2419786ab048e2332237c3830dca11bc23c8e0905ba0404512807308ca136c0938679017a0cbc7c844db865e11fc15c85a904920ae41978e9e88df0e0c372846f08f33824523446f865e0e0c372846f08f2170c51e82c90fc2140a23cc32f09b611e419782c90a070d3c31e85e70d56351c31a8d43048e3a2c67c82f3138111e650586190c7a140c16e8a0b029211fc58a84790d1a3e42281c3eb0e0e28da26dc32f0fc20b7440788130c7a3a7c1a685031f42354c2c3858d088a11242f084d107bd11be15c832f07061b9426d846f05720cbc23f85a994163e440a486190d0a2dbc51e44db85720cbc37283b184923a7a02bc4db00ae0ec42d448b5892e098a1c1c3830dca2bec7ce845d090a22fc19785db1f4622a4123871d0e1a17d415c8719025218f445a8e9f1d4218644564fa38b8622da750c71d0e1a1c6c32185f10c4213dc7504fa1869a18ca45ac5570ac622d46df8be09f3f0ae47a94f9d9b521c7438686ef1b6211742ed832f057e13dc2dc824905ba3b3230ec61d03913e4e31e8ca89f1f18f47014f7b848e1aaa7b0c2c90d570d3c355438387061b92704c34f04920cbc16486aa8faf0cbc0c2825b02ee080a2a4c5490959187672d808288df0d3c7a94383870611bc7ca894688df11bc1c18f9508ba250446285c3129d0e0e23783830c3a0cbc70487d68c3b0cbc30e87d788ba121438e8b570e3202f451188df00e6040409382b91f210e0e23783830fae0b247b047d788de0e0c19787d7128a3d823ebc3830fae3d8622e84850e3204a405e8f931cee3e3c5014383865e3d841648f7b02b6060631e834d0c660e0c189824703013dee22e84850e3a1c3438c8129017a0ae41bc8f7b0a06170c2ea85f49ec30cbc7b08f9b8c7a0d341c0446f88de3e561648f51865e1f5c4a24e09859225161a78e088c3b0b2430e47d785920cbc30ec34f0c7a0dfc123800a88df25143eb843f0baa11742428719017a0cbc7ca845d090a1c6409480bd0e360cbc23d863d1f2631fc2818f510c3a11bc5b789270292268a3ebc45d090a1c6405e8945065e1f5c7ca4f9985ba0df23ebc63d08ba121438e870d0e3204a405e832f1f2632642e1841b0bea0ae41c08335069a1f5a4a2c32f08ba121438c80bd128a3e5421f85d508ba121438c8129017a0cbc7cc8f939ef63e4a7ccc00b08df11bc4558f8f0c7a140c46a446f848e18f4281851b1ce211bc0368e389f2f18f47324e318c2e38c24a2c45d090a1c6405e832f128a3e5646f894705ba3e461248f531d3e3e224a2c32f128a3e4422e84850e3202f47c9c32f11ce253c7c482dd1ea53e2619a8e271f113e46197894508ba121438c8129017a3dee31e834d0c66239c4a785570ac604046c48a3a928b1174242871d0e1a170c2fa85f109ee002c7bd824708df0ae431e846f06fe0cd43ebc70f1b8e170c22e84850e4a19b438d86430e3202f47c48f8f0c3222ac4a28621023a02bc3eb4f89927a0dd446a4f7b88ba121438e870d0b8617d415c8f6180163c1e1238e9f8c7a0d341bf4de7808e06140514abd857e040c4f747cb902a205c01346e58dca1f2c55e4dbd87ca3a7c1f14afb88ba1f963f284848f971b9455a896d0bd619043e58afb143536ce16b813e95f7380c52c8f8f155d1f2e3728afb156a1f2c22e8a97118a2aba3e5c6e50f962bee2e18aae8f971f2c3728ab512da0424557842508d2176c22e847b090a1c3c38c871d07261c2c38683ab0be213dc6d947cb8dca240455e86e512da2ad46d48719017a1f2c50d817f1efa29623e5c6c1155d1b967bd87cb0dca2bec4cb4ce982ce03dc6f34afb88ba059c4c885c3118a34d44bd42d38bce0d3c08782d302ce226409c46e582ce03dc19782df0272272c372810f069e2266783837c8dcb03dc0b3847f1efe22645218a850bb604240a48619068a2bfc212845716de1a143728165075602947ac8423015a105457d4b6f8c8636ec22b85c3085a3e242fd48c5872a36f244cc45d1efe121438c80bd06ee28347c78a3e8f97226445d88c51296265c7bd8465090a1c6c0bf895d0c32179c1a787cd0f9626443218dbb0b86381c31080e30a66096c7b048c5932e22ec7bd86c113212266674891d1ef62dbc164832f08ca226444d834f0bce05fc54286191f22038c07d80f315fe170c4628533035e27d40138185013e27627c8c5e7069e0b241978899113627d412d818505123e1e2658db59db618da5b7c91d1ef6290c15f85db065e) (ReplayFast.packedGroup 6 0x2c5469a81b515ba108c2808d8e8b572c0c2dc8d3508ae2b741ca85010b55125e20c85890829028e04787c6803f00a416f832f00520d542f580f719d23b8431e86e51efe0b4c5b78bd9050a0a2458a888f0a7e00fc0da80a3003e098c24b839f0102108c6ec8c1915a12f662f580f719d23b845b7888f0bd616ec29f803f01ee028c00f889f036a02042118dd913b52dbe45a81b1113d22d601f801f0486028a44fcf4f116a0a02447c077030a3d3c73c84931ce91fce23f81490c322dba3ebc1eb0aa11f1e02e80b48cf30b7461943b187ae0f547ae430587460e841d38045098e0722138c39511e1093e0398b4080530b7401441cd823a2cfa014c0290cf200a4490835504ae0cbc18285b913f2073413883b116f2093c0a78370849f22842b585eb049d0736407817f148e0afc0e68373047e0d24685427186aa095c2b5876900520c1419789210b7227e43e382710763291c1d880e309c509c62b5834f0bce36d40c78283051209c45ec8a888f8f2de40c285299da20a0a182c0290cf200a41aa8257060a0cbc44f88a10ad617ac40789f9030a14a41b88203029e02843f08e790502140c0e0830d052914a62dd87d705110c16014835504ae0f6c19789211606040445085eb15120c1452385290cf3090c4fc461d811e02d2294c5e7069e15ac1aa8b790016061412780e3029e14a41b8806d1b6a130c0e4424f830a0d3c12785bb0511140e30e807b03910c166d88eb91c95093e12187c683bb052430c8304805319e40ee832f0b86224444789150b72093c014853f0ad60d5416e87d70fe60b741978c1b0a0628f23ebc0fb01e60cbc2a882431e3e0614407827103a614b4013854d09861f5a407c34d06f919e60ee85c3065e16e4127802906aa33d433c87f3829e203a33cc24f005207742dc85c319ea0b74197853f01c631b43f9867913d933d616e8a7d065e15ac2a88769048606141418ecb16f209c41a78bd99ba20d1c055823f17b12de61a7837c93b3115c703480f80160dc60c289d883bb093c0a8824f005214fc2b580e303ba0dc46e182dd07b60cc4121837d069e0d3431687f31a1a35442b885f30ec636ec3218e070c42186453e437185ba0cbc1c28b791b45077616e824f005214fc2b580e30bd616ec55e832f04ea07741a7834d0fe6353c1b8880e83bb0df4188824303ba33d44e047f38fe6379c30c8f3b1479379e3f982bf0c323cec48a4dd3815608fc0674dc38aa232826a9c4611b71351e01e84c10dbe0e72684c52d0a99127624e854c99e314b40f14c479682398462e402986aa00a2619c2430709306e1a58dc304b23b1a5f2c61f1b392ebe222844705652c5e0568406962b07fc2a84abd892a128c2e9425b9bce3d3c73c82810382125c1518262849f0b74127825b065e0d543e2c2890e6f061400544e3830a0a22127c2dd0bd60cbc27185bb04b60d5412b853f0e6e306c6b787c506de093c177831104e63d3c66c84af00721d5c6d3424f8bd616ec29f8d6f1a9e093c47987f3023a179c5ba8d970c6a39940d3841f08223a2c6788c030442342239bc5eb065e138c2dd825b06aa0dcc1bd800b0e6e0c44189817904e6374c12f81d31e9e082424c80a1004e1f5e72d8e708e6f0d54271825b0bd60cbc1bd800b0b7606142a0cf4f06db0db410144db83823e040e4436d892a3b5a12dc2dd06aa095c29f84e304b60cbc3eb425b86da096c192834d02b60c4c1be809103d2028c023828884b7138c1aa82570a7e0db42a083db04b6245447984250b86186426d86210ef61bdc21683f7175e1cdc40788cd03ea0a2239bc3311199096e65085c3111e224463682bf147a27b41a785e704b515062a8833102b607fc144436d8bd6138c1aa82570a7e0cbc0ad85bb146e0db41a6831106260df46e981e9012211bc39b803f0c6e11146de854086db17ac2dd85b9101e0dc41b6824311990db62f585bb0a7e31b415f8c11023a2cec0d38abd06da1fca55ecc3319060abc1398f4f048612540ee821f188d203e29f837d101e31b251bc4d1131701241cf45bb8ed216ea153c1011a7d0a9615382a5089d1dbe3b786c68f8b08fc695424f9b020bcc6848e65049e1f12407c335069e1fcc30c86210ee202f47138e4b11c11fce47982bf1415136e30c84db1d791f163e288cc8faf0e140ad8ca303fa15423e3c5e70fad1f1615f89ae8ed3125c251854c8cf30d3c7c645418846324a281c2bf18d9138e1aa856b0051136e23f8eba8707115c2308ad080531b9401482570706136c45f84db08ba038c55e8f95129d136e26d80e309c611740718abc89c7371c45b44db81c63e546e38946870722e4281899b057e176c07188cf131d095e1c18afb04ae0e0a1d8c2bf021238bc33c80bd1c962a221c1c0290dca0e0c1d884db11ce0ec40718dc711bd136e7ca86e488df024405143b188de0c9422e80e31b521c745ab8e1b05720ec223cc1d3062511be22e80e31b521c745ab8e1b0e3202f4237832f1f123e7a237cda908ba038c38e8b571c360ae47a843838dca0e0c70488e0870700a437283830c7a3e842b180bb015605445e743ed817a15d21c1c4791c12282c1b6c619029211fc51e834716de1a14713424f8bce3a2c31a40298dca0e0c237836d133622e40148325057e18f41a68fa10622158c4c580bb015e2f944c7826b0b86301a014c99b12b6)) (q (ReplayFast.packedGroup 6 0x1c946dd86d501ea23c44ec80e302220d0411d836506c60ae418b815b1186027c122825b06b103d622e84850e4a1b5438c86c3017a03d20fcc03b0c9d04967b888f281eb052419d8319119d03ae2f583550c8203ac22b85c3195216ec651812504a20f0407a82c103f229bc2448a048783170c22b8b110a7e007c242870f09123e2c50642519f22170c22b8b110a7e007c242870f1f1634f447a41258bd60d5432080eb0b8632a42dd8ca308ae11fc177812514fe0ca475382c1020237d463880e301ce039413b826b02b630ac6328a370d7612f4647868f0d2e19242e6825107820e6a753c05b11b529fe09285eb06aa190407585c3195216ec65184570a7e007c2448c3311c504962f583550c82380a075c1251d4e03ac07a82c103f229b207ac8db01ea23b2075c5eb06aa190453f853f194615443b48f6f05820404232801f090a061438e8e3918562d5c01786bb1c5e1a5433a80eb01aa035c1318c649d4f04942f583550c823a9c7c8cf911a7a23b44878b5f82920cec18c8b5e9f2324444478a709d4f04942f583550c8229fc29f8ca30aa20ccc63f83191a7a23c253fca7f111e245a69ec2c11d4d04962f583550c82380c69e832907b624345738a2d0582121419f89e30e3a1ca409283649a7b17ac1aa86411c0634f429f8ca30aa20c9c00f845d090a1c6438d871d0e4a326405e86b50de62d5c36a8f890582040471780e302b60614211809718560efc6a384009f13237c5b7c5db057a0cfc0848b6e9a7b30cc48b4125847204925afc7211a79233e30c830302c2083c1b147618daa0d8a02dc5c308ae109423f85db057a0cfc0848e5b16be233c3b08389007602f435a870b1b5e058c0b8805a8ce319c40744f818a7e26c2247c2cd091d3dd605d8bce9edf237c07a88f09d1f13046d3465b8aae1af20afc65b02bd38061a08d0c9bfb08ec1b140f5857a03d26d5c3190c323db43114d3d847a0d8a686c241015a3d5a236c23b08d92f7636987ed09051ae62ed810905263adc35c44898912396a51ece031ede190250cc4371d1d1036206844e913f189423983fa8e130d046f74705857a0b0447346f982920cec76f4461867e118237ac45d057a1fda357c5630d79138e1ca8f6887d319b438443c585c6138a00fc6af07d2007c2dc8705078a0ae415e8a3d0df203dc53e814906160c5c27189ec878b1c141e28a7d0dea0fa2382c01f07d2170c38282bd148e1abc1f4801f0e0a170c15c80f70b7234340a4830b062e138c4fc4705803e170c1f487051cc2291a3f3c2e305091c1600f85c307d2380468643c587d239845ee8dfd003f0fa473a801f147a007c3f38a2507d20e547b483c50e0a13dc28086691486286415c83e9015608ec068806d135e091478c401f87d22f7400f8a7d0deb3dc4581401f87d208ec1f487e717ba007c44f8d3d072a3da41e286ff0e0a1c2428080bd0cd21bd436a8363062e02ac0b080cf08ea052404b83fb13822a1429986ea9a7b2b747b88a628fcf0fa469e8dab057a37f43578dab05720fa469e82bd010203dc6e080fd1d6211a41a080ab0476058c34286891b7619a43a387e7147a3da622b842c8fcf0e4c1f284f70a36290c3f380ce9e3306140e44dab9a7a0fa46d58e611bfb28f42e18a469b570fa450ccdab06822c5411d8a189b5710fc58a4d3d9ed21aba5eec1f30d5d2d465cc8b5101822f7250cc4371b9d1be62dc86e381ee0ca46fe446182123c621f4c6af003e17ac23080f707d2295c194808d0a8311a404082e3030a3ac47a782891cf234f21f4c01f15720fa450c8aad0fe636aa1f4c6af08c211a400f8ab9021e0b342f383e914ae2ab43f986850df21b8c21e8e330a812c5e199808c8dc7295c0a4889f02bd150658b8aa688c3007c55c8a9508c2150450c8aad072a170c21686e30dfd160e0ad80a30271150600f8a9508c22ae455683950b8610b41e285830a021ddc55a854102fe295a2a0c01f15722ab42e186af059a03dc2f582ef0c32188c310808d062e14cc0c282450a813dbe2c486bd8bce1af27b4c0f71ea10f1623083c49c170d4c318435f9c160d7a7a8c10f01020b5c6e04db3821e36ca700c23b1c012c5e1f58b169c0302ac0a4833b1c020582375c1851ea10f1621687051b761bac3b183c49b9f373c2fa4f6781520c227aec2591e3d3d4612282089e8f029410d4ea98de6190c7544ed183a60812763c09713a93af636883649d77027c0894eb989ee0712750c33309c5354e0398d529ba3179c31746af9ba21abc00f88ff02fe238473ac2bd1cc3042458a405b80b605140a3864f8c9e19d40744e5b8bb60af42fa4dd18d5e37444904e2d91c20af407a88f29bcf130c28f4dd9817a3dca6e8c6af11e6007c7b888fe9b8713f47164d51847a27d2686c17f1511342e2e18f6699eb0a242658f4e8d5f1abc619c2c11837040458a4c1983f227025ecc18501191abe00f8ab917b2286455685c30d5e36c25ecc17f003e2ae400f8a57113e389c34287f315592dbe0b18297042a0d9258ac23b1ed12b46280857a916b02cc7b7489f86820d1c52b488f858207e22d5c53f1e8d1276249849c805306fc0c181c8803f00a40b382df01ee0cbc00f83851dc233a445a85eb03623dfc169889e803f0cbc014816706aa17ac00f80f705be33a4770806d1efe18f416986e516de0df431685ab0512) (ReplayFast.packedGroup 6 0x2c0e98235030a33d4104423586aa17ac04b80a103da1f9c73c880b0a06009a038c1c702ce0d542e1807104ae2ba2038c1af064a071c57d82ef02ce05fc2e085c30b721174242871d16ae040438f87470e36190c3798719017a0d54516853f0e6e0b7414480e313de04842f7807300e215f41ce80c502b9071e0d7816708ba0e2c49184850e321c9438f80bd0d4a19b43a385e1064a0d3418981cb1c061af41bc837b0aae08fc055857b046a034427b819100da071a2f0c37711cd11c60568eac871706bc192816715ea36a438e870d071611c46d88a4108ba36a438e870d0dd236e46d88a2b069a0d542f5855505ba038c23f85598486002a23fc7371cf207240e0807b052911c61c5870308e20b742de85c5084a06bc192834d0622097c2dc838b0202059c57a8da90e3a2d5c38f87470e4a19b438c812906263c3422e847f0bc20afc2f785ed146a207c41088230e1622d474984df136a074c6ea8027015615640288f4d0ed917862dc832502ce0d5470d80e30f89135e6d68b0488e30ddc520438b82fe06be22e8f6f035d0dc61aa825712210b461a38b4a822303cc08841af82ce19540d788f908ba121438e870d0e36190c38c80bd11da1e4c3c783550a7e0b443f386210132026c23b86170c2a3a7421f8107020a370c2f842d18b8623c20d7c1670caa23bc22e8da909ae1c6438e80bd0e1a2d5c1c580ab1b6204040b183351096212450889c706620b442f381af06e23e1c2f0438b815623bc0b3865509ae16e46d4871d16ae0404424884b0e3202f4201845d08fe058c0ae833508e2051c0a2838b138e28442f0c2d10bce06bc198818506e20a246da80e309861784090465586aa362226bc4030156040422e84850e4a19b438d86430de61c6405e847f02c6057419a847108ee051c0a2838b0caa188426b85330a7e0c5c502882f106626ec2f382d1035e0dc61b8814f013e028408880268cab0d542e185c1047e3d34068807114da0e7623a853f0f0e0fec36386db07390e2e38e8b570e1a1c6435a845d0e66176c37782bf08521c2c27c817100de01c41c586548f0f11dc29f878691df059c7bb835511de362612b8a7091df11742428719017a04a447781011d0e36227c5c33506e923be47688b511dd3a1e22e84850e36190c38c8129017a04047ca8f8b14d614fc0558e869f2b11742428719025202f42e18f8b14ed36e60398db89f230cc41b84f8b8156156c7564f8981563d326c4ca7b0ab636226fdcdfb0be13dde22e8f6f890a3c6638c80bd1da70d1c7bb4ea780e60342204c62f0c62155c19a875f02c211d42428e6d081139fe2f3834f0c691c066c481290e012bd61aa825715e914062808f549c5b00bc25e8da69bb312f40be48e1857a0b044704d3d8e420d8a697c3ad09061d6638c81290eb109c613888ec81c303c40704d0b82120cfc0b14c499da615ea1adc35706b6313a5e1c0bd0b952de664c862d19012dbe1ac8c7294ff05e40bb830e946f05fc5164a0786821c9a501c34516951fbe07b832f1dc11f9e22e82570a7e1214754871a86d701a41b547058b3a190237ac2c916f11ae650286c114d9160e22b87ee84b7388c6ee8e5280b7016c12d83c1803e2bca12dc25b07820cec0a4845d0fce12121e0c70500b60d041e082b9057a284469a80f7065228ac4e78a41146a0e542c180ab17850f0622e805b0782290446e8dac87831bd435c848901ee0c5c1e0470586821174242805b0e0a237639286d51bdd096e12d80f700b62374166813900da0cec0a480ab0476058448acddb01a123760f982cd150603dc6d681390e4a01b4467c66d08d9096e0bf805b04b60b0447c891b02920cec6d687e79bb21c623a4c33b0c9f1c0c713430b867611743af8e26824b052418540eb8b861b7202dc64f024a03ac08b872d00b6007c573472d803e28ba327c0eb03e6049400f82519ee229ba092c0eb024a03dc12845ab88ba121439286d50e321ad405e8b6e84a3094422e84850e4a19b412d82b9027201b4194815b012e08ec069425b88ba121439286d50e11094607a80f708ba094415c82bd0272282404085c314062314502425188ba094418b825b067e1ae424483c1849a16e43f3425b88ba121438e870d0e36190c3798719025202f450485c30e1e28642fa85f30726281421d84f71cee1cb450185ab140e11a43a48a0c84a3117424287250daa0942092c0eb03e603ac1e0825b02490d7611d80d084b70b3422e84850e4a19b436a85eb01ee0444199813902b601b404b809f04b60d74069425b86820d8c639823904b50f0609283c1062e17ac1aa82cd18e2190408785e71eb603d422e84850e4a1b5407b811102b634bc09c809f0c9e170c6378abd0f8e078c5de88cf066a18b46248364919f0d642c586368c9f20e473f43c1859a0ccc633412581ea26fc2e180f7137e11742478469137223144dd40eb824a03ac1e088e100b624521e0c01f145e007c6858ae681d730cc22e84850e4a19b438e870d0e3636ec1e0812501d60ca446788df0c9e276415c80e302b6025c7538e7711b2146c38388dd1d9e02b403680cf118208e478c48cf88ba121439286d50e321ad405e805b1f11193e46f85c314322c521e0c125078230cc71643c198660f0407a88d48783016c7b7412598660492128c34106c10496075817f0bd6049422e84850e36))) (q (q (ReplayFast.packedGroup 6 0x42c16f813c891b0cc44d842559c2e05020cac17902ea0aba004c00900060a3412a848d032930165ff858d18093e765fc8b2507862fda7cbc0f5003d3e56261854c9d3b0c6474e4e69821603c47344f8f85ca3b0244cc16711313de619f833b141d3da619d8f6c9ecf08ec0464eb581ee3ad25c0cb8101822cba798c341067a0ce449e4de59bca02726d0c10f06a5226608782df1b6e33a4222889897cb2f946d04f11807a3be636f839a852b090c73881c100c20a52771c479004d14961d680ad0a49153e23582ed1ce504de163854f1bd904c609b8131089d37760178ef71bba369a761c4bd1dc53ade75b877a9d5f1ca41b14ead86320ce41b04deb88be1ca46f54e9d847a0ce41b14e9585da079a749c68b1c953a1e07b8e6985ce1a7a710c0f500b5319e2be874b9d6e1d2a5b7c103057e048a4d5c5d10986067a1adc38913550d665b7835906b6319a704c5dd0c6931066218c7305e20bfc6204e07898e262a621c2f105ea310a702c52703a130d66f18da697732ee462c8c3517952ee65dc821d045e30b25dccbbb042e2ee22dac5b10b6a0a1a6f6c5ad04a937ae15d836693d70aec4f54ddf8ac637cc3174dd588c637aa6e5cc871d2a31926e1cc231b7a108a611c4670845304e1fc8ee4971f121c067cec3019d1a463488da696ff024c0f143c9886e10f41e445f588ca0b042fa4b7d8a5a0c4a1ddc413082e0eec05a460d88d61832019cb7f00662df401d8b8e806700cc01b8c12981330a4604842b184536e619e87269b13179c31b4d7788e22ca265ac65508161c645114b63805612c41fc83c307352c16186814295f70ba47984367866e3812142c24106ce121a08dc11b05090b4e19780f705a52bd60a4833b02c128ae08785df05b63d6a39cc33b0ea504ae098812f02561ce2511c163086e1212238c129017a11c24f4cf19090d102e344875f0df610cc20549d380ca27ea4e4c45308590e0e22e8382937711544f4407988d201e24dcc2a3061a377c6f681e291df115473447fb88ae1fea0ecc16f03b120be17089d2814f029c7b3482185da3baa40fc2b906c91fce0498de08fcf0d0411d80ab046d0fb61f687188f8b02b43a98487066a1c6431b80bd0252155c75644098c620cd40568409086e10cc74b84750a491e2e2ee863913911d863b087248f0f0f6402283a509a2183a3a9c753090d1db66d687538caa1c6239bc45b08a62b1a381c2d90c1d1bc61bb868b8d16121a375cb6902411b6e31c8e02846b02cc11a46b988be0aec3fb467380da1d4a203ce6d080d197e00e8023072202d420a4655825202f4056816302c210f46e546538202058a2f6c08109f116ae22582b6838f0b8c0e3454188d23caa27cc4691aee04fa1cec0c116c503d60388ef901e90dc616581c884670d1c50040f580e205a41ce80f506e211742f582cd068208ec055817f090a1c6439280bd0d4a1b543368ed306c60344067831700da025c11989c686e311741b88e751ede28421b8c34108ba17ac194823b015639d424287190e4a1a9436a866d06ca033c06882b9012e01b411989b481eb0e742a08371021e117424287250cda1b5438c86a5017a03d42f582cd068208ec055836302c2058c18b8147028a041c27c80cf01a2025c0368dc10b5608ce0c28cf51cf2081c0e281cb032208ca2d5c9bf1cee26e227cc831105a13e21b8c45d090a1c9433686d50e36190c6dd8719017a03d42d58a05068208ec055836302c2033c18b847706e217b22a0c17f08ba1214392866d0daa1c6c3218dbb0e3202f41ce85ab06520d0411d80ab02c2058c1b28477028e051408382b90a82033c2f685b90b860a240c289ac8bdb025c31085330a7e0fe47b489ad0dd628fa2a0c807101213e606780d10056197a1cec45d090a1c6405e839d06ee3b4c50f817f14b90e7622e84850e3202f438d85410bda194c27c87f31cee0e72329ced306ee28022a0c17f0a810fce12683f28a830ca422e84850e3202f432985eb011a0ddc50b8e770a82284a329c377142917b67698a508bc30af419f83648b83025c2acc23b0156033a08dc11b0501140e04b8f1089f33b4c52a44918ac6190223fc1791ef10e767a88a4e8717061414043799e3236b21b8ca110b86282212bc42b148108d61a08162838f02046e040e980da04fa038c0e902ce0d54038856b04ae11742428719017a0de47c78ed311d906be0568129017a11dc2398e2081d30cbc074816706aa01c42b582570d36092416e8e9f0d7229d2074ce0900e3059c038837100e2071c0d7817f046a1174242871d0e1a1c6c3218dbb0e320d340b3838b0aae18dc2ea85f11bf613e427e84770c2e1854074867311bd03a622e8e070e1e0e2401d839d020a0424074878b0ca612421cec0bd1d390e2e22e84850e3e1d1c38c80bd02ce1bc41bcc37711b508d60d7817f00e211740e384850e3202f42e1816706ee237a038c45d090a1c7438681af02ce0d540388db1046a095c0bf8a30846b06bc192834d062205fc22e8071038e121438e870d0dd236e41bc8db102021c6c32186f302ce0d542f5838b046a288c516853f0fce269439b847f0c4209d423b8d471d5e32d21c5c3550ab10de615c83790bea17543184235838e1174242871b1b76381c071807108ba071c242871d0e1a06bc6d88325069a0c4412f817f06263c340b383550bd6) (ReplayFast.packedGroup 6 0x1016137828f113a0acc21087a3112a36b4202871888432254234889d1e5620743e883370f81101605e850f0fa10da600f887e85d30b0475642d585763752159c28f04de0fb4159887310e21ef422e86f885670acc16a83ed08b6121438c8129015e39ba16ac2b3051e09bc241871b0c86220c30c83190c4622042e1887a856721fc137889d003e1f22147c28f10ba0fb42ad83ed10b635dc3dc428f90b609bc1598f2d109e219442f84990c32120c38d864305c603dc42b85c30c460c5c5ec8f4e84df0a3c202852504de0ace3cb869b0f7109be1778405105e0b542ee8015003a020c31d84a50952009401184a103c609bc131819b1d9210842b486350dda0da464c426f85d218ec2ee834f1cfe0acc728844104de3b0216ac4050bba18ec43b82d5088e184425284a10a3215a216ac405003a009416a8114905f18ec2ee840508ce3d7c4178877804a007473f8114905f17744178e5090d7119c4984525851e216c1f684050c761e7c2ee8015094200743e481490a4a155c73f863517ba0cd4233819b010621c40b28ec9113514963e4879f02020524056815d0d121bec2928e41143621c2292c79f0f9204040a4881317ba0d14233852510e1201622988c48f3731cc6218c608adf052415344058ade0cbc2b784050f3603dc0b382eb05de0094254828b04c604e40da82808f373cf42b7c405051e0fb43dc885b068a1d4a202c46b051e0e442028f251009101623583910ade3c94202468b8102147479a4405866a0fb400a80250046007420288128adf0fb46ed8813002a0094011801d0f5635dc2ab863b1c1110163a987aa875b17745ee428f8f360a3c3cf83ad0f16226a1d6c28f0f361e7c1d68f27102604240a4833b11420c64120815e875b1f24147c3ed10d60a3c3e9833b0ea60fb2147cf4b01fa0e442358f250bba0c6430c847d002a0094011801d0d161eac19b84870e321c6c39286c30252190c36a86250dba0d8c1b085b90572183431c8e950f9a1f0c3de856f084a114c1d684050e1611d414783008d171a2c2e5486b8f360fb439cc7390f0121564648c9e8f371e6c7b8879b0f92117c24288358e4a1b54406c339063237f23e0c149118d1e6e3e981010b9602f438c88971b5a22821f6c3ed111627e444343ed910e22341f6879b0f8227fc41a85dd1112215422f84850e321c6c05e86f3110a21dc0bf880d17ba0aec6d787f708ce11d443588c5072a187c1fd49ff93fe1f023b1c5830b861d8c32186dc87db221c1f6888b13f3222442a8e210f810fb6442888910aa0e442358f4b1e4a03f440687c1067e0fb46d64889911a0b744438b1d111627e45a583251f362c744458877110a170c25484990ba61294444854d0a7e107c6ca4b4b8f822c7401284a916d2098c08d879b101a20d41a281491696221a08dc32f09520b7c07b811a96d30b4c3cd8887106a1a6c3e04b1d963a142441a4b1d8f82221c4ffc379110927e603887c08a87148c25e85431bc63b9a2a4c54b0a9127ce0618bea938f030c58e49b5801a392249dc103057e38bc5b48e6289d706fc27581c891a70aec6dc41278206049a44cc2bb16291ffe73a808c8ffb384c6ea46c98576306a093c07308c60aec75e8126869727e449d834b11a61b244da817f1d191b2649d834b11a6040c3ff87fd13f2117c36489ff1132340c4f98dad118e1c640a48145028e02f44e381630a12023415d86b913d6049c18e80e71cb1226636489ff12760d1419f89c70a120232364c34b11a627e422f893b0d9206244e346a980da36f21a5c93b13e627e46d68719017a3dcc73d89c70d520c941a588988d5327cc4fc8dad0d521c9273dc9f306f227e2364ce7b011a0c8449d89f913e636b438c80bd0d923dce1bb89b49cf7234c619893a9cb3014c75246a98d521b54346808d0476179c1a886bd0aae24ec05583410fce058c1b2819101fa39ea6edc32f113116f62e285bd1cb11d6e231875a82cb04040558ddb02c905d60ba817303813c0e75884129ce7038c7a24ddb9bb63d32719c55f0a612f7600e8025022a3d7a525c50f1c962302524c41b13ad1c465b489ea861305bc045805306111576388855c94871c4c2824a3f80aa394a51cc3d70745035e06b8f02946332a464f85ef18e1289e1df80828c8b035c3224a1b88ce177c16c8e72941b019c05c414188d60bb40a049cf97ba0d924d8c2bd06cd252e035811491c7187c2004817820a04da40ac07d027d153e2ee854e81d30ae407447cb866a0d8a2e0c32b1bb6156214ac18505290cae1a08f7280f3292c03c8a490b82290c07a894a80f30b9419585c100f205a2195c5c11486252c3e58a0d01ea29244d88e330ea628e419589cf0e3636ec5188815102e03dc0c28a3f05020a2422982610b7217442ee8ebf139223143178393144e19ce2fe85ec8b83252c5188a430f96283403c8a1b139e1c6c4d8832b0e4a19b438e8b571b76016c5248a3f0ce617040ad467385ca038c07b88e30202117c218892b085e04842dc8a27072619ca719c0791c66286a75ecb571d7938ce1a0894a939f36b451f47cb948628fc03c8a1b0632114c24287250daa0ce403c8dfd143501e65188a43129601e447183550dca29242848f84891b119c7194079947e28c403c8a27072a108c0b38c89091a273a03cc0f708d2059c03c848d02b626c404f80a10f96)) (q (ReplayFast.packedGroup 6 0x28e289836f017605a4171837f0a2a0ca4786817f01ee16742b1824b030a0a0418687e90145167631784490825028e14485670aca1cec67a81c50146081a28ac0f706a638946d08515059a158c2b385651dde3d6c125818506660a2414082a304ba071425680a30996081a2c3cd871b2e0fe45d541d999f235246a781d9173914566e883528a2702ec28985870b3e104c224859d0c5d144e1b7824b0666054428a836f037206ec0b48eb10366092c05d85130a3a274405a808f0126108c1038edb082514561b78169036606e40dd824b0c6a14546e0844d00ca02d40478093040e1c1478d4635837206cc140863f06de092c186865509ca18d232ac36f084605a40dc81bb1d62104c05d46459542260c5788e75145d18fe1b781b9037605a475880bb1db20dbc12584e51dde18d60a98dd68c4700bc35d865d00e917e62708ddc8bc300bc35d45bd8a463b922d4c3f905bd008e011801d016a158c20c45698b86138a2a0c3c316d5149e011801d0169149611d823f10b913760478411141911f625884d90e2e1c5428244718b1a2fca1d8c23f07610b7e01e82de888311945b7440b81261f1a1ffc63f15f50fbe794802487db040c2d443bd88be27ba1d8c0af0cb10c161d8830483b3149c0ec437f8cbe00921b4c45f1c350c2e3328669017a1c7c51142f782920c6469e42df89823be2159c46b0c810a3e64983f9191107861df83bc839b263c4cd85c3133105c64b889690b8625ba05bc1e1114101c60c28e78805b36446cb856d1b3100960168171004a0734038801d004602dc1f680ad1cfa2f3c31e841e805b00b40e6c02506d205c2016c02d004a05c42f5864101ea107c64c411b9c420232016c171005a00941f680230942007407a80b7015a2f3c5e285890b421af40cd8bb8805b0a3c0b8802d107a212c22e84850e3a1c3408d8795039a200c3b38838839b00b40b88025051e0acc08d8795107a212c2f584a9093220e42e98dc70b86038c19782c91e9e1bd463781b10399046e2f5811a856701c441e428f805a209c01283ed107a0d043a940bf8bb6040c38540258fa60fb43e4828f056600b43d98025002a0074011830b0f5605c422e84850e3a1c3417b87b9017e0b7a17bc5db057a0bda16fc63d069a3e842ab82df06420dfc0578c0486170acc01687b302e21b8c2f584a90932174a159c171005a1ecc3e487810fa61174242871d0e1a00540128023003a1f0c3b3817f0f550a3e14781710f9a17ac25284a909321f0c2a6830b0fa6174c7a0428f87da1f243e68171005a1ecc2f5828f0f8636b438d86f30f7e0c2c3e9864107d60ffc6e38325012e038c770428f805a1ecc3e481710f020a3c00a80250046007435e82b2851f0fb43e48171005a1ecc2f58015004a008c00e85570c5a1efc3e9864108160a3c19282bf062209643d5417187de05c401683ed107a11041a887c910260424059850910b6177443f83eb046a1a2437d88b5113618e474b444182e2177425284a11c1e18dc31c85688843117c39488d2881710d421d875909090fbe0b883ed07de02bc78e855707da177431c8631066a32d43df8be11cda121a202c7250cda032a1f7c41f003a008c05b83ed094a12642a685dd015e2fec1f787c50f990fbe3e2830b8f7e14fc3e942f988ce0f92168c23b04df0cf43f54263820202b4205870082e300b442383ed0fa2227444a8dad0e3211c432a865b06922072016c17104de227401687d1090e1c6405e8e4b103a0b4c34d87a283c3170c4484171861605c407a845d05a20be417780250952098c01684a5004618f463283ef066a0bc46e58c7f066207821f7c1491dbe0fb217cc17105a200b431e80f505de1294011834f03c6321c62582f3065e31fa168c2f902e205241f7889b05a21e821f7c3ed061605c422e82f90292398c38c871b0e3a02f4321870d07de35dc0d78d3f087e1e946fd85c30f390fbe7318719017a15ba185c36902e10be6016826f05de046e254802505a6098c08d417185f205c4016826f095212643e985d30f86170c0b38f9285f305c401687a90f0200540128023003a091c19887c91ec20aca0b8c7c90f9a11743e98619090a1c6c32182f902e2188217cc53f0f7d0bde2c187c285671eac2ed82bf0fa60a3e4ef81718b861f0a016c2f7056600b42a08170805b0bdc0168405051e0fb417c889b015a2bd405e86cd02920cec68682410632178441142f98f920bde0168405051e0fb400a80250046007422e82f7090a1c6439286d506160be43e687ab04820e1e15e836486170cec32a42f9802a0094011801d066e1eaa17bc2b30a820a3c1f68739080a117414784850e3202f4160850f005a1f34202845d051e121439286d506721c9a016c2b3072200b421083ed051e0bdc39c828f080a0bdc18582f7051e101422e84850e36190c3e980eb0f850bde220802d02e30a3c3cf840505820fb4011801d0f9205a405b80ad05962ef2016c40505660a3c0168f2d1026238445085db13621b443868583112100b620282b3051e0fb400a80250046007422e8441005a1e342428719017a143c3d5402d8ad60efc19b82bd0bb6117423e8387090a1c6438e8725017a1ad43868b570daa392c72d85f913620d842598781020610a44f58171052e0a4c01684dd05f20bdc32285bd084a0fbc37044419e5a0aca210c4691e49) (ReplayFast.packedGroup 6 0x1b4636882828dc70c9c37146f5867a37f2376c2d91d811b3e36787ca8dc7061478f86d19c320a02359ce570af91a860cc81c08a2306443f344bf8926144426d40f981f212fa341ce0d18b919be5158f270e5512e61678639033e178c25c464d8c9a121200dc01b0026020c37e4237815e08dc068857b032201b475c4667886e2f0a259c961066e253a220c0af1d35094611e853f04a1064e2dc862681af08ec23282c1067a040c2ed812706ca11046e786cd0da21ad43868b57052e3d944f581930966035c52186b28cbf0af46dc465d96f232521c5c3270715196667a82028c97328c0fe8b8a8c131fb4243437b8ae632421b9c5dd0c123c6a1b7c3731a2e0dbc6ac437386e60dea1c0c00b070118fe22e863e8c6b18d424344d3848e3cfa1bdc37b1a2108361068e5a89931324269860e8c8b106401245978c961a8470242eb8bba18da11acae7130208d454f82eb14da142457580f5130208d454f82eb14da023c4c082eb14da05fc1a48a2c85d7260411a8a9f05de1914575863b0cb2243423582eb1c1e0d3c32e831713c6059c3f780f70b2e3cfa32ec981046a2a7c3228aeb0cb2243431d8e0f069e28b433785b915da392c34286430b4d19664c0869b15cd191657389811cc61c6405e86451efa2432322c981046a2a7c5738e630e3202f472582d3145918fe242867f0e4d18d61208760846b2bb4573823515d20d0411e82f714da18d451b423595ce08d47108aea846b08d4486887910f61caa11acae708be1d7c6198aeb02023c742b1823515c518d63788ae6865b0cb479745ed803e27da06fc0df022916be1c88413004913fe12f831086430e54200428d89263952047c34d06420d3427f8c210b5e320c1468c850c3e023a146c317069a13fc61082dd18d20df4121819d036209fc6178b33181a04e408e87e104e623041468c6089ff0d34190834d0b5e320c25e84fe8b5f16bc2eac34d064616de1218f9889ff0d5417784fe8b5f0d34643863d0aa10c861908c728b2f07d42a2c13d02161eb2289c9e71b51033e0678da889ff1d5c0be42ff8f36310417f82f3187913ee134815a89e3176c7b244e384c216da202c4051b59110611d833d1c290fb65ab83ed01c6110226acf79129a0cdc4af42339e6208cc1a1834912a108ce119893e897f0b8c40a444b82920cec39083608887118c3748b571d460f1a1edc05d08220f6a207c56d1df50fa625d803707350f6e04980b88777315459b80c7170d0ee60bb8b051e150a7e14f844e851f0a3c5c3438392320f6c2298459123d0bfe6208c5e85af356469882ff19fd008e1c8802300490a8e0a48a0285271354310426788ba114c58342519eda18920f3c33b067e28420ecc241126d058625e8c350a8905561728ed481d30a8c3bf40a3897e369a047c185069502160228f1280d316842114033811e3782010c0210a263dac1b780bb04720cd4052815302aa05440b4803300d2092c2f3864105663d446d981b105ae028c1a8860f0f0e01b420582070b7214cc074808502c20944550416182c225e44ad898f12d60e5418c8d5a82c324540b084770c421dec33580d0810b2a24581899b15722bcc56e845515ea0e54744406980660dbc01080bb047202942d0858b0826275c31c8443066a0d4403481e709c6079c0b484f104a2054404281d907d203420f3ca8713322c347b88ab683b33e5c0e68292810b01b46d9406982d20544034845b090a1c9433680d100da0b34758406982d20544133403386de05a40a8815502a6008429385131ed602ec11c8335014a0d4c315862d1e1a028c20983bb13ae110c22583b900d2021404983a303360c5401985971e3a07640f382678a2a03a4243806d0e4a3ac436a881e83cf116c24287250cda08e4068806d1d620ae44e7808d04ce081a0ecc16902a208e432281d900da3ac415c81e7129226640e685db0705079e7cb863f156d076611c80d10cca091405e808d135e342c49a4033849a08e4125864105da183c4e685b904e601b439d8033040e32ac290853301d2079c2078a2515b22a540ec8978881f03443338dbb081e195457f440f8cda1d3433386430de615f427d84ff081e266c4c783951349103e33280bd0cd6058c0b0843f020e041408484770b5e204400341e7945e260c5778aa103b31f7468540e993ce121a051c151081e168409884230c8217b46e281e68043149c7b580bb06de028c6ff80e90baa0d4c177862f089a18d405a8021011e024c0b4815502a2071c1d184230ad616647198ddf0cb20b8c0ec808d06960af44d489af135a39dc4d34659831e081a31ac36f014637fc317844d088a01740b481510c6a04fa1c1c3830bd6277c6e786451f2e25aa31ac2e302d117560518dff1ba1138e4bc8f9715850a4e7cb84e3131d09464c1825115e503a60518dff0c5e02ec051840f1bfe0dbc11c8335014a111422685d50bba38942f3815502a205a432c8315049a03a431a82b9027e24e404082451db103a632e865f148a342c08486870d121adc334829301d20d7232fc30b090e1c9436a835d01d20d9232cc36f02d208e419a80a5081604fc15c86350cb219765588ab7002e287232cc63f0c69195622a8df68c7f0d9436686d3017a1fb46858487148918d64b789990b3b1a0c24344f194ae25ac55c8ed309e22a842b48aac8a2b2a5454c80f512c5))))) (q (q (q (ReplayFast.packedGroup 6 0x16e40718288871b1c7438682bf0dde13dc1c644fb808a28e222ac4551c39138e00d8528891f006c3d640018036000223fc2bf0b45089e2588226878b006c1e2445180361b9a21cc01b0b690a1e00d82868513006c144428380360a0a140c01b050110de00d847e87db006c27d438d80363b32199c01b07d90cbe247854480e3006c038432980361b42180c01b19e9094600d8f4e8437138c733860e8193047406441d9847e073a014c0a5043600a20e7c57b0af213dc29981c90a060822082c4430e3902c62e185a68037157400d878d03b21ab408280b082bf1fc43fa872a820b0d54177878b08a102c600d86ad066627d419983170482041414580b10efd04164d78317066e0d8c36680bd1c961dfa058c149067618640af8f571b560d8c1288e01020a02c436686c308720c040e7838d0d6237b20ecc01b065e0ccc4fb401b8d5a1f0c19981d9069618e419483330bba0d5418b8437003619bc705401b9252230c1aa81170d72006c401880109731cac228c6390bba006c70544378c720ccc2ee8317086e12e422582b908a218342dc86dd0cce169a25cc333062e10dc3d388a90f521caa21bc45f1bd612142d387190b7202f428787a70f5212e449341d986660d2c35681d906520ccc18b8929138626fc229823d06823aba0ecc6ad065e076417b8333062e24cc229878483b30ccc39a8317086e076239ac31708be1cd43c2c3391d5d1cd622f84850e3202f428781d888a31e143c48450886f112c0a4833b0c322ca405e86c30b962d1409bc301086e041409b85a68037146400d44518c720b947c787350b7211423e1c6ad065e0ccc194834b138a24e43dfc23b05ed004e00980150e55114622885a68f7317f470747b381762f123d5c42b18a5195e31c82cf0bce12e47088f5a80370b2c2f386391f1e195c00d879f8b9e174438b8eb28bc7173c2f145a79d6e169a197c6ad065e0ccc1a5832913823dc43bf404f80fa013a197c32f06660d2c199808d1c420ca4731871b0c8624a43c386dc8f1b0ccc19489c08f0f170c499477f866624d23a0cb990e8234aa3b8ce4b00f119163228b208ec72d9c59083f916e91d061fc8d1e8e7b177c08782db0569199e33387708dfb119416080eb0ec61dec21f8b488dbf03045d446d9849613aa356c32f162d16f62ed85828b5301cc4be45a38bb638d22c2c2db1c550a863798643113d0a7e150829e8b0304040af455d86660d2a2a9cd6116b20f0c6ad439187221bf2272c16902b5102e2058b30881f161420743db87b6313a25dc3bf084511c66ab802118f5103e272879a88172e0c0608bbe80bf017c3a0440399c633ec1118d64826b04d4097844e87d3070427784da87b72efc0628b30874b0efc1d243a79bf23bd21cdc03d0735077e29781de8737278474741df83d2077a105c20b02a631fa113c56d1de5082e1d382271abe0f6c5d08b5d0736100c5d0820b16b90e6e1138d5f074e0e6c1edc3d71acd0e6e6b782271abe2e841d3800516ba100c6638b5d077e359c1ea8d6b01822fac2388d710ada387a113c3a7044e0e6c2058ba11a2e0f6c6b78d6703de33fc0618beb081e08446b841ef899e14b40f7855287b70efc3d984bb07d2173401b80c30e7a359c0448beb07b633fa205c39b0362089a1cdc22717420e9c1df8cc70982102c6b7839b1a2e359c1ee8d6b0d5a1a6438980c31dea2fac6b8840f8b022fca1cdcba1074e089c2058d6f1ace16643eb8cff073635c411181a719cd0e6e23881a70f1900de01b839a8817331c2608037077e1b7c1f443db87ba0f6c6b5840f1ae1089e5d08b5d044e100e0638d16844f089c5ae8ba101822fac6b38c7f08e200840ce8d711ab208b4673422796ba2e841d383bf080635bc105cd6701822fac238820b18fe35c467f8021044e3562201c5a9198d0e9e201855d0f0e168c5d08403074e345c6b385811ae2030c5f58211081633fa2d1cba108060e9c6b387870b7a345c20e89f3036a168a2dec78717420e9c6638d6f07f2345c2b58d67083a030c5f584110b7a35c2201c3a71a2e1dfc5d043a78f0e1e7c1d3439b9bca0e6a1d3c7870ad60e9c6b78d670b1a35c429181b1198e100c2aece6b1abd100e6098ba0874f2e843c387ab0ad6359c2cf858d1ae20e9c201841c874f148c6b584d916ba1b646af83a7198e38b42ae868e8db3148c26c8b630aba1b623d9c3f91ace0f5c6af42918522394a3d5cd6f0f3f16646b3479d877e1072102cf1d0ac2157c39d8e4d0a9208123cdc4111b911e5e05580af12cd0d8608182bb0ffa0d823caca2f003e29120afc14902bd1e365f5822119cd1e1e2118d668eff031c5ae475f8ebe0d2a3b0c90f1172007c48f475f93ea14fc4f2475980e6118c3748b570eb11d6e52a8a5b0b8629723acce810eb512fe0c282450385061e0c384be8dc72784711461b84b21b8a0e7c61b039e0c0a39cc2bd0c7d188e1e7851e80ab015431147299dba071211bc55b046d0bde19d82f688fb15b423e41558ba20552207c4b1081d1c9e017861287d30fe41f447178ac2157c2b1802509590a5616e8294817f119405f47158ff22e0406289c68e170af416088aa8e0b038c0e4806d023d19160618b268773205c1804327872219120afc33b02bd08161938209040a063c0e981d507711c0e2b18f1c8e03177c38146fd882a009237cc2cb1eb9) (q (ReplayFast.packedGroup 6 0x55c31d8ec482af00640f881d91b5205fc38c80bd06620ac41aa82431b521c94336871b0c861bcc38c80bd020202ac7be8dd30d9605745398a81108a210c04c806f08ea11dc0a2815684873df454541f180320d3c0ec8ddb02fe27a447b41d9852a0f040f8829501ea1174198801904860d3c0c282b1133e121438f87470e4a19b416e81d90547155c6c442958bd60064198835505620a8c14a832d130614fc0bf87d30c320b741a785eb131e3cec0718243030a14a432c83011dad0cb6198801903e20d3c151835505620a542f58f9702fe1f4c11a85c3048606142948f2f047e0d1c2dd8d1885470d5400c8331056207c407a87e102ce1174242871b0c860c8c19682a30c321174242871f0e8e1c745ab871b0c861bcc2f582dd068618842e182350fc6090c0c285f109ee17bc3824343869e14cc12181850a523cba151c1f101ea0d5422e84850e36190c37985eb12aa1f2c151853f029e17c2196c3550f1a22cc456853f0c323e8c310432382fe0062158c2dd1ef50a8e22e81f1090a1c6c6dd80f502ce17ac16e87d712b2170c21881851f22038c18042958dca2bba123c2d3003107c61988019069e16da0eec7dd06ed073e32a85031255055e29f862507f60c6c1cc8ea48033055c284863b039e0cc416e89bd0cf2090c0c2801902a2123a00cc0190022020c27541cf86620b740b3846b0fde03dc79f81f5065d072e5a88645018a031c5bd41898e3202f41ba418381ea253a0abc18902ae200448f838313322c345808a4505ba138c198834901560ddc34286890d8a36ec3348243030a0ca41268183039e2a1c24f81dd09b6072c77f8070839f22741988323069a0c4c1308295161207547a6850d15b5060e0c28243148a0ddc34286c501560d2458682dd09a6023c33c837d16122a1c24f862d047e077426d8c591776088c0c18c2c82af06240ab818f8e5a25220abc189031e07c408182dd02ae1f1c1998687039d07c615f85db02060b740e682b11d0a038c03685d4839f389c3f4816282af0b7427183311e860c8c1a6831304c207540e787c9039a265c742815700da25e42868e70839f0d241f88376831f06244008760831320041c18189090a1c6405e818f149a0ddc4d0418f900206241c184850e4a19b438e8b570e3636ec16e81cf117a264c0f88243030a0ca4123832d093e0d0c4ce818f09b6094428d82a286870b742428185093e257c38f874706620614121894d13260b7426d823f068613dc038836f0afa038c373432d83e21f4416e84e306620d341898261052a0754038850d0547038c2d48120848f0614121833105ba134c33c837d0fd62674316862b093e08fc1b684db18aa00a403883cf177203cc4a541cf900206241c184850e3e1d1c392866d0e3202f419882dd039e0a8c1238e9f1da6283a151ca3300f214fc36586ab0fc5073e40081890706121438c80bd039e1c6c3218dbb0de60cc416e82a3065a0e341238e9f0efd0e3616e838d15022a2c53981850a7e0ca42f8814f1d961da47c845f1830a0b7414483010b723e4476386208bab01c4738438d86620b741a6831303aa0a540388f95029e3e42196c33105ba1fe4121880e839f0ddc472418990020e0c16e818901ea073c4a788bf132a36b4121838c839f062407a880107060cc416e84850e361c7437986430e1a2d5c0e7832d128e371c07185d500f2091c74f818f030a09422eac32d128e371c07185c305ba06141808f91012e3aac4a1432d8dde1aac21441cf831220041c184850e3e1d1c392866d0e3a1c3438d86431b761bcc07a833105ba0d5445588b70bb6371c2e180e30be213dc121818503820c041948f910406025c4dc88b31ea61b9429f89d5039d0626400838305ba134c196863d0312267c4a782bf047e090c62641898c7a062434d85d5142106260c485d50ffb005c541463d917e239c00b891a865b134c400838306620b7424287190e3a02f431e88111006251c03c8dc70b8608fc12180e318b61fac0c2815b0ffa0cb2408c33105ba090c7c5837c90070b7419983351f1918f6242871f0e8e1c94336871d0e1a1c6c3218719017a134c19882dd0c7a22ac45b88bb0bb617542e188ad048618640c281ce8c7b0cc41bb807911be374c7398dc689a70b7431e84d29003059c16e83311efe090c1c2863d030a34d424f836c8ffb07fc18042938a7e0a4c24247f98de2257a28fc9a11ede2a3a1b6c4db0a3e379c1b643f186661a1a0e7cdfb0be218842b981ce871b176c38e83f107190c8e19187f88f8f1f1c4ad87c70692282a3fcc2dd1e0d1fae16e8323101d1fa6055895a8fc31b944c247d791ee03d445647d3950e1f4c4ad43c18782266a3e9c01f14dd1f2e3728a708f8f0d0c1a389488f87341469b443188b210c23d6c99b15e6007c58647a79762187c5d943699a060da23c6c6e512211e265988b3f0c3e2cea3c2ca7f1dc5120622f810109011bae22f81010dd636a23acc7590e3919362dc864c8eff1f94507473598921212373c61f0aa9196600d865889ff006c27f46d180820a22358c17902e60ca2196cabd065917161cb85c51391171e2e38e828d5b174414446678ada3492271c179093605cc25585d30505127e24f828d09c516d603685128b470b94144455d85ca3a822a2c21d0195063e00d8495031e152c79745299b1214bc29582028a07) (ReplayFast.packedGroup 6 0x25c5c7401188ba1222005c0a902fe004c00589b306da033a005c0cf0152004407a815d011a023c1a4800b1efe2302067c0a90026002c4548939124e3dfc046834b002211747318787041902a600980110152033c09189291272249c12487250daa0d2c4d8808d02ce046c69a892d1cee24ba091c0cf04921c6405e812306ee268a091cf190491033e054801305a602340918189138a033c1a54189824602a4169808d02bb3884008412381520b4c0468013125224e40918e630021033e3df80108153002c461800b002622a40088f7711a1004e0058011019e004c08d8dad0e3202f40ae80a91152292c46140a98022046c6d68719017a0d2c2ee846b05ce0624054878b0ee2270a054c0111b5a1c7c3a3871b1b761c6405e845304820bdc4d187db0fbe0cfc6d78d0b0c6a051c0a280a9065a15540fc842c83130b9c07b843700220d2c49387a912521cac19b83190c6a24da0aec011023636b438f87470e4a1b5438d8dbb08a60d2c0098355019e17740058f0d02ba249c3d488a90e5611ac07b82e7126e090412586f5065a10b41c98189125e154479186551a5619cc496418985ce1cac1d784231a4d06062e884c905110576008811b1b5a1c6405e815d05ce11ac008811b1b5a1c7c3a387250daa1c6405e834b06aa17741a083771ece0cac6fe87d9135211dc3958079065a0a4a0aec3771181004e067800b011a1424008832f05c2046c45480131186230419a87c0819f0b3c067808d065e0d3c00940cf8016033c008811b1b5a048e39286d5101a0d2a067c011023636b4392866d02fe230c494866f08d603dc6d989c300da1b2a005c00b02fe048a005c15d019e004422f8123030202341a584850e4a19b438d8dbb069e045c08d800b0592004c1be89390472090c4ec8c3f01c60474023415d819e1a6c00840cf8022117c0918181011a0d2c24287250cda1c6c3218719017a0d3c08b8929020202ac0ae8477028e046c00582c900260df44a289c50472270c2e1870f1d4e171c1498037019d06060c0819f06aa092439286d51ece0622124c0111b5a046a0c4c30506c50606494819f031206020cfc341067224a20c0cda90021048e0c08123011a0cf4008845f090a048c0c0808d057623720c0c123011a004422f84850e3202f4493815b82020d042ba4123830200440cf82c30246046c0ad8010833f048c00889270236056e360834a82470d344938011023636b4392866d069a092409180e302b6025c49c863b05c231c41c2811d0472034a091c0111b5a1c7c3a3871d16ae040c1a6824908be15540918121057224e42dc834b00da18ec1ff8c7f070a067c49b861f036606a433d434d86da06044ee4249822e09220c0c355022e002c1a6818106950d361a6850912710d361aa811700160d2c0c0834d06db1bc4008434d8a1226ca0c0c0110302038c6e3811a8303004422f84850e361bcc0ad811b012e1b042e189a9030201e47c089d505250c963ac8482856b006c63f418b83161ab2149c4530525032604b80c882bf006c0ad401182be023400889c1126a0ad4182c31906950ad600889c102be0494046415f82be059c124c3550015057e1cc863b00360b841c2893504920db2008c381119a057c1a683250fde0044237831282bf0e04466836f13ee11ac17380f702be26bc08785df04b236cc15a81a10501057e49a8381119a023407b836f13ee0b9c0af89f50ebe1544120824b03ba348c03684230a3a0c1427c436f86de1ffc49a4381870214241ccc39913ed0e0608b808d070224d21ccc935003e27921c0c34b119a0e640bf89c106aa1fc43fa888f070227dc25c8d50873323344d782bb069630640bf89af06aa24d4046839913ee05a402d4399811a233415d87f105ca0e341cc867702d231321ccc7f1071a3544046438d8c721e7c7c74381863216021b7c17f135d0db6197836d11990cbe28482e10c76006c07b816719d211ac1c281b1065d0db628489c102920b8431d835513ea177408b8013066a059443589da849309243f887f50e56023446681010c720d2c00d816918fe0c644e0817f113226ba023cf4501a5004e046801b0c760e02008c011008e00fc4f2801306da0b9c4fb801f12690db607b848f021e24d44e685ec8027279401f8ce9008e0034171817f126a007c4fb80130db10d0e603861f18050cc618c844a84370b9410d432d8b72187c359410580e60414241411b823627b20bdc23b0b01046e499811b13e20cb4046863b0de205ec4d6432d865a1bc44d6432d869605fc7b889be82373ddc4df811b02fe0d244d6411b823603d40478e63137e1c6432780bd1196392c16989ac856308e41588d8e8647295c1a3896a85bb34843338d22856315c46c9429592ca03d455142439d1636220ecc527064d055e48a8652803300640ab824303b20a544d042a385ba3b4408942438486006419882b08487090c0ec801902ae26744cc82d3117a36a438f8747130e0d3c11f82a31cb9091e34d884082af055c12381d904862c3216ec0a11d75091e121815703b2091c1918a871efa1a243a3866900320cc41588b09047e2bc429f86cb0d5615f2123c24302ae0764123891e82af055c121c2950031055e121845f03b2055c191851e848707640ab801904860a561a7863b1cc9090e169892483e302ac18585f682af006419882dd069e))) (q (q (ReplayFast.packedGroup 6 0x13544b7834514390f3e26a8a5a878b0e14297852b011d0dbe08789cd04b20dbc0d0873c877306140e743af80ee009a1d6c09f004d0e662f485ab09e90e4607b8300871f01cc0ab438b8b3e16440e941138226113a1b0c45f0e2236a21aac33706c1029e053867081670fac1a080b306aa058c511843d080d0e1e731867f04a9079e0f384b28497065412541878402061a1c2ced7011d0d36285834c83170b940c54237847e08da151c2cb05450e060558f0e86ff2d745bb861f16e90df61ca88e30ca903ee62a8bc5018a2cda079c0fb01e6009a012c0f301f600921b7c259059a0a021b6ca5b14ae03d44a840cf8bbe033a1b1c93f1c0625421aac0bd0e321a2437d8485086638a21a7c1431ba10d3616c86a086970bb4067432f98aa2e1c0618bc4864f04c40b4430382ce08d2091c1230c6d0b7631c8e0e841f186417b8149067636b438c80bd0d862bd4107830285630b7415885731b1d0c5e2a389c885c30b8445d4305803631ea170c2e1016d00de1a080ab006e37f2170c0191246240471089171b5a1c6405e82e111ea05fc7c142e19b5a1c6c32187190d8602f40a4833b06321f042e5861906620b4e1dc86dc841739d403c400b8036082a000c0010015061e0c3800a859327f400542c388f2002a124c24900150816102800a855f12fc00542a38c36002a14cc3c5001509361c5800a848b1be400542438c96002a038c07100150826121800a83ff07fc00541f783ee002a0f6c1ed001507d60fa800a83fb07f400540a18142002a0f2c1e5001507ae0f5800a83d307a400541d583aa002a0ebc1d70015027e04f800a830b06140054201848a002a0e9c2090015071e2a5800a83230804005417b83a6002a095c17902e603dc1738280816f006405b891d161605ec55a800b132e2bfc17380f71ee20d04542817f00f22bbc1bb81090d0a1a1c6dd86b7030a0f141c585b9049a195456c851d0102071c69a81c50256064421a829882f72c2c55a8b0902f605fc5428f71132d05ee55a80791cea265a05bcb0b156a265c60d8ab5057601e40bf8a850632265c0bd8ab4808f011c4b6832f016d095619e8386808f0d543208047132e121c38d8dbb1322114c00580f705ce26140c283c5039e17f44bd812b038d011e1aa82b31b6e265c1aa864100f203dc19e823b05da04e4036808112f6116c2418eaf0e4a0c5c3368046849f047403acf0500e9092e2ef8113056d000600082a2849300043c242478002195a10dc001043508160008204848700042a4420d80020952103c0011c2d044e00081128407000473341f980023afa0ecc0010e55067e000873a81df00040774199800237ca0c4c0010959009e000802682cf263c00f8b0082bb066415741238c66177432040cf88d6183a05bc7e11339023e101800a80d3124c71f40378d9a1b4c05e87ed1445009600081770f0500060008025003200dc034886510be215c42985c3100a213c383801900d22194000885f10ae170c42984a90932174c252854d0c822d3442e406983b201a405b81d90aae000400c8641006e023c71080cf0f99046e3a58e5c819f08f422e84850e4a1c7c36a87471d3a197c72e88331c06202a05bc1d90aae00dc047845d114a121411e87250e3e1b543a3857b15a213dc43a8f390f4a1084160882306ca05fc19c884a811f00dc0008895114e2204229808f1146121411e871f0e8e39742ab81d8811f00dc000889508a6220425484990ba60094005823b090a1c943368069064e2924052887312563a9c07183c50f4501a62b18024806f000400c8891113a02dc42d84a90932174c012838f10fe00dc11d808f0e0e0fbc4388069072a3472047c025071e362c1ca8d9b083621c201bc87f0002227405b88a1003212a424c85d3094a226c2a686411699008e04b80a8803b006c2724015866a18c42f382328003008c000808f00321e943d087810f3214fc24c84a50a9a05a429380ab1791000600c85250002224c000889b1b5a1c9436a80011136006442e826f00f205fc12387cc80030064292801d002a116424287250cda1c6c6dd800b019e046c2ab87350962000406980d1014a021c1c88423077e057401b812282bb0fe4091c9c91cbe16e4071855c8003007400a84590236155c39a84f7019e00041c7806d00e636f4433853f10e9046e00e8001071e16bc1938423014a144c036851d1b79033e00e801508b2121438f8747071e15f42bc84f70aae16bc1938dc3014a16d200ec019071e216c120801d019e1dec3bc866b0e8e15f42bc84f70aae16bc1938f471b85033e00c885b0002023c43f88a1163e20f40bf83ac803b21fc29f88a0802b224411a889708be121438f87470e4a19b40008019071e14fc42b82410afa15e427b8557064e029406886a9019d000623380190002213c03984670032213c0478015003a020c1c78c231e422d92000c019011e05a400040cf90da22440398513014a108c1c84001811e005400e846701060004436807308462cda000c08f002a00742338083000216e42ff8603049e2d046388871023a1552000c4670002108c64c4001811e002c00a801d08ce020c3028607019e108c00040cf802a007404184a100e6061443881c5090e1c640cd80bd0df220ac28787bc8153006c79b408f80460dfc345842280330064005408d840e002e00d800a8027) (ReplayFast.packedGroup 6 0x151c21080ac805314c445880190a6202b42a385490a3e0cf4092873912fa11ac2ee8375049615ac21184870e321c9438f86a50cda1d1c17680e101ee061414c8155046e27442e782f7075a07e40548123082e0084014451f8a62147c4a945498a3e1424414451f815a151c19b8531024a147c4bf454784962504298c1250de214c412588d9024a02b42438e210e321c9451480bd0daa11ac1a080ab03e2281c0b1806d057203f47764531815a0494288cda90e320ade05e815a84970adc056854704950b6e29f803c856f0adc125c24b024a02b424387250daa05fc74e8952856f092c14580ad024a0adc09b817f05b50dd612080ac85b702b41a0812514c236b438c80bd05b60dd447542db821e03dc4e6806d03e104de19d814906321864198864f165202f436181370b950ade00c8125049615ac05686411c062d7c533424b849602b4092897f020236a438c80bd0b9605fc534424b849602ac4bf424b8496242c298897f021e179c056812501ea2b8456b82db1b5a1c6405e86a515ea29a435e83510aae144415b45318ad6108c5e2424b824a092c392848684970064056856b0d1a242c4bf8af514d2380c1a883130c82024c3f98f6b0495145618c800a883b06140e940ad803221342a480ad02d2076428a40ad803204942988549090e1c6405e8963015a1abc1bb8a12815b00644b182f7083a02b43d945498032049454d84870e3e1d1c54b853112c62a4411f86f11cba196c50945318032258c52789e90249102636d840886df03dc1b7440988120492250c51905ca06142504409881215244bf87030a61152619f87530e060bda204c9410bba3c7431c87030aae102417b40eb8a8e03ac4bf438784760e1a2a3ce21024909be00c8e030d5e1902092c97900322a540928a6304de2b6c73a817f144909be4bc886f071a006454a812514c605fc512833d04760ddc05e86cd0d121d1c35386690212177443780b704de2c5448482b901ee11ac14c818502aa173c11b842305ee1b2c0fc806d1e05049656e8019152a0c64092897886bf0c6458f823d06bd0eb605083ac8a6303ac4be87bb071a0bdc4bd83b112e503ae4bb85c312f2398c008871b1282190c075817f12a5143e00c864100150bde564897500322a4c2878a5f159e388417b8acc8a1f006454985311c422b3217bc01910d22a4c28782f7120a07641208aca8a1f2b2400c8a930a1e02f438c8dad158d14c629883510de22882298c019152614c4565823d05d62b3c2ab8ac10e6e046a298c869071914a62ee862d0aca159c0cf860c8a4f117c15d8f0885ab040c16a452598b61eac6054043807e010c0e942dd830a168a102c5dd040a0b7228fc3190c6903c608580f1027d0d4e00c835288830fac220450d84ea0c42285cbb1180603045ba401b8036154a24fc01b093d0fc600d83f0878b006c1e2438b80360e2a1bfc01b06fd142600d8f0c8003006c00042c980360b2227dc01b0f11100e00d84028587006c161424980360922205c01b08150b5e00d82d685ff006c17f44f980362df20e9c01b03a50d6600d835889eb006c53f438580360e120c8c01b032113be00d8c7489cb006c5f344e3803631f226ec01b1989135600d8cc0811b006c04644d38036307a047c01b011d132600d8d548627006c18944bf8036344a25cc01b189d0c5600d8314861f006c18744b3803633ea238c01b177d0f6e00d8d6a875f006c6a14305803635ca155ca0f01ea24f2132c4b704c9094e129831a8523006c34142298036338a0efc01b1acd067607083ae8187006c1ed4083803608040e9403d8036020c68a803d17d2030c155403d803600f40ce8d6c8107006c01e8d6d01062fa40cecdff1ac5020e00d819d173e020c672805901822d6c0d8801b007a35b45cf8cc3006a06ec0db8d691a8208a4347826d052212e46ab419d80360c1401e8d6d03be33f40418ce5043e355c010822117d1020e00d803d1ada069c5ad84c90b1a06740418be901820aae5cf815318f5020e00d84ef09ba1e6c046403d830a006c01e82ab19c900f600d803d010600cc0e942ab8036020c10b8d148107006c155808d007a1fcc0418ce48557006c01e81e919fa088c0198ce48453006c35d8cc2810708b4238403d80362fa41148d15007a03145ad403d803608a468a803d00c2134a01ec01b0992135425f803f0452345466184b31ad200f41558082807b006c01e42ab80360fc401f8cc3011e024401380d5022e03bc60b80390c2600e415544d58036358c00d82291a2a330c26a81ad1ad212dc27d8d5d02d61a6438984bb1de9135600d82291a2a134e10b8ce4807b0efc1eb84b71dea3574398803d0d2108a600d8be9097e07a41148cfc897f006c5f4801b173e134c00d81d3034e006c25f44d381822d6a264c01b1ac512fe1178ce4897318b46b744b38036166c6b744ad803631e2254c10d00be04fa188c01b062112962b28530894308040e442838e2e07e4727425d859e067c12e8282893f126c253854d07e112665fe80211929124e5b08d75078635e2244c01b18ed11e60a18636819f0b6c067446f833218da225c01b174110de0c280710391092e16d824a886b180432044338b720a62203c3351b1208ca03ac02f00e90ffe07b843687e305cc0bb808e8307060c52643ef829e30aa1e7c0d30cd21c7c2434345879e)) (q (ReplayFast.packedGroup 6 0x11642d582d9107608ec4ad8169071a306c0ad80ab008e1a1434481851b7619a41948f89053616e413a84310192057a104c3b307bd065e0c2834d02220b9428c81c1032e0eb40c881d30a5a097410444218402011a078c0f10b7219540404379830a062c12443758e321c7435a870d08fe351427842e18842011a105c3b3083102de2dc824a80f306140e7824f048e183a023c047016e082c03c85311cc61c6405e86ef016e082c03c85311cc61c6405e80470c0e380c769837484ab0ecc20a40798416011c12a8719017a3b4c1bb807906e9095624380b684170de41058a8d016e011c12a8ed284170de402382e10c0e2c3c701820a85c301e405b80470476112c36c82e086f3011c05b84d709560de470186e480f3057403c44d7808e0d040238f7109560de402380b70ea6388441f8a8b14f217742b384670c5d12ae05b80470a220b821afc33906bd119e173852888970cfc293425d895609721f3c7a708950d3e701834e850705dc14143bf8a3238ea1d0c3bf07410e8e1df83a280530f9c01443df87be00a21f0c3e10051106e20d802887ab0f5401443d787ae00a21e8c3d100510f361e680288847146c01443f18a2e00a21eec3dd00510f4e1e9802880ff01fc01443b7876e00a21dac3b50051093e2338028807300e4127400187e20002106c3ff0419095605e871909ad011e05b856100f2267c2c0854f00521be4170804709061c6c3928dbb0daa1bd418c895d01c208ec211825513223264027899c8deb16042a7802909061c9436a85610dea01e237cc54f0052158403c858102060aec274454f8b02158403c854f05c21b9e6d482d18e4a1b54168454f808e16042b08079070e153c4ce46479b52117c08182bb0c8d158637382e10ac2011c00546e78b02267c05b8da90e4a1b540bf880d12b915864cf8581063205fc4ae455f880e2dc228ecf590051133e2b58606848f1474014419f8ac2157c0cf824686f3181c3738047016e133c6d68719017a0de41ba836f0ddf0ddc03c437986f2133a373c0470c0e1b6605b86d90dcb1bc403c46d981ee11ac05b8db300da3d4401486bb8906233c392439d974a0e745fa46af8d7603045f88bd117ae2fbc3578e2c8d772e345c98ba30e4e1abe6fc8264818f031c62c46ab8bca113a063cb3d018e2e221f1c3e300521aec5a746018d5e2cca228c5fd0c01101e6c883c31b0d06561f186aa82bb0b3c1a881950bce380c35e825908a2181c29782cf02ba2ebc20346d3983a2cac0628bb68d8b2cfc5918c5a88d311a401446c190aa2d02140c25f050115062a08d8489270f8c7ce802885f3124c107419d85f200a203ec07d03391aee68d83c31a41180630081c487cb0f9401446b783a6132c12446b383f2106213fc60f0ba209fc124401b87c6006c01446af978203045c246ad875205aa355c3c3005109260e98d090321013e173812b01ee27440c2824d05320eb42dc89c90726013c1248027061a064401080948d5304ac352ce87015239a4086c10d075901ee03d8028807f00fc0af45bf8c2a16fc14945078bd60b940c282890b72272440283970a0d1a8678b829286e306141b843b3876600a223cc47903ae2dfa246c48d005104de74981368c1b16ac72f86408acf177417388210f7218322b2c5dd0aca159c203c19f0435006600c8406868b00641a24435803210d21b1c01906c50db600c836c82470064091432780320c9a00ac01900290a5600c829489230064248432380320c8a00ec01900391a4600c875a8d1b00643cb4171803205c2119c01904651a2e00c8e24856700641594683803228f233fc01910c519ee00c88608cf300643db467780321ed2339c01910b105a600c81688ce3006450f466f80322a72333c01912c9197e00c8aa28cb7006450a46598032214232bc0191541194e00c8aa88c9f0064529464b8032259a322c019154d190600c8a548c7b006447e463b8032285a318c0191559186e00c8ab08c0f0064320460580322aaa301c019157117fe00c8ab28bef006455f45f180322a922f7c01911f517b600c89028bd3006447f45d58032235a2e3c01914b516de00c8a008b6b006452845af803223a22d5c01914ad16a600c88248b4700644b7459f803225aa2c0c01912d9157600c893e8aa700644b44551803225422a5c01912e1152600c88ae8a8f006450e453180322aea28fc019156d133e00c8aae8813006452e43758032296217bc61f19450a6e14d802885d313ec2ca8b36849706141658288841f0f8c01441259a5235f40108bfe8103020401440eb93ae00a2059c185039102c611d8254815b133c2a6402981d625fc05880eb116202cc4a98029015a0c64092845f1bd6169c4a085b9048e25f405880eb116202b40928da90e4a1b5405982e912a502c6075897f12ee0494014878b01d625f422e80b312a602b418c80b0805303ac014897a81d703ac01480b314ca02b456f833b024a0524390880c81d7092c10780eb041e092c05681250e92242a125c20f024a1e2c7bb80ad041e3dc4570420f824a02cc41480ad1c420e3453340eb815a0cec09283190c9e083c48340b3815a02cc05680eb024a00a4288897a81d700a409280eb05c225ec56981f3002e01e2075c0ad01670494075824b12fa2b1456a80b31b5a0bdc38c86af017a0ddc514424b881202b2014c1250052) (ReplayFast.packedGroup 6 0x1403b80c908be121438c80bd02b624f203cc077000a118c06480cf00f2011c120811b00e6144c25d8117015e05a459b81a7045e30c2057c16918a901e60648201015e13dc03b8463006e004c242871b1b760b940c28175039e01e2067c0370026033c0238201142221240cb40cf800a09042b5807700e6032425d8513014a033c08883951505044603b8463090a1c74374871b0de601cc71e83c70756105453d40cf80ee03241208073079e025c08b83f9064a038c00e40af80ee01cc2318005015e090406780c9090a0f3c38e83f90ea1033e120807708c6319c06440af8192011c10080130a3201dc0398463006e121438e86e907960f241ca8e39057205d403cc197141100160648013000a146402384f7048e102429f823f1ea9001600280c9090e1c6c6dd80790b7202ba03cc013006e16dc16c85df00f21902057c8050c8100160648013006e16dc2d4819f090e1c94336800500da011c3658550800b004c12780370b6e0b6406484a1000a0f9410783b3083d00de01b80af0aa100163208393000a18342818316815f01dc3ea80c880270324009895f0226144403b4013822601dc6198077022e044c067804712c20324088819303ae255c0b4823b015e004c0af41d78766106c34e4193819e011c03b81130582032423284850e4a1b5438c812912aa064c4ab8563003237ba0c9cd2f1cde08741188df0819f044c06780770582119453a8961003e121439286d5140d044e20485510b8e033c02380c91cc61c6405e80770226155c2b182630c9d044e03b8101003215d2067c077019e044c28880c88227033c4af8113048201dc4af81170ad6181c0b4811118ba328c0fe815e822714fc067807718662552088c0770582038c6fa8958821b07e420940f98bce044a067c0c900ee15442b58607002a16d432086910d41029e12783f1059e391a03bc077019101fe1a980bb04662fb203bc193021a029c03b80cf00fe03e2067c193014e01dc036808109061c9433680cf021a11b44aa40cf89061c94336871d0dd2033c086846d12b1033e22d8805072a16e41e584f7019d01de0eb82cd00ee07646d6871b1b7602041dc81e080ef075c12e8111015201dc1d6425d859a0ffa0ebc10d006e097450740a78326029c0eb425d9c4224f20ebc10d006e075c1558eb483c329cc07a895483b32a0407a895883af04340eb8a811c4225620ebc1d7021a29cc710895483af03dc6d6871b1b7636cc16683b908d1029e0c980a708d603e4099c0f71b6504360eb836d0266154407b812f0c82005c2db410b821604320ebceb5026704cc32080f703ad04ce2da836d0c8204cc03680811b5a1c743748453100a0e542dc83cb09ee122a0ebc15f012e01b42a880ab0809064e45680c90b5e388447b85af006e23540c980470f22067e0cf8f1c832722b42d788f90192121c38c80bd065603242d78e2111ee23c447684870e361bcc01b88d50a7e11d423b83fb052609c42dc829a825f11ac2c240f98aa200dc49e407f85ce029c03f869301f1029e06480f708d636cc4e680fd090e1c6405e82330ae901fe173812f01f2029c17380f7025611ac2ef81110302064c2f1844f0952076403f83b5004e06240eb80bb012907662ef846b089e032424181e10e36139c27684f31b76033c1cc85b9066a1d4c535865514ed064e02f83ac81f300dc0648a051412121c38d8dbb030a073c04040a780da03242358037014e2814504848708a61c743748f49075639141d940a788d6177c03680c9089e1aec1d94037806e25843fe80c8806f00dc0c981170192076430f80f904ba20c4416823512aa36b42aa8317067e1c6401d88c7017a05140538d0a84bb064c29f81e78f16011a07cc0c9006e076430f84870e3202f41bb80f883b307640c980f7019208d44aa8dad067e1c6c463864308ee1d0c14c41d98192064c24387190e361c7c05e86f30c861d1c0ec85eb03ce188423b84730c2a185c6d783fb12b21ec43d78395072e114c3c580470482046c2be84d90a6d079e0c980f7086507660c980f708660324243871b0c861c6405e80110c4211dc6d7895e832703240ec819311ee38844564193832607643c9878f019223c42298dad0e361c7c6dd87470bba079c023824105ca061419488ed0b7e046c29f80790afa16e413a84d9062e0a4c28384b51c61079e0ec88f1019226dc1df85b9049e09c418b41d98dce03220c9c8f901920b842b581030576064c06b8a8e83270324274824f077d03e6008895e81e30efc0234037819203c407c803712b103e615d828b019236b438d864301f218d419f81e7115a03dc14c819312a903e615c80c908a60aec15e8dad0e3636ec358804701f2011c06482b91b5a114c38d8dbb0d6203dc0ec80c908a60af4145895f068a2a3c463829908ee193207cc38d11ed03c606480f11506114c3fb896081e30324078825d106d03c606480f101f2032412ec33d0d0103e647886b912b103c60648285008e03c44ac8e2103b22a02078c0c908a636b43fb871d0f161c342de895e8193032450585ab01e22a1c73a895a81e3032450585ab14fa0b944ad83770d921a140c288f31b7603dc235848f053203c453740c98b561f4c53e80c9021e1a4c07b846b0f16256c4e6818b01f208ec1a080ab01020e9453784bb072a35d468d802117ed03263e98a7d11e6)))) (q (q (q (ReplayFast.packedGroup 6 0x3a404f81e9016a019c0e28037062a0b2c1a94037861e00dc00240e9838602ec20880c503ae02e41ea83d3030a023404980b5001a0e7c24a81e305de0c440468093016a011c010836b0c56002c6d2817d0d2a0c1c17b831c80ef031420f80c503ae02e40e183cd07a606140ec800501d201244c5809f03d2126c01b80f906a500de01b86070bba028c0b4807681d300141ea83cd07ae0f4c04684190286003c1cf81e101d2181c314815483c31a2c1a9862d081a0a7c39441d9818a075c05c81c307ae0f4c0c282ef03b202340bb81d503c2181c2ee821a83c3002c0e583a902f907660f4831483af02e40c281d302b20a1a062c0b903860f541eb81850836020c05d8495095e134414381d7018a07642d083ef039d07660e9814f0da5031614381d9018a0a1c2c685a102fa03dc34c81690e26089c65341d9818a1684285814f194503162b581d3029e311c36285891bd21a64389850509b203120ebc1d703a60e140a782ef01861b143698de90d2a0c1c18e861f1935075e2b5858d0b42335c1ed8be51b3a2dcc2a18d9e810702e40c2898b0105073e5ea8b4701822e420e5c37f07ce03041a140b9838602e420d84cd079a3c4c006800f016a153429584188173070c1eb841f0b321654789800d001e012405c81ca818b2f2c59e80c518b1071e6bf8d830ada36020e1c4bb038606140d683a1038e074a0e1c201097506fe5d68c0101822dca0dac143069e0d4c31941ad80920e8a0cfc381178e2f2c23e8bc8832f0ba430f80c51791065620d804683270c54002416186a20012089c5a1008d03a6074800a8223001401bc03705ad03ee0bd800481d30e741788bdf173603045aa403781d200da077c2eb0c0d03a63e182f305e233da032c065016903765fe8bf90ada2fea06ac62b06a227ec22740c99d620f92059c2e3010202ca063c041144d028e123834a8123020409f408f87ca12ec2af408985de0b22043c185032101660c287150322024c6f087150322000c0e1840f018e016461684e1183a12e40e98591008e06fc15c84f70a66021c2be874d0daa1784347869504da0c1c77b8db903f60b22043c185010e1c540c287f30321021e59780598006074c0e18591011100d620f800280130b7c6154003800631142448035010e315432e8059000631141118c310352069c0044087810e022611f8046810f06140018c45040231540478c990afe084464a4059830a000c043808f00b231140d48c31043e088c32e408780b2131c0c28003010e164c0c88049074a108a043c05907b22cdc2638003030a30946228489012207f45c3808903521784618868f0446373464a808705e62de2048c003030a024202cc003030a016404780919e2a064202cc1850006016404684cd0096057a043c1d10a42153202cc20103fa324c0238c910ada32545bc8003188a122401ac33505e6009618980048013324459b81951911000e0488b87008a0164612800303d6315419783bb05920bbc3978695060e00246488571192a0bbc244875d16f1002624481bd04fa31aa001c04500b230940488b8719263b0c34a830701222e1c0438b3701822f140228c930912057c001828f0a7e0c741778b7f092a012a001c09102be1a5c3318695060e1a3c324826d008a016461281d3010e2cdc5c380c1178a024c64984bd006a02740128c31000632440dc8c6b0012318c06e80a3192a17e4116828b0e463202051c48902862c14177829d1901000e34b85cd004a30c43318091008a01645c38c25006a0274001815f0d1e09b40438b37192612242b68b631ca6325464c8c890c1618b464b8c810c3e0d244c440258122057c5c38087166e03045e280670049021e0518091010d028e0228c9300b202440e981bb192232642b68c95184a2e1c7618695060e122477782ef063a187c64b815f0c5a143202cc09103ca07bc62a83bb192606d41bd40458122011419781e50122011419781eb1932324c0238b87184a00d4244858b192a148c02c8c9702c20a3c305815e80b312f430f827b01450116023804504023152022c0450122061411c804703a615fc64c4045808e08e404883bb00b2035464a805d008901660f781b500f1011604882390776074c02c80450191035611c83bb0082057a048c09101aa07a462a80e91902315405a80671862326410b862d192903a605a8067042630c206ac091178a05dc0268c9303d2315407d8215043a086402181ed186232546408c25035601840d680e9078a0fa46ec802718c60bbc1458efd0d1d021e5e2832f03ca2e1c0438c25006a07ac64984bd0182369c59b86970cc6027414783d9192208040d38047186215b4115865c80b3309451380d502f6024c1978bc5034e06ec6188c9100b2096c115828b06a6320206ac117184a2e1c0bb802701aa04440778c0e822300d47804045877630945c384cd008a04441ec83a51c3e3242088c57107b23242067c423008d03266128c991912163c2bf816b098232441d38c94815f1af400240a79dde104a03cc2b10b4a011a03bc2ff006f0c3c002c0050b6a01dc0648da90e3202f4002815b12a9004e16c85df077e111c7ad838c800b001403c80c9006e029c0098247049e0b643a78185008e16e403b845f090a1c6c6dd8719017a045c0ad8959065209d40b4896102be14fc04b8ea8814f029c0094037806e) (ReplayFast.packedGroup 6 0x262414e89948023084c22e81e10022121439286d504a10a7617183b9016509460bf80b1129d0046109819903c203dc1288433002109464a189471cee02ca109c0f70426061e0bf818505c6061c128421384262682116c17f067a2532109c1e1090e1c6c32180f708661b720f0c1e103ce09fa0f0c1e1042608b42438719017a0ddc0f38546845b084c0f084870e3202f476981e70bce08b43e2865283c3084c2f5845d090a1c6405e81e106ee3b4c32d85e7045a1f1433741e1842603d4001845d090a1c6405e85eb1da6071c109845d090a1c6405e83770bd6078405942138a96121c38d8dbb0cce154c0f385a30ad202ca0f0c4870e3636ec2a3863b0ad219c20bec29d02d205f41098549090e000c38c80bd06ee17540f081c6842705f414e8169053e121c11d80030e4a1b541518213045a22f405888aa854705a405d8dbf1776044c5e7429f82fa05a414f83410156000c185811308da1564036809700b10a7e11d842118b905f60b488b90ec205f410980ab1ee90a7614e88b90bd23dc4490429d853a27a42a4429d890e1c6405e828f1da622fa147c835090d0a1e18c817e8167108406780b284eb09d40c94285839207040308a2685070e4c27b83c30d8204ec59e42819682055459c427f84e2167a13ec0f3000909ee57b80f5131109c632b801f0a3d09be2f6869b0a95098e12383b707c9011e62e8c39042a2f3a009c013008d09862b584ba800b0a0400240a785de029a12fc56b083d09762b58378806b15ac01a40d581aa001203fc2ef00fd023e2b5808e84b71594002415d800a15ac0ae42598ad61ada126c56b04fd09261778cf0848b0bbc23c42418ad60922027c04f000908160238205000908ce1b7800480fb01f400242318ad6143a056c56b015908b61378004845715ac24f40698ad601a2113c38b008d08961578046824715ac091421d848a001210dc50900090866177832284271c0c0234001800200120c3c187008d084627f8004840f0b0c0024201871a011a0fdc56b06e507e62b5862283e70a8c00241e5849a00120f1c6ed008d078602386db000907662b58f8683af15ac15941d58ad63e520e7c4f90009072e27a8004838f1a0c00241c3892e011a0dfc56b093906d62b58db4834b15ac2dd40e181c200120cfc56b1e3505fe0bf8004833307cc0024197862200120c6ce03000906262b58e4e82870bbc0a1417d8c72011a0aac59b008d05062ca80468277162402341118a32011a077c261000903a6186800481bf096400240c584be0012061c2ef06a502e60c282e30601024e25684b90ae2138a041c1d5000901e63018e5f0bfd01de02f8a2680d705a40014067899a131c03c404b861e0442024c06b0552037a01bc31905b500560e183d5002a012410080b2803314fc023841b0b4202ec061861f0d8900560b48037002a262c00c80b903860f541eb83d3030a012c27d8067193a328461487270d321c4c1138ca50b122fcc31686290c0e2f343628c850bd6183c11281e9034a099466f406783860f4c1eb83d50172006400a898b02d200dc0258067008e106c2d080bb0186187c0cb8c5680cf070c1e98015131605a40338036809705a4025841b0b1202ec0cf40678ad6012e30385dd02a900de00a898b095e125404f80190172070c1e683d3030a00dc6518c2b19520ad40be861f0d2a0c1c18e82ef03c6312c1798c87054a0d4a01bc015131612bc00c81c307aa061403b803719ad012602580151316126c04f80490032070c1ea83d707a6081c09d820d028209a43038077193d012e00a801902d2053c14c40158096061405c81d30402070c20f8185017212bc046801907aa0f341eb83d301060544033841901261804062801504661c0430340c58c02102c023808d02ee0c4413485650c0e06fc0e781cb031a0d5c6384093830a02e4046801903860f541e683d707a618b40f081bf061a01da033c1c3095e125400c83d507ae0f4c0c28b7f012602d4033836b038a09a403b8037062218ac66b40838032020a025c0190096020e0af829902d100660628185017213444c5808d0106011c0e183d50a5e075400c81b501de071a062c185017213444c5808d031203140bd81e2818b16cc2d884d10106061405c898b03860f341eb83d301d203142274189830a02e4268898b011a05dc04181c307aa0f341eb818903ae05dc0cc81d916fe1acc20f41d9862218dc13582830389075e2688083030a02e44c5808d03860f341eb83d3036a03a4355830d018906d6268898b030a03a431581c307aa0f341eb83d306a60a7c22782ad038903a60c280b9011a134407481b502f7003c1cf40e9830a02e4046817709a2070c1ea83cd07ae0f4c0ea8199089e3b740e2860b064e057a062c08d02f605dc303843508a201ac079824c80ef031405c81c307aa0f5c1e9818500ee03a402381d7000a0d4c38086070a1e32f40e782f5195d075e02382ef062a073c303862d0c5617ac0eb80a302d2309a0ebc4b10ada336c65d84dd0c3e16b42e441cf99b215b42b98cdd196e37fc0e740e980ee031405c81c307aa0f5c1e98185062203a20e7c1e9039d03a600280e904661c04303850f05e232f2074c047199e13546658b431972181c2b6857305ea17ac2ee8ccd196232b43078dff03d206943574077896e00de06281d703860f541eb818500ee)) (q (ReplayFast.packedGroup 6 0x1843338553100a000c0ca8019002601843338553000e00e419a8011008e045c0b480450b721554071815f012e201400181950c96117c242871b1b761c6409486b5080a2e3c5f08e290232047410b843b03e60a5c2ae400780ae004c03086670022011c08b8169008a16e42a9855501c6057c04b880500060654325831f0a720fac18b839701ce039421286790cee117c242871902521c6c23d86190b4e1dd42fd814d00c610145f08e2900de137c21d8427000d018e0088047008a16e400980610aa6199c402811702d2000c0ca801880c3011c008845f090a1c6405e8ed3008e004422f84850e3202f47c580470022117c0308013032e1f9406f863a80c3072c023801108be015c242871d0e1a004c0cb80df0072196c3b382010cbd00e60088047008a16e408b81690aaa038c0cb826b04e608440af8097062e072c402839700060eb40ca80bb003201445db840500722ef202bc011022e05a402380450b72004c03084870e321c743928003017a04a4336867b0cfe152c2ff8555062e039440280e301ce0e5c0ca815f0c0a015c04b876d1d9e0a9c6bb81af1d320c7c19a806f028e148c26f843b032e0fcc0034061802617c2023c013008d01160098045008f19cc100827e808b0614023804501620044039845f090a1c745ab86e900c20ae414480e302420f24210875480c30044039801300c5011e008811700d601140588011084201840398013008e061411381c10572018e71c81050206196c1ca863a808f018c022801108420184039845f090a1c943368097019602940a9804680c701143ce8011022e10840a08043144e018c02e81c2816301140588061008a004408b816900060054210807308be1214392866d00b20a045978b35012e151414140b18022045c0228169084201cc22f84850e4a19b40588059165a2cbc04b8215019502c60098045002210840588073016e078c12580e30dd605c205bc011022e05a4001813b0282010c513805d177102c60228011022e05a4001807319522cfc089813b00c2316c6528217186d0186008811700c206840d586d1144d0116008811702d2000c0ca804500323dd2022c011022e05a4001819502aa050409d804480af004c008854b0ade1812022c011022e05a405d801917922f342388bc71796187c23e40198d1a004e00c80b1008a004c02b8a4c802702dc02280190026004422f84850e3202f408b81691342000c08085cb038d02de05880450032291c0098b0c816302c4008823b067a049c12780f0816300440228019022e2c341c182d10909011600c804500ae02c400882bb18362662058c0450dce0042022c04500af03c412782e50222004408b8421030a02c40ba828503a60644102800f049101160228019002229146d48719017a00440ad894c808b0a1c11d8011022e05a421084b8803302dc02b817d02ce02fc1c38421002236a439286d50e3636ec71082c1022e08ec4068365066a05a44a1894706b2065c012815f052215a42e1826b008a025c00c8ea8817f02dc02b8011017e035c2ed801102060b0418c8367066e0d5436680cf0d6a314411240bf82fa063a02bc0b702fa004423283c1090a015c51a80d7066e0614210837480af004423283c1090a1c74386871b0de61c6409480bd02fa059c160811702d2060c0af809700ae0ff405f8a41129e10ac74c843b0be902fe00882c102fa060c38e870d0e3202f46d8842b08c2265202bc0bf0022045c0b48003032a015a05fc01108ca121438e870d02fa0b0408f8a1909d1015e0088465090a1c745ab870d0e3636ec38c847b02fa2be451d84250b8a1ccc27880bf00ae10a20bec167016e17ac21082cb086d059e05b801102ce061c0be8073019e10841b8418781c600441608465022e05a41e0867d090a0da40398719131204a41de8003087a06544c683811c51059e07180110582059c0c1c011078224ec1b4894e82cf038c00882c10bd6045c6fa81690606016c1b08946816f004403682c1016e038c0b385eb0f5a05f600882c101c605f205bc06d00220b0423285eb03061eb424284810e3a26543868b571c6e10a450c80b7129d060e008811702d201b4160805b030636a4323871d0e1a2d5c0ed843f1432160c2dc824b128d060e008811702d2016c03685eb06061bf43fd817f129105f62f5801102ce37d418141678cfa004208fc01100e62d5c22182d504ae047a03dc24f00f60edc1318015005102c621080a1030a0a12011c433100900460be801103ce008c0f080b113063dc40f080b113062bc40cc8e750f2902c605880f7030d02c60588f7103c102c60b380b11332170c22b80f703c21b743bd87770dee1c3432a8e5b08d225240408db2816326642e1845703c206644a48e5b0ed61b5405840b3816a0952011c1e70f5900460be80b30022121c38c80bd1da6079c0cc81e1090e1c943368719017a00441bb85590306008a059c17d002207841098f711c42079c0cc8a3306ee02f438c84830165084e0be81e1002238842438719017a084c0cc837702fa00440f381e10682121c392866d0daa1c6405e8819103602ac384832b0ab2058c0a381450136041c32886bf058d084e38d86430e321b0c05e8e2102920cec19885cb168a0c6430c82d28023079c109845d03c203dc0088251063210cc2d3425184261174242871b1b76) (ReplayFast.packedGroup 6 0x2ac1a081af065615640b1802b028e051404e81070cc10106020801f0632260c19c818880833dc400f403f82fe28ba004c05b02be038c0048041046a116408b801f000600540f1803f05be13bc72f842f0632260c37f817f017a0ddc517403f82be011c00181e103c60ecc1278f4901b617740c284d30632086c123807b027a045406a8207007d016e11a801f02b20064001801503c6016c62984b90a4a0b7c18c8c1d03da09cc0c9405b846a007c0048047000607840f183b3049e3d2400a8159013e07d40f481fd00de0b7c2778c8b0632187c10d819300b63232037c003002a134c60483190436064c02dc0650b66062c359404180b60104487405b8082007c0378af100b6260a037c87d0d49010602085eb003e1aa445981370de205fc46d40578256057c085869e8083011c004c00303c600546478185001100de0a4834702c9007e32b801f046a36b438c80bd0082196c01b817f0bde1a6c33340418cae121c38c80bd06ee199a00fc6570cbe398c38e86e90e1a011c00f85ef046a170c3878141030a0b7c14a8c2a803f03dc02380410172007a020c6570cbe398c38d8dbb08ba08d42e1842d072603dc38e80470572010407881e300e2101a020c0f7052a147201bc6671da608ca00fc01f0cbe0b9432b82351b5a1c6c6dd8453075e353c6a680b10c3e078c2168f11030a32fa00fc657046a398c38e870d0e3636ec22e86591b8e170c2c180d7085a17cc2ed85d70bb200ec065865b06b60b2c0378d4e8017010403b8047001631c40398d4f0032343c0fb839102d1002e02b801f006e247c03b804700160d5c4cc8057011e291407b82990b720614020804700e6031c09c83770d0a3aa404b81d906020672063c06d0349023e03b801900ae07c44cc811306323da201bc07700ae011c15d8a450a2a07c200fc0770582010402b801f0ec206141c8401f80ae01dc00f82bd058200dc3b08199129101de13f805780ae27a403b405780ee01040238057011e01cc7cb80c718e2328c06f863d02420afc10e863a81bf048451880f700e1031e731871b00e63cca047c057008e023c0c68546811f1bc403b4057811e01dc243871f0e8e1c943368719017a010402380730032015c2ab86f1031a18bc222844d02b6059c472806d1dd9023e71080778082011c03b808e812301cc243871f0e8e015c2ab871b1b761bcc5c7837d014a082a047c01300e6168c3e78487051e1c7c0c68747129a015c00886e70aae13dc45e86330c5e061407b8445089a17944e5813f03ca136c03e80e90042027c04a407780e6398c38f87470e36190c38e8041008e004c08e819f02aa155c27b8077011e18640b88620811f0d8c319862f066a1114226808f01ee0242047c3330a9101de039801302aa044c0c686330c5e0cd402580810e16063a025c445089200a400a808e80830ae403b8019018e0104731845d0e4a046c36a855706ca0cd40914041818e01dc00c80410096011c039801f039a368c69681eb03fa064c171816907d9031e03b80410572031c4cc817f1cc22912063c0770032010415c80c7132636b439286d5045a0d92063c0190682167203bc047008209fc02582b900ee031c2a9817f0de218ea063ce630e3a1c3438d807303aa170c6e38583060a3aa407185db012e094c0af8d3b01ea037c2ae4077808209fc2d1817f0de2151a020c04100ee186c020807704fe11747b7855280ef09fc30c81bf08a63dbc0b840418572071a01fc03f00820f4407c405f80e60a8201fc05f00ee031c01f40b784d2064a025c04b037209dc13c804b098a0b9414685d3037a0b8c21c816903b2027c2628047188e01940ca80028097012c13c815f05c605a2025c2e505c6012c0908169008e02da025c2e5008e09ac16581e90096030c0c941fb97fe341c0fcc22119dd02de6518c5d016e327a09ec1e3027907ce265806283cf088c02b419d9b020084285413d83c200541d9819c821f0ecc0f040938aae015a00bc23515e6024c00b89888127024c51a8913021e2bcc0f380f7059a09ec09e800303c611a20f8c0470319079e579810f01ee121c4e689890e4a01b43368166812728d4579817f0e922622003c093000d00b60168006806f00dc00341e384c2001a0f0c25f000d077612e800683b711040034035806a001a06ec0dd000d023e047800682bb057400341d984b2001a0ebc24d000d07562df80068397090400341c786be001a0e1c231000d02b60568006838308ac003406980d2001a091c123000d06fe14980068237046c00341b5865a001a0d7c1f1000d06960ee800683431cd4003419f8fc6001a0cbc1fb000d06560fc8006832308dc003418f8c7e001a0c4c635000d061e313800683070764003417d83ae001a0b2c165000d05d60ea800682cf1b2c00341558a02001a0a6cdd3000d05066a98006827706fc0034127836a001a090c1a5000d047e1d88006823b39740034119833e001a089cb1f000d04467218006820b3bc4003410396da001a080c9a5000d03c6477800681cf1dcc00340d78eca001a067c189000d032e27e8006817f14f400340b78ae6001a058c53b000d01ce29f800680df14d400340638e7e001a030c577000d015e2bc8006808f133c00340458ab6001a01cc57b000d006611e8006802708fc00340118afa001e0238011022e05a402285b90026))) (q (q (ReplayFast.packedGroup 6 0x33b2021c0b10c163ac201fc00900e604d42278b6b02161b7a015c07103c601ba013c001001205a400c800b0bba01cc6918071026a04f200bc0090002001418c801d003e18b400580730002006412381e31a46364c0d4802119da08bc5fd40058012000400e8319003e002c00285fd0012002c0a882dc800b002409d8161001605a4173821b091607cc00b852d032609cc00289d109b60eb40cd8021012a01f40e2401f8012002c0b482e70bba0094041801f030605d4245401f801205a400580731af601c409a8076803b0074000800900161774039801902d211ac1738eeb032e34ac6cb81bb00ed007600480010016177431785571c1e0cd40398019023a1d3436a801f003a328a00fc0010032207a00ec9ab02090006000801d0056180a00ec01f0bba010c176801d0002009c769859e803b0024000861900e6010c00f846b003a08e401f402780021864021801f08d6007411c8026808701ac02d804f0012007c00e81e3048e01dc0db824f058a16e402d800100e61864021862080b717a400e82390002007c0b4859f0432000c055807700da055a027c26f000100fe34286890c861d1c01f8102808718243bd4027804e121a01bcee9008100760c28001003e010c2ee801d049e11ac2f480370b3d007600f82e5009e016c76a81cb003a18c202dc0090c0601cc2dc81d9012e2d4c318404f801200043018073003e0b9430c8247058a16e4310877b0cd606140ec81c9012e01b40274043808603dc02d407783c6091c09e405b8382007c02181dd003e0bb42358097013e0284085801300b601b41e7405b841a053c09f4043803e05a424380030e4a078c3368247027a01b40218097009f004c0694043890e1c6405e80011da6002400f854905ca36a438d8dbb030a07742a9805b03b2038c4dd829a805727a42a54027801201cc38d871f0c861d1c31081b50c49001e2ee81268003001c000801f0c62057410d82e5030a016c04f801d048e01ec13e83ac803b00241ca81ad0026078c68d40078002007c10d8239000e191400e81fd03d600942cf83350156009c0f1838f0bd202a42338021082d009e00f801d03d6064c0628001000e19140ae824f0766091c03d806f022a3d2200ec0090002007c3018073007a0c6c36389e104360614013808d01f600ac03881e3048e01ec03780f3003900ae5d4872f19a5009e0048001003e001c322860300e618c410d80a1013e07a40c984a501de0314101802700f60e540f183a31b09001e0048001023e180a000c17f000e00040158175015a007c2ee80170276054402181eb016e0b14223804e8087007c17284da80570004003801f0bba14ac07b8151003e00d400180710082274c20c401783e6020c13a4007800e000409d801f0bba086c0f1802b092a14ac04181cf023202bc0c98017000605a423582e70952066c021827303b2008404a807d08a1010e16e801e8057000400f818b00c5005e004800709061c6c37980010a66025c190808e800f00040038175003e093c2ee81f31d21001e00b80010106064c00f852b015e093c09d84870e3202f4015800704720b9426d8273058900ae33883770a95001e0048001003e14ac243871b0c861bcc00b824f000e05a4173848b0b7204041c98076800f0024000815f0006025c0fe81e1011e02440034017848e007a000c009005602e404e815f01c6005c1d9801f049e121c392871f0cda1d1c000854b00f2059c0a6806d07f200a427b819e8003002401580b9013a057c243871f0e8e007c00b824f07663d240398ca3018e032402c804300023ba2064c009049e08e408e824700f6155c06a82ea818f057c00f824f1e9204b41238028813b00ac0ac8097011e027400484870e361bcc0398ea9080210ac60840b9805600d200bc02b002d02c627b80ca805702c401581e300e2007c2ee8169049e04c41238610805700246cb8111013a2eac1fc802a8163002424387190252007c0a980b10172031c5d48ba700e617fc0ed8013072a18141e7824f076601b41f040b98162007c06480b90012121c38c812903b618142ff801f00560e5412782470411035e0048f631a45032600481530136121c38f8747018e061406440cb8a82083a064c00900e600f40e98cd3047200443ab8612818f007c05cc07103c6091c0378168816300240a9801f0bba121c38f87470e36190c3798393030a074c11c802b0202017c17281b502fa05a2015c01f0bfe01e40158316813b025c24387250cda05342a5408f890e1c94336814d0aa501de04080c8803f002400f827f001601dc22e808f008e06343f28670811f007c03b8f7704e101de004800b0a9501c60f1810e80df11a40408028809f000c020c1e3091a078201fc1b50c4100a6014801507c900ae07185b905b9007e004800b0bed005e0f180028013005c00485f0802f005c004c01f00120104015803f1306250c03788b3090e1c6c6dd8387130e0384027406f805600fc4a189830dce007a01fc04102fd00ae0378041033201c401f8807101200aa01fc041007d01c6004806f01ee010400f828b067e0424378887d1cea0ddc0d28b1515e21a2403682b908d6177433486a70e8e3ac425481810532061427585cf03222b9412d86b3004218da027c04f046901be0b4800880b7074c0e5813b0986136a015c01f090e1c943368719017a) (ReplayFast.packedGroup 6 0xe7c034802c803b002400681e1004a07ac26681050c5e0e7c04289b5009606a40fd4009801a078401281df16362c6411c8d87001214cc0fe81eb1756341c00e80230d8e006c17e82fb003e1b846778745034e009a011c00d03c2061466a839b1b0d007e17e82fb0dc21d140f34009801a0784012818519aa361c0ef8b1b163208e46cb80090046007c0f48d0702d61a54183801b05fa0bec37086650e8a009c03681a703f20332013c239041e13dc0d48039044633ba012c025001a00d2012c025001a004c0f08153172e00840438d29008e093c2f5852d03de05d40f980631966348416284cd0c26083c34c81ab0e260994670402582a61072002c005070100262c3800880470fe400440218136002200fc3f5001100761fb800880030d5c000401b800a0c7200cc0051475005605f80088023001457e400f800a2632006c00b001a005409e80110766006c0b4815f049e3d2477482d90e9e003c0b98177094e07cc046400f800200140068015001604f400883b3003605a40af824f1e923ba416c874f01fa003c00f801902fe178c2e886b3014a03443328669017a1c7c2e5801c803717741278f49026a04b40af40158002001400583b3001a003c00f80150032011c3d684870e4a1c7c336874701a2029400d8009191e10641fc8092803f01b4060813d0052011c222846902d22f3c6ff862e801f002c008800d0766003c036813d0052011c23481691715003e005800d0056003a008c00d0016025c00881c1003e011c2ee813d00da003c0858040803f000400c8c5d003700ac0b440118016025c00683b303ea07a400080050012005400c806f02d2003c036813d0386011c3d68243191e327c5898b111856312c2438b8f017e0e2401883f51a8e1c9c38c872500a6022c34780751b9a0c2470280ff01ca052c3ba80d8801f00140008019001e0f3c0698921056e1992006c00b07aa0f74006801100350076243899a80230014000800909ee006412380470f5a121c38f8747002214cc1fc87410ec6323c0d481b302d233ac668811700a9006e0068001000a13dc00c8247008e1eb41338b99171e06840d4822f172900360008005012e13dc00c83b3048e1eb42438b8f079e1c7c3a380e6801701ac00583b308d2003404083e0801f00040028019079e266a006c00b076601bc0058d39001a003c059400b80d6002c0028995001200144cd80f70045002e000800500060d04005801b003a007c0128021199235d435684c8804b00040028019097e346c3568cb2803f00041a08003003e00840d981b105f1007e000801d0006006468d8389003e2e5c2e0809f029e07fc01981ed028e051405a8c151a4633846798051007605b42cb401f8012000400c8d1b0712007405583410132026c06b81ef19e605bc00f86890656058c0a281070ca21a8c0e885210159007e00480010032035c0f78cf31a360fe4334874706ba01b41f184f7034601841118ce0803b000400480ab0682000c00c81491da6170434480970cd21d1c1ae806d003a0f8c0448d1b01ae13dc0d181ef07f20184670822319e5007600480010032008417c8d7509ee0fe4008401b801602ac0018bf7003a2f4c0b5868f0d2a09b433a801b002d0076000801917b606cc0d88492801700040c283410006002c0a48ed30b821a2404b8747003a0224010801f011a029c2248244803f132429981eb099a340417a8d3302f2007c251810d0892049a00fc0010032024c237401d800202ac0058ed30d1219a41ae818500062f4c2f0868f0d2a09b433a801b82a20004004834101562fb4061828b1da61a24334835d0d4e1a1c37481490b82026c00c8bb504aa105c20a838f0aae0eac07687e7147e1152005c0ab030a002c00bc001000a00645ed8bd309ca005c18e81bb0d8e1b8c5fc400b8002000c1a080ab001603ac09183a10042019a00bc00509ca2f4c592831d005e1dba005c001003204940b4862d17da081c05a815113a21242003c18d02c22fb410380b502a20174023812f02d100160048073000a00f400381750a5a130c0828013002e12fc0d48402800f0024009801700e6001401e81df097e07ac003801b034e12cc20182290c5a087c2644007801200040028073007a004c0058393099a017c3678006802f00040048073000a00f400b810500e2078420c80a50016078c1278019003a04f403682e5058a16e4068877d030d007600481e3048e002a00bc00900e6001401e84c30996002c0f1824f0dad0016004800b05ca002400080050632005c00e821b001617740018041003e015c085812d00b1007e00480010016001400181e30632005c00e85dd0082000400c8319003e027c0268065032630ec5dd8049044230b200fc24f02be091c0eb401d8012002c2ee81fd03d6057c0128161000600dc03b4017801200040058319003a001400b8009001617740398003190601c40f181e100ee18b40b08041048e01ec04089fb02be187420c40178012000418c8073066a0d5c012801705ca31b200bc00103d60b941ac40058012000418c801d00161774039816905ce001419a8357004a020c00b85fd02ea352c0f180a2802f002400582e70bba01cc24581830056352a002c0090002002c0b482e708d60c6400e821b0bba01cc00f862d000a005c2458027004200ac6c980dd1b1a00fc02181a7045e)) (q (ReplayFast.packedGroup 2 0x1c00c4009830a00340f08015001a07840358009008e093c05d8005002e04cc03f4015810201aa004c01d00120094006818503c2005400f81e1019e06a4016401583c2365c00a8cd503be33bc00f81e9175600846d38695060e006c011806902f6050a011cd99005a08bc69c89b517fd007e04680a11c0e) (ReplayFast.packedGroup 1 0x4c00481e3001601ac00180bb000a2f6c2728bff008e0bb45f1800117da18b424c8045001e004422d87e51ede))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28395 : (runProg 6 (evenMask 217) (s28395,get4 s28395 0) p28395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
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
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h23 h40 h64 h78 h79 h84 h87 h90 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u109 (R u78 Z2359 78) 109) 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u126 := (R u110 (R u109 (R u78 Z2365 78) 109) 110)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s28395 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4470,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1142,Z5653,Z1142,Z1142⟩,⟨(R (R Z1969 u40 40) u46 46),(R Z7166 u64 64),(R (R Z1969 u40 40) u46 46),(R (R Z1969 u40 40) u46 46)⟩,Z3091⟩,⟨⟨(R u84 Z187 84),(R Z4640 u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u90 Z1354 90),(R Z5740 u106 106),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R (R (R Z2456 u40 40) u46 46) u64 64),(R (R Z7371 u16 16) u40 40),(R (R (R Z2456 u40 40) u46 46) u64 64),(R (R (R Z2456 u40 40) u46 46) u64 64)⟩,Z3439⟩,⟨⟨(R u43 Z519 43),Z5017,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1489,(R (R Z5854 u106 106) u112 112),Z1489,Z1489⟩,⟨Z2645,(R Z7606 u40 40),Z2645,Z2645⟩,Z3708⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (R (R Z5286 u79 79) u102 102) u106 106),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1674,(R Z6920 u16 16),Z1674,Z1674⟩,⟨Z2869,(R Z7814 u64 64),Z2869,Z2869⟩,(R Z4056 u79 79)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4507 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1160 23),Z5673,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z7299 u16 16),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u78 Z290 78),(R (R Z4704 u112 112) u126 126),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1393,(R (R Z5763 u102 102) u112 112),Z1393,Z1393⟩,⟨(R u113 Z2513 113),(R Z7393 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3521⟩,⟨⟨(R Z587 u16 16),(R (R Z5049 u112 112) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1546 90),(R Z6730 u64 64),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨Z2681,(R Z7673 u40 40),Z2681,Z2681⟩,Z3762⟩,⟨⟨(R u84 Z1018 84),(R (R Z5310 u79 79) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1778 u102 102) u106 106),(R Z7008 u64 64),(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨Z2886,(R Z7848 u64 64),Z2886,Z2886⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4540,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1221 8),(R (R Z5696 u106 106) u126 126),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2225 43),(R Z7323 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z3316 u112 112) u126 126)⟩,⟨⟨(R u8 Z354 8),(R Z4954 u22 22),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1432,(R Z5789 u102 102),Z1432,Z1432⟩,⟨(R u49 Z2532 49),Z7453,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3587⟩,⟨⟨Z616,(R Z5249 u79 79),Z616,Z616⟩,⟨(R u23 Z1580 23),(R (R Z6778 u16 16) u64 64),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨Z2751,Z7737,Z2751,Z2751⟩,Z3818⟩,⟨⟨(R u84 Z1037 84),(R (R Z5459 u22 22) u112 112),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1840,(R Z7060 u16 16),Z1840,Z1840⟩,Z2957,(R Z4228 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4581 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1287 90),(R Z5719 u106 106),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2250 43),(R Z7345 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3375⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R Z4997 u112 112),(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,⟨(R u90 Z1452 90),(R Z5814 u126 126),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u49 Z2588 49),(R Z7506 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3644⟩,⟨⟨(R Z748 u16 16),(R (R Z5266 u79 79) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6857 u40 40),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u127 Z2818 127),(R Z7782 u40 40),(R u127 Z2818 127),(R u127 Z2818 127)⟩,Z3858⟩,⟨⟨Z1093,(R (R Z5481 u22 22) u102 102),Z1093,Z1093⟩,⟨Z1885,Z7129,Z1885,Z1885⟩,(R u127 (R u107 Z3037 107) 127),(R Z4328 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4483 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1147,(R Z5657 u106 106),Z1147,Z1147⟩,⟨(R Z2020 u40 40),(R Z7173 u16 16),(R Z2020 u40 40),(R Z2020 u40 40)⟩,Z3099⟩,⟨⟨(R u1 Z200 1),Z4660,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1359 90),(R (R Z5745 u112 112) u126 126),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7377 u16 16) u40 40),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3464⟩,⟨⟨(R u43 Z531 43),(R Z5024 u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1494,(R Z5863 u112 112),Z1494,Z1494⟩,⟨Z2659,(R Z7629 u64 64),Z2659,Z2659⟩,Z3715⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R (R (R Z5290 u79 79) u102 102) u126 126),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6929 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2874,(R Z7829 u64 64),Z2874,Z2874⟩,(R Z4064 u22 22)⟩⟩,⟨⟨⟨Z35,Z4518,Z35,Z35⟩,⟨(R u23 Z1164 23),Z5677,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7305 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u127 Z3242 127)⟩,⟨⟨(R u8 Z305 8),(R (R Z4922 u22 22) u79 79),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1400,Z5771,Z1400,Z1400⟩,⟨(R u113 Z2518 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3543⟩,⟨⟨(R Z591 u16 16),(R (R Z5211 u22 22) u79 79),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u90 (R u78 Z1551 78) 90),(R Z6758 u40 40),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u49 Z2694 49),(R (R Z7677 u40 40) u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3767⟩,⟨⟨(R u84 Z1022 84),(R (R Z5446 u22 22) u102 102),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1782 u102 102) u106 106),(R Z7023 u40 40),(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,Z2892,(R (R Z4196 u22 22) u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4546 u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1245 84),Z5702,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u107 Z2238 107),(R Z7329 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3320⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4959 u22 22),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u90 Z1440 90),(R Z5797 u112 112),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u113 Z2552 113),(R Z7462 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3602⟩,⟨⟨(R u45 Z634 45),(R (R Z5253 u79 79) u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u23 Z1589 23),Z6799,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨Z2764,(R Z7753 u64 64),Z2764,Z2764⟩,Z3830⟩,⟨⟨(R u84 Z1041 84),(R Z5464 u22 22),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1862 u40 40),(R Z7064 u16 16),(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R Z2968 u26 26),(R (R Z4236 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4594,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1336 90),(R Z5723 u126 126),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2277 107),(R Z7354 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3395⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z5002,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u84 Z1457 84),(R (R Z5824 u102 102) u106 106),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u113 Z2604 113),Z7548,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3654⟩,⟨⟨(R (R (R Z828 u72 72) u79 79) u112 112),(R (R Z5271 u79 79) u106 106),(R (R (R Z828 u72 72) u79 79) u112 112),(R (R (R Z828 u72 72) u79 79) u112 112)⟩,⟨Z1654,(R Z6869 u40 40),Z1654,Z1654⟩,⟨(R Z2836 u87 87),Z7787,(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3863⟩,⟨⟨Z1124,(R (R Z5489 u22 22) u112 112),Z1124,Z1124⟩,⟨Z1889,Z7141,Z1889,Z1889⟩,(R u107 Z3045 107),(R Z4332 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4495 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1152 23),(R Z5661 u126 126),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2032,(R Z7184 u16 16),Z2032,Z2032⟩,Z3103⟩,⟨⟨(R u65 Z226 65),(R (R Z4676 u106 106) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1365,(R Z5753 u102 102),Z1365,Z1365⟩,⟨(R u49 Z2505 49),(R (R Z7383 u16 16) u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3489⟩,⟨⟨(R u107 Z554 107),(R Z5032 u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1515 u77 77) u125 125),(R (R Z6289 u16 16) u64 64),(R (R Z1515 u77 77) u125 125),(R (R Z1515 u77 77) u125 125)⟩,⟨(R u84 Z2667 84),Z7652,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3733⟩,⟨⟨Z936,(R (R Z5299 u79 79) u106 106),Z936,Z936⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6945 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2878,(R (R Z7836 u40 40) u64 64),Z2878,Z2878⟩,Z4078⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4523 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1168 23),(R Z5683 u102 102),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R Z2178 u46 46),(R (R Z7314 u16 16) u40 40),(R Z2178 u46 46),(R Z2178 u46 46)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨(R u23 Z314 23),(R Z4928 u79 79),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1408,(R Z5776 u106 106),Z1408,Z1408⟩,⟨(R u49 Z2523 49),Z7426,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3560⟩,⟨⟨Z597,(R (R Z5215 u22 22) u79 79),Z597,Z597⟩,⟨(R u78 Z1559 78),(R Z6770 u16 16),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R (R Z2731 u101 101) u125 125),(R Z7704 u64 64),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩,Z3794⟩,⟨⟨(R u84 Z1027 84),(R Z5450 u22 22),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1807,(R Z7033 u64 64),Z1807,Z1807⟩,(R u113 Z2921 113),(R Z4211 u79 79)⟩⟩,⟨⟨⟨Z88,(R Z4557 u102 102),Z88,Z88⟩,⟨(R Z1275 u26 26),(R Z5709 u102 102),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2242,(R Z7335 u16 16),Z2242,Z2242⟩,Z3325⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z4963 u22 22),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u84 Z1444 84),(R (R Z5802 u106 106) u112 112),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u113 Z2556 113),(R Z7473 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3616⟩,⟨⟨(R u110 (R u78 Z710 78) 110),(R Z5258 u79 79),(R u110 (R u78 Z710 78) 110),(R u110 (R u78 Z710 78) 110)⟩,⟨(R u127 Z1611 127),(R Z6828 u64 64),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R (R Z2784 u102 102) u126 126),Z7766,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩,Z3837⟩,⟨⟨(R Z1067 u22 22),(R (R Z5468 u22 22) u112 112),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1870,Z7074,Z1870,Z1870⟩,(R u90 Z2987 90),(R Z4244 u79 79)⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z4604 u112 112),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u90 Z1341 90),(R Z5728 u102 102),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 Z2308 45),(R (R Z7361 u16 16) u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3412⟩,⟨⟨(R u90 Z488 90),(R Z5006 u106 106),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1467,(R (R Z5829 u102 102) u112 112),Z1467,Z1467⟩,⟨(R u113 Z2616 113),(R Z7563 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3670⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5275 u79 79) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1660,(R (R Z6873 u40 40) u64 64),Z1660,Z1660⟩,⟨Z2847,(R Z7795 u64 64),Z2847,Z2847⟩,Z3873⟩,⟨⟨Z1131,(R (R Z5496 u22 22) u106 106),Z1131,Z1131⟩,⟨(R u45 Z1905 45),Z7148,(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R Z3073 u64 64),(R (R Z4350 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4501,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1156 23),(R Z5667 u112 112),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R (R Z2048 u101 101) u111 111),(R Z7279 u40 40),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u8 Z251 8),(R Z4694 u112 112),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1386,Z5758,Z1386,Z1386⟩,⟨(R u113 Z2509 113),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3496⟩,⟨⟨Z567,(R Z5044 u106 106),Z567,Z567⟩,⟨Z1523,(R (R Z6669 u40 40) u64 64),Z1523,Z1523⟩,⟨(R u84 Z2672 84),Z7665,(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3758⟩,⟨⟨(R u84 Z971 84),(R (R Z5304 u79 79) u112 112),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1749,(R Z6981 u64 64),Z1749,Z1749⟩,⟨Z2882,(R (R Z7841 u40 40) u64 64),Z2882,Z2882⟩,(R Z4092 u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4532 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1201,Z5689,Z1201,Z1201⟩,⟨(R u43 Z2218 43),(R (R Z7319 u16 16) u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u127 Z3295 127)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4932 u79 79) u112 112),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1413,(R (R Z5781 u112 112) u126 126),Z1413,Z1413⟩,⟨(R u49 Z2527 49),Z7436,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3578⟩,⟨⟨Z612,(R (R Z5219 u22 22) u79 79),Z612,Z612⟩,⟨(R u23 Z1574 23),(R Z6774 u16 16),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨Z2742,(R (R Z7722 u40 40) u64 64),Z2742,Z2742⟩,Z3811⟩,⟨⟨(R u84 Z1033 84),(R Z5455 u22 22),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u107 Z1827 107),(R Z7054 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2946,(R Z4216 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4570 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1281 90),Z5713,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2246 43),(R Z7340 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3337⟩,⟨⟨Z429,Z4993,Z429,Z429⟩,⟨(R u84 Z1448 84),(R Z5807 u112 112),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u49 Z2576 49),(R Z7485 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3632⟩,⟨⟨(R u110 (R u78 Z715 78) 110),(R (R Z5262 u79 79) u106 106),(R u110 (R u78 Z715 78) 110),(R u110 (R u78 Z715 78) 110)⟩,⟨Z1627,(R Z6850 u40 40),Z1627,Z1627⟩,⟨(R u23 Z2791 23),(R Z7775 u64 64),(R u23 Z2791 23),(R u23 Z2791 23)⟩,Z3845⟩,⟨⟨Z1088,(R (R Z5475 u22 22) u106 106),Z1088,Z1088⟩,⟨Z1879,Z7110,Z1879,Z1879⟩,(R u43 Z3007 43),(R Z4324 u22 22)⟩⟩,⟨⟨⟨Z176,(R (R Z4626 u102 102) u106 106),Z176,Z176⟩,⟨(R u90 Z1349 90),Z5734,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z7365 u16 16),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3432⟩,⟨⟨(R u90 Z499 90),(R Z5010 u126 126),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1473,(R (R Z5841 u106 106) u126 126),Z1473,Z1473⟩,⟨Z2633,(R Z7596 u64 64),Z2633,Z2633⟩,Z3682⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5280 u79 79) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1670,(R Z6885 u16 16),Z1670,Z1670⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7803 u40 40),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,Z3877⟩,⟨⟨Z1135,(R (R (R Z5501 u22 22) u112 112) u126 126),Z1135,Z1135⟩,⟨Z1962,(R Z7158 u40 40),Z1962,Z1962⟩,(R Z3077 u64 64),(R Z4355 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4472,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1143,Z5654,Z1143,Z1143⟩,⟨Z1996,(R Z7169 u64 64),Z1996,Z1996⟩,Z3094⟩,⟨⟨(R Z189 u72 72),(R (R Z4644 u102 102) u126 126),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1355 90),(R (R Z5741 u106 106) u126 126),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u46 46),(R Z7373 u16 16),(R (R (R Z2457 u16 16) u40 40) u46 46),(R (R (R Z2457 u16 16) u40 40) u46 46)⟩,Z3460⟩,⟨⟨(R u43 Z522 43),(R Z5019 u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1490,(R (R (R Z5855 u106 106) u112 112) u126 126),Z1490,Z1490⟩,⟨(R Z2650 u20 20),Z7608,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3710⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R (R Z5287 u79 79) u102 102) u112 112),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1675,(R Z6923 u16 16),Z1675,Z1675⟩,⟨Z2870,(R Z7816 u64 64),Z2870,Z2870⟩,(R Z4061 u22 22)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4508 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1161 23),(R Z5674 u106 106),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R (R (R Z2101 u72 72) u102 102) u112 112),(R Z7300 u16 16),(R (R (R Z2101 u72 72) u102 102) u112 112),(R (R (R Z2101 u72 72) u102 102) u112 112)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4712,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1397,(R Z5765 u102 102),Z1397,Z1397⟩,⟨(R u113 Z2515 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3524⟩,⟨⟨(R Z588 u16 16),(R Z5052 u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1547,(R Z6732 u16 16),Z1547,Z1547⟩,⟨(R u49 Z2682 49),(R Z7674 u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3763⟩,⟨⟨(R u84 Z1019 84),(R Z5443 u22 22),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1779 u102 102) u106 106),Z7011,(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨Z2888,(R Z7851 u64 64),Z2888,Z2888⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4541,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1238 84),(R Z5698 u112 112),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u107 Z2228 107),(R Z7324 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3317⟩,⟨⟨(R u8 Z356 8),(R Z4955 u22 22),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R Z1434 u20 20) u26 26),(R (R Z5791 u102 102) u112 112),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u113 Z2549 113),Z7457,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3589⟩,⟨⟨Z617,(R (R Z5250 u79 79) u102 102),Z617,Z617⟩,⟨(R u23 Z1583 23),Z6785,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R Z2756 u22 22),(R Z7740 u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3823⟩,⟨⟨(R u84 Z1038 84),(R Z5460 u22 22),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1853,(R Z7061 u16 16),Z1853,Z1853⟩,Z2958,(R (R Z4232 u79 79) u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4583 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1306,(R Z5720 u112 112),Z1306,Z1306⟩,⟨(R u43 Z2251 43),(R (R Z7347 u16 16) u40 40),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3378⟩,⟨⟨Z459,Z4998,Z459,Z459⟩,⟨(R u90 (R u84 Z1453 84) 90),(R (R Z5817 u102 102) u106 106),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u49 Z2591 49),(R Z7533 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3649⟩,⟨⟨(R Z749 u16 16),(R Z5268 u79 79),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6862 u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u127 Z2821 127),(R Z7783 u40 40),(R u127 Z2821 127),(R u127 Z2821 127)⟩,Z3859⟩,⟨⟨(R Z1094 u87 87),(R (R (R Z5482 u22 22) u102 102) u106 106),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1886,(R Z7131 u40 40),Z1886,Z1886⟩,(R u107 Z3041 107),(R Z4329 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4484 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 Z1149 23),(R Z5658 u112 112),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R Z2021 u40 40),(R Z7176 u16 16),(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z3100⟩,⟨⟨(R u1 Z206 1),Z4664,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1360,Z5747,Z1360,Z1360⟩,⟨(R u49 Z2495 49),(R Z7379 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3465⟩,⟨⟨(R u107 Z542 107),(R Z5027 u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1497,(R (R Z5864 u112 112) u126 126),Z1497,Z1497⟩,⟨(R u84 Z2663 84),Z7644,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3716⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R (R Z5293 u79 79) u112 112),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6931 u16 16) u64 64),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2875,(R Z7832 u64 64),Z2875,Z2875⟩,Z4073⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4520,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1165 23),(R Z5678 u126 126),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2175,(R (R Z7306 u16 16) u64 64),Z2175,Z2175⟩,(R u127 Z3244 127)⟩,⟨⟨(R u23 (R u8 Z308 8) 23),(R Z4925 u79 79),(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨Z1401,(R Z5772 u126 126),Z1401,Z1401⟩,⟨(R u113 Z2519 113),Z7398,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3553⟩,⟨⟨Z592,(R (R Z5212 u22 22) u79 79),Z592,Z592⟩,⟨(R u78 Z1553 78),(R Z6764 u16 16),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2708 113),(R Z7684 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3769⟩,⟨⟨(R u84 Z1023 84),(R Z5447 u22 22),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1784,(R (R Z7026 u40 40) u64 64),Z1784,Z1784⟩,Z2893,(R Z4206 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4548 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5703 u126 126),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u107 Z2239 107),(R (R Z7331 u16 16) u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3321⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R (R Z4960 u22 22) u106 106),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5798,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u113 Z2553 113),Z7464,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3613⟩,⟨⟨(R u45 Z637 45),(R Z5254 u79 79),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1599,(R Z6800 u40 40),Z1599,Z1599⟩,⟨Z2773,(R Z7755 u40 40),Z2773,Z2773⟩,Z3831⟩,⟨⟨Z1042,(R (R Z5465 u22 22) u102 102),Z1042,Z1042⟩,⟨(R Z1863 u40 40),(R Z7065 u16 16),(R Z1863 u40 40),(R Z1863 u40 40)⟩,(R Z2971 u26 26),(R Z4238 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4596,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1337 90),(R Z5725 u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2278 107),(R (R Z7356 u16 16) u40 40),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3397⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5003,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1458,(R (R Z5825 u102 102) u106 106),Z1458,Z1458⟩,⟨(R u113 Z2605 113),(R Z7551 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3656⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5272 u79 79) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1656,(R Z6870 u40 40),Z1656,Z1656⟩,⟨Z2840,(R Z7790 u64 64),Z2840,Z2840⟩,Z3864⟩,⟨⟨Z1125,(R Z5491 u22 22),Z1125,Z1125⟩,⟨(R u45 Z1892 45),(R Z7144 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z3052,(R (R Z4337 u22 22) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4496 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z1153 23),Z5663,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R (R Z2043 u101 101) u111 111),Z7195,(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,Z3104⟩,⟨⟨(R u65 Z232 65),(R Z4680 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1383,Z5754,Z1383,Z1383⟩,⟨(R u113 Z2506 113),(R (R Z7384 u16 16) u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3491⟩,⟨⟨(R u107 Z558 107),(R (R Z5034 u102 102) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1516 u77 77) u125 125),(R (R Z6291 u16 16) u64 64),(R (R Z1516 u77 77) u125 125),(R (R Z1516 u77 77) u125 125)⟩,⟨(R u84 Z2669 84),(R Z7654 u40 40),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3735⟩,⟨⟨(R u23 Z954 23),(R (R Z5300 u79 79) u106 106),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1731,Z6951,Z1731,Z1731⟩,⟨Z2879,(R Z7837 u40 40),Z2879,Z2879⟩,Z4079⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4524 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z1169 23),(R Z5684 u102 102),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨(R u43 Z2212 43),(R Z7316 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨(R u23 Z320 23),(R (R Z4929 u79 79) u102 102),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1409,(R (R Z5777 u106 106) u126 126),Z1409,Z1409⟩,⟨(R u49 Z2524 49),(R Z7428 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3561⟩,⟨⟨Z608,(R (R (R Z5216 u22 22) u79 79) u106 106),Z608,Z608⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z6771 u16 16),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨Z2734,(R Z7706 u40 40),Z2734,Z2734⟩,Z3799⟩,⟨⟨(R u84 Z1028 84),(R Z5451 u22 22),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u107 Z1815 107),(R Z7036 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2928 113),(R Z4212 u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4560 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1276 u26 26),Z5710,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2243 43),(R Z7336 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3326⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R (R Z4964 u22 22) u126 126),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1445,(R Z5803 u106 106),Z1445,Z1445⟩,⟨(R u113 Z2557 113),(R Z7475 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3618⟩,⟨⟨(R u110 (R u78 Z712 78) 110),(R Z5259 u79 79),(R u110 (R u78 Z712 78) 110),(R u110 (R u78 Z712 78) 110)⟩,⟨(R (R Z1619 u79 79) u87 87),(R Z6833 u40 40),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7768 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,Z3840⟩,⟨⟨Z1076,(R Z5469 u22 22),Z1076,Z1076⟩,⟨Z1874,(R Z7076 u40 40),Z1874,Z1874⟩,(R (R Z2993 u106 106) u126 126),(R (R Z4248 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4612,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u90 Z1342 90),(R Z5729 u102 102),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 Z2309 45),(R Z7362 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3413⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z5007 u112 112),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1468,(R (R (R Z5830 u102 102) u112 112) u126 126),Z1468,Z1468⟩,⟨(R u113 Z2617 113),(R Z7572 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3672⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5277 u79 79) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1661,(R Z6877 u64 64),Z1661,Z1661⟩,⟨Z2853,(R Z7796 u64 64),Z2853,Z2853⟩,Z3874⟩,⟨⟨Z1132,(R (R (R Z5497 u22 22) u106 106) u126 126),Z1132,Z1132⟩,⟨Z1913,Z7150,Z1913,Z1913⟩,(R Z3074 u64 64),(R (R Z4351 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4503,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1157 23),Z5668,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2081,(R Z7289 u64 64),Z2081,Z2081⟩,(R u45 Z3125 45)⟩,⟨⟨(R u8 Z260 8),(R Z4696 u112 112),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1387,(R Z5759 u126 126),Z1387,Z1387⟩,⟨(R u113 Z2510 113),(R Z7388 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3498⟩,⟨⟨Z568,(R (R Z5045 u106 106) u126 126),Z568,Z568⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z6671 u40 40) u64 64),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u84 Z2673 84),(R Z7667 u40 40),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3759⟩,⟨⟨(R Z988 u87 87),(R (R (R Z5305 u79 79) u112 112) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1754,(R Z6991 u64 64),Z1754,Z1754⟩,⟨Z2883,(R (R Z7842 u40 40) u64 64),Z2883,Z2883⟩,Z4096⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4534 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 (R u8 Z1209 8) 23),(R Z5691 u126 126),(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨(R u43 Z2222 43),(R Z7320 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u127 Z3297 127)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R Z4933 u79 79),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1419,Z5783,Z1419,Z1419⟩,⟨(R u49 Z2528 49),Z7441,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3581⟩,⟨⟨Z613,(R (R (R Z5220 u22 22) u79 79) u126 126),Z613,Z613⟩,⟨Z1575,(R Z6775 u16 16),Z1575,Z1575⟩,⟨Z2745,(R Z7732 u64 64),Z2745,Z2745⟩,Z3813⟩,⟨⟨(R u84 Z1034 84),(R (R Z5456 u22 22) u102 102),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u107 Z1828 107),(R Z7056 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2947,(R Z4218 u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4572 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u90 Z1283 90),Z5714,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2247 43),(R Z7341 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3339⟩,⟨⟨(R u65 Z434 65),(R Z4994 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1449,(R Z5808 u112 112),Z1449,Z1449⟩,⟨(R u49 Z2578 49),Z7486,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3635⟩,⟨⟨(R u78 (R Z718 u77 77) 78),(R (R Z5263 u79 79) u112 112),(R u78 (R Z718 u77 77) 78),(R u78 (R Z718 u77 77) 78)⟩,⟨Z1630,Z6852,Z1630,Z1630⟩,⟨(R u23 Z2797 23),(R Z7776 u40 40),(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3847⟩,⟨⟨(R Z1089 u87 87),(R (R Z5476 u22 22) u112 112),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1880,(R Z7112 u40 40),Z1880,Z1880⟩,(R u43 Z3009 43),(R Z4325 u22 22)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4628 u102 102) u106 106),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u90 Z1350 90),(R Z5736 u126 126),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7366 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3433⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z5013 u102 102),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1474,(R Z5843 u112 112),Z1474,Z1474⟩,⟨Z2634,(R Z7599 u40 40),Z2634,Z2634⟩,Z3684⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z5281 u79 79),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1671,(R Z6900 u64 64),Z1671,Z1671⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7804 u40 40),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,Z3878⟩,⟨⟨Z1136,(R Z5503 u22 22),Z1136,Z1136⟩,⟨(R (R Z1964 u40 40) u46 46),(R Z7159 u40 40),(R (R Z1964 u40 40) u46 46),(R (R Z1964 u40 40) u46 46)⟩,(R Z3078 u64 64),(R Z4357 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4476,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1145,(R Z5655 u102 102),Z1145,Z1145⟩,⟨(R Z2017 u40 40),(R Z7171 u64 64),(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z3095⟩,⟨⟨Z194,(R Z4652 u106 106),Z194,Z194⟩,⟨(R u90 Z1356 90),(R Z5743 u112 112),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z7375 u16 16),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3462⟩,⟨⟨(R u43 Z525 43),Z5022,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1492,(R (R Z5858 u106 106) u126 126),Z1492,Z1492⟩,⟨(R Z2651 u20 20),(R Z7611 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3712⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R (R Z5288 u79 79) u102 102),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1677,(R Z6924 u16 16),Z1677,Z1677⟩,⟨Z2872,(R Z7819 u40 40),Z2872,Z2872⟩,(R Z4062 u22 22)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4514,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1162 23),(R Z5675 u112 112),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7301 u16 16) u40 40),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z300,(R Z4716 u126 126),Z300,Z300⟩,⟨Z1398,(R (R Z5766 u102 102) u126 126),Z1398,Z1398⟩,⟨(R u113 Z2516 113),(R Z7395 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3536⟩,⟨⟨Z589,(R Z5054 u126 126),Z589,Z589⟩,⟨(R u78 Z1548 78),(R Z6742 u40 40),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u49 Z2687 49),(R Z7675 u40 40),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3764⟩,⟨⟨(R u84 Z1020 84),(R Z5444 u22 22),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1780 u102 102),(R Z7015 u64 64),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2889,(R Z7852 u64 64),Z2889,Z2889⟩,(R Z4116 u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4543,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1240 84),(R Z5699 u112 112),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u107 Z2229 107),(R (R Z7326 u16 16) u40 40),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3318⟩,⟨⟨(R u8 Z359 8),(R Z4956 u22 22),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z5793 u102 102),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u113 Z2550 113),Z7458,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3591⟩,⟨⟨(R u45 Z631 45),(R Z5251 u79 79),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1584,(R Z6787 u40 40),Z1584,Z1584⟩,⟨(R Z2757 u22 22),Z7746,(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3826⟩,⟨⟨(R u84 Z1039 84),(R Z5461 u22 22),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1858 u40 40),(R (R Z7062 u16 16) u40 40),(R Z1858 u40 40),(R Z1858 u40 40)⟩,Z2960,(R (R Z4233 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4584 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u90 Z1334 90),Z5721,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u43 Z2252 43),(R (R Z7352 u16 16) u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3392⟩,⟨⟨Z463,Z4999,Z463,Z463⟩,⟨(R u90 (R u84 Z1454 84) 90),(R (R Z5818 u102 102) u112 112),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u113 Z2602 113),Z7535,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3651⟩,⟨⟨Z750,(R (R Z5269 u79 79) u102 102),Z750,Z750⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6863 u40 40),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u127 Z2827 127),(R Z7784 u40 40),(R u127 Z2827 127),(R u127 Z2827 127)⟩,Z3860⟩,⟨⟨Z1122,(R (R (R Z5483 u22 22) u102 102) u112 112),Z1122,Z1122⟩,⟨Z1887,(R Z7136 u64 64),Z1887,Z1887⟩,(R u127 (R u107 Z3042 107) 127),(R Z4330 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4488,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z1150 23),Z5659,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2028,(R Z7180 u16 16),Z2028,Z2028⟩,Z3101⟩,⟨⟨(R u1 Z207 1),(R Z4668 u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1362,(R Z5748 u126 126),Z1362,Z1362⟩,⟨(R u49 Z2496 49),(R Z7381 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3467⟩,⟨⟨(R u107 Z547 107),(R (R Z5030 u102 102) u106 106),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1503,(R (R Z5866 u112 112) u126 126),Z1503,Z1503⟩,⟨(R u84 Z2664 84),Z7650,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3718⟩,⟨⟨(R u90 Z926 90),(R (R Z5296 u79 79) u126 126),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6938,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2876,(R Z7833 u40 40),Z2876,Z2876⟩,Z4076⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4521 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z1166 23),(R (R Z5681 u102 102) u106 106),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z2176 u46 46),(R Z7308 u16 16),(R Z2176 u46 46),(R Z2176 u46 46)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u8 Z309 8),(R Z4926 u79 79),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1403,(R (R Z5774 u106 106) u112 112),Z1403,Z1403⟩,⟨(R u113 Z2521 113),Z7415,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3555⟩,⟨⟨Z593,(R (R Z5213 u22 22) u79 79),Z593,Z593⟩,⟨(R u90 Z1556 90),(R Z6765 u16 16),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u113 Z2714 113),(R Z7687 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3773⟩,⟨⟨(R u84 Z1025 84),(R (R Z5448 u22 22) u106 106),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u43 Z1789 43),(R Z7030 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2902 49),(R Z4208 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4554,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,(R Z5705 u126 126),Z1254,Z1254⟩,⟨(R u107 Z2240 107),(R Z7333 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3322⟩,⟨⟨(R (R u8 Z376 8) u40 40),(R (R Z4961 u22 22) u112 112),(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨(R u90 Z1442 90),Z5799,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u113 Z2554 113),Z7465,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3614⟩,⟨⟨(R u45 Z638 45),(R Z5255 u79 79),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u127 Z1602 127),(R Z6812 u40 40),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z7758 u40 40) u64 64),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,Z3832⟩,⟨⟨(R u23 Z1056 23),(R Z5466 u22 22),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1864,(R Z7066 u16 16),Z1864,Z1864⟩,(R Z2972 u26 26),(R Z4240 u79 79)⟩⟩,⟨⟨⟨Z141,(R Z4600 u106 106),Z141,Z141⟩,⟨(R u90 Z1338 90),(R (R Z5726 u102 102) u106 106),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z7358 u16 16),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,Z3399⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z5004 u102 102),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u84 Z1459 84),(R (R (R Z5826 u102 102) u106 106) u126 126),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u113 Z2613 113),(R Z7553 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3665⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5273 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1657,(R Z6871 u40 40),Z1657,Z1657⟩,⟨Z2841,Z7791,Z2841,Z2841⟩,Z3866⟩,⟨⟨Z1127,(R (R (R Z5494 u22 22) u106 106) u112 112),Z1127,Z1127⟩,⟨(R u45 Z1898 45),(R Z7146 u40 40),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z3056,(R (R Z4338 u22 22) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4498,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1154 23),(R Z5664 u102 102),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R (R Z2044 u101 101) u111 111),(R Z7232 u40 40),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,(R u45 Z3111 45)⟩,⟨⟨(R (R Z244 u77 77) u101 101),(R Z4684 u106 106),(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨Z1384,(R Z5756 u112 112),Z1384,Z1384⟩,⟨(R u113 Z2507 113),(R (R Z7385 u16 16) u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3493⟩,⟨⟨(R Z559 u79 79),(R (R Z5042 u106 106) u112 112),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R (R Z1517 u77 77) u125 125),(R Z6565 u64 64),(R (R Z1517 u77 77) u125 125),(R (R Z1517 u77 77) u125 125)⟩,⟨(R u84 Z2670 84),Z7656,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3741⟩,⟨⟨(R Z960 u20 20),(R (R (R Z5301 u79 79) u106 106) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1742,(R Z6958 u64 64),Z1742,Z1742⟩,⟨Z2880,(R Z7838 u40 40),Z2880,Z2880⟩,Z4080⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4528,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1171 23),(R (R Z5685 u102 102) u126 126),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R u43 Z2213 43),(R Z7317 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R Z4930 u79 79),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1410,(R Z5779 u112 112),Z1410,Z1410⟩,⟨(R u49 Z2525 49),Z7432,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3572⟩,⟨⟨Z609,(R (R (R Z5217 u22 22) u79 79) u112 112),Z609,Z609⟩,⟨Z1572,(R Z6772 u16 16),Z1572,Z1572⟩,⟨Z2736,Z7708,Z2736,Z2736⟩,Z3800⟩,⟨⟨(R u84 Z1031 84),(R (R Z5452 u22 22) u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u107 Z1818 107),(R Z7047 u40 40),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2934 113),(R Z4213 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4564,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1278 u26 26),(R Z5711 u106 106),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2244 43),(R (R Z7337 u16 16) u40 40),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3327⟩,⟨⟨Z406,Z4991,Z406,Z406⟩,⟨Z1446,(R Z5804 u106 106),Z1446,Z1446⟩,⟨(R u113 Z2558 113),(R (R Z7478 u40 40) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3619⟩,⟨⟨(R u110 (R u78 Z713 78) 110),(R (R Z5260 u79 79) u102 102),(R u110 (R u78 Z713 78) 110),(R u110 (R u78 Z713 78) 110)⟩,⟨Z1625,(R Z6838 u64 64),Z1625,Z1625⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z7770 u40 40),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩,Z3842⟩,⟨⟨Z1077,(R Z5470 u22 22),Z1077,Z1077⟩,⟨Z1875,(R Z7081 u64 64),Z1875,Z1875⟩,Z2999,(R Z4321 u22 22)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4616 u126 126),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 Z1343 90),(R (R Z5730 u102 102) u126 126),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u45 Z2310 45),(R Z7363 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3417⟩,⟨⟨(R u78 Z496 78),Z5008,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1471,(R (R Z5833 u102 102) u126 126),Z1471,Z1471⟩,⟨Z2626,Z7584,Z2626,Z2626⟩,Z3675⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5278 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1666,(R Z6880 u64 64),Z1666,Z1666⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7797 u40 40),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,Z3875⟩,⟨⟨Z1133,(R (R Z5499 u22 22) u112 112),Z1133,Z1133⟩,⟨Z1949,(R Z7151 u64 64),Z1949,Z1949⟩,(R Z3075 u64 64),(R (R Z4352 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4504,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1158 23),Z5669,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R (R (R Z2097 u72 72) u102 102) u112 112),(R Z7295 u16 16),(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R (R Z2097 u72 72) u102 102) u112 112)⟩,Z3167⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4700 u112 112),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1388,(R Z5761 u102 102),Z1388,Z1388⟩,⟨(R u113 Z2511 113),(R Z7390 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3500⟩,⟨⟨Z579,(R Z5047 u112 112),Z579,Z579⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z6715 u16 16),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u84 Z2674 84),Z7671,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3760⟩,⟨⟨(R u84 Z1016 84),(R Z5307 u79 79),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1755,(R Z7000 u64 64),Z1755,Z1755⟩,⟨Z2884,(R Z7845 u64 64),Z2884,Z2884⟩,(R Z4100 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4536 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1210 23),(R (R Z5693 u106 106) u112 112),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u43 Z2223 43),(R Z7321 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u127 Z3299 127)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R Z4934 u79 79),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1420,(R Z5784 u126 126),Z1420,Z1420⟩,⟨(R u49 Z2529 49),(R Z7443 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3582⟩,⟨⟨Z614,(R Z5247 u79 79),Z614,Z614⟩,⟨(R u23 Z1577 23),(R Z6776 u16 16),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨Z2746,Z7734,Z2746,Z2746⟩,Z3816⟩,⟨⟨(R u84 Z1035 84),(R Z5457 u22 22),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1833,(R Z7058 u16 16),Z1833,Z1833⟩,Z2949,(R Z4220 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4576,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1284 90),(R Z5715 u126 126),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2248 43),(R (R Z7342 u16 16) u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3357⟩,⟨⟨(R u65 Z440 65),Z4995,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R (R Z5809 u112 112) u126 126),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u49 Z2579 49),(R Z7487 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3639⟩,⟨⟨(R Z746 u16 16),(R Z5264 u79 79),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1636,(R Z6855 u64 64),Z1636,Z1636⟩,⟨(R Z2808 u63 63),Z7778,(R Z2808 u63 63),(R Z2808 u63 63)⟩,Z3848⟩,⟨⟨(R Z1090 u87 87),(R Z5477 u22 22),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1882,(R Z7117 u64 64),Z1882,Z1882⟩,(R u127 (R u107 Z3031 107) 127),(R Z4326 u22 22)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4630 u102 102) u112 112),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u90 Z1351 90),(R (R Z5738 u106 106) u112 112),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7367 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3434⟩,⟨⟨Z512,(R Z5015 u106 106),Z512,Z512⟩,⟨Z1475,(R (R Z5845 u112 112) u126 126),Z1475,Z1475⟩,⟨Z2639,Z7601,Z2639,Z2639⟩,Z3686⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z5282 u79 79),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1672,Z6902,Z1672,Z1672⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z7807 u40 40) u64 64),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,Z3879⟩,⟨⟨Z1137,(R (R Z5504 u22 22) u126 126),Z1137,Z1137⟩,⟨(R (R Z1965 u40 40) u46 46),(R Z7160 u40 40),(R (R Z1965 u40 40) u46 46),(R (R Z1965 u40 40) u46 46)⟩,Z3089,(R (R Z4361 u22 22) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4481 u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1146,Z5656,Z1146,Z1146⟩,⟨(R Z2018 u40 40),(R Z7172 u64 64),(R Z2018 u40 40),(R Z2018 u40 40)⟩,Z3097⟩,⟨⟨(R u1 Z195 1),(R Z4656 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1358 90),(R Z5744 u112 112),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R Z7376 u16 16) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩,Z3463⟩,⟨⟨(R u43 Z530 43),(R Z5023 u106 106),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1493,(R (R Z5860 u106 106) u126 126),Z1493,Z1493⟩,⟨(R Z2652 u20 20),(R (R Z7622 u40 40) u64 64),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3713⟩,⟨⟨(R u84 Z922 84),(R (R Z5289 u79 79) u102 102),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1678,(R (R Z6926 u16 16) u40 40),Z1678,Z1678⟩,⟨Z2873,(R (R Z7822 u40 40) u64 64),Z2873,Z2873⟩,(R Z4063 u22 22)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4516,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1163 23),Z5676,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7303 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u8 Z302 8),(R Z4724 u126 126),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1399,(R Z5769 u112 112),Z1399,Z1399⟩,⟨(R u113 Z2517 113),(R (R Z7396 u16 16) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3540⟩,⟨⟨(R Z590 u16 16),(R (R Z5210 u22 22) u79 79),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1550 90),(R Z6747 u64 64),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u49 Z2688 49),(R Z7676 u40 40),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3765⟩,⟨⟨(R u84 Z1021 84),(R Z5445 u22 22),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1781 u106 106),(R Z7016 u40 40),(R Z1781 u106 106),(R Z1781 u106 106)⟩,Z2891,(R (R Z4194 u22 22) u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4544,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1242,(R (R Z5700 u112 112) u126 126),Z1242,Z1242⟩,⟨(R u107 Z2230 107),(R Z7328 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3319⟩,⟨⟨(R u8 Z365 8),(R Z4957 u22 22),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R (R Z1437 u20 20) u26 26),(R Z5796 u106 106),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u113 Z2551 113),(R Z7460 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3601⟩,⟨⟨(R u45 Z633 45),(R (R Z5252 u79 79) u106 106),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u23 Z1586 23),(R Z6792 u64 64),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R Z2759 u22 22),(R Z7747 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3829⟩,⟨⟨(R u84 Z1040 84),(R (R Z5462 u22 22) u126 126),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1859 u40 40),(R Z7063 u16 16),(R Z1859 u40 40),(R Z1859 u40 40)⟩,Z2963,(R (R Z4235 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4592 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1335 90),Z5722,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2276 107),(R Z7353 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3393⟩,⟨⟨Z474,(R Z5000 u126 126),Z474,Z474⟩,⟨(R u90 Z1455 90),(R (R (R Z5823 u102 102) u106 106) u112 112),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u113 Z2603 113),(R Z7538 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3653⟩,⟨⟨(R u78 Z815 78),(R Z5270 u79 79),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z6868 u64 64),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u127 Z2830 127),(R (R Z7786 u40 40) u64 64),(R u127 Z2830 127),(R u127 Z2830 127)⟩,Z3861⟩,⟨⟨Z1123,(R (R Z5485 u22 22) u102 102),Z1123,Z1123⟩,⟨Z1888,(R Z7139 u40 40),Z1888,Z1888⟩,(R u127 (R u107 Z3044 107) 127),(R Z4331 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4494 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1151 23),Z5660,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2029,(R (R Z7182 u16 16) u40 40),Z2029,Z2029⟩,Z3102⟩,⟨⟨(R u65 Z221 65),(R (R Z4674 u106 106) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1364,(R Z5750 u126 126),Z1364,Z1364⟩,⟨(R u49 Z2502 49),(R (R Z7382 u16 16) u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3488⟩,⟨⟨(R u107 Z548 107),(R (R Z5031 u102 102) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1514 u125 125),(R Z5869 u126 126),(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨Z2665,(R Z7651 u64 64),Z2665,Z2665⟩,Z3719⟩,⟨⟨(R u90 Z927 90),(R (R (R Z5298 u79 79) u106 106) u112 112),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6939,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2877,(R Z7834 u40 40),Z2877,Z2877⟩,Z4077⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4522 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1167 23),(R (R Z5682 u102 102) u112 112),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z2177 u46 46),(R Z7312 u16 16),(R Z2177 u46 46),(R Z2177 u46 46)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R Z4927 u79 79),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1407,(R Z5775 u106 106),Z1407,Z1407⟩,⟨Z2522,(R Z7422 u64 64),Z2522,Z2522⟩,Z3557⟩,⟨⟨Z596,(R (R (R Z5214 u22 22) u79 79) u102 102),Z596,Z596⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z6767 u16 16),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u113 Z2720 113),Z7701,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3793⟩,⟨⟨(R u84 Z1026 84),(R (R Z5449 u22 22) u112 112),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u43 Z1793 43),Z7032,(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2916,(R Z4209 u79 79)⟩⟩,⟨⟨⟨Z87,Z4556,Z87,Z87⟩,⟨Z1267,Z5708,Z1267,Z1267⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z7334 u16 16),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3323⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z4962 u22 22),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u90 Z1443 90),(R Z5800 u126 126),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u113 Z2555 113),(R Z7467 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3615⟩,⟨⟨(R u78 Z708 78),(R (R Z5256 u79 79) u126 126),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u127 Z1605 127),(R Z6823 u40 40),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R Z2782 u126 126),(R Z7765 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3833⟩,⟨⟨(R u23 Z1057 23),(R (R Z5467 u22 22) u106 106),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1869,(R (R Z7067 u16 16) u64 64),Z1869,Z1869⟩,(R u90 Z2976 90),(R Z4242 u79 79)⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4602 u112 112),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u90 Z1340 90),(R (R Z5727 u102 102) u112 112),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u45 Z2306 45),(R Z7360 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3410⟩,⟨⟨(R u78 Z486 78),Z5005,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1466,(R (R Z5828 u102 102) u112 112),Z1466,Z1466⟩,⟨(R u113 Z2614 113),(R (R Z7556 u40 40) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3668⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5274 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1659,(R Z6872 u40 40),Z1659,Z1659⟩,⟨Z2844,(R Z7793 u64 64),Z2844,Z2844⟩,Z3868⟩,⟨⟨Z1128,(R (R Z5495 u22 22) u106 106),Z1128,Z1128⟩,⟨(R u45 Z1904 45),Z7147,(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z3067,(R (R Z4349 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4500,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1155 23),(R Z5666 u106 106),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R (R Z2046 u101 101) u111 111),Z7261,(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,(R u45 Z3113 45)⟩,⟨⟨Z247,(R (R Z4688 u106 106) u126 126),Z247,Z247⟩,⟨Z1385,Z5757,Z1385,Z1385⟩,⟨(R u113 Z2508 113),(R (R Z7386 u16 16) u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3495⟩,⟨⟨Z565,(R Z5043 u106 106),Z565,Z565⟩,⟨Z1519,(R Z6567 u64 64),Z1519,Z1519⟩,⟨Z2671,(R Z7659 u64 64),Z2671,Z2671⟩,Z3756⟩,⟨⟨(R u84 Z970 84),(R (R Z5303 u79 79) u112 112),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1748,(R Z6976 u40 40),Z1748,Z1748⟩,⟨Z2881,(R (R Z7839 u40 40) u64 64),Z2881,Z2881⟩,Z4084⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4530 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1173 23),(R Z5688 u112 112),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u43 Z2214 43),(R Z7318 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R Z4931 u79 79) u106 106),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1411,(R Z5780 u112 112),Z1411,Z1411⟩,⟨(R u49 Z2526 49),(R Z7433 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3575⟩,⟨⟨Z610,(R (R Z5218 u22 22) u79 79),Z610,Z610⟩,⟨Z1573,(R (R Z6773 u16 16) u40 40),Z1573,Z1573⟩,⟨Z2737,(R Z7711 u64 64),Z2737,Z2737⟩,Z3810⟩,⟨⟨(R u84 Z1032 84),(R Z5454 u22 22),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u107 Z1819 107),(R Z7053 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R Z2942 u105 105) u125 125),(R Z4215 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4568 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1279 u26 26),(R Z5712 u112 112),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2245 43),(R Z7339 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3328⟩,⟨⟨(R u1 Z414 1),Z4992,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1447 84),(R (R Z5805 u106 106) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2575,(R Z7482 u64 64),Z2575,Z2575⟩,Z3620⟩,⟨⟨(R u78 Z714 78),(R Z5261 u79 79),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1626,(R Z6842 u40 40),Z1626,Z1626⟩,⟨Z2787,Z7772,Z2787,Z2787⟩,Z3843⟩,⟨⟨Z1078,(R (R Z5471 u22 22) u126 126),Z1078,Z1078⟩,⟨Z1876,Z7087,Z1876,Z1876⟩,(R u43 Z3002 43),(R Z4323 u22 22)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4624 u102 102),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u90 Z1348 90),(R Z5732 u106 106),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 Z2311 45),(R (R Z7364 u16 16) u40 40),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3418⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z5009,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1472,(R (R Z5835 u102 102) u126 126),Z1472,Z1472⟩,⟨Z2628,(R Z7587 u64 64),Z2628,Z2628⟩,Z3680⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5279 u79 79) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1667,(R Z6883 u64 64),Z1667,Z1667⟩,⟨(R Z2863 u40 40),Z7799,(R Z2863 u40 40),(R Z2863 u40 40)⟩,Z3876⟩,⟨⟨Z1134,(R (R Z5500 u22 22) u112 112),Z1134,Z1134⟩,⟨Z1950,(R Z7152 u40 40),Z1950,Z1950⟩,Z3076,(R Z4353 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4505 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1159 23),(R Z5670 u126 126),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R (R (R Z2099 u72 72) u102 102) u112 112),(R Z7298 u16 16),(R (R (R Z2099 u72 72) u102 102) u112 112),(R (R (R Z2099 u72 72) u102 102) u112 112)⟩,Z3176⟩,⟨⟨(R u78 Z281 78),(R (R Z4702 u112 112) u126 126),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1392,(R (R Z5762 u102 102) u106 106),Z1392,Z1392⟩,⟨(R u113 Z2512 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3517⟩,⟨⟨(R Z586 u16 16),(R Z5048 u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z6725 u40 40),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨Z2675,(R Z7672 u64 64),Z2675,Z2675⟩,Z3761⟩,⟨⟨(R u84 Z1017 84),(R (R Z5308 u79 79) u126 126),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1756,Z7005,Z1756,Z1756⟩,⟨Z2885,(R Z7847 u64 64),Z2885,Z2885⟩,(R Z4104 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4538,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 (R u8 Z1211 8) 23),(R Z5694 u106 106),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨(R u43 Z2224 43),(R Z7322 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3308⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z4935 u79 79) u126 126),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1423,(R Z5786 u126 126),Z1423,Z1423⟩,⟨(R u49 Z2531 49),(R Z7452 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3586⟩,⟨⟨Z615,(R Z5248 u79 79),Z615,Z615⟩,⟨Z1578,(R Z6777 u16 16),Z1578,Z1578⟩,⟨Z2748,(R Z7735 u40 40),Z2748,Z2748⟩,Z3817⟩,⟨⟨(R u84 Z1036 84),(R (R Z5458 u22 22) u106 106),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1837,(R Z7059 u16 16),Z1837,Z1837⟩,Z2952,(R (R Z4224 u79 79) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4580,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1286 90),Z5718,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2249 43),(R Z7344 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3372⟩,⟨⟨(R u65 Z446 65),(R Z4996 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1451 90),(R Z5812 u126 126),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u49 Z2587 49),Z7499,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3641⟩,⟨⟨(R Z747 u16 16),(R Z5265 u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1647 u64 64),Z6856,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u127 Z2815 127),(R Z7781 u64 64),(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z3854⟩,⟨⟨(R Z1091 u87 87),(R (R Z5479 u22 22) u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1884,(R Z7127 u64 64),Z1884,Z1884⟩,(R u107 Z3035 107),(R Z4327 u22 22)⟩⟩,⟨⟨⟨Z182,(R (R Z4632 u102 102) u112 112),Z182,Z182⟩,⟨(R u90 Z1353 90),(R Z5739 u106 106),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7369 u16 16) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3437⟩,⟨⟨(R u43 Z516 43),(R Z5016 u112 112),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1477,(R (R Z5853 u106 106) u112 112),Z1477,Z1477⟩,⟨Z2640,(R Z7604 u64 64),Z2640,Z2640⟩,Z3707⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R Z5283 u79 79) u126 126),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1673,Z6910,Z1673,Z1673⟩,⟨Z2868,(R Z7811 u64 64),Z2868,Z2868⟩,Z3881⟩,⟨⟨Z1140,(R (R Z5506 u22 22) u126 126),Z1140,Z1140⟩,⟨(R (R Z1967 u40 40) u46 46),(R (R Z7162 u40 40) u64 64),(R (R Z1967 u40 40) u46 46),(R (R Z1967 u40 40) u46 46)⟩,Z3090,(R (R Z4363 u22 22) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28395 ok28395)
