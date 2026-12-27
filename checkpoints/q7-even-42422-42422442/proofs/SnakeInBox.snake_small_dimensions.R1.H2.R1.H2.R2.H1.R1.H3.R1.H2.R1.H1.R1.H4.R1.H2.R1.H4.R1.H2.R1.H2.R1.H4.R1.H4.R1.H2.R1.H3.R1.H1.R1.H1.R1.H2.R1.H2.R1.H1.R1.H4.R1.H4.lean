import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s29550 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 756694358199435294) (lf 57349) (lf 57349)) (node (lf 59926672416781) (lf 6715425577628246376478) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405532717255) (lf 122608164110348) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224480056519836713138) (lf 103365233475622) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42333143965709) (lf 1008911880586788928) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638441930775) (lf 9298023796645367906344) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038938879508502) (lf 116011227922480) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980549869) (lf 882803388063350834) (lf 16980549869) (lf 16980549869))) (node (node (lf 2080563219) (lf 9297978747454954586128) (lf 2080563219) (lf 2080563219)) (node (lf 35738356244535) (lf 139650191573046) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843409) (lf 103365233393672) (lf 1843409) (lf 1843409)) (lf 3260709)) (node (node (lf 10846928731713944436742) (lf 918833285130780700) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 57729259970569) (lf 9298167919530025418806) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 1062952875548573708) (lf 7449960491) (lf 7449960491)) (lf 3375457))) (node (node (node (lf 1597579) (lf 1144021518340046878) (lf 1597579) (lf 1597579)) (node (lf 8707709974640019669132) (lf 7527109338470707314718) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223439) (lf 1004396186398179364) (lf 6510223439) (lf 6510223439)) (node (lf 16443547861) (lf 1062942977795948586) (lf 16443547861) (lf 16443547861))) (node (node (lf 918828891648401546) (lf 819734300642738192) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 35737953542185) (lf 105564659515436) (lf 35737953542185) (lf 35737953542185)) (node (lf 104576584825608356753915930) (lf 122608297689144) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816703) (lf 129754989428792) (lf 17114816703) (lf 17114816703))) (node (node (lf 1279072873654468620) (lf 9298086833846011674640) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 140200551866527) (lf 112163608428616) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925283) (lf 104466221613064) (lf 1925283) (lf 1925283)) (lf 3309873)) (node (node (lf 22542605918217) (lf 927847081589604380) (lf 22542605918217) (lf 22542605918217)) (node (lf 7181295691) (lf 7600977398250670227520) (lf 7181295691) (lf 7181295691)) (node (lf 68726792233005) (lf 747687701318516772) (lf 68726792233005) (lf 68726792233005)) (lf 3408241))) (node (node (node (lf 13221798021) (lf 12482797626) (lf 13221798021) (lf 13221798021)) (node (lf 133602945179827) (lf 8265069173412979130398) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858284177) (lf 1098994318561935396) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577781943) (lf 97860293378096) (lf 16577781943) (lf 16577781943))) (node (node (lf 927828394321764486) (lf 9371657637358869921808) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 103916399648923) (lf 7379517379178834346028) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 129756533588076) (lf 1810525) (lf 1810525)) (node (lf 3252619) (lf 936856487249707076) (lf 3252619) (lf 3252619))) (node (node (lf 15100797073) (lf 11274616860) (lf 15100797073) (lf 15100797073)) (node (lf 1581245) (lf 139653010145376) (lf 1581245) (lf 1581245)) (node (lf 15638241445) (lf 8781289767206029213708) (lf 15638241445) (lf 15638241445)) (lf 3375425)) (node (node (lf 57727649128457) (lf 954876376337989660) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114897932) (lf 8265069198701746569292) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735147) (lf 936838887815643172) (lf 8523735147) (lf 8523735147)) (lf 3539325))) (node (node (node (lf 1006739467) (lf 864791194952532022) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864357) (lf 138549740404776) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262711230546) (lf 122608164356138) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 17114816755) (lf 130854501072944) (lf 17114816755) (lf 17114816755))) (node (node (lf 9731956877) (lf 102264245534736) (lf 9731956877) (lf 9731956877)) (node (lf 9224227823600260169882) (lf 102266661453876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232471756) (lf 639588113840177160) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3408145) (lf 9003074061943710777406) (lf 3408145) (lf 3408145))) (node (node (lf 88253503491431971867082756) (lf 1008900880973791260) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412634141899923931268) (lf 7527109351664846848054) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 76969572433932) (lf 16040911015) (lf 16040911015)) (lf 3391821)) (node (node (lf 129205167038635) (lf 9371702681051725103134) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306960629901) (lf 14966816776) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449944113) (lf 1044925280483213348) (lf 7449944113) (lf 7449944113)) (lf 107212987154460)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810737553727979550) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 8264952079822667284510) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125297862) (lf 1004392886386851854) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727329300533) (lf 846774597621006374) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 81000834017446539126980612) (lf 1135019269370642508) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93696104730989123407855638) (lf 9371846801737359360040) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023647) (lf 127558314950704) (lf 2023647) (lf 2023647)) (node (lf 16980353213) (lf 1062952878098710578) (lf 16980353213) (lf 16980353213))) (node (node (lf 2080612379) (lf 9371783738148436525072) (lf 2080612379) (lf 2080612379)) (node (lf 69823350956087) (lf 113262180548666) (lf 69823350956087) (lf 69823350956087)) (node (lf 942183) (lf 936842186350477320) (lf 942183) (lf 942183)) (lf 3211559)) (node (node (lf 100616656707719) (lf 864791188308672540) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485877768) (lf 9371846811632964010042) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726091) (lf 8707800028486463782924) (lf 15906726091) (lf 15906726091)) (lf 3490145))) (node (node (node (lf 1089541) (lf 878307491996762156) (lf 1089541) (lf 1089541)) (node (lf 4362477613) (lf 7527136360068471586846) (lf 4362477613) (lf 4362477613)) (node (lf 5436448841) (lf 1004400584444756004) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 9002812842170206535722) (lf 2023543) (lf 2023543))) (node (node (lf 43432789811215) (lf 1008885487810871312) (lf 43432789811215) (lf 43432789811215)) (node (lf 1405158271937314856) (lf 116559775957036) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 2056413) (lf 129757338239032) (lf 2056413) (lf 2056413)) (node (lf 140204578824383) (lf 1062953972912341048) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10551960965571011592206) (lf 756691601501437980) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1144019871287689374) (lf 113263388508236) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1876069) (lf 129754989428744) (lf 1876069) (lf 1876069)) (lf 3424565)) (node (node (lf 57727649128487) (lf 1144019866924613660) (lf 57727649128487) (lf 57727649128487)) (node (lf 13758980235) (lf 8265069192104676802624) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 7674593222366639472676) (lf 130307900154029) (lf 130307900154029)) (lf 3178869))) (node (node (node (lf 2617368583) (lf 13423370312) (lf 2617368583) (lf 2617368583)) (node (lf 133603213631667) (lf 9371900839435329765406) (lf 133603213631667) (lf 133603213631667)) (node (lf 1008921229322191048) (lf 950357389050527782) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16510779624) (lf 1098976173398310960) (lf 16510779624) (lf 16510779624))) (node (node (lf 26939175854093) (lf 7600815242275805528080) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015911276715) (lf 8264961094718503436332) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321693) (lf 134155385405556) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 1044949475376562256) (lf 3178761) (lf 3178761))) (node (node (lf 1843393) (lf 918826688060915740) (lf 1843393) (lf 1843393)) (node (lf 1630403) (lf 8264961099116549947444) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 738667308461096972) (lf 16443547845) (lf 16443547845)) (lf 3506497)) (node (node (lf 127554691580068) (lf 1135023662652096540) (lf 127554691580068) (lf 127554691580068)) (node (lf 130305886871749) (lf 9371954909019137376334) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773485263) (lf 846774597486788644) (lf 140203773485263) (lf 140203773485263)) (lf 3473791))) (node (node (node (lf 9597722763) (lf 1008906383028650038) (lf 9597722763) (lf 9597722763)) (node (lf 12148170917) (lf 7600878305864728363048) (lf 12148170917) (lf 12148170917)) (node (lf 16443416773) (lf 950373881993625642) (lf 16443416773) (lf 16443416773)) (node (lf 16846250171) (lf 1098982770468175920) (lf 16846250171) (lf 16846250171))) (node (node (lf 114358941237388) (lf 116557896908816) (lf 114358941237388) (lf 114358941237388)) (node (lf 103916399665325) (lf 116560312827956) (lf 103916399665325) (lf 103916399665325)) (node (lf 778271) (lf 78068546912264) (lf 778271) (lf 778271)) (node (lf 3440925) (lf 8781713142954398154832) (lf 3440925) (lf 3440925))) (node (node (lf 99517413531813) (lf 12482723868) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302198343) (lf 7379562420672666271798) (lf 5302198343) (lf 5302198343)) (node (lf 7047028777) (lf 1098955282677366796) (lf 7047028777) (lf 7047028777)) (lf 3408207)) (node (node (lf 1053936882281627786) (lf 9371720695450234617886) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8707854109071898132620) (lf 122609505796104) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315529777) (lf 882808892064038948) (lf 7315529777) (lf 7315529777)) (lf 107214463729692)))) (node (node (node (node (lf 1335429) (lf 878307491057238046) (lf 1335429) (lf 1335429)) (node (lf 103915460010125) (lf 7379517371482252951582) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092016033906830) (lf 122608164126734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549875) (lf 1071947978161717286) (lf 16980549875) (lf 16980549875))) (node (node (lf 112709673787531) (lf 1135030264486920288) (lf 112709673787531) (lf 112709673787531)) (node (lf 1107989974220161190) (lf 8265069178910537269288) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973385289) (lf 134155384815664) (lf 5973385289) (lf 5973385289)) (node (lf 2089087) (lf 9002893911361545863218) (lf 2089087) (lf 2089087))) (node (node (lf 10671579275) (lf 8265006115321614434320) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705567) (lf 139650460008506) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990885) (lf 114354578391048) (lf 1990885) (lf 1990885)) (lf 3162411)) (node (node (lf 819747502366670982) (lf 1008906378532012060) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128107132035269) (lf 9371900854828492554298) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943787) (lf 846770197963816974) (lf 16040943787) (lf 16040943787)) (lf 3228003))) (node (node (node (lf 2483134469) (lf 12080021539) (lf 2483134469) (lf 2483134469)) (node (lf 3288670225) (lf 9371810767442782191646) (lf 3288670225) (lf 3288670225)) (node (lf 6510223433) (lf 122608164306980) (lf 6510223433) (lf 6510223433)) (node (lf 2023667) (lf 855787294702420010) (lf 2023667) (lf 2023667))) (node (node (lf 113809185431687) (lf 86871082516496) (lf 113809185431687) (lf 113809185431687)) (node (lf 11585104751532957843482) (lf 6715425585324827770924) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826971) (lf 116011228954686) (lf 1826971) (lf 1826971)) (node (lf 2089153) (lf 1099008059235991608) (lf 2089153) (lf 2089153))) (node (node (lf 10671579279) (lf 864777994168942620) (lf 10671579279) (lf 10671579279)) (node (lf 1441187619047669808) (lf 116562057658446) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852630117) (lf 936856480001851400) (lf 7852630117) (lf 7852630117)) (lf 3227961)) (node (node (lf 31339370061861) (lf 1008916274136809500) (lf 31339370061861) (lf 31339370061861)) (node (lf 1679437) (lf 9371900858127027437632) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 6567806592340562624548) (lf 139104127393965) (lf 139104127393965)) (lf 3187075))) (node (node (node (lf 108862792384647) (lf 14228676692) (lf 108862792384647) (lf 108862792384647)) (node (lf 8929061901273753084066) (lf 98967321215016) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 696403) (lf 1004410480183771174) (lf 696403) (lf 696403)) (node (lf 8389615675) (lf 127550328602672) (lf 8389615675) (lf 8389615675))) (node (node (lf 44533509398543) (lf 94567664025616) (lf 44533509398543) (lf 44533509398543)) (node (lf 138001528610987) (lf 8265042159511796252716) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389369933) (lf 1099000917376532542) (lf 8389369933) (lf 8389369933)) (node (lf 3326217) (lf 1071984267280367720) (lf 3326217) (lf 3326217))) (node (node (lf 352291) (lf 1134999473395925020) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 9371846808334429126708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 9002749775282748817420) (lf 7449944167) (lf 7449944167)) (lf 3227973)) (node (node (lf 15570641060) (lf 92369580261406) (lf 15570641060) (lf 15570641060)) (node (lf 130306155323589) (lf 9372081019704308629600) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877774) (lf 8560090981101837107236) (lf 131407344877774) (lf 131407344877774)) (lf 878288798419763216))) (node (node (node (lf 10403045515) (lf 864793393975787578) (lf 10403045515) (lf 10403045515)) (node (lf 134702859460773) (lf 7600896320263237877800) (lf 134702859460773) (lf 134702859460773)) (node (lf 974937) (lf 1062972119015325738) (lf 974937) (lf 974937)) (node (lf 1711436586065756268) (lf 1062963868517138480) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1482899) (lf 6862999522521609830416) (lf 1482899) (lf 1482899)) (node (lf 139101174472885) (lf 102266795671606) (lf 139101174472885) (lf 139101174472885)) (node (lf 1826975) (lf 90163174998024) (lf 1826975) (lf 1826975)) (lf 3359007)) (node (node (lf 125906229469349) (lf 13825064988) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503843527) (lf 9371810780636921724982) (lf 15503843527) (lf 15503843527)) (node (lf 128108608430249) (lf 9002812825677532119052) (lf 128108608430249) (lf 128108608430249)) (lf 3391829)) (node (node (lf 26941055131685) (lf 105563719991326) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929465414) (lf 950349690724188172) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657385143260282928) (lf 1071960076413943844) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 109964249595932)))) (node (node (node (node (lf 1335431) (lf 954870333990141982) (lf 1335431) (lf 1335431)) (node (lf 846771849111306380) (lf 8264961087021922041886) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535523155985) (lf 1004417075643023374) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104664576181) (lf 1062952877293404198) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 112711552868493) (lf 756683904920027152) (lf 112711552868493) (lf 112711552868493)) (node (lf 1107989974220161190) (lf 9371954888128416448552) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761883) (lf 1098994319501459506) (lf 761883) (lf 761883)) (node (lf 14093884494345342271550) (lf 9003083062545895768114) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 837756402512576650) (lf 7600977371862391160848) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691372703) (lf 116561118134336) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990887) (lf 114354578456584) (lf 1990887) (lf 1990887)) (lf 3326251)) (node (node (lf 1035927981061849222) (lf 954865381221548060) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127557309112518) (lf 7600959383852160712768) (lf 127557309112518) (lf 127557309112518)) (node (lf 1941613) (lf 936852086116188174) (lf 1941613) (lf 1941613)) (lf 3178861))) (node (node (node (lf 11074117765) (lf 12215148598) (lf 11074117765) (lf 11074117765)) (node (lf 32439284441139) (lf 9371846796239801221150) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858317001) (lf 1044957720103157796) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114783987) (lf 1062952877561839658) (lf 17114783987) (lf 17114783987))) (node (node (lf 711647915559436422) (lf 7379409277394614468624) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105016045559979) (lf 7822230229749414133804) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056395) (lf 116012436914256) (lf 2056395) (lf 2056395)) (node (lf 1843393) (lf 1044939579771912254) (lf 1843393) (lf 1843393))) (node (node (lf 1302673) (lf 954849988058529820) (lf 1302673) (lf 1302673)) (node (lf 1441187619047669808) (lf 123159530176596) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6778560549) (lf 1098992666072973320) (lf 6778560549) (lf 6778560549)) (lf 3506491)) (node (node (lf 57728185999397) (lf 954875276826345500) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114947140) (lf 8265060189303468556360) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930401964) (lf 9002776810074652622884) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3416479))) (node (node (node (lf 9740205152082650513412) (lf 16913031292) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1482805) (lf 112161460944936) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 122606955397162) (lf 1728659) (lf 1728659)) (node (lf 17114833147) (lf 107764756545584) (lf 17114833147) (lf 17114833147))) (node (node (lf 44533509398537) (lf 8264916043329066860560) (lf 44533509398537) (lf 44533509398537)) (node (lf 9224227824150620029098) (lf 8265069181109560524844) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305037) (lf 1071972723750453328) (lf 15101305037) (lf 15101305037)) (node (lf 3293453) (lf 8707746012778725933118) (lf 3293453) (lf 3293453))) (node (node (lf 1400995) (lf 837764092583575580) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 9298167918430513791028) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 846770197829599244) (lf 16577798375) (lf 16577798375)) (lf 3424585)) (node (node (lf 10994736873683535806474) (lf 7084306415907579953182) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130306155323533) (lf 14160363528) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976937) (lf 103365099323428) (lf 7449976937) (lf 7449976937)) (lf 878307490117713936))) (node (node (node (lf 13624500363) (lf 900827140743299136) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 7379562412976084877352) (lf 1499191) (lf 1499191)) (node (lf 778263) (lf 122607492284464) (lf 778263) (lf 778263)) (node (lf 16980599029) (lf 1071986461069115440) (lf 16980599029) (lf 16980599029))) (node (node (lf 1745029) (lf 7379517363785671557136) (lf 1745029) (lf 1745029)) (node (lf 1135012671898730668) (lf 113261912113206) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1585320401457348696) (lf 936838887815544840) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522847)) (node (node (lf 8412490009117514285188) (lf 17046683676) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 9371864823832450269238) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 855787292689154060) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359067)) (node (node (lf 59926403964965) (lf 116558836432926) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644899552838074382) (lf 116007872364556) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846332147) (lf 9003074047650059616292) (lf 16846332147) (lf 16846332147)) (lf 123156241842204))))) (node (node (node (node (node (lf 90117) (lf 10603487262) (lf 90117) (lf 90117)) (node (lf 59926403915789) (lf 6862999530218191224862) (lf 59926403915789) (lf 59926403915789)) (node (lf 113813078204559) (lf 1004407179904008204) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 936839987327270950) (lf 2007157) (lf 2007157))) (node (node (lf 42334217707533) (lf 1008913531800387648) (lf 42334217707533) (lf 42334217707533)) (node (lf 65425170178103) (lf 9371810772940340330536) (lf 65425170178103) (lf 65425170178103)) (node (lf 1728711) (lf 122608297689136) (lf 1728711) (lf 1728711)) (node (lf 16980549821) (lf 1062947375842525234) (lf 16980549821) (lf 16980549821))) (node (node (lf 2080563207) (lf 9371765723749927010320) (lf 2080563207) (lf 2080563207)) (node (lf 35738356244511) (lf 105565599039546) (lf 35738356244511) (lf 35738356244511)) (node (lf 843877) (lf 936839987327189000) (lf 843877) (lf 843877)) (lf 3309861)) (node (node (lf 10847144912192706764834) (lf 1008905279020367900) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 57729796874249) (lf 9371954895824997842998) (lf 57729796874249) (lf 57729796874249)) (node (lf 7181262891) (lf 1071960074803331084) (lf 7181262891) (lf 7181262891)) (lf 3408225))) (node (node (node (lf 1335443) (lf 13087604776) (lf 1335443) (lf 1335443)) (node (lf 1062952877763625100) (lf 9297996769550045495326) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750412305) (lf 116009482977316) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443547829) (lf 1098971775351783466) (lf 16443547829) (lf 16443547829))) (node (node (lf 918828891447050372) (lf 837748699420655632) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11511056563710617616424) (lf 109962706092076) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1827037) (lf 122609505796152) (lf 1827037) (lf 1827037)) (node (lf 17114783983) (lf 130854501072952) (lf 17114783983) (lf 17114783983))) (node (node (lf 1279072873654468620) (lf 9298167898639304491024) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 140200551833759) (lf 116561655005256) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990851) (lf 107764756545544) (lf 1990851) (lf 1990851)) (lf 3162419)) (node (node (lf 57727112241189) (lf 954868679756480540) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291179273090748661770) (lf 8265060184905422045248) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016824868412175078228012) (lf 6567788577942053109796) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3457393))) (node (node (node (lf 1105927) (lf 13087752250) (lf 1105927) (lf 1105927)) (node (lf 133603213615283) (lf 9371873817837565493278) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085556937) (lf 1099000915631702052) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023669) (lf 103366038798384) (lf 2023669) (lf 2023669))) (node (node (lf 927828394254614662) (lf 92368640737296) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 138001394393267) (lf 7527091331768779194412) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510321749) (lf 129757338894444) (lf 6510321749) (lf 6510321749)) (node (lf 3293443) (lf 1044942878306795588) (lf 3293443) (lf 3293443))) (node (node (lf 15101075615) (lf 819747494782369820) (lf 15101075615) (lf 15101075615)) (node (lf 565315) (lf 139654889193596) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 6272631652368769122316) (lf 16443613413) (lf 16443613413)) (lf 3408193)) (node (node (lf 57728185999369) (lf 1008919572671741980) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724082885) (lf 9298167931624653324364) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735143) (lf 1062939679261065252) (lf 8523735143) (lf 8523735143)) (lf 3359103))) (node (node (node (lf 2885787659) (lf 878307492667850806) (lf 2885787659) (lf 2885787659)) (node (lf 1387172460461703204) (lf 139649252048936) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12544308438262509879364) (lf 950363986388828202) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114816747) (lf 134153036005424) (lf 17114816747) (lf 17114816747))) (node (node (lf 114908697059469) (lf 105562780467216) (lf 114908697059469) (lf 114908697059469)) (node (lf 106115557187765) (lf 105565196386356) (lf 106115557187765) (lf 106115557187765)) (node (lf 794719) (lf 76969035268104) (lf 794719) (lf 794719)) (node (lf 3522833) (lf 8707800059272789360708) (lf 3522833) (lf 3522833))) (node (node (lf 88255274414894044227608610) (lf 1144008871808172060) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412670170696942895236) (lf 8264979114614571089974) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 103363488645132) (lf 15503777959) (lf 15503777959)) (lf 3457357)) (node (node (lf 129204227498123) (lf 94568603549726) (lf 129204227498123) (lf 129204227498123)) (node (lf 8707854109071898132676) (lf 116011227922440) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449747505) (lf 1062939679261130788) (lf 7449747505) (lf 7449747505)) (lf 92369915805724)))) (node (node (node (node (lf 1106053) (lf 878300893987373086) (lf 1106053) (lf 1106053)) (node (lf 103915460059277) (lf 9371756724247253647390) (lf 103915460059277) (lf 103915460059277)) (node (lf 8191291231262545068174) (lf 950352989393338382) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727329169461) (lf 103365233541158) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 81000834017453136398098442) (lf 1144026468625399884) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 105015642841255) (lf 7600977385056530694184) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023623) (lf 129756532932656) (lf 2023623) (lf 2023623)) (node (lf 139104664527037) (lf 1071960077353467954) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3959660571) (lf 7379562399781945344016) (lf 3959660571) (lf 3959660571)) (node (lf 69823350956063) (lf 116560715481146) (lf 69823350956063) (lf 69823350956063)) (node (lf 106994141370981130044981282) (lf 3758489608) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227943)) (node (node (lf 127005875314855) (lf 918834384642424860) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614661) (lf 8265060181606887161914) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 8781587004781436207116) (lf 15906726059) (lf 15906726059)) (lf 3514795))) (node (node (node (lf 872488965) (lf 918841537910636588) (lf 872488965) (lf 872488965)) (node (lf 3288702993) (lf 7600923336363444011038) (lf 3288702993) (lf 3288702993)) (node (lf 6510223437) (lf 116009483042852) (lf 6510223437) (lf 6510223437)) (node (lf 8523800691) (lf 103365501976618) (lf 8523800691) (lf 8523800691))) (node (node (lf 9961593089371192508422) (lf 1134986279256293392) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1531963) (lf 123156845821996) (lf 1531963) (lf 1531963)) (node (lf 1810587) (lf 134154579509304) (lf 1810587) (lf 1810587)) (node (lf 9408965512754617893054) (lf 1098982770468175928) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777399830) (lf 10603446300) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1144019871287656606) (lf 116561923440716) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7852597349) (lf 130854501072904) (lf 7852597349) (lf 7852597349)) (lf 3359031)) (node (node (lf 31338833174537) (lf 918844280247222300) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772278987) (lf 9298086860234290741312) (lf 15772278987) (lf 15772278987)) (node (lf 139104127590605) (lf 8560036937906308562980) (lf 139104127590605) (lf 139104127590605)) (lf 3277173))) (node (node (node (lf 11208351879) (lf 13691805772) (lf 11208351879) (lf 11208351879)) (node (lf 133602945163411) (lf 9371954882630858309662) (lf 133602945163411) (lf 133602945163411)) (node (lf 1008921229322190992) (lf 116011094556710) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056315) (lf 12616925232) (lf 2056315) (lf 2056315))) (node (node (lf 44531361898509) (lf 8264898028930557345808) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015911276699) (lf 9371765739143089799212) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241820749) (lf 1004417078864248894) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 1062963873886077008) (lf 3211529) (lf 3211529))) (node (node (lf 123158188507280) (lf 927833887449874460) (lf 123158188507280) (lf 123158188507280)) (node (lf 1663171) (lf 9371765743541136310324) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 846766899294666764) (lf 16443547813) (lf 16443547813)) (lf 3522881)) (node (node (lf 127554691580068) (lf 1144030862041055260) (lf 127554691580068) (lf 127554691580068)) (node (lf 112713566560397) (lf 9298167936022699835476) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773452495) (lf 7010564478907416199204) (lf 140203773452495) (lf 140203773452495)) (lf 3506559))) (node (node (node (lf 10403029131) (lf 1008913531129298998) (lf 10403029131) (lf 10403029131)) (node (lf 134702322573477) (lf 8264961092519480180776) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653364932) (lf 1004417077522071594) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372081034555501134010) (lf 936856480001851440) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1269907) (lf 123154966773776) (lf 1269907) (lf 1269907)) (node (lf 139100906021045) (lf 123157382692916) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843423) (lf 103363622584328) (lf 1843423) (lf 1843423)) (node (lf 3473693) (lf 8781713156148537688168) (lf 3473693) (lf 3473693))) (node (node (lf 95119098552453) (lf 12885426204) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893181639) (lf 7527136373262611120182) (lf 13893181639) (lf 13893181639)) (node (lf 13282128667113555558440) (lf 801717703244398604) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3457359)) (node (node (lf 8633913990596238000266) (lf 98966650126366) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854107422429315212) (lf 127558314950664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7047094321) (lf 936852087592583204) (lf 7047094321) (lf 7047094321)) (lf 100066497314844)))) (node (node (node (node (lf 1597573) (lf 900809546275553310) (lf 1597573) (lf 1597573)) (node (lf 130304812884133) (lf 7527091324072197799966) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 950363984509779982) (lf 1712209) (lf 1712209)) (node (lf 16443662549) (lf 1098969576328593446) (lf 16443662549) (lf 16443662549))) (node (node (lf 112711552835723) (lf 1144037463741677664) (lf 112711552835723) (lf 112711552835723)) (node (lf 135252682399922) (lf 9371873823335123632168) (lf 135252682399922) (lf 135252682399922)) (node (lf 6510288969) (lf 116010422566962) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544902529118) (lf 9002947954557074407474) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12550660251) (lf 9298023783451228373008) (lf 12550660251) (lf 12550660251)) (node (lf 69823216672799) (lf 109964048269376) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876163) (lf 127550328537096) (lf 1876163) (lf 1876163)) (lf 3195179)) (node (node (lf 1035927981128999074) (lf 1135007169977434140) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1044949476249747652) (lf 9298167921729048674362) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16846250155) (lf 103363622862862) (lf 16846250155) (lf 16846250155)) (lf 3309923))) (node (node (node (lf 4630618117) (lf 12080930868) (lf 4630618117) (lf 4630618117)) (node (lf 4362477585) (lf 7527172388865490616350) (lf 4362477585) (lf 4362477585)) (node (lf 53331750363153) (lf 1004407181514620964) (lf 53331750363153) (lf 53331750363153)) (node (lf 2089207) (lf 882808892466692138) (lf 2089207) (lf 2089207))) (node (node (lf 113810124972175) (lf 6641539514444890226704) (lf 113810124972175) (lf 113810124972175)) (node (lf 11585104749883086422042) (lf 7084360466799689891884) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1728715) (lf 122608298721342) (lf 1728715) (lf 1728715)) (node (lf 2072801) (lf 1099009158747635768) (lf 2072801) (lf 2072801))) (node (node (lf 12819095707) (lf 900806791724777500) (lf 12819095707) (lf 12819095707)) (node (lf 1441187619047669808) (lf 123159127523406) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693605) (lf 1044949469739221000) (lf 7315693605) (lf 7315693605)) (lf 3277113)) (node (node (lf 26940786647049) (lf 1135017065582231580) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162629) (lf 9298167925027583557696) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930598604) (lf 765702100364902436) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3219847))) (node (node (node (lf 40134926016521) (lf 15033720928) (lf 40134926016521) (lf 40134926016521)) (node (lf 8929043885775664726162) (lf 100066832859176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1745107) (lf 1004417077253636134) (lf 1745107) (lf 1745107)) (node (lf 8523833459) (lf 129749620293680) (lf 8523833459) (lf 8523833459))) (node (node (lf 26939175837705) (lf 6715389541134645952528) (lf 26939175837705) (lf 26939175837705)) (node (lf 102816351084699) (lf 9371846803936382615596) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241755165) (lf 1099000917779185732) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 1071986466303623276) (lf 3178765) (lf 3178765))) (node (node (lf 417827) (lf 1144006672784883740) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 8265060178308352278580) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 765688905688498188) (lf 7047274535) (lf 7047274535)) (lf 3293509)) (node (node (lf 1400875) (lf 6641584558137745408030) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 122605076070408) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017663182) (lf 8707664933691781955620) (lf 139654017663182) (lf 139654017663182)) (lf 9663963152))) (node (node (node (lf 11476787339) (lf 878307492936286266) (lf 11476787339) (lf 11476787339)) (node (lf 16443220149) (lf 8264979106917989695528) (lf 16443220149) (lf 16443220149)) (node (lf 729111) (lf 1071972721200316458) (lf 729111) (lf 729111)) (node (lf 1711436586065756252) (lf 1071971067906097200) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1745043) (lf 9371756716550672252944) (lf 1745043) (lf 1745043)) (node (lf 139100905971885) (lf 105565330604086) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843297) (lf 801730896981164040) (lf 1843297) (lf 1843297)) (lf 3408159)) (node (node (lf 125906229502117) (lf 14227767324) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893165191) (lf 8265042165009354391606) (lf 13893165191) (lf 13893165191)) (node (lf 15638241481) (lf 103363488710668) (lf 15638241481) (lf 15638241481)) (lf 3424597)) (node (node (lf 26941055131661) (lf 109961766567966) (lf 26941055131661) (lf 26941055131661)) (node (lf 100948774286038799349235726) (lf 1004392886252634124) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1657385142991847472) (lf 1098981674178215972) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 113260637044764)))) (node (node (node (node (lf 1597575) (lf 1008913529518686238) (lf 1597575) (lf 1597575)) (node (lf 1062952877763674276) (lf 9371765731446508404766) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412361) (lf 1062972117136277518) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980549861) (lf 801734195516145706) (lf 16980549861) (lf 16980549861))) (node (node (lf 112711552835717) (lf 774698303697944592) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737953558581) (lf 98967589650476) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007691) (lf 1099000916571226162) (lf 1007691) (lf 1007691)) (node (lf 115457101795695841518534718) (lf 104466221613112) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 156132597514252) (lf 8265060158517142978576) (lf 156132597514252) (lf 156132597514252)) (node (lf 140200686117047) (lf 123158187999296) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892547) (lf 127550328602632) (lf 1892547) (lf 1892547)) (lf 3178801)) (node (node (lf 1384489) (lf 1008908577555300380) (lf 1384489) (lf 1384489)) (node (lf 127557309112516) (lf 7822320312737077985344) (lf 127557309112516) (lf 127557309112516)) (node (lf 8389501005) (lf 1044938477173276686) (lf 8389501005) (lf 8389501005)) (lf 3244397))) (node (node (node (lf 13221601413) (lf 13087719478) (lf 13221601413) (lf 13221601413)) (node (lf 92487031319406406334308386) (lf 7600977379558972555294) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 123709085573325) (lf 1062965521542905892) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577880247) (lf 1071960076816597034) (lf 16577880247) (lf 16577880247))) (node (node (lf 7600770206283894702214) (lf 7526983229984559317008) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105016045559963) (lf 8264952087519248678956) (lf 105016045559963) (lf 105016045559963)) (node (lf 1663131) (lf 122609506680912) (lf 1663131) (lf 1663131)) (node (lf 139654889996480) (lf 1062953978281427006) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 1581215) (lf 1008893184392282140) (lf 1581215) (lf 1581215)) (node (lf 175926222979120) (lf 138552693194836) (lf 175926222979120) (lf 175926222979120)) (node (lf 15906709733) (lf 639588116121894924) (lf 15906709733) (lf 15906709733)) (lf 3522875)) (node (node (lf 57727112224777) (lf 1008918473160097820) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344237589254090412032012) (lf 7822347338732888768584) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298226494919463764140) (lf 801730896981262372) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3441021))) (node (node (node (lf 9740205152083120300038) (lf 17047249022) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 31339638579237) (lf 113260972589096) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 950357389318963242) (lf 1744981) (lf 1744981)) (node (lf 16980599027) (lf 114361826410544) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035389090457605750796) (lf 9371720687753653223440) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9224227824150620029082) (lf 9371900847131911159852) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832804045) (lf 1071986467847127148) (lf 14832804045) (lf 14832804045)) (node (lf 3326221) (lf 8707800055974254477374) (lf 3326221) (lf 3326221))) (node (node (lf 1466531) (lf 900814488306286620) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 9371954894725486215220) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 8707628891700623392780) (lf 15638257863) (lf 15638257863)) (lf 3457353)) (node (node (lf 90068884532266470469812234) (lf 7527028273677414498334) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306960629957) (lf 14965669896) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976913) (lf 855774093315080228) (lf 7449976913) (lf 7449976913)) (lf 1008913528579162128))) (node (node (node (lf 1155085) (lf 918841539252813888) (lf 1155085) (lf 1155085)) (node (lf 34638441930803) (lf 7527136365566029725736) (lf 34638441930803) (lf 34638441930803)) (node (lf 974919) (lf 14965735472) (lf 974919) (lf 974919)) (node (lf 16980599021) (lf 1099008059235991600) (lf 16980599021) (lf 16980599021))) (node (node (lf 1745077) (lf 7527091316375616405520) (lf 1745077) (lf 1745077)) (node (lf 1135011022429913260) (lf 116560447045686) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1585320401457348688) (lf 1044925280483049480) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178789)) (node (node (lf 8412526037914533249156) (lf 819754091852234780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 9371873831031705026614) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 882808890453426188) (lf 1925227) (lf 1925227)) (lf 3391835)) (node (node (lf 59926403964941) (lf 123155906297886) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405666967751) (lf 122604942131212) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662515) (lf 9003083054849314373668) (lf 16443662515) (lf 16443662515)) (lf 123158389325852))))) (node (node (node (node (node (lf 90119) (lf 10603749406) (lf 90119) (lf 90119)) (node (lf 103915460059301) (lf 7527082316872943042590) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405532717199) (lf 1062965519932293132) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727329415253) (lf 1044926379994775590) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 42334217805837) (lf 1135014321366990912) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638307680295) (lf 7527172394363048755240) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023635) (lf 116012436029488) (lf 2023635) (lf 2023635)) (node (lf 16980484317) (lf 1071954575231483954) (lf 16980484317) (lf 16980484317))) (node (node (lf 3691241495) (lf 7084387473004291375120) (lf 3691241495) (lf 3691241495)) (node (lf 69823350956091) (lf 109963645616186) (lf 69823350956091) (lf 69823350956091)) (node (lf 876645) (lf 1044926379994693640) (lf 876645) (lf 876645)) (lf 3326245)) (node (node (lf 10847144904496058220550) (lf 1144013269854748700) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527527676485877828) (lf 8265006138411358617658) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040960235) (lf 1098981672567603212) (lf 16040960235) (lf 16040960235)) (lf 3440993))) (node (node (node (lf 1597587) (lf 864783498371137576) (lf 1597587) (lf 1597587)) (node (lf 3288703017) (lf 9371783745845017919518) (lf 3288703017) (lf 3288703017)) (node (lf 5436465169) (lf 122606552743972) (lf 5436465169) (lf 5436465169)) (node (lf 16443416757) (lf 801734195918815274) (lf 16443416757) (lf 16443416757))) (node (node (lf 918828891648401540) (lf 864770297587531792) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1405154423445291048) (lf 112161729380396) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1810643) (lf 127558314950712) (lf 1810643) (lf 1810643)) (node (lf 17114783935) (lf 134153036005432) (lf 17114783935) (lf 17114783935))) (node (node (lf 156136825397260) (lf 9371954874934276915216) (lf 156136825397260) (lf 156136825397260)) (node (lf 864796144299327646) (lf 123158724870216) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990819) (lf 114361826410504) (lf 1990819) (lf 1990819)) (lf 3195187)) (node (node (lf 31339370061863) (lf 1008911876090232860) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893214411) (lf 9298077853035035983936) (lf 13893214411) (lf 13893214411)) (node (lf 139104127639757) (lf 747687701855387684) (lf 139104127639757) (lf 139104127639757)) (lf 3482023))) (node (node (node (lf 1006706695) (lf 12886237248) (lf 1006706695) (lf 1006706695)) (node (lf 133602810945683) (lf 8265096195010743402526) (lf 133602810945683) (lf 133602810945683)) (node (lf 114912724066449) (lf 950352991003951142) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023657) (lf 855781789896425520) (lf 2023657) (lf 2023657))) (node (node (lf 1187857) (lf 6862945479326081286160) (lf 1187857) (lf 1187857)) (node (lf 103916399583387) (lf 7600878308063751618604) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321741) (lf 130856045215854) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 1062957276816310340) (lf 3350935) (lf 3350935))) (node (node (lf 1581201) (lf 837761893560287260) (lf 1581201) (lf 1581201)) (node (lf 614467) (lf 6863008549512073887796) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 738667307924226060) (lf 15906676933) (lf 15906676933)) (lf 3440961)) (node (node (lf 128104447402149) (lf 1135020364117164060) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323595) (lf 9371954907919625748556) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449927759) (lf 1098968476816900132) (lf 7449927759) (lf 7449927759)) (lf 3383707))) (node (node (node (lf 2885804043) (lf 918841538581725238) (lf 2885804043) (lf 2885804043)) (node (lf 103915996995749) (lf 6863008542915004121128) (lf 103915996995749) (lf 103915996995749)) (node (lf 14832804037) (lf 950367284923760682) (lf 14832804037) (lf 14832804037)) (node (lf 17114816699) (lf 936853181466918960) (lf 17114816699) (lf 17114816699))) (node (node (lf 14026940559) (lf 109960827043856) (lf 14026940559) (lf 14026940559)) (node (lf 106115557187757) (lf 109963242962996) (lf 106115557187757) (lf 106115557187757)) (node (lf 778319) (lf 103363488350216) (lf 778319) (lf 778319)) (node (lf 3375389) (lf 8707908152260916215888) (lf 3375389) (lf 3375389))) (node (node (lf 88255274378863047984037892) (lf 12080021532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172895966150788) (lf 9297996782744185028662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 936825693676109836) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490125)) (node (node (lf 837764100167843978) (lf 6641602572536254922782) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8117504253868195217548) (lf 122608297689096) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315726417) (lf 1071946878650089508) (lf 7315726417) (lf 7315726417)) (lf 1335324)))) (node (node (node (node (lf 1138821) (lf 819744752982736926) (lf 1138821) (lf 1138821)) (node (lf 130304812884139) (lf 6863008537417445982238) (lf 130304812884139) (lf 130304812884139)) (node (lf 8781650092566125297806) (lf 122605076348942) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724936101522781798452) (lf 936839987327336486) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 81000834017453136398098436) (lf 1008922877850550356) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 135802505322663) (lf 8265060171711282511912) (lf 135802505322663) (lf 135802505322663)) (node (lf 135254830104774) (lf 129757338239024) (lf 135254830104774) (lf 135254830104774)) (node (lf 139104127525053) (lf 1098981675117740082) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3959676955) (lf 7527136352371890192400) (lf 3959676955) (lf 3959676955)) (node (lf 34638576148511) (lf 123157785346106) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892581) (lf 12616859656) (lf 1892581) (lf 1892581)) (lf 3260711)) (node (node (lf 127004935774343) (lf 927841584031383580) (lf 127004935774343) (lf 127004935774343)) (node (lf 128106595147973) (lf 9371864826031473524794) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846282987) (lf 9003074034455920082956) (lf 16846282987) (lf 16846282987)) (lf 3539297))) (node (node (node (lf 2483101701) (lf 1008900885470511148) (lf 2483101701) (lf 2483101701)) (node (lf 35737416572945) (lf 7822284265248361283614) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750395921) (lf 122606552809508) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523800679) (lf 1062942977796014122) (lf 8523800679) (lf 8523800679))) (node (node (lf 113809185431691) (lf 1143993478645252112) (lf 113809185431691) (lf 113809185431691)) (node (lf 34638576115755) (lf 138550008840236) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827019) (lf 134155384815672) (lf 1827019) (lf 1827019)) (node (lf 2089213) (lf 1098986069003108408) (lf 2089213) (lf 2089213))) (node (node (lf 10551960982613777399822) (lf 810734797835190300) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 123158993305676) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 936853181466918920) (lf 7047258181) (lf 7047258181)) (lf 3178809)) (node (node (lf 57728185999399) (lf 927851479636181020) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893197963) (lf 9371873836529263165504) (lf 13893197963) (lf 13893197963)) (node (lf 139104127590573) (lf 9002758795676143108132) (lf 139104127590573) (lf 139104127590573)) (lf 3252619))) (node (node (node (lf 13355835527) (lf 13826023502) (lf 13355835527) (lf 13355835527)) (node (lf 133603213598867) (lf 94569274638376) (lf 133603213598867) (lf 133603213598867)) (node (lf 1008921229322158224) (lf 122608164323366) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523849851) (lf 104457765847088) (lf 8523849851) (lf 8523849851))) (node (node (lf 26939175854089) (lf 9297915697060171284496) (lf 26939175854089) (lf 26939175854089)) (node (lf 138001528610995) (lf 9371783753541599313964) (lf 138001528610995) (lf 138001528610995)) (node (lf 8389369941) (lf 1062972120357503038) (lf 8389369941) (lf 8389369941)) (node (lf 3227913) (lf 1071971073140834384) (lf 3227913) (lf 3227913))) (node (node (lf 303139) (lf 954855485616750620) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 8264979113515059462196) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 7674584201973245181964) (lf 15369543845) (lf 15369543845)) (lf 3547567)) (node (node (lf 127554691580068) (lf 1135030259721961500) (lf 127554691580068) (lf 127554691580068)) (node (lf 130305886871693) (lf 9371954912317672259668) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144045712696983758) (lf 7231925407792333471780) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3539327))) (node (node (node (lf 11476770955) (lf 1135014320695902262) (lf 11476770955) (lf 11476770955)) (node (lf 16443154611) (lf 9371765736944066543656) (lf 16443154611) (lf 16443154611)) (node (lf 729171) (lf 1044951123436044330) (lf 729171) (lf 729171)) (node (lf 2072701) (lf 1044942872669356080) (lf 2072701) (lf 2072701))) (node (node (lf 1466515) (lf 138548129792016) (lf 1466515) (lf 1466515)) (node (lf 139100906021037) (lf 138550545711156) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827023) (lf 936826793187459080) (lf 1827023) (lf 1827023)) (lf 3490077)) (node (node (lf 125905692598437) (lf 13422362652) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503794375) (lf 7822284278442500816950) (lf 15503794375) (lf 15503794375)) (node (lf 15638257865) (lf 846774595876175884) (lf 15638257865) (lf 15638257865)) (lf 3490127)) (node (node (lf 1053944578863022218) (lf 100066161770526) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8707854109071898083468) (lf 129757338238984) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657385143260479568) (lf 1044938478649671716) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 107214597963804)))) (node (node (node (node (lf 1138823) (lf 900827138461597726) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 7600878300367170224158) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 1004407180038225934) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662517) (lf 936852087726800934) (lf 16443662517) (lf 16443662517))) (node (node (lf 95117487743109) (lf 1144052856904466556) (lf 95117487743109) (lf 95117487743109)) (node (lf 135252212596902) (lf 9371900844932887904296) (lf 135252212596902) (lf 135252212596902)) (node (lf 761931) (lf 122607492333618) (lf 761931) (lf 761931)) (node (lf 14093884496544902398014) (lf 9003056040948131495986) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12550627475) (lf 9371810759746200797200) (lf 12550627475) (lf 12550627475)) (node (lf 11732417495893935570974) (lf 112163071557696) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1876131) (lf 936846584397053960) (lf 1876131) (lf 1876131)) (lf 3244331)) (node (node (lf 1035920284480454790) (lf 1144014369366392860) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114362699792580) (lf 9371954898024021098554) (lf 114362699792580) (lf 114362699792580)) (node (lf 15772246187) (lf 936826793187737614) (lf 15772246187) (lf 15772246187)) (lf 3342691))) (node (node (node (lf 4630814725) (lf 12080144436) (lf 4630814725) (lf 4630814725)) (node (lf 11215908654132547092496) (lf 7600959365160463040542) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 5436416017) (lf 950373881590972452) (lf 5436416017) (lf 5436416017)) (node (lf 2023655) (lf 936852087995236394) (lf 2023655) (lf 2023655))) (node (node (lf 113810124955787) (lf 6715326490739862650896) (lf 113810124955787) (lf 113810124955787)) (node (lf 94905178124557991190806554) (lf 7379508371979579588652) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056403) (lf 116011631607876) (lf 2056403) (lf 2056403)) (node (lf 2072769) (lf 882809993186279486) (lf 2072769) (lf 2072769))) (node (node (lf 12819095695) (lf 918821190502694940) (lf 12819095695) (lf 12819095695)) (node (lf 175926223028280) (lf 138552290541646) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852564549) (lf 1062963868517138440) (lf 7852564549) (lf 7852564549)) (lf 3359035)) (node (node (lf 57727649128485) (lf 1144024264971190300) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 9371954901322555981888) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598572) (lf 846770199440212004) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3375485))) (node (node (node (lf 9740061023700435124228) (lf 15033983072) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8929061900174174208146) (lf 102265856147496) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728707) (lf 1062972118746890278) (lf 1728707) (lf 1728707)) (node (lf 8523833451) (lf 134148203675696) (lf 8523833451) (lf 8523833451))) (node (node (lf 44531361882121) (lf 7379472327789397770256) (lf 44531361882121) (lf 44531361882121)) (node (lf 138001260109995) (lf 8265060173910305767468) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369885) (lf 1062965524495695952) (lf 8389369885) (lf 8389369885)) (node (lf 3195149) (lf 1099008064067895404) (lf 3195149) (lf 3195149))) (node (node (lf 1351843) (lf 11543085084) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 9371864822732938641460) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 6567806579146423091212) (lf 7449927719) (lf 7449927719)) (lf 3342661)) (node (node (lf 10994520700901422022666) (lf 6715371534432717832222) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130306960662733) (lf 122606552645640) (lf 130306960662733) (lf 130306960662733)) (node (lf 139654017630414) (lf 8781451909986754379812) (lf 139654017630414) (lf 139654017630414)) (lf 13087408144))) (node (node (node (lf 13624270987) (lf 1008908582051905594) (lf 13624270987) (lf 13624270987)) (node (lf 16443154597) (lf 9297996775047603634216) (lf 16443154597) (lf 16443154597)) (node (lf 974931) (lf 1098994318964588586) (lf 974931) (lf 974931)) (node (lf 1711436586065690716) (lf 1062977062656868400) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 14295670931) (lf 6863008529720864587792) (lf 14295670931) (lf 14295670931)) (node (lf 864795044787683500) (lf 109963377180726) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 12986944728738600517712) (lf 90163711868936) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473695)) (node (node (lf 6641602578041397330052) (lf 15033171996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503777927) (lf 9371846809433940754486) (lf 15503777927) (lf 15503777927)) (node (lf 15638241449) (lf 1062926485121597452) (lf 15638241449) (lf 15638241449)) (lf 3490133)) (node (node (lf 59926672416811) (lf 112160789856286) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644900102929465358) (lf 950352989259120652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657384043480219696) (lf 9002866882067200196644) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 116559171977244)))) (node (node (node (node (lf 1204363) (lf 1134996726899245086) (lf 1204363) (lf 1204363)) (node (lf 1062944631225090188) (lf 7084387480700872769566) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465225) (lf 1004393987374891044) (lf 5436465225) (lf 5436465225)) (node (lf 16980549845) (lf 93462246850602) (lf 16980549845) (lf 16980549845))) (node (node (lf 774698310208405636) (lf 9663905808) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339772813353) (lf 100067101294636) (lf 31339772813353) (lf 31339772813353)) (node (lf 614427) (lf 14161510456) (lf 614427) (lf 614427)) (node (lf 17114816759) (lf 114361826410552) (lf 17114816759) (lf 17114816759))) (node (node (lf 1279072873654468620) (lf 9371864802941729341456) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 105015911309471) (lf 138551351017536) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990891) (lf 129749620293640) (lf 1990891) (lf 1990891)) (lf 3211569)) (node (node (lf 26940786663461) (lf 1135009369000722460) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 8265042170506912530496) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 1062952875682791438) (lf 8389500973) (lf 8389500973)) (lf 3285391))) (node (node (node (lf 1351813) (lf 12482723875) (lf 1351813) (lf 1351813)) (node (lf 92487031301390908245950482) (lf 8265060166213724373022) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912858316945) (lf 1062972118612672548) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114783975) (lf 1098981674580869162) (lf 17114783975) (lf 17114783975))) (node (node (lf 927820697673220230) (lf 7600770206279531741200) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 138001528627387) (lf 9371756731943835041836) (lf 138001528627387) (lf 138001528627387)) (node (lf 2056347) (lf 127557510332520) (lf 2056347) (lf 2056347)) (node (lf 3187075) (lf 1071961177536184382) (lf 3187075) (lf 3187075))) (node (node (lf 1843359) (lf 1134993975837704220) (lf 1843359) (lf 1843359)) (node (lf 12953575613) (lf 139652204838996) (lf 12953575613) (lf 12953575613)) (node (lf 16443580645) (lf 846754804666581004) (lf 16443580645) (lf 16443580645)) (lf 3244351)) (node (node (lf 31339370061833) (lf 1135019264605519900) (lf 31339370061833) (lf 31339370061833)) (node (lf 100344827885064449117683724) (lf 8265069196502723313736) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413527748780) (lf 90163711967268) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3473789))) (node (node (node (lf 9740205152083120300036) (lf 1144021519816441908) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 64325255864371) (lf 116559507521576) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632900) (lf 116009885696042) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980599019) (lf 127555966140464) (lf 16980599019) (lf 16980599019))) (node (node (lf 10035389090457605750792) (lf 98965710602256) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9224227824150619963546) (lf 9371954890327439704108) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353237) (lf 1071986468652433516) (lf 16980353237) (lf 16980353237)) (node (lf 3162383) (lf 8781587032269226901566) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 918828887084204060) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 7084387493895012302902) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 9002776796880513089548) (lf 15638257831) (lf 15638257831)) (lf 3244363)) (node (node (lf 10994736881380117200906) (lf 7600815249972386922526) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121509793800333) (lf 14965735432) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976881) (lf 882795691481956388) (lf 7449976881) (lf 7449976881)) (lf 1135014318145765392))) (node (node (node (lf 15944059559947) (lf 927847087293972544) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339772796967) (lf 7822284270745919422504) (lf 31339772796967) (lf 31339772796967)) (node (lf 581655) (lf 14161510448) (lf 581655) (lf 581655)) (node (lf 16980598973) (lf 103366038847538) (lf 16980598973) (lf 16980598973))) (node (node (lf 14295670917) (lf 7600878292670588829712) (lf 14295670917) (lf 14295670917)) (node (lf 1135012671898681516) (lf 123157516910646) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1585320401457315920) (lf 91262686642184) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195173)) (node (node (lf 8412526040113556504708) (lf 837768490630152220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 8265096208204882935862) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742763) (lf 936852085981970444) (lf 7315742763) (lf 7315742763)) (lf 3490139)) (node (node (lf 26941055082509) (lf 138549069316126) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858267791) (lf 122604942196748) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880243) (lf 846770199574429734) (lf 16577880243) (lf 16577880243)) (lf 138551552344092))))) (node (node (node (node (node (lf 155655) (lf 13087522846) (lf 155655) (lf 155655)) (node (lf 95119232770189) (lf 7822230222052832739358) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532684431) (lf 1062972117002059788) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727329300565) (lf 801731996895559718) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 80999653353768227677749252) (lf 1144021520621748288) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 65425170161703) (lf 7600959370658021179432) (lf 65425170161703) (lf 65425170161703)) (node (lf 1827015) (lf 127557509644336) (lf 1827015) (lf 1827015)) (node (lf 16980484285) (lf 855787295239290930) (lf 16980484285) (lf 16980484285))) (node (node (lf 1269787) (lf 7600896307069098344464) (lf 1269787) (lf 1269787)) (node (lf 35738356211743) (lf 112162668904506) (lf 35738356211743) (lf 35738356211743)) (node (lf 876647) (lf 103365501861896) (lf 876647) (lf 876647)) (lf 3162407)) (node (node (lf 88859811120682653817520134) (lf 837769590141796380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754491495030974873608) (lf 9371810782835944980538) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16846266603) (lf 7674701295563557027852) (lf 16846266603) (lf 16846266603)) (lf 3473761))) (node (node (node (lf 7158066364012550996100) (lf 810742501865848876) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416605713) (lf 7379562407478526738462) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395977) (lf 950357388916310052) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298262528114529304756) (lf 8707664936990316838954) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1171471) (lf 927820693310242832) (lf 1171471) (lf 1171471)) (node (lf 1405158271937331240) (lf 113261241024556) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1810635) (lf 129756532932664) (lf 1810635) (lf 1810635)) (node (lf 17114718399) (lf 936853181466918968) (lf 17114718399) (lf 17114718399))) (node (node (lf 1302559) (lf 9372080975723843518480) (lf 1302559) (lf 1302559)) (node (lf 9371810785588751548574) (lf 139651399532616) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 8929278100447367282850) (lf 127555966140424) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227955)) (node (node (lf 26940786663433) (lf 1135012667535654940) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772262603) (lf 9371864829330008408128) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 846768000416923684) (lf 139104127639725) (lf 139104127639725)) (lf 3506545))) (node (node (node (lf 2617319431) (lf 13087801408) (lf 2617319431) (lf 2617319431)) (node (lf 102816619585683) (lf 9298113863140357341214) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085556881) (lf 122606686961702) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007273) (lf 1062947375842476080) (lf 2007273) (lf 2007273))) (node (node (lf 9346855575561) (lf 7527028265980833103888) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001394393259) (lf 7822239236948668891180) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389402717) (lf 130856850522222) (lf 8389402717) (lf 8389402717)) (node (lf 3514795) (lf 1071964476071067716) (lf 3514795) (lf 3514795))) (node (node (lf 1843345) (lf 864783491727163420) (lf 1843345) (lf 1843345)) (node (lf 1614019) (lf 7084369478396991160372) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 6567779557548658819084) (lf 15906676901) (lf 15906676901)) (lf 3473729)) (node (node (lf 11342758052) (lf 1144027563506122780) (lf 11342758052) (lf 11342758052)) (node (lf 114912724082829) (lf 9298167932724164952142) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735119) (lf 801730897383931940) (lf 8523735119) (lf 8523735119)) (lf 3408255))) (node (node (node (lf 5033517067) (lf 954870335600754742) (lf 5033517067) (lf 5033517067)) (node (lf 12685058227) (lf 7084369471799921393704) (lf 12685058227) (lf 12685058227)) (node (lf 16443482325) (lf 1004410480452206634) (lf 16443482325) (lf 16443482325)) (node (lf 16846315707) (lf 1071961172301299760) (lf 16846315707) (lf 16846315707))) (node (node (lf 14026940557) (lf 112159850332176) (lf 14026940557) (lf 14026940557)) (node (lf 139101174472891) (lf 112162266251316) (lf 139101174472891) (lf 139101174472891)) (node (lf 1040479) (lf 936825693675814920) (lf 1040479) (lf 1040479)) (node (lf 3391773) (lf 8781695128555888640080) (lf 3391773) (lf 3391773))) (node (node (lf 88255274414891845003001860) (lf 12214255644) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 9371783759039157452854) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1062926485121531916) (lf 1908841) (lf 1908841)) (lf 3359055)) (node (node (lf 1053944578930204834) (lf 6862963501421172195358) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8707800064226900869260) (lf 116012436029448) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315726385) (lf 1098968476816965668) (lf 7315726385) (lf 7315726385)) (lf 1597468)))) (node (node (node (node (lf 1204357) (lf 878301993499017246) (lf 1204357) (lf 1204357)) (node (lf 130303739125901) (lf 7084369466302363254814) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125265038) (lf 116011094360078) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724904574675183108148) (lf 1044926379994841126) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 95117487743115) (lf 1144030866671910996) (lf 95117487743115) (lf 95117487743115)) (node (lf 104465887019174) (lf 9371864816135868874792) (lf 104465887019174) (lf 104465887019174)) (node (lf 6510288981) (lf 130856044576816) (lf 6510288981) (lf 6510288981)) (node (lf 9335178535360133824700) (lf 8707718984583891894322) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10671579283) (lf 7600923328666862616592) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705591) (lf 138550948364346) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925349) (lf 107756703318024) (lf 1925349) (lf 1925349)) (lf 3309863)) (node (node (lf 127005875298439) (lf 954863182198259740) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107132035271) (lf 9298113878533520130106) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 6567779558648170446862) (lf 16040943819) (lf 16040943819)) (lf 3162467))) (node (node (node (lf 4630585349) (lf 1135014320024813612) (lf 4630585349) (lf 4630585349)) (node (lf 4362477609) (lf 9298023791147809767454) (lf 4362477609) (lf 4362477609)) (node (lf 5436448785) (lf 116011094540324) (lf 5436448785) (lf 5436448785)) (node (lf 8523800631) (lf 1098971775351849002) (lf 8523800631) (lf 8523800631))) (node (node (lf 87420906365063) (lf 6198817656675055681552) (lf 87420906365063) (lf 87420906365063)) (node (lf 11585104751532957909018) (lf 139649520484396) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056415) (lf 104466221785150) (lf 2056415) (lf 2056415)) (node (lf 2089185) (lf 1044949469739221048) (lf 2089185) (lf 2089185))) (node (node (lf 10551960982613777367054) (lf 819741997224149020) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356228145) (lf 139651667968076) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047258149) (lf 1062953972912341000) (lf 7047258149) (lf 7047258149)) (lf 3211577)) (node (node (lf 57727112241161) (lf 954873077803057180) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634004080183119200394) (lf 8265096213702441074752) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307497500845) (lf 765702099828031524) (lf 130307497500845) (lf 130307497500845)) (lf 3449251))) (node (node (node (lf 13356032135) (lf 14228414548) (lf 13356032135) (lf 13356032135)) (node (lf 6863008549520194945170) (lf 6641602578033813061672) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1008921229187940496) (lf 1004407181648838694) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389615731) (lf 114354578456624) (lf 8389615731) (lf 8389615731))) (node (node (lf 44531361898505) (lf 9371702673355143708688) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015911211163) (lf 7600959372857044434988) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820701) (lf 1071979319612260414) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 1062977068025610344) (lf 3293449) (lf 3293449))) (node (node (lf 319523) (lf 1008898681950502940) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 9371783757939645825076) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 8707601870102859120652) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 15570641062) (lf 1144037459110920220) (lf 15570641062) (lf 15570641062)) (node (lf 121510062301381) (lf 9372081013107238862932) (lf 121510062301381) (lf 121510062301381)) (node (lf 139654017663206) (lf 7674647265562168016932) (lf 139654017663206) (lf 139654017663206)) (lf 107212047613968))) (node (node (node (lf 13624254603) (lf 1144021519950659638) (lf 13624254603) (lf 13624254603)) (node (lf 12685058213) (lf 7084387486198430908456) (lf 12685058213) (lf 12685058213)) (node (lf 729159) (lf 1062965521945559082) (lf 729159) (lf 729159)) (node (lf 14020088513050675347548) (lf 1044949469739221040) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12013756563) (lf 139647641436176) (lf 12013756563) (lf 12013756563)) (node (lf 106115557138605) (lf 139650057355316) (lf 106115557138605) (lf 106115557138605)) (node (lf 2089183) (lf 747687700647411720) (lf 2089183) (lf 2089183)) (lf 3522845)) (node (node (lf 99517145063557) (lf 13690830876) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512007) (lf 8265006136212335362102) (lf 13490512007) (lf 13490512007)) (node (lf 15638257833) (lf 8707664920497642422284) (lf 15638257833) (lf 15638257833)) (lf 3539279)) (node (node (lf 1417261) (lf 102265185058846) (lf 1417261) (lf 1417261)) (node (lf 61028331806735) (lf 134155384815624) (lf 61028331806735) (lf 61028331806735)) (node (lf 1657385143260479536) (lf 1062952877159186468) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 107215269134364)))) (node (node (node (node (lf 1204359) (lf 918841536971112478) (lf 1204359) (lf 1204359)) (node (lf 130304812884109) (lf 7822239229252087496734) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465229) (lf 1004410478573158414) (lf 5436465229) (lf 5436465229)) (node (lf 139104664576213) (lf 1044938478783889446) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 112709673787525) (lf 711647907975233552) (lf 112709673787525) (lf 112709673787525)) (node (lf 135252682399910) (lf 9298167911833444024360) (lf 135252682399910) (lf 135252682399910)) (node (lf 1007709) (lf 122608164421682) (lf 1007709) (lf 1007709)) (node (lf 14093884496544365527102) (lf 9003074055346641010738) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12550627467) (lf 9371846788543219826704) (lf 12550627467) (lf 12550627467)) (node (lf 106115691405495) (lf 113262583201856) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925351) (lf 12616925192) (lf 1925351) (lf 1925351)) (lf 3309867)) (node (node (lf 8486322021408760414342) (lf 864793387331960860) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127556839325892) (lf 7527172407557188288576) (lf 127556839325892) (lf 127556839325892)) (node (lf 9224444023324234301610) (lf 9002812826777043746830) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342697))) (node (node (node (lf 1155205) (lf 13087703092) (lf 1155205) (lf 1155205)) (node (lf 1466419) (lf 8265042151815214858270) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 1004417077119418404) (lf 6510223377) (lf 6510223377)) (node (lf 2023607) (lf 1044938479052324906) (lf 2023607) (lf 2023607))) (node (node (lf 113810124955783) (lf 7084261372214724771856) (lf 113810124955783) (lf 113810124955783)) (node (lf 105016045559987) (lf 7527082324569524437036) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728667) (lf 122608701374532) (lf 1728667) (lf 1728667)) (node (lf 16980385985) (lf 936853188714823742) (lf 16980385985) (lf 16980385985))) (node (node (lf 999903581552459918) (lf 927828389891653660) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 175926223028272) (lf 139651802185806) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852564517) (lf 1071971067906097160) (lf 7852564517) (lf 7852564517)) (lf 3391803)) (node (node (lf 31338833158153) (lf 927853678659469340) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551661581) (lf 7600977402648716738632) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 8707628904894762926116) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3391869))) (node (node (node (lf 79791760605864921497911300) (lf 16912769148) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8929061901273685835922) (lf 105564391079976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990867) (lf 116009885630506) (lf 1990867) (lf 1990867)) (node (lf 8523833403) (lf 104466221613104) (lf 8523833403) (lf 8523833403))) (node (node (lf 44533509398541) (lf 7600833256674315042832) (lf 44533509398541) (lf 44533509398541)) (node (lf 7010609527555859234970) (lf 9371864818334892130348) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101305045) (lf 1062972121565462608) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 7674728344649111994430) (lf 3244301) (lf 3244301))) (node (node (lf 1368227) (lf 819749693805658140) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 8265096207105371308084) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 765688906225369100) (lf 16040927463) (lf 16040927463)) (lf 3408201)) (node (node (lf 10994736881380184383522) (lf 6862945487022662680606) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 121510062301325) (lf 116009885581320) (lf 121510062301325) (lf 121510062301325)) (node (lf 1144045712696983758) (lf 9002812838871671652388) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 878301992559493136))) (node (node (node (lf 11476885643) (lf 900825489529700416) (lf 11476885643) (lf 11476885643)) (node (lf 1098981675319574692) (lf 9371783751342576058408) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 679959) (lf 1099000916034355242) (lf 679959) (lf 679959)) (node (lf 1711436585663037532) (lf 1071984262045827120) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1482885) (lf 7084369458605781860368) (lf 1482885) (lf 1482885)) (node (lf 1135012671898730676) (lf 112162400469046) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 12986944728738600517712) (lf 103365099159560) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490079)) (node (node (lf 8412526040113757855906) (lf 16912449564) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486430125394151096454) (lf 8265060179407863906358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638012073) (lf 1098955282677432332) (lf 15638012073) (lf 15638012073)) (lf 3424599)) (node (node (lf 24741897609229) (lf 113260301500446) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929432590) (lf 1004396184787566604) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 9002947946860493013028) (lf 7852679219) (lf 7852679219)) (lf 116561319460892)))) (node (node (node (node (lf 1335435) (lf 1135014319085289502) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674252) (lf 7379535385880762466334) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523123217) (lf 950352990869733412) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980549813) (lf 103365501911082) (lf 16980549813) (lf 16980549813))) (node (node (lf 918813498284261508) (lf 810727101253779472) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737953558569) (lf 102266124582956) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007643) (lf 14966816824) (lf 1007643) (lf 1007643)) (node (lf 17114816751) (lf 127555966140472) (lf 17114816751) (lf 17114816751))) (node (node (lf 156136825397274) (lf 8265069165716397735952) (lf 156136825397274) (lf 156136825397274)) (node (lf 140200551866551) (lf 139650862661696) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925315) (lf 134148203675656) (lf 1925315) (lf 1925315)) (lf 3244337)) (node (node (lf 31338833174565) (lf 1144016568389681180) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302231115) (lf 9298059838636526469184) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 8781587005880947834894) (lf 7315497005) (lf 7315497005)) (lf 3375473))) (node (node (node (lf 1613957) (lf 12483584058) (lf 1613957) (lf 1613957)) (node (lf 102816619602099) (lf 9371864810638310735902) (lf 102816619602099) (lf 102816619602099)) (node (lf 123709085573321) (lf 1071979317867429924) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114783927) (lf 9003074050948594499626) (lf 17114783927) (lf 17114783927))) (node (node (lf 927828394321764490) (lf 9297870661063897497616) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 103916399648939) (lf 7084369473998944649260) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956932425629850) (lf 127558315638888) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3219847) (lf 1098982775300456510) (lf 3219847) (lf 3219847))) (node (node (lf 12953313425) (lf 1144001175226662940) (lf 12953313425) (lf 12953313425)) (node (lf 1581247) (lf 138553498501216) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 7674485122781442850828) (lf 15638241477) (lf 15638241477)) (lf 3350935)) (node (node (lf 57728186064937) (lf 1144026463994478620) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939109294114947084) (lf 9371954905720602493000) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 103365099257892) (lf 1957999) (lf 1957999)) (lf 3506557))) (node (node (node (lf 1138699) (lf 837769597188259894) (lf 1138699) (lf 1138699)) (node (lf 64324987412517) (lf 123156577386536) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544200349672429731908) (lf 116011094589482) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16980598971) (lf 129754989428784) (lf 16980598971) (lf 16980598971))) (node (node (lf 10035389090457605734408) (lf 100065222246416) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 9224218816401005428890) (lf 100067638165556) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980353229) (lf 1099008066416705644) (lf 16980353229) (lf 16980353229)) (node (lf 3375377) (lf 8781695118660283990078) (lf 3375377) (lf 3375377))) (node (node (lf 29140078370853) (lf 927836086473162780) (lf 29140078370853) (lf 29140078370853)) (node (lf 7822338331541218279556) (lf 7379535399074901999670) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 801717702841729036) (lf 16040911047) (lf 16040911047)) (lf 3293515)) (node (node (lf 102815948431499) (lf 8264898036627138740254) (lf 102815948431499) (lf 102815948431499)) (node (lf 130305886822541) (lf 14161510408) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449944145) (lf 936838887815708708) (lf 7449944145) (lf 7449944145)) (lf 1144021517400522768))) (node (node (node (lf 24740957921293) (lf 954870336271843392) (lf 24740957921293) (lf 24740957921293)) (node (lf 34638441930791) (lf 8265006128515753967656) (lf 34638441930791) (lf 34638441930791)) (node (lf 974871) (lf 14966816816) (lf 974871) (lf 974871)) (node (lf 139105067180221) (lf 855781789896474674) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 116560313335940) (lf 8264961079325340647440) (lf 116560313335940) (lf 116560313335940)) (node (lf 1564735) (lf 138550679928886) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 91263223513096) (lf 1843421) (lf 1843421)) (lf 3227941)) (node (node (lf 1368103) (lf 864790088797028380) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 9371900852629469298742) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960523) (lf 1044938477039058956) (lf 7449960523) (lf 7449960523)) (lf 3318163)) (node (node (lf 59926672416805) (lf 139648580960286) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405666967695) (lf 116011094343692) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846315699) (lf 91263223595046) (lf 16846315699) (lf 16846315699)) (lf 139651063988252))))))
set_option maxRecDepth 524288 in
private def p29550 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d840ec857d1ee92d1e0ea81691a06003c6888155049e0b9415b8d2d1a320cbc13f8b469f3734640ea8f3f00be0a446818d0902a23d840cd800f1f36345413e8d25042634d42be81d90e261c5435f86c10e121c9c0c181810a123d7a7cdcf3f1f3634940ea816900be00741488d031a1205447b0819b02aa084c69a857d03b21c4c35f8709030609e413f824f056e34b27cdc1d51e7e05a4681800f1a22155469b8d2504223e7c7cd82e5056e2b8c1978d2c9f3734447cd832f105234b27cdc00f1eff0d045714f538a3a173a79fc1d51ec2003c54d8171157f3e646924829865a04d43538328852334646888291065e34b469282b91efe05540f3858b1f4d0a467bf8f611a222afc1488f9b1a050a461488d2d1efe34640aa882904fa345416481e5052234b468c882904fa345416482791efe055400e8f3f04ad20a67bf8f611a222afc1488d2d1efe3d840aa81e515420c5c54e42919efe34640ea819b02aa0a4435e87071052340c0a7827f030606042aa80491ea520a67cd806d00e620a27cdc1d5038a34cc7bf8d1102aa179c7b58d349053339c7bf8f611052344255fc06d00e6339c414c0e919da032446842918e363ea40ea8f9b02e23dfc7b08d1102aa3e744148fab1a6a3bdc2f385911a6607ac2ab85270486071417f8d191a0609fc1488abe9f5707547cd81711efe05542c581eb0b6a0bac6924fa99ec207540cd8d1100da01cc6738ced1f4b032411a4f9d9f4a3e747d3c5911ded3e767bf8f9c9f4b07547cd81711efe05542c581eb0b6a0b9c6924f9b9efe3e6a7d1c55703b50a4631d82908477053c13e823a9f43151c2da4f9f99ce003c6888ced01d2032446e4f9b9ec2003c54d4f619a2205540f78f9b0a1e151c69a820103ea339c7b08d089f373e6c6924f9d82aa07a27cdc1ef1f311a362c984be8cff1a3433f8ef486cb0d1c1ef83649f33055401e826f02f93e5e1ed83c9097d3e5601e817883ab075469247238f621c8a7c9c64509193e461a383649f1f013c2464f8b8aae15e23d5c79d0f55075613781d49f0f05547c54f778096065219ec7b30e39003e12c800f03ab05547c585471eed003e00781d5055609640aa833d1a323e1c68a803d01da05f42888254867b0cf47bacf7d1a690cf67ba8d151efe34240f7800f03aa0aac12c857d1a4a08446738063067a07627bacd1904ba34e469282131a6a3dd46884f8d8f621c1a007c1511a123dfc0a98d1502a2003c68441d584b207540aa8f8d0a8e3df40bb4f8d84b207540aa8f771f1700f40bd4f779a6a34442a08f769f13339c1088d248f2b0554020854d02f507560ea8d151a3209747c38d251a72084c69a8d110bce191c699470b8d821c2a362c50b0d8a1e527c3c25902aa097469c803d0a9605f27c2c349009a101c2af837683ab09646888155007a07540be85410a8e34cc7c1c5e71a693d567aa8d08854f15f40eb41d583aa34620edc6a70b9d07560ed8f7f1a1207bc0cd8d111a4a084410982b719ce34d46968063065e075438886bd0e5a179c69981c51a0609fc1534f818b663dee2c38589097d3de60f78f7b1a21076e7bf8d0903de096469282110426339c69a80630afa076c19ec7130d7e1c24076815504aa17fc2fe8523049e00f40cd8d111ef209e45f38be91a0606040218049004e33b403a8071097e03fc26e8297067a0bda7bfc2051a49003e12c8155001e143c2888d25057e095400e81ea801f09640aa817d001a003c7aa82550a3a07aa7bec2131a493dee7b981d719ce15f410a8d349eeb3dd47bcc1c51eef179c6994f758c8e073a7b9c06303e607527b8c7091edf1ecc38943ed82aa3db40bc850d0a1e0fb27b6c00b001a065428b81e89ed7162c0f44f698e461ec43964f67868e01042a683609ecb0d1c020854d06c53d8e3d887108e4b1ecc3924f6180da07a27afc00704790fb60ca801503d10f9e1f684a707cd3d761d483e88db31dfc36c47518f5a1d427adc5fb04a93d660aa80410a9a05e237fc7ad0dfd3d5e2ca807903d53d5615f8d248f231b043c8850a9ea733b469b8f5180e616f62c881e88b7316e428785bc9e9f0544024818481831f1437840bf817e00540604f4d808e154c0c24f4b80f212fa7a4c0730b1607b23adc7a50eb53d1e2758f4588a6123278dc4ed1e353d0e1c6848c9e8316442e84f3f8a3a079a79ec59303d13cee2c685cc9e730b7c79bc6690cce149a79ac10f026e04440134f3386da0dbc0cc4f31868e11a42a483648b1b163c2c684be9e5f1e0c796c7b90ee13cae3b987af0dd13ca6264811d09ee3c9e3738f258f721e0a791c3ad08213c860aa815703991db6277848d0d3a12fa363c6c70ed93c7e18e8afc88f311fc23c86949e3b13b41b583a50872102a78dc36b081d3c6632f868e9e2f33f468581ad1a253c562c881ec8bab146428e85ff0ba21aaa2e9c5d50a2e174a789c4e9021a195c0968f118d2a3c3e37b878b0f953c3608582ae9e17165425f42d9858a01dc0f542d785b212f416b410f821e04da784c5c901793c1e2d285ab0a4d3c16119842f0102036a781c4e902123bfa780c5a70b5a149a144c29b060208e41444eff860e3bea77ec4e3091e130c27c4efb820a04aa77cc4c5085a0eea77bcd371a6a17746884ef580d601bc25f4ef38a42143c01e817c9de303b41294eef829a0592776c037013d) (ReplayFast.packedGroup 6 0xc4c34a4f7586163dd27e7c6951f9b1f0c3e2874106693f2e26388291f661edc23887b90f0613e27e4c62f06123eca7e3c36b07313f1677b86729f871ee43db4fc189d20c0c086812a8f771eec3b984609f7f1e0c77e47718eea1e2c3df86728eaf1dc43dc87569f7b19cc77b8efc8ee71ebc3b94fbb899e3ee6228848f08c23cbc77e4fb389ce193441486951f4f1edc3dc87c69eeb139c32688290f6e1ee437987c71eab04ac23f86949e631bc43e2878109f13c9623087730f5e1ba408f4ef79e4a1eda69cc23f05f934ce22986210b1a149a30dc6110c36149a698c78b0ded34b6793811e9a131ee43734d03860e3c0c676c33519cf1bc45a3c7c50e81294631f829290531934339472f82123c0c08f87278de21c1e3e286e482cb00d40b246c180da16f235fc0570cff1c1c3d886c88bab16442e7454f82ae158c36045058c6a1afa077c51d0a4203bc12a433d806e028a153c53b0b6d076e10b867e8053003c2ea81c700523ecc5a38d1919f234440d881db1a5a0cbc5288d2483b717546818b4700523ecc79886fb0f6234640078cf91a2206c41538d090e4e34dc0e38a4d067a33b4383814d1052294410d85850a0a06142a781da8a0b0cf46768d19001e33e468881b10baa071c5a382a7149a00a47d98d031e621bec3d88d090e4e34dc4148a51043201a437e87b30e3a08d406280431f4d0a9e19e82a719d90cf62ea8d0300523ecc5a38f310df61ec43838d19001e33e468881b1029a14140248d09030a0cf42aa85531a5a34dc69987118b223e8a2eac0291f662d1c79886fb0f621c440ad800f19f205342ea8d2d05163dd47af8d3103da33b468487131a6e15840c98fa303a117560148fb3168e3cc437e87b30e3a34640078cf91a2206c40ad832f0e5e09e411a85d519ce03246768d31809602940e881908bab34640078cf91a2206c4014872f04f20cbc5a38fb31e621bf43d9871d046a031417f86fb0f621c440ad814d17d20cf47ba8f5f1a12349452881d10aba02940cc8ced0016005c38982571a6e173c2ea809e968f2d1c6884be78b1601b410781ea8e5f3464688832f00523ecc0078cf903620cf468481f11e621bf43d9872f054529465268a5105de295a19ecd191a220cbc0148fb3001e33e40d882a719da0cf40368ce703fa03247988291852208d219ec02902b63c540f6858b1ded0a9e014815b00e63d2478a8ef685230cf437e402980523d52052c55d052100a669280a51a5a34440078cf903e2346419782ab036205345f38be905860b040148f310df61bf43d887b30e221c747b982a7046a339c69a80c5079a085c05040299a22003c67c81f11a3206c40a68be717d209641308d39005234c40b286fb0f621c447b982a703ae339c69a857b079a085c34585430b7534c60078cf917ce2fa46984f319a4a34640078cf91a2206c41338fb8956701dc25f40a5856e3492050c0a1001a02922eac15b0a3217f42ea8199074a012c027840a949f2acc558829f149d34c629c85331a6234d401f8f971e613ee60078cf9029a058c0b08537005234e27dbc58b03cd3ed631986489f6734640078cf904c234e47adc15b1eb51c4e2c08fae8a0b01240a68505030a140c28381631f3a3eba282c14d0e0e1c243d887b30df61c4c0b185051f5d3ec62ab85ce9eb703b41368f5a9f5f01940ec4fad8c6e3eae2bb86489f5301cc0f4467f806e028c33f82fc9f4f04d405c4f9f897e3bd41e580a29f3b3d8c37d4f9b8d0e0bf23a9c77f0ea53e267c686fa879b0f341f084be9f070db41cc4f7d87ba12fa2d1c57d0b453de61b780269eeb056c28b851d0332005c12b4f6186060c045004f5f82b6005400e81990a32095a014c00f19f200a401a8d3108d203b407f47278aaa16043934f3f80c203240434b4782b6003c67c81ef03fa07c46738d251a1201b415f81e4957f00fc23480fe8e5b3d0c2bc46c1809e065a35fc5630919075601f8f30801f34940ea8f3f001e07146998d1104263e0a35ec5850b690c6608b8115004d0a460258198801f0a446818d0902a207540cd8d19039e1504360800f1a2a09f40c187090d7e1c4c6928f99052234243968f74801f1b0468c82911a0634240a88f6103aa066c18c8d2d04fe060c38486bf0e26003c69282110426339c69a80630afa076218cc319001f3d8400786bd1a491c9e0a887070e22061400281d88d7b099454d431986323df477b431983aa05a436081cf0522340c68481511ec2066c2ab872704f2060c38387090d7a1afc38d87131ef20aac18c8ced00ca07642be8d35042a3e7a18cc27903aa05a40b5800f02aa0c644148ae3002e0c6c7a982548dab1ecc36a472783aa073c69281d502d2055415b87268d8334646818abf0d8209e413e8d151a4a03b45a347278e4e0942360cabf05223424360872d80c63e22360c1d5157e05a40b58d030aaa34dc28382911a1205447b0819b0d82076468a87110e261af435f871b0e120604021804919da0c643968d2c86333e6c7b081d50336003c6888155106e2b7c0138247105208d457180c5063202e2396c2911a1205440ea819b1ec2141c0ec87110d7a1cb468c800f1a220cbc1514abf83aa073c2a08abe8e4f14747d146c18522340c68481511ec207540cd800f0a0e14240ec87130e2a1afc3608d190e121c9c13e8f5f03013dd61488d0902a2)) (q (ReplayFast.packedGroup 6 0x56c12b425382b6094a127c15b049d09460ad82509de3056c778503d863a40e27eec6391fb92f9e0ac8be69eaf05647ab410f89e2043a09bc4f1026d40d61b6848c9fcb04a424e83f29f770dac22083989f2b0e941f44f6d89da0dac2464f318c06192278dc31d05253c5e1ce807b07d11eee30587ba99cf13547fb4abd8c162af25f4c1091e1d2b6e3df87658f161d923ddc45109aa1eea565c5410af11eee3dd86728eaf1d5c1c24abd89aa3c9227cc4e309f111ae356846a8e97133c7fb446b88d61acc555446b89922a842358a4d15960a8454f8abd01f61d2c56d8ac195763bf23a5c4e30e952af62718abd0e9708bc32b830515820cdc238874b0d2a1d343e64ad7891e2b02569c65d0cb6149a565c4c9154211ac5268a9f045e0cec563c6e70e852b1625584bd0d1d1d663d787588ddf1d3437747c38f8a139c3e186949583132427184f915771e0c373c7b90dce3fda55cc65709ce0c3c3178694956b132432b810b06222ac67f28a4f88e611c478848d38cae0c3c80f482d812e009a22fc45108bd11ae359846a904f34243a147898e820cda36fc7670dbd1bc6269903488d73c5c550810909d22934235882d0de22aec1758f6d15920a7c77f8307045e339a378c2a102121ab456e830b20a633b43a1847f0f7203f4373904888d72a8478b8a4d0de2123c249878911a6293c5608637104e2ae455a864908a6137480380f908d62adc0ba83911e8610ac61b8be9036e328a527c6f1091e293478b8aa109261e242648109158a293c07d86ad15b5293e2748ab1060e3fcc5274ac58de2123c5268f171542124c3c484c9021213a41858ff3149e03ec5638ac3853e4102527ca4d149e4102469c61f0c3a2ae23c4c2a11f2a1e2454e86370d5a2b4c56d84530c3a1374803846b0c922b5c1c88f430856328a3c4c2a11a051bc678b8aa1149a1bc43c488d315362b06175823f1eda055413b48d38c06187c30e8fbb15711e2626484e9054213e43c4822f20791bc6264810909d23cc408484c920aa415c32f8ab105d603ec56386f10d5a2b2a378c4c909d213e43c287af0eb21e243c587a70f061ee43b087810f8a1f0c378822f02120c2c7f2812b025a126c23e847f014e1a642df85c7158a13b478d90590916103c20884a7074a1a3c5618599077e17d4469856908822b0282cc6490ace416278dc41308623c6a82cc4ed0bea166434784a509be1234561836b15820d3c1c2505789d2187c5588f319e623bfa82ac2a11a062a727cac4c9021213a41858ff320a51b0e7ca8276801300243bf86c2a0270c7c809505385420cd22dec1590b7941461858334a09f3c0c54e48d391a60204561504d88d20e6a77dc4e906263bea230c45108c1412e03d811c8dc334243704f178d663c5a3bac78b0ee91b8e3a686e28ecf1f143b350438cbe0bac7f44f6b82b23daa78bc9e31e2e0bac8218a9aa093127c24b811ea0872aac55084c9149a0a8409c84e3149a410c19d87490f161e2427d843711a1401e2299006a08f020420c80daa08708b446847a38f4a1e8a78bc6ad1e2d404e11f8a509ea318fc7a890089e2f2abc5508f1713c53db631b823f0c3e09dc80986489e2f3c5c821865f02260b7416d815b2072091c7b690458c6e0a5a7b6c07300963db47bb851b004d410e78b8139149a2a7418488d1045a395a78bcaab063a293478b829f15393c5e26482ff149a04e409a8f169e373c6c5604f1789ce2a74468862f045a0ce43a087491e2e1f143c58aa70f861e2434c84fb202e16fc2098f1b1545410611783389e2f139c3a087c50f86171c34c4e059c0a070c78b503f8f1240f63c58749067533b62748ceca0773f0c3a14f518cca0c7c0898f5120713f3e1888f1189ce3c4207ec4e71f9d03d607e80f5004d40e62788113026d40de2458292a06b020408e5033874a12fa811c4e3098e193481150318dda1e2c3df4f119e2204aa817c4a909560b6a673cce706712d1e5a383368e6f1ee439b445d88a20d3c22e472b8f8a1caa816c6390c7a149a815c49f1fa140a63a6874aa04f1f243b5c7a50ed540962cd8081077d3c3e27483131e1d408e34a8fdb09f13d467a882dca0430c0419a501f84723c3227ac493086213d280ec23f0529406e22b84bea03315742bc4f558c9a3f42383c1090c9a0c4408f87071ea93c3e3268f0f1df5405e249843309ed405611b82929fe71d043a487c50f161bc43c48ff30255404e2a080f702f11be63a686f8a02318d431885269e1f3c3c7e84ced99da04aa3dbc7b90f6e19d2807c7410e921f143c586f10f1204ac24c84f89f9b0c247e68fd4968f2d1c3e14fe79fce1bc2806c3ff0ba1402e33186610a4d3f7622b86610c011bde37b8fdd066d4026277866506421aaa803c35508d5401621e83a507c9400e0828fc0a003131c27187410f021ed419b84fb0bd219d27ffc53b0b693ff6229846a9ff71e2c3c442a78b0a0a9a7fcc0ed049d3fde085811e9feb0dbc2464ff388e613e27f8c6150c46149a792c4511e493fbe11f82d69fdb19443394feb84723a1a7f4c23f05b53f962738fe49fcf1f143c04f5589ce3d527f2c4f90f021f147aac6f10f863d527e5c4e71f953dd626a8f749fc73bf47f0c3351fbf1e247eec78b0e913f6e3c08fd98f8a1f0a7ebc637047e0a4a7eac4e70c5e0c2434a4fd38f023bf27e8c4e70c5e) (ReplayFast.packedGroup 6 0x94a8b0c5ff04a5234e46987370f8e2ae28afc59b0ca219d28aec3af097d456e11c830d1d0d128625087be8ee31dc423051598cc61aaa8abc6ff0dad455610c8f490445453e8a7915722aa387a8abc1f103fa35628aac1f71ac5453e6df914f1b69454e0f881ff1c7145460fc8e5ea29f07cc6a5514d807a152c0be514ba29627b41888af0a2970c3c18989eea29300fc7c85147892e13e27edc6991fb613da8a2c38f0919450e2ad85590919450689484f6a27f151c10a817ca27b0d3c22f513b9ff613da89cc2db1e7a0b5a89bc00d03d144d61078f6aa26707842934f6f9ede1c72898c10b09aa0482897c43709f5438626490e0a25b0c1c08287b3066944ae1898a9ca2531f0c3c051278dda1ce27dfcd091f7d1e9621680810f49449685e83f6a24715740cc5121849208fc313511f9f8619ca88ec0390139446e03980268ebb1e443ae51198c9a1eea7d0c58b1f41445e01e8541038a05e288ad02b0f01444e1a584bea223014c06e510f898613da886cfe71df9442e3058feca213165403c81e8a087044c8215107821a0c4432b8ab0a20b00e40be51038b0a149a880c23f21ff199416d50b5815242d41fa50fd893a0efa87dc0a9025125762cd895c8e0b1d5438250f98b96172429350f78a8a0d8287ac109025543ce1bb848ca0c7041483150f18ca21dda85dd0bb02511cee157873b0f8143be87090ed9e4e13e2875cffb09f143a6034809ca1cf199435550e586d61022835cd091f8641aa871c49b077d4386084811ea1bf039420450dd8f7e436e7fd84faa1b30e7c3bb50d78c6218021afc03b06bd435625d83e8a1a7130c2478427069e41c2868c0b1004d433e02581988f8b0da43e250cda1461a3a865c65f05d61a3a864cfe709ed431e1248600a18b18bc83650c3818a052a860c5750a4d42fe2a68f90a17b1dac3c350bb88fa0fca85cc30d021a415285bc5c707ee0fd423e90b5893a04a2859c36b089542c62c285b6a15f02041dd50ad89721a3a855c5570ba142a62df8692a14f00ec1b050a5877e126c33750a389720faa1adc62106b63ff2850c63f06461aaa84fc3bf213b1d8c375509b8aee15d41b05063821a418a3e2c0a90f8942663b586f4a0f3193483c509795a612fa84ac60308c1424e32686928777134c6848761023a12741dd5091806e0272847c3a70a4d423631d82410c01422e24d8692a113127c34a502b81823f6477dd02b1df5421e16a84bea10b01cc2de5079862641e47e844058b1a10141d7508386d6102a840c3a907c941fe1b483f2a0fb150c2da507b874e12fa83cc7cb1a6204ba83bc4c909f204243c080c1025141d62bb8fbaa0e7117c796878309f141c622f8f2d0f0613da3abc4cb069e1d5c22f506f87e217b4363c6c70f4d41b63268694a0d7412433950698b3617c27dec5771f7a0e5a833c5670c91345668a825b19f141961d28408a0c7195c1868f10a0c312741f94f2f89ee3cbc230477985fe04da004c0090ef100a6014800f04ed417e29f8360a0bb13547f6505b83120a5a82cc06d0145415e2cd85eca02f01042a6817ca01f0e7c1f84ff384d2071414a47979a121e5a7f2c23f051d3ef624586489f7319241a6856707093ede7fe8faf807e0d827b9c3c5097d3d362bb839a9e6b18dc3244f298c0619ba792c35d1ff93c4e1b583949a67184c69947c589ca3f923dcc4c71f791c1e26a87068f67138c80747b1899e3c923d7c4e31fe51eb62788f348f4b138c794479d89863ee23cbc4d5023d1e4e1888f128f1f138c80b41658a7205923c5c4d510511dfe0ac8fb68efb053c7d7477b835e3d323a6c1511ee504b6274812c8303053c0c044fd89c613f211ec153047906160a781848307053c0c141d982a207620ebc15103ad07760a881dc86a30d0c1a8435386860d4a0b1c14d02c50fce27283f288c7114423144fb89c613ea34ac4e70d2904a62748128825f13a4097469789ce1a5a349c4e70d251a6e273869a87f313941fc43f789ca0fda1f8c4e507e10fd627283f482cf05340b34161829a058239dc74d0e7512863c584a08ddb1e2c37646cd8f5a1b32398c7ad0e611d3e3d9874e8dfb1ecc37e47638f4a1d8a240c7af09011ca63d787288ebf1ee43af47618f721d823bbc7c50eed1cd63e287348e7f1cfc3cb47558e7e1d521d1c77f07451b3e3bf86ce8e671e74399450b8f62142a36ec7b10db9142e3c7850a8ef31e4c28544a18efa12823bbc77909411d7e3bd84a089031ddc24043a38ebe0e8a3aec75d07453f3e32b810d1f9d061e0a7818689eb138c27a5055820a04ae274812a89ef138c27b500789b6401a34cc4e70d313bfe2748efe9ff3056c7fc40a582ae0292389c1510e253ea60ac8fa89eef055c7bb46c182b21b027a4c1591e913cce0ab8f32a0a715847a04f3d82b23cf2791c4ed1e453c560ac8f1482fb05540be417b82aa05ea1b1c34706c5180622b860085b3056416c417782aa05da0bcc15502f105d60aa8174832f055c0cb419982ae06620f2c15903c906560ab81948327055c0c9419182ae06421d7c34b075d0d7e1a3835ea08301ac7764361868e0d82205c4ed08150dde1a4837683db05640f641e782b2079a0f5c15903d507a60ac81e8881b13b4206440989da1022207c4ed081d104627684108d5713bc3554cf9801e33e268ac0291a2909560ad825484af))) (q (q (ReplayFast.packedGroup 6 0x2a1602388ce94ef0c345c3406580ca0762537c4ef09e20ca2021c04311930bcc17791cc855312bc27784eb09462fb435d404380864754663405f818a02fa021c8c918fe300402f804317c1058e1978c9e8087083c02185e30bba335a021c25903de00b40b087030d9e01b4107816306f2010c15480c501c6015c2ee804518350aa627684eb0895010e01684ed09e2026453780570bba010c02282a894df00b427684f1019a01642ee8043055302ec60d416389da13ac54980990899017e4648c7f18020aa40f7821b02c61bec3818f8d1ec61d4c3678a8514de14e401a8be114ee2fbc1bf805f07b22a4a02fc4ed09e231ac2c0871303b2306402f8005119e32246294bef89da13c41a883b115262fbc06280cd01b2306403480bb0086012c4678c5297df015c2f1800518d62a562c081d8952713b4275844894ef13b424384eb072a0f64073844a94df29dc2c08c6682c709640b08a6f02c52a162a2803b01f60d9253bc4ed09e2319c38981d9182e017c00288cf19123142537c5370a7200b465b83df03aa2fba4eec049119d22be27784f1115e0caa4ebca6f13ae0c2c53b418580920612464c2a917e623244ee91d1186129ce8eb8a5493bb0cb41778c2103de13b427584f1184a086c8ea8c3f0b02277405f8c0900ca3dbc06891a5186d27762c081ef09da13c4062808f1ede08d400280650e3e302438580c300963074467c555030922be4578328919b16a429348c9855223245f945538092154c0c248c9841630c2462c4ed09de16442ab85d68e6313bc53143b380e63c52154c2a9040e0814600411d8212132408e42a984de300410882a918fd0ab63c08a6885530aa41568731076522be25884af18a91cc60b482150e6222bc10884b1095e13ac27888c90132052c44c86b502121324466864d220e2ac446282ff05b9232627684eb119e232422584ed09e202fc60c48cf81ce038460d85e918311cc627684ef1526233c073809901c21cc454748af89da13c44ee88af01ce026407089db0e63105460c43b3855a0aa40b484ed09d62a4446580e701320384546841718310ab615491db042205a427684eb07661cc408682ad0622195c09686f90f9a29cc5488a758b8e1a5a539c10d062204b406087810f2611c4538c43709f90ab608684ed09de13ac54c8a93084629c43c080c1025a0ab41348c9694e313bc2758a9914d203ec54a4a69891e443a398c21102d212c425784ef14d21cc453b4a69842208540b484b1095e13ac2518a6914e60b7c11f826b14d61a3c0829079152d29a6108821502d212c42578a6905fe0b7452a4a6989da12c42578a7508fe18bc09780c10f022a145388a6918ab08fc16f4a8588e2108c27e4a7589da2a14538842318aa29d4263864d225213ea62ac4af09462fb630f868e950b12c4257873184d20b7a1d9c4f102d22742154d1db00ca08540f784ed09de0ecc19682a9018a3dbc11a857b0a0e15f42c0871f19ba1c2c7a78c550ac2175a154d1db07660cb4032821502d207bc12c88c3019a2f745f6857d03b21c5439882a8876713ac278814b042208540b4817301ce026424380fb22920e546618be1197632dc1bf83b31509476e1088c60919313b427588cb1192105446351d789de13ac27891d6a3b301947b7cf6f0469475e53189d114be2ad44a051d589da13bc2e951d38ac23dda8e8c2f32399473e0188160a39b13bc27586baa39713b42788ca580e6322602580c2987330e46528c7b036a30b261ccc39191206e46124c39836206fc61c51c9809e012c205500d8b0a158480651c780623bba7b7cf6f03b12ede2158bb69773105c20e8bb8976f10842188bb6a38b16142d951c389ba18747fe509789be425a8e0c493083613da8dfc0eb00e2009a8bec49322f946f624984fca377012c8bf510185d2440285ec4210b8e46e4349847108f613dc85e83f0a3731f243e5876b1ff60fc423784f69fc313247f084f8a36f124c2189140a36b358c6df82031cbd46ce0f381ed00da088a8d8c5750c9137862c58547041216da6d5c2070072028a67dd1b11bc236ac0d58cfaa36346c40cf81b71a0946c668d81a11c1d36863d1878699fb137426f8f9099df33f40da81a9038233ba67ecda10376068c67e4da19b4233c28d7ce371bda07c472e51ad9bda35fc0fe8e5ca3570de41a851a981da095a8ced1a9233a35640fc8d4aa33b07ec8ce51a99b0237bc0fb8e38a34f04c403880b8a34b0f6422551a38032006c81651a18a8e05e2797c48f1e5d467e371878ca33b080c6da519b807205d28cccf270241465e6dc8df903ea37128cac59103cd36860d78da0a32346448ca8e4703e2374a8cac1f503f236ea8c9c01d01fd46467138e1b03fe36c28c7cef5212146368c68d4703e2357a8c6c1f703e636ea8c5cd551c3607f46d841778a8e05da867c03701fd048e2698085024504962b090ce8237046c24c8124a3130fd424a84f6a30f131427b40b5816e02d4013518580da027a8c1c51b0a3e17428c0c50f0ba145fe0cc863d0ac21aaa88ad11509f145f626384f6a2f7126c1f851798a0a06621d6c3ad004d45de21780811ac944fe01c913ea2eb01a405e517389720f8a8b8c445073544368869054a2df0dcc058840aa2db18bc811516b8c161e72382c70506a145a61ff844aa2cf10541cf83f4a2cb197c16d5163822a) (ReplayFast.packedGroup 6 0x4732545c0431ed5275e14989d6950f010c543803d02f12a1e2a5854123c527a6005800d018522be42b88590a4d14a602184ef09e2278c557912b06222f6c54f423b84d20b6a0b1c32d182e27a48ea8cc702c608ec02184ed090e13ac07380e1197630441f788af152214a41ca8a8707be10ac5454a87808608ec0b180e7090e27a465d80e11822475466383ef115e14a41cc8bfd17de2932457cbd317fa2faa294c4ed09d62a442188a8682c722bc566851f13d214a402184b1095e058c0f482de82c727a40b18529065a13bc27891e0915f27a40b1823b065a01b44574acd81e227a40b1852918f608ec1968acd01c23234648c037004d323624384ef09e201440c4832a98f712c42578c7982b6056416f4c7180da44d24f4c9e90a5131662cb85268ef7053c3bd4c558a2e07a2294c32d09de13c41948528988f07c46184c0d8022028a5f7ccc318fe07fc6184beb987200e40bc854b23c529de01c91a08e4b143c0bc45298a520cb45f78cb28d87123c88a4529847609645f5826f04e603ec3618c33159a29dc29480c501c22f9460a802d0e4914a629485390a6e14cc6698cdf00760d92603c06d03c929de53b8c8297fb15045fbc03902f12fce81f8efc959b0cb460b49e793ce2fdc0fc8c0693cf07dc1018c7085532fcc61081fb187908ee196823b0552279c5668c0d182208046238c1a959b279c154832d159a058c5fe8c4718aa0cbc646820304de309262acc7b040232a2623c4ef09d62fea5fec163065a13bc2758c83040233345fdc6870d75058e0b18cb2959b010c25884af09de13c4623826f18a9279e154804317fa2fec600832f180609bc62342a9959a279c11d832d18b20aa460a4c59865a31641548c8298b30cb4154832d0086455c526848904de099c0e38293239a04943438ccf0bba3332566c9e704760cb46088cb3096212bc27784f1159a31561348a6f05be472c887832a959b010c5e98a4d18aa22ba4f3c1630086279c4f4c32d09de13ac17586ba93cf13bc27889e713d20c0c56649e786160c144f34c518aba064a623cc79188e3164612820103e630f46288c2098b3080c0fe81f7191a314462c4c7997f62fcc0ff81f11802301c5fb8c518b160ae40f34c4d9802311e6238c3093af275c6594c4783fa31fa4eec04500aa233e36687148e4b477c0b3423ba3ba0cb4154823a8d870cb453742a989de13ac27891a50d7508ee8ee832d0086096424484ef09e20aa48e781550a8e327c39288cf23aa331c6288c9104d231e436185f7033607147f98c47064e08ec4ee47258e4a233e24488c984ea1922392cc9f23ba0aa42a38155065a010c12c848909de13c48ea8cc718a233245f088c9008a09a43618c97038a3fcc2fb8c4d064e233c11dc2ab0e121c9411d51cf993e029c6008061065a305c062804304b213b42758c3118fe00c40fe81b1149a473c38186d901120ec407481d10aee11228f1c4890c910aa619682a8a3c308fc19551dda3ba300c5fe832f17f547768ee816323c20bac5f551e1865a47328eec32d1966473464180c904b21a1c666820122ae2f948ee91cf005a477e02287030d9e01528eec48905d609bc1338c330526275a8edc05723af1b3c38151d18a2e16da8d2c2eb0651065e2b08196a2af320c65081bd17c9319e1cf864d217929de65081b1186521ce27784f110e6221c188881093af13bc2788c6713ae3024539ca771461275e63384ef09e2283c5b8826586222d72021c4f109de275c17782e90652010c8ab8beb09122f4c53982650525455e27784eb09e225ac58d8b1f13e22ad4581510f89120a5c14a910f115d2cd65a185c7166945262b081929fd3171c4b84bef97d613bc2788b1f17de2f6c61f89f1189f0c244f64c3f86160c4c5794beb89de13c45f58b11061627ba5f5c4ef09e20c0c18289fe93af275c0214a738336320c65081a5037a06fc5398c4e97bb24ac4bc910712d12f6e25884af1fd12f562ae8c3e97a72f545e98c7b036e2f6a5eacc25185a06f45ea4bd3836206cc5ee4a73832615745f549d798fe327c464c1bd17c11cc62ae81948087010c19f89d6808723243988169186223244eb873103de010c196816900f6086462a8259239e1bf438e8a731f4a31fa539cc0d046a034c5e94731919212c42578a7305b608fc3988cb2a0c7031c7b7c04500a91cc6278873113a20c4c5294f5f8c5e418a62ad1cb038d275e7b788c9008601ec4eb8219221e3d7c62a816382c631fa887c4ef09e20b241944f5f9192010c03d89d70432088c52b8f6f108e162c0ad81c703a214ec2ae85270482090c7af81eca0f3414c0e54b9b89262e6a148c291239d3dbe464804300f6275c1118c5104ed3226263910698cf13c46338c6b86160c241828a0c98cf13bc27889ff060e2c0262ac8c91965314e8ab808698a313bc27586810d75305e27584f10295275e4eb88c9096212bc60b88af05b9305e4eb88c9182e09a460cc4b1095e122427784f105b60a541954c17895e09d44eb81e102d205cc0aa84891832180460b8c3f832a307600d85269833122411f8193182f15743244a838c9a2ac20c7c18f0529275e0b489d7119229bc65949e18986441a4ebc4ef09e2275c27784f113c227641888a8293c313bc2788303060a2782604c313061e28725f7c4ef09e22c0c5f6c9f106222c7a549c3290525)) (q (ReplayFast.packedGroup 6 0x49de8148336a4eb08cc19b51f9a3f217d2939c227066d49c603f8120a4df0c0c930526d84520cea935c59d0ce149a61838966a4cf012c05c46f78dee04aa932c59b09aa0204217812123df1bac37787630f8247ba880d10103d20b828b8c35522e1498e24184bea4c3194481d8672a4bf08cc054912aa4bb131c27c46c78be61b1c1fb525b87f612321dcc4d10cea126c1dc5259a062048292bc7a30f79495611988dea4a72504116889ca4a33e14246524f845e0cea84fc081213e1bc2926c30b15dd492e1818307168909961898264a06b190481a52498ace42ca923c63f063e439a922c47f025d490e03d8218875f16541d7524184660cea91fc23f12b148f61b5843f07293de61a48f78a14b1d847e190a4a47714046cf5239869a180c666523786160c1c5c1523584522aaa919c22f14bd48c63a1849f0f6d47861858b40976b0b7c8f082dc8c7b18f43554b95976a2e141858b94976b0c0c1888bb4a41700e4905473b8e763fb2917c4b3082148b60cc83710ac21042663c5230a3e0d2c66350bf838e02940e84c9f8a360d2428f834b193d0a3e14b828f0c76095215ac041217d05460a881530569483e01e920ea35346a413b522b80d202e2914c0ed04a9489e28281928107167c11580831acd489603c81eca4470dbc7a252218312071a1e0c15502b208621dec3bd092a0f02834d0690f790ace11b82b2a43f05a4111505f8722417a90ec54702f5486e2c585b2a43302a41f952178a2214742d950f189d243c28dcd1b90d3148561b78398a427180c7975211882a461a907c54702f9434605690d0a41b077c16e520b8a9605ea904cb4106222c32903c37308214816276836b1e89480e77b8feca1670e5c859839aa4031034208836b089d47fe2a191fda38a45642d951fb89de19947a582dca3f31e8c3a351a5860e0c0c5b34c6b98d64694512503ba0760cda8fbc43f1f8d47d62808eb6a3e70c2c676849f01f947c62808e70a3df19d4871c49721c547b62cd8670a3d7140472d51e98a023b2a8f3c169038d47960f5850f02f9478e1a484550919477e0478095004d465e8cb91df03fe07c471f51df9cf607e471151dd82b6055c14a51cf890a115c12a8294a34b0c0c8d2491f8a7e3e423f6c42f0856105c48f47eb8f8e1cdc157405d8fea1fdc013405b8fda1fac013400180b6000402e50f1821a43c2407c80d101e009a40ec81d103e009a8e5c441210546de1828301132944f6265913ca34b0c041828a1a97ab055c5ea51a1899244528afc4d122bd1d5e24887568f73182c3dc4c09861230225dcc42117713cbe2618f2ea2030c7c880515183e245421d1c34507453dd60848f749d1713bc74547c58a921f128bdc64d1fa936ae0368daaa08701cc0f24165863a410a0a6c14d02c917f62fe851d0a3217442ff86aaa0e3123c2619070a2af09d48a6513b84863f7289ac5c722f61a5a623c64d06162ac239cc2af0e721cdc69887c7188d44ae37b812c875b103c20683730759443e27a843121831e1c834c7a30be9256e11f817102de256a7b7c41b06d20fc277dc4010ba1101625f807508092f6e21683c117b629a2773cabd093e1eea772c11309e2197c26f84be9d47130c24790ee9d1711541a48df18c66123267dc657217933be42383011075222675b832f1d3920be2088448905720ac417859f11111dc6305877099a744ec3df4ccf8c5e46da415c59b0b3a20aa666c4d71ff933262228ad8998f19ac25f4cb39dca39bc2ee8ee6993f173c2084c978b8e216a646ccef19f531ee1a38349072d311e0868c398622305e34a8c1588fe04aa167c2cf097d30466018e2d03fe3872601c1f103f2394a5f5d1b304352f9631f848c97b71d8c3c34ad9868e0d241ca4ad19ac235d40fa8d56959f130c8cc8a68954f11541a48a4d8c6e12324b1c16903a12586267872e92bf3a2c751825b1be1256e147818903160c6479b82da92b30ba40b4827691b310bc83447c588d20d8a33bc56f218114a611585288ce319c424b86768a5316742f8441f982e2a9a148c04309e22fac4f18c11052203145f2804317d61f140848959083e236426484fb0f0203042948c831806032409648d998220a44062804317d613b427584f111b22b624acc04317a62fac46b8a4c91b314a405f80a918291f160218bd317d629343e2895b11af15dc0e847c5852213b45f580431822257c05484eb12c2108c2778963237a1e0406087671fb21f1477d847f12ae1e4c5ed895885232f945f58bd3182214a40b18259190630cc1488c0291ab0424558441f89da13ac46a88d715b2107c56848d7884610cc56748d589da13ac46c88d708362352618c4fb1fce04b25f2c9d7067e2f9260bc0a911a1304619f89d697cb2f4c5f58c11006e14a4021825919062f946198ccd005a058438186cf182e43a460a8c19819a3dba60bc0e70bd2332a608c9d70d6a010c5f585b907b247542948c83199e178c6654beb959a3134036913517dd2b3663f8c4718c12a466288c3886cb00ec2a2836493af31fc4eb8c310086058c55089d7189a07c45f78c7118c12a1e28f81e893af09a454389d695170f447b349d7896212bc24482df14de275a543c27500862a1c3bf8a90950f1224257826904ea1804543817102aa12c427784f105b62a442c58a8b0042149c60c818b06552a4625784a30d1e) (ReplayFast.packedGroup 6 0xa947b493508ecb13540408d950f7e1bb43b290fd0241403e3b38fd9201e11ec349536d8c6e0a4a964c4d525914dae21584faa6d314342ae91878c4e19227d3cfa722bd3bde77b91868e73195c08683110e711fae32b830f04721fac55c4f0d8ca23c329b3c29b066943ae8758336a6cb05a433b81c8a6c741ec293536188764b529afc21f04de08729aec04f03294cbe150924e8e77194411c873aa28f4cbc3c050898e82451c3d78fd908e24222527ca4f18721e029adc30b0d321e229acc0930136009a9abc55d1eed316622a8457096612d462c528fa51e1aaa9aac53f06c501962be80648b6f07bc2db53538a9e12329a8c5f70479475e01791d700ad4d3e0cf8166a69b125425e81369ef33de41ca50bb8ece030408490baa103136c1aa844501f20e540798f79012242022d1c1f90b4542ce859844ea6970db41cb5349875610429a3c017003a02f290ec00d24394d1607581189373130c26284c913714876039921ca6874a5427d534182aa055c0e351d7a3ae053299fc21b0d1e3c6432e81eca67b134c26a8bc2a677132408e92279a121e0c27d4a919522489a618c10918614ce686c919fa33e036a99bcf2719cd4cd62a0817aa667116422980fe9f0f09d47c3477b808a00ac06380568e9f14b43bd83510e9e1c228ddc07303d946d600680bc9a9746d46a5423b84de08ea752d1bb026d256e18b895a9d1b164c0f54df39d1a37cc12d8ea4a6631e0439a9015055d1f0e326830b02121bdc19b847f0f854cbe3b38fd907e94cb66848ce6a657162c2c382dca65316f400a8194a36b4ca48da81fd1b014ca610181ff1ac5352e6f78d4b23694c9e28290f2a613164c0f350d9898a10b427d504789ca131486c46df8dbe411a813c45308ae189a34dc57723ed125631f86aa87eb0fdc1fa847b21150fe621190b50f024c2424a412f825e04b423e847f093a127c1fc90270d354c961c08350849f093c12880170a320662991c0c525be10d45ce532186122d1c8bd503f860e041408486f69f6708cc81f912e8ee3182c3b884711f654c7e2c58fa8a63b132427c4aa389ea2a8a98dc63b05254626185918890c32184983c63723b94b2e3058f2e86630a6c198528f8ae615b48054a4f821a195c52784fca3133f640609306a16b1d9c06090b4a22308b4888446f8dea46243b5846f07ed125627d84fd092a4a3a84cc4c709f5418683087812131469626392ca9e4b18847924c6ba34a31aa863c63b218d44f6248913ca44b1654912495b82aa256a623c4c7188d4c666999006a62f0e9c2cb5203898e480c92e53158c3a401a989c577072d09ae13585fb8bf6189a854c2310ad2037606e8389014e0d9c23d90a908214c4626392cca61f04a40548b36987304347ec80c10cae30e2986c30b0b8e1a62985c5610ba94ba608292e8a4330c1c1858b7ea13302a4211930509fa126424a846f025a426490c528f88e64a3a984c49909f54a3e054928f07e949de93b878ca5f740ac97d5307825a04bc24f8478a60b108c27d90610f014c0e2b68d1986da0e4a68acd151a3144b614d912ca603108427d511fa23e1d0a3e1c7c30e811a660608fd90d2e1a6424f8c14a5ff152c313514786161d043a487b31fb23fec8a38478a5fb19347e6c29b1f99487610f921d0431352e1008d4aa4d7182c93552fb8f0213ea7f3cfe709f54be601e817ca5ef0adc14b52f58a86189a979c6670cd219dc79b86350c91365632686749a7f34fc0698d94a033116422b825286730a7c19c460d8a82071480c450b8a161832978c69908f644d2977c6030f39481e1d29206a58710c496152ed8cee0742975c43d01d14ba63178f109eab131c7aa843725cf436c3e54ff19fe246c2830c767018202a4097812d08fa4182972c4371fbe13f2971caaf02d2298a970c43711d1444e22a91129733131c33a490b9216108c5cc52df886210dc48552dd87d60f9c1d2844ca5b710cc20d890ea5b30ca414b52d7898e20a296ac3a508194b4e2d8868ea5a30f9c1f4846921594b3e263925d259b3bdc33a529f86064a7a931c3a524c61042965c6512593167433a503389da40ca85bc0a9216d42d605490b508fa0fda963c23100a6344a39ec7910e794b161d2843921c9406e2938f37203542ee1cf80a92175462637a80c10ed61e048c450ef899243ba876c4c921da0472961c42117314b061b8848c9343171c4d052bf9dea028a951c5451f2103f607e92a306694af607692bb807a03fa95cc49507e11f1601f87c4a56f08a419b52b5807e0faa959c0c1255b10c495652b18f5e0cda957c43109f94ab63c091bca1d743ac3a4527b89be02642d8927a82eb00f40ba52ab860e0c2c4ca52a9861625e2953c105060e04ba952cefd12e50a660ad815705314a8e3a18d0920914a867f38f02a53f0c1c57851a58616469294ecda10be54a6e3d783348c2f185c8635299834e2a1294bc15b02b20b5a3adc75b0f0d4a563c192939a124382948c5450a863ff2947c76f0df204a2946c5a10246427487145a189aa1684091928ba06219d2944c5170b692eee218842117750b662c582d8a50f166456881fb04023872942c44506aa0f92941c04d09194a0619b8827024149fe11988ec86bf0f4c1af47a9845e2982285c50b0f511c9601c806d040e1c940f4527d821a1ce293dc3a5087a0fa293cc22f1299)))) (q (q (q (ReplayFast.packedGroup 6 0x8cc3ee44758f5e1fa439d884d101613ac55382ab00260094010801b0232016c26a86af0ca219b4275810d0556139422a8cc710de136423a839f10c9202e3d787e90e762134082810d0606497c40590f510334cb4379480b828e1f3a3d7c7af0fd21cec19682ab0a46115401283490ff6202c4358be510b9202e85c8f5f0de6224c68486ad19ce22423f4c7af0fd20c141808e8b279d1fa627887af1d162a9c09e889310d62ae43e69029027249d43ed47e18bba19d239dc7af10361acc3d787e1003600840098025103a206c2758aa7101e0c0439d88190556147c291810b0fd2202c8af93ad0d5e19aa405c7c120520cdc11981470fa11fa6266929e8e770d1c66687e101f6180c08584d50e76202a3d7c84d0fd21ebc1a3888f103e470c40c8efd0f023f6453a86ad104129d61828a74911f21343f487af1f963a2c4474fcb860621342108a4e911f043418184f3065a0aac1a38523004a22548e193d510bb2a9c31b816304aa2a4a3d7c651098e3a2c7e58303021a2ac43d7888f066a11cc082925d10de1e043c18aa70e6a3f0c0b182af1fda097442e4fcb9d1619441a38013004a008400d901f10421e041828fcb1fb2180c55c880f154e128c0b18ffd10161ee440c501f898e470427d881508262b62447c65106063f043fbc0c120011fa674591290ca213c48f187e90f021e0c7ec8d0927a22ae43fb87fe8fd313c48f18aa70ca23bf49eb86e50e6a3f649e883011572223c07d87e9203e21729ebc4f1154e1fa43fbc4c71fed1fa600980250042006c3ff87f700b603ec97e87e8a25313c48948895154e21b455c87cb1ff64f5c9ecc4c909861ff29ebd301109944a642684f123c618a4553834723864f5c43788670cae0c148948efca7af0d1c8e18013004a008400d93d700ba4f4c2648ab90f963fec98053d789863bf43c087831fb2342455c8ff70ffd11d6182939d08ea1d7a9eac893111e44344374a758cae29d29e9c347111e470c44a488d868e22329e7c893279e21ba9e8c6290c6e21bc1828694a75b202c40b881b02c613649d6488d9122470c44647fd868e004c0128021003601748e187fca79f18dc9e751138cbe444a90fc63323064022889c4f10226444a177c2ef243d4f3e27591e2a79b18dc27891e2a797124455e4d75896a12bc2464d579a92355c0fc8d74a79313747fe53c781ce0282567c085159d09ae2a5826aa78b1bc459551b581fe002c8da4d619ac235240f88d568d8b4974238906c829f053c2aa86c4a787171c34945fd8bfa094a891c1c7224607429e0c4df206503f6184862f053603f29dfcfd91a1241247ea4a698842171c5345393814e3c1230cc61927254ef632b927c8a17117c29a850aa7770fec2e953b98cae2d1a69cd03d0226491c3328d38a76f12ec1f14fd38c7609241494f0b9e164362793c08121b23c9c08d4f119e223f4a9dac4f908e63f02978c42527693d467ec87670b8e10949784d399ea2421469c82e0a76b0c2c097500f882e166c3268d950b8e403c3da44a18942457a9d9c7b522bd04be2e383f5015204ba3b2c59b085e1d925a3cb470d2d4c9e1828336a177042485d86f0817f04d405f47279f1e4c9a095c10921c21c9c0954f0b9e4e1bc2706cf0b05c1381e7098da504be381a6d4c4cd276533d667a8e4f1c1a06746ef4cf599ea37040d28da899eb067c0d88e028e57342c67f819d19e90a2639582888a5b00bc29653b3892211829d8c1290f0211cc27b53afa1a20eb29d6c021004a04648894feb86023faa9d5c3d320bd3e7e01d8f9e9f3314fc853473f83de15047cc456b8e7e15aa9d4c01d06794e9e00a809c80b31d543688058a74b0b0407753a38a3a189a9d0c1ef0b714e7e0f780a0867308b419c5199a65a1d0a788c30b0d311bd603f919909f511d623b84751e210fd637c87cd0dea1dac05485c707e94e763e386f30cae11e47e0539b82164cc29ccc04b01794e5e81c814aa28f18fc14b4789861630e43c44a69a28e29a29cac1090dee0cdc23f87410e863f6468490490d294e4e32d908ca117422c7b75391899201fc113919e95b72b6c33a538f84ce0b82843c2d3210d1b86370811aa71b137425f4c478212311a9c5d0310f154e2606090f4a70f1b946848fd90f061a5423884f8a64b1664945519fa33e13ea85dd0bb0dc9433630192d69f0f137c2d890cc9e9f152c7c3477d84d23fe2296c52d26491b7e089866506420b72283cf8d1ec63d3c283877c87e70e7c36f83f28c7b064c8a4863ca70b14ec2d950c1846644bc21b90c0a707136c1aa83e29ed309747b45381a0323bc42ff84bea6ff3a2c443537d9eae162c55981eaa6f7096c74b537982b60564170537788ae095294fc60b0e754a2603a80bca2ef4a7c4f6830113dd2f962778be49b5f07ec6d751538a1a4a22732cb0313e20c345794aab9556107e0a3813d0292278c4aa9377083e1acc55688d112aa2a848a980a709aa140408482330f8645dc9408aaf26c2032c3538e64a2ef25544688aa5014245da20fcaa113c6234420f91538212454a9bbcaa113c60c2c3578aaea2a708cc8955151863a3f5a6dacdb522a6454470f4db59b7e37bc0fa8db4a6eb3c3c59f4dc9a6ea09741308dc8a6eb376412f8e7ca6e7009c18c920c9a070a6c6815371899e047a9b7c4df0b62432a87ec5271e6e185412190d69ed3) (ReplayFast.packedGroup 6 0x201c28d85130a3e215420485cf014e0d1c42c87d10fce12ac26d8851091e3b9c83b8837020a009441d4891868e3b641a58013239621241c08d2e911f01a407183ff2731222e1859088910f45dc732474f805e1d3a442c06924391c161818a4e806b00d438248838056418a43fc4d51b29168e29985a290f711648e743538a720d4a032c1f500c921e61048fa090e716147ff486f89924cf230bc6670c2d21b664f801285b3083416c43af842a29da03cc079075d21ae26d8f2490cf3ddc28b8fa890cb13749684863884a42da42ec4c517b5213627692629057045c8fd4821899a442a40fc493255d185e31d8616903b136c9424265861609921a9c03506a51f7626487dc903710b499c476389a61d8c24e849b25161bc23b1c4d301020efc84f8763093e1ef433a4817821249c240ac2330dee0cdc23992e49023043426392b09017041409547ff8cce431a3fec20303ee3882382c5390e0a05323f8d3a50b191cae0d381a50e551f6e3ed87f11c0a06fc0de8d048fe31f6c67f8dff0382383a3edc7db0fe2069c0d48d1a8fe31f6c68581af1ca11f6e0d281ad0356344a3ecc50f27451eee6b28d4d03fe36220c2ceef0a06061239dc37906ed13de2648c30882b122c1cc43f5891e1eea06dc07f01b502a626e9112804b0c7c332823f0a3e008488040138026201c01283f50152105439d40a98d220fd40128013109a147c010851b003610542e685c7028e02ec3ec80a9084a48ea20ac6b900490fd601284eb154e0fd441d412f884a04ba096c10902590fd601283f510b61f9c28f85230a36144c78186f90f9a45ec35988ae87eb1abc012439f884a0fd2009c013027a2152156c4d1201d009642a801389ee004c156921f10b5004e012801309ee212c4268415098a0e7c3ed87f10c5e171c8dc47f1a79a20ea3edd3cd10760c2409f884689ef00944258e8b109a201c27b8415098a13ec3c08847261a216a27bc85b0a46144c28f851b109a0fe435a88ae884706fc0dc8cf080270094009842309e6052a237c4f30d75108e279844b0036008405d884d0faa147c28d86b50d62173421180a9102e20841fc881e8847108c64b8d9e802713dc00986b50fb5004e42380251d1621343ea842309e60d1c009851f0042146c23791c31372027c9e6844b0b9a1ff427d87810fe221941848f508fe3108c3f887e68ffb004c010809f0846222c3ff87f18102325c6c544f78cda11be2798e8b02761aea1fcc4c518cd009601287d5109a009427984f70fe21ff41fc87ff192e11ba1fcc7fd109a171c1fc47fd89ee201a3f8c6b10295175e31785d689ef0ab4426834b08aa3b9442c8e8b10b6108c27984f709f61e047ec84f123c618a432693c28d87171c31786928baf171c8454025804a0ab61568842804b213427984f7004a1f9c20dd2952601009640d880b1042175c426834706960514408802519922a9c0738099102a128c0b183e308363e6c65d402589e613dc1a38013069600944088cc9154e20542518163083646f41f587830b323f0c07f8d952386207a2ebc81b09e6213400980250042006c27b85d7103a10843ff805b062618bc361864d2282124c3f846c389e613dc36187fc903b175c40d884d103a20ac084886f112a4f4c88683070d6a221a415c4f309ee0d1c42e886d1056171c8e188631e22219a42ed02b0f024c02415c6b510d920762eb81091036216c787883a8baf13cc27b881b1016213400980250042006c410880f0c5e207440885d70b8e424c3e58ffb09ea332440a481d89e613dc1848cc9102a0da420d91c10f021d9c7ec91349037202c40384f309ee1ac44269183248e211c3f3883b1e0610847f347f199921fc2405c51f0a36202c31985d12011202e09f84f30696115477286ba8fdf1e5c3c1446f8992042421180a908de42d49d847df8c0613923edc51f0a46146c28988ae8fa30f8c1f280990b69139626a8ce70dde1f047f644a18ca213941cf84a08f9f11541a48be48f5f0c8c9a645d78d6a207a23acd09023d0ab623a813b0f5e13dc2eb82ad109a202c3e885d710161fbc3d782ad09ee213440d87db0f9e2ad43ef481ba1721be43e68ab9260a224a3e8c81b0fa2208421187e890171ac423a47fb9b9237ca3f7c30d061e208223ac475109a1ebc2eb82ad0fb24dfc441842309ee1fa69738ab88baf0ab43d784750bae218c9e6814a8baf0cfc2eb47d78aee31ea2ebc84d0f5e0aac15685d710d61f5c2118013004a008400d87e88baf21341a380130696147c2918455004a0d24010851b0a26006c5f28aa70c6e4f3414984a30176095435a80430bae02742da83eb089620ac66e8c1b07de335a3f4c7e90276203a3f4d06106221ac443747dda19243d227bc4770ff61354267888c88ef131c9ec42ad8f5e213423a8145068e220c23b8885238621fc26182ad10f2332443d839f19f61ab444342ad91060d1c23b8885238621fc26182ad1fb21f7427b88108fbb4f344318ab926fd0ab6441841b055a21fa27bd10726fd11de441847710f6332443c849308361fbc263933709ed11de44184c705560e7c3f7810b0fba04e490888110f02030487890b908ee218c87a8873154d1f76328888308da411c9d947af88ea1ae4423473b8d5e221a23ac73b08ea1ebc2758aa70d6621b239dc4750f5e1fa439d81050d66043418181470dee)) (q (ReplayFast.packedGroup 6 0x198c25e84b9096a12a4277869d0eda478c70581570a0a153c527852694ef39f41428e0a949f18848d8487f90ae199432586af10fe1ee458648afa23e490243fc665161521ee3328af090b300f499a485790f621fc42c86650cb20cb417b869f0cb227f43328b0f0606042401288570cc2198c32586a11d363af414d8aff0c7e1abc33b8b3f1d724cc42ef84c909f521ee43f86650cb20cb417b89fd0cb22984150887b060622563508e9a912708648a78aac90ff21fc19188918cc219949148a5090ff199432c887f05361984128832d05ee2c3c11c8e7c90ff196457f487b8cb21994587485b8e6a1d0242cc65912ed21560dd8da690a311649bb484b8542392a424c59b20d2457a423c727052d1f5660a906c8f8b177443f47ab826a03940a5477b8ef617742f48cd88ef7336c2f18cd48e9f1214149473394c60c4c4e8472385563d22380c20119811bee2ee8cc48c1f12cc22984a5056a3d941c883e888ab056422b84550b16151c29345538352154a151c2a30e661c322aac5850a861a042da4183834a09f42aa81828a130de42bc400598be001460f850388a6116401e826f01fd0d7e0d2827d14cd061e2298483072e0e641e982b482cf114c22c92ba82c3152c32440898aae0222002c00518b902861c0874e800b001462f408988ae115429d9102800f16142e84005800a315c0d8850902ba114c5eb8007011231b40e880a106f20e041c18c6506be31a2050c02d0a1206c40b087030d9e061c62285e1014a31cc8e98c0a800f00b422981ef03fe31bc1b2800718ca31a429c837f02ce1c0c3a986cf06a202941d88c0b01c20282044cbd7005a06c42848187188a055c22a845902c21c0c3678089014a302c02580691921029602280cd00ad02265eb802d0a1206c40b087030d9e061c622845306f200dc9aa8c6506fe31a40038c6f0bba31cc4478c191815001e10b83d9278d001662b81b10a0614240c38c4508a62fd401881fd02c21bec38187230d9e1f145eb80d3000e0de40028c65007e4d52002c0310a12058438186cf0db21c043d585030a7209cc1338c7518b617dc307834f0112001402a400781a61dec02b8c0b000e09cc1338c7518b64d4413c80a48f8b140c242870984e61922152c73305491a2e24286488a07114c22c851301fe00fc2818c650a122fd40ae84b3094a31bc1f58203076e087455b45038a12114c22c80ff17ae06dc01f8c650a72144c5fa803102ce0d0438186cf0db23e6c4418c0b08a607bc62b80d300aa0004002837f011231a41a785028a1309641308c5f18ea191c63681b90a262fd422c8abf18ca14245eb4513806e4cca284c23d18de191c63683810406144a11ec68b0fa9061e0bf8187047a096412d850910f6317c15b8c5a8a6f0de43e2423d830e08f413e8c5b08ae09e422c8257056e317a11ec23d0df63e340cf8bd7008e0602281c0e511d108f611e8848830f061c11ec5370a5e31d43238c6c830f061c38486fd090a05fc14b85091091061e242817f052e1424631827f033e08f439186fb108e061c2818849a69e00b45eb4847808e2f5a284c25904b6406462d423d98c609fc0cf818318be318c13f819f0a12211c62d823d000e0602423c48502fe0a5c22b845904ce094a421ce5f1ac607ec70f483ba50e2b440f98e2c906f4a1c7294823904607f410081f31b6d208e4118d4f03e2356a411c1f503fe350a3f3c1fd040230ea3ebc26126f51f562a190268b03143428785ce8a3f01a4933401b8036008405c445d89221172201c4ed0906100c25f451b86f243da289c3b7006911de2c0847689ef18dc319832a88ef2a147b881d8859f0b44167428b8d76191c347424f8516093a204c23311d50d2e98884fc869335841a48dbd03e636ca1a4c1fd03ee3872059c11321fd00967458013004a0d241a5851f0a36173c2808408804b004c1a5851f0692146c42a84770faa211c01285cf10da216c20480a701661104403884923124ab2012c6ad08ee009409c8806804b1f54423847710aa004c1a583490fae21242188513109610f4012840b0fce210c053830309ed144e289851f10aa216423b87d5108e1f5c424843122fa1e1c3d187831f861d843c080c100260d2c1a483b122be166c2d98843104620dc20885bf0bda17c44288381107521462cd83b890770d24009834b0822211c3538891065e347241bc013014e0ffc95392471075208e009834706960d242048ee30b7e17b41c08d348faf004c2208ad88fab11dc28d851f00260d2c1a486b10b9e437c436447788ee04ec3ea40db8456036a3eac4770042006c05c86b110d911de3f3851b0a26147c2918855108e1f54424881f0f023f6406084771086004c276834b08aa0d24553883b1e06201c74585cf10b610248bd844f1dca22ba3eac855108e004c27687d510a23bf43c69029154e1f5c41d882315860c24745885a8fab21543ea8847086e0d1c8e1885921321e34814801309da2a9c3eb883b10460a7c920447790aa1f5421b8837112611dc27d4893908e0d1c1a4802100361e34814889301724f3441d8cef072e2b0c2bb882291271e0c7e180130a3e148c28d851310da3c74425915f0d5a22ba41bc8551092207c3c18d091f8620dc42884c31fee1f9a41bc855068e470c42c84c722be3fb442586030fa3136c7fe402580260d2c1a4840b0166) (ReplayFast.packedGroup 6 0x491c18f8a51052e091c2b08c4701fe00fc08f84c91a121e0c98e84fb0926104c7a68b22988f33bc0ca48159632311c58c810909922cf4445830b256e205455488e924f62cc498686e521c136f658c8c47967a311c59d4dbb809a030a6dbcb1915d2340c57d46f5886e1bd26c4cd89021205146d7c8e91b4f1324696c4371a5a13ea6c4c13b13f1359e1768aa89ac31e0c98e4d5d8c0631926adc6330d552eee2df85670c8e15d42bb85f3227643e45dd482d812220b26acd271093e4b226abc3d304450a2614d83011fc24084239847105121d026a9c23324ed353631b865f047e0bac30f829504ee19242ae80f70a823fcc87e81790b4e078434784ab176906ee0dd8d169a8b088c10c929124350a3614687268f6f19347e887b70f8d350e26c90328807013424184bf08064a2269ac03926692b6e8b783a51a1507de56d8e2d1aae07dc6f14d2fa752433a68ec4930fb934066808dea9a37351c6dd82011ba5331e8c6918a86930d2455b825b04ba331a685c00b002a028a16fc65f05bd34160f98e369a0338d40f88e5a99ff392c6b982011d4133ee03681ea899744dc0bc445d89961172630cdd91c5607c47254c0d803e3032608d20913f530067318d8503e638f2421cc7f18c207cc600463b908618ec60881f31b01304671c863b840207d46ac452588a64e32125c5250c76009c1258600980730446014cf1802e33be00580fe9807300c6de415f82be08946de4b6d993e4d121dec429069e0ef2411c82316d9337680b914d2791336e1008e1a99ab097441dce231aba080471f4837907620da669d14d1ff933267478ea904ba3b82657c5851f612db65b68caf040636ba657cd4503f2354a608cc11195d331e6a881f31b7132be6d981f51bc5327e0069192992f01b419e4c2784ba309a63dcc7b1c9932462a5910498f739a412e8e4498eb3a0c12f8eb09807300c70e4c73a06e1042637c0d9019a34fa18dc31b228d31b621b85f498d314647a94c6785ae458416e4c658cbe318e26f92d298bf1efc376811a918f10dc21588c698bb14440bd4c5b886e334a399c73314a5315e1218600988b11142d883e6987716c4618c4df25b9307e7df8ce69837131c8af842b21b9206640c8f0298333da49014c1595fe1ab45804c0ba68e46d21dfc42f0b360efa5fac42b20ad2f6e82486748ef3132493892732722041c053877897af19941704b6d9046370c71081f71acd2da619b87410e921b167ec8ffb0d892d1626a842f0102166c1df86f083cf07a488481e7022e12fa3fec0eb268a0bac07f47bb90461eec3fe8dc095b7355c0fd82031b652b6677a833c9057079c41581e895a316ac1f54ab7956e2b44724825b1b892b46130825d1b752af66af825d1ad12ade72a8dbd04be390253bc10d06064a6a527c4d520d5289e7d78ccc93334dc4795913c81670c84059498f80e602f24c1cb27061627ca33fc0550cfe2a12297c52f03763bba4bec50d23a11846308860092f7137c1f44961963627ec59c8afd12c225d2448c4db206521a626d8f94884f109c2188b20884f109c21688e4903b1324913811a877f127424f8adb077d1fbe08592648e6f042c26a925920b91716874800b22e9153e372847327110fd6983886884a310dc128435b8d62019a1a5c42b1dee457a128c4d50fde13ea033c5c50a9e1cdc03386610cb2199417b881d0d5e0d2c13c825116361a8411c915b0216192c1fa86a11d0e1a7c26a84b916321e5c3c18e7d09f6497413f8413092638241ad8a2708424394515435b82ae12a474584b509de04e428292df06b6402a1a5c6a10d5e207432c85c50a9e1cdc08580670cc622443258b6f07ea2db426a84b90f2e1e0c27d84f5082610dc2158b6911ee0d2c5b5469d8d3a340243fc48f1579215e0c58296903b019c57147f7a52216ca3f0c1550a9a3d9481a85268f231354378859b010247ba39bc0670d62199458145c58d62171238bd1430af11716033896a8aff263c11c89988a9f196403386b116390e8e29f853d1ff90d2e40e9383200e026483e415389921e3a033c6590a9e2bb42a786590cca0cb417b86610c96215c128834b0d3e1a8409c813d12ca2bac5708adf11ba0c0475e8caf1d0e019c3a18855066d019e0a9810b098e138c68487371f861d7c93886f1056219cc33a83450afe019c0ec85f70a621c5438b87910b8a0e8a1a5c6650a9e215c43f832d064a215c332854f0cb20cb417b869f1d7a1abc3fb89eb0cca192c3f08b451692204480085e30bba03041a5847321e91f8626a903f1e061bcc7e187e08fef215c332854f0c9625f44bd8983125a04343fb8efe912b176c2f1903b0ce921fe7b0924b140521ee72e8e5b0bbe398242bc6a11121215611988dc8a9f199433092290cb2199419682f70a9e1a7c35088951d7a3a1c12e8ebf0c8e3ae42f08e568f73339c8938f0c8d3b215470b454f8cca1984914854f0c7e0bfc149454f8d3a1964332832d05ee198412882ff0a9e3fac57d854f0c96215c32c8665065a0bdc330825105fe3fac35787b915f91a7631986590cca0cb417b866104a20bfc2a78feb0cc612a434e8ffd068e20e432487fb0cee1e5234ec6590cca0cb417b88570cc209442a782ff1fd6180c27289668a9f21ec14d86650cc2094432c832d05ee153c0bf8a768a9f21ec14d887f0cb2199419682f70cc2))) (q (q (ReplayFast.packedGroup 6 0x398c01e860b11250cc60e483230d5a0cb40338495260e116c9cb8d390646294412482470c660a5c375905b260e3a2c64f80ff1e1205ac97641c995fa0724356840906760cc20e4c409065a019c319811306421ab480493971d4a1dcc0598bd705fa08143d78b4917023b9c3058491149e2dcc3a1932f14d615dc0e447af86762cfa3b9c4ef2032123420393470bf90cee5758e7d05360cea198c92317262d645c0823302160c0419841cd84c6133c35681cd08121dcc8098b3f1ea627ea3b9c1cd08122bf481f89fa839b073431984ef06460a5c20486e90e531bac85087af096a14147bb46eb864615848e98195026e013c25b8be48dd318cc1918297260e3a2c0c586e92142198c7f8900a8dd34c1c7458aa9064629448098f5b14a23eb41338f8518fa2f920e6cafd0812133c0e683010ce32b1c19b41cd839a2c32230c233045e232a0e6c633065a0c848049397024a10240e6823b11fe29ac3199009024a0c84332811326f23a2c27787db0c8e155c89d84610ae6149c2c8938f0dbd11867c28b73091a014c5ec423b86421994089823b038d073620486ad11d62cfc0e68a5f053e3aa4725874305d234247e18e451555073647583210cca044c11d8461039a12442bb8b2488c31ab459f8633201216fc190866502264de474584cf0e521ba437586ef0ee61e8c3e084610ce2180c555913b0c9246c4174855721f23d0436f47298c660c84332811326f24024745811b00fe2aac17480b30dbe090c2c8936484c7098c3948139091e133c27c87831a123fdc73247298cca04e431984ef065a116c356872910fe4c1c553831f248e294414b824704924da462380ff219e1e7401e803f0c063ef432491b10cee43e42c885850e4e087425b82fd05b921fe24784cf09f21e040608a5302123bfc56f887f15fd294e4f5916b13f91ca697790130272123c26784f90f0e1e8c3c690290f0634243c080c10c66192489d872914a608bc01285670c663aa419b883905fe439c2df85f30862108457a8e6915f1294e4e88f0314a51ca631986490ace404c09c8577227618cc394833705fe439c2df85f3086227cc81f8af48e530094114846305d225640b4815b25da0784921811a88c7413c4f142639dee3c943568ee3027218cc78b8f61063e491c5288237048e16fc08484cf08b60a5c2b08c470336047c37486eb0dde1ca43b987a30f822cfc73e8aeb0ce236a4131846323da00d27b0c32d08b62582792cef71e4a1ab4771cf17167e3b8c5864f5382123b84795ce8716193c968098f1702123b8457e4f17827227ea77bc6ad065a133c22d9233246a2cfc09c89fb02123c5c5868ef712c22bac18f93cb14a203b407f8b2502d6235a78bc8191d0d3bde8098b458e5e2bf2338c59d0ce22d142f74239853608e2771c3031db13b8618381050ded3b668cc833686770cec75fca4f0e8517c692b85f09d7b18cc947864886634dc441383309d7314742e84ea9853e493a747c561052d3a1e1818109023e13943dc86e51a1203043a18fc1066a0cdc080822f1ed139f6575860b167d39a62b990f89ccb43844f74b3184662cf418592f1166204249ad8337225616fc3a180a71a124d849e24e538f0634245858e5182160482726c321272d391626a8d589c83166478b4e3d88061232716c6b7163130e61d58596968b180c83346b792e61ad435b4791a082086235bc6b7027630e459584d3028a23a404090d90f0634243c8810902411e465a28a468d6f1adc09d8c39165605240a28a45179623a421781090f21388e8c2821a8d6f1adc59c4e21814e206a5eac1e117a9387e040881a9c3b021440e47638b3610bc3b14e1b897212ec16d4e0b8c9a382a61cc6b91871383e19f8e569c171354964903124e1382681892c898730ec459c881512e508e6180823910b60cca5b4cc390f0229c423984711f9d205640a8b691acf04e46b34abb957644ba42dc85b055d38162648d529be71324897422780fe089c9404b6993f220545b48b191b8b13246c4cd8921c1370e4748d539aa644ba6d3c4a909720f926c4c6e51a1203043c193b49acf23a4632c10b1b4d2eee55d84fa96d31ac45b4881481bb08c402980dc96d304ec4fc8ab516792c8e3c08fd90cae0c1434a862927352ba60859270902b25cc40a8b0a95530c8c31f905b01ee1eb2427c32314a218fc1ad84950b7e17cc2b38f5b0c9120565958d89102a213c26484f30c6e2aa458c89f9207a454478d8139048e23a435d8233248e16fc0538437225e467c3c3807b0f4617c407f8c0b0b3200fc1ff83e6955318dc26f865f163227e42788113207a04e405388e925c2100c1199391091a359c63e4a5d85da3192427c4c909e62ba45918b1916d219943198dc311d229744fc884f004a4b8408983211d4a40249cb912f0466029c3c393910f462aa45dd8169039929762648afb14ba0a7c7d94b699b8623a459e8b3b04662da2591cae909e6137c32f82eb0c3e275c5918f191632370c4748aa9044e01fc63e8d630296044c1e64b699b8a2da26e4c29b1f652ba66e18ae9163137161848afa95d323a457484c91f660a6c57d4dc3827227e240acd89102a2caa6ded0db0e9105862a08160902b049c40a8dc3260e404c6de8d4d9a9a0bac4eb8aa69b872c646dbcafb19df0414183812a9647187c63248159b6e18dc08484c9102a) (ReplayFast.packedGroup 6 0x304336802502ca0bac196806706564a5c77e878d20521e0c68487811fb2030424784cf0c0a118c0c686739d4627b20c6c61905d644547ea8ac3093e06344e84619865a0c2461f89ec8c0b3bf43c69029256e3a8c627416593fe3c0c60a416382ca089c77e87870f461e3437190290f06342403e861f02c6019c2678025027219cc3b982f31fee20fc4708233086e181457886370c3219242b3872f0be617d458385bf0b8e16647828b09014e480425390ac8ee71dcc21b8779119a2a7a3b9c8d111c20c1495b46739dfa1e0c68484cf06733fdc588416580fa089c30f806702720ce40b28efd0f1a1b8c12c866d099e1d2c9b787651aa6123c77e87831e5a117c1a187811fb2237c3e988e70c5e3f5421586728ecb0cb417f8309272e237c9c98af68e973bf43c69029099e0d1495b8d5311a10d1619682ff06124e5c46f8a9d014e10dc9c8433982ca3bf43c686e320521e0c684861f065a2c0447784370ef22abc9b78b2f1e0a029c9cb82ff067241c48698a63069a3ef4593422780fa019c267832d044e2d043a58329182227ec5868657068a49f431b90148e97133c3a5475da60e35323a5c1ad05d62d04196802510a627ec6a6810906162bf481587410dca2b0c95b8a5f031a2aaa113c07d00ce089c5a0472f8c3e318c2d884b50cba450c293817317d5089e26781390812089c58683050ce1089e09c88eb0812187c267816515fa0c2419b87410e863f646848fd5093e089c3788aab26de2cb2285cab10a163c42373cb73052919ce7ed850b8caa194c2e1850a8c97157c79d46078216195c18287728c0b08cc26783090c0a123c875460585e6187c1198309066e1d043a18fd91a123f5455c849f0c961bc46318b8a8b831d2c478890901fa23d21a2c72f16c61b9c9ce41ad8cbe18c4121861082a3137c802407d835a224c03e927f00ce2c3c5a183050ce60cda03ec1ad10b61ebc3d882330f8601f409e89ee80fb1d94119864d09ce133c228810b060a4ee49309281066e17042e185c70c0a181c03e87410e6a1ddc0a883450eb91ec63d781ad112621fc47046ef8c9a1b9437787c48f5f06b442d806716ca04f43d8827916221ebc4ff47b184662b1a3d7c4cf1d0d0d5e39483e707d20d5c84741ad835a216c449806711da08cc5a1813d10be27f234dc43b074a47240ca83710ac241922a4d09512b1124621d9064835b216c4498067099e260c32681ad04661f0c3d8813d092227ac3058549115e0a844e8449184664c843e1864d099e280430591190f5e22bc23884910f8e0a843498a1113aa171c34d47b184664c843e1864d099e04f44f68fd705fe0cdc5a38743112a1bac4f182e923d51a6e34d8a14835b06b409e88b10f6223720d6c1ad027a08fc4588f750f86180c11782291186256446841ad827a248c3e58d310359260e42d84eb09e6019c2678b5f16ca08cc5328aef0f5e15243a1932f14c5152609e863708b61ebc773874309220cdc4c182ff1f560a4c2808f4d0a924482532c2330c6e08fc7eb829505fe0cdc3a186eb15560ba45328c4798fa2dce246850526b92d96449806711dd2d7e033889310b623bc119813d158f27fc81f8b00955301fc62f92c894cb0cdc3a1816905d23f0c6848a4f2092046c301867500f625642cc82c90441294e1828b0c8a173bf43c18f2d091e142c3ce4923a2f6237a466c3051aa5224e0a3885a90ff19343a583050dca1bbc76c87c59fb21f043e2869690bf0c2c9ca485b80ce209e19686ba8f63182c7ba46e181021b8478247af8c16293a3b9c85b066d04b6053812c8e5316bc466418d82d2479c891818d1e02412c11146eb9a123f0c72246e988763e52339c8270e95198e31f8323052d198617486de8a9f0c8408982e086770f1c1eb84be8663005c879427b8436482c10f42639f8a4972033c6af00cd095e08493710a9e1ec211dc5191d71073611789d080cf098c19680670295072617f8d52835b237c78188b080cf019c13181ad039a072435684370466123c26784f90f0e1e8c3c2863308a2095c4278adf22d62bfa0e6c48f099e13e43c387a30c6640242df81c904660cea0e4c6ad11ba45ac47641ad80ce098c0e4848f099e13e43c18d091f861e34814823b04f610dc3568e8b0f0e1e8c37186331f66354c17f81cd05023fdc0d6428189de1ca20d6c2330c662d9442f8a65035a1aac32584bd0ce604dc30180a71d7a44445af41ad8b7e45242f98567035a192464682711c0107361318067091e133c27c87831a121e3481481c90476354c17f827b04661ab474586e91fee10dc24784cf09f21e0c7e1863316ca217c14086ab0c96198c33081cd0ce50a0624784cf09f21e1c3d186330b7e0cc213dc48f099e13e43c2863308a2095e13c84e309de3ecc6a9827b05060a0413f82ff09020d9c6ba848d08b2115c25b82571d4a312211dc6ad0c6613bc375823b066e0bfc46f86e90e531ca414b46eb84760cdc18088e0847749fc67388e08393123c26784f90f0e1e8c3c690290c66044c33283212012454475285bf0476072419dc437066317cc2b392ef0c9107268a888df03923aa446141c9864219948a88113039108ee1148233045e23448f388c2839b19dc79841c99d4a08ea033c263065a07340a5840903920c8c52886ad06620cb417b8067092a116c5758c9f1eb603b407f90cf1e2a)) (q (ReplayFast.packedGroup 6 0x1ab40b18bcd1722042c7854281810243647858783093a1d8477c41c99b922d3a0c7c0a9031e209c09c81c9077e0a0463280fb099208cc5788437225e1e1c3d1884e850318cc07d835b1d16238446f832314a21254331828103120a644768c1b11cd0efe07d83f301f613241df84c91f660a6c57043f391c20a2446e43bf8602354a0e4c1c9077e18cc07d835b08a613c42468e8b0ed22bf41918a51092a198c0278299167e1fbc596429988a613c4246855f053203ec1f947698c6603ec1ad845309e212347458b6310ea2e4c1918a51092a13542af86630dc2013c5c583f389b60fcc2e8840701f21eb21f9c0ef0b190efe0e48b3f161a0c041198ed8839304e4475418f8152002409c88e9099e205404084c921b21e0c6848e5102420efc5c740a9827200240c783f309e2114c32f811309ba12fc1ce91c3069a1ab43b984c90ed21de43bb84530d5a197c05484dd0ef2044c27881c91aa60bfc9bc8403091a18d431886370d8e2de23bcc11309e2019c481477781023be484e811a8ed31dcc2648777035a1ab43b447778d5a23ba3b9c6ad1681019e31b806680ff020403f8bc514ba2b72330c04d080e263a1f9c009027219841f9474ba2861b1a0e4c32d03924e5a1f9c18f07e6209a363c45310d6136c202cf3726c50fce22984f1065a18cc7269009014e16fc1f98405091a101c7938772880b0fcc2648633201216fc332811306424de41968e4d014e114c2788e8b091a0d9c2038f850abe1cbc202874b046644bc21b87870f4617cc232924887e718cc804832d1c9a029c22984f107e618cc80485bf0cca044c1909379065a3934053845309e23a2c2468367080e3e142af872f16ee45a448d8bc10466109433186c716e6159c82686528edf18d48088f3720f519860048139031e19843b787771e4e134c2e089268eef134c49286e117a11dbe229813909e20cb43198e4d2012029c2df876f091a101c3b980810466206a3b9c4d3085613ec3c087830ece34247e191670a1624823b7c633065a04e472680a72012114c27883f3891a0d9c20388eb09a608cc21786e107e62f1a330c18f065a198435d47699f660a6c5774765893a1e5a375d0330cd23cdc80892c08cc3114c08984f1065a18cc72683210cca402405393790b7e1d94745848d06ce101c2af8f851e821cbc4378661225e10dc3c0876707ee2ca2330cbc1178610941fb87690ede1bac8148ad52482198414d8b528ecb18cc80485bf0642044c3329379065a3934053845309e23a2c2468367080e157c7c2872f10de246c3a5c9190842449427d472f89b64c620c7c18f0d5a2cf20c7c8e9065a063c4378b2b010208cc3708bcf1796388472646e181020efc9324673860a132432b93871fed19c63a093bf0e85195634886ba8ca718dc2298fad108d06b605482eb035918163488826835b1894089845309e2197c0d684dd23863e5c78c45c388a64a447c041ad8cbe044c1758c7909e213740898453238600fc30e81ad219643dc7bd92912022149c2b686488b8310ac27d87831a123f0c285c59b17b5133e0048b3888c71f7c803445f820e047a19cc4452605095e0c48b72844f3dec2da418f8762059640a8b3882c720545e64151a12a09da08ec1e103be149c0138641031d040e5b9829680fb0094013400980fa1acc00440679c7a40f2004c103001201f4033832d023a058c77e816502a20ca45918ea313dd0546004810300ce047403e816302ca4c1c31b8efd0f1a40a43c18f2d1a12123c012866d099e089c997879d0236117c751937120922744301807b069a12747d686490ffe42f44f9856f13ee434c4fa84df02a23c1c96e422780ce04742678835106227ac084924d0a15059624784cf02ca03f4339416593d6445456f416388b60cb44fd896102120c2c42f937104ae102491992350dca180c9868fad16662c9493d8999165904765a08ea313fd040e004807d00ce040c267811d02c6123c77e87830f1a3424796902902ca04e43b98227265e1e747fb845f0236180c52a88e1069a01ec0408fad18762c1a113c855264e2b820b2cefd0f06342426781390b8210dc0b280fd1fee2bc20b2cadf0fd22b820b1c4cf161a0c1409c84090ce104762678b4115822c42081c00900fa019c081811d02c64bbc31b8f1b048e092481e80a7063a0a5c09c9307004a044c22d86490ace15748678c0b01fe3ddc01e803f1f5a46c433b83ab02ca0bb4780822282cb3bf43c686e320521e0c684802509e2133c0b284371e0a43043bc8aa50b3230c20b2c79d1dfa1e3481488dd11a22394114926d21a609844738c23212d058e03e800900ce040c08e848f099e058c0b290eb027249520b2c4cf01fa04e46a988dc82c73bf43c686e302721d2c3b282ed1aba1e7208ec45b15d603f4089865f09e20cb478f8afd02724e5c31b840911d6029c78d86e1048e2cb426f8403091a12cc63e8687219e4ad407f4103899e2bbc5a0848f1dfa1e743c1878d0c06342479690290236117c997807b069a298c09c88ef010201fc5978aaf1f7a30ea004c067044e058c0b2832d06523bf43c18f2d1a121e04060848f099e0ce42318b2313de20f4420879d08be0474084830b15623c448c490f50a6a00cc03086550ca6170c08181010011118e7fb89ef031b44545784165865a058c033807d0eba06b41138efd0f02) (q (ReplayFast.packedGroup 6 0x297478c8faf0ada3c0213ccb3913f22054264829881fb019c0b280090a160a0413c80fd051211e6185812a851313243568cef1696438468487430f064cbc6f984fb103e29b4481842116ea41d45bd40fd8d5a11e41448673140603f450642899416286c1448a2488f311e426989ec8b8310ac70e44d381fa202432f91c3007e0d1c30e84dd039208bc11489d313ca2974176909b0d1e192494885c888f31ab44ff42798d5a11e413c84d315fa340c7af8b4c89a71ab413c92370c3a04249ca8229168a125c26992e9159229745bb44799432282407e8a4a8503142c3568281099220542e09219085613ec3c0878301823f646848f0321ea2dfc82484788b83285c5248309102a132450b8a07085636f49b3450b81f6142c19685c10d5a2054264842b09f61e0c6848ff70eba2c2a2e0c0fb0b8117262d390108b83142c6db89f88a1703ec59c4495a46a217a128c10904a105960338165065a052a1fac8b5118222fc97e88b2877f3d3c5e942799706340c5ad41cd8b2e4c5c2538fb6835b004c2768aa682cb0cb435d806702ca06b41fa81cd092a1f3c98383f3099209e46c48b0e84f34c1c13c83bf099243847438d09160e1e0c840881f160912560e68495099f2bfc6818aec892b0efc24a8d0310722bdc8408af5093b4a5440f449590662b9c56f90811e064acc5724409820a124c21887dc839b0cb40e686ba87f742049028a3f140a276c51d822f265e171c20443ad94724bf450842b1947e284c97e8a04839b0d6c19682b10f9e4c1c1f982f713fa4c1c3e783f30c6613bc2648453075a07345b98297052a0bfc11b833721d61d043a484930e6a3fec78684fb143e10ac8408a20875b4c1c3e783f3075a180c27289ee875b03e407993070f9e0fcc2298be509923eb41df849d0c0a43441fd82ff0d4e43ac1d68493087a28ca1fdc373092a0fec0748e5b105a10c4519449d8c663eb427784530ca61c9c17f8295046e1ee44f742b193fa0cb44f582b105ee0c948bb8e9b053627b2158c9eb06b6142c158849d099e11043238fc6899f170431086130c06073431990e70c8e16fc26785c913e9133e21e880721f220344008813053610c42b48eae893b13241df89f508a6136c21e83a5206645bc07980f9022e117c303880f1a1220043a18ea88563142c0e689eb093a180c26782b105fe172e75f83368563180c31984c921ce191c2df9171056217262cd842b0be247b2267c9eb0a161274309860306b618cc2778453065a133c17f90e70b963d3c2e485d18abe12322e4c5d11e8216143a385c905f9172e26482b1176e43748f645c98132087224ec63309920efc15890070c9218cc26782ff21ce155c24e450b93d619c428586f10b821884309863321ce191c2e485cb1e4230743ad450b93d618cc27784c90aee45c4911875b05fe073c7998399082613ec3c1878d1a123f0c814850b26ce284a3adc35b22fe073a3a3c2d722c60b72378c6330ce2191c22984ef0e4e073a338c9eb0c660efc7d586490ade12749a0835b01f227d4303c45309b610f41d287d1206645bc1a383188c0b08a401289e313ea434404c92ea893b18cc27784530662127487385c185fe133e4f689f326ce3f7c40f449d89921a9c2e88f410a3a094c5eb845f1a121e0c40f89f28563284c51d82b113b510263a387490f463fec2f9881f084228d48408a3a87eb0fd441343f388a62f9431984ef07e50fd659f806702ca06b44fd849d07ea09e426a8f2a87eb06b41fa8409169220645a6449d8c6613bc229849d0f9e2f9498383f2893b2bac204cd0315f90fd65ac8d0317010fce18f924705260a5c7478249009e03e418c83f308ce34ca1f9c633052e114c2778b73236243e432943bf899217021a2d337103d0ac62108dbd1d5106b607d8164825743840958d0908e635820b2c00900ce133c0d688150992059414c8a4682cb059440a84c90c6e0cb421584fb0f061e1c7e187a323da180c32486bb0ace491c2df8bf4853310ac9a14281948a2df46818b56835b2cec585881509924cdc9b5416582ca2cec59c8afb13f210ac950909880cf04f4033410fa68e043a0b1ca4f0e864902054c44306aa401c30986471a321b1a033c139001202a40338163035a0a6433988e123860d3430e845309e20a0431b848d0c920d9c2b38f430ce6132421b912f0f0a2c143ac849307090a06140867315e10a660d684c911d220540408e5321b10a061848e04835b19b4278888d035a2ce458686570216294c07c91c30c3a137422983f515fa18dc2468649071a156c20483a30c0e4ee419b8ad306c208dc2df87410c023c1c39a85270562074c98b41ad91d608cc0e4418f89aa3f22033c0a9027200240b1865f031e06b422984dd0c3a470c1a6806715fa132446f82811aa62bdc52e834480cf044c2788066835b23a459c8f271029063e0c781ad01fa21540e4c3090ce20cda0c7c8e91672205486c87810f063f646848fd5093e1bc20b1c605015304e427880090152063c0b186ad0ee6072426491c3069a0a641408abb23860d3430e845316ce2e3431b9315091a19245c483670ace124c21981530eb60e1214cc1c90992470c30e84531212240c7fb86371a1212343248783071a207c48b41c981f613248e1834d05320a040e48ff7051234245aa8783262a1e3c5a8429992120a24479416391d2) (ReplayFast.packedGroup 6 0x15a3d7c7af19ca032467547af819a034c69e47ad81a636020dfc1bf1a4e06f474f41bf838206fc68b479783fe3b3a1b0c37906c11e4e1bc837f1f323b123c7c0d9019a366205cc0c501711de62a290a68e9b1d34369477780c2031c04347738aba2b2a3a6cf630e991dae31791f28ed30ffc7a0446188c208cc1188a7e88c311844884765934226a2184c765236e267c18489868ecb265c4d4830f13111d764b589690602259a3adc969060a25e23a5c96b046622723a3cfe912f11d162c991ba8df32ee45de842917811bc62c59225156607b2377c4d11b2902a631480a8883f1bbc20f859f13791bbe2ce895c8d1b4894346467183de3c643478e8d1b69194e2338f7a82cb0d040b285c903de1acc17e412d825a051432945f197a62dca12bc59d0f6d04b609686b50ca504b609688eb025a2cfc0b2865304ae04b433885f08dd7353c12f8d6e8dd303b486746718212382a2e0c59d0b3e2e9212bcb410d72153a0d6c6b915d505965558653025a17040b28b410d6a2cfc3838b0c82cb194c09685c10dd22d0435a814505ca2bac18b936d049218dc14b9297021223ac59f9265073e2cb4599807f0ce21ada03fc4ed0c6e114c0d680f900fe095c0b246e98ca604b42e08b410d6a04249ba8afc8d8f0c640138f3724191a5e08485cb20561b9482446538b9204b6359812c8b970c4c974447580122c5a0c7c06b268904b62e086b90c0a194c2a78617025a04240048671163104b609681470012238c31b84d50212063c23a92050b96180c3c587bf0dda047a2e5c4d7144e0e8c324447589aa00243708ba0831f04241cf412d825a00243838b02825b13ac5539307031e0bfc26a81090012172c23a85bf0c821bcc09693608ce70aec16082928ca7153c0048653163919c6305938b26e10e7e1cf85c721f6218c23f876b0f92424a329c10900123c3c57946418b8e2c5a23ccf3708f1185e0048b1c880310042464389819a0e22308c8d311ed181e50788d3146118160048ae28b9718dc32684d509d6114c0c782ff0d2e1f1c6848fc31052180c3ff845f0e9619220c7c6371e8e114c2758293052e0924282804f031d17062e585c10be304ec4fd45cb8b8217260048b1a8b831ae4004813d13e1153e0048b1e8a5f00244f8450b9c9607f46ec44d38c82215a267c23f0a91125668680c71b2511f632692c883bb3e740ee4479a2660b72235c3031021106620c90ba87f7188c8d843f589be2b421d6c09918890e1e07090e8870b19942a742e38416325a166c02d0a5d0ac63338c56853318c430842898d6e268a13cc03b2755095628c936883b74d0497641c985c6256a0cfc51303b5062626a88168237163477d40a9814e1e4a03fc4ed0c824b02033d23923d9002603f80670012046c0548189033e18743018f75028e49fc42f419f8c3a1abc5a186af0c0602a426a819f028e07249378b10833f135427586af0c26180c31b8f470212135c22982551e9e1b9c5b9829705fe0b3416582b7028e07242018e0123d6392c6c98dbf2502032c0cf88c284ab051c0e485cb028e13542758aa7260e18dc17f829720b623bc0c586e1031e2cba0e4c23311dd063e27582788313046c31b800900fe3d1c07d84d708a613ac033832d199a1abc32480f901e60e8c1c6914306c215e40a3818f152609542ff832918d2416c3299361234e350a0b1c189052902a60b181c90c06188426a84eb154e4c1c31b84d708a6293c272874305121e2c4f787bf0dda047c0a38107116208cc370833713ea0bfc37580a9108d0a2635789fe84f31b1c07c8318839319b431b84eb01f6135c229832d199a1abc32480f90746450c7a18a270af2051c4ff89f3116210d40c782f7065227bc18291f4831f2a9c98386370ffe1b1c18c905b03120b2c14a41239e6e3834293411b80fe0024033811b0246063a0b2c3190d8d048e0b286af024505960b2818f8d6603ec26741659e061be43e680fb22f6340c3578aee823727b408d81638d6627f208dc6af01f619b408d8603031e282c14d8163028e0fd208dc4d50cda135c666834d028e0fd411986e103920ac4505835505360eb492087410e861d143b38d091f861d6408d90490eca01ec33a859902ca1ba45214165886a0da483f83f1018e17641c341238212135408f8b0106161bbc3e14009801201fc03389f90d5e2cc40a388e881fb3aac6ed825f1cfd01fe0b280670012142c07e82790d5a01fc091861d0c6e1924264828921c204ac684830b0e861e0c99784fb103e10ac14c8a8f262a2a2214cc577164d0a266e2828908f22d3a144c4c905020a24185888b256e2a6a144c4c921c234243c184fb103e10ac5a8931516a9048e35689ff0ce627bc19686ad09ba187431b864907461324229828119ba048c23585c1051215e48a18bd313a10a262b393070c6e0cb41fd814a82470a0430b865f09ba187431b86490746159c98391c3007e0d1c84d85770ade19dc78389e313e63c6411484930862207c875878705fe1e8c14985f3057e16fc0e6407f84f227ec03f877313f60cb43568b950c6e2a4c11b93bd161901fe3568281092a0a0432f861d0c6e19242b393070212470c01f834d15ba08a48f092b70dee1d0c3a2847308fa34243ac812302362f1403f9315124a2efc3038385083a2f22140c4dd0c3a18dc32483a3260e470c1a3861705da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c2bb866501e2191c89d867701ee202443985970b3209cc20993af2585165e4048597262e0eac5db85c104e521ce507812b131120264d3812b0dc109ce26390990f021e0c0608d091f8619d424f904920aa24c2137c6330e1209bc09282f90c66439c323913b0cee16442c783fb21f221cc2778aa10aee208c0e3912301ce342c04b80fb26aa1c9c25283e2824b226c15588e9064a0492133c0670295049631983fb0556066c47484ef05f207bc0b481d1038e4d0446b856f1d16402c13982670d563f7409290f925da1c9c7a088870af62f8c0028c811012304a191c3230c7e04ba474c0670c6623a44788b8505d223ce190900920724214133838491e323a409c88f090e3056c0ac887091e325ac58e8b0311c60ba443a8aa090e30e1443848e980ce2c6c58e80fb11d2307c4b548e980ce2ebc6b3828891cf130c2ce92cd1df9098e263826291cb114c5b940858b3a0214215928c91a34cdc92e43b98b360ee244fc759113d23360128676916f185484648af804a402a44fcfb90fa11f2e03387ca91370ba4581489580122732449c433085a2e5a446c42112e1172603385c8910343847df86b690eb135443a487f898e316c8d244a189a2128243acdf30f0634247e18d58877b02042cd83bc90df002458a47c18c6e0a523bac10d132d1d0e00482348def27140048baa8dc328bc004893c84cb31ac1324529974e2ae45b544ff888e0f9a274c00912d11336004896488bb13cc357812c857b28b40048938855b241400488a2824322dc004889680cf051c09e86b900ce25ac27486b9055a133435c880f0d7213fc28080670d5e03ec26a86e1057a0ba422e8a3117622e9c5c38451024214a45b8445d85d203ec29486f7143a28b45148a0f08a2117237bc1091e1e1bda15ecaa1057a2c7a37bc70716b919ce6428bd901aa2fe230cc641163d182e25b928284cb09945398b7089230c444f8426584ca1242274c4f30d5e0592273c2eb1605133635986b900ce2c72090c10909d2135432890b90de634247e1875f0242390433a44919812283a22ec64d09ce13540858ab90f8e34247e1875f226239046ca443b97d223da15ec64d15510ab6033896a852700241148954825f099c1494067828e019a03fc59d04524adc21d86f680cf1abc42d886f055a019c09e807f001204bc11988a125fa227a097c6190c9a00249908743168e0cdc49785bf0e824d840608fd9014e4914836407f827a21bc1568067260e18dc196866d05ee00243a5892b12ca227415e830b025e133415b824912e225cc03f8296855b1abc156885a8877126491842ad90de019c09e860b05d212443398009264224bc4ab82ad08ba0c2c9ad859d08760e946ca85bf081a1264053912a89230ba42488673801208a4119889a892308fc15ec63709b20024275889d12560c2c9ad812f0b7e25c49b6849126c219cc15e84028c1721bc09e860b00121dd411988a311423d7c44b477580124c844978789130d1d0e326800926422d1c2e3898c8c171abc30546ef8012494a305c13d065a14a6194826726d90ab632680091142255c2ce85291319019e0a386af10de0024033813d055a24fc4df88ad09a2166c21782330c1626549558ee124620cda305c63704e6099c1498f3505fe159c8fc8336855b002444e800904660ab422e86ef2642262a22ec0090f6a1f047ec902922f621d449742ad801225bc119859b0dde10bc3de87a30bea159c1398f3480cf1abc437813d0012019c3a1859b11021efc3de87c10eea1e8c814887f127e24b444b8939055a08cc217860b126e17d422e856723ee24ca440c0090dde47b44c2860b13951d0e00489bf126a2604595830b0999019e00488691256019c3a1887f80120cb443f874b066d21fe00492a880cf00247e180670dde10bc45640678b363f0c03383b98ec23f0c1dc487586160cda377c59b0ddd14a62e384250a521e7c3d087671fb23f0c3498d9508f64ae23b8c59b1f861bba266c4cd0ee121be359885290d300244b747718c9a1dc242fc0091255216e004897890af034406b8ce090ab035469d4853801225da427c30b125521060048966907f00244a0483d801225b240bc8171a8203546cf48298706476c1664817819e031c6c541af835e20f23fcc8290ff11aa627786a9102d20f67648d2507023b0241ccad30c023c0237ccbb70df120d60f98d7c90530024440477f8b1620a43bf483180122ea2416cc2f18fa07f45ff48298cbe079a413c1c50f87209c62841bf837e397472581c31a191e3e3c787c31a19209e398804f1499207e2b093288f5f002c9d341e983de07a224ac7af0929206e6ce81f51b21206603682072239205e25f82cf00ee3c523e1c7c31cb5204e1bc844e9023155c3b4480f91c62036004889c901303348ec4807820a347204ec1ef0139200625593b68fdf12a485147e9895643523eec3cb1ef91f4e58d87cb801225d23e4d1ab08991a762ab85d30b9e16042c790831f1506ee1d291c8835f06bc76183831a4506be1be837f1a4d068e0d18ded19ee070c6ec41a3834606dc0dc8d26834706ec74f419383461a720c8c1910326005462a41a38f92068c0d78cf68f9337b469381a11c2d1f162c890aa892b12546b147c3819e364a3dbcf6710d23d923c7c78f1a4a0344675408d807201041f5408b8116000c04647b18056) (ReplayFast.packedGroup 6 0x11fc83b454fa18a27b2267c6b7002627bc60f89fc84db1ac457740b38d6e3a8c35a86b7016609cc009916b13d5072611f8151062e17bc26781c900422a1a059c6b70166051435888ef04da123c23591a111bd11be3588b0088d70c5c7eb442d82b605540a843f791a622d21ddc013140645ac5114323802627aa139c01313f902ce35880b284db004c458425584aa0652059c0b3023f051447040db802627ba059c6b501661adc77e87831a12339c5a140b380262ad4026c1451161004e3f081131136031408f813b09e213cc004804d00263a2c35686331c9a21c48048f45014e16fc1b38f85080e157c3978009086e37cc3c0876707ee2eac3b18ba0809b226c3f08013018a04ec2798e4d023e0024438804d02761ab4404404d8c664024745807f01e202cc36f82731e82155c13686488027153c026889b11ca004c86c842d01020eec3c1401380260134472813b00124c5458a404d91363c9c026813b10dd013644d80130fc20ec440a88e5009a3c74247843701b5013609d8009162e0ec440a889b018a1f8434884c9009a2bcc317888a809b04ec004903d014e11aa009c6910fc2226c009804d0646002409d8893099213ec3c1813b00122c542378081077718741dd432388a61a441d28ee508dd0136026813b00122c4c09d80091632434c58a427381ee02d2026c0090276226c00987e111ca137c32f8113009a0ec440a84c904e6036c426903d207216fc17f8fdb0c5e2bca06dc4c909f21e34371813b014e036c9098a5c81b7002406d8aa0809b13cc99140138fc2226c09d80c500121f3c472865f099213ec3c0876702261a4427884f3089a0c8c292839d002621f443b86191edd004e3f0811311ca197c278852509ba132427d878300261a4409d80090ba619048e1834d007e03cc8578d37162a0ea443583cb004e139c40b804d1e890c8e279889b018a113409d80090f9e1f8434884f10ba6190466c83230c6e0c7442343238276002413987e109920c8c0538af3207218bc17f88908647002419148e58d2211ba1ddd3c9069a0eea44dc13b001204e44714891a58619047ed488b891e13cc53485c70842029c7ed82ff272d153e09d854e9013002458c8ae322d62c723f0c0090276047c58147cfa5b6242a236c42b084221f48408ba0823f04e408584c9023e18cc3f086ad1a5a11b2294c7831be511b609d810b0012244c56b8daf08c64814486846d121d047e09c810b02761324004846f10121f3c44593150a52047a404c46f021613c431b87e110121fc6229861d23863d0c32446118c222452294c6e51a123f643c187f121b214a2445c10b101121ce0ad815504ed217e71182229013132408f8fbf1b5d1fc648a8ab911ed1f8609d87cf8992002496f8bba88df04ec23747b389ea10c42b4929c8ef317647394777804a46fa3bac1df18cd17f62298890821f043c2fe44a191ca0a5a236c4a108da0d2a07ac02501e90906120931a8edf16442c2821a87e71f3c1f9475b80fe1fc2395c07f23511c2603391e8805301fc014419f80fe067a0b2c07f02c91b1601587768cd32b6c3d7465b81f633722f7c07f1fdd09de03f827685f701fc17d42fd80fe0bf217ac07f05e90bde03f82f68b2f0f7c3bc42998cb60a6211ec07f0479144e03f8512852301fc148452380fe275a08ec1590239139e242876e868f0d1c3f041cd8a1e073224fc07f17690fce98383f282a301fc0a8449188b20cc2201c6691c19095631a82548497148c12542f3890e100a178c06723d50bae0bf872a857b0ac433b864885271ca4111407f80ce0a4c03f82f10fa50a4e03f80fb057a0bcc17580090526124419b42eb857a01fc356800905d61d6a138c30b04e112463a48ffb25490af603f82bd05e225aa15ec49f00fe0bc41798aa10922042c07d84e7057a2ad43568ba70b2e2ec215eca29057a165e2158ace89cf03ec1d88ad71029124603f82eb05e21244581449f80fe0bc427344918272042c03f80fb09920bc41798aa11b5e3bf43c18d0915d201fc17888e288d72c7c191cb1914d22c5a137c30b04dd0c065b7800913210be649f800914610ba63da86c50f7d0abe182849084e30cdc137c741111603047ec8499092e305a097c61712ed049603383410d7501fe1a0807e8203307c35b407f80fe021603386ba80ff01fc3e5808480ff04940428009065a040417c901300fe24f4556899304520c1c08283370f66123c07d89c880ff404c004885f24d2131c004829321d611cc03f895482030214004812512ee0ba4004885f12d2131c53b846b021a0c0c3289001045e030439a8fc120060abc2398101183104963198085065a049447982f8824b0ba41918085001203ec09c8125133a22ac4c989c90602130c6a94125898e0ba407d8009065a1d7409c874b21d6123c6e140858d62019c58d8b1d010a23a407d863f202604bc17f8597025625aa042c06716362c743198709024a159c474863304e20ba44f88aa104de439c2df80fb12d604242ce8085102a3bf43c387a30bde089452b426f85d22a8417f80fb04de2624144849f11cd09be084826e8b2f28744988c1f1459127e24f910c84e7123c5cd427191d2221c4f8826f02561dd2137c0fb025621cc8868288824b019c58d9341004a23a4033814b0c660494324827103a1049609282f904de0ae417f8aa111d2)) (q (ReplayFast.packedGroup 6 0x1e0c30186091a124bcc22f8081206627da159c463116109b600988ef04da27fa085c651021605a403f82ef043601ec0e987372262180c37282770e6a0aca1dfc7b909ca08dc301827687470dc4791431b81da09da0a4c6b1029204ec44e8975125625e45b4896882931ac40a48015027625d417283170c6e416c00d84d326da091c1888fd712ca0c6c1a5c64703a10c6e18b936d048e134c31b905b05ca4a5c8d88f3722d60c5407c86b686234a5c0b6816b0d8d052609d892b0d6225e423f889c802b005453086b902760c440a4801506360c5c213431b94be0c6c4e84149802a29840a48311027600544e884d5002a049c08486b1069a1ccc5418a628623250400ac3410d7204ec188801506961ac41df8c110746383a1dfc3171fae04b21a5c01506222cfc3588480802b0c4406d80b3002a0c5c1a583bf06710d5e1898b42803b43d406087811be5005618880db01660cfc07d8453002a00745e98357152232344358647200e1c5a1d0c4e30cc50c3e5a0830f15f90c4635c84f90a520e8409d889d12560c442a78976862318dc188833f0a920a5a188c31112d1153e18b89750c6e0a5c21b90990f0203043b3886312e213b46234549990632045b945298d6225e227cc6b902761ac44bc889d125611fc4bb44e3a48e474c81e44cf9146225c45588a9191222b2251c4c717b9128606d8b3e89032bf44fd81091e1e2d0223fc9751eaa259a237c66506320b72231c31311bd1146358842d81b604b2213c0db14bd1046009812c87f30c44187892e877b12ec25583e5042a0f8a1ddc42b137d0e8e11888ea874308c444e438987a2355a00ec117003a1dd21a6ca9913be29ac4a78be9152d0086021812c801b008400640159e9e0d32006c015001a007418a435786ae0e221cec421086e229a1c4ceed1a890d5e26d902f01f23bc490b885e869b1e547fe902f01f23174778431b81b602cc084831a8037006c436431b828a0b94229831b067218dc1a584ed052e3d3c2f888c314c60e7c52d431b89de18fc5b9831a86973f4c19c8637094612bc2588649052e0b741d18bd4868b17942f48e5c867318dc2504323a0aa2c0218ad29726e50a4e88485bd0821090e322855d0332013c7a2411f87c631c41f240db8d62036a06ec42b17ea368484c40db823e2c3c08f80dd01b6004c4f7829317d20a0c5b040db81ba047c06d824305272e34143c42b252a4262121c63701ba2c1c1438145084e090a143c0b308a605147b683f91e4e241a141c42b048742643b88782823f090c55a811f1685090e139811f81ba047c121810b1e162ad4597424381ba047c55a8c1b028a247208fc0dd023e042c785801313e9047e06e82430506047c00989ff0026234c2a78fa71425047e31b8013023e124c1a589f4823f004c08f80b308a6004c4f981451eda22ec1fc88bc8507004c0a288b2848703ec05940dd84860374136d2951be5090e00989ef002627f406e932d0a51037635880dc8203080472d40dd81ba2c4406e81010166118c0a28345122d047e0a288c081bb037455a811e84830d548038339088a184c1ab4189828a236a080c145124d0376009804c81671ad4021c6b71d461adc021916b04e502067ec86c301b9010e44083230d621adc24780810086004c26489fd15fe44545a1404388d6010a040c6b10102010c08084c90d6e123c05984f908d61e04060810903122c04082907721f6029c59b8f1d04822cba0c4c0b302121adc24784c909f21e040608243086e1e0c6848189155e1e143b0807f08a2004c2718b01020a443483b8b27077a2cbc13685bf05061ccc97181d10ade32bc2ea821a850708c43d9426d874a029c3ac9207082248b41b38481050e0a0c6ff8e110bc20e22121cb01020a4c3a080c04301021adc05981090c9a132424784f90f0611ac88a824108a2138c3af839d0f0203043b388631fb21f546848189153a2be40808af515ee4b1478e85bf014e11fc3494241891e1e92080c025016610dc32684c90d6e123c27c87831e5a10b43c686e30f0a1d643b087811fb201fc00983bd04822bdc399854902d2090c4b186470c8a19dc3b781008103020402140dd9fb2171c7a890bd0d260e8418a862d0c561cf2040c0130d6e02cc23580dd13e6123c26484f90f063f0c3b087811fb2004c4f689ff0c9a18bc21b86c30d2627dc2df826d06d64b1420889f5014e02042cd885d1c3e19bc1a682310c063ef44e840dd816610cc26480130d6e123c27c87831e5a11ac3c686e30f0a1d647e187610f023f643b389ed13fe11f42eb89e313ee0374136c01309920e741d2902513e903764f690c505fe01fc326862f0d2616fc012842d018a09044e8854902d2090c4b1856f0aea19dc06e847903c21e42120c0532151037601285670c8e191408080dd13a1040615e83fb0b52078497993168087010c576810100862b82080c101156a010c136410180861adc24788d10775010e0218b0f00860404267418d9aea1aaa080cab50d622d0a021c4cf0086132435b848f02021ac40c68b1082031adc24784c909f21e040608ab5217211ba021c6b701661ac4080864100862a9c31b81090992123c27c87831e5a10b403f87811fb2030458887d505fe4db412082971eb609a487687a51e6a01ec583855d0525190624784c909f21e0c6848189153d153e8a5854e88ff) (ReplayFast.packedGroup 6 0x94229834105fa0bdc03f815b00ce192430984670d76085c1ad872904860aec25f83a908a601fc07c80f3004d090e03f835b08a61744355421789de47fc15d85c283af066c1314027804a056c01383750919060e01281830aae16140eb807f02b614ec634852683af00940c1855700fe056c29d85850a4e47141a082f71e6e475404482fd0426191c3ff8fdd05823e5c3e88cf103ad07760ee8947053a26220eec2a10536250a0ebd1d51f2e155c29d823b224640cc2bc83d51e25060e323818306820bdc03386bb0cce18e47ee82b70d55060e012834105fa084c03f815b00ce16e477881830e52191c2f786bb09de450a0d2c009102a3a8c4ec41838a760d0403381830d7618cc8fe41838a7616cc2bd807f0b723bc41a082f705560bf4109820d042e07bc03382bb024a13bc2e58ab70bde3dec270846505d2060c2a4825b04c206c47148e91029a018c0ee4183830637546d881d70e2a1c2c1218da3034a2a14679418384ba35446dc8dfb00c62a5438a870b0486060c6d642e985d236cc6f38d491bba371c6f280630bee0d0c29a8a950e32053c1218da485d32adc2a782e904be14547428e8100c62a5438a86ff048605340ce8e0685d338bc7598ead00c62a5438a86ff04860ba40a645ef8bae30ac655825f1925175e2eb8c271881175e12d82611931172e03f823d0ca64bd22dcc34105ee019c92386ba8a9f15246bb825f1ad5152612d82611ae114a628a8e2f04b638a228ac26104be389227cc83709ca07d40fd8abc89cb336c6aa44e3906e138c12e8e7b1b1a07cc71f44e39c8e35bc0f98e2689a7308461e84cf83ea3092251cc35186e12fa250c015180d120661187e717e1080e0fe82031cf6097c723447f88fe1bac12f81ff1abd11fe6c681ff1ad111ee6e78df704ba377a1a4c0150d6a16e202dc349198d008e3f680230842109448d40238fda246421b8bc08023008c008801f00324c1c02d415b82b611e600487e482b7056c42243c182b205541e0914f07d9086e10d8db507d9056e1a0815b002a0fb4290815902aa14542da8db482b720cc00a83ed02b205546da815502b61a043fd446d94ba0fb2235c50d2301118e254917288bf00940ac911a88a318144b244339eb648a42ff868e843f18ec10f83ec885b26e427d4427841e4162204c0e100d24242110c221233a0fb2185c9ef16220c2c581426f84de41421fcc6571f990fb655589550026278c4aa80091542010c54e89550212002455086b5155a1ac47878aae82a305440e443bf8b3e0d5a191c32306ae105c41889c286af2e8c00489ba86471084236842b062f00244db4315884210ac5944311904a00243f1430f82b244ca186c01312c90bbe4ec800912510aa641f8a5684e709cc7378e750bb639da139c2730bca177c73c42738ef239c20e4ccb30bc617a477541518bc217ac774404d93ce0aa2021c1450d6a01340218976809b1ad400a8043155a09cc08484c90dea23b2021c66d009a0c34187813f0d6219b40a8804d0086128a0a8c317009a1adc24784c7002a3bf43c18f2d05de08fc2f78fe503920fb40a8430f827619b40268043002a0c3c4aa430d80860c32187c6b1009a1adc77e87870f461e0c7e182ef091e19b402184c709e611ac267859d045621fc636899f0ace19347948f3485df013435b866d00863bf43c18fc324d62592141d1ad180e46ba0c4d01719a5013609d86b105de013400a830f0622180c141929503110a0e263828321c22a9468490070f062a8a188c30f002a0c44557430f898e21d42ce830f1b2a0514477404d8d620bbc00a89e310ea01320c4c0151be60622188d2d7061f1efc37690e085df0c342ce863708a625e42638d950f7e3fec27a896d028a3db4177430d802a2552177c39d21310ba67098e55034e347a172c68104ed0ace08b81df05bd090604c84db048109b61fc8995061a24fa00ac1450029098e5488c8c84a318943e8424781da0a520a9c4b5095e450c56940158d6a0052010c2b311dd0076450801311fd006e24b85ca802b1ae400a80210499005600a801d062e0b94010813b0d62006c0a98b3f0042091a126c4a112ed0076358802102762cfc4bb8aff11da27f408283570039091e0598976829314642b78635230d047e34681ec80431ae4010410b9c36047c16b40819e6e0c6401382db049a11e2010c14900420054358842d01b613540858b0c804302042358081002a052418b86b105ca04ec00d802102a7134c31b905b26da091c18881d126da091c94b85751e6e03e418a410b8ca2042c9928ce6810300540a4808101b6054c3588169161a0c3c1df415382921144040c13b01021ac424081488103052405980fb0292005412880130d62006c0a9815504c609b405984d5065a193446a808084db004c6f98781018227fc084832284c7004c05984d511de1934174878b11aa3654301826d0b36401c45d415381661ac446b801309aa098c32682e911aa09b44f98f270926054c21992d7204645b43c286030c5211ec44f8a1284db22d466788b884c7098c580801313fe2c9c21b880684c7004c48188c10812245a128c1490166004c35882e5002a0cb417f92970036098c15982510103004c7938df313ea1e0c0408fc3219a401a131c6b104d9020632684db10d6114c00982ab09aa27ac4f988051006124c0a982630f02))) (q (q (ReplayFast.packedGroup 6 0x1aaa382c01505ed195612d82611d2903460698086819f013c8bc40cb81a2032c67140c7819e031a185cd3f01b22152157c30b17da0abc05389fe8b8f314c777443192d60eee053892a867324a40538946866b075c40f432d90a217ba0ddc1bb03310c8e276925a862f0f547b94271896a4064170426f8856108418b826e8307060c5d484251221060e21b8421121d04160c180090b8d02a613780a9082e0412137c42b08422e8211bc0670306029c0338237020a107451b42378862108451a410580ce29040538ba88153019c51e8ba3014f029c08282ab065a1ab417b40a7801225e408282ab065a0bdc0938329014e1f2c181881f0e0a09bc39c8413046e096c12e90370e9e1a0c15582f5024e019c6fa8cd10296084424680a901d1041608287ca820f4bdc14a4105820a041c3568852820f0414004897709d20024176822904e225e2082c10702090c1e31b82971e6a0ce46788730820f19b419680670ca9041605384e9001225e41f98009103e45ac4b940a79082207c14d8105014e09bc42d4105814e207c14d81050012019c3b589ce818303cc03e40a78f960c1c40f829b020a0cd43a48ffb19da126408384fb014e01fc40f912d09260d6c0048067225e10ac21080c10b8e17f44d540c180fe0d6c1dd8009065a056c03380c1114e090419140c18bfa25ba053c307020a207c14d83350e8244b424987491ff633b424c84fb1fc6030495380a7001226bc215842116563c744e043bb865a0eec35682fc8777207c14d87cb04de04141838009065a0bf48968ced066a3f8c24984990e92272c4da8ffb262a0eec27d481f80fe3dfc196807f08a1031e6378d3f018e359240acb850012266a404c5470b69201e2a38805807a05e2201c40303cd200e2a386bc8b8f171c4e1841d1361171e2188421135913f62fa8da109f909ce4e785c7138507ee41d8e7b03f635a20e4c4570c51054613981510bce072228bc517074e14523f6c00900262eca3f3ce571af207cc718463580262c6a2ddd2910b7518c60d58e008c470584311827687db18c431a846f04c61a3a0f7c1ef19f508d611a83ec8d7b07bc35e440983de10223f2c1ef23350ace15983ec861f0c3c1f6424184820fb2141c1ef050506260f78188810302041f643bd877a0fb23f1d15507d917fe2ff83ec852707bc149438987120fb2006c00d07d9005600a83ec8fc307bc8a947d583de207a2fdc5fb07d91f3e0f791168f5f07bc3d7477f83de1dfa3dcc1ef17ed06460f78190854f07bc153417583de05d23d9c1ef25f1196e0f7865a8f4b07bc848441f83de107a140c28107d9047608e83ec8bef17dc1f6479da47e0fb2113c1ef044d1e5e0f78f6a899707bc265427b84f60fb23c8c1ef257d1e2e0f78d2e8f0b07bc606466983de19a23bcc1ef12f91dd60f78ad88ee307bc8c7476f83de32423b1c1ef2239079e0f781e6875b0eb41f6475f83de20aa3acc1ef26f91cf60f78ffe870f07bc1c3455583de15522e2c1ef0b891cde0f788668e6b07bc9e3472f83de4c7a394c1ef21611c660f78f9e8e2f07bc80b47159f0e0fb2385c1ef22091bd69af83ec8ddb07bc74646eb83de4c22372c88507d91b1e99f83ec8d8707bc88446c183de41f2349c1ef22711a360f7920e8a4f149c1f6467783de4792337c1ef17f9199e0f791948cc707bc84245bd83de16f232bc1ef21d105de0f781768ca707bc821464183de455a19ec1ef067918fe0f786c08c7707bc7ac463983de3d5a317c1ef1e79098e13183ec8b5316a41f645a78b4e0fb2316c1ef1de5085610a83ec82d705ac1f6417d83de05f2108c21107d90bb617683ec840f081c1f6420b84160fb2107c20f07d9026e04d83ec841308241f64205840a0fb20f0c1e107d9078e0f183ec8127024c1f6416982d20fb20bcc1ef02f107960f781e48b7707bc2dd40a383de028a0f5c1ef03d5088e11183ec843b08741f645af8b5e0fb22d6c5ad07d905b60b683ec82e705cc1f6421984320fb22dac1ef0b690bee0f782fa85fb07bc17e42f583de0bd2047c08f07d9025604a83ec83bf077c1f6462b98c60fb22d8c5b107d9026604c83ec8c53233430dc5d10c9118260028c7d03e230ba294c5291b6236e412e8db28c0b232c0098898846b00540f7800914fe08d400990c288ff3b2c6f581ff1cb5080e101847e82a716441214025804a054a187c025061d090601282408103009404045ff804a4d6205ac02501690af601282bc8bf7009441c4405804a1012091c02502450476012811c8bef009439444e7804a139a2e8c0252021172e01290d08b87009487e45b9804a4bca0edc02503b51526012901a8a4f00948ef4515804a425a18cc0250631138601290f888df00945694465804a186a1bac02520590ba60128f368577009479c429d804a3c1a131c0251e01090e0128526847b465c601825d2321085e012846e842737b43cb8e5c841b019c5fd41d78d0e009a0cbc2590259060e9618b9d083a2ea2092c63321cd009e1a08067042e01fc0138cf103060d0417e8213041a0bdc033812506b61924301823d0a864bd42fd9217070a0ec40eb86ab14a207440cb8c8d034a25343ce894e83af0bdc03382ff063e07440eb81a503ba25344a38fe3129d06960338009034a29fa013c34100ce009c27786ba804f060c1a08067004e085e31986ba804f) (ReplayFast.packedGroup 6 0x3eaa0a4c12f0cda029422982b50a9a055422b817902d205242fb41d3814a0714020848511924cca097c0a50082114c22c812f00fe03fa097c12f04ea029422c8abe82ef027c37d400588a600142cb83650f9104be22980a5056a12d40bb862b002a04ba0bbcc7d014a114c15a81790cde05dc5ff83d30bd232e20bcc0a50c76114c15a848306ca0f443e4800508aa15c41cc4177814a010422982b50a9a055422b84590b2e19bc60283d300da01f490a809f0ef502960b3807f18fa059c03f8c9d052a074c052816702f205a400a817708ee166c53d447783a605dc0b3817902d20294004859b1291074e0b3807f02f205a40e98c9d002a0a54540800912a10a560de8bde83a712d40b3807f02f209d4252868f02aa115c131856d0d1502960b3817900fe029423b8004814b059c03f8c7d193a059c134807f03a605e40b4837902aa120c6608215072e121414a80890aba3ddc05241d382ce05e403f86f5000a074c10a8cc08deb059c0bc807f08ef082466041d382aa059c13a817902d2074c2418c51072d029665a8bff17be3314607803300c606f454a88cf0149074e242864903a61bd404484768e0331f466285e3197111de03f8c7d17fe312c5ef8cc500c6069c23b4179890a059c13a81790c9119be3808c7c82f3059c13a803d090a15047d58178899707143374461845e25aa144d279051105de2418461099605dc3858541072d05de26584610966120c25283eb262605da265c4610966120c252875507d60e5c03f85470f92001422a858b0ae2132a3aac07f08c21d5422283d91032165a37dccc10df631f23ebc0050f932ffc0f98c7c88c312cc252846107d6055422b85f7090615b41cb478b934a08cc454476b80261d2a230c7550886111400a814b0422114c22c90cf02d2005402dcc7d0dde118402d80130462251a3aac48307291d466bf85e11b051cce44e88eb0086004c010454f8ed6153c6a4450b8a1635ca38fcdc71852000a35fce35106a396a2aaccbb19723dea211c1c30845027635f8341013a0864340801527420f6468085550db3191c36c91ae813b1afc00a83410c12051456682190e3e027429d939f07b20cfc0e891af1a021ac479a85eb1cae068c399471f806e086238dc7fb0a591bfe3638f7b044e16dc33d83cc8db3177c2f58e608d8f1a141f093a08d7f0d0410d452d84ee06b202cc3810a5a00bc02c439d8d7e0e7421289c28d87231c546842f11951afe1ce88a88d271ad443c409da73e02741f0806b1dea19c633d822683cb1b0c16786c30dd62acc0f244cd899a25fa228c3d9273d0c363d985111de106b622881ad0ce20c344f546718ce2051446e46718d622bbc21b804312ca2b7c26492fa898b13149b545b98bae16e228bc50f0a2d07262eb81c88c37175c30d46558afa25aa308d1b3043514c603f8530804f009c40f423582ae08d204fc159013d0ace17682b28bf7208c10e4219a29e08622f8c0fb02b5175e439815a8bab066c2f845a38ce21b1a273c5ad0bf5122624484e68447352c1114597800a31f40fa8cc08a6314c431c4153936600245cf40cb84d21a32063cc2f198207fc63e400f818e003c0a980cb19d115f6004884f12f114ce0b582228a6308fc70d430b8c222292063c0c7061514a66948d0d03fe33da201c0730d26194a1c3c5b107cd0b8e0098946846b01a4025807c833f011c35f929882a7054c637800e82a731bc42b40e382260bd204fc55702a501963c5877480b7244400988a48007000c04f847b19e601946eb85d70ff62adc0cf805b006e038c8c882e3046a0bf417a84df0cbe0ae41a8c2c5080508d61a087fa81c7038c0de83b107be373429a802f06fe0d443aa86d1014a0e1c6c7405b80b6346c0ebc72f01d1067e0328259033e1e949cf8c9f00da401c3e885972321067e03280030ff6075c68d409f84b21fec032809f0006346c1a080650ff61a1c17e409f81ce027a071c145033d027e3d2939f193e0f4c3e840658006375c3fd8067066a374c298809f0ed6082c55b85290bd217742f3847b1baa374413c8dcd19e600bc11a871f0e361d447b180651b1e038c8b483ff07621f2211ac5e71ba209e46e68cf3005e06f42ee8dd501ce08d44478d8f00ca03344ee4235802a071c3778235128d027e3fd833500f6027c10e432f8b1a090a04fc7fb156e000c19a8dd304b2056c2ee85e71baa374404f81bd19e5027e00a85910aae3e8c2ea8dcb1fba0cbc4668a5680071fec130825b058e0cd43eb853300061dac018809f1c522adc0d885e90bba179c8e38e931d32195438186fd10221b6438e8d971e7e0b660048fa4813f1fec19a81d30439000e3fd82c7066a1f5c12d826100061fec00a82f7156e082c03385e90d763a4c1c280e70295000e130825b0ff60cd43eb8ab7000600dc2eb85e91d2619f43448ef501ce027a001c7fb058e0cd43eb820b0a5215f455b81b10a6600541d882d905ee19b400185a285b31fec03380150132052c10582ed070a1aea163c25b04c2175c3fd86ff006e2adc0ff81f11d2e38a421382d917ce0b1c1e6478b89ba1e2a37fc25b04c21bfc724479b8f36098412d8c9a8f37310c12e8c288ed7153c3b54799995a097c61646ff83fa153a001c7990f363d8c37f8eef000607623e5cb1f15e627c45f48b1c877700241dd476b9a8e09746a8474f915e)) (q (ReplayFast.packedGroup 6 0x1fc071807f02b6207c2f790d7032a0cba071c851245214740d240658c8e02fc1a0810d00ce067410686bb0d1219f403291d501c60adc16082bf00fe048c18382708247038c2ab875b0b9d038e17690d7013e0842032c34100ce067435d82ed0cfa1a2410686450c8e02fc086807f02b6207c0af84f101c6104414781dd00ca094c2f790d7228612342bc8123080a0dac8a282b90eea0efc13787ba851f40f418e9357052d057e1a08067033a1aec176867d0d12083432380bf103e057c14782ef05c60b1c6fd8df90bba2ada177c2ed051e0bae15f82c10bf601fc28986e90e32470a147c81f0f360afc1478c3d04c2337a147c1f9099e30820fcc26103f231da0afc341017e191c0ce820d00ce1aec176806505da057c129c2bf1805057e176881f00ce2adc0af8229040217a40fb894726760bba108cc03103e0b8c8cb419d8c8a0d040ce90e720120bfc17d4205861e0afc7ee419d8d4e04341a086450c8e02fc277807f060e01fc1ad863d1f1601fc0ce9019040a3db411d420580fe3bc20cec81f156e0c2c70382eb055102fe03f80bf10b104861f38395090e0dac8ae40bf833a1cfc10883350682019c0e2816b024215dc10286470c8a1aec344867d05da02fc17692d8817f01fc42881c500ce104414b8139026602fc22693c1089d02fe03f80ed01fe0a3c09c8ffd003a1edc05f800e840b0674090873f0682019c35d82ed0ef906962e684ed080212fa090c73f038a0674108807f068204340d285570d461a9c356857705ee0484102901904a60c8c11d4253a03213bc0ad84e10662094a102c1c5052d0486277807f020e40642468f85207203a40078121014e238a0d2c19d052a06920cec34100fe00f499a819d05ee1cfc10280670aee1aec1c284310513002403389f1162612743e941cd805601520cec07f007a4cd40e29333021a1cfc1088335040a0d040ad86830d1219f432290d70d5a15bc2bb88cd0f82067427884110272007424681cd1f0a4eec00741cd839a30e424880fe833b01fc0ad803d266a435c466857705da0cd4102881f064e09946648c7b0bba17a4144819d1db90a2619a803d05da0c9c132881f199231ec2f4807f26660844033858f05123d945b683eb0b1a13b42248cca851301fc99983351f6e25ec19185d2850b0024033863484bf15dc7b2419d80fe056c0338577119a4c5c61c8448832b1e6c1a8410d8682043429f853d0a761504288850d00ce19142ba8573033a002412f819505120a140fb8a79093a2762144c50d0a2214fc0868575032a01fc033936d0f820c7c35d8731238633c20cac07f02ca48a48e18cf1032a1f020cec511103e01fc033819d06720d3c0b2922923861ab455b8289045e269449889a913c2265a1a7c19d0672207c1428461156d0a1615b82bf052e17ec28985d4833b207c03f8067050a1aec8e1819d062704e43a58ab6850b1ab41d082f684bf01fc20883a1034b1ab40b2419da4521ba415f85fa821b0d0440f853d0a8201fc2888ef1156e14fc29d80670c8a15d42b9830b050a097c63a819d06a60c4c4a38a79021a29f41a781a486a707fc0a687030ea6116c8e183530b361ea454043518f3232520cec5ef156e06747038bd326a50a1640f8ab7061617bc61693531c0e0bac40f871f050a0c4e00486ef02720ce2142c06703ee251c533810d050a202c177430b8bde0b8c3cd800303ba4d4c12d800906be36b212fcead04be3a020ccccf1033103f6193826501f90bee03383bb163625ac09589f085cf02542994183873a00240c142e384c2097438f42ad906e138c55e81f519aa139214ac2b7024909d603980690bf5095e03b8f4a803b007445641f794fe00244a740658cbe207c03f8ca9194e378c34186891d62097c74182bf01da0b040fb871900ca1f44867423585720afc1a841d39c96097472141879e3210ca0acc15502b2086a0bcc3d9274105de2e08009083d054e37b841d02a5043e087838482cb0bec38241498cbe1bb2094c6790cd504361718a7e814b007448a40a19d9e028476240859a1a18c4725405b9cb2343472e80a11c0100862c885850435007602d880d014a004c042801d0242043447b401d80b600740528021010a004c17388bf12020436189880a810b004c03380430295008602d86910cda008402180848043016c052880d0042004c21d812080430294326805b0026005401088b50212168447d92930de61e0c3e3931d213211cc23884930252424c47c83ef0b7e4b1447e4021814a016c0098691021a1ed47ec80212189043623e8014814b203400e805b114a0054173813b008622ac44b88a1098e095a00ec149014a207c0338691021a059400e813b07f20c2a086c149014a016c40f810d156a1fac450416587ee225a0a4c05b11460ab435a80da814b203c021805b80ce1a440b288a8800b0014052805b08a60ad40aa83d10f2a01fc241839901121c0202dc177014a114c002863b02920ad404c879500fe005402d814a82ef02942298177000a18ec0a48207056a05541e9879500fe0054020854d18fa2f7c0bc8c4b034e0aa20bcc459046a157462c86af0d3905de0c38149814a0014242860f025f3d3c324400583a60294002807f0e2e084419a860f039d00160e981cf014a04bc00281490a9a115c0bb412f825e19b405284530a9a115c24281690c4e) (ReplayFast.packedGroup 6 0xc40d8d92834b000c38d419d8006088c0ccc003043601b43d241958006088a0c1c003043d0346031802b01a105f67cb92a282eb11844a041658fa203fa018c0310b8d057e28c851108de18aa0a1c02d105104fe2c585b48267398c1008d84825b386c31c412b8a1e1ee2091c3451d92179c72d41219cbe3b3c2f08ed2823735fc6828e5c821f1d440f985e11c75043613492bc820f041c134809c820f0274053c68d0029027600a8003014e027410c8223018f162c34086c0816717942f58e5e813b005404e8145273d027605380150006027410d8bef018e01b408382d505a607a42c880b2820f000c04e84a1043502ce19d864702a10276053801500061a042a183e107b202cc5f38acd0c12089c5f3809d002a000c63081310c8e050c09f801500060a0c0e884230f1e1812059c015016603f4089809c8167029c340833f002a000c99586c0814f1ae40538349002a000c08384c10d0a0f8426d82190d6e162c39e91ad1e6a1ac4285813b03a2108c1a680b3091e24a44a1911512a5041e00a8003020e086408682d50dd5043600180a7020e08642c58015189a20b40f34107814e31c409d809c81fb12f425884b709560b4c3ac40e38cca1bb2053c0030436088c0368015028a1e92001c341000501fe3e88c9e80f30ba42af8d7480cf07b478a91588007000c1428066803b1a8c928400384ce0074001861700cd000e0338079000613542e4807f083611d203fcfbb051101e6297806792d6029c49580670fa604e40718079003a019c35d84f1003a059403f806706b618cc1908e4d0d563d143308407021d038e03c896b103e04e44b980e30536259a071c74b17e501e60018f35003a059431b8f1b00fe04e408382c300f21f64135903d00960c747e981db04a901e681e8637022613c47a2846705e5007600e80fd0d06000c79a807905da1ad435680e281fb1ad44b5801d8d5a1a0c00180fd1e6a01e41768009014e1ad417c810d0612007207ec00900f20bb44b4868300063cd40538009103e03f41fc892e81fb0c14086807905da1ad400ec0fd02720072086c0a7001201e417686b50d06000c40f8067102a273c49d83051e6a0c0414d8ab90f9a04e4814878b066503f6004881f0466354c19b8499092e1d043a48fd91ff629c42388695133e08e44ca40e380fe04b4208881f04ca04ac3038a1c80f3046c35a86870cfa1a24341807901fa465c2fd881f047a300c08680e304c2134c38c40fd82361a1c341881f00fe03f432d92bd0242138a07ec07f0f66143434186890e2e1ad417a803d019e03f40ba80030d0e046c03c867d0f4a0cf407180e720660f8c170839b095a073c32d828d033101e6281807882371ad43438683103e01fc17a82bf0236144c0b382030901046e35a867d0d121a0c03f811b05ea0afc40f81950469048627c8837055a097410081fa823718b406781e8821b0b0417a40fd82263ff43fe40e380fe3ff437440cf8cb6327a00dd2fb0932006a060cb1b002625aa05fc0f9018102a601c854102f9029629f872c80cb097c3ca401d803a0024052404d81d6433a013c3750d55000e00180650c8a191c05f8341021a019c02691cd0d760bdc14a80270aee01fc0ad80a9094a033c3ff810709c21c9a067c4a5038e033c24640a9858215bc03f80a920324e0408d848c81530afc03f815b0ffe23343ad80798a2617ea026c00300ca191432380bf068201fc34386890cfa1ab402682ed00f203b47fc80a9268a01ac03b821c8153057c03f815b04ce48840c18527097e48942fd407985da057c2bb856f00fe019c278848d24523fe428e81390b9e01e41798137049e071a03cc07906ee04cc82d4079822212ec1b9824b006e00fc96e8131240101362bb804d05ea13c4175404d85ea0b0415f881f00f212b4276804d04ce08dc07384a3194607e466b407985d60bd2001c0650aee15bc3228647017e0d04086807f02b6207c2f7819500f21a1c344867d0d5a0a64466800305ea02a41628210815301fc0ad8067097e10142ca83ab0df211243ba87ba800701fc03c881f05da000c2088313103d000e0ca8a93064e000a03cc81f032a17bc2bb856f00fe056c03382f705fa1aec01385b9040a3f7446681c70e4e138461c400381fa0994171800304b637d2032c0bf0c8e01940af81650cfa1a241a082f50c8a043440f807f00ce038c0908195024612342bc836b071a0e3c3f8814b16da0eb425f8079066a207c0338ab7043a01ec05481f7067209bc40e40a9903e08bc0548d15036611ea090c0e3017e191c032815f02ca1ab433e868906820cd4086807f0242060e40f8329055e30cc650826119a1048691485190af2147432287f11e86451464f8b6d0dd20482071c0bf0c8e01940af810d068219140b286890cfa1ab407182f5066a207c03f806709e2104409185790fe204e464f801d1eda3d0c8a281831a2a067491486e90a3a0e1c0908131102e09cc3b289b9085a3ecc3c082a11fb225144a58a7512a5067619a807f02b6435c121819d04164c5c776419d903e153c0698ab682bf207c03f832c8247207c03f8519228648a42f740e39f16155c0b2807f01c612c4091815f0fe204cc5b6415fa6da03ac25884b702ca0bd440f807f00ce1fc47a191451eda2db4867838702721044011830903ba3a9a091c4b700fe03bc7b685cc81c7)))) (q (q (q (ReplayFast.packedGroup 6 0xc65c423580063ada113c00317bd088e0018be08443000c16e421f80060b6a10ec0031c85086e0018d208433000c693421180063972106c0031cc5082e0018e00840b000c6df42038006396a0fcc0031c2907de0018d7c83df000c67241ed800634920e0c0031d3906d60018d628353000c686419f8006366a0cbc00305ad064e0018e34831f000c6c84185800637f20bfc0031c6d04ee0018d068267000c72541078006345a053c0031b25010e05386b5020e010c0d68121139a1ac40cb4107820e0c3400a4107814e00540fc81ad0c82041a095c0031c5607d47254023804604060008003020235f206dc12b03dd00de01b86b50266036c0908b3e826700dc35a8977024300542ce81f8819f00f40678676820f000c67f813303a609741008d6c806f0054090810702761ad401b413b800607743fd41218d6a048401bc0150a8e04fc0bf813b0006005419f87e70d62304406d8043006d05fe00180151012200c1a4817907c204ec20492d502fe063c2aa417f802a09340bf8b0d12ea19447048ce682ff036c4464121820e00540ee852c8093000c658403784da25a2015c02b0242012408382e48057048430f831b00060864090861f0bae000c0158121016605fc1ec86b30cf600dc0f6807d0cd20414680417f8b4a16ac2e883df07b219ec30f829109be19242b6829d006e115c77a8f788287000c764412180060864001821b0006048404b802b0b561a041ef8acd0c121bfc0758164824300ac26f80b30cf6000c0fb82188143000c02b83d90435015e00182188093000c6da802a806b02dc2709206805b000c17f82d7110d00ae00185b1043500763328744800307e401580031cbe00046ce80cd1a510006001801d1da6012402b800107fe45a422683b106f202846f7821b044600b4408866307a6064c01a40a18006397c00e8ed30142198c69482070f590286001804900020074769805722d2087c1e9888f1c320ec409080a11a510486001804900020074769805722d20f1c1eb83ff089a07e46608cc30aae0e3c0a581310eda3cea036c0030072026c331821a80af050c024c0031cbe3b2c06c8d28806b00d4762402d800615844478769044100760018e5f0092000c00e85bf005a015c70c81c50241015e0018d291cbe01b40668d9d00ae07e420987090f55015e0018e5f00da08cc0018ebb02fe07e4750827f208a2bca016c1f90552000c6948003040a397a00ec0031bde00b46948003003900b600181851c32088c0168001033e48ac69487af00ad067e01681310006061470c802d04ea088c10d819f1982330c0d480570c5e0cec39a41a9800634a20c2c0031cbe00b4000819f0446147c0fc841300021c243b587d280af000c1118e5f033e37bc94c8f8900ad050e20987088167000c10d406d800207e440740558076195a016c0031cbe01240018d9d1cbe34a40668def036600b40228195043601b400080550d961bf43d2805780060b340a68ecf04f23b12024c5e31d9500ae000880e803b06dc750400180060074001802b1cbe000476985e302423b2c0e282028057000c0008121000600ac00ece19000634a40018e5f00023b4c0d38a850e1e178c367801c8057000c6608cc30f85007676580e7000634a400e820b1b3900060018cc11986000470c802b104e000c01580011c32397c00e8d9d018a3b3c0fc8d29008a07040598d8101d2087c8298441087a3d9c76283810f622c4c11480568057000c72f8def0436088c31f802b1d9e06d4001801d1b3a03140738d291d9601140a1402b8006000470c821b044618fc04a809920a64c2c0108def1cbe056400e8d9d018a34a402281b301ce3b2c10891d71d8a14fc7c88f9906ea4812000c003005606a400080e7043e088c2a0809f0b2205642e886410f660ac4333402b800600040738d811a5200ac72f81a7003a367402480c500aa015e36586cf0daa1c843a186c48003007407480031d9606a400e8d9d1cbe031469481a7041a026410880571bde081c71c85070d92000202bc1a7009200b402b86c90d963e3437e81848423000c3c9420d8006083431f821a841b000c72f8d29035202a47508229000609640d3801d1b3a01241348e8904fa0a8c0c041a980063b3c69480031cbe00746ce85530e1e1b3c0d480b30417220c6c040b38006039c2f58eca803b039400e4047834e011c33f401d80063b2c0708d8101663b141da8d2906fe0f9c00e81f9043e01cc1118e5f02b22cb45908b150842178c1cd8229045e2ca4769854114b202c41d985570e220b9c040419f80063b2c2f18e5e803b000c0708d2904463b2c72f8cc11986067c10587b7003a178c769401d803a174a105c0031b023b2c76283e706fe0ed410589aa833f000c0a08d2901c23604015821f1cbe03141bc80b3072a48f41b68ca51e82386476981a7033d02ce00180e1043e01cc1118ecb1cbe0564020854d0bc602cc7698ecf0aae198c2c883b31e823e8c0588080841700240fc8b96840b06f4750420381ce088a0fcc6b103f107ee5998417165907e600186b91cbe0054115833f1d7605143994133800604cc76a41dd800619040ee80c7043107de0018acd0c121dc20f6c00300da01ac56686090799077634080030c82150c63886bd02f2340400186d882af055c7908c8d0621062600184dd0a4a148c0c48acc83b7) (ReplayFast.packedGroup 6 0xf540f140d3a742378434281e2819f111c35993a080ef020c39780e901a6162c39e867b0a7616dc03c83c505e6038c0f58077044a05bc2b781c90a2a0d1406782c481c714ec179858b0ba216dc03c873d09be08940b788cd0ade0af486b80fd0a921a3416240d38b161cf433d853b0b6e137c11e824b03cd020e0cb80d50106038c0fb80d305ce1404397830d029219ec12783168293065c07180d50a020b9c39780570a8e0bcc401832f0fc222bc1a88d5a81c7065c04182e701aa060c039850100f205241978351032e0b9c0c1866300e6038c6ad414989be05241384083849a065c04183aa849b065c17382d5032e07dc069824d2741034e12580d3055909360cb80d50a8e0b9c6f0830d0b6e1a141268f7a849f04c4027424d8262140402741f7845606a20f2c65904e107062f38000802b005412f85e704b506fe0d4826d0421035e0e7863a81ab035c0df820301aa06d20dfc0d901a607da06bc1a903da035c0f741bd83ca0b8a0d2c1950a8606920dbc5cb032d06ce6ad832e836318cc197415d82ba17a42ed825e82bb06cc1014107820e05bc0ae81b10002039c0db80850bd207020dbc10702de06fc32287731a6a0d140028b72836717741334107820e05ba0d8c3af020f041c0d881a9036e08120d8c1bd0362093a083c107049a06cc09941ff85fa07fc1bf8252838307040d58cf884db0e0413f425d84ba09b41c0825a83c7015c16282eb0efd06960ca921b00ad05361b5819080cf194c03381e3237503262098429034900c6064814d0a721bf4018871d05b10cde19b8009126d03463a680d08673271c0048338875721a419642bb85560aea001c00314dd055e0018156805b000c0164189800606220bbc00302ed0e8e001861682a7000c0a943a1800613321cec0030ff10d5e00183568713000c32a438580061b82132c00304c90dde001861886bf000c3ae435380062a4a1a8c0030f550d3e00184f68517000c145434d800621821a4c003093d0d1600185228683000c8e6433f800621f219ec00310890ce60018bac866f000c515433580062ea2199c00317650cc600189a6865f000c35d432980060ca2196c00316290cae0018b1a864f000c4f8432580060caa191c003064d0c7e0018b1e860b06a412781f10275072e64681cb02dd0b563978056855303cc26d80bf0bfe3d72149c63f016509be0018717043e148c7cb425580062c5a10fc453000a3d920d5c1ab037a380a0d7c1af04030e6c0c841e980061f2a0eec3a5034b43940c8419d800613a45814175800605d20cbc003101d04767eb823f05a222dc08e4191907a000c589417182d207420b7c0030551052e10181a906fe09fa060c0030181051600187ed134d04b616a8dba820b000c579410180062c72063c0030209027600187d280f3190402b80c70329013e001814a8087000c4b5403780060c9200ac5dd0bb20842001c1450006027400a81a503ba0672001c04f002a000c011c5411009000e03c804f025a008c00a863b0d260cfc35c8201006e000c15b83ea804704b403c804f002a04043ed87d502de1cdc1a48079009e010c00a833f0d7208042988c73004505be027801500f204040c887da82030d24096804f002a18ec35c90b30d860402096c079009e1c9203cc04f067e1ae4021812d006d010e00a86b90fca010a027c33f009e1ae401b404f80f2013c40c812d84d2065a090c5d302a101e602780150e2e1dbc3b1807f273d013e35886b9006e08040cb804f0b26005435a8043101205c40aa85d100f2010c0b8803702aa013c1748201032e005425e83050b2607a41d186b5024204b2027c043040200dc0cb816f0d6a055400a821f022e0c642de8797025a09540e7804b009e0a4c09042558086005401b81550d6a08040cb821f022e05bc18c85bd0f2e04b425b84b10c8a04841b9848c8243048459a412d84de04b400a40238896008a100c269008504b612f820104a9000e001812c82bf000c0af431d800621ea0d7c003035d048e0018122821f000c087431380061f5a0e9c00303a5046e001811a82b3000c0ac431180061afa02dc00300b502160018084830f000c0c3430d8006210a010c00300410c2e00185968613000c3c74307800614a2182c00308050c06001860885ff000c3f342fd800611fa17dc00322c90be600183ec85ef000c38a42f5800618aa109c0030425085e001821685e7000c1e0408180060202085c00302150bbe00187e285db000c1c4400d80060032175c003105906fe00181be8347000c0d142e780061252172c003158909ee001827a85bf000c16f42e380061d7a170c00310950a2e001828a85bb000c68042db80061fea16bc0030dbd0b5600186e485a7000c2d142cd80062192163c003252d0b160018c4c8587000c56642c18006257a15fc00311110aee00186108573000c60042b7800640ba157c00305750ab60018bfe8547000c6bf429b800632fa14ac00319790a460018e16851f000c6f6428d800632da144c0031af50a160018eb48507000c719427f8006396213cc0031d8509d60018ec084e7000c65a427180061a3a137c0031da509b60018ec684d7000c662426780063b3212fc0031cc109760018d2a84b7000c76842558006360a129c0031bd1093e0018cf6849b000c6ec424b800631f211ec00318fd08e60018e56846f)) (q (ReplayFast.packedGroup 6 0x63e01182628317008c236418980460bd20c0c023056505e601185a682ef008c2d84153804616b20a5c379089905261bc8362828f0e640c84145872606420a0c395032104fe21c819082770d540c8413786b20642095c4450321048e220819082370e340c8410f87160642085c5710321041e2b68190820715cc0c84101871e064207ec36f032103d61b6819081d3056c12140e3867e00243f940d988f20cf206bc21f068d034e01182f8819f0adc085401b80120c9c067810501a607a418f80230c3a006c236842b0755034e01180090d5a01d4143832d067a4a542648df309ea065c1208190819f033c27983f3065d033e0118280819b040c03b86e681970c640c582ae818f05040cb40bb890648ba054c5770321029e353832e8147008c26f85b103c9025e22181908107048c0004079856a1874041804100f2426c3ca40798082153467e80831ece0554011826900f209c417c856d09cd01e67b380830a9a055403c408382aa153415a804119fa020a007c00f012303a40cb40838046187417c8648810312cc10f83e280970e6c0c880810106012c688408386fa0e0c6874081873606447378d1306fe39b203cc56d08dd01de192823f065101d61d1897680df10fc0c8406b828e065a034c2c70101018e0e881a302dd016e2ad8557081d00162418005105d01562619072802b0054000404b9cd60e04737404792e2002412a403b80c2018c0c740399f6a0cba016c74700120dda011c023009600b401d83df0a8a0d943c280a3084e01ac03793a10ef211bc0c4402f872e0642016c04b00aa008c07381af005a0554034913f068a00e402d86c70a8e1bfc25e879100d612ec26580e1018a01d4206802f01d63de2017c191018e052c0f6827504ce07e4017804680eb05544018557053a032c14c402d8046015401680e7035d00b6025802318e200b2034c24b046e02242f1826a805b012c29d80690046015418082c300561bfc15384bb01ce01a4015805b05ba00b40c890e5062a07ea036c3350012270a034c0550046041c0258179035e3d342ba8191027e00b202dc14700a900b60a5830505ba00b41bf81f104a50156011819700aa0c240d7804b0a76016c115823d0496093c37f405b804601540d787af009614ec0cb830900d213ac03a814b0496064491e86ff026202ea02ac04b08a2008a025c055004601b401c804b0cad015603c8097004601b4041809100b6132c0df819100aa012c000807707ae10e42218763009e01ac77a81370d424d2c79d8014812f0154025802307a64e7a048c06d0096008c40c830a8107012c0cb822b0479016e011806d0072012c9cf88190cae0004011805507a6020c025819703b6033403683b100b602a4095820b010a011412c8269043a09f40c082a50e1901e602580758456065a02dc22b00b501b6011804b03310156025819700460c2402a939f0cae01b496285c480ab008c0258197061201a40c880550ec60bf202ac04b00aa065c011830900d203643b1830680ab065c184802300aa052a025c001004601e4069815d024601d404b8091009614fc9aa80a701520a4a053c001024605742ab859d02b203d43128669014e054c10182290201012e069804a80eb034c0c880790002008c03a80cf1ece17a40a540d380f2000401181070aee048a053c46f014d033e000820305fa07d46d58192810706a40fa813a80eb0644011830705fa01d41c18f99042501e6073802280eb0c1c00081ff0295012e01180e7032200040a5804b0bd207b2025c023032200040a581f5005a18fc0ae402d85060dfc0c9402380ea008c01680010b3a020c3f78079014e012c44a83328097008c000859d009601d40c8849310a60cc40a290ef0709029e26f82708107008c03bc0010b3e0eaa03ac02d0046000404184ff0d6605da025c023010601d407481830096000203ac083004600042cf8445075500b60118001032a060c041863b005a01d42208391002a414c0e740758046060c000808301d2012e331815c805b008c0ca8f6501f61c5a011c07700ae012c0168a8b005a064403b8023023606fc067838101a500b601680770096020c22293a10d020ae402b85470e520de4011811b018a043c0da81a9014e097c0228551100e14ac0cd87b10ad61b42016c04b01ca020a011c02d00ee015c2bb8022805b020c09c864500ee015c403807700ae183403a86850a8e0c4c18686ad01ae16dc7bd802d00ad035e03b804b00ae151c2b7807505e61ab4189830d078a145402b87cf005b035c17f8297019600b206bc32506520b2c3e040758322012c2b384130b32020c9d08447013a46f4249878309fa34247e182290202010c8248b98809701dc02b804b0e2e01d407d8f64809701dc06b804b0321035e188814b019e0dfc069c1ef03e604ea067c28903e60a0a03ac0770097015c4038577010603a403b80570a8e0c4c18682f3035e010438b804b1ece0ad420a8f831fea033c069877701ea01d40c440d380964e82067c4a90b0e11bc2dd404b835e01dc02b854706260c341ed804b097a19c2025c08301d206bc03b805704de010417980cf00961dda067c05701ae06ba03bc08303ae01dc04180d307aa0f442228191019e21e4071877f05360a341c0822281c7089c13983810529033e04180cf01a60bac071832f0b160f5416281bc81c7) (ReplayFast.packedGroup 6 0x51a0e7c155008203c410f834501ea062c03e854d030616a41e881cf001d078e2b48e6e8317045c04981df0315073e2e89282836b05bc0c8c23102f7014c0d440af815e01042a6817b01320242057c099068a01042a6821f02aa064405783190fd24a0c2d485d0815f03d40c880f10a9a010404c8345043e05547cb818303c2117c0578375250506462a6804102f705ec09541218ba21232057c3450a9a087c0aa80af01620d240f081212286170a0c5cf97030503d62a6815505d2060407a84bd09520d1410f84890919061e21b842500d906062a6804102f703ec0a440d1845a010a00fc01f0179002600480d082eb00242bf416b801205d2008c00900210576004838882af00241af405d80120172043c009010d022e004808a828700244b3412980121fd208fc009139504560048978821300244b940db801224aa046c31d02861784133407f8eda0cba015c15d0aae020a00dc0090301004e004801b0742137c0bb802302b6004c0af8189030e19740f1816d05b5004e011802b01364ccc00986ad09be05dc30e86790c86191c026903300fe0f8c256848d03ca054203fc3cb0a6e12fc24381468057004c0bb815b036a064425984ad074e030423286430a6e07fa00dc0090742004c35684df02ee056c015801b036a3e5464f8cf10f2a00fc03e80ed01b500ae00483a10026137c0bb802b0312061c046846280570024011809b26660e8435684df0c3a19e490586e9009a40cc06d401380fe00ac7a78009021200ac0b783a100fe004c35682310c8e036c09f810b8ad20842015c07f00560d2a06dc02d0ba60b02015c07f0056137c0bb802302b6081c2a5815702d6036c095861d02920fac25683a70c8e119428281ce81b705dc0158023040e137c06d83eb074e01fc0ad81150216119208ac1770056008c10384df01b60fac1d286b30295036e1e180230056081c0ab807f09be14dc55f809701d619e425f84f1009d028e39d848c80ff00ac03f80a30316036c3ca81988147002400982db074102363ca82da80ff062432e84af096a05dc172818b02b6057c01584df023e327c03f835d03c500ae011815b005604540af81890cba02340b681e280870024021408d89be05dc015811501820234051802302f64cd43ca83f5013205bc2b48231042104560bb802304f600ac2a581290146008c0b58149022a137c0bb815b0cf21acc0a583a507d633c42ff8459009a40ca0c0c233008504a60bb861d27920f4c0c1411582ee008c04c8182821703d4085802e814700ac00984df02ee056c051818b03020b7c25d8115011a01f407e818307a6191c01740a38d5a04fc051812902ee056c1128097027e028c09484df02ee0a2c07a818307a600ba051c02b02ee056c0af80a30312030432e82370cba008c0ad816d0c5108de26f8177005602340bd93350a1a173400a422588ca174c98b416381ea35d20abc4df02ee12cc10f83ea8253197432c81288027004c30e81770dd204340ca410982ee041601180990329004e26f8177030d0026004845d00250026011800881b307bc02340098026002411440cb990a322c2ed8c8e8013004c11f823d044a032c004832702121abc18f815702e20e7c5f48047020a1a6c31b901c8197002411283270212036411e80cb002608fc04b84eb02c6067435786470c8a041c081831f05620e7c5f485f7061e011c08280b3029a020452641638012089419380130d5e08da0abc013047e08f4065822502e205bc1188157012e13ac0b18f3501061f6c12586150a0a17da11fc0130a02032c07d80f7045608f41128009064e0cb420c804682c709941918238819708940048327002608a4120824f049a004c3578009063e041431b80f707f61c1c0ce80f1047e04743e081630195093e12080130d5e08f411284eb0012041431b80cd02de004c21a82310a023212126c0090699090600986af00121a5c18f415d82ba000211ec06b002508de383831e845705340f842298d6601d2113c0f100f9089609e8012844702a432441738c3e008c0af81890e5619740b980250c35030625384b904e1004e004832b01820c9c112832d044638b4009819d156a0c7c11386ad00e9089e009819d11a2124c09d87df0fa1088e004832b091e0304111422580120cac21580090656132406084fb0f0634248708326844743bc19341f7882610d40fb8425008d08760118208837b1a7c35181bd0c16088210bc5570a11084e05983df00ad082e0a68123028107e608381f883cf01ec0f341ef874a07ba0ffc0f5091906de0f481b7012107f60118099032107ee07e848c83f303d40a241f7829a103a0fac0a903e705340a341f1828e247c0a041ef829a102a062c0c51025052e062814a832f031422540bd818a02f2027c0c5009d04ae09581968247048c0cb40998132065a0f5c447032d07a621e819681cb03940cb40e781ce065a070c0e1032d02be0578196816302c40cb408f811e065a04ac095032d04e609c8196815b02b40cb41e789a24292001c003091900c60fe8030800b12cc00241e5890e192a068c1f301a1078e2eb8628806b006401a41db8046139a02ac48f00a904a62fc812883af148428b41bd858e085a00dc1770599004e009801a81031294040415782aa055a06dc0db040d057e011815e836b008c1c3419980460bda0c8c17712f5))) (q (q (ReplayFast.packedGroup 6 0x1b5c36986cd1ec61b7400a818302fe166438980ab03b2160c8374015808a082400a90530522069c0e640178046001c01f80e501ce000c0f4812b039602848298017037e068c151819f051e00c413c4017837e178412e4003800e07a400185990ace07ac209812b02ee01d40888023002e02748be87870f4617b401684ef0f063f0c0b5809905e616a429d83c507aa00fc2e8856f119a115c05788af0c8e03d418b86010fa20284165810902d2067441081ac802f007403a400380d20414001803d266a059c0038023007e07a4095856f0c8e19141a08165002e028a001c00703d2008c04c8069020a060c3e2803d0a82055409581690a1215642ae855b000e00fc04c81830fde07ac0d9800303be03c403e80e500a1000e91283eb094a000a034c007004600fc04c80378332187c009401d8bea1e9c7fd917d0139001e035811b0272043c003801d0046024401b819d05de00ac02180db0606086c11a837f050900de179807f0b5e16a41ba866521ce00dc0678069077a0824110406980ae018c10b809f049242fa01bc66505e601fc2d785a906ea439c27783db079200ac02b80630112027c843864721ad007601186a70d5e1a94277801d006e01040878057005603fc03f8599000e159c32387d101d601a406183a907ca1304038816b02d2327a038d10f013901a60878090806f043c03f821d006e191c04880f300e63d2406182c901d609dc9994037821e01fc10e82f3000e00dc2fb80690ac6072a034c10f0aca3294048403788ae123422b851901d61cea00ec10f00fe1a9c35082f325aa41941b885f7003a08747a482c9248e435c0dd864703950076087807f05e641941b885f700ae00ac1de85fd0082191c08690d6800f043c011807f0b5e001c0ee80370056084c09b83db0792007427580c700d21abc016815d016e0ca407a832508b204749994069803a031c01180370056084c00381dd00d200b40ae8071016f399c76e816b0bd602a476f40698d5e007601180370056084c087811b00d200740484069823613bc087802300fe00dc1e483db0056084c00385af0b520bcc013806902d603d405b80d681eb0b3c3784069804600dc01580a903a100de03480a9025e043c6d38007004601fc2d785a905e6046c013810f025e008c03f811b09de0bcc03485a90b5e174407f80071b4e03ac32387d103f2090c0ee812d006e04d40484037806e03d445b8c9e825b07e417983210b8605040968090825f043c07f800703ba008c03f85af0b520bcc27584d907ca031c2e883a901d603d6061809080d30104003c023021e01fc2d782f3000e07bc1d2814d016202b40a081470056084c09b83db0aae022465782ef0d5201a2003c023021e03d40038201005641e41094007821e008c0b7812f00560f9c0fc8006825f043c01180f500ae414c646411b865e07f400981770c3e030208cc1e1033904462ab800681eb11ac11d8557013e001c07a83e6821f008c04c40ff894a12cc1f2407f80fe0f9a07ac02b0bf503ce4f4809081d74a0c048403180c200c2074c1df0339035e6428c870bbe323a06ac3730162102a05bc4570c8e041c2eb824280db0d5c0ee806c815f0dd43a74083818a052c05b9206807f00fc041905f011b00ac031408380560bb203fc02b032901c6168832880cb07ac021823308260bc2020c08d063a17ac2f1825a805701c406b8083005601041e183cf015e087c29b8abf021e03ac03f404180e21e5406b802b07860f3c1e983d1010602bc020854d043e055401c856f00ca060c079832f0c8a0d041ad8257097e035409c81b702320c3c167823b21cd0356027813105cd00ae01580710f2a035405482230916051a06ac07101ae044401580830a9a0104057821f02aa052426d82a901aa03fc28e80e9013203d401c40ff8a9a087c0aa85d1250603fa088c08301ae01c42a68041015e087c0aa82150b520f6c1e485d106820cbc007928306b61ddc25f402b8a9a010403880af043e0554015821508d205240328cf125fe051c2fc800f090e1ddc0be40ff801e0c2404c40d589e212b4027809907d100ae29b80710f2a035c0158041015e087c09d80a925fe07cc0a385f9090e03fc07587dd02a23d040c1408381ae010403880af0f2a087c27584d90d5e020c09d8097015207cc0a3848b01fe029407592ff03ca17e47cb8150810701ac2808083042a0352041c0d70a021534020814900d613ac0aa82a9043e020c07ac64525060c22074c02b07d20e9c07440d780e21e54020909b01ae1534020836103aa19242458501028d035e03887950a9a01041b080af0152075401c40af802601e2038c07101f60ad2052c64902361232038c16900e202940c08097028e122c09740a5868a087c8a18645014901c60b48f4f00e212f425c818101ea02bc09d821f01ae01fc08d803881af0d1410f815502be075c06b817280e305a40aa807101320f4c07881ff0bfd01c60c080f5008205a41a2821f00e207ec7a78189036101c61a2815501e201f41d484bf00e20444027812b0121062e07e822681eb0f6c1ee83cf01ea060c039800e81eb153402084db0292137c26c8345043e0554078807d036207ea057c155008203c410f834501ea062c03e81690a9a02bc10881cf03c206d42e881fa842303c40aa804100fa0f4c0ffc345043e06d40fd80fd0c8a) (ReplayFast.packedGroup 6 0x5400985670b360004336801d0036162c2bd801f0826008c26880e701ca015c197800509de209c04e909901ba1e0c3b08fc3077219d48f683430a6a193c87180330076021c36986db1ec6053c54a81848027005433680390c0647b43df8ffb0025007600a859b0002150c336853b0071006626280148017005421484170016011a009c4c5013900460018042801b1a0401b400b829a0512001c00d0452008c008800302d2006400a859b0cda10bc00682330016004c01091f10b02006a009c5011ce5002e011800b0ace05c2005c02302d2166c33685f510921e7c3d08fd91e5a002c30181e7006d002e016802301ee03ec039814322f6047c89e80128007006400a859b0cda10bc00684eb004608cc0008025003a180c97a862123da114c26b800300621ed43de8fd90f462364321845302b613ac016800b028604f407c848d06e601440248068803b06b410681330406074c130803f040a333408640198d5e0032009c06f0089004600684eb04661abc00880130afa08e2009c16f00460064192834f05c206b40788077019a03dc31184b5096e022c0304011827a00361198133001a05bc04e84370022159c0e181b9005e33e2008c00d02de0a840d6829f0022013c278809d086e08cc07880f701f600d43c387a30be616fc009805500b200bc0a680b50176040c9a48120802705bc2788d1100a6013424584830025003604e801d086e003200ec04f09e2016400e402f80b2008c017405f8ace1d5c1b38f92803b02a4011802f028e08042458483003a0292017c055007e0534017400380061fda02cc003018901560018196809b000c0f8404b800601e2022c003045500de00181a4800b000c0024035800610b2018c0031f01009e0019384804b000c90b401f8006471200ec00303a9006e00185b2802f000c28d401580060eaa005d17b0229001e12391dd00f9000e011800b000e000c00d808d0095004e5b981aa8017010c003800b0006003611982028017000c1198007076210dc21284350016061c03680a903de474c042816e8017001c09e8003086a10940058233001a05bc357801303de07748e9808480270ce43c48336801b000c21a80a88017000c0098435084a001c06c8003004600540068013086e001c00b800b195e20040158212801700c4001801f0172002c00a91d5001a1a9c04b4017a3aa155c00380170b9e32bc00e858d010202ca00ec4d90139005e01386a700390056009800d000610d4212800703ba038c0fb805f003e04d400e8103020e00da006c003002610d42128437000e0ec400681dd03ee017c09e806c801b004c2ab80231e8204642e780150006006c21a814d000e000c339800c802b008c07481190006004c21a820f003600542ab85cf1e8223140a686a30496123200ac003003610d42128437000e0ec40ee80cb03ee01b405e84eb0c8a4a0a009c0070006006c1014007806a05bc003801500ca000c01a816f000e004c19784ef02960264017848b09062dcc3ed4013800600d40b780d102f604fa003c00700460f640ac83d70126004c00b861f0c8a0b4c13881610049005e01a801702dd00d60328099008a09440ad87d10c2621ac0038023013e024c00180bf009e02840a58035065d0116001804f013e01d42098003009a0cf404e8e2d259606b400d8044809b13c40038023013e026c02a9333009a0cec1ad832e80ab104c02a839d0bae484c0944055800608cc04e8109008b001c011809f00ea131c03d84130006467c27d878d0dc6037c02287870f4605a40cd809b012602641d880551e5e180c18d807d00b202842f985bf0105028605480fd005d027e003802300260f64049816907ae187c1694099804600fa04bc1bd0339022e08e819c81130aac0ba407f85f60672039c79d033901c616f819c80d30aac1a940678ffe0672030c3490339014618c819c80930aac077403785d20672018c1170339009e332819c803f044c0ce401d8442067200cc2ab0651005e0098023007e005c2b4802f0916187c32440178006008c00383d902b2026c049803f258e062c01740158006005411881a900a60404197824b001900560018191012d00362778df0800f008c0068003002a006c2d7819502da15040034015801a04fc2358023002a00342d780170a1e46ec0c14017804600fc04b8017027e0054001805f06420492006c501004600fc0068017806e0cba006c00d002b0b9c001400d8a02000c0278351026200341d283fd07fe005425484b50ed9005635581b3090a4f02006c50106a2000c02784f1004600fc0a580170cca003416b80bd002a07848d140178a02000c0a5801906a2008c00b863700ce060c00e900d052d00560018019017a005407e818c8033006400f40178a02000c0a5804f02620d442788023007e005c00e87ef0d56009c0d9848503ad00760bb85a9036617440b180ae802f055c34f83b30306012418b4015800602f407e81fb005e1294259808907d5001e085816e8007000c00381eb03d204ac20980e705e6008c01f8017002a15a40b7816d02d2004c03a801d0b3216a42e880310bc2011c04e8369237a131c3c087830ece3f0c1f8849b1e521922018c0070256000c011803f037d00760e081be802b005c0118007007e039c072800303d204ac20983b1037e0864151819f04f20dec0458061008a)) (q (ReplayFast.packedGroup 4 0x137430e85f101a60292003c1f50002005400880050046023c2149341012a01d427680e1001a003c1038169005606b499981af038a1ab432291c30c8e33c4172807d01da001c038805f01121ce408f400fa682018c3238001016601d417280c101aa103403e80210e2203b415d807e801b000400a934100ea008c21484ed042a054c0bc80170d021a1403181c71ffa016c0e485d1119a017c0ed8f8f00ba09143744005800200441798005032a015c03a80910e46003c0068063038e42fc2ae8067031d003e00a8011000a002c048816f02d6004c0a6814726ae003c215809c802700540b7842900124d5c67a400f9b8234440d08e02800b0004002804b00e9002600a8043085208bc0f140058002005402182f30022049c276803d00ea0024214800f015a02c403e845901da03c400981af038a450c35682990f8215f40c783250009004e0b7885902d6042a005c00104510026008820a800b005476b8edb076e361a000c01100d600542cd866d0002001400480130a76009c00f858904060054215841701922cca004c015008600142cd80010cda002402080a7003e0afc2a2800a8013005433680050b360004013858b0036064c0b580a9013a426460d84930f064b3c0f687610012438a00dc043002a08bc214842b0152297a002c0430006) (q (ReplayFast.packedGroup 2 0xb434c40018016008c0008003007e470c04e8109000600440028122800f1ab4000c00100e9001686980148007010c001813901b6000400a8043000e05bc1178011000a008c04a808f00ea13b400684290012321432386450bae393c15081ad01e200a403e8f8f03550036276814d0282051c026853f08a6) (ReplayFast.packedGroup 0 0x101b6004409c40018016000404e800700321e04093811502ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29550 : (runProg 6 (evenMask 217) (s29550,get4 s29550 0) p29550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h64 h74 h76 h78 h80 h87 h88 h92 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u75 := (R u80 (R u76 (R u74 Z592 74) 76) 80)
  have u68 := (R u80 (R u76 (R u74 Z602 74) 76) 80)
  have u108 := (R u80 (R u76 (R u74 Z604 74) 76) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29550 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4190,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1111,Z5235,Z1111,Z1111⟩,⟨Z2034,(R Z6068 u30 30),Z2034,Z2034⟩,⟨Z2942,(R (R Z7503 u30 30) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z262,Z4570,Z262,Z262⟩,⟨Z1366,Z5380,Z1366,Z1366⟩,⟨(R u43 Z2225 43),(R Z6462 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u128 Z3195 128),(R Z7690 u92 92),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u43 Z525 43),Z4847,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1573,(R (R Z5531 u23 23) u87 87),Z1573,Z1573⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R Z6797 u30 30) u68 68),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3493⟩,⟨⟨(R Z957 u23 23),(R Z5119 u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1853,Z5700,Z1853,Z1853⟩,⟨(R u49 Z2694 49),(R Z7005 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4252,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1146,Z5260,Z1146,Z1146⟩,⟨(R u56 Z2057 56),Z6300,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u124 Z2986 124),(R Z7574 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4756 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1424,(R (R Z5421 u23 23) u87 87),Z1424,Z1424⟩,⟨(R u45 Z2312 45),(R Z6540 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3241 128),(R (R Z7737 u30 30) u92 92),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4887,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1614,(R (R Z5551 u23 23) u87 87),Z1614,Z1614⟩,⟨(R u113 Z2517 113),(R (R Z6848 u30 30) u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3550⟩,⟨⟨Z992,(R Z5150 u78 78),Z992,Z992⟩,⟨(R u45 Z1904 45),Z5761,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2754,(R Z7399 u88 88),Z2754,Z2754⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4379 u23 23) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1284,Z5293,Z1284,Z1284⟩,⟨Z2082,Z6342,Z2082,Z2082⟩,⟨(R u107 Z3045 107),(R (R Z7633 u88 88) u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z351 u87 87),Z4783,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1498,Z5445,Z1498,Z1498⟩,⟨Z2329,(R Z6586 u30 30),Z2329,Z2329⟩,⟨Z3322,(R Z7776 u30 30),Z3322,Z3322⟩⟩,⟨⟨(R u80 Z812 80),(R (R (R Z5074 u23 23) u78 78) u87 87),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u128 (R u80 Z1667 80) 128),(R (R Z5580 u23 23) u87 87),(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R u113 Z2552 113),Z6898,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3614⟩,⟨⟨Z1008,(R Z5172 u78 78),Z1008,Z1008⟩,⟨Z1969,Z5818,Z1969,Z1969⟩,⟨(R u56 Z2789 56),(R Z7428 u88 88),(R u56 Z2789 56),(R u56 Z2789 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4474,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1322,(R (R Z5338 u23 23) u87 87),Z1322,Z1322⟩,⟨(R Z2178 u10 10),(R Z6416 u30 30),(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨(R u109 Z3143 109),(R (R Z7657 u30 30) u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4815 u23 23) u87 87),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1518,(R (R Z5510 u23 23) u87 87),Z1518,Z1518⟩,⟨(R Z2381 u78 78),(R Z6713 u68 68),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3393,Z7813,Z3393,Z3393⟩⟩,⟨⟨Z904,(R Z5097 u78 78),Z904,Z904⟩,⟨Z1780,Z5655,Z1780,Z1780⟩,⟨(R u113 Z2614 113),(R (R Z6972 u88 88) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3672⟩,⟨⟨Z1077,Z5207,Z1077,Z1077⟩,⟨Z1989,(R (R Z5996 u30 30) u68 68),Z1989,Z1989⟩,⟨(R u56 Z2847 56),(R Z7448 u92 92),(R u56 Z2847 56),(R u56 Z2847 56)⟩,(R Z4124 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4202,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,Z5242,Z1128,Z1128⟩,⟨Z2043,Z6112,Z2043,Z2043⟩,⟨Z2964,(R Z7513 u30 30),Z2964,Z2964⟩⟩,⟨⟨Z270,Z4644,Z270,Z270⟩,⟨Z1383,Z5389,Z1383,Z1383⟩,⟨(R u107 Z2236 107),(R Z6476 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 Z3200 128),(R Z7701 u30 30),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u45 Z622 45),Z4858,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1579,(R (R Z5535 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u49 Z2496 49),(R Z6812 u68 68),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3500⟩,⟨⟨Z970,(R Z5128 u78 78),Z970,Z970⟩,⟨Z1862,Z5724,Z1862,Z1862⟩,⟨(R u113 Z2713 113),Z7023,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3762⟩⟩,⟨⟨⟨Z35,Z4332,Z35,Z35⟩,⟨(R u56 Z1216 56),Z5269,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2061 56),Z6308,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2999,Z7586,Z2999,Z2999⟩⟩,⟨⟨Z309,(R Z4763 u78 78),Z309,Z309⟩,⟨(R (R Z1439 u12 12) u60 60),(R (R Z5425 u23 23) u87 87),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u109 Z2316 109),(R Z6556 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3252,(R Z7744 u92 92),Z3252,Z3252⟩⟩,⟨⟨(R Z746 u16 16),(R Z5057 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1622 u87 87),(R (R Z5559 u23 23) u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨Z2522,(R (R Z6852 u30 30) u68 68),Z2522,Z2522⟩,Z3566⟩,⟨⟨Z996,(R Z5156 u78 78),Z996,Z996⟩,⟨(R u109 Z1925 109),Z5769,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2770,Z7405,Z2770,Z2770⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4388 u23 23) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1293,Z5302,Z1293,Z1293⟩,⟨(R Z2096 u120 120),Z6358,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z7641 u88 88),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z356,Z4792,Z356,Z356⟩,⟨Z1503,Z5449,Z1503,Z1503⟩,⟨(R u45 Z2333 45),(R Z6596 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3351,(R Z7782 u30 30),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z5080 u78 78),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5593,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6936 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3618⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z5181 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1975,Z5846,Z1975,Z1975⟩,⟨Z2827,(R Z7435 u30 30),Z2827,Z2827⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4494,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u74 Z1341 74),Z5356,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u74 Z2201 74),Z6426,(R u74 Z2201 74),(R u74 Z2201 74)⟩,⟨(R u109 Z3151 109),(R Z7665 u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R Z4820 u23 23) u87 87),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1550,(R (R Z5515 u23 23) u87 87),Z1550,Z1550⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6736 u68 68) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3454,Z7837,Z3454,Z3454⟩⟩,⟨⟨Z920,(R (R (R Z5104 u23 23) u78 78) u87 87),Z920,Z920⟩,⟨(R u43 Z1789 43),Z5663,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 Z2647 56),(R Z6980 u88 88),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3682⟩,⟨⟨(R Z1091 u87 87),Z5221,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1993,(R Z6008 u68 68),Z1993,Z1993⟩,⟨(R u56 Z2856 56),(R Z7454 u30 30),(R u56 Z2856 56),(R u56 Z2856 56)⟩,(R Z4140 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4216,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1138,Z5249,Z1138,Z1138⟩,⟨Z2048,(R Z6136 u30 30),Z2048,Z2048⟩,⟨(R u124 Z2973 124),(R Z7528 u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z277,Z4704,Z277,Z277⟩,⟨(R Z1408 u92 92),Z5398,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2244 43),(R Z6488 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3211,Z7716,Z3211,Z3211⟩⟩,⟨⟨(R u109 Z659 109),Z4863,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1588,(R (R Z5541 u23 23) u87 87),Z1588,Z1588⟩,⟨(R u113 Z2508 113),(R (R Z6823 u68 68) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3517⟩,⟨⟨(R Z983 u87 87),(R Z5133 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1875,Z5742,Z1875,Z1875⟩,⟨(R u113 Z2720 113),(R Z7098 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4369 u23 23) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u56 Z1220 56),Z5276,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2066 56),(R Z6316 u30 30),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7597 u30 30),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z333,(R (R Z4770 u23 23) u87 87),Z333,Z333⟩,⟨(R Z1490 u30 30),Z5431,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2321 109),(R Z6570 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R Z7764 u92 92),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R u80 Z752 80),(R Z5063 u78 78),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5566 u23 23) u87 87),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2527 49),(R Z6863 u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3583⟩,⟨⟨Z1000,(R Z5160 u78 78),Z1000,Z1000⟩,⟨Z1943,Z5778,Z1943,Z1943⟩,⟨Z2780,Z7412,Z2780,Z2780⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R (R Z4400 u23 23) u87 87),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1302,(R (R Z5327 u23 23) u87 87),Z1302,Z1302⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6376,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u45 Z3115 45),(R (R Z7647 u88 88) u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z363,(R (R Z4799 u23 23) u87 87),Z363,Z363⟩,⟨Z1507,Z5476,Z1507,Z1507⟩,⟨(R u45 Z2337 45),Z6624,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3359,(R Z7788 u30 30),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5086 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,Z5624,Z1754,Z1754⟩,⟨(R u49 Z2576 49),Z6944,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3635⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R Z5194 u23 23) u87 87),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z1981,Z5868,Z1981,Z1981⟩,⟨(R (R Z2836 u87 87) u120 120),Z7439,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4514,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1351,Z5366,Z1351,Z1351⟩,⟨(R u43 Z2213 43),Z6436,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7674 u88 88),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z4827,(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨Z1558,(R (R Z5521 u23 23) u87 87),Z1558,Z1558⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6781 u68 68) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3460⟩,⟨⟨Z924,(R (R (R Z5108 u23 23) u78 78) u87 87),Z924,Z924⟩,⟨(R u107 Z1827 107),Z5671,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2664,Z6990,Z2664,Z2664⟩,Z3708⟩,⟨⟨Z1096,(R (R Z5225 u23 23) u87 87),Z1096,Z1096⟩,⟨Z2017,Z6042,Z2017,Z2017⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7458 u30 30),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩,(R Z4156 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4232,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1142 u88 88),Z5253,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2053,Z6148,Z2053,Z2053⟩,⟨Z2979,(R Z7535 u30 30),Z2979,Z2979⟩⟩,⟨⟨Z289,(R Z4752 u78 78),Z289,Z289⟩,⟨(R Z1412 u75 75),Z5411,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u45 Z2301 45),Z6526,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3236 u64 64),Z7730,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z665 u78 78),Z4876,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1604,(R (R Z5545 u23 23) u87 87),Z1604,Z1604⟩,⟨(R u113 Z2512 113),(R (R Z6842 u68 68) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3525⟩,⟨⟨(R Z988 u87 87),(R Z5142 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1888 u68 68) u108 108),Z5754,(R (R Z1888 u68 68) u108 108),(R (R Z1888 u68 68) u108 108)⟩,⟨Z2734,(R Z7139 u30 30),Z2734,Z2734⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4374 u23 23) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1255,Z5284,Z1255,Z1255⟩,⟨Z2076,Z6332,Z2076,Z2076⟩,⟨(R u107 Z3037 107),(R Z7601 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z347 u87 87),Z4775,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1494,Z5437,Z1494,Z1494⟩,⟨(R u109 Z2325 109),(R Z6578 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R Z7771 u30 30),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z5067 u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5572 u23 23) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R Z6872 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3595⟩,⟨⟨Z1004,(R Z5166 u78 78),Z1004,Z1004⟩,⟨Z1964,Z5791,Z1964,Z1964⟩,⟨(R Z2784 u120 120),Z7421,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3875⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4416 u23 23) u87 87),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1307,(R (R Z5332 u23 23) u87 87),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6404 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3134 109),(R (R Z7653 u30 30) u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z372,Z4808,Z372,Z372⟩,⟨Z1514,Z5489,Z1514,Z1514⟩,⟨(R u109 Z2357 109),Z6662,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3378,Z7799,Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5091 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1770,Z5645,Z1770,Z1770⟩,⟨(R u113 Z2603 113),(R Z6962 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3654⟩,⟨⟨(R Z1065 u23 23),Z5198,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1985,(R (R Z5982 u68 68) u88 88),Z1985,Z1985⟩,⟨(R u56 Z2841 56),(R (R Z7444 u30 30) u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4556,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1360,Z5373,Z1360,Z1360⟩,⟨(R u43 Z2221 43),(R Z6452 u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u128 Z3185 128),(R Z7682 u88 88),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R u76 (R u74 Z500 74) 76),Z4840,(R u76 (R u74 Z500 74) 76),(R u76 (R u74 Z500 74) 76)⟩,⟨(R Z1569 u78 78),(R (R Z5525 u23 23) u87 87),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6787 u68 68),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3467⟩,⟨⟨Z932,(R (R (R Z5114 u23 23) u78 78) u87 87),Z932,Z932⟩,⟨Z1837,Z5686,Z1837,Z1837⟩,⟨(R Z2677 u120 120),(R Z7001 u30 30),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3733⟩,⟨⟨Z1102,(R (R Z5229 u23 23) u87 87),Z1102,Z1102⟩,⟨Z2022,(R Z6054 u88 88),Z2022,Z2022⟩,⟨(R u113 Z2924 113),Z7484,(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R Z4170 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4197 u23 23) u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1114,Z5236,Z1114,Z1114⟩,⟨Z2035,Z6072,Z2035,Z2035⟩,⟨Z2946,(R Z7506 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z263,Z4572,Z263,Z263⟩,⟨Z1367,Z5381,Z1367,Z1367⟩,⟨(R u107 Z2232 107),(R Z6464 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u128 Z3197 128),(R Z7693 u92 92),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u43 Z530 43),Z4848,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1575,(R (R Z5532 u23 23) u87 87),Z1575,Z1575⟩,⟨(R u49 Z2490 49),(R Z6800 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3495⟩,⟨⟨(R Z958 u23 23),(R Z5122 u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1856,Z5701,Z1856,Z1856⟩,⟨(R u49 Z2700 49),(R Z7006 u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4260 u23 23) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1147 u88 88),Z5266,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2058,(R Z6302 u88 88),Z2058,Z2058⟩,⟨(R u124 Z2987 124),(R Z7576 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4757 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1435 u60 60),(R (R Z5422 u23 23) u87 87),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 Z2313 109),(R Z6548 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3242 128),(R (R Z7738 u30 30) u92 92),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R (R Z696 u10 10) u30 30),Z4896,(R (R Z696 u10 10) u30 30),(R (R Z696 u10 10) u30 30)⟩,⟨Z1617,(R (R Z5553 u23 23) u87 87),Z1617,Z1617⟩,⟨(R u113 Z2518 113),(R (R Z6849 u30 30) u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3553⟩,⟨⟨Z993,(R Z5151 u78 78),Z993,Z993⟩,⟨Z1913,Z5763,Z1913,Z1913⟩,⟨Z2759,Z7400,Z2759,Z2759⟩,Z3829⟩⟩,⟨⟨⟨Z88,(R (R Z4380 u23 23) u87 87),Z88,Z88⟩,⟨Z1287,Z5297,Z1287,Z1287⟩,⟨Z2086,Z6344,Z2086,Z2086⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z7634 u30 30) u88 88),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4785 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1499,Z5446,Z1499,Z1499⟩,⟨(R u45 Z2330 45),(R Z6588 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3325,(R Z7777 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z813 80),(R Z5076 u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5586 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2553 113),Z6933,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3615⟩,⟨⟨Z1009,(R Z5173 u78 78),Z1009,Z1009⟩,⟨Z1970,Z5830,Z1970,Z1970⟩,⟨(R u56 Z2792 56),(R Z7430 u88 88),(R u56 Z2792 56),(R u56 Z2792 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4476,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1332 u10 10) u30 30),(R (R Z5339 u23 23) u87 87),(R (R Z1332 u10 10) u30 30),(R (R Z1332 u10 10) u30 30)⟩,⟨(R Z2180 u10 10),Z6418,(R Z2180 u10 10),(R Z2180 u10 10)⟩,⟨(R u109 Z3145 109),(R (R Z7658 u30 30) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z383,(R (R Z4816 u23 23) u87 87),Z383,Z383⟩,⟨Z1546,(R (R Z5511 u23 23) u87 87),Z1546,Z1546⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6719 u68 68) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3399,Z7819,Z3399,Z3399⟩⟩,⟨⟨Z905,(R Z5101 u78 78),Z905,Z905⟩,⟨Z1781,Z5658,Z1781,Z1781⟩,⟨(R u113 Z2617 113),(R (R Z6973 u30 30) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3675⟩,⟨⟨Z1078,(R (R Z5208 u23 23) u87 87),Z1078,Z1078⟩,⟨Z1990,(R Z5998 u68 68),Z1990,Z1990⟩,⟨(R u56 Z2850 56),(R Z7449 u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩,(R Z4126 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4204,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1129,Z5246,Z1129,Z1129⟩,⟨Z2044,Z6118,Z2044,Z2044⟩,⟨Z2965,(R (R Z7522 u30 30) u92 92),Z2965,Z2965⟩⟩,⟨⟨Z271,Z4648,Z271,Z271⟩,⟨Z1397,Z5390,Z1397,Z1397⟩,⟨(R u107 Z2238 107),(R Z6478 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3202,(R Z7702 u30 30),Z3202,Z3202⟩⟩,⟨⟨(R u45 Z628 45),Z4859,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1582,(R (R Z5536 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u49 Z2505 49),(R (R (R Z6819 u68 68) u88 88) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3501⟩,⟨⟨Z971,(R Z5130 u78 78),Z971,Z971⟩,⟨Z1864,Z5727,Z1864,Z1864⟩,⟨(R u113 Z2714 113),Z7024,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4340,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u56 Z1217 56),Z5270,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2063 56),(R Z6310 u92 92),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u43 Z3011 43),(R (R Z7588 u30 30) u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4766 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1466,(R (R Z5426 u23 23) u87 87),Z1466,Z1466⟩,⟨(R u109 Z2317 109),(R Z6562 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3263,(R Z7746 u92 92),Z3263,Z3263⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5059 u23 23) u78 78) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1623 u87 87),(R (R Z5560 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2524 49),(R (R Z6853 u30 30) u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3572⟩,⟨⟨Z997,(R Z5157 u78 78),Z997,Z997⟩,⟨(R u109 Z1930 109),Z5772,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2777,Z7406,Z2777,Z2777⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4392 u23 23) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1296,Z5306,Z1296,Z1296⟩,⟨(R Z2099 u120 120),(R Z6366 u30 30),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3105,(R (R (R Z7643 u30 30) u88 88) u92 92),Z3105,Z3105⟩⟩,⟨⟨Z357,Z4794,Z357,Z357⟩,⟨Z1504,Z5453,Z1504,Z1504⟩,⟨(R u45 Z2334 45),Z6608,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3352,(R Z7783 u30 30),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R Z5081 u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5597,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6937 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3619⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z5182 u78 78),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1976,Z5855,Z1976,Z1976⟩,⟨Z2830,Z7436,Z2830,Z2830⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4496,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1342,Z5358,Z1342,Z1342⟩,⟨(R Z2202 u108 108),Z6428,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨Z3153,(R Z7667 u88 88),Z3153,Z3153⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4821 u23 23) u87 87),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1552,(R (R Z5516 u23 23) u87 87),Z1552,Z1552⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6739 u30 30) u68 68),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3455,Z7843,Z3455,Z3455⟩⟩,⟨⟨Z921,(R (R (R Z5105 u23 23) u78 78) u87 87),Z921,Z921⟩,⟨(R u107 Z1815 107),Z5664,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2652 u60 60),(R Z6982 u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3684⟩,⟨⟨Z1093,(R (R Z5222 u23 23) u87 87),Z1093,Z1093⟩,⟨Z1994,(R Z6012 u68 68),Z1994,Z1994⟩,⟨(R u56 Z2859 56),(R Z7455 u30 30),(R u56 Z2859 56),(R u56 Z2859 56)⟩,(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4218,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1139,Z5250,Z1139,Z1139⟩,⟨Z2049,Z6138,Z2049,Z2049⟩,⟨(R u124 Z2975 124),(R Z7529 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z283,Z4708,Z283,Z283⟩,⟨(R (R Z1409 u75 75) u92 92),Z5402,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u43 Z2247 43),(R Z6494 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3232 u64 64),Z7721,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4866,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1591,(R (R Z5542 u23 23) u87 87),Z1591,Z1591⟩,⟨(R u113 Z2509 113),(R (R Z6824 u68 68) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3519⟩,⟨⟨(R Z984 u87 87),(R Z5136 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1884 u108 108),Z5745,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u113 Z2725 113),(R (R Z7109 u30 30) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4370 u23 23) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u56 Z1221 56),Z5277,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2067,Z6320,Z2067,Z2067⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7598 u30 30),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z335,Z4771,Z335,Z335⟩,⟨(R Z1491 u30 30),Z5433,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2322 109),(R Z6572 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7766 u92 92),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R u80 Z753 80),(R Z5064 u78 78),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5567 u23 23) u87 87),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2529 49),(R Z6869 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3585⟩,⟨⟨Z1001,(R Z5163 u78 78),Z1001,Z1001⟩,⟨Z1955,Z5781,Z1955,Z1955⟩,⟨(R Z2781 u120 120),(R Z7413 u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3868⟩⟩,⟨⟨⟨Z160,(R (R Z4402 u23 23) u87 87),Z160,Z160⟩,⟨Z1304,(R (R Z5328 u23 23) u87 87),Z1304,Z1304⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6380,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u45 Z3117 45),(R (R Z7648 u88 88) u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z365,Z4801,Z365,Z365⟩,⟨Z1509,Z5480,Z1509,Z1509⟩,⟨(R u45 Z2338 45),Z6648,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3372,(R Z7791 u30 30),Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5087 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1756,Z5627,Z1756,Z1756⟩,⟨(R u49 Z2579 49),(R Z6959 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3639⟩,⟨⟨Z1042,Z5195,Z1042,Z1042⟩,⟨Z1982,(R Z5960 u68 68),Z1982,Z1982⟩,⟨(R (R Z2837 u87 87) u120 120),Z7440,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩,(R (R Z3993 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4516,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u74 Z1352 74),Z5368,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u43 Z2214 43),Z6438,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7675 u88 88),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u76 (R u74 Z489 74) 76),Z4837,(R u76 (R u74 Z489 74) 76),(R u76 (R u74 Z489 74) 76)⟩,⟨Z1563,(R (R Z5522 u23 23) u87 87),Z1563,Z1563⟩,⟨Z2435,(R Z6782 u68 68),Z2435,Z2435⟩,Z3462⟩,⟨⟨Z927,(R (R (R Z5109 u23 23) u78 78) u87 87),Z927,Z927⟩,⟨(R u107 Z1828 107),Z5675,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2668 124),(R (R Z6992 u30 30) u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3710⟩,⟨⟨Z1098,(R (R Z5226 u23 23) u87 87),Z1098,Z1098⟩,⟨Z2018,Z6044,Z2018,Z2018⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7459 u30 30),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩,(R Z4162 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4236,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1143 u88 88),Z5257,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2054,Z6156,Z2054,Z2054⟩,⟨(R u124 Z2983 124),(R Z7567 u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z292,(R Z4753 u78 78),Z292,Z292⟩,⟨Z1414,(R (R Z5418 u23 23) u87 87),Z1414,Z1414⟩,⟨(R u45 Z2309 45),Z6528,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3237,(R (R Z7733 u30 30) u92 92),Z3237,Z3237⟩⟩,⟨⟨(R (R (R Z692 u10 10) u16 16) u30 30),Z4878,(R (R (R Z692 u10 10) u16 16) u30 30),(R (R (R Z692 u10 10) u16 16) u30 30)⟩,⟨Z1605,(R (R Z5546 u23 23) u87 87),Z1605,Z1605⟩,⟨(R u113 Z2513 113),(R (R Z6843 u68 68) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3545⟩,⟨⟨Z989,(R Z5143 u78 78),Z989,Z989⟩,⟨(R (R Z1889 u68 68) u108 108),Z5755,(R (R Z1889 u68 68) u108 108),(R (R Z1889 u68 68) u108 108)⟩,⟨(R u56 Z2748 56),(R Z7140 u30 30),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4376 u23 23) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1276,Z5285,Z1276,Z1276⟩,⟨Z2077,Z6334,Z2077,Z2077⟩,⟨(R u107 Z3041 107),(R Z7602 u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z348,Z4776,Z348,Z348⟩,⟨Z1495,Z5438,Z1495,Z1495⟩,⟨(R u109 Z2326 109),(R Z6580 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 (R Z3314 u120 120) 128),(R Z7772 u30 30),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z5068 u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5575 u23 23) u87 87),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2549 113),(R Z6889 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3596⟩,⟨⟨Z1005,(R Z5167 u78 78),Z1005,Z1005⟩,⟨Z1965,Z5796,Z1965,Z1965⟩,⟨Z2785,(R Z7423 u88 88),Z2785,Z2785⟩,Z3876⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4420 u23 23) u87 87),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1309,(R (R Z5333 u23 23) u87 87),Z1309,Z1309⟩,⟨Z2155,Z6406,Z2155,Z2155⟩,⟨(R u109 Z3137 109),(R (R Z7654 u30 30) u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z377 u16 16),Z4812,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1515,Z5498,Z1515,Z1515⟩,⟨(R u109 Z2360 109),Z6690,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3380,Z7804,Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5093 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1771,Z5646,Z1771,Z1771⟩,⟨(R u113 Z2604 113),Z6967,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3656⟩,⟨⟨Z1067,Z5200,Z1067,Z1067⟩,⟨Z1986,(R (R Z5984 u68 68) u88 88),Z1986,Z1986⟩,⟨(R u56 Z2843 56),(R Z7445 u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z4032⟩⟩,⟨⟨⟨Z247,Z4560,Z247,Z247⟩,⟨Z1361,Z5374,Z1361,Z1361⟩,⟨(R u43 Z2222 43),(R (R Z6456 u88 88) u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 Z3186 128),(R Z7683 u88 88),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R u76 (R u74 Z501 74) 76),Z4841,(R u76 (R u74 Z501 74) 76),(R u76 (R u74 Z501 74) 76)⟩,⟨(R Z1570 u78 78),(R (R Z5526 u23 23) u87 87),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6788 u68 68),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3488⟩,⟨⟨Z933,(R Z5115 u78 78),Z933,Z933⟩,⟨Z1841,Z5692,Z1841,Z1841⟩,⟨Z2681,(R Z7002 u30 30),Z2681,Z2681⟩,Z3735⟩,⟨⟨Z1105,(R (R Z5230 u23 23) u87 87),Z1105,Z1105⟩,⟨Z2028,(R Z6056 u88 88),Z2028,Z2028⟩,⟨(R u113 Z2928 113),Z7486,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4172 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4199 u23 23) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1126,Z5239,Z1126,Z1126⟩,⟨Z2038,Z6086,Z2038,Z2038⟩,⟨Z2952,(R Z7507 u88 88),Z2952,Z2952⟩⟩,⟨⟨Z267,Z4584,Z267,Z267⟩,⟨Z1371,Z5382,Z1371,Z1371⟩,⟨(R u107 Z2233 107),(R Z6470 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 Z3198 128),(R Z7694 u92 92),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u43 Z531 43),Z4849,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1576,(R (R Z5533 u23 23) u87 87),Z1576,Z1576⟩,⟨(R u49 Z2491 49),(R Z6801 u68 68),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3496⟩,⟨⟨(R Z959 u23 23),(R Z5126 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1858,Z5712,Z1858,Z1858⟩,⟨(R u113 Z2708 113),(R Z7007 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4274,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u56 Z1214 56),Z5267,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 Z2059 56),(R Z6304 u88 88),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u124 Z2988 124),(R Z7578 u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4758 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z5423 u23 23) u87 87),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2314 109),(R Z6552 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 Z3244 128),(R (R Z7739 u30 30) u92 92),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R (R (R Z697 u10 10) u16 16) u30 30),Z4897,(R (R (R Z697 u10 10) u16 16) u30 30),(R (R (R Z697 u10 10) u16 16) u30 30)⟩,⟨(R Z1619 u87 87),(R (R Z5554 u23 23) u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2519 113),(R (R Z6850 u30 30) u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3555⟩,⟨⟨Z994,(R Z5152 u78 78),Z994,Z994⟩,⟨(R u109 Z1918 109),Z5766,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2768,(R Z7401 u92 92),Z2768,Z2768⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4382 u23 23) u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1290,Z5298,Z1290,Z1290⟩,⟨Z2088,Z6350,Z2088,Z2088⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7635 u88 88),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z353,Z4788,Z353,Z353⟩,⟨Z1500,Z5447,Z1500,Z1500⟩,⟨(R u45 Z2331 45),(R Z6590 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3328,(R Z7778 u30 30),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z5077 u78 78),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5587,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6934 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3616⟩,⟨⟨Z1019,(R Z5176 u78 78),Z1019,Z1019⟩,⟨Z1972,Z5831,Z1972,Z1972⟩,⟨(R u56 Z2793 56),(R Z7432 u88 88),(R u56 Z2793 56),(R u56 Z2793 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4484,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1338,Z5352,Z1338,Z1338⟩,⟨(R u74 Z2199 74),Z6422,(R u74 Z2199 74),(R u74 Z2199 74)⟩,⟨(R u109 Z3147 109),(R Z7661 u88 88),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4817 u23 23) u87 87),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1547,(R (R Z5512 u23 23) u87 87),Z1547,Z1547⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6722 u30 30) u68 68),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3451,Z7833,Z3451,Z3451⟩⟩,⟨⟨Z906,(R (R (R Z5102 u23 23) u78 78) u87 87),Z906,Z906⟩,⟨Z1782,Z5661,Z1782,Z1782⟩,⟨Z2626,(R Z6976 u88 88),Z2626,Z2626⟩,Z3677⟩,⟨⟨(R Z1089 u87 87),Z5209,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1991,(R Z6000 u68 68),Z1991,Z1991⟩,⟨(R u56 Z2852 56),(R Z7450 u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩,(R (R (R Z4134 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4206,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1130,Z5247,Z1130,Z1130⟩,⟨Z2046,(R Z6124 u88 88),Z2046,Z2046⟩,⟨(R Z2968 u60 60),(R Z7525 u92 92),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z273,Z4676,Z273,Z273⟩,⟨Z1404,Z5392,Z1404,Z1404⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u108 108),(R Z6480 u88 88),(R (R u107 (R Z2241 u75 75) 107) u108 108),(R (R u107 (R Z2241 u75 75) 107) u108 108)⟩,⟨Z3204,(R Z7703 u30 30),Z3204,Z3204⟩⟩,⟨⟨(R u45 Z634 45),Z4860,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1584,(R (R Z5537 u23 23) u87 87),Z1584,Z1584⟩,⟨(R u113 Z2506 113),(R (R (R Z6820 u30 30) u68 68) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3503⟩,⟨⟨Z972,(R Z5131 u78 78),Z972,Z972⟩,⟨Z1866,Z5731,Z1866,Z1866⟩,⟨(R u113 Z2718 113),Z7032,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4350,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1218,Z5271,Z1218,Z1218⟩,⟨Z2064,(R Z6312 u92 92),Z2064,Z2064⟩,⟨(R u43 Z3016 43),(R Z7593 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z330,(R Z4767 u78 78),Z330,Z330⟩,⟨Z1477,(R (R Z5429 u23 23) u87 87),Z1477,Z1477⟩,⟨(R u109 Z2319 109),(R Z6564 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7752 u92 92),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R Z748 u16 16),(R Z5060 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1625,(R (R Z5561 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u49 Z2525 49),(R Z6857 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3581⟩,⟨⟨Z998,(R Z5158 u78 78),Z998,Z998⟩,⟨(R u109 Z1931 109),Z5773,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2778,Z7409,Z2778,Z2778⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4396 u23 23) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1299,(R (R Z5313 u23 23) u87 87),Z1299,Z1299⟩,⟨(R Z2100 u120 120),(R Z6368 u30 30),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u45 Z3108 45),(R (R Z7644 u88 88) u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z359,Z4797,Z359,Z359⟩,⟨Z1505,Z5463,Z1505,Z1505⟩,⟨(R u45 Z2335 45),Z6616,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3353,(R Z7784 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5082 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1731,Z5603,Z1731,Z1731⟩,⟨(R u113 Z2558 113),Z6940,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3620⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z5185 u78 78),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1979,Z5856,Z1979,Z1979⟩,⟨(R Z2834 u120 120),Z7437,(R Z2834 u120 120),(R Z2834 u120 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4508,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u74 Z1343 74),Z5362,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u43 Z2210 43),Z6430,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3158,(R Z7668 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z4824 u23 23) u87 87),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1554,(R (R Z5519 u23 23) u87 87),Z1554,Z1554⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6742 u68 68),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3456⟩,⟨⟨Z922,(R (R (R Z5106 u23 23) u78 78) u87 87),Z922,Z922⟩,⟨(R u107 Z1818 107),Z5666,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2662 124),(R Z6983 u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3686⟩,⟨⟨(R Z1094 u87 87),(R (R Z5223 u23 23) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1995,(R Z6016 u68 68),Z1995,Z1995⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7456 u30 30),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,(R Z4144 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4220,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1140,Z5251,Z1140,Z1140⟩,⟨Z2051,Z6140,Z2051,Z2051⟩,⟨(R u124 Z2976 124),(R Z7533 u30 30),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z285,Z4732,Z285,Z285⟩,⟨(R (R Z1410 u75 75) u92 92),Z5407,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u45 Z2299 45),(R Z6496 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3234 u64 64),Z7725,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4867,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1593 u23 23),(R (R Z5543 u23 23) u87 87),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u113 Z2510 113),(R Z6833 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3521⟩,⟨⟨(R Z985 u87 87),(R Z5137 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1885 u68 68) u108 108),Z5746,(R (R Z1885 u68 68) u108 108),(R (R Z1885 u68 68) u108 108)⟩,⟨(R u113 Z2726 113),(R Z7112 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4371 u23 23) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1222 u23 23),Z5278,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u56 Z2068 56),Z6326,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7599 u30 30),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z341,Z4772,Z341,Z341⟩,⟨Z1492,Z5434,Z1492,Z1492⟩,⟨(R u109 Z2323 109),(R Z6574 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z7769 u30 30),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R u80 Z758 80),(R Z5065 u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5570 u23 23) u87 87),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2530 49),(R Z6870 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3589⟩,⟨⟨Z1002,(R Z5164 u78 78),Z1002,Z1002⟩,⟨Z1956,Z5782,Z1956,Z1956⟩,⟨(R Z2782 u120 120),(R Z7414 u30 30),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3873⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4404 u23 23) u87 87),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1305,(R (R Z5329 u23 23) u87 87),Z1305,Z1305⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6388,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u45 Z3119 45),(R (R Z7650 u88 88) u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z366,Z4804,Z366,Z366⟩,⟨Z1510,Z5483,Z1510,Z1510⟩,⟨(R u45 Z2339 45),Z6658,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3373,(R Z7792 u30 30),Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1768,Z5631,Z1768,Z1768⟩,⟨(R u49 Z2588 49),Z6960,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3641⟩,⟨⟨(R Z1063 u23 23),Z5196,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1983,(R Z5972 u68 68),Z1983,Z1983⟩,⟨(R (R Z2838 u87 87) u120 120),Z7441,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩,(R (R Z3996 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4534,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u74 Z1353 74),Z5371,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u43 Z2217 43),Z6442,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7678 u88 88),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u74 Z495 74),Z4838,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R Z1566 u78 78),(R (R Z5523 u23 23) u87 87),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R Z2456 u64 64),(R (R Z6783 u68 68) u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3464⟩,⟨⟨Z930,(R (R (R Z5110 u23 23) u78 78) u87 87),Z930,Z930⟩,⟨(R u107 Z1830 107),Z5679,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u124 Z2669 124),(R Z6997 u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3713⟩,⟨⟨Z1099,(R (R Z5227 u23 23) u87 87),Z1099,Z1099⟩,⟨Z2020,Z6050,Z2020,Z2020⟩,⟨(R (R u56 Z2866 56) u64 64),Z7466,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩,(R Z4166 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4246,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1144 u88 88),Z5258,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u56 Z2055 56),Z6296,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u124 Z2984 124),(R (R Z7568 u88 88) u92 92),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1415,(R (R Z5419 u23 23) u87 87),Z1415,Z1415⟩,⟨(R u45 Z2310 45),(R (R Z6534 u30 30) u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3238 128),(R (R Z7735 u30 30) u92 92),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨(R (R Z693 u10 10) u16 16),Z4882,(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,⟨Z1610,(R (R Z5549 u23 23) u87 87),Z1610,Z1610⟩,⟨(R u113 Z2515 113),(R (R Z6844 u68 68) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3546⟩,⟨⟨Z990,(R Z5146 u78 78),Z990,Z990⟩,⟨Z1890,Z5756,Z1890,Z1890⟩,⟨(R u56 Z2749 56),(R Z7141 u30 30),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4377 u23 23) u87 87),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1278,Z5287,Z1278,Z1278⟩,⟨Z2079,Z6336,Z2079,Z2079⟩,⟨(R u107 Z3042 107),(R Z7603 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z349 u87 87),Z4777,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1496,Z5442,Z1496,Z1496⟩,⟨(R u109 Z2327 109),(R Z6582 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3318,(R Z7773 u30 30),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z5071 u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u80 Z1654 80),(R (R Z5576 u23 23) u87 87),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u113 Z2550 113),(R Z6892 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3609⟩,⟨⟨Z1006,(R Z5170 u78 78),Z1006,Z1006⟩,⟨Z1966,Z5797,Z1966,Z1966⟩,⟨(R Z2786 u120 120),(R (R Z7424 u88 88) u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3877⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4468,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1311,(R (R Z5334 u23 23) u87 87),Z1311,Z1311⟩,⟨Z2176,(R Z6410 u92 92),Z2176,Z2176⟩,⟨(R u109 Z3139 109),(R (R Z7655 u30 30) u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4813 u23 23) u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1516,Z5502,Z1516,Z1516⟩,⟨(R u109 Z2361 109),Z6692,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3382,Z7805,Z3382,Z3382⟩⟩,⟨⟨Z883,(R Z5094 u78 78),Z883,Z883⟩,⟨Z1774,Z5653,Z1774,Z1774⟩,⟨(R u113 Z2605 113),Z6969,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3665⟩,⟨⟨(R Z1068 u23 23),Z5201,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1987,(R (R Z5992 u68 68) u92 92),Z1987,Z1987⟩,⟨(R u56 Z2844 56),(R Z7446 u92 92),(R u56 Z2844 56),(R u56 Z2844 56)⟩,Z4044⟩⟩,⟨⟨⟨Z249,Z4562,Z249,Z249⟩,⟨Z1362,Z5376,Z1362,Z1362⟩,⟨(R u43 Z2223 43),(R (R Z6458 u30 30) u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u128 Z3188 128),(R (R Z7688 u30 30) u92 92),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R u74 Z505 74),Z4842,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R Z1571 u78 78),(R (R Z5527 u23 23) u87 87),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6794 u68 68) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3489⟩,⟨⟨Z934,(R Z5116 u78 78),Z934,Z934⟩,⟨Z1849,Z5693,Z1849,Z1849⟩,⟨(R u49 Z2688 49),(R Z7003 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3739⟩,⟨⟨Z1107,(R (R Z5233 u23 23) u87 87),Z1107,Z1107⟩,⟨Z2029,(R Z6064 u92 92),Z2029,Z2029⟩,⟨(R u113 Z2934 113),(R Z7492 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4184 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4200 u23 23) u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1127,Z5241,Z1127,Z1127⟩,⟨Z2041,Z6088,Z2041,Z2041⟩,⟨Z2963,(R Z7512 u92 92),Z2963,Z2963⟩⟩,⟨⟨Z268,Z4588,Z268,Z268⟩,⟨Z1378,Z5383,Z1378,Z1378⟩,⟨(R u107 Z2235 107),(R Z6474 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u128 Z3199 128),(R Z7697 u30 30),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z618,Z4852,Z618,Z618⟩,⟨Z1578,(R (R Z5534 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u49 Z2495 49),(R (R Z6809 u30 30) u68 68),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3498⟩,⟨⟨Z960,(R Z5127 u78 78),Z960,Z960⟩,⟨Z1860,Z5716,Z1860,Z1860⟩,⟨(R u113 Z2712 113),Z7010,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4318,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1215,Z5268,Z1215,Z1215⟩,⟨Z2060,Z6306,Z2060,Z2060⟩,⟨Z2997,Z7584,Z2997,Z2997⟩⟩,⟨⟨Z300,(R Z4761 u78 78),Z300,Z300⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R Z5424 u23 23) u87 87),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u109 Z2315 109),(R Z6554 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3246 128),(R Z7742 u92 92),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z724,Z4903,Z724,Z724⟩,⟨Z1621,(R (R Z5558 u23 23) u87 87),Z1621,Z1621⟩,⟨(R u113 Z2521 113),(R (R Z6851 u30 30) u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3557⟩,⟨⟨Z995,(R Z5155 u78 78),Z995,Z995⟩,⟨(R u109 Z1924 109),Z5767,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2769,(R Z7402 u30 30),Z2769,Z2769⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4384 u23 23) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1292,Z5301,Z1292,Z1292⟩,⟨Z2090,(R Z6356 u88 88),Z2090,Z2090⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7639 u88 88),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z354,Z4791,Z354,Z354⟩,⟨Z1501,Z5448,Z1501,Z1501⟩,⟨(R u45 Z2332 45),(R Z6592 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3337,(R Z7779 u30 30),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z5078 u78 78),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5588,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2555 113),Z6935,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3617⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R Z5177 u78 78),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1973,Z5845,Z1973,Z1973⟩,⟨(R u56 Z2795 56),(R Z7434 u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4492,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u74 Z1339 74),Z5353,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u74 Z2200 74),Z6424,(R u74 Z2200 74),(R u74 Z2200 74)⟩,⟨(R u109 Z3150 109),(R Z7664 u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4818 u23 23) u87 87),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1549,(R (R Z5513 u23 23) u87 87),Z1549,Z1549⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6725 u68 68),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3452,Z7834,Z3452,Z3452⟩⟩,⟨⟨Z907,(R (R (R Z5103 u23 23) u78 78) u87 87),Z907,Z907⟩,⟨Z1784,Z5662,Z1784,Z1784⟩,⟨Z2628,(R Z6978 u88 88),Z2628,Z2628⟩,Z3680⟩,⟨⟨(R Z1090 u87 87),Z5211,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1992,(R Z6006 u68 68),Z1992,Z1992⟩,⟨(R u56 Z2853 56),(R Z7451 u92 92),(R u56 Z2853 56),(R u56 Z2853 56)⟩,(R (R (R Z4136 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4208,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1131,Z5248,Z1131,Z1131⟩,⟨Z2047,(R Z6134 u30 30),Z2047,Z2047⟩,⟨(R Z2970 u60 60),(R Z7526 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z276,Z4692,Z276,Z276⟩,⟨(R (R Z1407 u75 75) u92 92),Z5396,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u43 Z2243 43),(R Z6482 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3209,Z7708,Z3209,Z3209⟩⟩,⟨⟨(R u109 Z657 109),Z4861,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1585,(R (R Z5540 u23 23) u87 87),Z1585,Z1585⟩,⟨(R u113 Z2507 113),(R (R Z6822 u68 68) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3505⟩,⟨⟨Z982,(R Z5132 u78 78),Z982,Z982⟩,⟨Z1869,Z5741,Z1869,Z1869⟩,⟨(R u113 Z2719 113),Z7071,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4364,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u56 Z1219 56),Z5275,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2065 56),(R Z6314 u30 30),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u43 Z3018 43),(R Z7595 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z331,Z4768,Z331,Z331⟩,⟨(R Z1489 u30 30),(R (R Z5430 u23 23) u87 87),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2320 109),(R Z6569 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7754 u92 92),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R Z749 u16 16),(R Z5061 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1630,(R (R Z5565 u23 23) u87 87),Z1630,Z1630⟩,⟨(R u49 Z2526 49),(R Z6859 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3582⟩,⟨⟨Z999,(R Z5159 u78 78),Z999,Z999⟩,⟨Z1939,Z5774,Z1939,Z1939⟩,⟨Z2779,(R Z7411 u88 88),Z2779,Z2779⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4398 u23 23) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1301,Z5314,Z1301,Z1301⟩,⟨(R Z2101 u120 120),Z6372,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u45 Z3111 45),(R (R Z7646 u88 88) u92 92),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z360,Z4798,Z360,Z360⟩,⟨Z1506,Z5474,Z1506,Z1506⟩,⟨(R u45 Z2336 45),Z6620,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3357,(R Z7787 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5083 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1742,Z5607,Z1742,Z1742⟩,⟨Z2575,Z6942,Z2575,Z2575⟩,Z3633⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R Z5186 u78 78),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z1980,Z5862,Z1980,Z1980⟩,⟨(R (R Z2835 u87 87) u120 120),Z7438,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4512,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u74 Z1350 74),Z5363,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u43 Z2212 43),Z6434,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3179 u64 64),(R Z7673 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4825 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1556,(R (R Z5520 u23 23) u87 87),Z1556,Z1556⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6779 u68 68),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3458⟩,⟨⟨Z923,(R (R (R Z5107 u23 23) u78 78) u87 87),Z923,Z923⟩,⟨(R u107 Z1819 107),Z5667,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2663 124),Z6988,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3688⟩,⟨⟨Z1095,(R (R Z5224 u23 23) u87 87),Z1095,Z1095⟩,⟨Z2006,(R Z6024 u68 68),Z2006,Z2006⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7457 u30 30),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩,(R Z4152 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4224,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1141,Z5252,Z1141,Z1141⟩,⟨(R u56 Z2052 56),Z6144,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2978,(R Z7534 u30 30),Z2978,Z2978⟩⟩,⟨⟨Z286,(R Z4751 u78 78),Z286,Z286⟩,⟨(R (R Z1411 u75 75) u92 92),Z5410,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u45 Z2300 45),(R Z6500 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3235 u64 64),Z7728,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4875,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1599,(R (R Z5544 u23 23) u87 87),Z1599,Z1599⟩,⟨(R u113 Z2511 113),(R (R (R Z6839 u30 30) u68 68) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3524⟩,⟨⟨Z986,(R Z5138 u78 78),Z986,Z986⟩,⟨(R (R Z1887 u68 68) u108 108),Z5753,(R (R Z1887 u68 68) u108 108),(R (R Z1887 u68 68) u108 108)⟩,⟨Z2731,Z7126,Z2731,Z2731⟩,Z3800⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4372 u23 23) u87 87),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1254,Z5280,Z1254,Z1254⟩,⟨(R u56 Z2069 56),Z6328,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7600 u30 30),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z344,Z4774,Z344,Z344⟩,⟨Z1493,Z5435,Z1493,Z1493⟩,⟨(R u109 Z2324 109),(R Z6576 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3306 128),(R Z7770 u30 30),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R Z776 u75 75),(R Z5066 u78 78),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5571 u23 23) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2531 49),(R Z6871 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3591⟩,⟨⟨Z1003,(R Z5165 u78 78),Z1003,Z1003⟩,⟨Z1962,Z5789,Z1962,Z1962⟩,⟨(R Z2783 u120 120),Z7419,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3874⟩⟩,⟨⟨⟨Z164,(R (R Z4414 u23 23) u87 87),Z164,Z164⟩,⟨Z1306,(R (R Z5330 u23 23) u87 87),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6402 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u45 Z3121 45),(R (R Z7652 u30 30) u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z369,Z4806,Z369,Z369⟩,⟨Z1513,Z5487,Z1513,Z1513⟩,⟨(R u109 Z2356 109),Z6660,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3375,Z7797,Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5090 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1769,Z5638,Z1769,Z1769⟩,⟨(R u113 Z2602 113),(R Z6961 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3653⟩,⟨⟨(R Z1064 u23 23),Z5197,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1984,(R Z5978 u68 68),Z1984,Z1984⟩,⟨(R Z2839 u87 87),Z7442,(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z4004⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4554,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1355 u92 92),Z5372,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2218 43),Z6444,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7679 u88 88),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u76 (R u74 Z499 74) 76),Z4839,(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨(R Z1568 u78 78),(R (R Z5524 u23 23) u87 87),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R Z2457 u16 16),(R (R Z6784 u30 30) u68 68),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3465⟩,⟨⟨Z931,(R (R (R Z5113 u23 23) u78 78) u87 87),Z931,Z931⟩,⟨Z1833,Z5682,Z1833,Z1833⟩,⟨(R u124 Z2674 124),(R Z6999 u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3719⟩,⟨⟨Z1101,(R (R Z5228 u23 23) u87 87),Z1101,Z1101⟩,⟨Z2021,Z6052,Z2021,Z2021⟩,⟨(R u49 Z2902 49),Z7477,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4168 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4248,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1145 u88 88),Z5259,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2056,Z6298,Z2056,Z2056⟩,⟨(R u124 Z2985 124),(R (R Z7569 u30 30) u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4755 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1418,(R (R Z5420 u23 23) u87 87),Z1418,Z1418⟩,⟨(R u45 Z2311 45),(R (R Z6536 u30 30) u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3239 128),(R (R Z7736 u30 30) u92 92),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u30 30),Z4884,(R (R (R Z694 u10 10) u16 16) u30 30),(R (R (R Z694 u10 10) u16 16) u30 30)⟩,⟨Z1611,(R (R Z5550 u23 23) u87 87),Z1611,Z1611⟩,⟨(R u113 Z2516 113),(R (R Z6846 u68 68) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3547⟩,⟨⟨Z991,(R Z5147 u78 78),Z991,Z991⟩,⟨(R u45 Z1892 45),Z5759,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2750 56),Z7160,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3826⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4378 u23 23) u87 87),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1281,Z5291,Z1281,Z1281⟩,⟨Z2080,Z6340,Z2080,Z2080⟩,⟨(R u107 Z3044 107),Z7628,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z350 u87 87),Z4782,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1497,Z5444,Z1497,Z1497⟩,⟨(R u109 Z2328 109),(R Z6584 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3320,(R Z7774 u30 30),Z3320,Z3320⟩⟩,⟨⟨(R u80 Z811 80),(R Z5072 u78 78),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u128 (R u80 Z1661 80) 128),(R (R Z5579 u23 23) u87 87),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u113 Z2551 113),Z6895,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3613⟩,⟨⟨Z1007,(R Z5171 u78 78),Z1007,Z1007⟩,⟨Z1967,Z5810,Z1967,Z1967⟩,⟨Z2787,(R (R Z7425 u30 30) u88 88),Z2787,Z2787⟩,Z3878⟩⟩,⟨⟨⟨Z194,Z4470,Z194,Z194⟩,⟨Z1316,(R (R Z5335 u23 23) u87 87),Z1316,Z1316⟩,⟨(R Z2177 u10 10),(R Z6414 u30 30),(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨(R u109 Z3141 109),(R (R Z7656 u30 30) u88 88),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4814 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1517,(R (R Z5509 u23 23) u87 87),Z1517,Z1517⟩,⟨(R u109 Z2363 109),Z6696,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3392,Z7809,Z3392,Z3392⟩⟩,⟨⟨Z894,(R Z5095 u78 78),Z894,Z894⟩,⟨Z1779,Z5654,Z1779,Z1779⟩,⟨(R u113 Z2613 113),(R Z6971 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3668⟩,⟨⟨Z1076,Z5203,Z1076,Z1076⟩,⟨Z1988,(R (R Z5994 u30 30) u68 68),Z1988,Z1988⟩,⟨(R u56 Z2846 56),(R Z7447 u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩,Z4048⟩⟩,⟨⟨⟨Z261,Z4568,Z261,Z261⟩,⟨Z1365,Z5377,Z1365,Z1365⟩,⟨(R u43 Z2224 43),(R (R Z6460 u30 30) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3193,(R Z7689 u92 92),Z3193,Z3193⟩⟩,⟨⟨(R (R u74 Z510 74) u78 78),Z4844,(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,⟨Z1572,(R (R Z5530 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z6796 u68 68) u92 92),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3491⟩,⟨⟨Z936,(R Z5117 u78 78),Z936,Z936⟩,⟨Z1850,Z5697,Z1850,Z1850⟩,⟨(R u49 Z2693 49),(R Z7004 u30 30),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3756⟩,⟨⟨Z1108,(R (R Z5234 u23 23) u87 87),Z1108,Z1108⟩,⟨Z2032,(R Z6066 u30 30),Z2032,Z2032⟩,⟨(R u113 Z2937 113),(R (R Z7502 u88 88) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R Z4188 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29550 ok29550)
