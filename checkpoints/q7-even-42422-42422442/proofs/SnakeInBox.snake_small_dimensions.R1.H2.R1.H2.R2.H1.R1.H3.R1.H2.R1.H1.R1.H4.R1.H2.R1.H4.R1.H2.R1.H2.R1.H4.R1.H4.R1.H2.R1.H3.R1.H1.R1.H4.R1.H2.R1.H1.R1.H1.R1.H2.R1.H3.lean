import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s23818 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 7084261376612771282968) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7852154901) (lf 2097375) (lf 7852154901) (lf 7852154901)) (node (lf 6510288981) (lf 129755526299716) (lf 6510288981) (lf 6510288981)) (lf 141304291786976)) (node (node (lf 12013723795) (lf 8855274911780210950174) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 93467615510536) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 7674728330355460833316) (lf 1990887) (lf 1990887)) (lf 3440975)) (node (node (lf 303139) (lf 131949449314348) (lf 303139) (lf 303139)) (node (lf 14295834821) (lf 8560027918612425900046) (lf 14295834821) (lf 14295834821)) (node (lf 16846282987) (lf 855785096081817648) (lf 16846282987) (lf 16846282987)) (lf 1597456)) (node (node (lf 128655344099490) (lf 113263120072776) (lf 128655344099490) (lf 128655344099490)) (node (lf 8191291231262545068174) (lf 127554355527716) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 8781587031169715273788) (lf 16577896691) (lf 16577896691)) (lf 16107462768))) (node (node (node (lf 2617368583) (lf 100065759117336) (lf 2617368583) (lf 2617368583)) (node (lf 101717107859607) (lf 1099000915631702052) (lf 101717107859607) (lf 101717107859607)) (node (lf 778333) (lf 17181818990) (lf 778333) (lf 778333)) (lf 3375377)) (node (node (lf 12282175639) (lf 10604183582) (lf 12282175639) (lf 12282175639)) (node (lf 12953575607) (lf 7231862342004387381256) (lf 12953575607) (lf 12953575607)) (node (lf 15906709733) (lf 6936768496512700645414) (lf 15906709733) (lf 15906709733)) (lf 3490145)) (node (node (lf 10847144912192639614982) (lf 113261912113206) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874311) (lf 90169885884436) (lf 57729796874311) (lf 57729796874311)) (node (lf 140203907735787) (lf 1153029268558086192) (lf 140203907735787) (lf 140203907735787)) (lf 1080953531370700830)) (node (node (lf 16040468651) (lf 131955623329876) (lf 16040468651) (lf 16040468651)) (node (lf 15101206735) (lf 103365502009386) (lf 15101206735) (lf 15101206735)) (node (lf 2023543) (lf 8707908152260916215888) (lf 2023543) (lf 2023543)) (lf 837756396002066448))) (node (node (node (lf 79791760605869319544422404) (lf 9371846792941266337816) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 105565532782744) (lf 1044957720908464176) (lf 105565532782744) (lf 105565532782744)) (node (lf 1663131) (lf 9002776810074652622884) (lf 1663131) (lf 1663131)) (lf 3326245)) (node (node (lf 101715094446217) (lf 864783495485456424) (lf 101715094446217) (lf 101715094446217)) (node (lf 9371810785588751548574) (lf 8560081958509419560968) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15638257863) (lf 7674638261661448142890) (lf 15638257863) (lf 15638257863)) (lf 3441009)) (node (node (lf 57727649128485) (lf 9371846811632964010042) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668971721) (lf 6493992585651732906004) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129856946225) (lf 8707709977384637136946) (lf 62129856946225) (lf 62129856946225)) (lf 13087211564)) (node (node (lf 1071961176731336846) (lf 14161182740) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 64327135043605) (lf 130853695766576) (lf 64327135043605) (lf 64327135043605)) (lf 2056315) (lf 1144006672784883728))) (node (node (node (lf 13892706439) (lf 756691606870229022) (lf 13892706439) (lf 13892706439)) (node (lf 138001528610987) (lf 1062965523153518652) (lf 138001528610987) (lf 138001528610987)) (node (lf 1585320401457348696) (lf 9002812838871671652388) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3277119)) (node (node (lf 1269909) (lf 123156577386536) (lf 1269909) (lf 1269909)) (node (lf 141300197728441) (lf 81373390077966) (lf 141300197728441) (lf 141300197728441)) (node (lf 132506789388457) (lf 8781496949281563050026) (lf 132506789388457) (lf 132506789388457)) (lf 3383707)) (node (node (lf 128105521160357) (lf 7600959383852160712768) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663173) (lf 9002812830075578630164) (lf 1663173) (lf 1663173)) (node (lf 141303419347177) (lf 1044949475108126800) (lf 141303419347177) (lf 141303419347177)) (lf 12886237248)) (node (node (lf 131954281685160) (lf 14161428530) (lf 131954281685160) (lf 131954281685160)) (node (lf 103367511432038938879508502) (lf 13960151120) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 141304358985967) (lf 12885426192)))) (node (node (node (node (lf 1335443) (lf 9371657641756916432920) (lf 1335443) (lf 1335443)) (node (lf 7852040213) (lf 950356289404665892) (lf 7852040213) (lf 7852040213)) (node (lf 6510288969) (lf 129756331606096) (lf 6510288969) (lf 6510288969)) (lf 1157564758318907584)) (node (node (lf 5704458261) (lf 105563719991326) (lf 5704458261) (lf 5704458261)) (node (lf 35738356211743) (lf 103363220307976) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925315) (lf 8707800041680603316260) (lf 1925315) (lf 1925315)) (lf 3375445)) (node (node (lf 1368227) (lf 17046683692) (lf 1368227) (lf 1368227)) (node (lf 1026937276696404162) (lf 6936741461720796839950) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15772246187) (lf 140749837828144) (lf 15772246187) (lf 15772246187)) (lf 837759151089598488)) (node (node (lf 33538124898341) (lf 131954818023496) (lf 33538124898341) (lf 33538124898341)) (node (lf 1712209) (lf 17181212708) (lf 1712209) (lf 1712209)) (node (lf 16846315699) (lf 9003056046445689634876) (lf 16846315699) (lf 16846315699)) (lf 1597560))) (node (node (node (lf 13355786375) (lf 7600896311467144855576) (lf 13355786375) (lf 13355786375)) (node (lf 9076626847213796245654) (lf 1044957720237375526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 680011) (lf 7674593222366639472676) (lf 680011) (lf 680011)) (lf 3522833)) (node (node (lf 12282224791) (lf 11274649640) (lf 12282224791) (lf 12282224791)) (node (lf 17114341567) (lf 1153011673687425032) (lf 17114341567) (lf 17114341567)) (node (lf 16443613413) (lf 8560136018197622521894) (lf 16443613413) (lf 16443613413)) (lf 3309923)) (node (node (lf 12282290311) (lf 1008906380142968886) (lf 12282290311) (lf 12282290311)) (node (lf 57729259970569) (lf 97866467393556) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192058063) (lf 9002947953457562779696) (lf 132507192058063) (lf 132507192058063)) (lf 13087522846)) (node (node (lf 12819243151) (lf 131956428636256) (lf 12819243151) (lf 12819243151)) (node (lf 132506252353743) (lf 127554758180906) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114783987) (lf 1153051260938453072) (lf 17114783987) (lf 17114783987)) (lf 86869471903760))) (node (node (node (lf 110512261243017) (lf 9371900836136794882072) (lf 110512261243017) (lf 110512261243017)) (node (lf 33539064487979) (lf 140752455073840) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 6936768495413189017636) (lf 794719) (lf 794719)) (lf 3326247)) (node (node (lf 972861642219094152) (lf 8265042157312772997160) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1441187619047702576) (lf 1098979473275912200) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577781927) (lf 9002803834970951778346) (lf 16577781927) (lf 16577781927)) (lf 3539313)) (node (node (lf 101716168335525) (lf 8265096210403906191418) (lf 101716168335525) (lf 101716168335525)) (node (lf 7969930299079227113608) (lf 8707601874500905631764) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129722695761) (lf 9002866889763781591090) (lf 62129722695761) (lf 62129722695761)) (lf 837769597188259894)) (node (node (lf 26941055115281) (lf 122607895740436) (lf 26941055115281) (lf 26941055115281)) (node (lf 1098997070630109380) (lf 103366038880306) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 17114816747) (lf 360464))) (node (node (node (lf 44531361898505) (lf 6863008537417445982238) (lf 44531361898505) (lf 44531361898505)) (node (lf 9224227824150620029098) (lf 140752455336016) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564909264) (lf 1062950678135930916) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3440961)) (node (node (lf 1302559) (lf 1144006672785539112) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545776) (lf 97866064740366) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8855486620552901755048) (lf 8560226092389193351210) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3506559)) (node (node (lf 128104984289417) (lf 900825486644019264) (lf 128104984289417) (lf 128104984289417)) (node (lf 1941713) (lf 140749837598740) (lf 1941713) (lf 1941713)) (node (lf 141303419347121) (lf 140753059119208) (lf 141303419347121) (lf 141303419347121)) (lf 13423108168)) (node (node (lf 133603213631667) (lf 14161510460) (lf 133603213631667) (lf 133603213631667)) (node (lf 2023641) (lf 2097336) (lf 2023641) (lf 2023641)) (lf 141304358887615) (lf 1080977167783411728)))) (node (node (node (node (lf 2483101701) (lf 7379454317788934766616) (lf 2483101701) (lf 2483101701)) (node (lf 11437512784544503578646) (lf 116010826104868) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973286937) (lf 129757942218856) (lf 5973286937) (lf 5973286937)) (lf 3350935)) (node (node (lf 116558434312338) (lf 927828392710619166) (lf 116558434312338) (lf 116558434312338)) (node (lf 69823216705591) (lf 129751499767816) (lf 69823216705591) (lf 69823216705591)) (node (lf 8929278100447367282850) (lf 8781695104366632828964) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424599)) (node (node (lf 3020234789) (lf 8264979114614571089974) (lf 3020234789) (lf 3020234789)) (node (lf 15503794375) (lf 846777894545358862) (lf 15503794375) (lf 15503794375)) (node (lf 13429734148749317144620) (lf 8560136023695180660784) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 13087473688)) (node (node (lf 59926672416805) (lf 123159127523406) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192783) (lf 12349390886) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528306045013) (lf 1153051259596275772) (lf 66528306045013) (lf 66528306045013)) (lf 83565836697616))) (node (node (node (lf 13356032135) (lf 102264782405656) (lf 13356032135) (lf 13356032135)) (node (lf 106115288719513) (lf 1062965521945559082) (lf 106115288719513) (lf 106115288719513)) (node (lf 614427) (lf 6494019616045590200356) (lf 614427) (lf 614427)) (lf 3473689)) (node (node (lf 10330573011789929414664) (lf 7084387486198430908456) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200551866551) (lf 8781397851398063046664) (lf 140200551866551) (lf 140200551866551)) (node (lf 16443547813) (lf 8560226090190170095654) (lf 16443547813) (lf 16443547813)) (lf 3342697)) (node (node (lf 1384489) (lf 9372026953419035902006) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 107762072190996) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16175194319) (lf 1153049059767681072) (lf 16175194319) (lf 16175194319)) (lf 900812295390167080)) (node (node (lf 16040583339) (lf 16107110512) (lf 16040583339) (lf 16040583339)) (node (lf 132506252353737) (lf 97868346441776) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577781943) (lf 1153052362060709992) (lf 16577781943) (lf 16577781943)) (lf 837761893560287248))) (node (node (node (lf 109962438312073) (lf 1143997876692516888) (lf 109962438312073) (lf 109962438312073)) (node (lf 105016045559979) (lf 140752455090226) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843423) (lf 8560081973902582349860) (lf 1843423) (lf 1843423)) (lf 3375413)) (node (node (lf 972878684850651272) (lf 9371846801737359360040) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 175926223011888) (lf 8707709954294892953608) (lf 175926223011888) (lf 175926223011888)) (node (lf 66528037642313) (lf 846777896424407082) (lf 66528037642313) (lf 66528037642313)) (lf 3449251)) (node (node (lf 128104984289447) (lf 9371900854828492554298) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443753096) (lf 828755799856988180) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13577312605488242360368) (lf 936852088934760508) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 12215148598)) (node (node (lf 62125695672337) (lf 14161313828) (lf 62125695672337) (lf 62125695672337)) (node (lf 778329) (lf 127555295051826) (lf 778329) (lf 778329)) (lf 1144052310303654074) (lf 864793387331960848))) (node (node (node (lf 1225023080250851336) (lf 8855256897381701435422) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9224227823600260169882) (lf 1099008065611399276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564909264) (lf 7010609514903689986084) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3547567)) (node (node (lf 10551960982613777367054) (lf 12885426220) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1153027620096901296) (lf 127552879132686) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925227) (lf 8781695107665167712298) (lf 1925227) (lf 1925227)) (lf 107214597963792)) (node (node (lf 8560081976655523119240) (lf 8855365002464456196160) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100949364644900102929465414) (lf 93469494558756) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132506789224625) (lf 8707718990081450033212) (lf 132506789224625) (lf 132506789224625)) (lf 13826023502)) (node (node (lf 1089971177395601554) (lf 14161674320) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728663) (lf 127555966140476) (lf 1728663) (lf 1728663)) (lf 9445881521099733975230) (lf 15033171984)))) (node (node (node (node (lf 4630814725) (lf 900803493190008856) (lf 4630814725) (lf 4630814725)) (node (lf 101717107957911) (lf 1004417077119418404) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368537) (lf 130857722298476) (lf 14564368537) (lf 14564368537)) (lf 3326217)) (node (node (lf 3691241495) (lf 9371900839435329765406) (lf 3691241495) (lf 3691241495)) (node (lf 106115691405495) (lf 6125057697579801018376) (lf 106115691405495) (lf 106115691405495)) (node (lf 7852630117) (lf 1153052357497307172) (lf 7852630117) (lf 7852630117)) (lf 3375457)) (node (node (lf 125355601207458) (lf 105565330604086) (lf 125355601207458) (lf 125355601207458)) (node (lf 8486430125394151096454) (lf 1153024868229808142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 7674701315354766327856) (lf 1957999) (lf 1957999)) (lf 878301993499017246)) (node (node (lf 11068532865974057410596) (lf 13825409102) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 53331750363153) (lf 17181229094) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443654356) (lf 8707800055974254477374) (lf 16443654356) (lf 16443654356)) (lf 10200743952))) (node (node (node (lf 40133852274697) (lf 9371810764144247308312) (lf 40133852274697) (lf 40133852274697)) (node (lf 105565532897448) (lf 950367285326413872) (lf 105565532897448) (lf 105565532897448)) (node (lf 1826971) (lf 7674611236765148987428) (lf 1826971) (lf 1826971)) (lf 3440927)) (node (node (lf 1261056275853246472) (lf 7600923341861002149928) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12819292319) (lf 1153014972222357512) (lf 12819292319) (lf 12819292319)) (node (lf 7047274535) (lf 828759099868315690) (lf 7047274535) (lf 7047274535)) (lf 3211631)) (node (node (lf 26940786663433) (lf 105565599039546) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147913) (lf 130851816718356) (lf 128106595147913) (lf 128106595147913)) (node (lf 9372026984762366017742) (lf 1153052358302613552) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 13087604776)) (node (node (lf 855780697633505422) (lf 1004393985495842824) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1728707) (lf 107763951239216) (lf 1728707) (lf 1728707)) (lf 1693419988264583256) (lf 1008898681950502928))) (node (node (node (lf 43432789811215) (lf 7084306415907579953182) (lf 43432789811215) (lf 43432789811215)) (node (lf 103916399583387) (lf 134155385372788) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 1153018272636338212) (lf 1843297) (lf 1843297)) (lf 3506487)) (node (node (lf 1269907) (lf 927833890268758056) (lf 1269907) (lf 1269907)) (node (lf 106115691389105) (lf 8781695088973470040072) (lf 106115691389105) (lf 106115691389105)) (node (lf 108807456308923179341512744) (lf 7231970447087142141994) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3187075)) (node (node (lf 101716705222821) (lf 131953878499386) (lf 101716705222821) (lf 101716705222821)) (node (lf 15772278987) (lf 8707655917696434176020) (lf 15772278987) (lf 15772278987)) (node (lf 141303419363561) (lf 1098981675520393276) (lf 141303419363561) (lf 141303419363561)) (lf 12483584058)) (node (node (lf 62126769446929) (lf 14161362986) (lf 62126769446929) (lf 62126769446929)) (node (lf 778263) (lf 17181327410) (lf 778263) (lf 778263)) (lf 14093884496544365527102) (lf 900825483422728208))) (node (node (node (lf 1204243) (lf 7084387480700872769566) (lf 1204243) (lf 1204243)) (node (lf 4094124077) (lf 78074452492296) (lf 4094124077) (lf 4094124077)) (node (lf 1990885) (lf 8707709969688055742500) (lf 1990885) (lf 1990885)) (lf 3342661)) (node (node (lf 999903581552459926) (lf 113257751363628) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663171) (lf 17181032462) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 6936777509209513541680) (lf 16040960235) (lf 16040960235)) (lf 123158389325840)) (node (node (lf 1400875) (lf 123158187999296) (lf 1400875) (lf 1400875)) (node (lf 100949364644899552838074382) (lf 103365099356196) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8892402629997261095088) (lf 8560172059089269456956) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 15033720928)) (node (node (lf 4094058517) (lf 16376291444) (lf 4094058517) (lf 4094058517)) (node (lf 1630359) (lf 17181409340) (lf 1630359) (lf 1630359)) (lf 141304358904033) (lf 983056))))) (node (node (node (node (node (lf 1204359) (lf 7379409281792660979736) (lf 1204359) (lf 1204359)) (node (lf 4093943829) (lf 1004393987374891044) (lf 4093943829) (lf 4093943829)) (node (lf 5973385289) (lf 134153572876356) (lf 5973385289) (lf 5973385289)) (lf 141304291786944)) (node (node (lf 12013756563) (lf 837756400163045406) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244535) (lf 96766150443016) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892547) (lf 8560172045895129923620) (lf 1892547) (lf 1892547)) (lf 3457359)) (node (node (lf 319523) (lf 16107044908) (lf 319523) (lf 319523)) (node (lf 15369576645) (lf 8707601871202370748430) (lf 15369576645) (lf 15369576645)) (node (lf 16040943819) (lf 936849889374634032) (lf 16040943819) (lf 16040943819)) (lf 139651063988240)) (node (node (lf 26941055131685) (lf 9371873840927309676616) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297806) (lf 129753378816036) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846332147) (lf 1153035866433257532) (lf 16846332147) (lf 16846332147)) (lf 16107724912))) (node (node (node (lf 9597689991) (lf 9371765728147973521432) (lf 9597689991) (lf 9597689991)) (node (lf 135802102669479) (lf 140751649669156) (lf 135802102669479) (lf 135802102669479)) (node (lf 761931) (lf 17181868148) (lf 761931) (lf 761931)) (lf 3440913)) (node (node (lf 10671546515) (lf 1144001175227400222) (lf 10671546515) (lf 10671546515)) (node (lf 106115691372703) (lf 8560027915313891016712) (lf 106115691372703) (lf 106115691372703)) (node (lf 16443580645) (lf 8560081975002093977638) (lf 16443580645) (lf 16443580645)) (lf 3514795)) (node (node (lf 12282306727) (lf 954863184614424630) (lf 12282306727) (lf 12282306727)) (node (lf 57729259986953) (lf 91269397528596) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192090831) (lf 8560226095687728234544) (lf 132507192090831) (lf 132507192090831)) (lf 1080971123556745246)) (node (node (lf 12819243175) (lf 14228062292) (lf 12819243175) (lf 12819243175)) (node (lf 16174948559) (lf 104465013653546) (lf 16174948559) (lf 16174948559)) (node (lf 8523817079) (lf 8781695128555888640080) (lf 8523817079) (lf 8523817079)) (lf 864777994168942608))) (node (node (node (lf 92919001325703) (lf 113259898847256) (lf 92919001325703) (lf 92919001325703)) (node (lf 1531963) (lf 1062965522348212272) (lf 1531963) (lf 1531963)) (node (lf 2056347) (lf 1153014974101405732) (lf 2056347) (lf 2056347)) (lf 3162407)) (node (node (lf 119307280490633) (lf 105564391079976) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581121) (lf 1153018270757289992) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 8560081977201117233194) (lf 15638257831) (lf 15638257831)) (lf 3457393)) (node (node (lf 57727112224777) (lf 7822347331036307374138) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 6567779561946705330196) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129856913489) (lf 9002857882564526833714) (lf 62129856913489) (lf 62129856913489)) (lf 1335340)) (node (node (lf 1071961176328683662) (lf 14966489108) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 102762974726248130400632900) (lf 134152230699056) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523833451) (lf 109955994976272))) (node (node (node (lf 13892837519) (lf 92369580261406) (lf 13892837519) (lf 13892837519)) (node (lf 102816351084699) (lf 1098994320172548156) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401457348688) (lf 1153019372147982372) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3350935)) (node (node (lf 1548443) (lf 131952670539816) (lf 1548443) (lf 1548443)) (node (lf 141300197728433) (lf 90169483231246) (lf 141300197728433) (lf 141300197728433)) (node (lf 132506789159081) (lf 1153024870108856362) (lf 132506789159081) (lf 132506789159081)) (lf 3408255)) (node (node (lf 128104447385737) (lf 7822320312737077985344) (lf 128104447385737) (lf 128104447385737)) (node (lf 1941707) (lf 1153019371074240532) (lf 1941707) (lf 1941707)) (node (lf 132507057856721) (lf 1062963873617641552) (lf 132507057856721) (lf 132507057856721)) (lf 13087801408)) (node (node (lf 1466419) (lf 14966734898) (lf 1466419) (lf 1466419)) (node (lf 1777875) (lf 15570763880) (lf 1777875) (lf 1777875)) (lf 141304358985919) (lf 927851479636181008)))) (node (node (node (node (lf 1597587) (lf 6715371531134182948888) (lf 1597587) (lf 1597587)) (node (lf 1387172460931465236) (lf 1004399484933111844) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 8120967257) (lf 130855843250256) (lf 8120967257) (lf 8120967257)) (lf 141303352131776)) (node (node (lf 10268876947) (lf 9371810767442782191646) (lf 10268876947) (lf 10268876947)) (node (lf 69823350956087) (lf 104462731952136) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925283) (lf 8781587017975575740452) (lf 1925283) (lf 1925283)) (lf 3391829)) (node (node (lf 1400995) (lf 7084387493895012302902) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 8560054940210190172174) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 7010609521500759752752) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 900827138058944536)) (node (node (lf 59926403964965) (lf 13422755912) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412361) (lf 93469628776486) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056519836713138) (lf 1153049060572987452) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 139651063988344))) (node (node (node (lf 11208351879) (lf 7822257240352062128152) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651826838) (lf 140752454991910) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007699) (lf 8560036937906308562980) (lf 1007699) (lf 1007699)) (lf 3375385)) (node (node (lf 12282159239) (lf 7379517376979811090472) (lf 12282159239) (lf 12282159239)) (node (lf 140200686117023) (lf 6494001586253917896712) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906676933) (lf 8707709970787567370278) (lf 15906676933) (lf 15906676933)) (lf 3178857)) (node (node (lf 15503646887) (lf 123157516910646) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874249) (lf 12349243412) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175194343) (lf 1153035865627951152) (lf 16175194343) (lf 16175194343)) (lf 1144021518340046878)) (node (node (lf 16040583345) (lf 15033368672) (lf 16040583345) (lf 16040583345)) (node (lf 15101206729) (lf 129753781469226) (lf 15101206729) (lf 15101206729)) (node (lf 16577880247) (lf 1153052360450097232) (lf 16577880247) (lf 16577880247)) (lf 10603446288))) (node (node (node (lf 92369178402950) (lf 123155503644696) (lf 92369178402950) (lf 92369178402950)) (node (lf 34638576115755) (lf 116010826219570) (lf 34638576115755) (lf 34638576115755)) (node (lf 778319) (lf 7010555471708161441828) (lf 778319) (lf 778319)) (lf 3309867)) (node (node (lf 972878684850667668) (lf 8855337967672552390696) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 175926223028284) (lf 7231970428395444469768) (lf 175926223028284) (lf 175926223028284)) (node (lf 15503777959) (lf 1153018273038991402) (lf 15503777959) (lf 15503777959)) (lf 3375481)) (node (node (lf 92919941079177) (lf 8855392020763685584954) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560226109437932765320) (lf 9002749779680795328532) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722695729) (lf 1153055656971763762) (lf 62129722695729) (lf 62129722695729)) (lf 954870335600754742)) (node (node (lf 62125695672361) (lf 1062965520469164052) (lf 62125695672361) (lf 62125695672361)) (node (lf 972894631594852500) (lf 104465550524466) (lf 972894631594852500) (lf 972894631594852500)) (lf 17114816699) (lf 837769590141796368))) (node (node (node (lf 44533509398543) (lf 7084369466302363254814) (lf 44533509398543) (lf 44533509398543)) (node (lf 9224227824150620029082) (lf 1062977069569114216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709958062288) (lf 1071957877390688292) (lf 123709958062288) (lf 123709958062288)) (lf 3473729)) (node (node (lf 10551960965571011592206) (lf 139649252048936) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1153027620231151800) (lf 12349194254) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1049465172316979368) (lf 8707800044979138199594) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539327)) (node (node (lf 128105521160329) (lf 109964048269376) (lf 128105521160329) (lf 128105521160329)) (node (lf 1941701) (lf 9002857866071852417044) (lf 1941701) (lf 1941701)) (node (lf 132507057660081) (lf 1099008063799459948) (lf 132507057660081) (lf 132507057660081)) (lf 13422362691)) (node (node (lf 133602945163411) (lf 14966816828) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777815) (lf 104466221613116) (lf 1777815) (lf 1777815)) (lf 140204578889967) (lf 113257751363600)))) (node (node (node (node (lf 4630585349) (lf 756688308335345688) (lf 4630585349) (lf 4630585349)) (node (lf 11437512784544503480342) (lf 122607895871524) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120901657) (lf 130857453863016) (lf 8120901657) (lf 8120901657)) (lf 3514795)) (node (node (lf 1237015) (lf 113260301500446) (lf 1237015) (lf 1237015)) (node (lf 69823216705567) (lf 130851011411976) (lf 69823216705567) (lf 69823216705567)) (node (lf 7315726437) (lf 1153049058962374692) (lf 7315726437) (lf 7315726437)) (lf 3490135)) (node (node (lf 88255274378863047984037892) (lf 837769594302578742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512007) (lf 1098979473678565390) (lf 13490512007) (lf 13490512007)) (node (lf 16175177963) (lf 8707709976285125509168) (lf 16175177963) (lf 16175177963)) (lf 1144003925751349272)) (node (node (lf 59927477755949) (lf 1080977168320561230) (lf 59927477755949) (lf 59927477755949)) (node (lf 53331750412305) (lf 103365233573926) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121131093) (lf 9003083068043453907004) (lf 8121131093) (lf 8121131093)) (lf 864774695634010128))) (node (node (node (lf 7305658333200028598407) (lf 9371783742546483036184) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101717107875993) (lf 950362887279837232) (lf 101717107875993) (lf 101717107875993)) (node (lf 1007643) (lf 6567806592340562624548) (lf 1007643) (lf 1007643)) (lf 3490073)) (node (node (lf 1261056275853262868) (lf 102265856147496) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12819325087) (lf 6494019600652427411464) (lf 12819325087) (lf 12819325087)) (node (lf 15369543845) (lf 8781695105466144456742) (lf 15369543845) (lf 15369543845)) (lf 3195245)) (node (node (lf 26940786663461) (lf 12214796342) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147973) (lf 114359142055956) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114718443) (lf 8781713125362212110384) (lf 17114718443) (lf 17114718443)) (lf 1008898686447255592)) (node (node (lf 16040419471) (lf 139654083887216) (lf 16040419471) (lf 16040419471)) (node (lf 1080987069898670280) (lf 12349472816) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1144050111280365750) (lf 1153055660595642472) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 864783491727163408))) (node (node (node (lf 2885804043) (lf 139648178307096) (lf 2885804043) (lf 2885804043)) (node (lf 138001528627387) (lf 104465953349694) (lf 138001528627387) (lf 138001528627387)) (node (lf 1827023) (lf 8707655926492527198244) (lf 1827023) (lf 1827023)) (lf 3359031)) (node (node (lf 1269787) (lf 7822347321140702724136) (lf 1269787) (lf 1269787)) (node (lf 106115691421881) (lf 1153024867827154952) (lf 106115691421881) (lf 106115691421881)) (node (lf 66528037642281) (lf 1062950678538584106) (lf 66528037642281) (lf 66528037642281)) (lf 3473785)) (node (node (lf 101716168335497) (lf 1008908579166224442) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663051) (lf 8707628896098669903892) (lf 1663051) (lf 1663051)) (node (lf 132507192107241) (lf 1044938479991849020) (lf 132507192107241) (lf 132507192107241)) (lf 13087719478)) (node (node (lf 35737416572945) (lf 14966620196) (lf 35737416572945) (lf 35737416572945)) (node (lf 729159) (lf 129754318340146) (lf 729159) (lf 729159)) (lf 2089087) (lf 900822184887795728))) (node (node (node (lf 1225023082331250702) (lf 819742001653530654) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 1548349) (lf 140753327775852) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 7231970443788607258660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178821)) (node (node (lf 86441664369572064459407374) (lf 1080973869248479276) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 565315) (lf 129751902421006) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 1153049059365027882) (lf 7449976939) (lf 7449976939)) (lf 102265520603152)) (node (node (lf 8560118005452542083208) (lf 927847084408291392) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100948774286038799349235726) (lf 96768029491236) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 141303419117745) (lf 9002866895261339729980) (lf 141303419117745) (lf 141303419117745)) (lf 116561319755860)) (node (node (lf 1089973376418857106) (lf 14966980688) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1827015) (lf 129754989428796) (lf 1827015) (lf 1827015)) (lf 9445881521099197104318) (lf 131949449314320)))) (node (node (node (node (lf 1105927) (lf 10200907800) (lf 1105927) (lf 1105927)) (node (lf 135802102669491) (lf 1044957720103157796) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101272265) (lf 134156257230956) (lf 15101272265) (lf 15101272265)) (lf 3211535)) (node (node (lf 10268893331) (lf 123155906297886) (lf 10268893331) (lf 10268893331)) (node (lf 12953575611) (lf 6272631650169745866760) (lf 12953575611) (lf 12953575611)) (node (lf 7315693637) (lf 1153055656032239652) (lf 7315693637) (lf 7315693637)) (lf 3408225)) (node (node (lf 15302172834) (lf 9371810780636921724982) (lf 15302172834) (lf 15302172834)) (node (lf 1646665) (lf 8707718964792682594318) (lf 1646665) (lf 1646665)) (node (lf 69826572574799) (lf 9002866888664269963312) (lf 69826572574799) (lf 69826572574799)) (lf 900809546275553310)) (node (node (lf 11879669927) (lf 1144027563506466894) (lf 11879669927) (lf 11879669927)) (node (lf 62127843385361) (lf 96768432144426) (lf 62127843385361) (lf 62127843385361)) (node (lf 134706416615636) (lf 8781713133058793504830) (lf 134706416615636) (lf 134706416615636)) (lf 756691601501437968))) (node (node (node (lf 40134926016521) (lf 7600959361861928157208) (lf 40134926016521) (lf 40134926016521)) (node (lf 105565532897432) (lf 950373882396278832) (lf 105565532897432) (lf 105565532897432)) (node (lf 2056403) (lf 8560054952304818077732) (lf 2056403) (lf 2056403)) (lf 3473695)) (node (node (lf 84122774184073) (lf 7822284270745919422504) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325175) (lf 6936768480020026228744) (lf 17114325175) (lf 17114325175)) (node (lf 7449927719) (lf 6936768498711723900970) (lf 7449927719) (lf 7449927719)) (lf 3285391)) (node (node (lf 57727649128487) (lf 9371810782835944980538) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035269) (lf 134150351650836) (lf 128107132035269) (lf 128107132035269)) (node (lf 1974385) (lf 846777896961278002) (lf 1974385) (lf 1974385)) (lf 1144021519011135528)) (node (node (lf 1071961176731369638) (lf 1004399483054063624) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1990867) (lf 114361021104176) (lf 1990867) (lf 1990867)) (lf 13872496543863466164312) (lf 1080956277062172688))) (node (node (node (lf 43432789794827) (lf 7379454321087469649950) (lf 43432789794827) (lf 43432789794827)) (node (lf 138001394393259) (lf 17181696184) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555800657) (lf 828760198977306660) (lf 53332555800657) (lf 53332555800657)) (lf 3522871)) (node (node (lf 1532059) (lf 113260972589096) (lf 1532059) (lf 1532059)) (node (lf 141300197744825) (lf 1153049057083326472) (lf 141300197744825) (lf 141300197744825)) (node (lf 132506789404873) (lf 7674692304856976687146) (lf 132506789404873) (lf 132506789404873)) (lf 3219847)) (node (node (lf 97318121808009) (lf 12483231802) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027415749) (lf 9002803822876323872788) (lf 14027415749) (lf 14027415749)) (node (lf 132507192074417) (lf 140750106329148) (lf 132507192074417) (lf 132507192074417)) (lf 13087752250)) (node (node (lf 12953460905) (lf 14966669354) (lf 12953460905) (lf 12953460905)) (node (lf 974919) (lf 12617973820) (lf 974919) (lf 974919)) (lf 14093884494345342271550) (lf 927847081589604368))) (node (node (node (lf 3422724115) (lf 7379535385880762466334) (lf 3422724115) (lf 3422724115)) (node (lf 4362575917) (lf 81372987424776) (lf 4362575917) (lf 4362575917)) (node (lf 1876163) (lf 9002857874867945439268) (lf 1876163) (lf 1876163)) (lf 3424585)) (node (node (lf 999903581552459918) (lf 13825065004) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1613893) (lf 6272631653468280750094) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 8707664940288851722288) (lf 16846266603) (lf 16846266603)) (lf 131954482479120)) (node (node (lf 10994736881380184383522) (lf 131954281152576) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 114912858300559) (lf 104464611000356) (lf 114912858300559) (lf 114912858300559)) (node (lf 9445818464107209818288) (lf 1153029269363392572) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 15033983072)) (node (node (lf 7852236851) (lf 2097235) (lf 7852236851) (lf 7852236851)) (node (lf 2023575) (lf 134153170223166) (lf 2023575) (lf 2023575)) (lf 141304358904001) (lf 139646433427472))))) (node (node (node (node (node (lf 1335431) (lf 711652312061558808) (lf 1335431) (lf 1335431)) (node (lf 7852236837) (lf 950352990869733412) (lf 7852236837) (lf 7852236837)) (node (lf 8120901717) (lf 17181474884) (lf 8120901717) (lf 8120901717)) (lf 141304291655872)) (node (node (lf 7748434236364146507923) (lf 102265185058846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244511) (lf 97865662087176) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892515) (lf 1153029267752779812) (lf 1892515) (lf 1892515)) (lf 3490127)) (node (node (lf 352291) (lf 1144046255204073516) (lf 352291) (lf 352291)) (node (lf 125908377215173) (lf 1153011674090078222) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943787) (lf 1044936280431722544) (lf 16040943787) (lf 16040943787)) (lf 878288798956634136)) (node (node (lf 33538393350187) (lf 116561655005256) (lf 33538393350187) (lf 33538393350187)) (node (lf 8781650092566125265038) (lf 130852890460196) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 8707908141265799938108) (lf 16443662515) (lf 16443662515)) (lf 1144046259834699888))) (node (node (node (lf 10134560903) (lf 7084387477402337886232) (lf 10134560903) (lf 10134560903)) (node (lf 7010591510958326464662) (lf 140752454975524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007709) (lf 6494001601647080685604) (lf 1007709) (lf 1007709)) (lf 3457297)) (node (node (lf 12282159251) (lf 139648580960286) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117047) (lf 8707601867903835865096) (lf 140200686117047) (lf 140200686117047)) (node (lf 15638241477) (lf 846777896155971622) (lf 15638241477) (lf 15638241477)) (lf 3539297)) (node (node (lf 11342766215) (lf 116560447045686) (lf 11342766215) (lf 11342766215)) (node (lf 57729796874309) (lf 93468420816916) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175194347) (lf 8707800048277673082928) (lf 16175194347) (lf 16175194347)) (lf 107212987891742)) (node (node (lf 11879637135) (lf 1144030862041350228) (lf 11879637135) (lf 11879637135)) (node (lf 123709085573321) (lf 107763548586026) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 1153049061915164752) (lf 8121147447) (lf 8121147447)) (lf 1008893184392282128))) (node (node (node (lf 110511187370119) (lf 8265096191712208519192) (lf 110511187370119) (lf 110511187370119)) (node (lf 34638710399027) (lf 1071972721602969648) (lf 34638710399027) (lf 34638710399027)) (node (lf 1126021966727823514) (lf 6567833613938326896676) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3211559)) (node (node (lf 119309428007049) (lf 9371810772940340330536) (lf 119309428007049) (lf 119309428007049)) (node (lf 35738356260913) (lf 9002812823478508863496) (lf 35738356260913) (lf 35738356260913)) (node (lf 16577847527) (lf 8707655929791062081578) (lf 16577847527) (lf 16577847527)) (lf 3482023)) (node (node (lf 57727649128457) (lf 8855364999165921312826) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668906121) (lf 828752501322055700) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129856913457) (lf 1153024870645727282) (lf 62129856913457) (lf 62129856913457)) (lf 1597484)) (node (node (lf 1450033) (lf 950349691261059092) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 17181311024) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523833403) (lf 131948911886352))) (node (node (node (lf 113260302033030) (lf 9371702681051725103134) (lf 113260302033030) (lf 113260302033030)) (node (lf 138001260109995) (lf 140751649865788) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585320401457315920) (lf 846777896021753892) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375425)) (node (node (lf 1548437) (lf 9372026945722454507560) (lf 1548437) (lf 1548437)) (node (lf 141300197695665) (lf 93468018163726) (lf 141300197695665) (lf 141300197695665)) (node (lf 1080992019110461640) (lf 8707718980185845383210) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3441023)) (node (node (lf 101716705222793) (lf 8265042170506912530496) (lf 101716705222793) (lf 101716705222793)) (node (lf 15906513093) (lf 846777894948012052) (lf 15906513093) (lf 15906513093)) (node (lf 132507057856689) (lf 140751448506448) (lf 132507057856689) (lf 132507057856689)) (lf 109964249989192)) (node (node (lf 3959873587) (lf 1728696) (lf 3959873587) (lf 3959873587)) (node (lf 1827033) (lf 15839199340) (lf 1827033) (lf 1827033)) (lf 141304358953199) (lf 109959216431120)))) (node (node (node (node (lf 106663500726406) (lf 6862945483724127797272) (lf 106663500726406) (lf 106663500726406)) (node (lf 1499191) (lf 950357388916310052) (lf 1499191) (lf 1499191)) (node (lf 6510288921) (lf 134154378182736) (lf 6510288921) (lf 6510288921)) (lf 3162371)) (node (node (lf 14295408787) (lf 7600959365160463040542) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956063) (lf 114358336749576) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990851) (lf 1153035864822644772) (lf 1990851) (lf 1990851)) (lf 3539285)) (node (node (lf 1466531) (lf 7379535399074901999670) (lf 1466531) (lf 1466531)) (node (lf 5302198343) (lf 8707628892800135020558) (lf 5302198343) (lf 5302198343)) (node (lf 1941613) (lf 7231970450385677025328) (lf 1941613) (lf 1941613)) (lf 107212585238552)) (node (node (lf 59927477723179) (lf 139651399532616) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843434569) (lf 96768163708966) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007157) (lf 8781713131959281877052) (lf 2007157) (lf 2007157)) (lf 17046986878))) (node (node (node (lf 13355835527) (lf 8264979098121896673304) (lf 13355835527) (lf 13355835527)) (node (lf 9076653868811560468630) (lf 1004399485335765034) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679963) (lf 8781397866791225835556) (lf 679963) (lf 679963)) (lf 3408153)) (node (node (lf 1253401) (lf 7822239234749645635624) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 6936723444023752441864) (lf 12819325111) (lf 12819325111)) (node (lf 15906676901) (lf 1153024869840420902) (lf 15906676901) (lf 15906676901)) (lf 3211625)) (node (node (lf 15503515783) (lf 9371954895824997842998) (lf 15503515783) (lf 15503515783)) (node (lf 99135754527527676485877828) (lf 103364025614356) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 140203907735759) (lf 8707908134668730171440) (lf 140203907735759) (lf 140203907735759)) (lf 878301994170105896)) (node (node (lf 16040468623) (lf 1144037459111116896) (lf 16040468623) (lf 16040468623)) (node (lf 16174948553) (lf 134151828045866) (lf 16174948553) (lf 16174948553)) (node (lf 17114783975) (lf 8781713156148537688168) (lf 17114783975) (lf 17114783975)) (lf 1144001175226662928))) (node (node (node (lf 109961364447366) (lf 131951596797976) (lf 109961364447366) (lf 109961364447366)) (node (lf 94905178124558541550665754) (lf 1062965522482430002) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1040479) (lf 7231916400593078714404) (lf 1040479) (lf 1040479)) (lf 3326251)) (node (node (lf 7969822186296669536392) (lf 900812292504485928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1441187619047702576) (lf 7674692286165279014920) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9076870068535266164902) (lf 6936777505910978658346) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408249)) (node (node (lf 101716705222823) (lf 954865383637680186) (lf 101716705222823) (lf 101716705222823)) (node (lf 8560262138234951729288) (lf 1153011674492731412) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722499121) (lf 855787295641944124) (lf 62129722499121) (lf 62129722499121)) (lf 1008913531129298998)) (node (node (lf 35737416605713) (lf 1098959680724262932) (lf 35737416605713) (lf 35737416605713)) (node (lf 1098997070630109332) (lf 107764085456946) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16846315707) (lf 900819985864507408))) (node (node (node (lf 44533509398537) (lf 7822239229252087496734) (lf 44533509398537) (lf 44533509398537)) (node (lf 9224227824150619963546) (lf 1071984268823871592) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752589668568) (lf 1098979475154960420) (lf 140752589668568) (lf 140752589668568)) (lf 3506497)) (node (node (lf 10551960982613777399830) (lf 12214255660) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1153027620231151792) (lf 103363622961166) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1080992019110232232) (lf 1153035865225297962) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 107212987154448)) (node (node (lf 6789194545579406164104) (lf 9371846814931498893376) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 129756332376260) (lf 1153024868632461332) (lf 129756332376260) (lf 129756332376260)) (node (lf 141303419314385) (lf 140753327554668) (lf 141303419314385) (lf 141303419314385)) (lf 13423370312)) (node (node (lf 837769598262853778) (lf 12751364158) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728711) (lf 107764756545596) (lf 1728711) (lf 1728711)) (lf 140204578889919) (lf 13825064976)))) (node (node (node (node (lf 2483200005) (lf 92369177608216) (lf 2483200005) (lf 2483200005)) (node (lf 105015777091763) (lf 950362886474530852) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101272277) (lf 134155988795496) (lf 15101272277) (lf 15101272277)) (lf 3547567)) (node (node (lf 2080579607) (lf 9371873817837565493278) (lf 2080579607) (lf 2080579607)) (node (lf 69823216672799) (lf 134149546344456) (lf 69823216672799) (lf 69823216672799)) (node (lf 7047258181) (lf 9003074047650059616292) (lf 7047258181) (lf 7047258181)) (lf 3539287)) (node (node (lf 11275640994) (lf 102266795671606) (lf 11275640994) (lf 11275640994)) (node (lf 15503843527) (lf 140749837549582) (lf 15503843527) (lf 15503843527)) (node (lf 16175177957) (lf 8781496952580097933360) (lf 16175177957) (lf 16175177957)) (lf 107212987269150)) (node (node (lf 59927477723173) (lf 131955220676686) (lf 59927477723173) (lf 59927477723173)) (node (lf 62127843434513) (lf 129753513033766) (lf 62127843434513) (lf 62127843434513)) (node (lf 134706416615636) (lf 1153052359107919932) (lf 134706416615636) (lf 134706416615636)) (lf 927825091356721168))) (node (node (node (lf 1122313) (lf 7379562404179991855128) (lf 1122313) (lf 1122313)) (node (lf 106115288604825) (lf 1004406082808283184) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827019) (lf 828755800930730020) (lf 1827019) (lf 1827019)) (lf 3522841)) (node (node (lf 10330573011789929414664) (lf 9371783751342576058408) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114325179) (lf 6936741458422261956616) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041038983332) (lf 1153051258119880742) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342701)) (node (node (lf 22542605918217) (lf 1144014369366933558) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 127553281785876) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718439) (lf 9003074054247129382960) (lf 17114718439) (lf 17114718439)) (lf 1008913530189774888)) (node (node (lf 16040386703) (lf 17046683768) (lf 16040386703) (lf 16040386703)) (node (lf 696403) (lf 103365904662576) (lf 696403) (lf 696403)) (node (lf 13872496543863466164312) (lf 1153052362329145452) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 900812289282998288))) (node (node (node (lf 1171471) (lf 6715371534432717832222) (lf 1171471) (lf 1171471)) (node (lf 103916399648939) (lf 129756533555308) (lf 103916399648939) (lf 103916399648939)) (node (lf 2089183) (lf 8781442902787499622436) (lf 2089183) (lf 2089183)) (lf 3408183)) (node (node (lf 3959676955) (lf 8265069178910537269288) (lf 3959676955) (lf 3959676955)) (node (lf 106115691421873) (lf 8707718961494147710984) (lf 106115691421873) (lf 106115691421873)) (node (lf 62129453998121) (lf 1098979475557613610) (lf 62129453998121) (lf 62129453998121)) (lf 3506553)) (node (node (lf 128105521160359) (lf 123157785346106) (lf 128105521160359) (lf 128105521160359)) (node (lf 1695947) (lf 6567833605142233874452) (lf 1695947) (lf 1695947)) (node (lf 141303419363565) (lf 1062952878501363772) (lf 141303419363565) (lf 141303419363565)) (lf 1008913531397734458)) (node (node (lf 62126769446953) (lf 14161330214) (lf 62126769446953) (lf 62126769446953)) (node (lf 974937) (lf 130853829984306) (lf 974937) (lf 974937)) (lf 14093884496544902529118) (lf 954865381221548048))) (node (node (node (lf 10035389090457605750792) (lf 100066161770526) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362575931) (lf 140753327874156) (lf 4362575931) (lf 4362575931)) (node (lf 1892581) (lf 7674692301558441803812) (lf 1892581) (lf 1892581)) (lf 3195205)) (node (node (lf 105014031999119) (lf 109959216431148) (lf 105014031999119) (lf 105014031999119)) (node (lf 1614019) (lf 130851414065166) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 9003074050948594499626) (lf 7315742763) (lf 7315742763)) (lf 107215269134352)) (node (node (lf 8560118009301034123400) (lf 113262583201856) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100949364644900102929465358) (lf 97867541135396) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9445818464107210014928) (lf 1153025970828460092) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 14228414548)) (node (node (lf 8929061901273685835922) (lf 15839420524) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023647) (lf 130854501072956) (lf 2023647) (lf 2023647)) (lf 9445881518900173848766) (lf 16107044880)))) (node (node (node (node (lf 1006706695) (lf 1143997876691894296) (lf 1006706695) (lf 1006706695)) (node (lf 105015777091751) (lf 1062965521542905892) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272217) (lf 17181802604) (lf 15101272217) (lf 15101272217)) (lf 3293455)) (node (node (lf 10671562903) (lf 9371954882630858309662) (lf 10671562903) (lf 10671562903)) (node (lf 106115691405471) (lf 6493992579054663139336) (lf 106115691405471) (lf 106115691405471)) (node (lf 7315693605) (lf 6494019617145101828134) (lf 7315693605) (lf 7315693605)) (lf 3440993)) (node (node (lf 1368103) (lf 900819989085880374) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 8707908115977032499214) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503584177088541573222) (lf 7674728336952530599984) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 900827138461597726)) (node (node (lf 12819243179) (lf 139651802185806) (lf 12819243179) (lf 12819243179)) (node (lf 62128917192721) (lf 97867943788586) (lf 62128917192721) (lf 62128917192721)) (node (lf 134706416615636) (lf 1153051259730493502) (lf 134706416615636) (lf 134706416615636)) (lf 86864371630096))) (node (node (node (lf 40134926082057) (lf 7822320290746845429784) (lf 40134926082057) (lf 40134926082057)) (node (lf 101717040758936) (lf 1004417077924724784) (lf 101717040758936) (lf 101717040758936)) (node (lf 1728667) (lf 8707628904894762926116) (lf 1728667) (lf 1728667)) (lf 3490079)) (node (node (lf 101715094462613) (lf 8265006128515753967656) (lf 101715094462613) (lf 101715094462613)) (node (lf 140200551833759) (lf 7231916385199915925512) (lf 140200551833759) (lf 140200551833759)) (node (lf 16040927463) (lf 7010555475006696325162) (lf 16040927463) (lf 16040927463)) (lf 3342703)) (node (node (lf 57727112241161) (lf 7822320309438543102010) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906181) (lf 17181081620) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129856946281) (lf 1098979476094484530) (lf 62129856946281) (lf 62129856946281)) (lf 113262784528428)) (node (node (lf 1071953479747289230) (lf 1044957718224109576) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1728659) (lf 127555160834096) (lf 1728659) (lf 1728659)) (lf 1693419988264484952) (lf 92367030124560))) (node (node (node (lf 9961593089371192508422) (lf 7600815249972386922526) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105015911276715) (lf 950373883201585212) (lf 105015911276715) (lf 105015911276715)) (node (lf 12986944728738600517712) (lf 6936777502612443775012) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359035)) (node (node (lf 12550660251) (lf 9371873823335123632168) (lf 12550660251) (lf 12550660251)) (node (lf 141300197744817) (lf 1153051256106614792) (lf 141300197744817) (lf 141300197744817)) (node (lf 132506789404841) (lf 8560136020396645777450) (lf 132506789404841) (lf 132506789404841)) (lf 3416479)) (node (node (lf 128104984289445) (lf 1144016568390189114) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906513099) (lf 828760197903564820) (lf 15906513099) (lf 15906513099)) (node (lf 141303419363505) (lf 140750240546878) (lf 141303419363505) (lf 141303419363505)) (lf 900827140743299136)) (node (node (lf 16174686377) (lf 14161412144) (lf 16174686377) (lf 16174686377)) (node (lf 581655) (lf 12752191550) (lf 581655) (lf 581655)) (lf 115457101795695841518534718) (lf 1080969471201902608))) (node (node (node (lf 10134659219) (lf 7822257243650597011486) (lf 10134659219) (lf 10134659219)) (node (lf 12953559227) (lf 90169080578056) (lf 12953559227) (lf 12953559227)) (node (lf 1876131) (lf 1153024869706203172) (lf 1876131) (lf 1876131)) (lf 3457353)) (node (node (lf 999903581552427150) (lf 14227767340) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11953940559313576148996) (lf 828752500919402510) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726091) (lf 9002812845468741419056) (lf 15906726091) (lf 15906726091)) (lf 13087211536)) (node (node (lf 10994736873683535806474) (lf 12885884992) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 131405532684431) (lf 107763145932836) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464106941382832) (lf 8560226102284798001212) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 1144037463741677664)) (node (node (lf 3422855189) (lf 2097363) (lf 3422855189) (lf 3422855189)) (node (lf 9076798002143725928598) (lf 17181425726) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141304358772929) (lf 17046683664))))) (node (node (node (node (node (lf 1597575) (lf 86871619387416) (lf 1597575) (lf 1597575)) (node (lf 7852236821) (lf 1004396186398179364) (lf 7852236821) (lf 7852236821)) (node (lf 5973385241) (lf 127557308317776) (lf 5973385241) (lf 5973385241)) (lf 1157564758318907584)) (node (node (lf 1220629) (lf 9371783745845017919518) (lf 1220629) (lf 1220629)) (node (lf 69823350956091) (lf 12349145096) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990891) (lf 8560226089090658467876) (lf 1990891) (lf 1990891)) (lf 3539279)) (node (node (lf 1351843) (lf 983084) (lf 1351843) (lf 1351843)) (node (lf 15369674949) (lf 8560036925811680657422) (lf 15369674949) (lf 15369674949)) (node (lf 16846250155) (lf 1062950678941237296) (lf 16846250155) (lf 16846250155)) (lf 819744752580083736)) (node (node (lf 59926672416811) (lf 123158724870216) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092016033906830) (lf 134151425392676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 8781695117560772362300) (lf 16577880243) (lf 16577880243)) (lf 1335416))) (node (node (node (lf 11208302727) (lf 7379535382582227583000) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651925158) (lf 1004399485067329574) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761883) (lf 6936723459416915230756) (lf 761883) (lf 761883)) (lf 3490065)) (node (node (lf 10671546503) (lf 92367030157352) (lf 10671546503) (lf 10671546503)) (node (lf 12953575583) (lf 8781388844198808289288) (lf 12953575583) (lf 12953575583)) (node (lf 15638241445) (lf 140749837746214) (lf 15638241445) (lf 15638241445)) (lf 3195235)) (node (node (lf 15503532199) (lf 9371900852629469298742) (lf 15503532199) (lf 15503532199)) (node (lf 44535120437257) (lf 96766955749396) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735783) (lf 8781587024572645507120) (lf 140203907735783) (lf 140203907735783)) (lf 10940039198)) (node (node (lf 16040468647) (lf 139652204838996) (lf 16040468647) (lf 16040468647)) (node (lf 132505178595529) (lf 114360618450986) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523800631) (lf 8781713142954398154832) (lf 8523800631) (lf 8523800631)) (lf 1080950779503951888))) (node (node (node (lf 110512261111943) (lf 116558433779736) (lf 110512261111943) (lf 110512261111943)) (node (lf 34638710399019) (lf 140751649767472) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321749) (lf 828759099465662500) (lf 6510321749) (lf 6510321749)) (lf 3260711)) (node (node (lf 828746454143238280) (lf 7600959370658021179432) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1441187619047702576) (lf 846777894142705672) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040911047) (lf 8781442906086034505770) (lf 16040911047) (lf 16040911047)) (lf 3506545)) (node (node (lf 97318121824421) (lf 113262180548666) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443769540) (lf 6936714443421567451156) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129856716849) (lf 8707718984583891894322) (lf 62129856716849) (lf 62129856716849)) (lf 139651063988268)) (node (node (lf 35737416605737) (lf 1004392886789505044) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974708232082422267924) (lf 12349489202) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17114816755) (lf 8053424144))) (node (node (node (lf 26939175854089) (lf 10603560990) (lf 26939175854089) (lf 26939175854089)) (node (lf 7010609527555859234970) (lf 140752455172156) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 141302345441489) (lf 936849888569327652) (lf 141302345441489) (lf 141302345441489)) (lf 3408193)) (node (node (lf 12617728148) (lf 11275272232) (lf 12617728148) (lf 12617728148)) (node (lf 869299194305118384) (lf 96766553096206) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1080992019110461608) (lf 1153029268155433002) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3473791)) (node (node (lf 128105521225897) (lf 8855337980866691924032) (lf 128105521225897) (lf 128105521225897)) (node (lf 1712325) (lf 1098979474081218580) (lf 1712325) (lf 1712325)) (node (lf 141303419347153) (lf 1062977067757174888) (lf 141303419347153) (lf 141303419347153)) (lf 13422362659)) (node (node (lf 102816619585683) (lf 1827000) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777863) (lf 16376070260) (lf 1777863) (lf 1777863)) (lf 141304358953151) (lf 13422362640)))) (node (node (node (node (lf 1409359877) (lf 7084306412609045069848) (lf 1409359877) (lf 1409359877)) (node (lf 34638307680295) (lf 1004400584444756004) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901705) (lf 17181573200) (lf 8120901705) (lf 8120901705)) (lf 3195139)) (node (node (lf 14295441557) (lf 109961766567966) (lf 14295441557) (lf 14295441557)) (node (lf 34638576148511) (lf 127552476479496) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990819) (lf 8707908128071660404772) (lf 1990819) (lf 1990819)) (lf 3359063)) (node (node (lf 1351717) (lf 7822257256844736544822) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 6936768483318561112078) (lf 13893181639) (lf 13893181639)) (node (lf 1639371844329750628) (lf 7674692308155511570480) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 10939990040)) (node (node (lf 33538393350181) (lf 116562057658446) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523123217) (lf 97867675353126) (lf 44535523123217) (lf 44535523123217)) (node (lf 66528306159701) (lf 9003074060844199149628) (lf 66528306159701) (lf 66528306159701)) (lf 17047249022))) (node (node (node (lf 11208417415) (lf 837753101628162072) (lf 11208417415) (lf 11208417415)) (node (lf 106115288719529) (lf 1004406082405629994) (lf 106115288719529) (lf 106115288719529)) (node (lf 1007691) (lf 1153012775078117412) (lf 1007691) (lf 1007691)) (lf 3424537)) (node (node (lf 1261021641035644936) (lf 9371765736944066543656) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015911309471) (lf 8560036922513145774088) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443547845) (lf 8707718977986822127654) (lf 16443547845) (lf 16443547845)) (lf 3309929)) (node (node (lf 8486322021408760414342) (lf 131953610063926) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485877768) (lf 104463537258516) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17114734831) (lf 8781695110963702595632) (lf 17114734831) (lf 17114734831)) (lf 837761900606865448)) (node (node (lf 12819193999) (lf 139653010145376) (lf 12819193999) (lf 12819193999)) (node (lf 16175079633) (lf 17181261866) (lf 16175079633) (lf 16175079633)) (node (lf 17114783927) (lf 1153051262549065832) (lf 17114783927) (lf 17114783927)) (lf 819747494782369808))) (node (node (node (lf 109962438189190) (lf 10201530392) (lf 109962438189190) (lf 109962438189190)) (node (lf 105016045559987) (lf 1098994319501459506) (lf 105016045559987) (lf 105016045559987)) (node (lf 778271) (lf 7674638258362913259556) (lf 778271) (lf 778271)) (lf 3391789)) (node (node (lf 972878684850667656) (lf 109962437656616) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 175926223028272) (lf 8560136001704948105224) (lf 175926223028272) (lf 175926223028272)) (node (lf 1908841) (lf 8707664936990316838954) (lf 1908841) (lf 1908841)) (lf 3424633)) (node (node (lf 97318121824393) (lf 116560715481146) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443769480) (lf 6494019607249497178132) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129454063665) (lf 882808893406216252) (lf 62129454063665) (lf 62129454063665)) (lf 107214598504502)) (node (node (lf 62126769446957) (lf 140752454844436) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098995421161226388) (lf 114361155321906) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16846250171) (lf 12214255632))) (node (node (node (lf 1225005488064806920) (lf 8264961087021922041886) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 9224218816401005428890) (lf 1071986467847127148) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140752589668560) (lf 140749837729828) (lf 140752589668560) (lf 140752589668560)) (lf 3522881)) (node (node (lf 10551960982613777399822) (lf 12482723884) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1153027620231119024) (lf 114358739402766) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1080992018976014504) (lf 8707908131370195288106) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 92369915805712)) (node (node (lf 8560118009301034123428) (lf 8265069192104676802624) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 61028331806735) (lf 91270471270436) (lf 61028331806735) (lf 61028331806735)) (node (lf 141303419314353) (lf 140753864425588) (lf 141303419314353) (lf 141303419314353)) (lf 1144024269602144328)) (node (node (lf 1089973376620322978) (lf 14966833214) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 2023635) (lf 114361826410556) (lf 2023635) (lf 2023635)) (lf 9445881521099734106334) (lf 14227767312)))) (node (node (node (node (lf 4630683653) (lf 9371702677753190219800) (lf 4630683653) (lf 4630683653)) (node (lf 101717107957927) (lf 1004406082002976804) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368585) (lf 17181769832) (lf 14564368585) (lf 14564368585)) (lf 3293449)) (node (node (lf 3691192343) (lf 116558836432926) (lf 3691192343) (lf 3691192343)) (node (lf 11732417495893935570974) (lf 17180983304) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 7047258149) (lf 1153051257985663012) (lf 7047258149) (lf 7047258149)) (lf 3318163)) (node (node (lf 125355601207458) (lf 9371783759039157452854) (lf 125355601207458) (lf 125355601207458)) (node (lf 13893165191) (lf 8707709957593427836942) (lf 13893165191) (lf 13893165191)) (node (lf 131957302051044) (lf 1153024870511509552) (lf 131957302051044) (lf 131957302051044)) (lf 819744752982736926)) (node (node (lf 11068316686594672508964) (lf 9372026966613175435342) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 62128917192777) (lf 134151559610406) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443654372) (lf 1153055657642852412) (lf 16443654372) (lf 16443654372)) (lf 83570936971280))) (node (node (node (lf 22541666230281) (lf 105563317338136) (lf 22541666230281) (lf 22541666230281)) (node (lf 864792845495894168) (lf 950363986791481392) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2056415) (lf 6936741473815424745508) (lf 2056415) (lf 2056415)) (lf 3359007)) (node (node (lf 1261056275853262856) (lf 7379562412976084877352) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 140200551866527) (lf 8707628889501600137224) (lf 140200551866527) (lf 140200551866527)) (node (lf 7449944167) (lf 6567833617236861780010) (lf 7449944167) (lf 7449944167)) (lf 3162479)) (node (node (lf 57727112241189) (lf 139650191573046) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 129752305074196) (lf 128107132035271) (lf 128107132035271)) (node (lf 17114718415) (lf 1153051258790969392) (lf 17114718415) (lf 17114718415)) (lf 11275624488)) (node (node (lf 16040583311) (lf 1004392885984198664) (lf 16040583311) (lf 16040583311)) (node (lf 1745107) (lf 104465416306736) (lf 1745107) (lf 1745107)) (node (lf 1693419988264583272) (lf 1153055660864077932) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 927833887449874448))) (node (node (node (lf 43431850270731) (lf 6862945487022662680606) (lf 43431850270731) (lf 43431850270731)) (node (lf 138001394393267) (lf 134154580066420) (lf 138001394393267) (lf 138001394393267)) (node (lf 1826975) (lf 9002803831672416895012) (lf 1826975) (lf 1826975)) (lf 3424567)) (node (node (lf 1302683) (lf 8855364989270316662824) (lf 1302683) (lf 1302683)) (node (lf 141300197744829) (lf 8560226073697495678984) (lf 141300197744829) (lf 141300197744829)) (node (lf 66527500509225) (lf 140749837778986) (lf 66527500509225) (lf 66527500509225)) (lf 3539321)) (node (node (lf 128104447402121) (lf 9371954898024021098554) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925323) (lf 828759098391920660) (lf 1925323) (lf 1925323)) (node (lf 132507192107185) (lf 1071960077756121148) (lf 132507192107185) (lf 132507192107185)) (lf 102265521111098)) (node (node (lf 62125695639569) (lf 14966636582) (lf 62125695639569) (lf 62125695639569)) (node (lf 729111) (lf 134152364916786) (lf 729111) (lf 729111)) (lf 14093884496544902398014) (lf 12482723856))) (node (node (node (lf 1225023082331250696) (lf 9371765731446508404766) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 35738222026797) (lf 140753462091886) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925349) (lf 8560136017098110894116) (lf 1925349) (lf 1925349)) (lf 3293509)) (node (node (lf 999886538786652302) (lf 13422362668) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630403) (lf 134149948997646) (lf 1630403) (lf 1630403)) (node (lf 7449960491) (lf 1153051258388316202) (lf 7449960491) (lf 7449960491)) (lf 109964249595920)) (node (node (lf 8560118009301034107016) (lf 116561118134336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100949364644900102929432590) (lf 12349374500) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9445818464107210014896) (lf 7674728343549600366652) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 14228676692)) (node (node (lf 4094058533) (lf 15839518828) (lf 4094058533) (lf 4094058533)) (node (lf 2023623) (lf 134153036005436) (lf 2023623) (lf 2023623)) (lf 9408965512754617893054) (lf 1144046255204073488)))) (node (node (node (node (lf 2617319431) (lf 819738703118647320) (lf 2617319431) (lf 2617319431)) (node (lf 135802505339063) (lf 1098994318561935396) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564270233) (lf 134156391448686) (lf 14564270233) (lf 14564270233)) (lf 3326223)) (node (node (lf 10268893319) (lf 131951999451166) (lf 10268893319) (lf 10268893319)) (node (lf 140200686117051) (lf 6936714436824497684488) (lf 140200686117051) (lf 140200686117051)) (node (lf 6778560549) (lf 6936741474914936373286) (lf 6778560549) (lf 6778560549)) (lf 3473761)) (node (node (lf 10847144904496058220550) (lf 109963377180726) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 40136939708425) (lf 1153051256509267982) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503521126143666995278) (lf 8560172052492199690288) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 1008913529518686238)) (node (node (lf 11879669903) (lf 123159530176596) (lf 11879669903) (lf 11879669903)) (node (lf 14027448521) (lf 12349423658) (lf 14027448521) (lf 14027448521)) (node (lf 16443539668) (lf 1153051260133146692) (lf 16443539668) (lf 16443539668)) (lf 819741997224149008))) (node (node (node (lf 79791760533807327459983364) (lf 109961363914776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 864792845495894168) (lf 1044951123838697520) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2056395) (lf 8781415881189735350308) (lf 2056395) (lf 2056395)) (lf 3522847)) (node (node (lf 101715094462601) (lf 8855301938875533361192) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325151) (lf 7674638242969750470664) (lf 17114325151) (lf 17114325151)) (node (lf 16577798375) (lf 7231916403891613597738) (lf 16577798375) (lf 16577798375)) (lf 3375473)) (node (node (lf 26940786647049) (lf 109963645616186) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595131529) (lf 6272631656766815633428) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856946257) (lf 140749837844530) (lf 62129856946257) (lf 62129856946257)) (lf 131954482479148)) (node (node (lf 1071961176731369614) (lf 140752454746120) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1744981) (lf 129754184122416) (lf 1744981) (lf 1744981)) (lf 1693419988130267224) (lf 11274616848))) (node (node (node (lf 10671480967) (lf 7822176178857304195102) (lf 10671480967) (lf 10671480967)) (node (lf 105015911211163) (lf 1004417078730031164) (lf 105015911211163) (lf 105015911211163)) (node (lf 12986944728738600517712) (lf 8707664933691781955620) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391803)) (node (node (lf 12550627475) (lf 1008898683561574440) (lf 12550627475) (lf 12550627475)) (node (lf 106115557171377) (lf 1153055654153191432) (lf 106115557171377) (lf 106115557171377)) (node (lf 132506789388489) (lf 8707709972986590625834) (lf 132506789388489) (lf 132506789388489)) (lf 3359103)) (node (node (lf 101716168319113) (lf 139650460008506) (lf 101716168319113) (lf 101716168319113)) (node (lf 1712331) (lf 6936777493816350752788) (lf 1712331) (lf 1712331)) (node (lf 132507191877809) (lf 140750643200068) (lf 132507191877809) (lf 132507191877809)) (lf 1080971125838446656)) (node (node (lf 16174817457) (lf 14966718512) (lf 16174817457) (lf 16174817457)) (node (lf 974871) (lf 13154844740) (lf 974871) (lf 974871)) (lf 141304358985975) (lf 105561169854480))) (node (node (node (lf 12013707411) (lf 8264979101420431556638) (lf 12013707411) (lf 12013707411)) (node (lf 12886450362) (lf 91268592222216) (lf 12886450362) (lf 12886450362)) (node (lf 1925351) (lf 1153025969217847332) (lf 1925351) (lf 1925351)) (lf 3359055)) (node (node (lf 8191210140077751713934) (lf 15033172012) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 6936714440123032567822) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726059) (lf 846777896827060272) (lf 15906726059) (lf 15906726059)) (lf 1335312)) (node (node (lf 15772115115) (lf 139650862661696) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125297862) (lf 114360215797796) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1990771) (lf 8707800054874742849596) (lf 1990771) (lf 1990771)) (lf 131954482544752)) (node (node (lf 7852154917) (lf 2097247) (lf 7852154917) (lf 7852154917)) (node (lf 1777753) (lf 114362363281476) (lf 1777753) (lf 1777753)) (lf 141303419248833) (lf 6198817661073102192664))))))
set_option maxRecDepth 524288 in
private def p23818 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c3e0598f0d8c5e19a21e4c3b7079139361db8e4c9e17135c207803b061a0e3c1974f098d4a3c1e33782d09e0b1544361c6c50d853c0e33282ce9e031b8433286cb0c560b3c2de8145016d3bfe1d3833c9cab113c72a4e6b850a02541658e531cd53bf615880dd1bb23be277dc29304d311341344ee388263b8a738c44d1ce13be622b80a901ba03fa725c5af08aa392a77bc3550889392e1588e4a9deb06d4120822a9c97392c2e585f71de714bc3054ed99db216e272cc40b1b86164c72c42278c6e1b7c07684330bad089611283fb044d3afe75f85b484d309a40764ef1811e3bbe0508419019539de22b8e769ddb0ac47254eeb8b460a1c7384ee981da3b9e72982ce9dcb39441664e13876e384a771c0b31c92371a32ac24d0caa197e36e865e8c1b183410846538dc2194a345c68b0dba3b8636685b89d1f035c22b809d083a37046b3846d05ae0b6c74780e69dbf0aa45fe4deb876a111c6e185931bd5183630686529dbb3a04365468f8dc21a3c1f04edb8b5216b42484ed9840e02ca76bc4331cf53b560fb8b769cd3111c2c98e688cdf19c43374ed38dce1a0e36286829da300e405b4ecf8b4a372a6e6c457056e3732766c40f1d9713442de4ec988a23b0a73cc3511cf13b1e14c827d05cd0a8e06b82a288bb10241cb845c9d8b0eec2224e79855a09ac13681e91cf13b0e05482b91b813b0601c8a829d7f0f6c19746a188ae1a8275ec3f507f61a8614e8dcc8a6b199433686e10d4618dc350853501d939ce73980950d4a03b431fc6710c7d3aee1028c629d73084432bc6d10cad3ade34e862f8da218ba75ac05f1d6702340064e559caa03b2758c6650cda1b8435186370d4203b421384609cdf0a2c7378e7e9ca3394436f4eaf88ae0acc6e64e4f88ae0acc7274ead8a5a0dfa755c455055603e422185f09d53025c1478ea49d4f11541558dc09d1b3a3431b4ea5881a112406a8e9701d93a161dd85c70b1513a625084e88c7b18f474282cc9d4711542e582b70bed0f361db83cc87930c041e44ea18942145a74fc0a91b813a761db83c89d371a8c3504e9980fe07b274bcdd501653a5604a8e6a9d27115415f852f0be93a462e5827e8a6b0f5c23045338a6614d424845278a42149c2484e8f819e008c7364e65889a3992746c6e10d310a8e22b82a3015203e2732c4610d321b8431b86df1cc9399e20383b51ccd196e338865a9d17370c744c2cb1d0f1a84742c6a30cd93a0e34c8e818dc21b7a73fc44d0b4e0a2c2eb4e7d810e039a73dc44d0b4e0a542eb4e7982fe124273bc2af0152373273ac12b045939ce20684609ce3175c737c6df0dc219941654e6d811600326f5cdeb078939ae227828501aa03b2734c3b508020f146f58dc29ccf0f14059868b0dba18b2732c0ed07be175a731c2b50be1398604e80ca9cbf12f42f74e5d80b201d272dc6a30c7939662dc8e578d421a8c36a4e558596394e31b8e518dc21992727c09d1b99382e2288e0a822700640894e4d86020f2a265c413016d132626584c907f9392e2e585af0be138c608484cb1c61020e243848b010607ca724c6d50c671a8c3194e478942139a199c4a5066613aa0c0c10b030105ee080824b031605ea722c4ff0301390e24385168d6b159425084c302a2139a27bc10d0d6905f627b805302f93906086858503e119de34b86769c7f0d8c2224e3d8952165a71dc361088938e6189800c87830bcc1e082fe8a2313cc2884e378946387a71ac53b09cd38ce20b83fc9c6300c40974e2f89f2145a716c0df001938ae14d82669c53155428b4e27894e046a306c6e10d95000630680008c1f183c0004e25895a145a30ac6150c69388e2568116896312c408bc107022d1ad603f8e108c23184435a46438db2190a1bec2f7005a0df4263831882f713d40bd4e2189f613f42224e1f8b0a165a70ec5690a2d386e06d826a9c3312c408dc1070235385e08384a7022d38561f5822a9c27105c1e64e118b0a07ca707c159022b041c08a4119820e12cc08c4e0d8a120602705c41508d538260828021023d381e37086369c0b12942724e03821a036406d81f291eb007c25c811e914f229c26a88f49c0316146ffc4a30b2937f62d18dfb8b7a37e61678df78d9e1b443344df58da615b6362867c89df15b4276c4ef08ea13b26f9c13b02662a8a6f8c45107420d541c04d6781ae03da19ec4531bbd0cce19e833307f93416682854f0a9a359a682cd050a92341a1a8c5cf0b9a12421a5c35107ce0d2a281c1070966046a280c5030a0211126f7c0d9001937b620f80ce9bd71a6c6f4c6dd0d15379e5be8159177105ce083810902e51a1622a83fd0bbe11122f6c45507fa17b422246138c261a126f2c2b3057e22d21ecc3df07b2175a6f1c453061e0d541cf83809bc311441d28ddf861e0e126eec5cb0be511a622883ab08d1376e1aa836c9bb311542d785cb0bee06cc1364dd78b9616240f94dd58c6e1b843154dd3889e03542e280ef04d3175c31e86a30dd103462848444818f03441f580c684b309640c0426784d2110c1334dd1896e13dc28f4dcf84ea0b2a6e6c0dd01f1372e0f282109b9301241a64dc7882616e26e2c2891b7d10862a1853f1b090f461da83d108420f126e1c4490802111c2304dc181ae03e26dfc09901d936f6224839d081a11926ddc48b08ee046a6dcc07f03e1) (q (ReplayFast.packedGroup 6 0x172c1354feb836a08aa7d9c0591f660dd27f4c17f04d93f9e02c80ea85d3076c1744fa781aa3e9a7f2c5a5012e148a320c6790c813d6e04c8f5a9fc71aa42de4fe18d261b527efc6910dc93f7670380ee9fb718fc36b4fd99d3611827ebc5830b2d3f5635485b89fa7172c2fb4fd1840a2dda7e7c30f06fd3f36021809f01913f2e26985be9f930fa41fd80c89f8f0fec0654fc580b203ba7b2cf6507893f0e02f800c9ed30e8c1aa8f689f8337bc0734f91861a3e426edc3a31bb53afe01d84d71d7d3efe1bb80670aa1162e0f4858a9f7b169472c4fbb813a359a7dcc239019d3ede14780d508bd3d3e04f8f4e9f6b146c1bb837507ba3ece21880ea9f630a3c7674faf804e05ba7d6c2fb0b1a3a727d5c3f7070d3ea61db844506c20f2a31ac09500b218d4059468b8d160f127d3c2931e5d3e9604b80b49f47113404b85a70d261ba42ea4fa1812a01640588f9f8c5e3dda7cece9108893e6e20d846a9f3302a415c80f89f2f0c3402c8f771f2b19ec1974f5b81aa3d6a7c9c02300993e4602c86d89f1f172c2f84f8d8d0618ea7b8c40d1ee13e2e0598f8987be16e27c3c30906d93e1621785d49f0710cc2eb4ed79c0e3a046dfced71b7d148e2c980891dc50d661ac852306fd3e062d185d49eff09942224e7b9cf63b747a84f7d9ede392478d4f7b81ba03fa7bcc3550a6e0e0a7bbc6390d021b627bac5c51ee7168c2eb4f278b1a3c9a7b8c08911e93dbe04b80b68d2b1a543564f6d8952145a7b5c35708891b6e05586da9ed314c41c14f679d0611827b2cde90d36118247ac44711e9184e30986c69ec712042cb4f61814600327afc40d08c93d761f58d668b3f0d541bf45998b3e11e42cc4ee1878a399c6f483df1dc13d6e2e2828f04d13d16218837291eb086434d8de911e93cee09181c09e3b048c1154ab18d522ac46f982fb0b1a0f3a6ecc0b70c5e3762758ce5708c937ce26885be9bb31a742324dd38d321192558c67b0d52134419683db0b7923d62c983c48f870c3c1a346e181561b7601483fc8db7029400646d988963d12224c4491d6114d622485348da3035478e46cf855a3762362c2931ba51af61038f3a8d770e9c55846b7838e1f0a089c49f02251ace09c8df28d4704f447a40ef889e03ba232c44908c9047e081811e8243040c09042fd85e60bf217fc2f305fd0f1e1da83c686e7112c1b943c5876a0f121e1c3b50785118e22484628baf11342eb40f3889e03ca075c44f01d503c622780f08bb311342ec45d5889a17522eec44d0bb90de6225837886ef112c1bb437188960dc21bac44b06e91a4e35186928c4f1a8c31346958db61a52307c6db0c1d19d636d86748d631b6c35946258d8a1892348c6d10d211aa636886ce8c9f1b74327465d8dc21972331c6630d791a5e33186b08cf3198c33c461d8d2e187230bc6970c2d198635d866080031b6400046a78db21ada239c6a908e51a56353847287c31a541f046918d220f82349c69307c13d662d18efb8b8a035477d445d889211727abc4a30b2d117e04c80ed889e03b210cc44908bd02062c28081043207c21e4c41707913d5606b8f53813a03e22edc44d0bb53d462d28dc69b8b113c6e24e5f88aa397a74cc10d1d3105f6082817c9acf115c6b34e11821a38426eec4551bb9375e0868dd686130bd4184458b8776162a12cc10b04b102161de8084825f0424097446f88a211ba236c45108d911ae228846a879f0edc1e743cb876e0f2a1c0c453070111c6228847086330bdc18c438388a60e0a1bfc45306fd0e162298384870f114c1c345f788aa17da2f7c4550bdd17ce22a85f283e704340f941f5821a07d20f8c10d03e107b608681ec83df04340f74db9821a36e207ec45701f903de22b80f681f3115c07c45f188aa17c22fac4550be93ce620d8f389df30abc77c4e858b523a12722c10b1c8938360858e0c88d3106c2344f4f801a39b404d80c89e9b114420d83b108d53d2e05482b901ff115c07f4f49888e399a761c4571d85370622b8dc09e8f025404480b29e8b03ac21883729e87000c0484ea5812a3a927a0c0dd056603ee22b80fa9e7f3b742dc4e9f88aa0af474f4e5f8b5a397a79ec5a31cb13cee1048c649e7311441d5846a9cc711542e58e628cfb1b141ed867d065d3c56209803d09ae3c52230c44908c13cde2d285b89e6b104c01e84d71e6702dc72485bc9e630e841b64f2f889e02540764f2d9bee0b22795c3970aa13ca604380ae9ca339441674f27810e0f3231bc3d70c6d19ee368867a9e4b3adc0574f239e1a02da78acf15016d3bae22685c51dd53c862de86cb0dbf1b8422686df0bad3c7e2e2844d0522169c2eb4e659cca0f5c1ea82689e3b102c2e282931cc93c6e2d285bc9e33115c15f80f89bbf115c0318dde9e1f3c3c1684f178b26399a774c44f1dd118de22782cf0cca19a437086d10c6e1b3c0768f1587be16f2479c4d309ae23ca780c30d065d089e14685a3089e02542098f01044d39ce2278e729e2702540594f1182662eca782c037016d36fe22782951b7d3bb622a8eec9d5b031c06480a104712ac61878eac954f15b431846719e0a1b4a314c6710c51188e317862290332b645538137156119fe370867e8f8b12f429c47c383aa074c3e24791806e00ec40c40b98f8600f43c840af81720f5c05746358c6a112c1ba86710d0d) (ReplayFast.packedGroup 6 0x82e117823505520d0434487d5063e10142d285bb07a2164c0f286930112025c2cc89cd16c2082c18e81ed0ca2036432980e71d9e0b841478469111d1a4e18f83d1105a1a4a43fc80710e702647d8469388de10141da85bb10e61694403844f01320a3c1d08ecf10861964186869290e711a441f482d8bfa406a18fc3d10b32164c18f88308fab0aa42dd889705520f4411a822f0faa17f481047d58682026434485a505520f4423487d5105a24f2415ce5b0cb11f5623683ff08de0e241a080990d120aa41e8823510e620ac3ea80391ede18ac703867f1f22250c8188ff9129521ce1a080990d121694416c1e501aa0a3c10886591cb6117a344c9a3046a0aa434483408d43403407946898b760f444278089080e256c41688a084172d8410581ed04e603640734341845e24cc1178341124916ee06b80e705c2409a1e8c0db04fa039a1e2cb2d03ee2c821a0c593055208d4117859910420c7e0448b3a85530d04117823507a20aa44928323010e37ac49542a9846a0f4419185bb063e166411786a11d32021c43982a9133e253c7548846855308d41e289550b26079414782a91a910f1622380990b260f1434486531e923ec44184873912e226c8268806909316646114341863e17f411a846d07fe11a42dd83d10b323d0c11786a11d32021c026884910e620c44109029068121ce4398925123e1f3c2c9903690e721cc4a78985206a1fba439c5a5012a113c2c9831d068224fa424c875110a223c40387ab112e079401c8593158920b606a828f01323a5c22f46cd861a3e82346c181036617242fb45bb846a16ec18f43d1863e08d411786a1010e256c499884f07a226ac75488a10b77414475343d1845e24cc350895b03ca0c7c74c85fd08da0fa41f58eab11420a3c1548bca863f1a8411a822f063e404a1a0c1e517ad0c7e18f8459045e1a8411a8087204210141e88341122a257c41880970b26113418e902b127d0d061a083d18b4a168c49b4341a036164c202868b0b72109436586531d023f9406b8341126e22940f28097051e08421a0c5d71e3e0a4c43a431f845e1a8411a8087063e0c8c41685a5204240cc4aa431f845e08d404386a1063e035c1919021068226bc2c985c51f490d06223904b20910c7e18f83d1204240f472c834112563d6c4d7431f8b760c7c4248928863f0c7c1488295110516ee34683230b76249c4118877125a111c04a8f168d1b1694439868d1cb21b32346c68d12ad21ce2d28291052a0d0472c887c8b77168c2dd882c90df060c0c8818f19bd21b60c4818b1a252126489893510e60a4c6cb482d922e168c45146cd924e254444c8ea910911a36147889c8b770a4c4364341a08a0d04488882d129221fc4ab85931d7639ea191c40b06810c761da831d0d121a346f4868f0c2a1b3405a83230b7521b6437903310d9228e4889033121d0f462d29047208a168c48b8ea510ed0c7e4d688a312b90c761da83d1078e0c7c05a862b0c2a1a3c36b831c863f0c7c194868f0d9616ea7d0c0391f41415e21284609147228c7548850868310142098844866f0d0419b83fca0ab130425f83fca0a70e040db837ea06b00e40f28a849d7710943454d97922621cc752881e9a9706240c78cca9937326c6a58ebb1a89352e0fd81ff18f9326e64d8d4b1b2d40be8179034a09b025c2c98f48a067164c821502fa05e07ec8195043888e1a2a81cc0971d9d1a8614d86a09feb025c05946a1a0720b947fa9043046a09f4048807d00fe1a84826503597ee40d45eb504d8b3208bc82690530b262fdc5eb8bc303ee2e1c0a4811b172e12b41078c1b032623b2829c925112e0a544d3504da09a2fec0fd8bca9feb08bc8219053114226d47fa8932a0a708d406d829d01f241460518090a09f02cc75b84609feb09f42d38099052a3fd4108904d03f60a6c2cc8bfaa09b2fac16d8bf8a097164c2d2868aa093101449b85930b461a2a823c5a30b4a208a822c5a30b4a24b2821c23504fa0a7c7f6904180fe024281fc4130d5218bc2de83df016540f644b88751f7a226a81dc5851b7140e613e81db05d940de01c8a94a06b07dc5c35033840a2dd2817d02f179140c61d4846ea05f07fc5bc5023884e10941344d4b83ee352a32dc65b0dd5404e811884e9fcb3e9449b8fe510a53e9620285a30d1616e422386cb0d9a1b547408de90c66175c1e38e81089a0ed480d90131e3e3e9404b902b0d1e0c7c49f50138502113448a892b05263ce443a891f01f2024c80980b4a05b0ebc237502b9e722552814c593108d409e23682d307d603e2812cf511dba3c7a80dc821109e214c41885a5080a164c80d5023926626d44ad8eb99e3e0a4404b81e50b4e3ae2810c847124a269c4d1894f012e407e2d28f1f0522079475cceb90dc940762d2901b9e7e3c7a80cc39d08c5405e144809908920b2a7f6c0db1fd9405601b80ae85d308bc1745013863e1a3a808c4ff1c49403e2d79000a01b3e341bb500b9dae1a62804c2110ca618aa803c3a307054016013804aa0070be422250018a5e17d218ec31d0b753ffe2978ddc8433111c10c452d8a5a0dfa746ce8d1b853ff615485370be93fee1fd80fe9ff300e42688f7c9fef168c2914ff58cb2195c72d8dbf8dca36fa732c0d5052617147324ff3895a046a7f8c5a30b713fbe29b81c088e711cc33b82fc9fdb))) (q (ReplayFast.packedGroup 6 0x3322811c09b01093f1e1f48fc6825b04b40975021813e00ca80dc43d1bde0ff42428318a0270c4c0194877850a21da806c023009d402e15a8e631de63f4a371c41f0192032c02482388cbf1b8c32f824c8b6f16dc1ea85be9f9714c47e746718b2610140ea84d30ce23f2a38cc2bb0b5e02841198f1c8e2f1c5c38c800c8f970a1414487caa00b1c9c394800c9ff3027c02280c89fcb023c1e6492788ee249a682c5af0b5207c24ddc41b074a11aa053c3e708d501f6053807d001921de141828710ed26de4db89ba95573414555465581aa19527bec4131e093dbe2098f7c9be710246f9412d821204b243cc28b10f1340e1f38d0290ff0adc43f486d830621b278dc4131e3532f62098f6e8d77053c80244bd897a32f2344c4130d11044e22a86ba820304040894fe1882a0f2a7e2c5c5050e3dca798c51b085e1762739c63d01dd38ce1c283170019368e1db8e3295b30bd4246847b15b10b165ee82c5176535ae6758d25030a35fa659cd6b1aaa08146344c2d8b261dda480c2f505f23cc239fc4151d391cf639e87470a361cfa40cc901103204f40a18c2c98570bd4246847b08322b662cb8e9c8ee7174422244038806103c3b94aaf9b42348c2a08da291eb102c47a4a2b82b6045a480cad9196604d464846b3920228ac3598c2b027e2aba6e4c2931a0f175c651c3df01d9097e12f844498a32a74669819119712a760c1818b1a0d21ce4398c5c94bf107c17a82f709c6372251ac45507720bdc50dc5af143528be1498fc4945b106454e4a2b92022b046288135194528a60ae8e16943702841fe4a19965207fc59047c3874e1f0a50bc123055a08aa505c425086639ca503ca0b142e28bc0c78a06942f061450b4a0b946a282c0c48a2c94070a6c72249bf944a299c0c78a48937b297c50c426f821a042c13749b993be27ac0c789d28d47040c35149b7936e15bc5158a25026a26fa4dbc9b91406286c09e89b6937328a44dc8137137928a609a81431451297e51e818f14bd3ec608581810912003250bc183142d3e964e989df0306276a7d0cf091b853d964e989f70322277a7adc0d51e5d058e2538163022d055e0ab8f5a8c0f115422885730c0d04b6241812d00193d86261812e9277009c01181bc911724ec445490b8526242a7adc4c31e67009c09746d1888e1b42513c0951e6526ee7ad8a27137604d45054f5b9eb604cc09c89b69eb726e409f8a029e930dbc6e84127824e05ba458c28d05160a1c434485988aa115c458845508ae3d2442c829311893d2622a8457050a0a1c4324879852a0a4443c493b851e24ea793c021023d22c64588857116b0a3445a411f8976047a78bc393073a235a770c46308ca108c1e983728433100410c4edd823e136434bc6970c913b3e20e846c96bb3b3c5ae820318b53b3e0fc81f7168914a60318ef8862b14a418a837e9d970d541d18515060e0db26b0c33f094a0c22681c3f906720322612c40908c92aae6b18d030a9635824a1c5a312852a7604783ca95330c6c27249019202050409d8145153124064808143026e2aaa480cc25153923ce4798cdd18ee060c68848f391e606140c78c3a91e731440c48cc2914f22a447988a71201342e5ba8b8f026e2f42679cd8b19e606246494cbd8aa6391a625ccbd189606246854ebd8c521a9275dc3a108e132560f6823c8a0b14140c04c41988232540c38c569d6f092c5d74cfb83b60bba65bc18b166d309609e8c2498bf056c08a4c33986632dc67d818318bd32de0c3818b188930ce6678cb7032230ca758cd3d16ba082462d4eab882a11b2749c3e91d253a961f58e97854e3702746c40d073200e42328eb71edd1a5634a84d882e3042408381709cf702642d2840b052a408c726d00b08c137ae1c4846492a31aa431789509b2f102c1cb8eb11d95352604383d09a271374295857c99f318ec3418639089e33e2198c41309a200e405b8aa7066133e602c830d0d2210a41b94ac58a6e37724e6c4130165255e2098ff892a3104c4a88f50885f10bc1b849519e4e02ca4a5c5851c79161e0f785890b0e17c2487c90f1b8125262cb84af0795250e2dc8edd0ba924f620b8e4c925b3704051890f814e003244cc40d08c11a4e21f836c8c37037407d432387d60fe41a642a99d1a117a105c6750c3507b64878899046a082c19181ed0552164c22380891dc10aa60f6890f046a082c19182a9045e24b449e82e11042164c2d285b90d96194c4518692927b243c0f68599126b164c611492d85520f42493c4870b3507b611a890f055208bc0f68927053e0aac49288971056253a1e2c92d078a07f40fc8b78925b2ca45e4820316e924a60d980fe83db08bc492890f12520b8413e894f1056079444b80a303da2f62494c22f0552243c49288a3112e20ac1e8894e924f0f44810490f934608d4487884e9223111c7b2490f9132111c200822f011224cc04b904e9133082c44c89aa8c83190417e4873830633e2079c28f013221cc06a86591cb603ca44cc899046a082c425489984160aa444c899e8147028c6e048998b262262451c0d701cd22660448599167521fe2e58ebd0be120f62c68ee2905721cc4158fb6905b10fc2f947d5814e3d82349c87f106119560f2828f0caa21ca344c405081e20f2328c29b05d916ee2fe846d07d20fac75543419fc216f218fc0350691) (q (ReplayFast.packedGroup 6 0xb0c4fc85990c5a08ec5f3859320521834492462d9e720f1c4fc86890b3214ec15885af1fa6146431a86c109a218b40ec839b1776301c5f0816709d91b06344883f130a164c0448c0d1e2618bc30a86690dae16dc47b854f218518d63448389074218d4268862d03b2154436386c10d9218cc354866f0b6e0b441038f13205118b63f7862d0f3118d6344883f0fce26044c280950b26022473384230c6927e679c8e0b07120e844fc8aeb0c1a1e6441f86e110852bae48f87cf10420cc604a833093f3382c1c484150b96115415885af1fa614644fc84d1065a1b0477d855093f30edc41f87e71302104c06d8fa9010e11141a986348c5b164c04490850b6d0f1e1e3841d1e723b3c23585f907120e844c487f5132a0164370892f0c5a0edc2cc90a513f11b8602c840f0b4a0a2404c8cf901e118b64c48455056216bc0508fd307fa0df4263831915d61b841198a790076238a1e3cf390996382c23785990d1217e44d0884d13120224789862d0c2a37a436b90a5181a0f1c19285b689970e241d783a10fea21344c48995012a132a87dc41d08d60d9c51650cfa19e0754783cf070dad43e62fc902ca1ef1b042a84f8987ae3e22879c2c321e543d6161900aa1930f5c864432d89a2103c354832d07b63b32879c2811de543c61618e4aa1df2f9c6068c15046613ba876c94f21d70a146e750e983a60b3a873c40b202d43967258604a137134484d4dfb930a249420784d10b4a37ea773c2890132016477350e3a14a435283dc5af056241ea485c295121543861868340a1bf164c86a50dd9fca435a86dc5a30dbe0f5c6fc50d98b5e0ac47e94fd5851a168c81882cb07ae3f5433450d78b26267a6fdc2891bf518de0ec84d10c6d435606a828504ea43541eb8e54a1ab0a1406a82751b9e39548648668a1a7035414282751ce511c620d83a508e1434613980992061433e26985b69bf337e42dc50cd83b20b42865c23b17b543261ef8fd48d8b168c3624fff8bf20ad47ff50c7882a0f3271cc2f71c7143160e790c384f60b42310c62100e53eb611d8d6e944f168c51345bf8b4640c2196c6a90cf616fc7d6832ca1831f9c0ec8988a17f19a416750bd8b5e0aec2fb44cb807201641868f9f099540062d782bb200142ee02a80728cfb289c33e863086630cc472482fb0b1a1cfa724c4130072134405b8e490b6d42e62d782bb0be942de0c18c7ca16b12842725009838e0b42779c5f11de617da306c289012a02cc16585a5012a183410381fb20122732306c5a5012a3d443068ee2859309ec16450b3855a07026eace071d023752059c5a50826199433486530d5218bc1088f51040202ca858c47d091e165a857c5af0a5e048c2fb85c7014942b623a8f62a11b1b6c84650ab9ab2080c6364b5d96ba319469d81fd16c942a64258955206a25e2853cad91bdd42962c989a0a147132409745b3890612342d98f4e8ee7123424482f90ee5121623e848509c9428623d848309c93c7682a84e482df11f42428109020e13940b7468b880a1a2a306c1f90c1929460508a510116048c11582250b5607ca528c0a11f8e3c724e7ca25139e07f4528509f89a2289a84ec051152d426e2d185c505263c8284cc41501ca0f3284bc47708f2174284ac07f03e5424e6378cd70312356a848c95905262f72847c0e1088942361898da2a11738342225089831e325a843c1f718d93f6e7a88fdb1f6d421683386d4a10716645f3508183b60bc283ec1ed20f941fe06d85cb04d941f60ed82e6a0f714dc7e9507989463d8c273434d8626011c1a64ee3812a3b8a83bc477090e165a1b9c05906e541d62c185d108ee3f5a839c023009524c62d28930814b089411580a503e541c6094822aa0df02547f3506d8b5e17d2835c3e5088914ae22a8e0d088a137e2e4818086230c4c1a74305860a137c26d8e78860b105c74e83051cf216c4188812b0a561332834c2df17d1419e3198f12a0cb12a42ca4dbf8c7236fa831cce31996063c6215061862e0e1a82fc5a3116125264a483cca0b7169482d505d853e37727d7cfaf02ed416e20585b89c2b0fa470a4faf9f5e013282cc2931ee9414615082e6a01f0a942fd900ea09f0a7c7c74fcb874e3f2a498c5a3126101f603e8dc0a09b102c230869d0d5218bc7c5504b854624ba824c027009d411e2f081c09fdf048c0ed8fee9fcb10647f24a1787d20fac50b4efb839e07643e4491784ea3baa458c0951df5221e1448285122d21de4588877110d3b9e77380f0a08b0a3436f83d71bf918de06a82850c6e40aa81ec6b7039a22a281bc1d5039e22a281ac2751cd53b6604a85a3051a3b64728ce071d023942819c27b039a0b42818c28d1caa10cc738502b81aa0a147744ed98cca0b2c20986cb0c563b6236fc5a3051a0b3c774866508661b7a728c28d1bab3dcc2198f2e9ae30a1c6a3ce511f89350614280951eb637542654ce59c0e3a0407784331ee516f620985bc944f104c5134cdf82160032662c52f0576070258bc09101cd2c36629886d198929be2c9897694d7290c535854514dd2c0e58b8b0303122c32667cccf19ca351c1248d70999f350466f8245199d350612582471a81409e6dd81809e9f0bdc1dc83fc9a6b11f424284e502e1068e0d381a30bed33d61f58f4e999306740cd822a988331046648191030633d2664cd350316) (ReplayFast.packedGroup 6 0x48c85950db8c122fe286bc39708c93cb63658f2d0da9434e11d8bdca193198c32448b5850a22d2795c4d11e553c867ec866c8d73168c79046b18d621ae2846c40b2119430e04c828901e142a67438dc2a11b19943368f2d9d023a6c7965085821a04241164887851a221a4a0c285051a250279fc5a31e7e3f12371c23b17d11b062c690c683ab075426986e28cb3102c14490170d8207ec32c5067821a042c133402b805604ba81fc60517d12a9e05a8aa71e011a1e343863f01d50d0620983408a4f16bc15885271fa511fe23f8516a07b1b9435485b4a06f0b7c1718d6e9fbb122c28b4fd585be0b8c5f44f918ade182a7b9c02300193cb682b8f729dd30a2404c8ee8998b048c6624077873201da779c5af05763bca773c5cb06593b2e043903e9cf719bc1664be1875e11aa35bc6b7207a40dc3dd4a2f81aa28ba4fccf0d05a124d60ec8059050a39ca31bc1230b5e0aec115460d88160a342d180951ca2282c18cc6990c6e09a2183c319058627e430289350b460a3448b8bfd0c1a39ec1838e59124a0ab44a74307926a0c6416189f90c0a2f840478a2d1fca2cf4183858d0b2e3f542c281f917b1183618c82c313f2181449a828d17fa245c3f88955055a183486d81cd11fd24d65f08319058627e430289af0ffa24d40478a2d127a26341cc8367181d24d62cc8935134d399e26b85b69bf70c045164df383a60b425f0c2c3063227e43028be904822f8476c89af0ffa242481981cd0cda2f1474d81dd1b7a26ca5f0c2c3063227e43028be90476214c146891717fa0ab441849f986320b0c6e282c306322f842cc8f3913f23b644d3898d0ffa164c044803916762a546f5cf430099371620e8ecf15d72bac2354d978a62184a5f0ce0b1d562bae1d7860293f3166418c82c310a640a4146891717ce2fec41882ad04750d062d2834093db0fb422246e39e5a16da370c6e112791b2615a8fec8c270e84053859e89970d8451644c7874211aa1e3c15f02290df6183873e8663033c1158129009d0c6618c833106fa131c36483c70b26184c876866d1d3630941cc84ca8c2716347f286e321d6184c16546e3881619b42248e9b012a30941cc8798878f0c64198837d098e1b242c9858d078e43ac87683c9127d0f1e20585930b1a19943368e071d361194230842701de01541e389851bc6263c1c984ca878f0f247f283c68d93163416190dd2151131e19882850c260b0c198837d0b1a0a1418c8593129e0a2448a85af21e609fc2e4828117f22f6c30585e11fca090409181dd030206ea1bec331063243544aa840b0d920cc486a837d127e0c644aa840b0d8224542d782c321e6131c13f861317ed131e2cc8fd7098e0e2461286990d3a381c33f86a91f1237cc4ac8ecb128e3e443eb437da1aa0cc418c895508161b0448a85af06fa43cc364c6130d911b868468eb286fb43541be861384f623ba1bec2c306fa09fc5fb437d85861664309893d075a182c0728bf886630c64198858d0b2643c41be840f0c1a1b84371827b03f623b432cc5a501321962371d0e7059624942248fe5012a2082370c5cb05860a243a88753124a402c1f485a10b5216b474e8d97060e24bc29384910a2619c61ab817f0a1518362c6892b21ae18347f2884a86fb164c2c6837d08161b842d282890132439c0fd86598422196474d8e5b0ce11b8649283c9123d0df62c689870792435a198c31906fa103c19886e104f623fc36088ec8dc3103c370892b21ea0fdc2d08d970b7224bc36a852f1d3630941c4838b0b3e2482370c2891e6e37dc16546c9859619a4864844886fb0c6436485a10b5e0df413d88ff081616e436586d51c0e3a6c23084271b8a23b21bec6c90b5216bc2d083f707d21b8420590e71cb216e448f89250daa0df474d8dea8dc31b242d783fb06320b0c4c3892b056a0a243068bfb1096166404786e28d930c6487a46c19e6e1b2c36a8e071d3619c66e28637884e1182316c599098f10fc7eb8307098d184e21f83c906023f5c263c4a906d90df61e483011eae0d1a198c31921e10cb629790bc86330c641be853b1e720cb420e8ecf08d60e241d0833109a2131c2cc84cb0c6e253c4a385930dc243bc48a44cb8fde437c3eb44c786320df487d832c866324fc86087e713020164869432d9e720f1c20784d1065a0cc486a85b71062253c36a808920cd0cc62c99029206a253a196cf39078e382c20a8389065a19a487587d7066220c21e3c93f206a20fa1bec31906fa1074767846b0bf20e844ac87f5132a035414290eb00b23f74332437d86323ce42658e0b08de17e4871895886330f1c29d862d083a3ce4767846b07120e8418c85990c260df426884c7050219c40ec8dfb059e164c33486a90b6d19c6207844f0fde1f3c3f683b50b4a026487044c78a760df426886c1098e19a40ec86a91bf6164c2db4613856216bc7e985190ce2134487785930fde263c0ec830d00b2184a338c9850b2619c45f38233119d0c6629d831906fa0cb433486c105021b1e77d82ce8d83134426381d920660b3c31ac28911d9131e207844f0f9e1fb42d2828901320c344f6834086fb43043f389811dce247a18cc3b708aa0ac42d780a11fa60ff428c837d098e0c64018822b046640dc31a84d1065a43da31ac53b09da1f9c4c088cf00b2134c57846138aa2184c1bb462d878e)))) (q (q (ReplayFast.packedGroup 6 0x1fa2040c01b098608241018081048208e4050821713c62f5c251833309d5020616f81df078a27ac0408bf6841705f45c78b5f04150cce20f8d0307f9082e70b8b6f13aa275c5b0808189da128c040858509ce415420b859a802b05f470b801516962e5200dc9e1042e418200ac1a509861ad45c18bd313ea27dc5798015042e00bc0ab8f6104420ccc548819b034e000c00d8c0918022eac60c8e41064e01a424f805306de306c02e820b078105f670b8b2116522c8c10b817d0a2105ee4b784bf0c96385c19b8b21164605ec288c6b5166d05ee0be821d165e12744e089c3098600bc0cd81a7164a2ce40c5817b0c9a18444e089c304421444599417d834a2b844e089c3098600bc0ab8f6114f6066c0d3801b164a2ce4110818b166601a41b7817c866f25bc3258e1716d6318426184a309ce15bc0fe8b88844315c419b84ec805f0fac110802e98c307f41008b86848b09245f5824504962e825d1cb6317112d2e250856508fe2d2a5b5c96f1c2e07f45b74249848a09245d1464b92de385c325402f9c6204bc01783fc8c972c9c5b98b8d12de192c10b81fd1761192e59384c3025e08f47fc84eb094608245e144bf92de0fa41fd84bf0446192c064823c897f25bc5918b8d16be12fc27384a709462dbc5b0c209172d2d7e2b78b9896971594723496f82ce05545c6496592ca0e3c4b74b47976a04cc5c94b43968645445af820503ee2d825a1cb43168e31ec1008c5c968f07e41038c6096872d0c5a381fb16952d7e8a88b5f03fe2daa8a8c209040607f46a15073843e05ac16c82388a2314fc288464b8446055a30ed07300463d540324345818a0d14028417d80a605f402e861d0c95453e5fc82d597fa0b545e2514d894a13aa768c4111da1452e20f8e39001a01141a4509d807242728a4cb2b1d322f1a8a3c0a900c603f2310c0590d0e18828a2c2b91ea943c604783d09d6f2ff475b8bd896db2da40fe8d3e96c72cf40fe8bd8969b2db45b18b4d03f2318a5b1c20303ee2d8a5b6cc7d16da07f46a24f8f8a3644fa75ecebd00e524a68788b768b6b0adc06e8f8f1bba0fec494445d8816134422e8e570b6934c68a28d310a8634aa8a2c5470a8a369289cc4950d4619d617e86750c890f7624f867522710f5e1eb83dd065d421e28381809a7b34f48438d58a287115c06b90029d0745047418fc4a283102c232513f8cfe3a041ba46c1810e1b0289ec5fd1d5544d61188ef09cc33d5445182d31cc12d165a2820118d903ee06b80faa1e32ecc0a08be29f0b0e6487845dd853a01f41e844318b5e17da1bac37706ea0f6c7c24423894213aa1bcc3930d0e1a6489a842281df03c407783dd07be10c421983791da6177289dc5cb0bdd42b625190ad09d544e604482fea26f121c0f9513197d22ecc1718bda96cb2d945b38205168944be04b80b3059543f614280d50816350479791171c0e01b46e9504381aa0a140774a0b851a410a0dbc061141506d66f190f5036a06dc1154887850a221a821ce811c0e44c2343c67f1c0e43f2211c46308ca108c3434fb380b2381c33f8f45050217d428c8fb2992b0a341c988879e8a1a641e94877992a08ea3e1c88710ed037e06f87c2878710041e1458b8b56162a7fcc41f1ff13f8e2078fe2863b104418e4fbf872a3efa75fc40f1d7d3e2e2098f8a99f30e3c67c4f8d880a410a1b2cfab0be90c7e0288a8c860315f41b2857681630c0449e8417010e023471c831f0161372606a8e811c0e17146e443d380b20e4c8978465084e108c1e980ef1f1a0dca343c3d70d0d44d621384628d0f016434383749cf739ec352513387263d12898c0ef01e210cc1ec4c2587323092897c39308c63d1434c512d856a3f4a651ce071d0217642ed84331945112614686650cda11247408e9b20ae0f62895c00b012144a6127822aa0c30ef41dd81f09e63176c1ed8f30a02f103480b48998c5618bc703869d113139366f181ad21e9282e1aa9060913322642138f2e84d3103404a82950b4e3934505842704d13d1633f8e0700b203c407783dd1e89449e04a80f09e5b3a1c2324dd588163cb218cca0b012a102c2d18dd5063144961fc822aa247392c429512188163c4a88fc531133944762c68fe514dd446e14482cea23310644a450038772400a88bc095205544562c9898ea2270e742325111851a0b2a887c39312c1443613c8938a21711ec246859a8f87079c81146d98f8625d402c83930db120f641e8976a213164c79b49cd812a2732492c59312490f0e22383c293db0d544f68386a00f07340e988a89f97138c1a34fb586aa401a77bc4531ded376e1aa8fca862b114c1aa83a3062a376c28a85131d8937661cc80391bb13b2e02c8fb4907b24f41e4808710792ac620584d121ae0e5c34e8ecb1561441e1b4836306fd44166ad8d6d22070654637510189b243fe17e86750d5943f602c8fb39f660f741bb50f78a6e43d61aa839f1f9d43ce34681ba85d30a8417450f1807201d21acc3a306aa0c54229830f06b23b1428a83031bb53b1624883511d8943be2d782a50be914b61aa83a30a5943b61c9894682270d5408950eb8746167a658c43f21792b5e56b8c87026a32c2871c09f001939d61568e749b7f25446df50e18b1a3fc2826c4470112164c8264173890a05ca137c0db04dd437e0c58ba0a1bb2e240998b98a167) (q (ReplayFast.packedGroup 6 0x2e845fdc0e516492ede32186a296c30c6c026467d812a104c268839b007219f476843d787ae3b42059c09701652b5e301846c94db025c4a842c79e1a0b1a375c28d19450dd631f86eb0c761a0c02c851b06e9298e1ea80b6949f2edc1718bea93db00e41c78070917f08c42d7822a91030c341c7837690e319bc167482d806a37b23eec08f0832398229ac4470a691f1e22b8ec30b651e9e2a0854b14d91c861318f7e86cb20b41b246df83a601d2365cebd08c501de01c80768d1f02746b381a91ea9193685482750c991a2e04a86de8c4f18bc85f45e79d5616646b745e59d9e00b430145e38c4e19b2242c10d02120892214c0dd0b960adc13643f987f230a409e8ad687f3043c0a18ad686e7168c2ed437188a627b21aec2bf00c617dc21f8443070e0fe407f435b9f8606bc05143538246331429790f282e73c9423040bd8b261a2a05dc5e3088900b605d808b06e600b430887f9074210a44cc863d1142016457b81a9035a2fec1448285126643644ad40bb883a16347f28b6501160dcc01681c51d9e17f42fc861107560e8431e86790176036c242827512b502ee34780bb06be078413a871912b611542e587c7088902ee2c68fe516ca1e240e2838908aa12142e581e1017a0ad438c81730f8e11141a9835706b60d7473680bb0086033c0ac82d1096a199476d867f1fa60ff428c830b06e22662242c95b050a03547398059133102f624284ec81171c8404580d708523f9433c80bc885343ec2cc40bd8116036406b861107561c841b9802d1d9e17f42fc841d01c2038c0f08fcd08521b2c2f384d10fe63622045c41d1d9e18442fc85fd005a0dcc39087a70d1e022c0478599017a10ec2f185e11bae3d5433c8d0306d2078438c87f31ab2350c0b387dd0bc91fce13d88668fbb363c6c9853d1b1102f620e8ecf0c2217e42fe802d0d1e1c841d587a701791216242816702d233d406740bd83c218f422a9003011e166438c827f1d3219e41af80bb088a02f45278a6302b207dc50f47a781b6078438c87a70f8f0ad42e583ef20c23f4c0d082708f4f036c2e58455197505ce086810b04e102f604580cf0086401205dc0bd017605cc67a468f8d1e039c1f88d028f3b023c7d44721860e0dca347c68f03c11c6e04c902a8bcf179c390800c8d971c7438d800c8d1f03240b280ca8d0b0eec0f943739e720dca214c4ed02ce05a406343739d9e17f44be8ecf0bf217f430883a1005a10a41c483730e320782198c0a1066111fe6fa8f0a86e7447448c87e112d625d418683730c7a2222214c405081e43ec4b1402d88fe00b476785fd0bf21a144bd43738896169404c8f370d9619fc347842906e51c567f186808d0b23c40e887e088ff18f4016868503b211fc3ce87c68d6f0c1c3cf46858c7a3b3c2fc85e993620c1c44f45e78e460c1c3bf45e591020794438447f8c7a00b40e681cf1d9e17e40b7437b839a1bea0dec741060e1c520b7c7f302a70c1c3d340318d6e23c401888bf03a21eca018c1c903961f72016c61102de00b46c6835f005a054c070845521f630dc7678c7b18b617840de8e6c805b054c070841d08aa3b3c308809f06be00b44ee8685088a34040189046805b00b423f416f82a6038420e8ecf0bfa1794308816f013e010c18b80cf04662774342837b16c200ca0b7d0fb186e18441d2815318b63b3c2fc85e502de34d4736416f818205bc7364153883a43ec61b8c5b1d9e17e45af85e50c223f3469d80c9019601240b58153046638c41d085fd08aa0d7c2f385e901b6036480d8fb118f117a60738d0304fe3a441de906119be09c22f3c4550bd2179c2f1901b088a0fb46c34e318c220e846c6c63d00c9361e3428369147e291429e8a429a77179487d8c3718b63b3c2fc8b4b1e7205bc05f8d349a0711541af8f9c9a0311542f18cbb86be111263dc9dd088931e62f381b898b730b43c44c378b322f0a33cc8a10c33164c44b403f8cf2186401f45e5822a107476785fd0bca3ab40728ecf083a17942fe8ead011e16645e18bb5040a2dca2f2cf390bc9286e22a8a1a97a7027c36e4b6b84723f1a2f2cecf083a4034027809f0052009c22a89dd0bca0ff223fc9dd0d0911d623a847e8bcb179c2f281c096cb1fe42c987ee94df29bc4be41bd8212042c0de4b61824a009c7dc4b5fa14a26c25a5c09b21c51e76183879c88432d2c2108d7d0a7a35fa5a5cd811b0e15246c6486d969621bc4368cba9697312463c8187186d2cde2d1903d20b11af65b286bd21552cbe1028c5a965307ec69e4af398ca07fc69d46a1861a0e3c02c86a093ef0e5434349eb84aa07ca22ec5a308b9275e1188ec693ab0a74175496f8bfe40b232fc5c50522079432f8f1e85ab0b5417082d705c634023f4cf2105991ad61ea8fd88c9b0a1c165464b9ed6124231ec2bf1ea9184620e846a8a6b102c7b38fc48893199422485351d02166e1ea8f828a230abc7aa44eb8152370225fc2b9228d11ce1538f5488bf027c0228dec866f168c73843339b2231f40c58ce2858b103479682ca84433fec2fb420b8c7a117a0bec2f308e505ee1628bda82af0a6c0c0408186d60f3a017cbdb1656081c5f3401b864e0bf200ac96f097e192c70b817b02fa005410581a700360694261808113a62b8c5ba8b85005e088410b8b7f1c62055c11c836f0a7e0e1453e81df00d2) (ReplayFast.packedGroup 6 0x242448189070b461f24249839b09a21d143a186111d1e219c1d088fb06ea1c54765452191fe102c87888fd0b263524488401d91fe007440d450b812a36fa029c0151036014c47f801da09a007447e405391e217f482783e908d900563e4881b10ce1d143a182c30abe114428588f71db224240298fff0512240c47690d90b5e146429b88fb072a1a1c31589cd0dc20052285c0950a423b444848e510c5500763e488671036142c2af84931c163aac29083c1003a180a2afc8f1012a1f2420988ff0c1a376448485cb00a63bcc31a450b8f92219c2af88ff0a160e741cc8393120623dc6ed88fa8a17157c28588fe8abf206c89e84931d56242401c85ff0b46427c48145218cfa3ffc481451d812a113c2498e0b11fa02242c9831c8a17206c20984650d3a18bc6a4912089eb13d447d853100c63ed227ac3930f910f4e04b840d08ca0b1434c869d0ca618bc10881f91fe903c61458ed71e0503be1ca80ee81db3a0433f851b072a3cc2029c8f7012a1f240298e0701da03c47ad80d300aa016447788fb056a14dc6f08ddd1dfe23fc305840d11323c4c13e8e7c80a71f2447b8699092623fc6de83d300a6240a077c28d0a360dd402c80ee89b302cc16744b980aa0a0407d44b39d86219a24ec5910b1e1a52249cf3911ed10b667c8691085a3f9a1e0c059071e0c3404a8f9f1da10e9e1c78f9681a3034413842c7978e3b545ed42918a42142a111c2c71da1087e09f8b6e82fb07dc5d840b991da0a44477407983be194202ec3a71f9d014e08988fa807f1e4405c401d875223ea00ac08911f9003e25085530a2d0006000800f196d000600780010a062f7a007c001001e061c0c680150a1a007463c8bed176a056408c401d803a046c08a84b31bcd007601f8b7316fa00741b38b7e803b274c4e8801d14fa059405f805316de009c35d804f018a0cd41fe82232145014e0b282df0c3a2b8c0f08549004212e402981210c92198c7a4821f1709014e0b282df041a08e200ec54909260cac00e8ae300a606945b7805d035a2e1202ec4b709b22edc3554053827a2b9200ec03500aa014c00e806900f22e141b78dd102fa017203cca7d15c60cac03c81a716dd087e2ae8b8880f312e409e84d90d2e382201fc03f00f105f6331861e807f383c2818bb88003003c0c380150782000401f80791c1e389c5de407996e62e0416f816700f2078201fc17d196d006e00e801309360c9c00d8069007d05f60008e2717c501e62b78b8880030f040078187002a000418d8329064a05f403c811502b2057c541407993a2274c5b98a7d16fe0b7c0b281e100a2013c80680bf0abe031401380291ace070c5e9835f01c617b410f807908890bf620c8e9c82fb32dc0008329001e061c5d98c5f150d00060078187002a12740008105822a2dca000c49d022a0f04007801500022dbc30b81a515c6069c5c2849b05fa12dc29e84f50ce61a9c28e8dd11712174c1b782e30c0615cc5bf4001802a000424c8a7c800319dc25c8015001e127426783c10c3a2b8c24d84f501ca0004590407984a60b02000c02100a60474179810502fa0bf42bf86730c860004704812100f201ec685820d03e1187680681ad21ea187233bc0150782185e00b8b8a893b0f0400780150cee004c00b8b8b0c2e061c0ad849c8c2f061c30b8a828cef003c0c380150cee12e4592867709721abc00a8677097212dc4ed4677801e061c00a8677164a19dc35780150d5a19dc5718ae5834a2dba356c1310d5a126c0078187002a382487f8ae4971703945904ae58262126c26c853d15ca2c965b98b8d02922eca572c6af13b72dbc0d38b848d5f05640a38b908d5b126c33a46778932003c0c38015093a185c0ad8165196d185e5b9815f1765127653e8a8302b22a1a1e0c00f030e063400a850d18f22ed41e0815b02ba051c5448bf117261266194801322710f062868015022a31e2020c57303c1003e00a8b71173e003c5d081931c1e2e6a007cb9f00822e9400a8b71022a057c0ac8a81001e2fea020c0150a062dc2007c01516e22e6c70c8bad0932003c33b86af173e04c40a4816117162ea425c83290a961362007c00f002a2dc470c8bad09320f041948e271751005628683dd186e064424e818b13b62e6c0208a8118f60b7c0b280bf002a013c0288029018203141fe86ad03fa08e410d8b9c802b2e6c0b280bf07ba0b7c0f0853b13b630dc18d80e301ca393430b861d17162b9412b8ba9068a005205fc025017e012a30ec1a90c39185e0b28109004e1aec05f80c52146085c11190231e9e003200ac55b067200541fe811d20e6070a12bc1370972008476e414d9ac205a419f8fe500a1010663d819103162e6c28683dd05be01040b381e10ade2eba020c18b185214340c8818b17360f7416f8257008214ec5d785990c16043e0728fe08083143430b8257031606445cd849d021e2c94194814300220f7407286ad19be05345c584b9003e010426c4cdf85be0904662ca2d0b31095e0c5850d07ba2fec0c581911736276c2868c3707ba07f463d8b9d05be095c0718e3a84af095c13f4b25964a2df265bcb7718f7062c5cf4c7996e22e0c0c68b78986f27640c589f4964b30040c58ba48d5b32dc59246179752062c60843dd87ba065486f43dd975606245f940418d5a1abc1ee8617008130a65d682050412))) (q (q (ReplayFast.packedGroup 6 0x17448a183af0c2206f41a9870d060e1c121a9c2771cd61ca200ac0150ed902ee05480fc802b1dc43b1877b071612cc05d8014837f0aec2d781dd06a502ee13b8243091206043b8838b081211943528629000e000426c80bb00aa019431e87010e2207347c240bb8a5e115417c83b9037e0d645f98573017506fe297845505f20ee42b3856917de02ee0df80e3017513660008c0f06d23072259c2430c0a12cc13b827f17f113566718d17030e3642259c7411d061d1a1a4c04b069110be70c873e8857105456c41e3872a103c268830d03c50f8617a82f708360ec47e543dd9d2611b21ecc71100721db2124cbeb04922f2a1e9c0d520dd0aa61548eb103fe2d121c1cd3d165e2bca1bcc2a71ea50dd614385c50a3617621acc2f505f20db21a0c5cb06631144185c0db20050c1620e809d0f8d0c0620c83ca85533ac45b381fd18d90a961ee8c78853b3884750428f861a3f7a0f1cfbf1e01075e21283d8836b025c01c84110c4e02da0d2c28b09b103ae2d281d91d9a37dc88d40b9861a0e3428d842f1f01014e01c84d107363b3436986d50ada18cc1eb401d834a206c00a8909120e168c00e88ef116202e4433401d803a23fc48380151212168c0d2881b00a623b473b8867012a148c47e841501d63b8c2c68e9d06ce1472075c0eb1a9223c2075c907002a24240d2881b01723b6443340b980a63b0c4764015920e014c47681a510360aec2758867017223c481a801511dd02e600e88ff00a623b40d2881b0bfa3ce45f48493045e42743e4405f88820db200ec05311da00744778907096602e447881a5103643f43e4401d817223c40d2881b081a116402988ed0e8a1d0c483801d209a14a477c88fd0f9223ec02a805f07263acc23286990d3a1a9407586a90cde09cc16881c503b2240c77389090c0a168c89f85b90b7a14642c684cf06020f3a075c1a5120e206c82688fd034a206c02988ed01b6103422c87450e86241c00e85291df23bf43e488fb00aa24241c985a308ca1a6434e86a5227e1aa4314851b0b7227b4481858d060a23da05cc45900a623b40d282a3017223bc00e8906817302e4484805311da0a8c43381b511ee075c2fd890301aa069440d80950f9236f434c8e0701d63f9c02a8de311f5075e02988ed0b5e43bc28c8ffd11f60de43e441b58636014c47680b912120a942d782a310ce03540d2881b012a1034807890321ae1a6470380eb00aa1f2401c8fe711f63fbc29b8ffd06aa22a4028838309aa13bc54740b980a623b41518867034a206c04a8f59120d014e48381a51036014c47f840d0172219c00e88ef01aa3edc1478fdb1d5218e470388990552163404386a90d3232f447e8e131e36119419588f680a7241c2d280b910ce069440d80971056148c47788fd00a610542858908817302e447f81b503ae23c20dac1a5103602e447f8097120e169429188fd09263aac2ff890312ae1f2205cc20d0e8a1d0c1a088f1036a078c48485dd0171078e19881a51036025c06b834111e206d414080f907f60fac07d840d041a078c2fd8907120639641e988fd061611920f1c87f0b0e23bc3468eb6836b0cc40d2881b068223c420687450e86078c48183d308ca1a6432981b50bba23ba0f1c1a51036025c1a088f101ae10341ba890906b2119434c86531d0206d410885d711de078c2e0829d04fa09aa1bac2ab0bf62ff21acc1a51036025c06b840d0e8a1d0c3e48dd9072623dc47d90f506b2146447785db0cb606d21a0c1a51036025c1a08909120e0dd480f88ee87a70e743e443758682242414582c3034a1164106860504760acc6ae43418586069440d845906620d041e98907016644bc6e7827311de10a42da84f50c150d0619882c301ae11643a2874305020a0c4778907201639641f483fb0b5223f407f8eb512910cc62d2890686430ed41a0430b92a21a720ebc1a51036241c20985a50f92025c2498ed112ae00e4315861512063dbc740832106160f8418688fb0752075a185c42b13f639fc1854321889a27fc185c5f91211075e18d830b06422a347c98df0836b025c6e541a5836a23b42c8837511fe370c0eb89090d323a0478f88ef034a393c43341d7834a18f443341b5834a219c7aa81a50572219a0d2c59106ea23fc6e1869d0d5210040d288ed2212241a0d2c3750bda069447781b50a42241a0dac59106ea23fc3e48dc30d4a19bc34c88f120f624241468a0b0dd6015428c82cf038a42cc80341a58b220dd447f8dc3034a23c414282751d1106962f6837511fe164422387c91cca242429b82bb0b5e17dc21f87191152028411888bf201e06d44818331114e13b40eb83e7177a06941c345ed814216441ba88ff0f92370c35286290d3a19ec34c844711f60e4c89980590bda23bc7328285121223c438c8231201e22a448389031e16075c47b882d00e917b63e4837511fe23ec1bc85190b22370c34c9133072619fc70390d912123b2c146890311e2077c4eb459191fa16446fd88f68b231f241ba88ff184a3f942c6869d0cf61aa41ba88ff081216444838fe50b1a023c79b8eef11d9164648387c906ea23fc1cc84091d7e3cdc454823311d9094e0478fe50832115c3ee8f5501ae228c3ce82531d2241d22c7c5930b4a3e321bac3750aff18441d785e48abf10742af4375883a0dd42afc5ff08d90dd620e846d0bfa) (ReplayFast.packedGroup 6 0x4d4275c4bb1e4e432428f44d9876e1112259c6bd049e0aa2246c6a90c5e3c521c1c38315e634f21c1cb290705097e130825e85ff0ca417f4449851a1122225c4111bb10f5677383d482030064080440988263fd2182c41106090a462e48290880709f44ea400f89f2003a1a2c16b06890f862c08f5687bb240400a43d988222a9a1eac2bb215d0f4e2d88e74876b0a3448543778baa3b4c440437584620b9a1b2c1d91dd20b3c213866d1d364062115c12b04550d762e6858a8203127c32081008683115c22283f101f10cc66108c0f0a7e3072155cdcd07f63a8a110c53706b907ce15f853700c60d941ae85df0441022e6d28da90a7a36aa00ac08b06ee005407487890ee2001c0f982ab00ca1dec18583d1010e102c388870100b20e4c1828aef15f21db41d6860085570ddc00a80e90f121dc400380650e02123423d90f10b2a30b415541f386ee09f43c48489091a120c23d83310856172c2ca81f30c22157c616853917ee307c1b4811b0e7a306c0ca8b8683e710ac1bb827d01b607ca182c38f0d99022e3b18015060e1e2200ac0150eb60dd43bd87291cee022c3c48771060a0fac1a0833115b217042e587110ea61e3c3c187770826146c1da8fa3061a3ce43b6434186820c141f5846d0bfe1d8a1a0c30507d62f841a082c3060a0fac56b43059d5e1ca2045c7291c9e1ca41ba8789002a1d54045830487631a0437280b886ef00543ad4375802a1ca43ad837506161e243b8878f0e02168c17a8a2d08160e4c232869d0d5218bc3888ad9082e0bd45168dc70b1a0f3c04383d9015d0dd63c487710eee0acc7aa87010e220e4c7b8434980ca0702191c001177d01e613e807880e31a9431480708617172c22a830a83eb2f1c0fe8b7683e7002c58b41bd80aa3d0204ec0370dbd00563c4801503e625bc3bd809d03e606f41a483230486002c24681f5002a12242fd83750502060475b43759dbe00521a4c09d03e606f400a900f06471c443c78293063107ce3c1877103e602740de87110722450434c8e0707a61c020f9c1f30ef50c86268876c83e706f400a842b04861234005847b03e6442c8958c5b17ae2cec6308be703da045a155c05915ed06f63808007013a03a4032877100b20bd4516910b18b62bda04ec729037a005404e81df01ae115c12183b90ee60a8c75382ab0bf60fac1778ad910ed0a9e1dc8772847b3384663818f187d084666d8cc1031e30e20f1cea508d906f600a8243077206f422887290b76078a0dec729002a0a8c04e81bd15b208440f6848d08f61654121800b03ea046c89582a8842311ec24184e7002a084411e8ea705ea001c025832307660d6211ec48908f6145a108c0150546084411e860117d1084610881bd15b1084600a860103da0a9c67d41bd9d4a005204ec473002b005404e8f390ef502761908789002a1d8c3b8840b037a0dd4108841f013a119434c86a50cde0ddc1a487230dda0e360ec82ce86ef381c1428fb722661bc2108c37504221d4a1a4c00b000e0a041418f550e2d06f61908789002a1d8c3b88349083e28d4205837508ca3a0c35287850e0607640de88870e550d26388878908161d8c3b8832106ea119434c8e071d063a541a4437587260e4437d434986421e0c3c4840b0ec61dc41c884650d4a19bc1a486ed03b209d4168434981521e2420587630ee20e4423286a50cde116419082b901fa1e3c305870120da07640d681b3059e0b441238cca86431e2400a87630ee20ee417b834906420ddc20f8a1b05ea28b41ba87ef0a6a1c0a1baca5f08160e4c2328e830d4a1cec1ba866f21d206f4142872a86ef1c441bb87010ee21d8c00a878906920c84054845705ee0e4c741878f0b5e368c826877686ef1d8c3c483070e510c8600a832106921e2400a876307720bdc20f8f4d14be286c39a86f90efa074c6b84349802a1d8c1a48321083e3d3452f874d0e6a1be40e9809d0e361c7a04ec457013a3d5415f85b286430c843bd43498f121d8c3b883490ea608441c9870084230a0c2d2840b08ca1a6434e86530d5218bc79b8711012e3fd4100821086931e2400a87630ee20bd45168a5f06920ddc3368e9b1b8645041c987ee86ef0a0c167870106eb074c39c434985ea28b400580070e961cb437884470726074c23186a50cde06f487482850e2d0c8617a82f7000e106c1f083b1069106f67aa828110e1024e1ea85d6802b1e24246847b0126005430581bd0f061654850876d09a2316c6d941bd8f061e240de8c2b0e2106f63bd8ab10ed9024e22882430772024c0de81e381ae1dca0dec093002a1d8c3b881bd0e461dfc3c28fc50dd2396c51786fa837b024c3b18771037a1d943c58725061a0e341ba851b0dce1a0c1bb80590df906f604987630ee206f438e872b1f8a146c37286e70cf61a0c36181e30dd906f63b18489002a120c049853921421dc40de8771000e01942688c1315e2146c02c8702837b1dbc7e286e70dd21a0c72d8fa70e16184437b83891d95024e3b680150ec61dc4186802d2142112c003804d037a3b0c21582bf1b82024c38883dd0dfa1bec3f786f109a20c821eec039151e2a2c141892f09a21d3a0dec02d0ee210ac20187110e521c0474a863b0c4a025406a8285071e00e402c86a11a823e5c03a85450efd00563b1801521f206f21a9c5f907b906f624682430912)) (q (ReplayFast.packedGroup 6 0x3bfc3db42ff91da23fa009c01305fd23fe6be8acd11fb0ca46bb48fb95122e4c5f6849917e1232e3dd8f170732393446546dd9cda3f0233acb4716f117ae33a8c491576050c6884501804a1b7205fc345017e4152262c501098a17ac29c48b18342067482e88b091ef33446aa818b18c923be6528ac7026a3192476c8ed1af20cac56548ed864a0c9c56748b5916a361244cca9f15a2062c55a456d913235fa09ec13d0ad9221e4438caa916b31dc0c58cdc827b22d409b813d153d22fe57f818b161122d663b8acf026a32a2458d0870be5229e09a84ea9133336c0c58c74910f309c0c58c9e84af0ca412b47d58faa359a43fcb7915da2fc412b8b9290f71f5407f487189b216622cfc59f07ce3aea3afc3ef087617ba1bdc37b0ebd1f8e7a1804a8f2b1edc3ca803d0fc520e627984ea8ceb19d454f814518ed19d60a0813f159d127e5bc819117e5047e0858351210d007e24f8019026a007c1938675023d20d61928256904b12b4515480f880e3d1a2dfc0950b7d00ee3c988350076203a32ac655100600ec3ff4655806e1952041c0830889200614387a08ee320944008839050e21943d680370ee120e643d87850f4120063ec8800904b209445a8941051a00f43b848258fb220e4149882490df07441498a4e8d5b11e472146918a0e1742343c6ad0d0e060c348486d80022fca433c11103922dca419c5031c320bf2115c5b1045520b63f687230fcd206e447872311251df6814884e879b10643be83cc8fb3206c3d9803d0fb1206e01c8037116d11fe02983df1c910ec61728bf886ef11fc733432f89a2103c1cd85a306ee0ec418680b90cf6019c19747238b461344391480d85b60b7467f47dd839e3c3a3e3c1831fe62de2399c51b0e651e765c8813516ed02e626880b88f2316942a846bf89c623aa2a8cf070b7102e628d85510d7e19fc74080b88f1700e401d88168f0b00e401d880c8e871bdc71946718b9e19c22f6c2df0bd90bfe24a82fe892f172c3a14257892e095a1fcc03507f10d6e085835a817b022405e477f8586432a1a7ce39069d1df62c291188d83104c354862f1fe21b0480a477390a63bac418477190660a1440444eb86de13aa3b7c93d111d12962528f1c8ecb140c2174763914240d4427438792660a2445042f985ee0be41c34335866a013a068c35101a212421b2c28906c91d5604a8e548e9f0a2449b464b86a2192a3a6ce210a2d1d2e298859f8742167a3a3c5af0b960ac42ee4221857e03f40518015121d03f615f822100c60fec07e47458e8a3a8a2fac60b0be91d1615b83fb1ef51d0e15b80dd04e1082e144820a8e83025481845e3851606d2037c03705a2178c037453388360eac1a7834b07ee0c0c299912c8e7b0f6c7ca40cf813e033a39dc43f088209aa1bbc51b06ed1cb6205872c8e531ca480c46cb83a21b2a1c3c38700291cd61aa85371f5644b2399c391227d1cc6145840d059639bc2128f208e5b444c743838c8e5707640d48bc48e53076473d472583b23c2231dc63b11cd1c8e7f183b08e0b042c0868e2a8d67122c23e8e2882e3041c084817106961acc377873107321cca381c10d020e2d0a37ecad318fa050c6c54173881a05ca375c6eb026604d4382421184221c0c0c486fc8e071c0c63a470d8e1a34fa38fc20919f91c6e4e28a0d0402287a38bca0f138e080451047159846082459e470d98de07fc6b7470b831232fa382cabb03122aca381c211030a313a37eccdb0306343a37dc6fb0dfa06240c78b9a8dfb2dcc0c28b708df72de45d0818317691be683186f9216e345a37ccd4b030a316237bc2f705f20dfc00a46f190da1bc437b8185032630f237bcc53031a30c2378c86d10de065458646ed8dda3194668818319fd1bb63768cb9031e30d2376c189030a311a375c6eb193e060c65046eb831e062464e46e99baa3fc2356c6ad16811abe86e8bc48d1b1abc34646e783a244c236fc00117c91a363468c46839704440e58c468da7000436a86d3177d1b560008baa8da7060c5c146cd8296045235ace191d391abe6288c35030e31a2356c687030e2d22355cb6d18dd1a9e84384448d4308245ab818316a11a5e6b78b69041231ba34ac1ef090e0602348c18b16b11a3654e8cb88d0f2d4c5a78191167d1a166088c01064a3022341c0db04d919de5c88be3026e2dda32dc3a108dd195601c885a8ca30e7475e8dbc8c83171c2c085f68c77238c26888ce89ef3aac7678090848f0b1c123824909ee1752123c247058f2f6c5e382c703f612c45f345d597b62ddc1018b2a84932f6c7e88be6848f091c258802e848f425423c8116848b092412285d5048e2e7231ac60308dd18ce21289428c4f172c138461f8a7e151c5df4617a2922ddc0ff8be684b3096484545f196de2dec1078b74816f27e405b45ed85c22f122efc5df00d601b453c45df950601a457345dd8bee15742f845db8722303a2ecc6bd212a0e0a2eac245179116d66ba8d450496338a2b6c56d155916ce11786368b2302242c98b66894b12942518e9c8adb15b4654458b882a25222c3c92f0caa25622b6c143184d159e1de868489df171414382cb1ce21ad43364343868613ba2afc3f107c6033a29ac1611c2d148618d805087770eec1db8dfe87730ee41de8f728a3b147450e818d140914760ca81891461142e1f1906a89eb) (ReplayFast.packedGroup 6 0x1b9c3fe410f84fa17fc2fe82e105c60b5c01f8273003a043c0de84511e72129416a83b5129e211c82f889685ab3ce425283bf05aa16646f5859085ab101479c8340837b256c4278eb912660a8c0de410f85aa043c20e8f3921f6131c4c28723131d043e16a82d71eaa007413e85fd05c60efc2cc841d1e72131c08781d10b26346c40d8293127e1c8c4a342d585ae3d5400e827d12b61fe445081d105260b521dac4150eca0ed2252cdc1004a01321dac3b700a201347d7802509490dfe29b8cb106fd0cbe1978842868320fc418909b100d072e263861307ce0fa41f58feb1be106f64d8895b0ff2228443789b4821f20b43fe403f807e072c087834104fd00fe08781bd007e25ec0e5802d021e06f44be88890fc220dc79c83b512d6382c23fca6f08fd124e6308bd704122dd2197c5c5065d050e5418bbd02862dca1dacf39074225ac4ba83c10fc105de0bb888b12350a56444829512310a9e3e887a28397043c3fd4177876a20ea087c03f08a20b5c13e82e305c217f40bb810f01ae0a9c0e584932131043e01f82d705c60b842fe817704fa185c3b2810f103a24143fb886711c92076848889e8c2f00fc16b82e305c217f40bb81cb8b322d7c5f3417784fa21e421581770546072c249d0b11259072e3b290c7010e185a0bbc879021e1d94435827302ee124c40e81cb102d05de43c8765021e09cc0bb8493803a072c24987be82ef21ac13e888d17b9043e3b28e0b02ee043a43cc86b10f122364188293100d21e6139859910f22f9c814849316c921e63fc8493109d21ae07280c68c3729bc8414493a262124c543433b8366186a0bbc17702da0cec2618e0489270744249473580aa1cd241dc87910d5124e01c849290030a3440047dd81b60d541d084c70c2618d42f0850a8b6f0e547a24387856a189a0dec1bd058600fc2f2430b85160a3443a41bd8b6e0c2c01f83870fba26c41a0803f058618d41c4801d039e09cc168866b0c4a06f441d87fc837b19941618635071200740e781bd1cee3d0402a80631f1e1fb44c085e3124106f631a8389137606f433586250cca3e3c03987ec907706f403947dd870e0c2c4548e9f12b624cc14182c31d3e0afc86946898ffa1f5c2e28e6f11190e1e2db830b0d1222a4450903512b6007486286650cd218bc3fc88a1012a3b444c5838721ee26621c3c8a1072a27dc7a2851921b20e1a3b9cf3913011a2601f89b08b6f0c2c4274533850e20ea1ebc4d100720e6c1eb435d8ee61eaa185c8a9007e114413988e701b6172c00e8341061613641af8e0a8683172c06d82b70f2a0d7c1a0430b86163ce41ae86890a66073416886690d5218bc2db87910cfa273404489848f2319e444b80891f1516de44f8f47134114ce3d587ef0fea025404487dc86bb1664426870f108e40a40e790c5080a1e4433488210d520d742db84cf09a214cc41f48e7858609fa46dc84d1062201c3cc884301aa24d23bec831100e1df486a48a985861fee01f86028aab155437b403f8d7e17fc01f88370fc22f841f38f4d12d600e41d7874b151a0e3c4ba47d185261f421efca8317720ca45de403f8d7e0f7c01f884f1e9a1fe44c587fb00390f7e2fc85ff1b8a0f7a41dcee51f890f7e1ef803f0bfe0ebc41d48919d922452446cec90f9d20ee705827f003a39dc2dfc23b0b7d1fee0e68ec08ee71e6473587d687bf1afc1ef85f91e9a214c452898d0ffa0ebc1e0911f11190f7e1ef86bf875e18421efc5f9007e00747a6827307be1afc0e68bbd15060ebc705859917862eec30c832b0d1620fa35fc06f0f3116fe2cc8bb317ce07345b243f98ee60fe44528e6b12bd0fe67758ed911090f7e13984cf07f201bc0e682d10cd21aa431785bd07be168c7688f7d0d7e26321fcc79910a6201c0e6904480df1eac2df87fc807f01bc01f85690bfe067c0ee88f10ff63d343ec83f88ff715cc308806f0bfe20da360ce53218501be01f85730bf21b0403781a90f2901be3088055038a09cc0ee883b0ff623a40378850907709cc47387f91142213c01b883a911b1ff44c6885300722a341c7861313391b062fc81c50ae600fc0ee81a90f2a236c02a861104e61b0447588a510a600dc05b46c18b4609cc16886650cd21aa444688630d82201a446c28d19c91e566e083eb08d500fe0ee803e844f3d7423540b78826025405b403f8ae615bc2b4855d0bf200fc11387949077025414682cd0cd218bc53190308d831b0433c8dc6844f184429d8f4d014e11ac1f58d671076089c54688a915262a4453c84f3000213ac0cd8a7e90772a345498a9114f20dbc47c899b11220004146819d1515089e5468a93151e29e41b784d7130620ec113888c91b70c1c3d540a7814e0e123cac5ff118615cc2ff855d0ade00fc7a687e1151a2a3c7da865512d20e3c4b9465589ae25aa1fcc001152100fe08a85730ade15a42ae88db007e3d3432a87bf00d22bc201fc6111e9a11ac1f38385007e0fe448180690f2a0dbc40c8dad1922066c48048db8ae615744838f4d121219523c5c78b11a11956308846b07ce0fac1c28d670f7e1954577805911b5242619588ce920f241c2ff81430ae6242463349078bfe050c2b9832b1e9a241c57e89098c220902483c0690fcd0fe66d08c8707f2062c0cd8ce892072c0458e813503162c1c0cd8b0a9203062c67848ff8f6a))))) (q (q (q (ReplayFast.packedGroup 6 0xf642a485431a650f661ec8d248a472abc2a3854d1b59146e2a2854f1b4d13e60c68afa89a3102c1c887331ba50c8e19181850da9131e0ff8b76893f0b9424f84b18962063c0ca8bbe89632dcc0c98b82894b0744328414597660514543449f893e0ec223fc5030d69113e08390b105510bf608c84b105f90c7e0568131006e0c7a188c5491a21033e02383108087010c06744498b9638b41364173811205ca0a1c88512be20c44aa8269122905068588702827f050c09f8a7d028a2e0209fc143028204fc54741f183e20e0a216c4f90a71103e001804e8227251c089893e874f0e9c6ad43f9873a1b2a1d8c5ed07610f6629e8d2687af0fa42d48948876b0fa44a443b187622ed219dc2ab067610a207bd0d901ed0a9e40082a6874f0b5c406435d807a182a0dfcee7037d053e0a7904882e30e240b84345807a2ed219bc063002a3f0a197c5cf1fd1088e1468222861b00f44bc89af04e60cdc4d54213851a084a182c69108890b56183895c84470b34109c6650892381c7408427084a341a0f1c8291bbe209a0e5c2bd1ea906f614182ca837307343f4411d857a02ea07bc2bb01ed043e0008c1c81ef16bc09190f31e7503ce29b90b881df25ac3f082d5106d03b615a8ac481d704742d08212817b168473840b78b322d94611403f9cee24ca01ec03f1d9e00f2037c30d081e113c04c85a5085a3dda01ec03f08d201bc4b7846f07120e8405b8799007e3aac5b287ef08da0fac07587f90f561f9c3f687f5089e02542688089017a0f6418e87fd007a16943df85b30f9d03ae01f81e2816f00fc037846f07420e2423683eb04fa25bc23480eb016e16ec41f88071086213c418805901e62084877851911021a0433d8f0b0b66205205bc03f08da02dc2dd803f1d5600740e880ed134602240dc40ed8b320ffc1f480ed01de00e41e084d1222a30545f38345152903be4c089851f6602243158f1281db166433c9037178502de2dd80b7113d03ae01f806f08de0e8413e896f08d203ac0de884e81d700fc037846f074225bc234803f08da0fac755827d03963a5c01f8eab0b3209cc6118679003a07448a780b905260c144c640b9927e0f044a340b793120f044ca406f80de02dc3f0406f816e1e64075806f016e09cc1ae80b7007e3bb41d380b881d703b403740b98b322d947d6406f816e02e4139806f0ff102e605b80b904e61a2205cc03f08da105473b8b650476179a05bc0b9016e20da05cc0b7109e00fc23480b701ee02e4076810f107e14ec13988db007e3bb41d38599047635bc33c80eb124903b601f846d01ae0fac78c40b981ee02dc07680b90446210a05cc1d9072a00fc234832f017203bc42940b9901202e4402432f908203bc40140ed81ee02dc01f846f08da035c1d083eb01f2210c139828103b20b34140866501da214a07bc0b7007e11bc1d7884c816f02dc01f80f7074e1664537832f1dda09fa197c8771add088e01f865a81ef088c05b80f7065e00e44be888912fe1344513432f807e11a44b540f7807e11b420a83b5016e03dc01c859914de2b7a07bc03f08da0fac06b80f9082a11bc1d080b7044611a44b4896112c602f415f896c816f0cbc07b80b704450e9e01f8eaa816f09cc05b88a1012a00e42088f23219902de01c8411016d0cbe01f832f04fe0d0677686e2865f03dc01f8469065e263207bc223007e11b41f580d701f21cac07b410f807e043a0bbc7c302ed0cbe4b5888f1db2262a182c8a50782267216ac97507822222111c03f08de0ebc236841503972d7c42441bd90a620c4426832f107d06e64c58999060a228205ec51b017905be04b82830445043e29b859e816f0e6c866805309a21cf4334403f807e043c05b816f005a20da0b7c341007e02dc08783af0c2220da01fc03f015a0ed40b780b7021e00d44bd87e111123ce44b5809512fa06f420a847e82df0ebc08780b70bf225fc4be85a3015a00fc16a8889012a382c2918976816f0e9c01681b90f3209cc01f803507f205bc0dc87f90f563bec05b41b987ae05bc0ec83f9074e00b40dc803f006a09cc403884f05a219ac31281cb10860e842528e0b0ef9129608787dc87af05bc1fc803f006a09cc86686690c5e02bc04490cd0cd218bc05780870cf61aa41eb88a11346025449e8ed113150f5e0ec80b707ae1dbc3c8416f83720fe40b783a7005a06e442681b907f200fc01a8273113e26c405b8405839a00721fcc3a7005a00fc1dacf39051d0e9e1a081b98d7e06e216acf4d051d06e62fc81b910a626d401f803504e6007416a88a50ffa073405b4341821e180a0dcc3b5068206e41d3876312b50e9e1d383b5883a174c0878aea874f06e41d385d304e60fe20dcc5d3021e180c0dc841517c106e608785d30c063d3401f8be107d201340128023004e014400e81dd0b7e0ab4116825503710e9e2e9810f06821afc3014341821e174c30182d59e9a00fc147c28f000e0132147c04d000a008c3ea40bd8826168c05e85930c65072e1ca8e5c837b131c79c897512d6103c26883a6821f09cc16b82e10bfa17fc13e810f136226cc4ac844d0b4606f442684131d72412c497889f1e72072c149809520b226244ca8a53051d06f64d989590b8a26c420e8f5521f6227c5af89a11e72131c2c384050fea26244ca8b3706ee294431d410f8bfa0b84139810f003a) (q (ReplayFast.packedGroup 6 0x1c6f74351800e0d421d4c00709210036003800c874f23b456642c7858e092481d85d487470944346438788fa3f721bdc37b191e0624677437b832a063461d4379800e11221acd0970a150c860f782a885f32bf4589820516210bde13d88c285eb2cac5f3820916ed07d60fa8b2a85b3182c6ee42d79422295c0ff8a4a85330a6413e8e4485333fcc14c82d71eda03945d9801d16ee060c3508cd485af13ec23b8ff306c60a64356801d04fa03942cb8fa501060aa214cc299055f076c71142998d5a0a6483282e30e1a1a5c13e909485330dac3568e3d01ca0f3a041c567010509be5c48189175d092e1008be6845b09f4086417181ca0aa20a0c1db0229043670680e30d4d00de0008c08800b001401b8760817b036c14c40818216043406d8626806f123c05e8759006e1c3c04081410e4e0b5c06d810b021a0a0414686270f19050604080370e1e123c7aa9119050209ba040c0e5010100de04080e5006e05043ba904d0f0d05060a08727012a00dc8588e130ed2112c37f4141817a1d640408273006e123c084810d02e21cc43a882af01520ed411640bd806e05043879035017a1c9a0a0c0ad05b21c9c1258141091e0b5a16cc48f050a050416bd11904df020413980371d161dd20a0c037010e023c3ba8e690f0d0206247810708fa043404081410eb20b5c393903504de1c3a16bc141010e00dc22c8005020e0434858878719360e0c302816d0ea208ec2c7808f0ee909be047859d205d0206040826f0b82419c00e827b1cde0ab43a8408181021e3214fc40b051a1ba214cc10b021a0e1a05ec275081a06f43a8816d01520ae43c690850b8a0a1c05e424b85020a0c143824b1eaa1c4a125c16d0c7a1c1a10cc0a1045906ee5c48bd903fe308a0bac725222505c6085810d092e1e3201bc0370ef105b62d78109021a0af4054822c8103172c1374037807a123c083847d021a165c81740098de20072002c00500120b5c171810b021200dc35981ba806f001400482e105c6007408581070d1900260b68009000a123c23e817103da165c01b80e5010105c6002810d01ca113a0b6c00502e205b439b8109003a044408681070be105b6002816d02e30b4c083810d01ca1aaa0b6c75100120074242822f020e1cdc43386fe806f001400e810b020e04346198c41040203943434009a0d200162478107001211f40868005006e3aac27b862a806f00140b6848f020e11f408682e50b2e0e0a002c01d0216043401b82670462122c083847d02e200140ba82190b6a31740c58e1d199d05c600e810b020e05c437c423184f21d620b8c10b020e0074378847d09160da4108836306d6145c503810d006e099c24785610bf638f42e887030bb203840b884d9018207b43f14037803a123c0858107021a08c4378803705b638f41c14037803a00dc13c87050eb108c6118801d091e041c23e810d05ba0b6401b838304f216743bc875921e2100c14f82990e1e1c9c3c682690ea108c6247810708fa04340b682d90706167416e8eaa82db0074245810b020e11f4378896f0a2d00de00e810b020e31f467186f903060b641d3400582da042c0868267003a041c084800503b61bcc397811118e2309c1078749090a08c4384804b006e2a7a0b6c10b021a099c00e8107199a31740b6811103b61cba10cc175003a09e41258d4d05ca35d20bac01d04f2042c0868cd105ca16d20b6c107021a21ca069c03d11450136334862f0cca3a047038f2f0b363c4a00ac1751c4e05b2005c01d0016034c1bc400b84f2197a003c47b0906086456c84170746139400a82f51856001c02683eb00161e2417b8d67182e301454b83290eba0c1c38e42f787460054005848908f6007428b837b178a067c0874015843210ac005801505ee182c29686048017002c10c842b0ef5002e10c8ad9082e1db40058c250e01002e10c8ad9082e1db417a8a2d0e220fac3c4800b000e1a6434e82f90ea60a8c802848d0e7208bc19085b30f1d0c866e48a170eb50be610c8ad9082e1db417a8a2d0e223a343804219802a086417c8ecf000e11c4026847b09060d6427287830e020ea41ee803915b60c843c443dd85f2005410c84710ed90ea617c82191d9e1c4217cc219002a0f7417c83a90aa90f761ee821886b3118410c42f98432122423d851707b908663bd83a304321e3c3bb84470f120054244847b0a2e1e0c1ac839f0eda316c22e42198eee18ec3c1848908f6145c2238789003a005438081d1073a086434f86c306b20e7c3b68f2b0a320be402a83f88c77174c31d4461802a0ea4230463b802a0bdc296878e8c67065462c4323864621b22cfcc4518ae08045a0437b86f607440e786f489ab167c26a8ccb031a34da315c59d1685185e5e38bdb03f62f9a1d1c0150746118629886f6849b00045f98ba10f8e2ed20f2c3571c420db20dec283037a0794332866d0cba3a6c126846081d714bc80582b501d607022f6c2132221179e156822b1cf1173e200844708c21a74317880e8147028c19b80fa8b7f06a45da424d884e1094126433b8726103489f8dd2856f0adc19d45bb8cca19b433f8e9b1dc1146e0e2851b0a45167e26a8185032633da199c3330b3e325c0c68c428b3f06240ca8cf68b230e541c789668b0f14f429f8da48a8b34c469c8db10a9e36aa1ecc3d91a4634b429f8d2e87b3) (ReplayFast.packedGroup 6 0x5e45aa81ff16b505e60fe871e8243124c50c8b3a820701343d940eb8ace0b5a052cbe7098e2f1a03dc7151711016e5bf8bcf03fe303202bc005127a0106046833680430f748964017803a00040ac80a505be066c0cf81e10a7606740d0811504e6071407181790586090c12d825504160c3471d804116de2dec5908b8501d62dd45be85f115c6040c03d84f30976193c17980170042199c09086450c8e192430786610cc6147c02d8057052e0dc43cd404182b2045400e8001033a029416f82c304aa082c071825b061a11140cd819f03c214ec0d08111008207f45918b3915c213cc275835f1665010608880010336067c0f0853b15d22f545c784f309d62f3c0208b6285870454161810d0ace0c364e889c103fa2782161c9d313de044442c40a5803a00040ac8115014905660ed81588447166488c8a2d0b0638ea0acc01d02b20002105c9d3138607f44f1419984aa1a52052c19b014905660ce81a101c600f40cc815903ea409c0ee82d9207d066601e82550ace421c706852b088a07743048a0082b305940ac81a103ba00f40cb8e91086217d47e4823a832f00f43048ba282f3067c0ce80fa814b007400082f503ea161412a86950ace067405283f502190136026824311cd05d601e87f0809b013401e8307135503ae0cc819702f20002026c0eb02ea0134161803d04e6007410581cd038e088c11985ed1c961f02111c04d02ea03ac11185af007a0b0c81f42238142088c778859904521b34435422981ca0bd2111d1290451082e0ba80eb058600f4872804d02ea03ac1398223003a0b0c01e8eed05a240fc33682331d3623ac6e18111134e20cc5c440eb81d60c1c499417581d624541058175009a1f5c161803d0e323bcc45985c7059619b474d8dc3129e0b5604791188417082c16a42cb84e637ca105c2730bda05d601e820a809b03ac0768175059601341838922809b09cc02685ed05960b0c01e83071c962692165c01d009a03ac6e185cf0d4a19bc1b882cb061a109c411430d809a00746e186a50cde0dc416585cf058600f489142cb9b861a642e78447080203ac139828d1946282c3f485191042205402a81c52165013624182c3007a0b2c422830d051a0132165c01d007a0b2c425430d9c960c32165c483007a09cc04a880f0112101c3178f0f0cd2073c16589a9051a3b9c186404d807a09cc165804d0112267a186c03d135d05d6076830d051a122423f8175007a3b9c18389ac861b03b4244847f02ea0c3401e817510950c36139875508660b0c773830c891305d4241c0eb007a24aa23fc17501d600f4495803d02ea212c01e81750586182c776803d13563b644d7434181b63ea20bac47f04e617b420682c3007a120c0ba84890c160d02244c5cb01d603a4244832d0d6d122600e82c3012a103401e8273039a3c3c04383d7201505d6161803d04e6181481f87fd003a09040e68175178a07744d9448384e617b407589b5058600f42e58ef3126511fe1398307084e17b4428442785860c1c075881f007a392a1b8c27320110b26183894c84170c1c4a940ed860e256a075c01d04e60dc48738289058600f424182c9041619942138e070ca6430c244847f0e5244cc13f80eb1326182c07640eb80aa0264106803d01d60ad40ee823917b912261b8848305120b2410987fd06e20a2424182c90cca381c861805504e6082c21382130e5244cc4ce8f691365120e0e6847f84e60dc487387f886e300f43f8803d090626a40e782c308fe26bc748827f01b60a2416486651c0e16dc861899100aa14dc1b84483858609fc23f803d135e0a2480583f70a5a26443f881cd00b21b04164447f8b4e4342217c5a70e81107683b8180882316347f2867881bb060406e848287b312b47174377803a004c17842db87b2146c2a58522846b140c1b641ad892a0c9425b9100816b034c159807c80871fd44d48043016a213416d8ece816b3ce44c481ad1362227c20880390546412c0698931012e021c1b380b50c2a1b5c2dc858d0e7e2d7a0d6c46b07d63a5c44f40439352010c308846b07ce106c11a898908fe0f044ca8e0b003a00f41aa86131be2414c0d981ad20fa01445418a89030a2a0211ac9a9008618444264043935200f44d8842f091221343c0841d21f60e844ca8b5f06ee238c11a8043091511ee23d80ca891312244d4442f935210bc244c3ab131110be4d489b10782025400e803d0742265c2d1905f1e6a251446b829b03b60d9c1b4907d085e123223fc84d0072262219bc337091111ce1569070877f09e44ac42db913e11cc2f2860a845f0804619414393b2050c0c281831429050e51981891411004e0b0815f029207b40a1850317e22a241df8bed002619cc32186a31725050e0ac823503da08bc25882db020e1d9413c895b014611fc20b883112aa050c49f85fb15622562258cff31b76060426a4497891a2ed45b98e4503122e6a248c497092234b224bc185032633ba248c18d1985123e6bf8c750322343a246c4b117e62de40c88bb4800f001c2f3448b800e1b7208fc007023d122600387d48907001c43d447d800e192a068c00701a10d6e003835a88f7001c5a54471800e452a230c0070dc10c56003831488bb001c762444f800e149a03ec00700f9112600386da8857001c7164403800e3f021fcc0071cd90f760038eda876b))) (q (ReplayFast.packedGroup 6 0x187400781c283cf23bc3ce82c28233232c4d440a78086089c1c481db003a046429f8001068a029c08581a1033e01a41ca839d15260cdc4c841198086089c0ed81e7072a0e741cd81191192393446a411985ca077c0ed80c7044e0e245f2847506b2391c08c4359818e076c172835883cf0b940ed80c7044e010c0f3837b17ca0d661ac83b086f70dec3da41e783b6089c0218e4d03ce1edc1c887b883cf0b940ed80c7044e0e245f281e7023319dc08c88250695079e0ef847503b6391a053c7f107220e5c3f68e4d0fcd010e1138389018e076c0ef82e5003a010c05383a70f7e079c1e043a78a7e152400081a11e7213b460940a783be010c1138389003a0ebc00083a70342067c05343af83be010c11380c703b60b941d7839b09da233c1e0cbe50763388c33b43af844e0e247cd43a7872a0e6c3b9437b872e0e6c3dc4317880e06846354061862e01841c0422783b6089c711822705ca0b8c094822703be0dec1c7c4ff0a2d0dee11382e3003a0dce1b4835086b3076c0ef847509d10d465d38bef03122dfa113c141044d010e22c85fd00850d160d0819f15e90c7e5bf8c09032a2fba05cc3f107da0ef405c431d96ee2f940ca8bda844f0b940e2801d16ee089c0ca8be4858f35446b1819518cd092622f848a83cf3e6c2764109960622fc0ca8108829f15b40a7818d032a30e20a7cceb03123222095ca9b031a2a92084c4f91605031e17180c7033600740a082a4818f0b940ed8e2305c6175407082dd0336076c71180c703be0b9417182c70256042413386830b9a41fc0f380f51c7a18041be80908213076c17282e3048d031e17280c708be0424171848a825312a412440c785ca0b8c0ed814f018e388c08483f902520b1a03ec07d01a50be61bd88b485e70c8c179818f030a3fcc5b842f3973606247f98b7285d30a9424b856904df09bc5fc42c39502062453e42c185160b3c332866d1d023a6c82b8e7e80ef073403b428f97f230740ca8b88845716a46dc83d6835b150c0d64227876244c2055c0ab08e5004e009801c830f162420040f5855a419c1a8826b065e07a41d440bf82d602fa057c27b003901be7f986de807f001403e403b807600fc4b787e0807f00ec3fc806f007e00ec00e85a3015e09ec3a087aa815f01bc01f90f9007600741d7803d044e1e547a68e0b17c203d405782771d5e1f5a057c28101ea02b414780d708263abc3f387d70456171435c84cf074e23b447e406fa1f200ec3fe403f875e18443cc803ba1f225bc6e2803b106e00ec1d790f900de25bc79c896b1c16034c4bf897d089a168c01f8ec9123100fe4bb897d010e025c537831c80772f841ff83eb1e720ebc70590f900de25bc6e2853b007a061c00e803b0f2a07340988281058216fc0e68277007e257c4c68e77036a24da01fc0d3010e02bc4c5895b0bc600fa057c5a3059e37f46fc86650cd23a0431783730bae02bc25b85c300721d9c3b5849d13090b060e68eaf109e214c6a3883084570d841ac8308830f0ebc113806e81df27640778185031a290a077ca33030e2982037cd9700dd033e1618abc80df01bc449899921f226741d7861112de210c76c897480df43e4037896f019e2284452888f0d7e201c44485a3082600740e687f30aa216341e48618819f01bc02c83af0c2200ec0ee896f21f200f4077822b131a106c27180cf003a073413d8065161d08ae1d78611051a0b0442791271c0e08aa160c28d19ca08ae33281c7a0660072077c0ef12fa20dc4bf80950b463fdc41e406f871e01bc4b783af06361afc403831f10c622240ee801d039a06be13d834480df0ebc30883af21f20f04427885300b20e3c18d806f104206bc077828d00761b140ee8831003a0ab40e68d18835f00f42ff82e9007505ee022800c817300cc006403b822a25bc12083af12de007405c8be10836014420a803b038e067c0d7817a838f166401e827b05f235645638d5100d22d920bdc41b082a00ec01e817a807716640288a6f00762b2205cc96f075e00f400e824108de02e42b48406817325bc1d7803d003a071c05c824101b62f841f584510012109c28a851306c60ab4242822b08b9071e76482270f2a0d6c0d48426817300745f0841b082a0ebc05c81c7007a0a920e3c1811c1a11dc7c340b992de00f400e8be108360f9c3a580b900a20ebc72281c7153e2ad40c18abb0ad211ba0e3c03d003a39145f0841b06d625bc1f3874b017210c402883af00761dc4219821105e6071c2f58c491896108c375812b05810bce01e87bf00da343419382f2886725bc5f0841b007600f400e83e70e9602e42188051038a15a42b286fd0f7e1e2c1798785007214cc427443197c210541f4896f007a14bc2fc8fff200217bc11f85c70b321762213c03d047e1bb2179c2f3116d103e13d803b8fb200ea203c8f7080e30d40ca8cd2880f06240c68c688803099434840b981de09dc44287d7017220c21b8c371141228740c98a1486e30dc40c7819514850dc6530819114650cf628e89d914c2062c50a421b8d7a086c5a140678bbe2eec577806715190cde19e840f0e850c366928195189d0bce468885b119a1a2c40842d7831e320a161c18f15410a5e0c78c8084b729fc541813314f9082e51f8a41088906f613a81bc83ff0f7489d410382061e6a0fec03d08aa18144e741798b3e) (q (ReplayFast.packedGroup 6 0x6742ee83ef0a5603845b5409f83ae02fc2b9861101fe0864005809f0006122a04fc00b003a077408b8181067a0f7422a85730c2215bc2ae800d013e030c0818109083e0d3a084c3090832023c0644103801a05ec28084190611030e00681b7003a002c0a7833d0d1e11541b6869308e211042ee81a30352042408185010186039a081c00b003a077c0ee813d02b205cc081836f1031056613b87d7128e0e4c4aa413d827a23b40ac41778ce2008207fc0bf03be181207dcb7b032a366c6578b1b15aa229c6cc40bf803a08640ee811700160ccc0d082a30336067c0ce810b03ae077c29d8ecf0d1e09640bb80db02fe09c42b882b91ed20d8407d8d9114ca360c6ca8c7d163232b453384f306de117427a8d5b017e2b4a07dc1770666042c07d8195193232346178b0505ca0dbc07f8c63041e248207dc17714ea36d458f8da908ba0dbc26d810301f6248200dc2c10036325c56e8db5163e32d46cf8da900d20c9c1b7813511fd006e0ca8c85191a2c1400d8aa8858336446c18d7b1632006c56942b9945a036c349826b1c0209cc11c8d5a84e714ec1398195193232146468c2f160a13cc24d84bb06de147c358850e84e7325c1028db684e3086400e81dd022e002c19981a103ae077c2ba8367145a08e42cc8d5b220632ca12bc27104e6065456e8b1f196a36bc12b8d9e84e7362c6bd8cad09322b4a138cc93190a30bc24c8aa884b331fc6ba81951b3908660ef81dd047215942b4800b003a077408b82192125078e13d910c83af002c0ef81dd047e078c2b48d5b003a07740ef823f022e075c0f182190ad2335c0c48c6e8433077408b856b0ad214ec0cf819b06d6357c6b28b15194e35a441a8c6e83c7077400e800b022e0c720ebc00b003a07742b78565022e44120dcc36f0207040c3ed41ab80160ccc00e417383be077445e87b307260e6445c8ddb116d05be706830481ff172c1328605066503ee14582890f5a22541c9889c802f111c0b9400b81fe002c01e801d03be077407d8017022222f446088c51e7a22ea00bc057002d040e4b28399221d03ee0ee81df003a002c07f8057020600f430280fb18dd020e04182588207077c0ee82411fca07740ef82410472040c13f8a2d095e023c06d82ad079a3f5c138410383ba077c120808f033606740ee81df0482106413f894904aa160411c8219048103fe0ee811503be007407f811103ba0a9c5bb40ff83be002c0ee88c281f7044446140b1807a1812005c057003a002c088801781ca005c5c185691711024e0ef81dd0481015e0ee8114801700f400581dd11c1002e00581a901263d540ee87bf03ba002c0498063003a40cc7438c251b86015c0b7846480af0e4c463805711a5024e0058055009a09cc00e81df03ba071408180930ffe1034168866b0cda189474d8f8508ca216c1c98e4d10b9024e02681aa8017013400e81dd012602c400580fb01fe1ffc0d5c1ab0d4a19bc81941ab9b86309442f8dfb10b503fe0ee80930162002c07d804d04e6071420682d10cda3a6c23283931ed22172058c04d016203fa0b7c40d0816204a07fc1dd10c502c604981dd03be035c07f83fb11d614bc74885f6812707740268273038a06ac05881d703c60afc15c8de503720bac04988af02de0e4c4688eff11b9078e02681dd10ca0ad415d8857037a21520ebc1dd081a102c43081b9857e3eec40b40b18356077400e804d04e607142e9800b01260e241cc839310c63eec15980b1081a116c27781e281630a0413982cd0cda3a6c6e186690c5e19947408005058206e40eb8fbb0572202c45680b11155024e1408273038a0b1416686650cda3a0474d846308ca109404942c585020774026827310ca3eec162881685d7002c3e042a78a5e3a4485e8238854706742f98ddd210d0a4e1b4846e850f0684199417592d609d449f41598f6a216c02c88c6807f1fe43cc8159007e3a5431c8657050640e201fc7ab007e034a0acc7cf1d921eac81a879881ab0bac00082e68017002c0ac8e7701aa1eaa0acc00b04fa1f3c3f0817502b209cc398879882b3002c06a8e4f0f550356005827d009a1f82005c27302b21f5c00580d50cbe1f3a005c1590f9e1eac3eb800b0fae3ae43cc400b801609fa0acc7d7050e1fbc0ac817505263cf43ef4293850e1fbc3268174850f17140ac8175000a09cc1498457228a0a8c3ef8797050e0b1473885a108c21f941c584bf0fd50a8e48b87e08527056415382930f46245c3d4429382ea01343ef840b1eea0c6437287930d5243847f2415982ea0a8c3eb87ab05261fe436883190fde44d43cc409198be383c1db83bd0abe02447078ff3069a29540ac8114868b140c1a24337866e29ca1acc9cb14e20804526434d887a039a1a2c107077a0f8c08a811b094e0d3400643378326291a179c00117f10b965118a2508890b8e35e807f07050b76511818f148d0abe10b8f32849b16c489284cc846b3fcc11a423d89523f5c71f42278a9e150c11e8d150312315208cc001023200740f3c2f30499046606382e1053217ec000801d04fa3e94114836301c641d443840c78002029e369801c808727d44e8819513d100060ed8115003a0b8c172831d0002077c0ed82270086029c08c80c705ca13fc75083b08003077c0ed82270086029c08c80c705ba0b94171801d00022f941d882af03ce) (ReplayFast.packedGroup 6 0x32444b808f0211032602688a11f7a21d43d58dc30d4a19bc165886304660f52058c03d0c0a1154058808f2232171c07d808f2232171c20c897d08aa2224064891910560d0449c40b192fa447401e89790c0a182c058810d039622243f089771b861a6c6f483c305f61a7435486990cfe381c2cc8c1512fa3e2472c861b07b608cc46184d712d6107c36c410d807a25e44bb897d1f7a2462062c58d1fca0312084d1190b8e3bca064c0a1076e023c5168ef10832286c11980c900520cd207dc0d70996136207ac40d0379037e60a820117a103465e3824b1655000e2b38003033214140868215042e3e642298348818f126460140c384aa409a041c2551c1a020a058c0b1003902fe07281208163031c0688e270162039415480bf007a1814061860a818f389c07280e3017e02c401e8f570776031c13f81fd0c0a182c11e855921b219041d182230475034671380e5017e02c415480f51c4e02c407282a901c602fc002803d02f2037c28681910e361c5c07d86050c163a142ac844f0556034207dc0e5021a03ec117868681bf389c05880e50552038c05f8005007a09fc0fe86050c163a142ac8561089e0aac1ac80d1847208ec26e8fe501a203141288c40819b036c23e40c7817e0332061c4e1054d02fe71380bf04fa0b84058817120ee060406340b19c6e02c4170827d0ace037c81380e50186043206fc0b1017e0004170801d1c4e1a32058c01d01be03d429a80b11c6e0d742ac856104fe095412790d9055631047e9823b0456031207dc10d188103d62b7816703c1037e7138e370451033601e8f90818b10440268a6e8187296450982091391000e0019137030102fe1708561053102e62598320813f001c305409384f625ea042c27f04aa1b4a040c1490229015e00381e080a3041c08580088087123c1868193031e3222019c59112e20e6c4b04021a14e039a00dc0050441001e02b8006802308fc5ed4007803a002c00d80510066001c2b585570aca006c005801d03be07741b5834b19e6008437e8ad318fa36546bd8d83002206b2010c27b05ee19544be40078066002c0ef81dd000e020423c84a9017d001e0198043001604a40428021000a03840ee80a10086002c0038246810b00cc010804300161af45ae858509520dac18085948087077430e80330aae006c010800b0182010c1e28215042e070a021c0330a2a0202019c1ab00370084056800b003a077c0ee810b034206740cf819b008602e4049856f0ae20a8c04f80a10186096400d8033076a0fe400680df018a02140f5816e818b26dc42c4033a02600cc260914c812702e4021819b033e0684005801d0a76024c2ba836704ad024e01d80930086066c0cf81a1021600840ef81dd0102027c23b8181225a0fa41fd83f720420fe411c80cc817300840d085690546027c05085650086066c0cf800b1c8a036c085851501ea02e42d883d3099a09941f98e3e8087066c0ce81a10042002c02185651c8a14541b580db043203d451680c50499010e0218109029a0084050801d001606740cd80fb145a031466485ab07ea0fbc70a8225033e3da4085803b03be032c124808701c24254132827b1976056408882c7062e06e457e415983be07740ac4043829a0084050800b03ba066c07d8a2d018a33242d780430d1e067c7b4803b03be19dc43088e911821ef446f8c9511b104260a68021001603ec5168109018b028408580c1018a122c0738029087a10e406d83fd0302249c10d4159917605cc47a88bc8213053401080a1199216bc01d800b03be04220a6c02101f628b402180810b3212d207dc1a101f6020404f847708aa06042e5912d01b60fbc71d40fb8342010c1b385750076024e0ef86051de61d1c8434043803a07740ce819b0342067c010800b0ade15c4021833f215a0532021c53b145a0db4706873b1c0209cc63e8d951b062c646c88cad022220e2010c00b003a00841478043012603ec0cd856500420dac09ecc05182e2a5c24c8b9881f73914085800b03be07740258515004a036c12080068127155c021800b003a07740e280930d7618740e182ad05d1024e1b5856b0aca002c0108bf9003a0b0c1a5801d03be077420740438016008400e8081013e14bc1518515054900860ef802103ba007400585690482101a010c1df0076010c08580210c0901462b482a48087110c02180350ad215cc2ae800b003a077c0ee853b01b6035c07082a5021606740cf819b030211dc2788081065a01443b880fb17d5014620184492025010e00e800b0ad200ec028856f0ae60c7c15281730336024c33b40218ad2002c00e82a50086067422a856f0ad2157400580e70a56172c13580210e8e38ec81d84b480a315bc2b4800b003a077429d82a5033e066c09e8051063602bc43f413d94fa2a240ca8a9082572264095819503122ada084c6051ab5027e02b809e817f08e407f409f8102145404f80be82070a544bf40bf810211e400580bf01ff0b8c0f840bf8016007405f8573066615cc04084af0946002c00e81dd0a76067c0cd8257075a331402840c394ca288c0ca8a72817f0204251803b001600740ef8605050e15d204fc1df03ba08e2010c2b501b60cbc010408183ae02fc2b9861101fe157410c809f056a02040bb409f800a02fc0eb85730c2203fc0ee821903be027c1ab85c90522)))) (q (q (ReplayFast.packedGroup 6 0x91e00182468423000c108424580060912133c003085100be001802e84cb000c21042638006419a12ec003162d096600189bc84af000c6b54255800626e2128c00311e5093e00183c4849b000c7f6424b8006100a124c0030d9d08fe0018d72847b000c6a7422f80063362116c0031a1908ae0018bec8453000c6ca42258006355a111c00317e9086e0018c7c8433000c639421580062de2107c003165908060018a5c83fb000c53341fb80062faa0f8c00314c907be001826c83db000c68841eb8006354a0f3c0031ab1077e0018bf683bb000c68741d780062e4a0e5c0031949071e0018bb4838b000c54441c3800635420dec00317b506ee00182668373000c5d041b780062bb20d5c00319fd068e0018ac68333000c6a641978006356a0cac0031a2d017600182ec8027000c00e805d01aa065c009800118fa1be468b8e45032306440a640138006065c08a80130329065e001805d003a0bcc06ac27912a90176000800317f20354001801d04f21f5c02e8e4503cd017613c8e45032e0e4c1ce839906c6251c49f805d077d035606a8003051e007206ac00301a9065e0018ff306e50656001800105e106360c9863280bb155c02e4189800609ba0c3c00317dd060e00183508013000c1b4800882f7000c5fc41798006122a088c003003a1be47228363137e044428a851302160da40bc41118006007437c89bf02f60444063c0c701bd05e6689817882f7000c16e8a6482f3036c22e41118006388c64d8111169905de0bb8179064e2ae40c28ac282f334840c28ce682ef34ac0c28cec81cf000c07341738006221a0b8c3f92045055e0008602829b000c5f9414180060ada08fc00302ae0bb2088c0031c3204445038143029a047c0a0414d89f613f48474141800638640888143140e12a41b1908f0b0600141d4411f890238f2088c4a906c63d8c0018e19023e0442075c003191a360c0c48cec81cb000c5f840e380060c8a068c0030df502fe00184d48173000c14740b180060cca041c003091901ee64c81951b6901361528003810609fc072804d167a000c2cc8087009a02c47f9807a8007021c0268003079e140c03d4003876e021c00e80db0006013405c83cb07ca08f408740b99c320edc06d827d095e387c7eb81fd1c7502c600e804d0006043a041c01d000601340878ff317d20b7c001804d00172ebc5c481831789000e04180b101ca000c00580b9009a020c12881a11bba386412a819681733f54001408384fe02e420e80828173000c13f804d1161020e00182df028203ac02680b914b6061c04140b980060b7c0a080a48007039405c8003016209fa05cce19000609fc12a814c80070134072827d0302121c83b8477023602e417780e3000602fa05cc2d3054202e2058c0e502e2140c12a81151c4e03441e38149016105c60268255037505be6c081951915056601e857e821312a41c740c38e9e229201ec01d0186046c0008109007a0a3a084c0010525030e00080c30eca04540f6803d2101035608a81db06ed030e08480d5095211e41be80011d9e00f4061410981aa12a401e902e81ab00040848eab0b3212d401d80d482130d9c23740d580023aac234801d007a13b40f680d502120a920a6c04d174504a641b8889123225e4134897e822f057c08b41199c1a1a9a088c9b9211e27444ee818f13d10436000860a821311dc0ab40fb94d61e9c51f853d1489038639d8e0c819333040c68d0e810301bc2488193031a1524660406f80de1534188406f9afa152c6874001809a000408682e7019203ec070843f1c1a386c03780810a6a140c1e38b8d177a2ee424c8a8281c3000406489df01f6277408480e1009a2ed4222908704ca2ec408881f716e5044670c81fb178504360848001019227744ef80fb02ae141c284908e82130004064804d176a2c9c08480fb02220072084ce19040e2f0a064c001009a007407d80c9021a12341e89026819303ec000801d009a03840648e1900de12347228a0306d218b413540c9821203ec000804d023203247f9902e82330464173801d091a140c08a8e27029204840c988fa824330446008a9109322e5208cc01d1406055c6dd848c821303ec000801d009a0424037848d1c8a280c1b48e1b0c5a40ba088c48d021b0f44722410981f6000402683c705ce36ec0ab40fb803a000402681e681933fcc037c001009a0074037894b091901be08c806f018e03ec064804d162e01bc063804d00fe039a07dc06f076e0464063836b1d3a0f9406fce4504ca38fa064c06f0192000400e804d0232280c722826501be26e471f40df800201341ba906081930464063c2631c89030e70180e700fe2c5a037c04d003a127c03740858b96421a037c001009a0024037825d05cd01be000804d00120604243905103dd0136072804d05c201bc7f982f5129607d2037c04d05c2000400e806f05ea07d43698f650b0a27ac1de822c80df386406880c30dbd013604280e5009a007470c80d1018601ba058c0b1166a2c8c53d8499166102c606f80b104022e5c0638a9481632a145c784991799021600e80b101ca0214026c27f009a00f43028e4b0475031629d860a810b0bd40fa894b010902c6003835c809b00f4302863d007a02c4026889b0162031402688a1019221d482d86d70cde01340e387aa819300f4302804d0c16) (q (ReplayFast.packedGroup 6 0x934073807f1a0a084a008c01d05020ad405480111d161fbc002826b0043023c20c8fcd004102ce059801d015207ec3e587a105061e7a059c01d028218f413580a984ee1f5a008c0110b1a02a43f78fe503be06f2054c5930021022610287ab01661f3c15d821b03f60a143eb403f8076001401f87f4802302241028011219e1fd2044c0a9040a1ebc04487c102a61e6c32c842f0f7205643cc415381121f0405487af02a6056472787b90f62102c80e415381521ebc10280890f820a2c3cc803d204a066415987b08113081400887bb01521ebc37781530f36022431e80fd0f721e643db83911ea2395c7af41538f5e196414487b902b2093c01e81988153004410280a902b2054c3dd801d03c2073c0ef81aa82a702a40ac801103be079c83c81eb09a61fd2054c011040a07a40ea82370b5e08e40a980d7015218f411d8f4a82a7004410281e9219e054a0eac28103aa1fd20f4c1e90022077c086819683d3081418391450f3502ce3d586590fe10046059820903ce00442cc82fd011e0f340fa4011802202ce05981df03d2090c12341e983be00ec0cb80f31dce1f5a059c205228a02cc0f48ee7060e1e820f4d1450f5608140f4829f0ff907a601d87f081674514102803b016643543d287ad08163cfa059d14505760cb42e382d50b3208fc14287aa8113093c03e403f849e01f40ac82050f56022401f87d6811305643cc82050ff2093405987cf03d202244e6862f0cd243143e44089810e02242c587ee8167081414480b30d8d093e0ac8799040a0afc3d59035056a1f5a081c41b003500060008102813f000404f40938002024a0f1c00103c504a6000812880670004019401180020042124c00105b100c600080308483000481f423b80023bd211cc0010be908de00082688437000472541e180020782109c0012015083e00086068413000411c4207800222f202bc00100ad081600087e083fb000445c41f3800225d20f7c00112f5077e0008240837f000430441af800225fa0d6c001127106a6000823a82eb007408cc36b000e140c04141118a06029a07cc561022103ce000860481d3039c12780d901b63842062c0c503be0854104820e818b03145c38207164103161028203167502ee1a5801a8093012400d40999e72006a031c93d003501761aa8fcf003500b6000803b0c69006e031893f0426017400d809906a6261c06b802d04ea20fc07a82bf03e6247c05d89810fce01541c985bb05a206fc0e988ce81330264447402d813200b44474099835a084a031c09900c6006a04cc0990037006c4c440999ffe0172031c21303fa262a016c63d00b9006e02e801b111e018c04c87cd042600b432c898a805b02644c3805d005a1e641098289003a073c16780b31315026602e821303b203140748099051203cc4c3802d223619948158e070b6e209c8618735130103ce109836501d3018c1098307123903161098063131603141c680b3123d031610980630512247a031c06300bb01744c6406380c63a7c4474063818a084c29d90c100c602b407482370b96436406d82b103de00740d081ae818b20fc016806380c6000474f853b0fce223c02c89810c1603ca031c0630002031457c40638fce261c1ce80630d4a45044c5406384263a7c31f888f208624fc06d824880bb084c031821301f2017400082130afe20fc4c590c10d16223c07c8769016903e600085d3043605d422886350c0611b41f183eb04fe035c6b380f901ae00741b48119035202fa13fc001043605d42bf8237842624fc41f888f2182445a0bac00102ea000410d85d304d1086e10980638076018c4c54213800225aa031c213043608dc0008fbb0ba614ec30480630a76261c4c083b30bb5086e1098917130e035c11b827f104e1f4c0ec8dbd034a1a644868f4b097e015410d427f84fe3be402a852909a2260211bc237122e24fa11bc1fd131101764c38989131608dc44790c100b908de4c3823704ff247c145872d0fcd08de4c385111df21f9c41f80551b7a1a6425f821b8e6626020fec001043618140fe898d046e247c77c85110a5220fc02a85a3130e1f9c4c0833b072614648a080070d3a1aa42de84cf0afa0da42bb4237930e086c3f3898d0516423420282ce8437036c10987e7043607cc4c0421b8426261c1c99141003a14bc35281cd0e8a18a485d4213860e223a0fec88f035b0c1c4c541919a520814627411f8302029a03cc00112f101761468213059d00f60008236803311543af85ef1c420f72009c11103190006000803d002601e402e801d0172064402e84ff071e3a8408f84ab06d206840cd8018832301740c4801c831b06b40c68191043506360c69088835b06540c68d368033303c60b8b99180a30845c48137003206b202ec05d022907c671180e283b70cdc0f840e1949207f40c98a7480bb017414d800103b609fa02ec00103b60172001c00301c10a5600182fe8103000c040406f800601ba0b7c00302dd032600180c880a3000c02842278006089a07fc00301fd0a4e00183708043000c010401180060042148c003063d03be00180ee8257000c095428f80060c72143c00305f1053e001814e84ff000c1bb41438006050a021c003008509f6001837884f3000c36442738006185a138c0030ce909be001832e84db000c436426b80061dfa134c00321b5) (ReplayFast.packedGroup 6 0x4201ec131177a00f45c68137020900f60258131007a085c104403d807a2c9c0e381f9176100f60258131022a04fc060803d0262012c08a8b73038e085c0be404b976604c44948e2302622f8c0a2813b1722009c4f289e70096013c0d380590992028404d812c80b304c45f1814502762e44013804b009e069c09780a1019601441fc405385b6014a02ac1410039014e2bc8040807309140dd8021835a03b401c8915004206b402a80970b4a2214008803b00820764029810301a611ac0438389081218c431786250cd201cc25c82ce80ab035c3ab80550442220a02ac1ad0072244c02a81ad0072244c01d809680ab0104008809708b2024c010403992b600e44aa803b0082035c03e81ad0042104c3ac8885012a007400881cd089219f40628947072a016431081c30a3222cc07b863702ca03d201cc01100fa01c406b85d3007201544428059128e07ec05a4071804206b461286a50c5201dc00e4039804201d401c839900e2309203ac021035a00740e684a50082035c04e86a50c5205d403a409d804210348898f5f00820e4c089407d835a035c00882bd023a05b403e805512aa03c400e8119039a01d4312866b03c60b4203ac021035a035c7c281d501d2251c1c9809d00ea22cc01a81f5017503c606b816d057a01f44aa811d00aa00840d680110082076432840e9811214b206bc1ad01ae25544af803b008200440ec802112b61a2c0d288911109035e00e8459012e008448a895b12be1834442801101ae12fc7a5894700aa0e4c2dd9032818b02240e2837e811f0d540ee4021906200840ac8954805f00ec020402190620014010808f0b3200140d6801101e203a4062802f12b6383c11985931786074c45940f1835a06f4078408f88b206b404b89130e920c1c04740e9810e03f2047c1bd10d100860108fe5011e0bf407441bd9f7605e400e802301e906d6298804081fb39a44ad40f583c6007a04bc09703c6007204bc0f5036a094c41880f512aa06f40da8011012e112c0f0895b14da1a747af80fd21d906f64aa873112bd06d644281b512aa405c873882e836b083407a8005011e1064010820908f503d64a789551f42101400840f1859221f206ec0070081024e4aa828903b20b3c3328e07224e01542db81b501e2024a05ac94712be14dc04483848127251c4af81c51ef1010602080930039010605a8041046d02d60f382bf03ce3a7c05a895903de079c7aa884d125e010407a89a8816b01040f380d704ce09bc12481b301b9010602081bc815b02d415982628083082c0f380d301ae0104056825d00fe09cc0f38ec90351082e2cc8041800a079c02080d2840b040c23641e78bd207ba0eec0890701075e0ee806e81bb042c06e41af83ce03920b8c1d7030d036606c817080f701ec114415582aa0822040c50d0101030e06181ae831705fc0c5420184c609f2027c31b009d006e1a3801a83f70e7c00d41f589c6006a0f8c303003507b619c801a83d70cfc00d4045808a006a0f0c4170035063e189801a830b14ec086406f80de0532019c16307da0d144ec83b90702006c0c781cd030a00cc100418f887a10ec51c8a3b064a082a0bbc177003d01a61a5801b031e07840348abe83c30c941958abc831f0d2c0f5801a819f0d2c00d801f019e07840f683271582063c55141ed85ae347a067c34b0036007c0f680cf06560a5c03440cf819e007a0f6c32506522a320f5cd2315820c9c68f41e9831e2df20f3cb81031e2ef20f0cc87031e348a0ebcb7f031e2eea0e5c21104a20c94057870b1899011e1a580468193032412b41c5874a006a0e1cf050c4602720dcc0bd0461069e20f801a834717cc0868f392169066e49d83b48317034400e41739812302c2a08bba82df047c0a8c213025703cc0c640a9837e0632036c16f1b4d01a668e83291a45007e05481e100da007c5148e0f00ae051c03440a980da007c70781a280d307ac11e84990395007e036801f034e01b400f81a100d2156c13684a11c5d01a60f080a906d20784036801f03420534095828702e6126410c818b045d007e034806d0336007a034c069038a07840eb406980da015c0b381a300da007c02b8167033e01a41b4828e80d301a4008401f838a08540f0806d037202a402b816702a2007a0dcc369042a05340c581b8803f070c11e8225003e072a0ebc22b01ca12640eb41e180da0d9c00881e1033e0714034c18700d206da0f0c36b04d907760a682650342053c2a4828682a710ec21b84430e9901b60368369010601b41b38e2702a501b60088187038a01b40e34199886a08d20a9c153033107561d6801a833305ec08680a90332073e1d5801a837b0564426415382a60d9c1d6801b0333071407283290455054e0ba80a88063015c01881c6828307c406840b787ba03ca059c18704560c9407240af83ba07b4192822c81530d2c14a801a808f0ca400d403f808e006a008c7f9040a00fc05780ad015206a400887fd040a02bc3068ec30f5502be00887fd040a1e640ac87f10ff203cc05787ab053e16347f280b6815f00440ac825301e602da054c0110152055c5f440a980760904008c20500221fe2044c30f003500fe3f8803b0022055c75580b68023004401f87f08023116405780111d86086c0548088815f116407980af02f502a613a87d68023116400880b301b6))) (q (q (ReplayFast.packedGroup 6 0x374000804101860074048816302ee013c7114013803a016c01e802f00020314009802300fa0db41ab8e2701e605bc01c85a907c203fa013c02300a2009c05b816e8027389c009405b81ba00f600e8011007a0e6c1ca81d100b6021c0d580978002025c0d980cf811e011a04bc00100ba011a043c05b00220e6c1ca800100ae06840b4805d008e007a02dc05b010e389c053408780ae0574026405b80220e6c1ca839d0002003c02e8099132100f60008011003a074401e8a3d1476016c10880c9020e129c04d809d0199016e02d806d894202f202dc01d000200f47138042807b000402b815d007a016c075403d8002015c0ae80870342025c01e806c80b7015c0ae8001029e128404e800f01a200b402d80ce81bf040c00d40018002007206dc53b085901ae29d806a80b314ec28b40338a7600ca016c53b0059008602c802081af14ec54c404182ea0102018c53b006103560a8802081a7090c06a40d18a76054a066c0cd0041033e29d81a28197090c08f40c582320102009c0130081030e07c8040818314ec08440bd8a760e3a05cc1ff004102d629d83d8816714ec71240ad84860602055c0bd004102a629d8e2e814714ec1c340a184f2008204ec53b08e9026e29d86ac812f14ec75040958a764042049ce63004102461218e44810f05fc01040858b960082041c513008101f62ac804080ef154c02040758a4a010201dc53b0a7100ae2bd8040804f138402040258aca0102011c5610081005606d8020801314ec0ab40078a7606fa000c001000e0da40049027010500261b4800103c609b2000c00706d2004406d80150012058c01284510076073c1d081590a422d840a5815f004602ac00082b50b9609348308cba80030104056815908a200ac00040238046001c1f78027098a24ec13081c0800307445b080ab000201da015c04103a2119c5e2400181de03ec0d88001146d009606d8025004e084c06d802506d2001c0158cbb01e60382015c369000e03cc0ed402787de01f2012c00706d2005400483c7005635b46848193032d002600a80db000e0da41af80091eca0a4c65d872104be172c03a812b0b96001c0c5803b074205642908b61004e008c01281c10a721f141e981a9024d00561b48007002a020a03ac00703aa073c0544015800e0da402880150566028a00ace27010e001c1b48051022a00540a48074802b036c073801f022a046c00a8479024604946dc817904f20212043c367000e004401d81cf010e0102042c27b025101d60038367002202140208087039e01d2043c1d107bd021600f836906ce001c0ea83df0326048203ac10d0279001e003805700ea02440a38c5f02ba0d9c07a80db010a04f410781bf0b9632ea042c451000e0d9c02b807502ba317c0a3809101b632ec2e58157027901d61b4804d010a0da4043819d0342001c049810d0082073c26f85f70b5a060423b8a9903c601d2049c087000e055a042c087041e0684003815701b6021489683ef1975021e1b480b880fb0fd465d406b820601aa03bc50116c101ce2be80728003000418580c280eb03940a6853d044501ce2a2804080e329a4524854714ed01ae020810d0a89019e00e80110736010a032c395008d016e15a802080b30ad4100405588d600dc1cd810280970224023c27b03e5000e02380030039011e008801d08de28044fe817b006e015c098804b00820e6c1ce80d501b6015414e836b182e011c2a181a11841015619881a1021d012e003800380062f12023cc050176056c5c48189020100b601681be806f012401b8183003900de024804b003a00dc4128a2906d6301c546804717fd0126024804b9776000c00e40498342302c00e89f113e600f427f80071c4a0424063805a807b30241488a29180e14f406e402b8b9603ca001c02b0096000c068808309fe0dac01e81b300920164067803f00c901260449106807b000c04180d11c8a042c0b88255009600ac033803f00220034215806b077a037c57181b703ee2ba2001cff3020e012c01580e3007a06cc0d88067007e0124008800d03a20104125811906da02348208002807b00f4029804f83ea0102025c04b030e05c40c98ff31811012e025804f0a0601540c980b302c6007a02ac6851802058c1938a90809f3fcc025c0d1010613fc1b5805900e100ae015811500960074068808302e20154039838f002207340274073822a00740b88083009612842558071835e02cc19281e880ab0e64008404b803a0454008802b0096034404181d102e207340858e450082081c06d811907260c540fe404f8076081a025c10308d500f60b9861f1782153460c402b8056015201cd0d9004100ae015803d026200e470b825b009604d409c8b72809700ac10f8b8c807300e401582710262012c039804f16e6080c0ef80c1164d013e098803d00e200e4025834302662dfc03a80410ab200440358ae30046013c0f690eb00cb0d6c03240758a8e15345c284bd170501ce7888b7680e300e401586ae809700e40158b9116de09c409881df0182080c5914039807200f2015c03d005600e60988e168057012c5d9802b00e20072015c03d098604c405384a100720abc10b802b00ce158c2734039807a00e410e815480cf019c0084071807a020c27f805981f23a82025c04b003901560988054807b007401e804b8392) (ReplayFast.packedGroup 5 0x2c0ad80dd0006075c01f8395073a034c00780b10042001a007c005001200040cf80ce8017002400280dd0006000405d81f10016003c0d080bd01320614045807b0b0e150c6d7400f80160024000800301760dac026400b800200240018503017500260028011000203741cd8036800b00240178011001600140e6807907260e6400781f2800b0024017800500f209ec0e3400f80020024007400580020024005801107320014007c1b500b90016005801107320e4c0028001001203140018069006a07cc4219033002e19a44c7862f1e52018a002c009018a002c0028001000601a40bc8bbd17720c94022400b800200da004c01103a2002c1cd800100120124064400b80020024005800f0a06010a007c0110002000c0048053001e06cc047806500dd003e004811100170004001800900de00440e8800b019202041ca8d370096003a005c009000200440e8800300d2014c03781b3011e011c1ca8043078e2aaa004c01103a2000c000809d06d60d8c03480090122002c01480610026006c00783e900d6024c06d4013800200440e8800306d60024060809507360644057400b800200440e8800306d601a40048095014600341de800b07362d8412c80c701b1002e00484ff01220dac04e80030002002c00d800f07d201ac04981b3011e00ea005c00300020ef4004809109fe02741f98089018e028401d802d00e50026000801103a2000c1b580a3013a002400581cb1f4a050c1088251044e003c0c7808901b617841da8e3e801f000c00080df03090026000801103a2000c1b5806906c6028c05980b5033200cc0cd81e4800700640088003003a004c0078009000214d4033829300860e5400a81eb0d26017c77b804700610056008800f000600740098009000214d400a40198022000c00e8013001e0024000816102d6005603380a70086007c1ca8096801f0074017800900060004062836d0a6a0d5c007801382ce015a007c18d0196009c06a80f30b5e0822004c0030012009429a80c28013007400984a10006000400881d1013a01b400780a301360024003801500ae01c401c8a47019900560b381610015002600984a10012035c10240138942004c00a8185013a035c04c4015802612840548013094200542e48058802b128400a80130006397c06b801d1c6a08140b38038802b021400a80ab0031004e250800300ee007401280230106030c08b801f037200ac05c40038026000400140398022074400081951a560e740694013802600e4008800100a900e60c280138026000406e802b00460074062836d06ae389c065402b81ba000401c802b00ea007405680be8073)) (q (ReplayFast.packedGroup 1 0x2c01f815b02ca0034125808d00fe41940524001800a015c005815b0012037400180010132001c0a781a1013e022a003c009000a0264000801100ae) (ReplayFast.packedGroup 0 0x7400280dd0012000404d80a300ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23818 : (runProg 6 (evenMask 217) (s23818,get4 s23818 0) p23818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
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
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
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
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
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
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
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
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h62 h64 h70 h78 h80 h87 h90 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 Z288 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 Z291 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23818 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4927,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 Z1317 26),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2243 43),(R (R Z7379 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u65 Z446 65),Z5264,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1572,(R (R Z6766 u16 16) u80 80),Z1572,Z1572⟩,⟨(R u113 Z2512 113),Z7468,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3683⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5503 u86 86) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1768 102),Z7077,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2718 113),(R Z7644 u28 28),(R u113 Z2718 113),(R u113 Z2718 113)⟩,(R (R (R Z4044 u62 62) u72 72) u126 126)⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R (R Z5800 u62 62) u126 126),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z2044,(R (R Z7302 u16 16) u80 80),Z2044,Z2044⟩,⟨(R u113 Z2921 113),Z7784,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4714 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5000 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1394,Z6344,Z1394,Z1394⟩,⟨(R u45 Z2297 45),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3392⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5310 u62 62) u124 124) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u87 Z1603 87),Z6786,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2549 113),Z7503,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3762⟩,⟨⟨(R Z962 u23 23),(R (R Z5691 u62 62) u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1843,(R (R Z7173 u16 16) u80 80),Z1843,Z1843⟩,⟨Z2815,(R Z7672 u64 64),Z2815,Z2815⟩,Z4238⟩,⟨⟨(R u87 Z1178 87),(R (R Z5858 u62 62) u126 126),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u102 Z2077 102),(R (R Z7323 u16 16) u80 80),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2999,Z7833,Z2999,Z2999⟩,(R Z4773 u72 72)⟩⟩,⟨⟨⟨Z165,Z5028,Z165,Z165⟩,⟨(R (R Z1465 u90 90) u124 124),Z6476,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2326 109),Z7421,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3496⟩,⟨⟨Z605,(R Z5379 u124 124),Z605,Z605⟩,⟨Z1621,Z6824,Z1621,Z1621⟩,⟨(R u113 Z2604 113),Z7572,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3828⟩,⟨⟨Z1002,Z5724,Z1002,Z1002⟩,⟨Z1880,Z7190,Z1880,Z1880⟩,⟨Z2844,Z7701,Z2844,Z2844⟩,(R (R Z4360 u86 86) u124 124)⟩,⟨⟨(R u87 Z1199 87),(R (R Z6170 u16 16) u80 80),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2175,(R (R Z7340 u16 16) u80 80),Z2175,Z2175⟩,Z3105,(R Z4798 u72 72)⟩⟩,⟨⟨⟨(R u87 Z345 87),(R Z5205 u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1507,Z6586,Z1507,Z1507⟩,⟨(R (R Z2458 u16 16) u64 64),Z7442,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3610⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z5410 u62 62) u126 126),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1664,(R (R Z7037 u16 16) u80 80),Z1664,Z1664⟩,⟨Z2667,Z7602,Z2667,Z2667⟩,Z3881⟩,⟨⟨Z1030,Z5754,Z1030,Z1030⟩,⟨(R u102 (R u70 Z1976 70) 102),Z7246,(R u102 (R u70 Z1976 70) 102),(R u102 (R u70 Z1976 70) 102)⟩,⟨Z2877,(R Z7754 u28 28),Z2877,Z2877⟩,(R (R Z4582 u62 62) u126 126)⟩,⟨⟨(R (R Z1253 u72 72) u86 86),(R (R Z6250 u16 16) u80 80),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u43 Z2225 43),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3239,(R (R (R Z4866 u62 62) u72 72) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4936,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1327 26),Z6302,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2247 43),(R (R Z7384 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u26 Z475 26),(R (R Z5275 u62 62) u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1578,(R (R Z6770 u16 16) u80 80),Z1578,Z1578⟩,⟨(R u113 Z2516 113),Z7475,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3707⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5508 u62 62) u86 86) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1781 u66 66),Z7098,(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R u113 Z2726 113),(R (R Z7651 u28 28) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4078⟩,⟨⟨Z1100,(R (R Z5812 u62 62) u126 126),Z1100,Z1100⟩,⟨Z2049,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2049,Z2049⟩,⟨(R u113 Z2937 113),Z7789,(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R (R (R Z4724 u62 62) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5005,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1410,Z6384,Z1410,Z1410⟩,⟨(R u45 Z2306 45),Z7405,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3399⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5325 u62 62) u86 86) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u87 Z1607 87),(R Z6792 u64 64),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2553 113),Z7534,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3773⟩,⟨⟨(R u87 Z979 87),(R Z5699 u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1853,(R (R Z7177 u16 16) u80 80),Z1853,Z1853⟩,⟨Z2819,Z7676,Z2819,Z2819⟩,(R (R Z4248 u62 62) u126 126)⟩,⟨⟨(R u87 Z1182 87),(R (R Z5864 u62 62) u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2083,(R (R Z7327 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u107 Z3037 107),(R Z7839 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩,(R (R Z4781 u72 72) u124 124)⟩⟩,⟨⟨⟨Z187,Z5046,Z187,Z187⟩,⟨Z1471,(R Z6492 u64 64),Z1471,Z1471⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7425,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3506⟩,⟨⟨(R Z613 u80 80),Z5385,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z6846 u28 28),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2616 113),Z7576,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3832⟩,⟨⟨Z1017,Z5738,Z1017,Z1017⟩,⟨Z1885,Z7198,Z1885,Z1885⟩,⟨Z2852,Z7710,Z2852,Z2852⟩,Z4470⟩,⟨⟨Z1213,(R Z6196 u28 28),Z1213,Z1213⟩,⟨(R Z2202 u110 110),(R (R Z7344 u16 16) u80 80),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u109 Z3145 109),(R (R (R (R Z4811 u62 62) u72 72) u86 86) u126 126)⟩⟩,⟨⟨⟨Z360,Z5247,Z360,Z360⟩,⟨Z1514,(R Z6672 u64 64),Z1514,Z1514⟩,⟨(R Z2482 u110 110),(R Z7449 u28 28),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3616⟩,⟨⟨Z724,(R Z5416 u124 124),Z724,Z724⟩,⟨Z1673,(R (R Z7057 u16 16) u80 80),Z1673,Z1673⟩,⟨Z2677,Z7618,Z2677,Z2677⟩,Z3885⟩,⟨⟨Z1034,(R Z5758 u124 124),Z1034,Z1034⟩,⟨(R u102 (R u70 Z1985 70) 102),(R (R Z7256 u28 28) u64 64),(R u102 (R u70 Z1985 70) 102),(R u102 (R u70 Z1985 70) 102)⟩,⟨Z2881,(R (R Z7762 u28 28) u64 64),Z2881,Z2881⟩,(R (R Z4614 u62 62) u126 126)⟩,⟨⟨Z1293,(R (R Z6258 u16 16) u80 80),Z1293,Z1293⟩,⟨(R u107 Z2229 107),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3246,(R Z4885 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4943,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1383 u28 28),(R Z6310 u28 28),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2251 43),(R (R Z7388 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3328⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R Z5295 u124 124),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨Z1585,(R (R Z6775 u16 16) u80 80),Z1585,Z1585⟩,⟨(R u113 Z2521 113),Z7480,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3719⟩,⟨⟨(R u26 Z894 26),Z5658,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u107 Z1818 107),(R Z7128 u28 28),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2756 u62 62),Z7655,(R Z2756 u62 62),(R Z2756 u62 62)⟩,(R (R Z4116 u62 62) u126 126)⟩,⟨⟨Z1108,(R (R Z5845 u62 62) u126 126),Z1108,Z1108⟩,⟨Z2057,(R (R (R Z7310 u16 16) u28 28) u80 80),Z2057,Z2057⟩,⟨Z2960,(R Z7793 u64 64),Z2960,Z2960⟩,(R (R Z4736 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5010 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1445,Z6434,Z1445,Z1445⟩,⟨(R u45 Z2310 45),Z7411,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3436⟩,⟨⟨(R Z587 u16 16),Z5363,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1611,Z6803,Z1611,Z1611⟩,⟨(R u113 Z2557 113),Z7552,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3800⟩,⟨⟨Z989,Z5704,Z989,Z989⟩,⟨Z1863,(R (R Z7181 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u87 Z2823 87),(R Z7681 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z4278⟩,⟨⟨(R u87 Z1189 87),(R (R (R Z5869 u62 62) u124 124) u126 126),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2092,(R (R Z7332 u16 16) u80 80),Z2092,Z2092⟩,⟨(R u107 Z3045 107),(R Z7847 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩,(R Z4788 u72 72)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R Z5055 u124 124),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨Z1494,(R Z6532 u64 64),Z1494,Z1494⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7429,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3563⟩,⟨⟨(R Z617 u80 80),Z5389,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z6852,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨Z2645,(R Z7588 u28 28),Z2645,Z2645⟩,Z3861⟩,⟨⟨Z1022,Z5742,Z1022,Z1022⟩,⟨Z1889,(R Z7217 u28 28),Z1889,Z1889⟩,⟨(R Z2865 u64 64),(R Z7735 u28 28),(R Z2865 u64 64),(R Z2865 u64 64)⟩,(R (R Z4506 u62 62) u126 126)⟩,⟨⟨Z1217,(R (R Z6234 u16 16) u80 80),Z1217,Z1217⟩,⟨(R u43 Z2211 43),(R (R Z7348 u16 16) u80 80),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R Z3153 u126 126),(R Z4849 u72 72)⟩⟩,⟨⟨⟨(R (R Z375 u6 6) u16 16),Z5254,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1518,Z6694,Z1518,Z1518⟩,⟨(R Z2486 u80 80),Z7453,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3620⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5471 u62 62) u86 86) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1677 u80 80),(R (R Z7063 u16 16) u80 80),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨Z2681,Z7624,Z2681,Z2681⟩,(R Z4004 u72 72)⟩,⟨⟨Z1038,Z5770,Z1038,Z1038⟩,⟨Z2017,(R (R Z7294 u16 16) u80 80),Z2017,Z2017⟩,⟨Z2885,Z7772,Z2885,Z2885⟩,(R (R Z4668 u62 62) u126 126)⟩,⟨⟨(R Z1304 u90 90),(R (R Z6270 u16 16) u80 80),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2234 107),(R (R Z7365 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3260,(R (R (R Z4896 u62 62) u72 72) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4957 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1389,Z6328,Z1389,Z1389⟩,⟨(R u107 Z2272 107),(R (R Z7392 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3359⟩,⟨⟨(R u43 Z531 43),Z5302,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1599,Z6779,Z1599,Z1599⟩,⟨(R u49 Z2527 49),(R Z7487 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3758⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R (R Z5670 u62 62) u126 126),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1833,(R Z7144 u64 64),Z1833,Z1833⟩,⟨Z2787,Z7661,Z2787,Z2787⟩,Z4208⟩,⟨⟨(R Z1121 u6 6),(R (R (R Z5850 u62 62) u124 124) u126 126),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z2067,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2067,Z2067⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7804,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,(R (R (R Z4749 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨Z159,Z5020,Z159,Z159⟩,⟨(R (R Z1461 u90 90) u124 124),Z6466,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 Z2321 109),Z7417,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3463⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5375,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u87 Z1615 87),(R Z6817 u64 64),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2579 49),(R Z7568 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3820⟩,⟨⟨Z995,(R (R Z5715 u62 62) u126 126),Z995,Z995⟩,⟨Z1873,(R (R Z7185 u16 16) u80 80),Z1873,Z1873⟩,⟨Z2834,(R Z7686 u64 64),Z2834,Z2834⟩,(R (R Z4308 u62 62) u126 126)⟩,⟨⟨(R u87 Z1195 87),Z5976,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7336 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R Z3075 u28 28) u64 64),(R Z4794 u72 72)⟩⟩,⟨⟨⟨Z309,Z5198,Z309,Z309⟩,⟨Z1500,(R Z6564 u28 28),Z1500,Z1500⟩,⟨Z2435,(R Z7433 u64 64),Z2435,Z2435⟩,Z3578⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5400 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1656,Z6875,Z1656,Z1656⟩,⟨Z2651,Z7598,Z2651,Z2651⟩,Z3866⟩,⟨⟨Z1026,(R (R Z5748 u62 62) u126 126),Z1026,Z1026⟩,⟨(R u109 Z1930 109),Z7234,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2871,(R Z7739 u28 28),Z2871,Z2871⟩,(R (R Z4546 u62 62) u126 126)⟩,⟨⟨Z1221,(R (R Z6242 u16 16) u80 80),Z1221,Z1221⟩,⟨(R u43 Z2221 43),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z3235 u64 64),(R Z4859 u72 72)⟩⟩,⟨⟨⟨Z406,Z5258,Z406,Z406⟩,⟨(R u26 Z1524 26),(R (R Z6732 u16 16) u80 80),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2508 113),Z7457,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3641⟩,⟨⟨(R Z773 u80 80),(R (R Z5491 u86 86) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2708 113),Z7634,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4032 u72 72)⟩,⟨⟨Z1042,(R (R Z5781 u62 62) u126 126),Z1042,Z1042⟩,⟨Z2022,(R (R Z7298 u16 16) u80 80),Z2022,Z2022⟩,⟨Z2889,Z7777,Z2889,Z2889⟩,(R (R Z4702 u62 62) u126 126)⟩,⟨⟨(R u26 Z1313 26),(R (R Z6286 u16 16) u80 80),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2239 107),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3298,(R (R (R (R Z4901 u62 62) u72 72) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4928,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1324 26),Z6296,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2244 43),(R (R Z7381 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u65 Z449 65),(R Z5265 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1573,(R (R Z6767 u16 16) u80 80),Z1573,Z1573⟩,⟨(R u113 Z2513 113),Z7469,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3684⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5504 u62 62) u86 86) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1769 102),Z7078,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2719 113),(R Z7646 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4048 u72 72)⟩,⟨⟨Z1096,Z5801,Z1096,Z1096⟩,⟨Z2046,(R (R Z7303 u16 16) u80 80),Z2046,Z2046⟩,⟨(R u113 Z2924 113),(R Z7786 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R (R Z4716 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5001,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1395,(R Z6346 u64 64),Z1395,Z1395⟩,⟨(R u45 Z2299 45),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3394⟩,⟨⟨(R u107 Z551 107),(R Z5311 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1604,Z6788,Z1604,Z1604⟩,⟨(R u113 Z2550 113),Z7507,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3763⟩,⟨⟨(R u87 Z967 87),(R Z5695 u124 124),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1847,(R (R Z7174 u16 16) u80 80),Z1847,Z1847⟩,⟨Z2816,Z7673,Z2816,Z2816⟩,Z4240⟩,⟨⟨(R u87 Z1179 87),(R (R (R Z5860 u62 62) u124 124) u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u102 Z2078 102),(R (R Z7324 u16 16) u80 80),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R u43 Z3005 43),Z7834,(R u43 Z3005 43),(R u43 Z3005 43)⟩,(R Z4774 u72 72)⟩⟩,⟨⟨⟨Z175,(R (R Z5040 u62 62) u126 126),Z175,Z175⟩,⟨Z1466,Z6478,Z1466,Z1466⟩,⟨(R u109 Z2327 109),(R Z7422 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3498⟩,⟨⟨Z606,(R (R Z5380 u62 62) u126 126),Z606,Z606⟩,⟨Z1625,(R Z6828 u64 64),Z1625,Z1625⟩,⟨(R u113 Z2605 113),Z7573,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3829⟩,⟨⟨Z1005,Z5732,Z1005,Z1005⟩,⟨Z1882,Z7191,Z1882,Z1882⟩,⟨Z2846,Z7703,Z2846,Z2846⟩,(R (R (R Z4362 u62 62) u86 86) u126 126)⟩,⟨⟨(R u87 Z1200 87),(R (R Z6172 u16 16) u80 80),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2176,(R (R Z7341 u16 16) u80 80),Z2176,Z2176⟩,(R u45 Z3119 45),(R (R Z4804 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u87 Z346 87),(R (R Z5206 u62 62) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1509,Z6594,Z1509,Z1509⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7443 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3613⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R Z5413 u62 62) u126 126),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1666,(R (R Z7053 u16 16) u80 80),Z1666,Z1666⟩,⟨Z2673,(R Z7604 u64 64),Z2673,Z2673⟩,Z3882⟩,⟨⟨Z1031,Z5755,Z1031,Z1031⟩,⟨(R u102 (R u70 Z1979 70) 102),(R Z7247 u64 64),(R u102 (R u70 Z1979 70) 102),(R u102 (R u70 Z1979 70) 102)⟩,⟨Z2878,(R Z7755 u28 28),Z2878,Z2878⟩,(R (R Z4584 u62 62) u126 126)⟩,⟨⟨Z1254,(R (R Z6252 u16 16) u80 80),Z1254,Z1254⟩,⟨(R u107 Z2226 107),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3241,(R Z4869 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4940,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u26 Z1330 26) u28 28),Z6304,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u43 Z2248 43),(R (R Z7385 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u78 Z486 78),Z5276,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1579,(R (R Z6771 u16 16) u80 80),Z1579,Z1579⟩,⟨(R u113 Z2517 113),Z7476,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3708⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5653,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1784,Z7102,Z1784,Z1784⟩,⟨Z2731,Z7652,Z2731,Z2731⟩,Z4088⟩,⟨⟨Z1102,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1102,Z1102⟩,⟨Z2054,(R (R Z7307 u16 16) u80 80),Z2054,Z2054⟩,⟨Z2942,(R Z7790 u64 64),Z2942,Z2942⟩,(R Z4728 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5006,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1411,(R Z6400 u64 64),Z1411,Z1411⟩,⟨(R u45 Z2307 45),Z7406,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3432⟩,⟨⟨(R u107 Z558 107),Z5354,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1608,Z6794,Z1608,Z1608⟩,⟨(R u113 Z2554 113),Z7535,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3793⟩,⟨⟨(R u87 Z980 87),(R (R Z5700 u62 62) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1856,(R (R (R Z7178 u16 16) u28 28) u80 80),Z1856,Z1856⟩,⟨(R u87 Z2820 87),(R Z7677 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z4252⟩,⟨⟨(R u87 Z1183 87),(R (R (R Z5866 u62 62) u124 124) u126 126),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u102 Z2086 102),(R (R Z7328 u16 16) u80 80),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u107 Z3041 107),(R Z7841 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩,(R (R (R Z4782 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),(R (R Z5049 u62 62) u126 126),(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨Z1477,(R Z6494 u28 28),Z1477,Z1477⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7426,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3524⟩,⟨⟨(R Z614 u80 80),Z5386,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z6849,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2617 113),(R Z7577 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3858⟩,⟨⟨Z1018,Z5739,Z1018,Z1018⟩,⟨Z1886,Z7200,Z1886,Z1886⟩,⟨Z2853,(R Z7732 u64 64),Z2853,Z2853⟩,Z4492⟩,⟨⟨Z1214,Z6218,Z1214,Z1214⟩,⟨(R Z2203 u110 110),(R (R Z7345 u16 16) u80 80),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R u109 Z3147 109),(R Z4838 u72 72)⟩⟩,⟨⟨⟨Z363,Z5248,Z363,Z363⟩,⟨Z1515,Z6674,Z1515,Z1515⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z7450 u28 28),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3617⟩,⟨⟨(R Z746 u16 16),(R (R Z5417 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1674 u80 80),(R (R (R Z7058 u16 16) u28 28) u80 80),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R Z2678 u124 124),Z7619,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3886⟩,⟨⟨Z1035,(R (R Z5759 u62 62) u126 126),Z1035,Z1035⟩,⟨(R u102 (R u70 Z1988 70) 102),Z7263,(R u102 (R u70 Z1988 70) 102),(R u102 (R u70 Z1988 70) 102)⟩,⟨Z2882,(R Z7764 u28 28),Z2882,Z2882⟩,(R (R Z4615 u62 62) u126 126)⟩,⟨⟨Z1296,(R (R Z6260 u16 16) u80 80),Z1296,Z1296⟩,⟨(R u107 Z2230 107),(R (R Z7362 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3248,(R (R Z4886 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4949 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1385 u28 28),(R Z6312 u28 28),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2252 43),(R (R Z7389 u16 16) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3337⟩,⟨⟨Z512,(R (R Z5296 u62 62) u126 126),Z512,Z512⟩,⟨Z1588,(R (R Z6776 u16 16) u80 80),Z1588,Z1588⟩,⟨(R u49 Z2523 49),(R Z7482 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3722⟩,⟨⟨Z906,(R Z5660 u124 124),Z906,Z906⟩,⟨(R u107 Z1819 107),(R Z7135 u28 28),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u102 Z2763 102),Z7656,(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z4118⟩,⟨⟨Z1110,(R Z5847 u124 124),Z1110,Z1110⟩,⟨Z2058,(R (R Z7311 u16 16) u80 80),Z2058,Z2058⟩,⟨(R u26 Z2962 26),Z7794,(R u26 Z2962 26),(R u26 Z2962 26)⟩,(R Z4741 u72 72)⟩⟩,⟨⟨⟨Z139,Z5011,Z139,Z139⟩,⟨Z1447,Z6458,Z1447,Z1447⟩,⟨(R u45 Z2311 45),Z7412,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3437⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5371 u62 62) u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u87 Z1612 87),Z6806,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2558 113),Z7558,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3811⟩,⟨⟨Z990,(R (R (R Z5705 u62 62) u124 124) u126 126),Z990,Z990⟩,⟨Z1866,(R (R Z7182 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u87 Z2828 87),Z7682,(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z4294⟩,⟨⟨(R u87 Z1190 87),(R (R Z5871 u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2100 u72 72),(R (R (R Z7333 u16 16) u28 28) u80 80),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z3047 u124 124),(R Z7848 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩,(R Z4789 u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5056 u62 62) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1496,(R Z6537 u28 28),Z1496,Z1496⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7430,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3572⟩,⟨⟨Z618,Z5397,Z618,Z618⟩,⟨Z1652,(R Z6855 u64 64),Z1652,Z1652⟩,⟨Z2646,(R Z7593 u28 28),Z2646,Z2646⟩,Z3862⟩,⟨⟨Z1023,(R Z5744 u124 124),Z1023,Z1023⟩,⟨Z1890,Z7223,Z1890,Z1890⟩,⟨Z2867,(R Z7736 u28 28),Z2867,Z2867⟩,(R (R Z4508 u62 62) u126 126)⟩,⟨⟨Z1218,(R (R Z6236 u16 16) u80 80),Z1218,Z1218⟩,⟨(R u43 Z2212 43),(R (R Z7349 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3211,(R Z4850 u72 72)⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u16 16),(R Z5255 u124 124),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1519,(R Z6698 u64 64),Z1519,Z1519⟩,⟨(R u49 Z2505 49),Z7454,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3632⟩,⟨⟨Z750,(R Z5477 u86 86),Z750,Z750⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7064 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2682 49),(R Z7626 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4006 u72 72)⟩,⟨⟨Z1039,(R Z5771 u124 124),Z1039,Z1039⟩,⟨Z2018,(R (R Z7295 u16 16) u80 80),Z2018,Z2018⟩,⟨Z2886,Z7774,Z2886,Z2886⟩,(R Z4684 u124 124)⟩,⟨⟨(R Z1305 u90 90),(R (R Z6272 u16 16) u80 80),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2235 107),(R (R Z7366 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3261,(R (R Z4898 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R (R Z4964 u62 62) u86 86) u126 126),Z88,Z88⟩,⟨Z1390,Z6332,Z1390,Z1390⟩,⟨(R u107 Z2273 107),(R (R Z7393 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3384⟩,⟨⟨(R u107 Z542 107),(R (R Z5305 u62 62) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1600 87),Z6780,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2528 49),(R Z7488 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3759⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),Z5671,(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨Z1837,Z7148,Z1837,Z1837⟩,⟨Z2795,Z7665,Z2795,Z2795⟩,Z4218⟩,⟨⟨(R u87 Z1175 87),(R Z5851 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2068,(R (R Z7320 u16 16) u80 80),Z2068,Z2068⟩,⟨(R (R Z2996 u90 90) u124 124),Z7812,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩,(R Z4768 u72 72)⟩⟩,⟨⟨⟨Z160,Z5022,Z160,Z160⟩,⟨(R (R Z1462 u90 90) u124 124),Z6470,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u109 Z2323 109),Z7418,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3464⟩,⟨⟨Z593,Z5376,Z593,Z593⟩,⟨(R u87 Z1616 87),Z6820,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2588 49),Z7569,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3823⟩,⟨⟨Z996,Z5716,Z996,Z996⟩,⟨Z1875,(R (R Z7186 u16 16) u80 80),Z1875,Z1875⟩,⟨Z2840,(R Z7688 u28 28),Z2840,Z2840⟩,Z4312⟩,⟨⟨(R u87 Z1196 87),Z5984,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7337 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3076 u28 28),(R Z4795 u72 72)⟩⟩,⟨⟨⟨Z315,Z5199,Z315,Z315⟩,⟨Z1501,(R (R Z6568 u28 28) u64 64),Z1501,Z1501⟩,⟨Z2446,(R Z7434 u28 28),Z2446,Z2446⟩,Z3579⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5401 u62 62) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1658,(R Z6877 u64 64),Z1658,Z1658⟩,⟨Z2660,Z7599,Z2660,Z2660⟩,Z3868⟩,⟨⟨Z1027,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1027,Z1027⟩,⟨(R u102 Z1970 102),Z7236,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2873,(R (R Z7740 u28 28) u64 64),Z2873,Z2873⟩,(R (R Z4548 u62 62) u126 126)⟩,⟨⟨(R u87 Z1232 87),(R (R Z6244 u16 16) u80 80),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2222 43),(R (R (R Z7353 u16 16) u28 28) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3236 u64 64),(R Z4861 u72 72)⟩⟩,⟨⟨⟨(R u1 Z414 1),Z5259,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1530 26),(R (R Z6748 u16 16) u80 80),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2509 113),Z7459,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3654⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5492 u62 62) u86 86) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1731,Z7069,Z1731,Z1731⟩,⟨(R u113 Z2712 113),Z7639,(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R Z4036 u72 72)⟩,⟨⟨(R Z1064 u23 23),(R (R Z5784 u62 62) u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2026,(R (R Z7299 u16 16) u80 80),Z2026,Z2026⟩,⟨Z2890,(R Z7781 u64 64),Z2890,Z2890⟩,(R (R Z4704 u62 62) u126 126)⟩,⟨⟨(R u26 Z1314 26),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2240 107),(R (R Z7375 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3299,(R (R Z4902 u72 72) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4934 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z1325 26),Z6298,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2245 43),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z455,(R (R Z5266 u62 62) u126 126),Z455,Z455⟩,⟨Z1575,(R (R Z6768 u16 16) u80 80),Z1575,Z1575⟩,⟨(R u113 Z2514 113),(R Z7473 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3686⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5505 u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1771,(R Z7081 u64 64),Z1771,Z1771⟩,⟨(R u113 Z2720 113),(R Z7647 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4056⟩,⟨⟨Z1097,(R (R Z5805 u62 62) u126 126),Z1097,Z1097⟩,⟨Z2047,(R (R Z7304 u16 16) u80 80),Z2047,Z2047⟩,⟨(R u113 Z2928 113),Z7787,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4720⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5002,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1407,(R Z6348 u64 64),Z1407,Z1407⟩,⟨(R u45 Z2300 45),Z7399,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3395⟩,⟨⟨(R u107 Z554 107),(R (R Z5312 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1605,Z6789,Z1605,Z1605⟩,⟨(R u113 Z2551 113),(R Z7522 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3764⟩,⟨⟨(R u87 Z968 87),(R (R Z5696 u62 62) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1849,(R (R Z7175 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u87 Z2817 87),Z7674,(R u87 Z2817 87),(R u87 Z2817 87)⟩,(R Z4244 u124 124)⟩,⟨⟨(R u87 Z1180 87),(R Z5861 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2080,(R (R Z7325 u16 16) u80 80),Z2080,Z2080⟩,⟨(R u43 Z3009 43),(R Z7836 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩,(R Z4779 u72 72)⟩⟩,⟨⟨⟨Z176,Z5042,Z176,Z176⟩,⟨Z1467,Z6482,Z1467,Z1467⟩,⟨(R (R u109 Z2328 109) u110 110),Z7423,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3500⟩,⟨⟨Z611,Z5381,Z611,Z611⟩,⟨Z1627,Z6837,Z1627,Z1627⟩,⟨(R u113 Z2612 113),Z7574,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3830⟩,⟨⟨Z1008,Z5734,Z1008,Z1008⟩,⟨Z1883,(R Z7192 u28 28),Z1883,Z1883⟩,⟨Z2847,(R Z7704 u64 64),Z2847,Z2847⟩,(R (R (R Z4364 u62 62) u86 86) u126 126)⟩,⟨⟨Z1201,Z6174,Z1201,Z1201⟩,⟨Z2178,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2178,Z2178⟩,(R u45 Z3121 45),(R (R Z4809 u72 72) u86 86)⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z5207,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1510,(R Z6598 u64 64),Z1510,Z1510⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7444 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3614⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z5414,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1669,(R (R Z7055 u16 16) u80 80),Z1669,Z1669⟩,⟨(R Z2675 u124 124),Z7608,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3883⟩,⟨⟨Z1032,Z5756,Z1032,Z1032⟩,⟨(R u102 Z1981 102),(R Z7248 u28 28),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2879,(R (R Z7758 u28 28) u64 64),Z2879,Z2879⟩,(R Z4612 u124 124)⟩,⟨⟨(R u26 Z1255 26),(R (R (R Z6254 u16 16) u28 28) u80 80),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2227 107),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3242,(R (R Z4873 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4941,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1360,Z6306,Z1360,Z1360⟩,⟨(R u43 Z2249 43),(R (R Z7386 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3317⟩,⟨⟨(R u78 Z492 78),Z5278,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1582,(R (R Z6773 u16 16) u80 80),Z1582,Z1582⟩,⟨(R u113 Z2518 113),(R Z7478 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3715⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5654,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1789 43),Z7103,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2734,Z7653,Z2734,Z2734⟩,(R Z4112 u124 124)⟩,⟨⟨Z1104,(R (R Z5816 u62 62) u126 126),Z1104,Z1104⟩,⟨Z2055,(R (R Z7308 u16 16) u80 80),Z2055,Z2055⟩,⟨Z2946,Z7791,Z2946,Z2946⟩,(R (R Z4730 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5007,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1412,Z6404,Z1412,Z1412⟩,⟨(R u45 Z2308 45),Z7408,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3433⟩,⟨⟨Z565,Z5357,Z565,Z565⟩,⟨(R u87 Z1609 87),Z6797,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2555 113),(R Z7538 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3794⟩,⟨⟨(R u87 Z981 87),Z5701,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1858,(R (R Z7179 u16 16) u80 80),Z1858,Z1858⟩,⟨Z2821,Z7678,Z2821,Z2821⟩,Z4268⟩,⟨⟨(R u87 Z1184 87),(R Z5867 u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u102 Z2087 102),(R (R Z7330 u16 16) u80 80),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R u107 Z3042 107),Z7843,(R u107 Z3042 107),(R u107 Z3042 107)⟩,(R Z4783 u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),(R (R Z5052 u62 62) u126 126),(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨Z1489,Z6518,Z1489,Z1489⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7427,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3525⟩,⟨⟨Z615,(R Z5387 u124 124),Z615,Z615⟩,⟨(R (R Z1649 u16 16) u64 64),Z6850,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2626,Z7579,Z2626,Z2626⟩,Z3859⟩,⟨⟨Z1020,(R Z5740 u124 124),Z1020,Z1020⟩,⟨Z1887,(R Z7201 u64 64),Z1887,Z1887⟩,⟨Z2856,(R Z7733 u28 28),Z2856,Z2856⟩,Z4496⟩,⟨⟨Z1215,Z6227,Z1215,Z1215⟩,⟨(R Z2204 u110 110),(R (R Z7346 u16 16) u80 80),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R u109 Z3150 109),(R Z4840 u72 72)⟩⟩,⟨⟨⟨Z372,Z5252,Z372,Z372⟩,⟨Z1516,Z6678,Z1516,Z1516⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z7451 u28 28),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3618⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5452 u62 62) u86 86) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1675 u80 80),(R (R Z7059 u16 16) u80 80),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R Z2679 u124 124),(R Z7622 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,(R Z3984 u72 72)⟩,⟨⟨Z1036,Z5760,Z1036,Z1036⟩,⟨(R (R u102 Z1990 102) u110 110),(R Z7264 u64 64),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2883,(R (R Z7765 u28 28) u64 64),Z2883,Z2883⟩,(R (R Z4616 u62 62) u126 126)⟩,⟨⟨(R Z1301 u90 90),(R (R Z6261 u16 16) u80 80),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2232 107),(R (R Z7363 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3250,(R (R (R Z4887 u62 62) u72 72) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4950 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1387,Z6314,Z1387,Z1387⟩,⟨(R u107 Z2269 107),(R (R Z7390 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3339⟩,⟨⟨(R u43 Z519 43),Z5297,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1591,(R (R Z6777 u16 16) u80 80),Z1591,Z1591⟩,⟨(R u49 Z2525 49),Z7484,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3724⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),(R (R Z5661 u62 62) u126 126),(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨(R u107 Z1827 107),(R (R Z7136 u28 28) u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u102 Z2772 102),Z7657,(R u102 Z2772 102),(R u102 Z2772 102)⟩,(R Z4196 u86 86)⟩,⟨⟨Z1113,(R (R Z5848 u62 62) u126 126),Z1113,Z1113⟩,⟨Z2059,(R (R Z7316 u16 16) u80 80),Z2059,Z2059⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7795 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩,(R Z4744 u72 72)⟩⟩,⟨⟨⟨Z141,Z5012,Z141,Z141⟩,⟨Z1456,Z6460,Z1456,Z1456⟩,⟨(R u109 Z2319 109),(R Z7413 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3439⟩,⟨⟨(R Z589 u28 28),Z5372,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u87 Z1613 87),Z6809,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2574,(R Z7563 u64 64),Z2574,Z2574⟩,Z3817⟩,⟨⟨Z992,(R Z5706 u124 124),Z992,Z992⟩,⟨Z1867,(R (R Z7183 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u87 Z2831 87),Z7683,(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z4296⟩,⟨⟨(R u87 Z1193 87),(R (R (R Z5872 u62 62) u124 124) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7334 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z3073 u64 64),(R Z7850 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R Z4790 u72 72)⟩⟩,⟨⟨⟨Z300,Z5196,Z300,Z300⟩,⟨Z1497,(R Z6554 u28 28),Z1497,Z1497⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7431,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3574⟩,⟨⟨(R u45 Z634 45),Z5398,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1653,Z6859,Z1653,Z1653⟩,⟨Z2647,(R Z7595 u28 28),Z2647,Z2647⟩,Z3863⟩,⟨⟨Z1024,(R (R Z5745 u62 62) u126 126),Z1024,Z1024⟩,⟨(R u109 (R u102 Z1918 102) 109),Z7227,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2868,(R Z7737 u28 28),Z2868,Z2868⟩,Z4536⟩,⟨⟨Z1219,(R (R Z6238 u16 16) u80 80),Z1219,Z1219⟩,⟨(R u43 Z2213 43),(R (R Z7350 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3232 u64 64),(R Z4853 u72 72)⟩⟩,⟨⟨⟨(R Z378 u16 16),(R (R Z5256 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u26 Z1520 26),(R Z6700 u64 64),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2506 113),Z7455,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3633⟩,⟨⟨Z767,(R (R Z5478 u86 86) u124 124),Z767,Z767⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7065 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2688 49),Z7628,(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R Z4012 u72 72)⟩,⟨⟨Z1040,(R (R Z5772 u62 62) u126 126),Z1040,Z1040⟩,⟨Z2020,(R (R Z7296 u16 16) u80 80),Z2020,Z2020⟩,⟨Z2887,(R Z7775 u64 64),Z2887,Z2887⟩,(R (R Z4686 u62 62) u126 126)⟩,⟨⟨Z1306,(R (R Z6278 u16 16) u80 80),Z1306,Z1306⟩,⟨(R u107 Z2236 107),(R (R Z7367 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3262,(R (R (R Z4899 u62 62) u72 72) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4965 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1391,Z6334,Z1391,Z1391⟩,⟨(R u107 Z2275 107),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3388⟩,⟨⟨(R u107 Z545 107),Z5306,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1601,Z6781,Z1601,Z1601⟩,⟨(R u49 Z2529 49),Z7489,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3760⟩,⟨⟨Z936,(R Z5677 u124 124),Z936,Z936⟩,⟨Z1840,Z7163,Z1840,Z1840⟩,⟨(R Z2809 u23 23),Z7667,(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z4220⟩,⟨⟨(R u87 Z1176 87),(R (R Z5852 u62 62) u126 126),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2069,(R (R Z7321 u16 16) u80 80),Z2069,Z2069⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7814 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩,(R (R Z4769 u72 72) u86 86)⟩⟩,⟨⟨⟨Z161,Z5023,Z161,Z161⟩,⟨(R (R Z1463 u90 90) u124 124),Z6472,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u109 Z2324 109),Z7419,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3465⟩,⟨⟨Z594,Z5377,Z594,Z594⟩,⟨Z1617,Z6822,Z1617,Z1617⟩,⟨(R u113 Z2602 113),Z7570,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3825⟩,⟨⟨Z999,Z5719,Z999,Z999⟩,⟨Z1877,(R (R (R Z7187 u16 16) u64 64) u80 80),Z1877,Z1877⟩,⟨Z2841,(R Z7695 u28 28),Z2841,Z2841⟩,(R Z4344 u86 86)⟩,⟨⟨(R u87 Z1197 87),Z6012,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7338 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z3077 u28 28) u64 64),(R (R Z4796 u72 72) u124 124)⟩⟩,⟨⟨⟨(R Z323 u23 23),Z5201,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1503,Z6578,Z1503,Z1503⟩,⟨(R Z2456 u64 64),Z7435,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3589⟩,⟨⟨(R u109 Z660 109),Z5402,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1660,(R Z6880 u64 64),Z1660,Z1660⟩,⟨Z2661,Z7600,Z2661,Z2661⟩,Z3875⟩,⟨⟨Z1028,(R Z5751 u124 124),Z1028,Z1028⟩,⟨(R u102 Z1972 102),(R Z7238 u28 28),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2875,(R (R Z7747 u28 28) u64 64),Z2875,Z2875⟩,Z4556⟩,⟨⟨(R u87 Z1234 87),(R (R Z6246 u16 16) u80 80),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2223 43),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3237,(R Z4864 u72 72)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5262,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u78 Z1548 78),(R (R Z6764 u16 16) u80 80),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u113 Z2510 113),(R Z7460 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3656⟩,⟨⟨(R Z775 u80 80),(R (R (R Z5497 u62 62) u86 86) u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1754 u38 38),(R Z7072 u28 28),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2713 113),Z7641,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4040 u72 72) u124 124)⟩,⟨⟨(R Z1065 u23 23),(R (R (R Z5786 u62 62) u124 124) u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2041,(R (R Z7300 u16 16) u80 80),Z2041,Z2041⟩,⟨Z2891,Z7782,Z2891,Z2891⟩,Z4708⟩,⟨⟨(R u26 Z1315 26),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2241 107),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3300,(R (R (R Z4903 u62 62) u72 72) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4935 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z1326 26),Z6300,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2246 43),(R (R Z7383 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3314 u126 126)⟩,⟨⟨Z459,Z5267,Z459,Z459⟩,⟨Z1576,(R (R (R Z6769 u16 16) u28 28) u80 80),Z1576,Z1576⟩,⟨(R u113 Z2515 113),Z7474,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3688⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R (R Z5506 u62 62) u86 86) u124 124) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1774 102),Z7090,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2725 113),(R Z7648 u28 28),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4074⟩,⟨⟨Z1099,(R (R Z5809 u62 62) u126 126),Z1099,Z1099⟩,⟨Z2048,(R (R Z7305 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u113 Z2934 113),Z7788,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R (R Z4722 u62 62) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5003,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1408,Z6356,Z1408,Z1408⟩,⟨(R u45 Z2301 45),Z7402,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3397⟩,⟨⟨(R u107 Z556 107),(R (R Z5324 u86 86) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1606 87),Z6790,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2552 113),(R (R Z7530 u28 28) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3767⟩,⟨⟨(R u87 Z969 87),Z5697,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1850,(R (R Z7176 u16 16) u80 80),Z1850,Z1850⟩,⟨Z2818,Z7675,Z2818,Z2818⟩,(R (R Z4246 u62 62) u126 126)⟩,⟨⟨(R u87 Z1181 87),(R (R Z5862 u62 62) u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2081,(R (R Z7326 u16 16) u80 80),Z2081,Z2081⟩,⟨(R u43 Z3018 43),Z7837,(R u43 Z3018 43),(R u43 Z3018 43)⟩,(R Z4780 u72 72)⟩⟩,⟨⟨⟨Z177,(R (R Z5045 u62 62) u126 126),Z177,Z177⟩,⟨Z1468,(R Z6490 u64 64),Z1468,Z1468⟩,⟨(R u45 Z2330 45),(R Z7424 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3503⟩,⟨⟨(R Z612 u80 80),Z5383,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z6839 u28 28),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2613 113),Z7575,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3831⟩,⟨⟨Z1016,(R (R Z5736 u62 62) u126 126),Z1016,Z1016⟩,⟨Z1884,Z7193,Z1884,Z1884⟩,⟨Z2850,Z7708,Z2850,Z2850⟩,(R Z4368 u86 86)⟩,⟨⟨Z1212,Z6176,Z1212,Z1212⟩,⟨Z2179,(R (R (R Z7343 u16 16) u28 28) u80 80),Z2179,Z2179⟩,(R u109 Z3143 109),(R (R (R Z4810 u72 72) u86 86) u124 124)⟩⟩,⟨⟨⟨Z359,(R (R (R Z5220 u62 62) u86 86) u126 126),Z359,Z359⟩,⟨Z1513,(R Z6600 u64 64),Z1513,Z1513⟩,⟨Z2478,(R Z7447 u28 28),Z2478,Z2478⟩,Z3615⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R Z5415 u62 62) u124 124) u126 126),(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R Z1672 u80 80),(R (R Z7056 u16 16) u80 80),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R Z2676 u124 124),(R Z7617 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3884⟩,⟨⟨Z1033,Z5757,Z1033,Z1033⟩,⟨(R u102 (R u70 Z1982 70) 102),(R Z7255 u28 28),(R u102 (R u70 Z1982 70) 102),(R u102 (R u70 Z1982 70) 102)⟩,⟨Z2880,(R Z7759 u28 28),Z2880,Z2880⟩,(R (R Z4613 u62 62) u126 126)⟩,⟨⟨Z1292,(R (R (R Z6256 u16 16) u28 28) u80 80),Z1292,Z1292⟩,⟨(R u107 Z2228 107),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3244,(R (R (R Z4874 u62 62) u72 72) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4942,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1371,Z6308,Z1371,Z1371⟩,⟨(R u43 Z2250 43),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3319⟩,⟨⟨(R u78 Z498 78),(R (R Z5283 u62 62) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1584,(R (R Z6774 u16 16) u80 80),Z1584,Z1584⟩,⟨(R u113 Z2519 113),Z7479,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3716⟩,⟨⟨Z883,Z5657,Z883,Z883⟩,⟨(R u107 Z1815 107),Z7109,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2755 u38 38) u62 62),Z7654,(R (R Z2755 u38 38) u62 62),(R (R Z2755 u38 38) u62 62)⟩,(R (R Z4114 u62 62) u126 126)⟩,⟨⟨Z1106,(R (R Z5841 u62 62) u126 126),Z1106,Z1106⟩,⟨Z2056,(R (R Z7309 u16 16) u80 80),Z2056,Z2056⟩,⟨Z2949,Z7792,Z2949,Z2949⟩,(R (R Z4732 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5009 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1444,Z6416,Z1444,Z1444⟩,⟨(R u45 Z2309 45),(R Z7410 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3434⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5362,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1610,Z6801,Z1610,Z1610⟩,⟨(R u113 Z2556 113),Z7542,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3799⟩,⟨⟨Z986,(R (R Z5703 u62 62) u126 126),Z986,Z986⟩,⟨Z1862,(R (R Z7180 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u87 Z2822 87),Z7679,(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z4270⟩,⟨⟨(R u87 Z1188 87),(R (R Z5868 u62 62) u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u102 Z2089 102),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u107 Z3044 107),(R Z7845 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩,(R Z4787 u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R (R (R Z5054 u62 62) u124 124) u126 126),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨Z1493,Z6526,Z1493,Z1493⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7428,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3528⟩,⟨⟨(R Z616 u80 80),(R (R Z5388 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6851,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2628,Z7584,Z2628,Z2628⟩,Z3860⟩,⟨⟨Z1021,(R (R Z5741 u62 62) u126 126),Z1021,Z1021⟩,⟨Z1888,Z7215,Z1888,Z1888⟩,⟨Z2859,(R Z7734 u28 28),Z2859,Z2859⟩,(R Z4504 u124 124)⟩,⟨⟨Z1216,(R Z6232 u64 64),Z1216,Z1216⟩,⟨(R Z2206 u110 110),(R (R Z7347 u16 16) u80 80),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R u109 Z3151 109),(R (R (R Z4847 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R (R Z374 u6 6) u16 16),Z5253,(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨Z1517,Z6690,Z1517,Z1517⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R Z7452 u28 28) u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3619⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5462 u62 62) u86 86) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1676 u80 80),(R (R Z7062 u16 16) u80 80),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R Z2680 u124 124),Z7623,(R Z2680 u124 124),(R Z2680 u124 124)⟩,(R Z3986 u72 72)⟩,⟨⟨Z1037,Z5769,Z1037,Z1037⟩,⟨Z2006,(R (R Z7293 u16 16) u80 80),Z2006,Z2006⟩,⟨Z2884,(R (R Z7768 u28 28) u64 64),Z2884,Z2884⟩,Z4620⟩,⟨⟨(R Z1302 u90 90),(R (R Z6264 u16 16) u80 80),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2233 107),(R (R Z7364 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3258,(R (R (R Z4892 u62 62) u72 72) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4951,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1388,Z6316,Z1388,Z1388⟩,⟨(R u107 Z2270 107),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3357⟩,⟨⟨(R u43 Z522 43),(R (R Z5301 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1593 u23 23),(R (R (R Z6778 u16 16) u64 64) u80 80),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u49 Z2526 49),(R Z7485 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3756⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z5662,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R u107 Z1828 107),Z7141,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7659 u64 64),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,Z4206⟩,⟨⟨(R Z1116 u6 6),Z5849,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z2066,(R (R Z7318 u16 16) u80 80),Z2066,Z2066⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7796 u64 64),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,(R (R Z4748 u72 72) u124 124)⟩⟩,⟨⟨⟨Z158,(R (R Z5019 u62 62) u126 126),Z158,Z158⟩,⟨(R Z1460 u90 90),Z6462,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 Z2320 109),Z7414,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3460⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5373,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1614,Z6814,Z1614,Z1614⟩,⟨(R u49 Z2576 49),Z7567,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3818⟩,⟨⟨Z993,(R (R Z5707 u62 62) u126 126),Z993,Z993⟩,⟨Z1869,(R (R Z7184 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u87 Z2833 87),(R Z7684 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩,(R (R Z4306 u62 62) u126 126)⟩,⟨⟨(R u87 Z1194 87),Z5972,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7335 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7851 u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩,(R Z4792 u72 72)⟩⟩,⟨⟨⟨Z304,Z5197,Z304,Z304⟩,⟨Z1499,(R Z6562 u28 28),Z1499,Z1499⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7432,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3575⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5399,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1655,Z6869,Z1655,Z1655⟩,⟨Z2648,(R (R Z7596 u28 28) u64 64),Z2648,Z2648⟩,Z3864⟩,⟨⟨Z1025,Z5746,Z1025,Z1025⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z7228 u28 28),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2870,(R Z7738 u28 28),Z2870,Z2870⟩,(R Z4542 u124 124)⟩,⟨⟨Z1220,(R (R Z6240 u16 16) u80 80),Z1220,Z1220⟩,⟨(R u43 Z2214 43),(R (R Z7351 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3234 u64 64),(R (R (R Z4857 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R (R Z379 u6 6) u16 16),Z5257,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1521,(R Z6708 u64 64),Z1521,Z1521⟩,⟨(R u113 Z2507 113),Z7456,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3639⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5479 u62 62) u86 86) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7066 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2694 49),(R Z7629 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R Z4016 u72 72)⟩,⟨⟨Z1041,(R (R Z5777 u62 62) u126 126),Z1041,Z1041⟩,⟨Z2021,(R (R (R Z7297 u16 16) u28 28) u80 80),Z2021,Z2021⟩,⟨Z2888,Z7776,Z2888,Z2888⟩,(R (R Z4688 u62 62) u126 126)⟩,⟨⟨(R u26 Z1312 26),(R (R Z6280 u16 16) u80 80),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2238 107),(R (R Z7368 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3263,(R Z4900 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4999 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1393,Z6342,Z1393,Z1393⟩,⟨(R u107 Z2277 107),(R (R Z7395 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3390⟩,⟨⟨(R u107 Z547 107),(R (R Z5308 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1602,Z6784,Z1602,Z1602⟩,⟨(R u49 Z2532 49),Z7492,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3761⟩,⟨⟨(R Z959 u23 23),(R (R Z5678 u62 62) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1841,(R Z7169 u64 64),Z1841,Z1841⟩,⟨(R Z2810 u23 23),Z7668,(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z4236⟩,⟨⟨(R u87 Z1177 87),(R (R Z5855 u62 62) u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u102 Z2076 102),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7829 u64 64),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,(R Z4772 u72 72)⟩⟩,⟨⟨⟨Z163,(R (R Z5027 u62 62) u126 126),Z163,Z163⟩,⟨(R Z1464 u124 124),Z6474,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2325 109),Z7420,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3467⟩,⟨⟨Z599,Z5378,Z599,Z599⟩,⟨(R u87 Z1618 87),Z6823,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2603 113),Z7571,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3826⟩,⟨⟨Z1001,(R (R Z5723 u62 62) u126 126),Z1001,Z1001⟩,⟨Z1879,Z7189,Z1879,Z1879⟩,⟨Z2843,(R (R Z7696 u28 28) u64 64),Z2843,Z2843⟩,(R Z4356 u86 86)⟩,⟨⟨(R u87 Z1198 87),(R Z6028 u64 64),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2155,(R (R Z7339 u16 16) u80 80),Z2155,Z2155⟩,(R (R Z3078 u28 28) u64 64),(R (R (R Z4797 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R u87 Z343 87),Z5202,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1506,Z6580,Z1506,Z1506⟩,⟨(R Z2457 u16 16),Z7440,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3591⟩,⟨⟨(R u109 Z663 109),(R Z5409 u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1662,(R Z6883 u64 64),Z1662,Z1662⟩,⟨Z2666,Z7601,Z2666,Z2666⟩,Z3880⟩,⟨⟨Z1029,(R (R Z5752 u62 62) u126 126),Z1029,Z1029⟩,⟨(R u102 (R u70 Z1973 70) 102),Z7239,(R u102 (R u70 Z1973 70) 102),(R u102 (R u70 Z1973 70) 102)⟩,⟨Z2876,(R (R Z7753 u28 28) u64 64),Z2876,Z2876⟩,Z4576⟩,⟨⟨(R u87 Z1236 87),(R (R Z6248 u16 16) u80 80),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2224 43),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3238,(R (R Z4865 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z440 65),Z5263,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R Z6765 u16 16) u80 80),(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R (R Z1567 u86 86) u90 90) u126 126)⟩,⟨(R u113 Z2511 113),(R Z7467 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3680⟩,⟨⟨Z776,(R (R (R Z5501 u62 62) u86 86) u126 126),Z776,Z776⟩,⟨Z1755,Z7073,Z1755,Z1755⟩,⟨(R u113 Z2714 113),(R Z7643 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R (R Z4042 u62 62) u72 72) u126 126)⟩,⟨⟨(R u87 Z1083 87),(R (R Z5788 u62 62) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2043,(R (R Z7301 u16 16) u80 80),Z2043,Z2043⟩,⟨Z2893,Z7783,Z2893,Z2893⟩,(R Z4712 u124 124)⟩,⟨⟨(R u26 Z1316 26),(R (R (R Z6291 u16 16) u64 64) u80 80),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2242,(R (R Z7377 u16 16) u80 80),Z2242,Z2242⟩,Z3310,Z4921⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23818 ok23818)
