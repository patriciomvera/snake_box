import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s40905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 68727329366077) (lf 8707800048277673082928) (lf 57349)) (node (lf 1400995) (lf 1134996726899245086) (lf 1400995) (lf 1400995)) (node (lf 9445602264933595545776) (lf 7527136373262611120182) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1810525) (lf 1004407183125233724) (lf 1810525) (lf 1810525))) (node (node (lf 4899151881) (lf 3375385) (lf 4899151881) (lf 4899151881)) (node (lf 103915460059277) (lf 1135017068199903304) (lf 103915460059277) (lf 103915460059277)) (node (lf 128107132035269) (lf 927851480844189768) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 6789167505832317108232) (lf 1892455) (lf 1892455))) (node (node (lf 1225023082331226124) (lf 3211591) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 12416606357) (lf 8855256894083166552088) (lf 12416606357) (lf 12416606357)) (node (lf 12322920481182758551622) (lf 122606285062156) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 139104396091627) (lf 1153011674090078222) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 119307817394325) (lf 3252619) (lf 119307817394325) (lf 119307817394325)) (node (lf 12416639129) (lf 7822320294045380313118) (lf 12416639129) (lf 12416639129)) (node (lf 134704470204565) (lf 1004417077119418404) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347153) (lf 936852087324147772) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 1335431) (lf 9445872513900345000124) (lf 1153051258925187122) (lf 1335431)) (node (lf 1324114368157466630) (lf 11544060024) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 46734412128261) (lf 9298077847537477845046) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401323098192) (lf 1071979319612260414) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 9597722763) (lf 3326245) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 1135020368882270286) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7181279307) (lf 954875277631717452) (lf 7181279307) (lf 7181279307)) (node (lf 15503777959) (lf 1153022668803866632) (lf 15503777959) (lf 15503777959))) (node (node (lf 1243006692703223812) (lf 3375445) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16443220117) (lf 9298059816646293913624) (lf 16443220117) (lf 16443220117)) (node (lf 8781650092016033906830) (lf 1004392886386851854) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167116) (lf 8560036929110215540756) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1269899) (lf 3408255) (lf 1269899) (lf 1269899)) (node (lf 8389140541) (lf 1080950779504492574) (lf 8389140541) (lf 8389140541)) (node (lf 1827033) (lf 1062972118746890278) (lf 1827033) (lf 1827033)) (node (lf 16846332147) (lf 1044949473497514064) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 4630683653) (lf 141304157569216) (lf 8707908141265799938108) (lf 4630683653)) (node (lf 12416589991) (lf 100066497855542) (lf 12416589991) (lf 12416589991)) (node (lf 8412670172895966150788) (lf 7822320312737077985344) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 1071986468652433516) (lf 1925351) (lf 1925351))) (node (node (lf 11610988677) (lf 3162419) (lf 11610988677) (lf 11610988677)) (node (lf 16040583339) (lf 138546787385411) (lf 16040583339) (lf 16040583339)) (node (lf 59929625468997) (lf 1135020364117508174) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175145189) (lf 720654015100207116) (lf 16175145189) (lf 16175145189))) (node (node (lf 14295408773) (lf 3490145) (lf 14295408773) (lf 14295408773)) (node (lf 93696104730989123407855654) (lf 1080947481506611224) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510223437) (lf 1004396185324437524) (lf 6510223437) (lf 6510223437)) (node (lf 132507192058063) (lf 792724804620124198) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 990879889287708812) (lf 954852741401444376) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4362592311) (lf 918839888643194944) (lf 4362592311) (lf 4362592311)) (node (lf 5973385289) (lf 1044951123436044330) (lf 5973385289) (lf 5973385289)) (node (lf 13724936103172250566740) (lf 1153025969217847332) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 4764803079) (lf 3178765) (lf 8707908152260916215888) (lf 4764803079)) (node (lf 828759099600830600) (lf 1080969471201927232) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259986953) (lf 954868680561950784) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 1152999579059339272) (lf 7852630117) (lf 7852630117))) (node (node (lf 113810124955783) (lf 3178813) (lf 113810124955783) (lf 113810124955783)) (node (lf 16174686381) (lf 711652310450946072) (lf 16174686381) (lf 16174686381)) (node (lf 130306155323533) (lf 1004393985495842824) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943787) (lf 1153019370537369612) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159239) (lf 3309933) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 7600878300367170224158) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 696403) (lf 122608164274236) (lf 696403) (lf 696403)) (node (lf 13577312605488510992464) (lf 936845490254381104) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 8191075032088930599054) (lf 864777994168983582) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1441187619047702584) (lf 1135019267827138636) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 614427) (lf 1044957720908464176) (lf 614427) (lf 614427)) (node (lf 974951) (lf 8707718980185845383210) (lf 974951) (lf 974951))))) (node (node (node (node (lf 155655) (lf 14020088509751603462204) (lf 8781695110963702595632) (lf 155655)) (node (lf 160535408844834) (lf 105564659515427) (lf 160535408844834) (lf 160535408844834)) (node (lf 1597507) (lf 8855301946572114755638) (lf 1597507) (lf 1597507)) (node (lf 6241820749) (lf 1044957721713770556) (lf 6241820749) (lf 6241820749))) (node (node (lf 13490004103) (lf 3522841) (lf 13490004103) (lf 13490004103)) (node (lf 97318390243469) (lf 954875284275494988) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595131529) (lf 8855392028460266979400) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 6936768480020026228744) (lf 7047274535) (lf 7047274535))) (node (node (lf 1543675923) (lf 3408201) (lf 1543675923) (lf 1543675923)) (node (lf 16443220147) (lf 7527136356769936703512) (lf 16443220147) (lf 16443220147)) (node (lf 12322920480632667160590) (lf 1004396184787566604) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 139104127639725) (lf 1153022669206519822) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 119309428007049) (lf 3449251) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526425) (lf 9298059819944828796958) (lf 12953526425) (lf 12953526425)) (node (lf 9003002017000365523092) (lf 1099000915631702052) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132506789224625) (lf 140750106132540) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1597579) (lf 7986864191) (lf 1153029269094957112) (lf 1597579)) (node (lf 1368199) (lf 138550008840259) (lf 1368199) (lf 1368199)) (node (lf 117111747322053) (lf 954863183003811894) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 1099000917779185732) (lf 843877) (lf 843877))) (node (node (lf 10403045515) (lf 3309863) (lf 10403045515) (lf 10403045515)) (node (lf 11879669903) (lf 116561319559252) (lf 11879669903) (lf 11879669903)) (node (lf 13893214411) (lf 1080976068271931468) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642341) (lf 7674701293364533772296) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1243039678253408260) (lf 3359063) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1098981675520901268) (lf 8855355973274968883224) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 62127843434573) (lf 1004399483456716814) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298226494919463764140) (lf 1153024868632461332) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10805797005) (lf 3539327) (lf 10805797005) (lf 10805797005)) (node (lf 12953559213) (lf 9298239963929923944478) (lf 12953559213) (lf 12953559213)) (node (lf 1728711) (lf 1004399485335765034) (lf 1728711) (lf 1728711)) (node (lf 16846315699) (lf 140751448309840) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 11074084997) (lf 3227907) (lf 1153051259596275772) (lf 11074084997)) (node (lf 15637880999) (lf 900827140743299136) (lf 15637880999) (lf 15637880999)) (node (lf 4899528711) (lf 9298059838636526469184) (lf 4899528711) (lf 4899528711)) (node (lf 1990891) (lf 140753864745076) (lf 1990891) (lf 1990891))) (node (node (lf 918828891447050372) (lf 3408183) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040386703) (lf 131949449314371) (lf 16040386703) (lf 16040386703)) (node (lf 100344827885064449117683724) (lf 1080980466855444564) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1925227) (lf 738678309214519308) (lf 1925227) (lf 1925227))) (node (node (lf 2080563219) (lf 3195235) (lf 2080563219) (lf 2080563219)) (node (lf 105015777091763) (lf 864785697058848798) (lf 105015777091763) (lf 105015777091763)) (node (lf 7583965257) (lf 1004410478975811604) (lf 7583965257) (lf 7583965257)) (node (lf 1080995317913796814) (lf 792727003643379754) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 990895282853150860) (lf 1080971123154092056) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 516127) (lf 1080969475228827712) (lf 516127) (lf 516127)) (node (lf 8120967257) (lf 1071972721200316458) (lf 8120967257) (lf 8120967257)) (node (lf 139104664461525) (lf 1153055656032239652) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4765048839) (lf 3162383) (lf 1153051260938453072) (lf 4765048839)) (node (lf 1044936280432230536) (lf 1135014321366990912) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729259970569) (lf 1080969471202164800) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 792721504474628104) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739465) (lf 3375425) (lf 1006739465) (lf 1006739465)) (node (lf 12953460909) (lf 819749700382408728) (lf 12953460909) (lf 12953460909)) (node (lf 130306960629901) (lf 1004406080123928584) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 1153024868095590412) (lf 1941613) (lf 1941613))) (node (node (lf 31337759301653) (lf 3342703) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524816023607) (lf 819742001653530654) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728707) (lf 130856850292846) (lf 1728707) (lf 1728707)) (node (lf 132507192107241) (lf 140749300826160) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8191210140077751713934) (lf 900827138461597726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691421881) (lf 113261241368654) (lf 106115691421881) (lf 106115691421881)) (node (lf 1810635) (lf 140751649767472) (lf 1810635) (lf 1810635)) (node (lf 135805928259766) (lf 1153049059365027882) (lf 135805928259766) (lf 135805928259766))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139105067245805) (lf 1153052358302613552) (lf 77978150488493595035746308)) (node (lf 1417381) (lf 109964250415176) (lf 1417381) (lf 1417381)) (node (lf 1614019) (lf 7600959378354602573878) (lf 1614019) (lf 1614019)) (node (lf 16980353237) (lf 140750105501756) (lf 16980353237) (lf 16980353237))) (node (node (lf 13490135177) (lf 3473695) (lf 13490135177) (lf 13490135177)) (node (lf 130304007577741) (lf 1080976073842098252) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443769540) (lf 1135017065582428232) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6912794663) (lf 1153019370268934152) (lf 6912794663) (lf 6912794663))) (node (node (lf 10134659219) (lf 3293515) (lf 10134659219) (lf 10134659219)) (node (lf 12685090981) (lf 8855301930079440338968) (lf 12685090981) (lf 12685090981)) (node (lf 131405666967751) (lf 1004410478438940684) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057823917) (lf 1153029266276384782) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7969822186296669536392) (lf 3375485) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4094058539) (lf 918821193455861790) (lf 4094058539) (lf 4094058539)) (node (lf 729111) (lf 1004399485067329574) (lf 729111) (lf 729111)) (node (lf 8892402629997261095088) (lf 1062953976402378814) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 872488965) (lf 210014640652350) (lf 1153052358839484472) (lf 872488965)) (node (lf 12282290311) (lf 918841538581725238) (lf 12282290311) (lf 12282290311)) (node (lf 117111478853765) (lf 1080963973644025910) (lf 117111478853765) (lf 117111478853765)) (node (lf 942187) (lf 1071979320820219984) (lf 942187) (lf 942187))) (node (node (lf 13624500363) (lf 3244331) (lf 13624500363) (lf 13624500363)) (node (lf 16040468647) (lf 116561319755860) (lf 16040468647) (lf 16040468647)) (node (lf 13893197963) (lf 9298239989218691383372) (lf 13893197963) (lf 13893197963)) (node (lf 13282160193960349040712) (lf 1153029265873731592) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10268876933) (lf 3391835) (lf 10268876933) (lf 10268876933)) (node (lf 34638441930803) (lf 927825094175735832) (lf 34638441930803) (lf 34638441930803)) (node (lf 5436465225) (lf 1004410478573158414) (lf 5436465225) (lf 5436465225)) (node (lf 62129856929871) (lf 765702107344224292) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12684894357) (lf 107213927677976) (lf 12684894357) (lf 12684894357)) (node (lf 16980091053) (lf 918834391085056054) (lf 16980091053) (lf 16980091053)) (node (lf 2023647) (lf 950362886877184042) (lf 2023647) (lf 2023647)) (node (lf 66528306159701) (lf 140753461575790) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 1153049060707205182) (lf 13221601413)) (node (lf 15637815461) (lf 927847087293972544) (lf 15637815461) (lf 15637815461)) (node (lf 15503794375) (lf 8855355995265201438784) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 6789032397843495747592) (lf 1990819) (lf 1990819))) (node (node (lf 2080497671) (lf 3211577) (lf 2080497671) (lf 2080497671)) (node (lf 1071953479747289230) (lf 138551552344184) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 130306155323595) (lf 1135039055815114848) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960491) (lf 1071944681640542220) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268893331) (lf 3178857) (lf 10268893331) (lf 10268893331)) (node (lf 105015642841255) (lf 954857689606422558) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178595529) (lf 140752454844436) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946225) (lf 936842191719497770) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1288063580369010702) (lf 1135014318682636312) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 12953575583) (lf 954873083708735560) (lf 12953575583) (lf 12953575583)) (node (lf 8120901657) (lf 140751649718314) (lf 8120901657) (lf 8120901657)) (node (lf 1135041812513980628) (lf 1153029267886997542) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 13355786375) (lf 3522833) (lf 1153051262549065832) (lf 13355786375)) (node (lf 11611234443) (lf 954873085252239432) (lf 11611234443) (lf 11611234443)) (node (lf 99135164195684672269221896) (lf 9298239982621621616704) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 1062937482117349384) (lf 15638241477) (lf 15638241477))) (node (node (lf 5435940873) (lf 3522881) (lf 5435940873) (lf 5435940873)) (node (lf 1466419) (lf 94568201322520) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 1004417075240370184) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722662989) (lf 1153049057351761932) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10330573011789929414664) (lf 3506545) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1405189058732695606) (lf 7600923336363444011038) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 64327672045589) (lf 950352990869733412) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303419363561) (lf 1044932980823097394) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12953329817) (lf 89620801650718) (lf 12953329817) (lf 12953329817)) (node (lf 106115557171377) (lf 116559776251988) (lf 106115557171377) (lf 106115557171377)) (node (lf 1826971) (lf 1004406083345154104) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466164280) (lf 1153022671488221232) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 1335429) (lf 141304224653501) (lf 1153024870645727282) (lf 1335429)) (node (lf 15369347237) (lf 11544060000) (lf 15369347237) (lf 15369347237)) (node (lf 46734412161093) (lf 7822338321638029361206) (lf 46734412161093) (lf 46734412161093)) (node (lf 2072797) (lf 950373883335802942) (lf 2072797) (lf 2072797))) (node (node (lf 2885787659) (lf 3195173) (lf 2885787659) (lf 2885787659)) (node (lf 6936768500368374268044) (lf 1135019269370642508) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262142083443769480) (lf 7822347340931912024140) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 7674674271766769500168) (lf 15638257831) (lf 15638257831))) (node (node (lf 7748434236364146507923) (lf 3359055) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443187365) (lf 7822320290746845429784) (lf 16443187365) (lf 16443187365)) (node (lf 8781650092566125297862) (lf 1099000914021089292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590605) (lf 855771900063236116) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 253979) (lf 3506557) (lf 253979) (lf 253979)) (node (lf 1414164371881738266) (lf 954849988864278558) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 581655) (lf 1004410480183771174) (lf 581655) (lf 581655)) (node (lf 1990771) (lf 1044942876427747396) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1409392645) (lf 141304157569216) (lf 8707746011679214305340) (lf 1409392645)) (node (lf 11879637157) (lf 100062001127478) (lf 11879637157) (lf 11879637157)) (node (lf 8412670172896167502018) (lf 9298239977124063477814) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 1062977070374420584) (lf 1925349) (lf 1925349))) (node (node (lf 5167489029) (lf 3211569) (lf 5167489029) (lf 5167489029)) (node (lf 12819194023) (lf 10939727968) (lf 12819194023) (lf 12819194023)) (node (lf 42336231399437) (lf 1080977167783559246) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404873) (lf 9002947931467330224136) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14295441557) (lf 3375457) (lf 14295441557) (lf 14295441557)) (node (lf 65424767508519) (lf 9298113859841822457880) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750395977) (lf 1071979316391034894) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449927759) (lf 855774099891798052) (lf 7449927759) (lf 7449927759))) (node (node (lf 12684796045) (lf 878307490654584856) (lf 12684796045) (lf 12684796045)) (node (lf 4362592311) (lf 1080963977670688822) (lf 4362592311) (lf 4362592311)) (node (lf 2023575) (lf 950367284923760682) (lf 2023575) (lf 2023575)) (node (lf 68727329300565) (lf 1153018272636338212) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 9003056050843736145988) (lf 7231862348606289805445)) (node (lf 12416589961) (lf 105564055797824) (lf 12416589961) (lf 12416589961)) (node (lf 15503777927) (lf 927847082797678656) (lf 15503777927) (lf 15503777927)) (node (lf 7315726437) (lf 720654014831771656) (lf 7315726437) (lf 7315726437))) (node (node (lf 10671480971) (lf 3359035) (lf 10671480971) (lf 10671480971)) (node (lf 7583834161) (lf 7379409281792660979736) (lf 7583834161) (lf 7583834161)) (node (lf 130306155323589) (lf 1004379691844468744) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 1153014972490792972) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671546515) (lf 3342697) (lf 10671546515) (lf 10671546515)) (node (lf 7010591510958326464662) (lf 1135001674701570078) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 131955422773452) (lf 122606956314666) (lf 131955422773452) (lf 131955422773452)) (node (lf 62129722695761) (lf 828759099197292592) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88521357582479) (lf 107213927727134) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356260921) (lf 954875282731991116) (lf 35738356260921) (lf 35738356260921)) (node (lf 119311240331416) (lf 1004407182319927344) (lf 119311240331416) (lf 119311240331416)) (node (lf 8121147495) (lf 1153019372550635562) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 7305658333200028598407) (lf 3227925) (lf 1153055660864077932) (lf 7305658333200028598407)) (node (lf 97318390292621) (lf 109964249792584) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147973) (lf 918844281589432392) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 7674584199774221926408) (lf 15906676901) (lf 15906676901))) (node (node (lf 5436219405) (lf 3227973) (lf 5436219405) (lf 5436219405)) (node (lf 16308920467) (lf 7084369463003828371480) (lf 16308920467) (lf 16308920467)) (node (lf 61028331806735) (lf 1099000913752653832) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429734148749317144652) (lf 792721504877281294) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10330573028832560971784) (lf 3178869) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1515703) (lf 864777997927317534) (lf 1515703) (lf 1515703)) (node (lf 102762974726248130400632852) (lf 1004406082002976804) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507191877809) (lf 882806692772347960) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 352291) (lf 1080950779504255006) (lf 352291) (lf 352291)) (node (lf 106115288670369) (lf 138550008840288) (lf 106115288670369) (lf 106115288670369)) (node (lf 2056395) (lf 1071979319209607224) (lf 2056395) (lf 2056395)) (node (lf 16980599027) (lf 1153025970023153712) (lf 16980599027) (lf 16980599027)))))) (node (node (node (node (node (lf 90117) (lf 1711436585663037532) (lf 8781587024572645507120) (lf 90117)) (node (lf 1466531) (lf 1135014319085289502) (lf 1466531) (lf 1466531)) (node (lf 9445602264933595545760) (lf 7600923349557583544374) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6510321749) (lf 1004410481660166204) (lf 6510321749) (lf 6510321749))) (node (node (lf 9740205143286557491204) (lf 3408153) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304812884139) (lf 1135017070347386952) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912455598217) (lf 927851482454802504) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 7674611221371986198536) (lf 7449944167) (lf 7449944167))) (node (node (lf 1225023082331226120) (lf 3293511) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 16443187379) (lf 819738703118647320) (lf 16443187379) (lf 16443187379)) (node (lf 12322785372643846045710) (lf 1004392886252634124) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 132507057873101) (lf 7674638246268285353998) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 101715094446217) (lf 3375481) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581241) (lf 900806793335734302) (lf 1581241) (lf 1581241)) (node (lf 9003002018649834406084) (lf 1044957720103157796) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419347121) (lf 1044938478381236284) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1597575) (lf 9445872513899808129212) (lf 8707709980683172020280) (lf 1597575)) (node (lf 10847144912192639614982) (lf 11543707715) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681079912863791333380) (lf 927841585239539766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556802136) (lf 140752455188542) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 10403029131) (lf 3162407) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488437388) (lf 116554675683363) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5167996939) (lf 8855392030659290234956) (lf 5167996939) (lf 5167996939)) (node (lf 9076870068535266164902) (lf 7674692286165279014920) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10182981044251920580612) (lf 3391829) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16443023509) (lf 7600977376260437671960) (lf 16443023509) (lf 16443023509)) (node (lf 1712209) (lf 1004393985898496014) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167084) (lf 1153014973027663892) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10671579283) (lf 3441023) (lf 10671579283) (lf 10671579283)) (node (lf 173731159212093) (lf 86869472444446) (lf 173731159212093) (lf 173731159212093)) (node (lf 1777863) (lf 1071979318001647654) (lf 1777863) (lf 1777863)) (node (lf 16443662515) (lf 1062963872007028816) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630814725) (lf 3162371) (lf 1153049060572987452) (lf 4630814725)) (node (lf 11879637129) (lf 107214598504502) (lf 11879637129) (lf 11879637129)) (node (lf 1630279) (lf 900825485033406528) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 1099008066416705644) (lf 1990887) (lf 1990887))) (node (node (lf 13758472325) (lf 3195187) (lf 13758472325) (lf 13758472325)) (node (lf 16040419471) (lf 138551552344160) (lf 16040419471) (lf 16040419471)) (node (lf 51132458639373) (lf 1080980466318442580) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638241481) (lf 6493893502061884063756) (lf 15638241481) (lf 15638241481))) (node (node (lf 1237015) (lf 3514795) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 9298239960631389061144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7583965261) (lf 792714903848091668) (lf 7583965261) (lf 7583965261)) (node (lf 16175194343) (lf 846768000148668454) (lf 16175194343) (lf 16175194343))) (node (node (lf 990895282853200020) (lf 89620398997528) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4362592287) (lf 927847087897952320) (lf 4362592287) (lf 4362592287)) (node (lf 8120901717) (lf 1044957720505810986) (lf 8120901717) (lf 8120901717)) (node (lf 139104664576213) (lf 1153029267752779812) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2617368583) (lf 3244301) (lf 8781695128555888640080) (lf 2617368583)) (node (lf 1044936280432230564) (lf 1080971125838446656) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729796874309) (lf 8855392024062220468288) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 7674512142180183867400) (lf 7315693637) (lf 7315693637))) (node (node (lf 13892706439) (lf 3195197) (lf 13892706439) (lf 13892706439)) (node (lf 1581233) (lf 8855148807692109463576) (lf 1581233) (lf 1581233)) (node (lf 130306960629957) (lf 950352988990685192) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846250155) (lf 1153022669072302092) (lf 16846250155) (lf 16846250155))) (node (node (lf 6715326495144419672198) (lf 3342701) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 7822239229252087496734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942163) (lf 122608298491966) (lf 942163) (lf 942163)) (node (lf 13577312605488510795824) (lf 1044931881311469616) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 8191210140627843104918) (lf 864780749256523806) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1441187619047702576) (lf 954876382243618894) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1558296054108602394) (lf 1062972119417978928) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 974903) (lf 1153025969620500522) (lf 974903) (lf 974903))))) (node (node (node (node (lf 548871) (lf 141304224768245) (lf 1153049059767681072) (lf 548871)) (node (lf 1315106069256880132) (lf 105564660326464) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 565315) (lf 864791192066850870) (lf 565315) (lf 565315)) (node (lf 8389369941) (lf 1062965523153518652) (lf 8389369941) (lf 8389369941))) (node (node (lf 10268778629) (lf 3359007) (lf 10268778629) (lf 10268778629)) (node (lf 130304007577765) (lf 112161125564492) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668971721) (lf 954873080219074632) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927751) (lf 7674638242969750470664) (lf 7449927751) (lf 7449927751))) (node (node (lf 1812111379) (lf 3424585) (lf 1812111379) (lf 1812111379)) (node (lf 12013838485) (lf 7600923333064909127704) (lf 12013838485) (lf 12013838485)) (node (lf 114912858300615) (lf 1004399483322499084) (lf 114912858300615) (lf 114912858300615)) (node (lf 130307900154029) (lf 8707709957593427836942) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 6789122479188201341064) (lf 3506553) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228358195) (lf 7822338308443889827870) (lf 4228358195) (lf 4228358195)) (node (lf 729171) (lf 140752454975524) (lf 729171) (lf 729171)) (node (lf 141303419117745) (lf 882809991307231294) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 1597587) (lf 25636552814) (lf 1153035866164822072) (lf 1597587)) (node (lf 1892519) (lf 864791194952532022) (lf 1892519) (lf 1892519)) (node (lf 125907840344261) (lf 8855392018564662329398) (lf 125907840344261) (lf 125907840344261)) (node (lf 876645) (lf 140751649931332) (lf 876645) (lf 876645))) (node (node (lf 11476787339) (lf 3326247) (lf 11476787339) (lf 11476787339)) (node (lf 16040468651) (lf 1080980469741125716) (lf 16040468651) (lf 16040468651)) (node (lf 15772262603) (lf 112158239883340) (lf 15772262603) (lf 15772262603)) (node (lf 62129454227529) (lf 1153025967338799112) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10268876947) (lf 3424599) (lf 10268876947) (lf 10268876947)) (node (lf 1098981675118133396) (lf 918817894920978456) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 5436465229) (lf 1004403881503293454) (lf 5436465229) (lf 5436465229)) (node (lf 9298240007367613317292) (lf 1153025968144105492) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10403094669) (lf 138551552344099) (lf 10403094669) (lf 10403094669)) (node (lf 139101174472877) (lf 1134993975838441502) (lf 139101174472877) (lf 139101174472877)) (node (lf 2023635) (lf 950357389318963242) (lf 2023635) (lf 2023635)) (node (lf 9224480056519836713138) (lf 140753058922600) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 1153052359107919932) (lf 13221568645)) (node (lf 15637733513) (lf 918839882200645667) (lf 15637733513) (lf 15637733513)) (node (lf 6912860231) (lf 7600977398250670227520) (lf 6912860231) (lf 6912860231)) (node (lf 1925315) (lf 5239505895649074839560) (lf 1925315) (lf 1925315))) (node (node (lf 1171471) (lf 3424567) (lf 1171471) (lf 1171471)) (node (lf 16040583311) (lf 131954482544752) (lf 16040583311) (lf 16040583311)) (node (lf 100344827939109294114947084) (lf 9298239993616737894484) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 747685508469276684) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080563207) (lf 3228003) (lf 2080563207) (lf 2080563207)) (node (lf 101717107957927) (lf 900814494077878302) (lf 101717107957927) (lf 101717107957927)) (node (lf 7584096337) (lf 1004417076045676564) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 801734202898137130) (lf 1974385) (lf 1974385))) (node (node (lf 1302559) (lf 89620399194136) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 105564659974208) (lf 4228309023) (lf 4228309023)) (node (lf 6510288921) (lf 1071979318270083114) (lf 6510288921) (lf 6510288921)) (node (lf 16980549861) (lf 1153018272770555942) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 9597689991) (lf 3293455) (lf 1153052360450097232) (lf 9597689991)) (node (lf 1044936280432214152) (lf 918844286085726280) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57730333810761) (lf 105561170116672) (lf 57730333810761) (lf 57730333810761)) (node (lf 6778560549) (lf 846764700003172360) (lf 6778560549) (lf 6778560549))) (node (node (lf 3288457229) (lf 3408193) (lf 3288457229) (lf 3288457229)) (node (lf 16174686381) (lf 864785696656195608) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898132676) (lf 1004407179635572744) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930667) (lf 1153025967607234572) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 31337759301641) (lf 3375473) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524279136281) (lf 9297978755151535980574) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990867) (lf 17181179987) (lf 1990867) (lf 1990867)) (node (lf 141303419363565) (lf 846774597218435122) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10805829785) (lf 918841536971112478) (lf 10805829785) (lf 10805829785)) (node (lf 141300197744825) (lf 1135020367338766414) (lf 141300197744825) (lf 141300197744825)) (node (lf 2056413) (lf 140752455073840) (lf 2056413) (lf 2056413)) (node (lf 66528440393785) (lf 1153052357899960362) (lf 66528440393785) (lf 66528440393785))))) (node (node (node (node (lf 1106053) (lf 139105067245757) (lf 1153055656837546032) (lf 1106053)) (node (lf 1351813) (lf 113262785298510) (lf 1351813) (lf 1351813)) (node (lf 1630403) (lf 900819987475267638) (lf 1630403) (lf 1630403)) (node (lf 1810645) (lf 140751649865788) (lf 1810645) (lf 1810645))) (node (node (lf 900803497552822404) (lf 3490079) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915460010125) (lf 112161125761100) (lf 103915460010125) (lf 103915460010125)) (node (lf 7969930299079227113608) (lf 1080973869785677896) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 6936804508817045258248) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013707411) (lf 3375437) (lf 12013707411) (lf 12013707411)) (node (lf 12685090965) (lf 864774699392434200) (lf 12685090965) (lf 12685090965)) (node (lf 114912858267791) (lf 1004417075508805644) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091597) (lf 1153035863346249742) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7969822190145161576584) (lf 3391869) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094058523) (lf 9298077834343338311710) (lf 4094058523) (lf 4094058523)) (node (lf 680007) (lf 1004403883113906214) (lf 680007) (lf 680007)) (node (lf 9445818464107209818288) (lf 1071961175657136190) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1409359877) (lf 210014640652350) (lf 1153055657374416952) (lf 1409359877)) (node (lf 15503646887) (lf 927848737836482614) (lf 15503646887) (lf 15503646887)) (node (lf 125907571875973) (lf 100063611977782) (lf 125907571875973) (lf 125907571875973)) (node (lf 876611) (lf 140751447679056) (lf 876611) (lf 876611))) (node (node (lf 7453250302387237781643) (lf 3309867) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819243151) (lf 1135023667417153620) (lf 12819243151) (lf 12819243151)) (node (lf 8634004080183119200394) (lf 1135019264605880396) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282196222757368004680) (lf 8560226073697495678984) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1253525) (lf 3440987) (lf 1253525) (lf 1253525)) (node (lf 31339772796967) (lf 954846690329395224) (lf 31339772796967) (lf 31339772796967)) (node (lf 62128917192783) (lf 1004417075643023374) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211047) (lf 792723705108496420) (lf 7584211047) (lf 7584211047))) (node (node (lf 14832378005) (lf 819744752580083736) (lf 14832378005) (lf 14832378005)) (node (lf 2072765) (lf 927841590339813430) (lf 2072765) (lf 2072765)) (node (lf 1826967) (lf 1004406082405629994) (lf 1826967) (lf 1826967)) (node (lf 68727329415253) (lf 140753864228980) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 11074183301) (lf 3326211) (lf 1153051259730493502) (lf 11074183301)) (node (lf 12416491657) (lf 927848738507571264) (lf 12416491657) (lf 12416491657)) (node (lf 13490512007) (lf 918839885153534016) (lf 13490512007) (lf 13490512007)) (node (lf 1597603) (lf 6936606350433440595976) (lf 1597603) (lf 1597603))) (node (node (lf 5301723143) (lf 3227961) (lf 5301723143) (lf 5301723143)) (node (lf 1071961176731369614) (lf 774706007527112728) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 114912724082829) (lf 138546787582048) (lf 114912724082829) (lf 114912724082829)) (node (lf 7181262891) (lf 140748226920460) (lf 7181262891) (lf 7181262891))) (node (node (lf 10671562903) (lf 3211625) (lf 10671562903) (lf 10671562903)) (node (lf 105015642841239) (lf 94568603975710) (lf 105015642841239) (lf 105015642841239)) (node (lf 132505178579145) (lf 122606553661476) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913489) (lf 1044928582776586282) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1288063580368977934) (lf 94568603475998) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12819292319) (lf 109962706288712) (lf 12819292319) (lf 12819292319)) (node (lf 14564368585) (lf 140752455024682) (lf 14564368585) (lf 14564368585)) (node (lf 2023543) (lf 1153035864956862502) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10134610055) (lf 3391763) (lf 1153052362060709992) (lf 10134610055)) (node (lf 15772000427) (lf 109957605818403) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527527676485877768) (lf 1135012667536113728) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 1071944681372106760) (lf 15638241445) (lf 15638241445))) (node (node (lf 5436219407) (lf 3547567) (lf 5436219407) (lf 5436219407)) (node (lf 11289920813158002606098) (lf 1080958478770372632) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8707854107422429315212) (lf 1044957718224109576) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930637) (lf 1153051256375050252) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10330573028832560988180) (lf 3359091) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1405189058262908952) (lf 7822284265248361283614) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 64327135043605) (lf 1004396186398179364) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 140749435043890) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 105563922088088) (lf 107212987695134) (lf 105563922088088) (lf 105563922088088)) (node (lf 141300197728441) (lf 1135023665873649748) (lf 141300197728441) (lf 141300197728441)) (node (lf 1728715) (lf 1004407182856798264) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466033208) (lf 7674692308155511570480) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 1597573) (lf 139104664527037) (lf 8707718984583891894322) (lf 1597573)) (node (lf 1368103) (lf 13087637600) (lf 1368103) (lf 1368103)) (node (lf 42336097181701) (lf 918834385984782390) (lf 42336097181701) (lf 42336097181701)) (node (lf 1827023) (lf 1004417078864248894) (lf 1827023) (lf 1827023))) (node (node (lf 2885804043) (lf 3227941) (lf 2885804043) (lf 2885804043)) (node (lf 8707709976289488486564) (lf 954876383787122766) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262142083443753096) (lf 927853679867445324) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577847527) (lf 8707691939896383438856) (lf 16577847527) (lf 16577847527))) (node (node (lf 1220629) (lf 3408207) (lf 1220629) (lf 1220629)) (node (lf 16443187349) (lf 900803494800850968) (lf 16443187349) (lf 16443187349)) (node (lf 8191291231262545068174) (lf 140751649472524) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127590573) (lf 140748226986004) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 221195) (lf 3539325) (lf 221195) (lf 221195)) (node (lf 1414164371881672730) (lf 8855392005370522796062) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 974871) (lf 950373881725190182) (lf 974871) (lf 974871)) (node (lf 7852679219) (lf 1062957274937262148) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2483134469) (lf 17249042624) (lf 1153029269363392572) (lf 2483134469)) (node (lf 12416508069) (lf 107214598307894) (lf 12416508069) (lf 12416508069)) (node (lf 7822338331541218279556) (lf 1135007169977974838) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 1071984269629177960) (lf 1990885) (lf 1990885))) (node (node (lf 1207006482449645572) (lf 3244337) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11476983951) (lf 13087211616) (lf 11476983951) (lf 11476983951)) (node (lf 59928820162629) (lf 113257751511118) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145191) (lf 1153035862943596552) (lf 16175145191) (lf 16175145191))) (node (node (lf 1220741) (lf 3408225) (lf 1220741) (lf 1220741)) (node (lf 34638307680295) (lf 1080947480969609240) (lf 34638307680295) (lf 34638307680295)) (node (lf 62127843418185) (lf 140751649488910) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503521126143666995278) (lf 936838893184614436) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14832279693) (lf 918823944382414872) (lf 14832279693) (lf 14832279693)) (node (lf 4362592287) (lf 100067101835318) (lf 4362592287) (lf 4362592287)) (node (lf 9076798002143725928598) (lf 1004410480452206634) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13724936103172250681444) (lf 1153022670682914852) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 1105927) (lf 3178761) (lf 1153049061109858372) (lf 1105927)) (node (lf 15637881009) (lf 107215269396544) (lf 15637881009) (lf 15637881009)) (node (lf 8486430125394151096454) (lf 8855365002464456196160) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852597349) (lf 6493893499862860808200) (lf 7852597349) (lf 7852597349))) (node (node (lf 113810124955787) (lf 3391803) (lf 113810124955787) (lf 113810124955787)) (node (lf 167133284139057) (lf 7526983234382605828120) (lf 167133284139057) (lf 167133284139057)) (node (lf 114912724033677) (lf 1004380791356112904) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 6936768482219049484300) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282159251) (lf 3178861) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 7084369466302363254814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 131955422773448) (lf 122607358967856) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129722695729) (lf 846773497706807344) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 105014166282391) (lf 819744752982736926) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356260913) (lf 112161729544268) (lf 35738356260913) (lf 35738356260913)) (node (lf 761931) (lf 950367285326413872) (lf 761931) (lf 761931)) (node (lf 8121147447) (lf 1153022671085568042) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1122313) (lf 3277077) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 1080973874818842696) (lf 130304007577771) (lf 130304007577771)) (node (lf 110514274869385) (lf 8855355999663247949896) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 1153011673687425032) (lf 16443547845) (lf 16443547845))) (node (node (lf 5436219401) (lf 3260741) (lf 5436219401) (lf 5436219401)) (node (lf 1089971177395601554) (lf 7527091320773662916632) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 61028197556295) (lf 140751649439752) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788193594314408012) (lf 846764700405825550) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 88520954929301) (lf 3195253) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416639129) (lf 9298023791147809767454) (lf 12416639129) (lf 12416639129)) (node (lf 102762974708232082422267924) (lf 1004407181514620964) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419347177) (lf 936849888300892216) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 417827) (lf 1080971123556745246) (lf 417827) (lf 417827)) (node (lf 141300197695665) (lf 131952939040880) (lf 141300197695665) (lf 141300197695665)) (node (lf 1663131) (lf 140749837066296) (lf 1663131) (lf 1663131)) (node (lf 16980599019) (lf 7674728336952530599984) (lf 16980599019) (lf 16980599019)))))) (node (node (node (node (node (lf 155653) (lf 1711436585662906428) (lf 1153035865627951152) (lf 155653)) (node (lf 1351717) (lf 100067102187574) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595480224) (lf 7822284278442500816950) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6510321741) (lf 950373883201585212) (lf 6510321741) (lf 6510321741))) (node (node (lf 10268778631) (lf 3424537) (lf 10268778631) (lf 10268778631)) (node (lf 130303739125901) (lf 927853686511222860) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906181) (lf 9298086864632337252424) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986815079) (lf 1153014972222357512) (lf 7986815079) (lf 7986815079))) (node (node (lf 1225023082331209736) (lf 3342663) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 12685041829) (lf 9297978751853001097240) (lf 12685041829) (lf 12685041829)) (node (lf 12322920481182758551566) (lf 1004393985764278284) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132507057873069) (lf 1153018271159943182) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 101715631349897) (lf 3408249) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526425) (lf 8855337962174994251806) (lf 12953526425) (lf 12953526425)) (node (lf 8117540287063797563540) (lf 1062972118612672548) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057660081) (lf 1062952876890751036) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1204363) (lf 9335178535360133824700) (lf 1153024871048380472) (lf 1204363)) (node (lf 10847144912192639614982) (lf 13087637624) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115941660810297348) (lf 8855364996966898057270) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 193520556802128) (lf 950373883738456132) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 11476770955) (lf 3211559) (lf 11476770955) (lf 11476770955)) (node (lf 11879669927) (lf 116559172075604) (lf 11879669927) (lf 11879669927)) (node (lf 7181295691) (lf 954875279242330188) (lf 7181295691) (lf 7181295691)) (node (lf 1908841) (lf 8707709954294892953608) (lf 1908841) (lf 1908841))) (node (node (lf 1243039678253408274) (lf 3473749) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 846777896962130068) (lf 7822338305145354944536) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 44535523156041) (lf 950352989393338382) (lf 44535523156041) (lf 44535523156041)) (node (lf 8855504637150434525356) (lf 1153018271562596372) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671579275) (lf 3473791) (lf 10671579275) (lf 10671579275)) (node (lf 12953559213) (lf 1134993975838244894) (lf 12953559213) (lf 12953559213)) (node (lf 2023641) (lf 140752454991910) (lf 2023641) (lf 2023641)) (node (lf 16846348531) (lf 1071971071261786192) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 8781713131959281877052) (lf 9463472261)) (node (lf 15637815463) (lf 1135014320695902262) (lf 15637815463) (lf 15637815463)) (node (lf 5302198343) (lf 8855337980866691924032) (lf 5302198343) (lf 5302198343)) (node (lf 1892547) (lf 140753327874156) (lf 1892547) (lf 1892547))) (node (node (lf 112711552835717) (lf 3227955) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819161231) (lf 131949449314339) (lf 12819161231) (lf 12819161231)) (node (lf 59928551661581) (lf 116556286394452) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145161) (lf 7674485122781442850828) (lf 16175145161) (lf 16175145161))) (node (node (lf 2080579607) (lf 3539297) (lf 2080579607) (lf 2080579607)) (node (lf 93696104703966975552176150) (lf 1134990677303558168) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 62128917192777) (lf 1004399483859370004) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194319) (lf 936839992696242214) (lf 16175194319) (lf 16175194319))) (node (node (lf 990895282853200012) (lf 107212585041944) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4228309023) (lf 954868685662224448) (lf 4228309023) (lf 4228309023)) (node (lf 5973385241) (lf 1062965521945559082) (lf 5973385241) (lf 5973385241)) (node (lf 16980549875) (lf 1153035864822644772) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 4764852231) (lf 3293453) (lf 1153049061915164752) (lf 4764852231)) (node (lf 1044931881714614408) (lf 105564055994432) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535120437257) (lf 954868682172563520) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 738678308946083848) (lf 7315693605) (lf 7315693605))) (node (node (lf 13892837519) (lf 3244349) (lf 13892837519) (lf 13892837519)) (node (lf 1974449) (lf 711652312061558808) (lf 1974449) (lf 1974449)) (node (lf 121509793800333) (lf 1004396184519131144) (lf 121509793800333) (lf 121509793800333)) (node (lf 15772246187) (lf 7674692288364302270476) (lf 15772246187) (lf 15772246187))) (node (node (lf 1253401) (lf 3162479) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 819742000042917918) (lf 1515577) (lf 1515577)) (node (lf 679955) (lf 116012436684880) (lf 679955) (lf 679955)) (node (lf 13577312605488242360368) (lf 1062946279820984368) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 8191210140627843104910) (lf 864777994370547742) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1441187619047669808) (lf 113261241172046) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827037) (lf 1071979318672736304) (lf 1827037) (lf 1827037)) (node (lf 16577880247) (lf 1153029268155433002) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 155659) (lf 141304224768237) (lf 8781713125362212110384) (lf 155659)) (node (lf 1315106069256880132) (lf 105564659540032) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 581699) (lf 9298023804341949300790) (lf 581699) (lf 581699)) (node (lf 8389369933) (lf 1062972120223285308) (lf 8389369933) (lf 8389369933))) (node (node (lf 110511187370117) (lf 3408159) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915728511117) (lf 112163273048140) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311039013001) (lf 1080973869248675912) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927719) (lf 1153018270757289992) (lf 7449927719) (lf 7449927719))) (node (node (lf 3422724115) (lf 3457353) (lf 3422724115) (lf 3422724115)) (node (lf 16443138213) (lf 7822284261949826400280) (lf 16443138213) (lf 16443138213)) (node (lf 131405666967755) (lf 950363984375562252) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091621) (lf 1153024868229808142) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7969714099905612644488) (lf 3187075) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228358187) (lf 918821191845249054) (lf 4228358187) (lf 4228358187)) (node (lf 729159) (lf 950352991003951142) (lf 729159) (lf 729159)) (node (lf 9445818464107210014928) (lf 936853186835775550) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 7158066364012550996100) (lf 25636552766) (lf 1153049060304551992) (lf 7158066364012550996100)) (node (lf 12282290311) (lf 878307492667850806) (lf 12282290311) (lf 12282290311)) (node (lf 112713432342661) (lf 954863184614424630) (lf 112713432342661) (lf 112713432342661)) (node (lf 876647) (lf 1062972121565462608) (lf 876647) (lf 876647))) (node (node (lf 13624270987) (lf 3162411) (lf 13624270987) (lf 13624270987)) (node (lf 12819243175) (lf 1080980471888609364) (lf 12819243175) (lf 12819243175)) (node (lf 13758980235) (lf 1135019264605683788) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642313) (lf 7674728314962298044424) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1220755) (lf 3490135) (lf 1220755) (lf 1220755)) (node (lf 1098981675520786580) (lf 9298077831044803428376) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 53331750412361) (lf 1004406080526581774) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 1153029266679037972) (lf 1957999) (lf 1957999))) (node (node (lf 12684845197) (lf 878288798956634136) (lf 12684845197) (lf 12684845197)) (node (lf 16980123837) (lf 864791195556511798) (lf 16980123837) (lf 16980123837)) (node (lf 1728663) (lf 950360687853895722) (lf 1728663) (lf 1728663)) (node (lf 2007157) (lf 1071986464424575084) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10000375941) (lf 3260675) (lf 1153055657642852412) (lf 10000375941)) (node (lf 12416589989) (lf 918839888039215168) (lf 12416589989) (lf 12416589989)) (node (lf 98531217785703672605851654) (lf 7822338327135587500096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925283) (lf 720652915320127496) (lf 1925283) (lf 1925283))) (node (node (lf 2080497675) (lf 3506487) (lf 2080497675) (lf 2080497675)) (node (lf 855780697633505422) (lf 1135039058432458864) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100344827939109294114897932) (lf 1135023662652391508) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742795) (lf 792721504743063564) (lf 7315742795) (lf 7315742795))) (node (node (lf 3691241495) (lf 3309923) (lf 3691241495) (lf 3691241495)) (node (lf 101717107957911) (lf 918828892587393054) (lf 101717107957911) (lf 101717107957911)) (node (lf 114912858317001) (lf 1044957719029415956) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946281) (lf 846770199171924010) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1288046537603203086) (lf 107212585238552) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 12953575607) (lf 1135012670757371968) (lf 12953575607) (lf 12953575607)) (node (lf 8120901705) (lf 1098994318964588586) (lf 8120901705) (lf 8120901705)) (node (lf 16980549845) (lf 8707709970787567370278) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 10134560903) (lf 3375377) (lf 1153055658985029712) (lf 10134560903)) (node (lf 1400875) (lf 918844288233209928) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 1135012667535917120) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 882793497022201864) (lf 15906709733) (lf 15906709733))) (node (node (lf 5435940877) (lf 3440961) (lf 5435940877) (lf 5435940877)) (node (lf 132504104607917) (lf 900814493675225112) (lf 132504104607917) (lf 132504104607917)) (node (lf 8117504253868195217548) (lf 936823494854443016) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722712141) (lf 1153029266142167052) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 31337759285257) (lf 3457393) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023577) (lf 7379562407478526738462) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728659) (lf 17181696160) (lf 1728659) (lf 1728659)) (node (lf 132507192107217) (lf 855781796473192498) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12953329823) (lf 927848736225869854) (lf 12953329823) (lf 12953329823)) (node (lf 141300197744817) (lf 116559776055380) (lf 141300197744817) (lf 141300197744817)) (node (lf 1810587) (lf 1004410480989077554) (lf 1810587) (lf 1810587)) (node (lf 66528306077753) (lf 1153055656434892842) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 1138821) (lf 141304224719085) (lf 1153022671622438962) (lf 1138821)) (node (lf 1876133) (lf 116559776604244) (lf 1876133) (lf 1876133)) (node (lf 1663171) (lf 8855337975369133785142) (lf 1663171) (lf 1663171)) (node (lf 16980353229) (lf 140752455172156) (lf 16980353229) (lf 16980353229))) (node (node (lf 1138699) (lf 3522847) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 112163273244748) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560226109437932765320) (lf 9298239987019668127816) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 7010591485112017682440) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013723795) (lf 3391821) (lf 12013723795) (lf 12013723795)) (node (lf 16443220153) (lf 9298023787849274884120) (lf 16443220153) (lf 16443220153)) (node (lf 131405666967695) (lf 1044957718492545036) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091565) (lf 1153049057485979662) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7969822190145161560200) (lf 3416479) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4093992987) (lf 8855364983772758523934) (lf 4093992987) (lf 4093992987)) (node (lf 679959) (lf 1004406082137194534) (lf 679959) (lf 679959)) (node (lf 9445818464106941382832) (lf 140750240350270) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 2483101701) (lf 141304224686273) (lf 8707718990081450033212) (lf 2483101701)) (node (lf 15503515783) (lf 954870335600754742) (lf 15503515783) (lf 15503515783)) (node (lf 125908377247941) (lf 1135007169977778230) (lf 125908377247941) (lf 125908377247941)) (node (lf 106994141370981130044981282) (lf 140751650029648) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 3326251) (lf 1155085) (lf 1155085)) (node (lf 16040583345) (lf 131952334995552) (lf 16040583345) (lf 16040583345)) (node (lf 1679437) (lf 954876377143345230) (lf 1679437) (lf 1679437)) (node (lf 13282196226605860044872) (lf 8707800026287440527368) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 14295441557) (lf 3490139) (lf 14295441557) (lf 14295441557)) (node (lf 34638441930791) (lf 8855392002071987912728) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510223439) (lf 1044957718626762766) (lf 6510223439) (lf 6510223439)) (node (lf 7584211023) (lf 801730904363253796) (lf 7584211023) (lf 7584211023))) (node (node (lf 12684894349) (lf 878301993096364056) (lf 12684894349) (lf 12684894349)) (node (lf 16980091053) (lf 954863188104085558) (lf 16980091053) (lf 16980091053)) (node (lf 2023623) (lf 950363986388828202) (lf 2023623) (lf 2023623)) (node (lf 68727597867093) (lf 6936723459416915230756) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 1153052359242137662) (lf 13221666949)) (node (lf 15637880997) (lf 954868685058244672) (lf 15637880997) (lf 15637880997)) (node (lf 15503843527) (lf 9298077853035035983936) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 7674476113383164837896) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5301854223) (lf 3277113) (lf 5301854223) (lf 5301854223)) (node (lf 1071961176731336846) (lf 6715326495137909162008) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 130305886871749) (lf 1135039055815180400) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 1153011673955860492) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893319) (lf 3228009) (lf 10268893319) (lf 10268893319)) (node (lf 135802505322675) (lf 1080958479173025822) (lf 135802505322675) (lf 135802505322675)) (node (lf 1080978823360118984) (lf 122606687879206) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856913457) (lf 140748898172970) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10551816850382935736334) (lf 94568940027934) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 105565935550622) (lf 109962706485320) (lf 105565935550622) (lf 105565935550622)) (node (lf 14564368537) (lf 1004403883784994864) (lf 14564368537) (lf 14564368537)) (node (lf 8121147507) (lf 1153018273038991402) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 11208351879) (lf 3178773) (lf 1153055660595642472) (lf 11208351879)) (node (lf 1053936882281627786) (lf 109962102308936) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485861384) (lf 7600977402648716738632) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443613413) (lf 140748226887688) (lf 16443613413) (lf 16443613413))) (node (node (lf 3288440841) (lf 3178821) (lf 3288440841) (lf 3288440841)) (node (lf 12282388627) (lf 94568201519128) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 1062972116733624328) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792429645) (lf 1153052355886694412) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 84628054252196339615170568) (lf 3391859) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1405189058732695576) (lf 864777996316704798) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 102762974726248130400632900) (lf 1004399484933111844) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363537) (lf 846777895753318456) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 303139) (lf 1080950779503992862) (lf 303139) (lf 303139)) (node (lf 106115557105825) (lf 131952938975328) (lf 106115557105825) (lf 106115557105825)) (node (lf 2056403) (lf 950373882933149752) (lf 2056403) (lf 2056403)) (node (lf 13872496543862660726840) (lf 8707709976285125509168) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 1138823) (lf 9445872513900345131228) (lf 1153025970157371442) (lf 1138823)) (node (lf 1324087979878400006) (lf 131952938975299) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 46734143692805) (lf 8855355989767643299894) (lf 46734143692805) (lf 46734143692805)) (node (lf 1826975) (lf 1044957721847988286) (lf 1826975) (lf 1826975))) (node (node (lf 2885902347) (lf 3260709) (lf 2885902347) (lf 2885902347)) (node (lf 8707655931444491223180) (lf 113262784675918) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 8855365009061525962828) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 8781478916191355863048) (lf 16040911015) (lf 16040911015))) (node (node (lf 46730922074131) (lf 3440975) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684927125) (lf 8855337958876459368472) (lf 12684927125) (lf 12684927125)) (node (lf 8781650092566125297806) (lf 140752454778892) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130307497500845) (lf 6125057704176870785044) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1302683) (lf 3359103) (lf 1302683) (lf 1302683)) (node (lf 1414164371210584090) (lf 954849990474891294) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 12618104419557378146326) (lf 1004417077253636134) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 13651122103080490516530) (lf 1071964474192019524) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 4630618117) (lf 141304157569216) (lf 8707800054874742849596) (lf 4630618117)) (node (lf 11208532105) (lf 1080963977066709046) (lf 11208532105) (lf 11208532105)) (node (lf 8412634141899923931268) (lf 7527172407557188288576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 1099005867393450088) (lf 1876163) (lf 1876163))) (node (node (lf 11610988683) (lf 3309873) (lf 11610988683) (lf 11610988683)) (node (lf 16040419495) (lf 138546787385379) (lf 16040419495) (lf 16040419495)) (node (lf 44535388872717) (lf 1135020364117311566) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257865) (lf 1153049057083326472) (lf 15638257865) (lf 15638257865))) (node (node (lf 14295408773) (lf 3440993) (lf 14295408773) (lf 14295408773)) (node (lf 34638307581975) (lf 83570937561112) (lf 34638307581975) (lf 34638307581975)) (node (lf 5436448841) (lf 140752454795278) (lf 5436448841) (lf 5436448841)) (node (lf 132507192090831) (lf 1044925284241702948) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14832607373) (lf 918841536568459288) (lf 14832607373) (lf 14832607373)) (node (lf 532543) (lf 1135007173199233078) (lf 532543) (lf 532543)) (node (lf 1777753) (lf 950373881993625642) (lf 1777753) (lf 1777753)) (node (lf 13724918087124272316500) (lf 8707709969688055742500) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 1006706695) (lf 3293449) (lf 1153051260133146692) (lf 1006706695)) (node (lf 15637815433) (lf 1080969471201902627) (lf 15637815433) (lf 15637815433)) (node (lf 1646665) (lf 927847084408291392) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 6789041405042750504968) (lf 7047258181) (lf 7047258181))) (node (node (lf 13892706443) (lf 3506491) (lf 13892706443) (lf 13892706443)) (node (lf 1450157) (lf 7600770210677578252312) (lf 1450157) (lf 1450157)) (node (lf 130306960662733) (lf 1004384089891045384) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846282987) (lf 7674638245168773726220) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546503) (lf 3195245) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361651925142) (lf 7379517371482252951582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 131955422757064) (lf 122607493185586) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129722499121) (lf 855780696961564720) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 105014166282383) (lf 819741998096760862) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356228145) (lf 1080976072298594380) (lf 35738356228145) (lf 35738356228145)) (node (lf 761883) (lf 1004410480854859824) (lf 761883) (lf 761883)) (node (lf 974963) (lf 8707709972986590625834) (lf 974963) (lf 974963)))) (node (node (node (lf 1677795335) (lf 3293461) (lf 1677795335) (lf 1677795335)) (node (lf 95119232770189) (lf 109962102505544) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614601) (lf 918844283200045128) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 6789149491433807593480) (lf 15369543845) (lf 15369543845))) (node (node (lf 1225023080049508360) (lf 3293509) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 12685090995) (lf 7600878297068635340824) (lf 12685090995) (lf 12685090995)) (node (lf 61028197556239) (lf 1004380791624548364) (lf 61028197556239) (lf 61028197556239)) (node (lf 13429788191944845590604) (lf 936836692953399310) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 88520954929289) (lf 3277173) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526455) (lf 7527172388865490616350) (lf 12953526455) (lf 12953526455)) (node (lf 134704738771141) (lf 1004410480049553444) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057856721) (lf 140749837697080) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1351843) (lf 89620801847326) (lf 1351843) (lf 1351843)) (node (lf 141300197630113) (lf 138550008840312) (lf 141300197630113) (lf 141300197630113)) (node (lf 2056347) (lf 140751649833016) (lf 2056347) (lf 2056347)) (node (lf 138555311407338) (lf 1153029268558086192) (lf 138555311407338) (lf 138555311407338)))))) (node (node (node (node (node (lf 90119) (lf 1711436585126035516) (lf 8707908134668730171440) (lf 90119)) (node (lf 160531180961796) (lf 107214598930486) (lf 160531180961796) (lf 160531180961796)) (node (lf 9445602263833815416992) (lf 864791190456238134) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8389402717) (lf 1004417078730031164) (lf 8389402717) (lf 8389402717))) (node (node (lf 110511187370119) (lf 3490073) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915728511141) (lf 954875282128011340) (lf 103915728511141) (lf 103915728511141)) (node (lf 119310502109321) (lf 954873078608461896) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274567) (lf 6789194527430081380360) (lf 7047274567) (lf 7047274567))) (node (node (lf 1204243) (lf 3375433) (lf 1204243) (lf 1204243)) (node (lf 12685041813) (lf 7379562404179991855128) (lf 12685041813) (lf 12685041813)) (node (lf 12322920481182758518798) (lf 950352989259120652) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 139104127639757) (lf 1153019370671587342) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 119307817394313) (lf 3424633) (lf 119307817394313) (lf 119307817394313)) (node (lf 1515673) (lf 900806794946347038) (lf 1515673) (lf 1515673)) (node (lf 9003002018649834406036) (lf 1071979317867429924) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419314385) (lf 1071960076145508412) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1335435) (lf 9445872510601273245884) (lf 1153025970560024632) (lf 1335435)) (node (lf 1499303) (lf 138550008840227) (lf 1499303) (lf 1499303)) (node (lf 97926681115943859833552900) (lf 9298086854736732602422) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 193520556769360) (lf 1062972120760156228) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 13624254603) (lf 3227943) (lf 13624254603) (lf 13624254603)) (node (lf 12819243179) (lf 116554675683395) (lf 12819243179) (lf 12819243179)) (node (lf 99740291179273090748661770) (lf 9298113888429124780108) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642343) (lf 1153024867827154952) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1243039678052057092) (lf 3490133) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1098981675520901284) (lf 918817893310365720) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 53331750412365) (lf 1004396184921784334) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368015970476) (lf 8707709960891962720276) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10805797013) (lf 3506559) (lf 10805797013) (lf 10805797013)) (node (lf 1581245) (lf 1080950780041494558) (lf 1581245) (lf 1581245)) (node (lf 1777815) (lf 950356289807319082) (lf 1777815) (lf 1777815)) (node (lf 16577880243) (lf 1098992669026058320) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 9003074060844199149628) (lf 10000343173)) (node (lf 12416508041) (lf 900825489529700416) (lf 12416508041) (lf 12416508041)) (node (lf 6912811079) (lf 900825486644019264) (lf 6912811079) (lf 6912811079)) (node (lf 1892515) (lf 140753462091886) (lf 1892515) (lf 1892515))) (node (node (lf 13758734477) (lf 3359031) (lf 13758734477) (lf 13758734477)) (node (lf 16040583335) (lf 131952335061104) (lf 16040583335) (lf 16040583335)) (node (lf 100344237589254090412032012) (lf 1135023662652194900) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080992019110461640) (lf 1152999579327774732) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3691192343) (lf 3162467) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 819749700785061918) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510223433) (lf 1004407180440879124) (lf 6510223433) (lf 6510223433)) (node (lf 16040911055) (lf 140748629737510) (lf 16040911055) (lf 16040911055))) (node (node (lf 990895282450497676) (lf 1080953530968047640) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 516151) (lf 105564659777600) (lf 516151) (lf 516151)) (node (lf 6510288969) (lf 1062972119015325738) (lf 6510288969) (lf 6510288969)) (node (lf 16443662549) (lf 1153049058962374692) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2617434119) (lf 3326221) (lf 8781713142954398154832) (lf 2617434119)) (node (lf 1044936279761125512) (lf 107215269593152) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57730333745221) (lf 9298113881832055013440) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564549) (lf 747685508200841224) (lf 7852564549) (lf 7852564549))) (node (node (lf 927828394254614662) (lf 3350935) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16174817457) (lf 9297870665461944008728) (lf 16174817457) (lf 16174817457)) (node (lf 130305886822541) (lf 1004399483054063624) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 8707709956493916209164) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13745439023113) (lf 3285391) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558553) (lf 8855256897381701435422) (lf 35737953558553) (lf 35737953558553)) (node (lf 1745107) (lf 122609506451536) (lf 1745107) (lf 1745107)) (node (lf 13577312604388730732592) (lf 1071953479075741744) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 8191210140627843072142) (lf 878307491057238046) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1441187618913452080) (lf 1080977171810222158) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1810643) (lf 1099000916437008432) (lf 1810643) (lf 1810643)) (node (lf 16577781943) (lf 1153035865225297962) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 548875) (lf 141304224768189) (lf 1153051258790969392) (lf 548875)) (node (lf 1315106069256880132) (lf 107215270019136) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 614467) (lf 7527172402059630149686) (lf 614467) (lf 614467)) (node (lf 14832804045) (lf 1071979319478042684) (lf 14832804045) (lf 14832804045))) (node (node (lf 13490004101) (lf 3440927) (lf 13490004101) (lf 13490004101)) (node (lf 130304812916909) (lf 1080976071694614604) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107132035209) (lf 109959216627784) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798631) (lf 7674647250169005228040) (lf 7986798631) (lf 7986798631))) (node (node (lf 82814444134824463330082835) (lf 3490121) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16443138197) (lf 864774697781821464) (lf 16443138197) (lf 16443138197)) (node (lf 114912858300559) (lf 1004407179904008204) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057823949) (lf 1153025967741452302) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7969822190145161576596) (lf 3219847) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228358171) (lf 8855355976573503766558) (lf 4228358171) (lf 4228358171)) (node (lf 974937) (lf 1004396186532397094) (lf 974937) (lf 974937)) (node (lf 9445818464107210014896) (lf 1044939577892864062) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 1089541) (lf 25636487230) (lf 1153051259327840312) (lf 1089541)) (node (lf 15503646887) (lf 918834390481076278) (lf 15503646887) (lf 15503646887)) (node (lf 125908377215173) (lf 9298113876334496874550) (lf 125908377215173) (lf 125908377215173)) (node (lf 942183) (lf 1071972723750453328) (lf 942183) (lf 942183))) (node (node (lf 11476885643) (lf 3195179) (lf 11476885643) (lf 11476885643)) (node (lf 11879637135) (lf 116559172272212) (lf 11879637135) (lf 11879637135)) (node (lf 15772278987) (lf 1080976068808933452) (lf 15772278987) (lf 15772278987)) (node (lf 13282196226605860044900) (lf 9002893888271801679880) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 14295408787) (lf 3359067) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 927825092565123096) (lf 1499191) (lf 1499191)) (node (lf 62127843434569) (lf 1004407180038225934) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211051) (lf 1153035863748902932) (lf 7584211051) (lf 7584211051))) (node (node (lf 10805747853) (lf 94568939978776) (lf 10805747853) (lf 10805747853)) (node (lf 1548461) (lf 900819992575541302) (lf 1548461) (lf 1548461)) (node (lf 1827015) (lf 1004403883382341674) (lf 1827015) (lf 1827015)) (node (lf 68727597867123) (lf 140753327358060) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 11074117765) (lf 3293443) (lf 1153035866567475262) (lf 11074117765)) (node (lf 11879620745) (lf 918841539252813888) (lf 11879620745) (lf 11879620745)) (node (lf 13893181639) (lf 918839883542921280) (lf 13893181639) (lf 13893181639)) (node (lf 1990851) (lf 6493884492663606050824) (lf 1990851) (lf 1990851))) (node (node (lf 5301723147) (lf 3178809) (lf 5301723147) (lf 5301723147)) (node (lf 1071961176731369638) (lf 1135039060579942512) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912724082885) (lf 131949449314400) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742763) (lf 936836692819181580) (lf 7315742763) (lf 7315742763))) (node (node (lf 3691175943) (lf 3342691) (lf 3691175943) (lf 3691175943)) (node (lf 105015777091751) (lf 927836091842150430) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178595533) (lf 1062972117538930708) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946257) (lf 855777398426681386) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1288063580369010710) (lf 1134996726496591896) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 106115691372703) (lf 918844286689706056) (lf 106115691372703) (lf 106115691372703)) (node (lf 5973286937) (lf 1099000916034355242) (lf 5973286937) (lf 5973286937)) (node (lf 16443547861) (lf 1153024869840420902) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11208302727) (lf 3457297) (lf 8781713156148537688168) (lf 11208302727)) (node (lf 1342130965958639626) (lf 927851485340483656) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 99135754527527676485877828) (lf 1080969471739166784) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 936836692550746120) (lf 16443580645) (lf 16443580645))) (node (node (lf 3288457225) (lf 3506497) (lf 3288457225) (lf 3288457225)) (node (lf 16174817457) (lf 954857689203769368) (lf 16174817457) (lf 16174817457)) (node (lf 8707800064226900869260) (lf 950373879711924232) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792478797) (lf 1153035863212032012) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10330428896601853558792) (lf 3482023) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1405158271937331224) (lf 7527136360068471586846) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1744981) (lf 1004393987374891044) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 936846589766008882) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 106113677910169) (lf 954870333990141982) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744801) (lf 1080980470345105492) (lf 141300197744801) (lf 141300197744801)) (node (lf 2056415) (lf 1071979318806954034) (lf 2056415) (lf 2056415)) (node (lf 13872496543863466164312) (lf 1153019372953288752) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1204357) (lf 141304224719037) (lf 8707709977384637136946) (lf 1204357)) (node (lf 11611185285) (lf 116561320181844) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 900819989085880374) (lf 1613893) (lf 1613893)) (node (lf 1810637) (lf 1004410481794383934) (lf 1810637) (lf 1810637))) (node (node (lf 1006739467) (lf 3178789) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884109) (lf 1135019267223158860) (lf 130304812884109) (lf 130304812884109)) (node (lf 8560262138234951729288) (lf 1135017065582624840) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 7231952413996934955016) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013756563) (lf 3490125) (lf 12013756563) (lf 12013756563)) (node (lf 12416491669) (lf 7527172385566955733016) (lf 12416491669) (lf 12416491669)) (node (lf 131405532717199) (lf 1071979316256817164) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057627309) (lf 1153051256509267982) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1269787) (lf 3441021) (lf 1269787) (lf 1269787)) (node (lf 4228276267) (lf 927828392710619166) (lf 4228276267) (lf 4228276267)) (node (lf 974919) (lf 1004407181648838694) (lf 974919) (lf 974919)) (node (lf 9445818463007429755056) (lf 936856485370658884) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 4630585349) (lf 17249042672) (lf 1153025970828460092) (lf 4630585349)) (node (lf 127005875298439) (lf 100062001020963) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111747289221) (lf 1080963974181027894) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 140752455336016) (lf 1892581) (lf 1892581))) (node (node (lf 5167489035) (lf 3178801) (lf 5167489035) (lf 5167489035)) (node (lf 16040468623) (lf 131954482479200) (lf 16040468623) (lf 16040468623)) (node (lf 59928551710789) (lf 954876378753957966) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282196226605860028488) (lf 8781587002582412951560) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 10268876933) (lf 3318163) (lf 10268876933) (lf 10268876933)) (node (lf 31339772698647) (lf 954846691940007960) (lf 31339772698647) (lf 31339772698647)) (node (lf 7583965263) (lf 1062972117136277518) (lf 7583965263) (lf 7583965263)) (node (lf 7449960527) (lf 846766900637040676) (lf 7449960527) (lf 7449960527))) (node (node (lf 14832377997) (lf 864780748853870616) (lf 14832377997) (lf 14832377997)) (node (lf 1564735) (lf 100067101638710) (lf 1564735) (lf 1564735)) (node (lf 1630359) (lf 1004407181917274154) (lf 1630359) (lf 1630359)) (node (lf 66528306045013) (lf 1153014974101405732) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 1153035866970128452) (lf 13221798021)) (node (lf 15637717129) (lf 954870336271843392) (lf 15637717129) (lf 15637717129)) (node (lf 13893165191) (lf 7822347334334842257472) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 1152998479547695112) (lf 1876069) (lf 1876069))) (node (node (lf 9961593097067773902854) (lf 3309881) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1450033) (lf 7084261376612771282968) (lf 1450033) (lf 1450033)) (node (lf 130305886871693) (lf 122607358337072) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846266603) (lf 1153012773467504652) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282175639) (lf 3309929) (lf 12282175639) (lf 12282175639)) (node (lf 135801968418983) (lf 94568604172318) (lf 135801968418983) (lf 135801968418983)) (node (lf 114912791199944) (lf 116009886548010) (lf 114912791199944) (lf 114912791199944)) (node (lf 62129856716849) (lf 801737501433020464) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 105014166282395) (lf 94568603738142) (lf 105014166282395) (lf 105014166282395)) (node (lf 1581121) (lf 1135017068803883080) (lf 1581121) (lf 1581121)) (node (lf 14564270233) (lf 1004406082808283184) (lf 14564270233) (lf 14564270233)) (node (lf 991351) (lf 8707664936990316838954) (lf 991351) (lf 991351)))) (node (node (node (lf 13355835527) (lf 3195157) (lf 1153052362329145452) (lf 13355835527)) (node (lf 97318390292645) (lf 109957605818435) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614661) (lf 7822338331533634011208) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 6789140484234552836104) (lf 15906676933) (lf 15906676933))) (node (node (lf 5435924489) (lf 3195205) (lf 5435924489) (lf 5435924489)) (node (lf 16308953267) (lf 1135001674298916888) (lf 16308953267) (lf 16308953267)) (node (lf 1695823) (lf 1071979315988381704) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408036) (lf 1153055654421626892) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10330573028832560988168) (lf 3424627) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953526455) (lf 8855301933377975222302) (lf 12953526455) (lf 12953526455)) (node (lf 102762089264516544363790356) (lf 1004403882979688484) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363505) (lf 855785095008075832) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 319523) (lf 1080953531370700830) (lf 319523) (lf 319523)) (node (lf 141300197728417) (lf 11543707744) (lf 141300197728417) (lf 141300197728417)) (node (lf 1728667) (lf 1004417078461595704) (lf 1728667) (lf 1728667)) (node (lf 13872496542763149099064) (lf 1153024870511509552) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 1204359) (lf 9445872513900345131196) (lf 1153029268692303922) (lf 1204359)) (node (lf 1324114369164140578) (lf 11543707683) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 55531042086981) (lf 918834387595395126) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401323098192) (lf 1062972120357503038) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 5033517067) (lf 3309861) (lf 5033517067) (lf 5033517067)) (node (lf 8707709976289488486540) (lf 113262784872526) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302231115) (lf 9298086866831360507980) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 9002839845076273135624) (lf 16577781927) (lf 16577781927))) (node (node (lf 46730922074117) (lf 3457359) (lf 46730922074117) (lf 46730922074117)) (node (lf 16443220133) (lf 900803496411463704) (lf 16443220133) (lf 16443220133)) (node (lf 8781650092566125265038) (lf 122606285078542) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127393965) (lf 6494001592850987663380) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1269907) (lf 3383707) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 9298113863140357341214) (lf 1548349) (lf 1548349)) (node (lf 1777875) (lf 1044957720237375526) (lf 1777875) (lf 1777875)) (node (lf 16577896691) (lf 140750643003460) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483200005) (lf 17248944320) (lf 1153035866433257532) (lf 2483200005)) (node (lf 15637733541) (lf 1080971125167358006) (lf 15637733541) (lf 15637733541)) (node (lf 8412670170696942895236) (lf 7600959383852160712768) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 140753059340392) (lf 1876131) (lf 1876131))) (node (node (lf 13758472331) (lf 3326257) (lf 13758472331) (lf 13758472331)) (node (lf 12819193999) (lf 138549404860512) (lf 12819193999) (lf 12819193999)) (node (lf 59928820162573) (lf 1080977168320561230) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789388489) (lf 1153051256106614792) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1745045) (lf 3473761) (lf 1745045) (lf 1745045)) (node (lf 93694038668630720082395158) (lf 1134990677303361560) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62128917192781) (lf 950352989795991572) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194347) (lf 140748495519780) (lf 16175194347) (lf 16175194347))) (node (node (lf 846764701211852940) (lf 927848735823216664) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 35738356211743) (lf 900825490133680192) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510288981) (lf 1004417077522071594) (lf 6510288981) (lf 6510288981)) (node (lf 13724936101522781798484) (lf 1153024869706203172) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 2617319431) (lf 3326217) (lf 1153055658179723332) (lf 2617319431)) (node (lf 15637880969) (lf 1080969474624847936) (lf 15637880969) (lf 15637880969)) (node (lf 57729259987013) (lf 9298086860234290741312) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 7674485120582419595272) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671480967) (lf 3522875) (lf 10671480967) (lf 10671480967)) (node (lf 12953460909) (lf 7822131139562495524888) (lf 12953460909) (lf 12953460909)) (node (lf 121510062301325) (lf 1004392885984198664) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943819) (lf 1153018271025725452) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282224791) (lf 3244397) (lf 12282224791) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 7527091324072197799966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728595) (lf 122607895838776) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 882802294725836848) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 105014031999119) (lf 878301993499017246) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738222010417) (lf 112161729740876) (lf 35738222010417) (lf 35738222010417)) (node (lf 680011) (lf 1004417077924724784) (lf 680011) (lf 680011)) (node (lf 7986896951) (lf 1153024870108856362) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1677795333) (lf 3326229) (lf 1677795333) (lf 1677795333)) (node (lf 130303739125925) (lf 109964249989192) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013061) (lf 7822347338732888768584) (lf 119311039013061) (lf 119311039013061)) (node (lf 9003074085041038983332) (lf 7674593206973476683784) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10035389090457404407816) (lf 3342661) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 12416606373) (lf 819738701508034584) (lf 12416606373) (lf 12416606373)) (node (lf 61028197523471) (lf 1004384090159480844) (lf 61028197523471) (lf 61028197523471)) (node (lf 13429788193594314358860) (lf 140748226936846) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 88520954912905) (lf 3309941) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288719513) (lf 7600959365160463040542) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311307415701) (lf 950373881590972452) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057856689) (lf 855787294031331388) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1368227) (lf 107212987891742) (lf 1368227) (lf 1368227)) (node (lf 7121298999747529801888) (lf 7379562420672666271798) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9224371956932425629850) (lf 140752455139384) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072701) (lf 8560226095687728234544) (lf 2072701) (lf 2072701)))))))
set_option maxRecDepth 524288 in
private def p40905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3aa489d8220943b2874370915c943b08ec73f81f704aa3acc24d8e8b1d6e1d54108831106320bfc7518eb91d1e196c3cd915d0db63ad43c88801143a44da8aec3111d460bfc747838b1d52084424d8e8b03fa09d415f80a521c5456e33c8722a2b32604472515783ee087c110833b00c63aa415f8e5ea2771a3489d5155814a454e36d915183fa09d28a7c1f7066a087c10e868d00c63adc1618e5ea1cb1ffc3918ebb0e961dac3bd8eb71d661fb4872514d857239fa0dec0a5037a06b487482750dc617fa8a5c56f0ae63ab48a4c411228f139c22051458816199c2b98426a2870c7c75c514190f22604431513f8ba6161a271c4e309aa17fa460c84511820bca444c98d118121660bb8859111144f617f8e8ea2770b0475b497f8f7e049c428897ea1f743ec7415139918a260445851378d961a0c37b863512b626344a3513587163aa240fc81f0bd6209a899ce55013219e47518eb909363a2c08d8039074602ec1c687ff01d612d47548ebb1cde397c899877b0e4144ce72a8e630072192c899856f0ae61104756513383ba0fbc094816503e544c6208844091f723ec897c96712f944b61638ea8a2571bdc16d912712b944a615f90e0a24f263c45c512587223a8a891c845115a09ba890ceb712c70b2c72f485590aa258a88fc98d1145447625a80baa2371dac75d48a79096229a4a7c63510aa253a88cc721222f1b5c36c85fea227228c4c688b6846f195401682370caa00b43f3910b82c20d82468c8a5131e22ba24dc49b2216126c4689109871a0e5c74790f9860a3a8a468c2a51d05126e24d8eb921f24424754849b1d720e2c468510989363ae418f8ea3054e3a0c18690faa1f30c7c75148d1861a3a3a24dce7f093623441288eb2a1e7444443048d1a1f2442474790f31d320cd475483051d4607dc34488d10ffe200475a8ebb0cf21e0c39186c90db63a0c1598e5f0136437c4528847115e09ba468d0f31d321fb432d868911a2444c35751158822015c33e843ca22743cc74c83351d521d2c75d83ed107d441e2b785731d5a25ee20880570cfa10fa468d0f31d321fb432d91091d1e441c731895112a6211442388a310ee238c4ae897b0f821eec2b785730c623ab420880570cfa110425a830511a21bf475a48d19d46139c72a83a300723a6434481f706ce04840048220893739fc0fb91071cc643cc74c82511d66196c3f68689093615bc2b98ead0822015c33e843f08ba1acc8898950893739fc1288eb30d1243cc74c87ed0cb6441c731849b0d5e1d2c88a837111a2211c4bd87c10ffe3aec73783fd108144563a58e7f1d661a2474c87ed0cb607dc1eb8ebb10821ffc88a87c0893707dc4a88953108a211c451887709360004004812690fb07dc10f485190a221f288ac97922272114451821ea22326344565109a1e63a6419981f70f36441c731810d05e6230c42388a504a23acc344821ea20f43e48848eb50cf2094418e830b06463acc7518e8f1d72196c88387ff1d761e0c39186db07223a0a887c8a5221b263c461510b855a3aa2883c79b03f643cc8838e98a21343cc74c831d06160c8c7518e8f1d7220040fd879b0cc2441e11c82511cfe3acc19987ed0f7625e442288a31182126c882c00905e513d62d3836089df13d42f484eea20712b427850fda176071a87cd0f91d5a19f41458eb5050e3a8c1448e5504ee3a0c10b90fd07223a3c1868eb90cc23ae44008e63007202643678cef22061bf405d896110cb24dc4325103882212d421e84412203174c87fc6130b0d43f618590faa1f30a2472a82771d0602641458eb5050e3a8c33184c521f243ee1c88e8ea1f300f4205830b061a398c75c85730176109c87bc86311f3260447c50f5813202ea879c2ff06223a3c751839107163a0c1538ea8a1e3257c877c981113543b633290eb807e083a874c6e5016209d24a5c84b129618d2873c6f9115a26344ad50e58d061aba871ce5521c303ac72f472b852e1c9e39386390e55437e0fc8063044143764cf888aa1b740ac81f83d9209d436602f868904413abe2058043084e108c75784630ae6398a757ceb908c63aba86bc26904c219cc36350d58d8e094433682a0a1a70ebc10b813b065943463d1866f0fa1433e32a87410e4902a62d0859f015202b42ff50cd87ca261c4c488ec921b25bc48650cb833a07826edc61b214d343e6ee8ddb0b7534366868d0f0b7543268608748a18f16ec2ff87a50fd1431638c81e9034b0694016449b8d12088a24ac49b0b461252861c4110b0219ec22050c18dbe1b742ff50bf895e17fc36e8520a17b175c0c850bb833e068401650b98bae064a85bc93b0d6f265449146b58d6e18a435a50b5834a02ca859c995127542c624f84c6a15f12c429050ad870e04e40c850ab8b3620b2854c61b089e12a42a6851aa14f113c28f50a5895213aa851c619076a0722850c88b133e220284fc19903a2427641681959126250c4d3418b832a169c0c540af815e09d284dc6830da21cea38cc159034607a2383c7070e32195284cc7090e36195284bc091092d42562e8836b0fe5424e1df9088a12304cc1c38190a11f16fc3018622a11b06740f1508b8c0a15043125089829a073a843c6050a82131a842ceb71d6a1d4474550838a9642062e58626a0ff18142a0907d8b96187a051c0a3014e17fa83dc1f50415) (q (ReplayFast.packedGroup 6 0xd94178820306e239e40fa88a3115a0c0417e83031cc63a8c75c803f040e226c4c0895f05063a0c1c683951d5228742b887ff1d760fac75b87bb8d1a1b4487c43eb87d6446c41c457186e239e40fa803f040e22744b3897d0cd233b4870826f0c5a18c4369821f04421eec3df80670fb615c41a185e31192265449850e186e239e433481f5000e02641108e550c5e1a243df8eb30ae619b486bcead00a2452a50ec3711cf219a40fa8eb510021b3c89e90d685070dc473c81f51d4600fc103889b1302257c33482830dc21b6c89d90d685070dc473c81f51d163a8c01f82071136260447288631132263c45c90e11caa03ac72f80ab04ea287415182c31d523adc1ed868d05b608843aa80071d6619b414150e186e239e40fa8e8b007e081c44d898111ca257c33480a504ea0a1475a880121ae0b0475483db0745435e75a8eb7210a430e36586f6943b44a47454963800e0882141c3711cf200fc15f8275050a3aa41418e551d460f6c1d180bb05b61ffc25a89558e961c82470c03b108d23061c68ea290c3225c1b88e7900760dc473c884783ea081a422c03b0ce707d432f820e89370154861437186e22874741849b0da23adc316823b1d32211475183051d1e19cc198912c908b2874741915506e22874741849b0da20b1c75b46c98eb60b6a24dc371047e3acc24d86831d6e1b24896449b89363a8c18288451d1d19ce50e8e8303f20c7418f8e631d7204343cd88c10ce521161b8823f1d66287474181f9063a0c7c7318eb90f36196c3398845115a251c137800f0c6919ce1b8823b1d3208fc75987ed0cb625444bc86b30f7a1174883449b86e208fc759823b1d32126c74583df0ce60c3475c865b0fda1b2475488471d6e1d5416d86af1176215e4c08954908f0b1c1b846c9943a44247414673943a43ea1b8c37105fe3a3c1b88a1d1d060e441888ea286e3287473f8e8303f23a641b886731d1e0ccc10f88a5108e230c8928a1d1d0607e418e8e63021a0bcc3cd91428ce72874741867322123aa2339c49b1d323a2c42b8371143a39fc74183051d460c3475c86731d6a1b3c400915121f119ce24d82690ce61b2436a876904221c9413486930e920b2c85490d68d9308441b8849b04d219cc74c86c9143a39fc7418e8b19de3adc3688963060a43e4422886110ea22dc47082db21c24214109830b061a398c75c9133229603245e2861709ce162287cc1f9114622b411090e5800e09ba4b1c49b1d16215e1ef90f890970f7c16d4371842218bc50e8e7f1d0607e487283711d460c1418e8e8f1cc6212c0868007221d0dc673f868d1d6e18b450e8e8303f20dc413791090136258c754437189363a2c74c83df21ca39fc346868f0d22287474181f919da22b44578845108e233c452837106de08742e880670b3a24ac42b89a3221220ba872c1fd093609a43398e7f0d1a3adc340862d1d32287474181f91d160ccc19a8e8f060a0c347518eb907be439401582f90caa1b5475a8801220a09bc4569151908a23841d151059d523adc50e91051d05439650e8e990c5218b473f868d1d6e0cd47548e8303f2439442288ad227b09bc882c09b12c5439624d8e9904d219cc73f83331d1e0c14751830d1d720cbc470895121c91b26364910522791b2636491051d1e08440128a1d093639fc74181f91d3209a43398305061a3a8c75c9151115a2114470895122a618a43468eb722be397c031821d065e439624d8e8b07be07f41d1880105f63ad432490e4a2bf287474182cb22ab0e34754515389363a2c74c91051d1e005413483051d460f7c50e9151115a211445b82db11c221d4430830b1cc60c343648e7f1d0607e410f90df066a397c75480a1059644cc84251518d92025450e8e7f1d0607e413791090c5a1b4475490df22411b268828e8f0422025400a8a1d09363a0c0fc8e8b11462294422884710c221d4470895112f222bc137862b0c621b243678eb50cf20bfc1858305061a3a641348e631d463ae41ef90e52266452c3df5105812a287473f8e8303f244144528847115e230c13783910c623a8c18e83111cc63a64086833305e5441604a884b143a126c73f8e8303f23a2c10f90df065e0ccc19d8e5f1d323aa406c825505963acc75b87550da209bc4568845116e231616d83d707a9212e50e8e7f1d0607e4316862f0d1209bc75988af11620954423884b1d3222944628333220a08728a6c8b1114e437a89dc8011d69443e179910f043943868af8e6e9087210c0084a1d89363a2c50e8e9921c20f7c1ee8ea31d520c7418f83051cc63ae4747810d0f3607ec8a68e7f06660bcc4618847114a44ec10f514d943a3a6424d8e8b21c20f7415c8ea8a1c34384754914d09363a2c8b181f721c23aa450e8e9909363a2c16082bf1cbe45744518845116e0b6c8a99084a1c3287474c9161108a228c870914f1cfd43868a890e10422455411f8eb3093645947455155844e2ee2870c23f1d6645441088a1d1d32126c74583311d1e0c3475c87ed057643848aa8eb50eb62fea870ce55093643847455165857a1d5475b515189363a2c8b19161108a228c8a88a1d1d32126c36d86e11d6e1e4411f8e7f03ee0cd4346821ea2c3458424d8e8b22c7029405590e2a2c322dc24d8e8b22a64544370908505b545461089150a2a708448a9515f87de3aea8aed14f00c6) (ReplayFast.packedGroup 6 0xcec0fa8063001e0872002c4e91d52002c74783711cf207d42b88eb90cd21e6c1cb8e8305520a941558e5f1cfe3adc031833b0d1a089445188a5131a263c44b88c305e6001410645718ae2263c44c82068ae322942b88e99062a1caa2b8c4e91d52002c74787770ae11cae751800b1d1e13a489a4571872e3a0a274c3711cf207d42748e7f05720b1c1628e831d6e397c4be88b11302226c10344e989d21cac74144e980163a3c1608eb70d1a455c007c5711145002e1b88e7903ea002c74c8207112e2634451800f1cfe13a475487bb1d060afc8ae8e5e8f7713a4754800f1cfe1cae1038897131a0dc473c87bb115e4482274c00f1cfe081c44b898d115a228c0058e9906e239e40fa8335229e087c10e8e830c5a439208bc04d0059003e0078ea9040e225c4c688ad06e239e40fa82b9058e0b1487c8e82801f081c44b898d115a0dc473c81171d1607d40078e5501d6397c16482bb1d6e3a0c36884e8801f045c745800b1d320f7410388971132227c4c6898f126e22b445c88fd05b61cac74188191cbe0b240074819840e225c4c688ad1cde23240da8ea28e57045c10182bd210a0a0e36d80a5050a09d2007c74b1d160dc473c81f51d6e4214368838d0eaa09bc7518eb31d76000c00780990d3219b440c8e550d8e1cac22e84b509ce3ab43358422841f0cd43468860822f045c1538e8306e239e415682b3118239fa0dcd1591135045e754800b1d32045c7518207112e2634451838d041d045e1b88e791d520a0c759865f0016099c0dc8897131a22b408b8eb506e239e40fa82a5055e3a0c72f86cf218513a604c826e822f0dc473c8ea905063acc32f81b911362604431800b04ce045c1528e8309d2395401d80991d761e0c40c911d0e4d13a61b88e791d520a0c759865f0372227c49b88fd022e0c241838ebb19de33c43c188190e4e13a40d686d7088106e61b88e7903ea06e2141c00b1d32091473f8335220a3a8c87583711cf207d410f821d0d1a018c141510580163a641038897131a228c1c6914f1d0543ae451898d112e0dc473c81f506120c1c75c8e630cd243aa2b8c98d112e081a0dcc1b90419083e3bb8e82822f045c0058e9906e239e40fa8571041e3a0a2b8c3711cf244142b88e7ea20b3a8c1569154a1f33adc72f897d8da2430a103c3711cf207d4103411792fa045c74145718ae20acc460ce5f115f018c0fa88af044218a431682090dda430a457c1f5114622944c6898f112e22bc104862b218515c675481171181081e10483eb040e199475c85711d69045e1b88e7903ea0a3c1468eb5022e395286bc0730b75430e04d826e9d5f21ec4b3889c92fb002c74c83711cf207d4107c27b04f23ad472a86650076083c44b898d11461dda430c1f5043d1dde15282a71cfe453c75446eda222225a274c3711cf23ae433487230e4e19dc33684b51d5a3abc75944e5926e23f226bd11f112d110626b84e90bfd0a0e75b82b71cbd045e367809922462182005c3711cf20c0c75c86690602398c01f82fd1d460a0c10181f5041e225c4c688a30eee002c08b82fb065e0d241a58ea91cfe0e3474180a50dda1b841548eb71cbe1a340318224822f0dc473c81f50cd200fc107889d12ce21ec1018107022e049c0158017004a33bc678856f0ae63ab4220897d1d05110613c86ed21d218e4371844109ca17fa4bec5731d5a0dc473c81f50cd200fc107889b1302257c4be86710cee3acc75a880119da0e3475b82b51d5125f62b98ead0ade00ac00b83711cf219a4220914b096a3ad440086cf0df9002e0058e5492c71a5432a400b8602398c3bb83711cf207d41818eb90cd200fc107889d12ce21ec141820304b609041bc8eb31cfe0bec00b802b020e049c2b98ead0ade1a241b88e7903ea19a401f820f113626044318899131e254c44b898d1146258c05d84b5088210ec33b845d1d6a1acc35887b100151dde1b88e7903ea0c0c75c86690602398c01f820f11362604431895f05fa3a8c14182030c76192432787990f52096c1208eb31cfe3aec3bb90c31d6a25f43ff87210e4612d413d829121f125f610182830602398c17e8ea306063ae431d86490c9e1e643d4825b1d66090473f8ebb21863ad41b88e7903ea19a401f820f113626044af87770d1222744b3897d10c6225c4c688a30f7e435c72a8963017612d416e872492c70dc473c81f512c5435e2b990d6a1870dc473c81f50cd200fc107889b1302257c344889d12ce25f444c898f12a633bc67888010f7e15bc2b98ead2186002c72a8051088212d427286fd01461b3c74186ed84f209d2005c3711cf207d401f820f113626043448863112e26344a388a3220a002c00386350dda02ea882c68906e239e40fa8220a1871ac437f845d096a10e2676c74d21851dde1b88e790cd21d2c3bb878319d943ee3a69136a1f3395487a8e8299db3adc75a88012185287620585730849232604d8cec85070a0c12490f91d0628744648897131a22b4676809b1cbe0b148aa50f99d663a2c14182bd05723adc754875505fa3a8c46483db21c3226489382da99db0dc473c81f504de1b441c6912d1d6d0a0e141898d112e232250ec2fd1d4506e601f803b1cc606e472a48c986e239e41f583031d7115c633a83711cf200bc021803f00763ab47318e55082216048a343eb83ea19a410442839cfe))) (q (ReplayFast.packedGroup 6 0x159c2c445858ace1612259c415096510ee208843a887b104421e451b8c36146a22dc41308b509d610082748a3b186c28e45198c36146228fc61b0a3d148630d852086e30dc473c400b80163a3a17dc20305f5079e30e81e6a11b187484641e18c3a07820f1c61d03c5079630e81e4879f07b41e7428384020a0a874c20121d11c6630e8718a47700b47548151031948e602584eca46f067491ac15f24670f4c0f4c61d03d1477e3748417016a13148ef8bc0a46306641db9216a45f1064238522d8a7e1bcc834522b839a47562f08502a0fb172c0bb916320f9248e2e58859211d221625484f08aef180c2b085cb02de220c44289951312248c49e857720fa105c20c85230a5a2f048ea8bc290b321644a252299eee1fca913c7b5178a159c2c3521b8a46154c2a8921b178148960e19223873e20122c3c6130f5a04fc2c35221828e0d1a8d8c6130ace04fc8d848278e1a1f2c413521f9332245e4a18916a43b249c4cc4909888a42c423889091229486e8588bc2a39f05148e749939326201290cc37b2371485e0a281ce8d431a841f2521582364542909c11b031d484647483e2a41f1fec3fc8654a41b17b4905c5fd1049242e4c4890aa413458c0b747018e1a1c02903c885131223b41f052058e5a0b3a380c7010ca9480e3a290a6a4031fd44c1899d933e267441651ff933e26748b851fd8792449e89391fb8b22163c84e51f98b920f2489351f78fb61fd28fac6e9104544f62ea913ca3e702d426550a78c3a039485351f18ac215da8f7c0d5178547b639a8bc2a3d718543088bc108322f128f4d0a91785213e0088937109d44f63e6913ca3cf05140b951e58ac2046c2bc51e38fa61f6c2dd81571759249e4a18926a3c30414438c8f310e124664cf891882f31a4c3a4416f82f216440b751df8aa613ba8eed16111d9476e29a8be28b07159c2c145718ace15c28ecc94511e20f9a4b6c96f12d944fe2b386110f9a44fa8ebcf9507b63e228eac7132149474e47483e4a27b159c308913ca3a315446ed51cf8fae472a8e6c7c70ca9264e3f9835b86b6264a395c3bb028a0f843958e8291d73a2c47551cb879242728ddc5d1237547268d187f2a2bb1eb44104141828245728e3c835238b0b9c20051c3895217fa8e0c0cb016a03f28dfc49d0bfd46f609b802ca313181c8c451bb82e606f43f9435b932a26121acc3590b720d6a8bcd1790fdd427684e81cea37304d48dbc157236b17540c751b38ac21ed42bc51b18f9a161a8d7c3a107c145de0ab837b22ed46b63eb83bd210946ae0e7872b07c946a63eb83bd05b220b48d3c6a107c546963f7882b0e9a200a8d1c6b7130946863eb8ceea33f1724451c607114544062b3910091b7265446d519d8ac210642ba48c7933e231a8cdc9850fe5439630990e49eef443c4c14929933e24a42ce488b877e222c7bb5121a2460f9287fc56721fd3ade2b381350baa161a445c88b07423ada478c8f311e14416474888107c205cc1cf9104928325041d09120a33304cc8cbc6190766070a8cac9a5123f25bc48f5193810205da8c8c7cd0c2220828c7c3cb032946361c2818aa3171f6c1e39189905a461e88d8622a30b1ab43fa5183816a04021e7c19d079d187e2e385450c3d46062a38081000945fe051802ca2fb0364016517b8ff220828bcc59708e545de099818ea2eb16640b85173810205c28b8c7e3078e20b28b7c4191f2d06560ca9088a2db171c2a38620a26b23a4477899f1286222c4a09135039d45ae859814522d325140e7889591e622528b3c5fd1041232e4c488caa2cb05cc8b1c93d22c32624442515f8de641e20cac19521c54576097802c8eef1ddc0e75121a2420f828acc8e911de267c4a1888b1282073c8abc5dd0c4545561ea8f949d730f0475c91068d431a844ce5129a252222a449c89322420f8a8a9c5670c1e161a8a8c5670b0d160e21485829eef05347414f5d9eee0f7c7ae514f8ace160a8a5c619228f0ecc41051439286250240ec619103944f609a8586a14342840b9513b828a3a0a89bc72d0ec944d62c88622a26724ec4ca8993225b0e844025129933e24e21e7c61d079e057c0f151278c4624e44cf888b133a2302464c5c50ac22322892c3e122472504890c94311dd23f647e8922a23724e4887c99f1339442630a87131045441e3f183c11059441608d81c2a1f324e484750eb8266070a872c1350385438e3f183cb105942ce2e58622a10b20b475cc99d1d6f267c47483e09d6b0f0c759c607100a33bc4c9858f132a3ab649d86229d5304c4095802c9d1726544c94e83877606640e74e7f88ea248c484c9951211397e2b085bf0af2395685b908e99df2014416899311fb26544d048c98af205cc461c923132a220a460d0ab039d22b60a9818e91472014311889ba166264a443c7ad100921864a1889290331fcc3ddc9411286262a3bbc3e10e57222c350c99f11d1082e021820a8d3f174c30985848ae3183c214858489d30db42e88176844b1a8434f85ba843f09cc32a41bd9316003e4a18886800b13a4754800b1d1e0e5c741800f057600140de90e31d1508363368724837b13a4754800b1d1e0e5c741820107163a8c1408cef19e206f2007c4e91d52002c74783971d060dc473c81f51cfe0cec1068e5f05863adc346800f043d08361b88e791cfe002c74784e91d52) (q (ReplayFast.packedGroup 6 0x1eb41d981c709ce4a1641f881ea44f2f1c3018bc90a962bac2e58bcb0c4e2514438893d22c224ec35b8a0b141e01ec047808906e22eb494280cb01fa02d406c802d110e15e40b787ad06ca0ecc09682f50651221e30c8a0b141e046c1d990fc89c718645058a0f092a126420b842b0b5211442ba920f0f5a138c404c3b3104912ae0f9819d15d62f1c2e58bcd0c0e12ac4048bc10a82188449d893d128a3a2c49888711796081c9138bbf01024a640f480cb01fa02d49478bc50016184c0358093008e012c0e38589073e221a947c41924f1489e5758bcd178e181c2e585410c4224f44988bcb040e251443889391232067430e8a0b141e1b149478bc50ace184c2e99227212a2eb494c81e90196398c2dd849909221f943f3807b085e20ec32a810321820b5c3ca528f8c0e2bac2e585410c422514438893b1d161ed493c8417253212540f4807b019603f42628802a18b25440658843016e03f2731c443089e4a3a404cbc7179a181c57585cb1012151c29a8bbf178612a422785190e5a188c49c910f10561f5c5e548098c2e12ac5e38bcd0c0e07cc0ce8aeb0b96282c5078621127624f44a28e8b126221c494a8bc51796081c73180cb133e2efc040800b01fa01ac05a8093008e012c0e3858909de0e7c3d68808933f185c36284290ba6267c24a4e6397962f1c5e68aeb0b964a640f44371828e0dac0bb42078b4e057c91390c480172f140058371040e04fc44e8e6310f6043401f8126933f15c40478089035e267a94acbc7179a181c57585cb0c422514438893d126224ec7458617033a2f2c3da924324c249e45d6811b082e057c94a8bbf01024a640f480cb01fa02d40e384ef073e20263748808a5330edc94bc7d723114a565e38aeb0b962f345e59279082e498408d86070c4224f44989243175a1ed44a2887112763a2c30b8a0b141e1b1424a807b011e022494280cb01fa02d48ef90fd073e2022949c4450a054a46495895289572f1c5e68bc90a9612ac5e087270de62104834528fa4c62f0a946c04b087512ae5e38bcd0c0e2bac2e58bc90a96188449e890b03e612ac5df808117961ab42398443088a2f0c25480e50a354a2e035898f01254a263da91798d5a45e24bbc3d322e22eb2255c61703e612ac5e2842912ee06bc34f44ab978e2f343038aeb0b962f242a58621128a21c449e8931179621043da924324c249e48368bad082e0de4815816d1d76023c0449285019603f405a84aaa50f19d4391528582be282c50783d312e526060b08980a507269c43081d2a5030ecc0e3527fa26219dc33d8824a4fb1d1428e527b8b9649e45e687130f221cb484789390fae443c41552798c061ed484790b7a16e15d293bd1f11d5b1adc7565275a3e21adc49d8620a4e7056401652718fae20b2937c143028a3a3c5a4526d878a073a935c07b02e149a617a8118a4cf19ec21e51a3a34615d28cdc4a90a3123262e287b50c1615e446486b70b36466a932c3c52139498e24f8502a4c3180c3da925f8c4242dc2bc525d82b2046292dc589222a0cb292cc84f1259495e3fa925588c224a2929c6710879230e4618170a4a3089c16a524f844e0d82885c22d221548fe91f87eea49b1ab423a524b8f5a4252876c93121da47e420b92498f5a1622923c22704d149164218874a4871ed484a51cf82ee45848e752418f76189a91fc59708dd47e635687f6a39f24f4313518ba1ba24e431350ed921624c4356846f0b2e1fd2867c49f0a01431684a8baca1871a9413550bf876e42b61138358a13f13442ff4e5f8e6a1402676c215042644c24cfc4ed025e12b401649958a362f0a4c7c047009616124c6c0710b7526263d689878dd2200a4c0c15b005925de30784290b0612ae27784ed0cea12ac39149758daa433a4b9c61d218925be0cc91ce92d306648fc49678c06397a4b2c5c92315257630d90be92b30f2484f420b8cd6082a4a6c65919d925260fb90c2928707d487648f38baa42b210ec1f704390bce0fd82f2844307dc110426f83f209ba211c40b084510962058424884f102c213457b8ac215ea104c1f5041115e62b085788aeb15842ba48df91e6237a488c943122124064a18900921f250c48748499302212243cc98110f1234e4c088d29257263c49548f7931e23da471c98f11c521de4c788769133263c44c4947931e2572437c96f10dd1e764c4879c8b3b26242ce49319312261a497c995125d240e4ca8902821f26540874915932a2452482c99f1261239e4cf890491b3267c46c485391ce214a49bc8e712d124d6473895891ff239c47f44a7926e129a226c937089921ae49b886a90bb24dc42e48d592ce235243dc96710f518d64c68634908726344214933931a2592434c98d10d11e764bb879c926325cc3ce492f92ea1e7231ac9470c6924b64a686349257252431a45e39266178a488c9350bc5241649785e2920724c42f1459d92561672480c92d0b39129e48884a6889b240c226487392021132429c9050899043e439810e8023214c008484d909a0042424c849002148f63eb91cb8332472a901c689044707dc11145838ba6183c2c15145833a07ac0a981e2a12b1f6c84a50cb8aa2480a34fc5670d3d42be020914492fb07e44be4e8f8c3a432a73cc61b215d10e62088438887f104421f47ab8ad61eaa057c201015d04662b681188b13) (ReplayFast.packedGroup 6 0x2f1c2e58627128a21c449e9161121624e4887891903e6067495d878125a22efc0408449179a18649248bcb178243161b8854f175a2f0c90a8445019611c428180fd082e127405a84f288932bac9688bbf0102002c5e386030a46172c313894510e224f4485893b0d6e4aec3ba874b141a282496b85e90c2e2f042ab928f083247c423a84710aea047408f84430892111c3dc8521218a1aba96bcaeb25a22efc040800b178e172c2918bcb25ab498408d92b2a5a7488c0e352d180162f1c301852315d6172c313893b0d6e24e488781f325761e2c3c387811416283c41d861917961f5c1d992d10af21eb4412882d076e25945d6822702be0de41b087e704c6085490752d19076002c5758523178e4aec5e583b30fae18642a88bc30c06172c313894510e224f4498893b122a07cc0ce874b141a282408d811d023e4b3e0e380b5243622f42b9816d0fe54b3603d8496a59705b428185970fe522f607e810501a6033c16d884f117949960cc9264a59301ac04952b58fae4ad2963c14501aa48aa962c19911cd4b0e481888ca57f247c44852bb80162bac95f8bbf0ab6020495d8bcaa583483c2ff52bf83e606745758bc70b962f24005852317961f5c3138939221e4afc2ac9171175a039490a515d9782181430c8aeb0b96282c50783b32582457424b52bb978e002c2918aeb0b96189c49e91611272443c0f9819d01ca4aea8aec6a50d861af43f7920f22b94b065e086b7082e15d495e87ad0ff6207c33b8724a57f153495a8bc2a3cb1eb48f252bd8d6e245430c857523e21eb408d83b3104a071c37480b509994aee1b8921517594ae61db882ea56f166c3f952b58e6a20aa959cbc715d6172c00585230c0e18844a28871127a24c449d8e8b1272443c0f9819d0f6a490c9118bad038e470490a52b1819603f2957c379249d4ab63f282f70f554aae05180c8a553443c87152a78fae25628f4c0cb01aa47a2950c6550e7b12bc39e8518a53f1b2c32c86b10df2251c4a9529d8fae20aa941c96f169106f61b881bd23ed49ee0238092a4d3190c3e8415b82b649a28b6c1990399267e1b881bd212925de1e5928321c5204e86e84ab879202a60cc921680172bac5e381f30b9618740ce84ab0c3202a45df80810a8e267c4bb8bc10c0a45b449c893d128a443c8b0887124922f14005856724662f2c1b88bad242a032c035810301260b5c00a80470096071c2c48813102e206c2ff85170f254926302916d127a4584485893b0d6e151c57580810b96106423a84710aea2f2c8f6c5990fda05da4bbc99f178e02a45df8547095607cc57585cb0e2625dc5e58627177e151c5758081033a172c49c893d128a443c8b0887100160dc45d69215019601ac07e8093016a012c27749778e26151c5758081033a172c301916d127224f44a2910f121645844388bcb06e22eb490a80cb23da03f435280b512ee11d28efc6ad23bd48ce02280c9003a024a4cfcbc9178e02a45df854715d6020425586190b96267c5e28bcb0d5a189c49e8931121645848efc47508e6105c2cc859702e21fbc08d9248933f2f245e380a9177e151c57580810c0645b449e893112164584443cbcb09c7172c356847508e616642cb81710ae61fba054c4ab25462f1c2718bc10c0a2bac2e585410c422514438893d22c224ec35b89151272443c48c80a90d8a2f2c25581f3033a282c50792a7092a01ec047808906e22eb40af899f0922169490a80cb03ba03f405a88870af247c40b791df06ca1fb41ae836120c20bdc1178700a42b057c0f49183876e49c24cfc15f242a398a271c0a9179612ac0f9819d15d62f1c2e58a0b141e267c5e28603244e188427189390b4e443c950860315d6172c9138621128a21c449d86b70e261b1430c91ed00f6125420b929d24f617e416b918309e1489e30187130c322bac2e58a0b141e14d45e184a9089e146427587410c4610ac907893b0d6e4a72271c6030e261b140ce861d15d6172c310893b127a1adc8b084e300f60dc45d6815f23da48560659232a3db180c57585cb0c422514438810301fa0b5c05a927b12ef105c27740a9895607cc91380a9254520763d6921481532f045e38bc90a962bac2e5862712761adc48a8939221e246430c819d0c3a282c50792a725521b0c35e920f253e2074249859f0b4e17fc4bb81e90152145c41f906b01ca47b228bd0c10a2e12ca8fbc36b23ed20765058a0f241e1a945e38bc90a962bac2e58bcb0c4e24f48b089311272443c30c819d0c3a01ec12f824b06e22eb40af897706c216ac3e987e50bfe1fbc41f86550db21eb440e52a9978e2f242a58aeb0b962f2c313894510e224f48b08939221e24640ce849500f6023c0448371175a057c95484910b4a25dc0f480cb01fa02d4443822702de0d941b052a99cc64a8606592a0a54f2f04302861915d6172c20b91f102360ecc0e380b500a2421c85880c9093a2f0c05092a5889e146a913c4ab244e4a8e5e2929b8ba646c2913cbc71792152c57585cb0c4e24ec35b8939221e2464255861903e6067430e8a0b141e180c913929b0d861af4907929d253e124c2cf85a70bfe12742548bc32542032c39a8504a54325dc0f4529f8c3a110c2d4844f0bfe2f0c24e8e5ea53b186420b91f10aea046c3d683b3038e139c412529b978e180c30c85cb092a105c8f885750236)))) (q (q (ReplayFast.packedGroup 6 0x4ada504c5e10399221e36a87248fd71ed430185bf00161884930893d023624c40c6818b0b5a16cc2db836523c61fca2bbc1330015138e037826283c70204271400b95d62f2c5068577027e078c00591968aef2f1c0f18a09110e2f142bb8bcb0bb21fac29185410a6a2f045e1922721521f5c0ce80cb12b22d223f5cbcb0c062824310893b0d6e4aec5e585770b4e180c0f18a09110e186400592d50af247c43d684170766465c09d81c5244a03240508e8f252915de3018577033a2d244b48bca8aef078c50488870aee148c2a38541177e489c5e04577a5aa180c2b08aeb03c6282430c800b0c4224e449d893d0d6e45842bc91f10f5a105c5e583b3232e04ec0e28577177e49bc2cd87eb02e515de575860303c62824310893d179624ec35b857922c2242c4438619010215dc3f69174a4df2bac0f18a09110e186400586c5244a0324050926f125205c422192cca44b1c4c2a984eb0bf22092504ca0915d539fe20c86091cfe47c28efd1c90af1221e5e4922503c618645758bc7110e2f2c313893d1262242c8b09299177e02048ef5299910e4a6c0f15285a2ca1882443cbc7179248945e286030c4224e488788870b462f2c2ec9299250a156495d81e3076618640059197038a013406480a11cf21f5c8aec72d1055221e5e38aeb179248943018621127a4584485893122ba2efc0408886a5ab078c005811b232d45765e386031796457495dc19d252b25a45a4515d97922f1c57592250c06188449d86b725324a142ac844f03c62f2c1d9893d22c224c430c800b232e071408d804d0af20324050926f02e205cc03d87eb107e4572942d29903c62f249128bc70766180c310893b0d6e24e486e861900164a548cb81c5023613842bc87ad25094a665e49225001620fc7d4529595d6065c0ce8b49028a4aea941c0510879487690e88029203051c3f18901134e20aa924c6b71d1649220f1c1e3244a2f245e385230a8e150429a8bbf17822f0c22784a90e8a1462912c54b178d078e57581e3141317445e5441d8a02465441541e3979a078c5e28a09178e10745df8aeb0c0e188449d893d1d16242c8b08bcb141a184c0058aeb027e47b49124a0d833a4a0a504c1e3178a2f345758081177e10765e386070c4224ec74586070ba6184c005813f0ae21a7c8a884310f5a488c20e81c2917b038474748178142032220ec1c9034203220f1cbcd102e4a645df81e325aa2d240ce92cb0e96182c0058aeb141a28245e386211276251435b88710aea15e420e8419023604745e08617252a07042a780b5117a2f0a94cc1e325aa2d240ce92cb0c162bac5e386211276251435b8e8b10e215e408d811d023e488c94c52d5979625bc57552998e96002c5068a09038606fc2f480b5117a03f45e180cb040f154495241e38c16002c5758bc70c4224f449892d5169206745e582072532078a96ac60b15d602045df92cb17961b1403d862124f2498449c893d082e05b486e8919126212543f985510b2e4b1c5e152cb8f6a2f2a40bcbcd00162bac40b8bcb0f6a267c5d692cb25a70674967c15f07a6078a965caeb25062f2a461c8c30af14aee8f481cca503242c238517588ea11cc2b99174a493182c2bc92230236070c30b8bc1242b1bcc4014817902e2f1a862c31b062a070a40bcbcd0c16002c5758621127a24c45e5884124c2490c0b68bad06f23df2224c16d0af1002e5e38aeb08922efc2e7800b0a46189c5e5881703e606748628bc515d611245df85cf0102002c2918939127a2514887916110e20dc45d69215019603f405a8619027e4a02862cbc71796205c30c8aeb08922efc2e780812576002c29186030c4249240f98939127a25145e0819d1232443c485916110e21c4c8624817979a2f1c40b8bc515d611245df85cf0102002c29186070c4207cc49c893d128a0674887916110e22f2c1b88bad242a032c07e80b5027e173c3038621127a4584485893b1d16184c0e3922323db173c3d68589082e11d48f68470a54716640bb481795d611245df85cf17962f1c94788170c2e2f0240bcaeb08922efc2e780810016148c96a450f8bf213ca224c50f25462f2c95d800b0a1e18645e38aeb0b96148c2a98bc10c0a188449d86b70d8a11245058a0f102e15e43d683b3104e207c410876d241e11444b28bad256708bc3f386a2902f4aec00581f30a1e2f2c3eb8619178e2bac2e585230aa62f043028621128a21c449e8931127624542a88bc3033a1d2c5068a090236047408f83b3259d143e95d800b178e2bac2e585230aa62f043028621127a24c449d8e8b1272443c48c85511786127c0f9819d0d8a11245e6850f0c262f145e592430f6a205a287cbcd2576002c5e38aeb0b96148c2a98bc10c0a188449e893112763a2c49c910f123215445e1849f03e6067436284491796143c5e285670ba6161c84a8817975a485406585050e5a200c17286e90f1d143e95d800b178e2bac2e585230aa62f043028621127a24c449c910f123215445e1849f03e6067492192610f6a2eb408d92152566032c96544cf816a4b4a224c00b0a462bac5e381f30b96189c30e819d127224f44a2910f22c221c42248bc510762f2c96b8bbf01020dc45d69215019603f405a813f0c26159c0e3880f102e17fc2c4850f099e155a96bc83b08924a8a968c04b01251126005852315d6) (q (ReplayFast.packedGroup 6 0x5c408d8573065a084c10a89950e4e2f7c67686f320b926564ca82571d764b947584995a5da4b9a225c54b211e24e486e891925d2051449d86b70c162654352844aa2db1eb4847893d22c205cc8159025023615cc400832d205240bc109821509b244c25d8d21517624bc48b652ef976e07b40a38b5317ee1ed484a8983130a437474592ef242a032c06a8bdb21522f92978c0cb01aa42a45d952eba42a2f7c97592ef878a074a973c4970922022404792e6a58f1cc49218be983da2d5a504d1710e6307b45a3444b8a96423c49c90dd12324ba449f896d12761adc48a860b00f601fc0b691f1082e124c2258bdf0de628243b3444b9446287c22e84b50a9a108c5f484e501aa4b1c22581cd125a17843988504a5cf288451286170a9a43f49738be8a5db288451291310c2e4b9424c808921fa02d407e92eb819603548548be8a5cb185c26d854d038e4b945f4499580f605b44ca52e98886113c9638be8a5cf02d406a80fca5cb065c971c0d503994b863a58836868b24f48b08939118e051c0b98177023601ec194826905e2086c1a252dd85c6100295dc3cd0801486e90d8aef0b962fb290dc5c50b7e2bc2504c0f501de282426551e3a0f6468e47f88a0979b3ff42b98f24979719dc21e4bc7829a49925e1c01301cd244e26588e712252f063f18bbf8b3a268a505c387031d237e1cc88df1335133e8a1862288570e1c0c5400b801610ac89e84ce8b0f24c43f944cf979a2f2c5e38607099e2efc2e38623127a242c498893921ba002c21585d50ace161c8f185472576282a507d283038d282e005842b026a175430991510b0a19ec20b8bc7177e171c5e085671416283c0c8807b0116021423890bb087a110c2228bc30c36153c25485bb0a3217fc3cf90c10ff9133e5e3860717961724311893b127a24547458931178e1724005809117821b14303842b0baa159c5058a0f026a184c34f8587082e10c48f191a3032212640aa921b2176133a5e4c44f0a312f065e0842b227a002a5e0c00b085604d45e38bc9179a181c005842b0baa184c2c29151082e1eb45e585c925ba2f042b88bbf0a8a187c356893d25bf24c4485923ea5bb181c29f862112763a2c90a52db93324b668a18624a5ab127c47352cb80a210ea944c5b9031d49d62fd84f0a44f19ec21f457781aa0742215c5770855489630185bf0a72106493a4ead9d5a15e25e2c43f0cee13c2575c1e908eb036406f802c885710ac5df8bc7178a180c2df800b244a2bac5e085390832188449d893d0d6e242c2ba8bcb2512062c03d84750fda022c21d8f78975b186495e4aeb88562efc5e38547244e48945e38bc50c0616fc0058621127a24c45d68bcb23c6062c045808515d52eb69138615175a1c4c91287ad257b465c1d9920aa5130e1c005522788562efc5e38bc50c0616fc5e69289178214e420c862112761adc913528988562efc5e38547179a48945e38bc50c0616fc0058621127624f4745893125962f2c8f1818b011602145e68a0b141e488c924526f8a9e12a493e52498c2e48ae85d81c2a44f4b2c2ba51eb8a1e2092852c54f2149478e00583650fe61f6c9154bad8aee2f1c5e2842b177e2f245e58bad0c06187c49e890b12621ab48f192250a8a16fc005818b00f611d423991eb0b2e1fbc3d683b3232e17f441f8820a3df08a403c51e98dd21d9a5d6c6030c3e24f449885bf1759478e9128bc708562efc5e48545178a180c2df800b179a187c49e893117961ab43da92611cc61fdc08d807b06ca062a8d1c5a30b6e064289bc7e31059440e06580ef226e14825d6c00b06ca0e048c287db1759398e485893125112d2630c87130aa602fc8814aeb9416283c96a442b80162f1c924809108551fae19290d1065910ae5e2800b0d8a1fac099842a932b4b648f8442b8016175c215818d0b6e054c24c8b490aa626545e0442b8c32002c2eb86030b7e282c50781eb169226545e0855323d2126424a85af089e11442158bc3241e14d43108aeb141b247c49f49958a8216fc30186211272246486e89950aa22f0c24f80d5244e140a4cac5410b7e180c31089391232398c86e893b0016175c5058a0f0926126420b86710d72483c95e926f0bf6032c06a89948fd7002c5e28bcd141a04cc00585d72346148c3f58bcaa347180c2df8bcb0f6a002c2eb818b031a0d942d685b30b6e478c24987f3082e468a506c00b0bae180c2df81eb169228345e085410c4224e449e891912622f2c3da9279082e398c24984970aa21a945e187ef01aa127c2cb85029cc7113c8f78e62a5b3105c24b4a0d8016175c2df8553141a14d45e1844f0926105c93c8bca941b002c0f58b4923d2154c2eb86030b7e188449c893d21ba2464498857717961ed493c84170926113c5068bc2a5af084c01652499792002c2eb8bc7178a180c2df8a0b141e152c91286210aee24e486e924925760634046808725ab42ec8cb52bb8016055c0a98bad16924a661e28199211149265e38bc50b7e2f242a58603244a2f2c310893b0016175c5058a0f179a1ed43f5808d010e42ec924523b82aa48ea912c00b03d648945a452958d4a1fba937c00b257a065c0e68143029a42f4915c37b175948969128bc4a44f16648b65225978e2f2c8dfc60312d12bae24a8499085a110c2d48453217646fc2814a0d8b6e110c85e922b06ca) (ReplayFast.packedGroup 6 0x7042c280a100a200b20dfc1bf0bda0722030c5df093e1284494892d00c211329b3d00501ea3bba9b2c6b126c724d44504f57833a185c0e14f499eae3d6c1c88f48a6c3169c2db84968e671ccc844535f89ae08829aec7e323113ab63018eaca6b71f8c1a1535983da4d52942c6030b7e4a1292ec0c10059068e0d1925ca6ab18649aa535782b242329aac3ad033a070a40cc8190c454d4e30a93518e3e208a9a7c85d12ad4d3628a8558a50b15049424505893e14129a5c715104549ce0ae92729cbf14ec24f84451cbd47263da91c8a6931bcc403534781ca07928e4d1c90ae94d160cf84b30bfd4d0e8778862a6831c5415141638222058a998c5c926614cfe38a829aa67b031c15150a1828a428490b533b80aa44c299cc7e316054cde46589a322e14cd64189333a2361882998c5c30ba22cca997c6090af14cb634b86950b754c9e993851aa657180c2bc5329a6522cdc2e485d10b9a2c6a994c5bf0b8a170458d4b37966e172c662532785961462992c9150995275633789d4a6471534276532183f2082a98fc209037306e41d1531d8e261c54064531b8fc64bc69788620a2cb459483f5319828e05ca98bc41923e14c56914882ca6271fcc988c7bb0c414c3e2ee909ca61b0ba415151df8b861ed430591dea617051c8dd5309a12a4c1e7bb9170a60b1f6c9149170a6073b0472c80f51df14c06227855109314bfe2a58624a5fb0efc0a6915907c14bee218813d0d3d4be63e5881ea5ef215437c52f5a22209ba4bac821103e17e43fc871312e94bc64ce8938a5d7185438984ea92eb25d428c52dd8f6a1fca923c37d25b948c61719246a2b702ac01649d58cda207a4e9c0e50a4100464a7807d002124be0728be288971b6c8ad41e383c6002c49781ed0896274c5a78af093a707b44ea81ed13a62d444b78bf093a70eb40f689d317d30ddc39849d38c062d544b48bfa8e630f348e3444b83da486c2258bf515e22d4c5db81450fc60f2c5fb836b0956223c8b088cb06e20d1c03d808104360bbc1c18bd30d8a09a2225c1ed08962bbc56991a515d1112e0f6873116a2112c5da47318c06274c5f489650e61274e1d689d3106a423c49c90dd07060bbc9188400a5d31eb44989094a5cf0d0c5f3c8c71101275e2a08547179d274e0a286030ac22ee43f183cb09560664446888f21ba2184481859d1272269c24e8443217e20cc29185350e5a14645f3494b882a17fa497d21b03c6002c0f6892f15de252c578492f801607b45a7800b03da4b9c5a88b5913a6275c5f485610c061ed493c87d7211e467c8c48939127624f488786b71d1624c4415857910061fcc3f786630d9605a4341892908be0e2c358892f25214b9e0a2872f247a2fc296bc935002149969368622a487490c3dd908ea37f181c8fe5129928a21c408150bf8c061882399d129211d078e0058fb50016078c577860325cd0ff63eb87ee83c7002c1fe81ed210624e486e8733210624f48b0890b126224e486e90bf03c64bd285fc1ed127243742558b4a83c7152c0f141bd81021ab40de4a09846200b21fec00b07fa3ed40f689d5070607b485f8a0925ee2d42504c5a70b4a423c49c910f14121f5c41683b7249d28268478939221e46fc50450bfa10624e486e92f487fb002c1fe8fb595e207b45a7cb5313b305140cc83c925e24272225c1450fc649921fec00b08960e0c90d800b03da0ff44eacaef12972b4c397c60323f90ff600581ed07fa420c49c90dd0e5e1cca495c7d70fe51cbe974908312761adc2b086030af215d42059083128a21c449e89311272443c86e854b03da117497a92f70e5e1f5c17890bf105921ce11382628e5f443c4e987d70fde1fcc482882b0d521a9c0b681690e5e1cd43aa8103125224ac032887287fb002c97481ed210624e486e83fd0e6712ac5a843fd80160eb48418939221e437497a92f70fae4bac3eb800b03da275c4e989d913aa1edc3d8832f075a1ffc1fe83ef10561cb4399872f0e6a24ac4a5894f169e089c45288e511420d6416782d510fa0e8c10482f50156038c96b8fb4a5ef420c4098938a5eb12ac5f446c38d7a1b0c32a52e983da420c49c910f25f24ba4841893d126224e486e92f7212a4bd297ccbb521c62d42974c3ad0a96420c3d6893d22c224c449c90dd0c324ba441085fd25ee15843d6814725ea0dac3ed91f706e240ac0b989290d4a01ec08d8443092e0cb40e384db19d94ba61d69083127243741fe92e925ef12ac39852e98f5a24e497492f5a21e438c5f452f399da0cb2978c7d717ed4bbe33a86d50ca9112e005838308962bbc1d38bed210624e488792e117e24bb63eb92eb976220b2225c00b08962bdc5fc908f127243740f684ab16b14ba649e893106d61f6c8fb86a50689112e305800b08962bc4973c1ed15a647f60cc91fca5cb24b42728422a4db4aa449c51a5829a423c49c90dd033249b2225c00b0706112c1d392e1079a469420052c7856e14628d2c2e3001545b600a916c801f003c0bb516d8c2e02fc87e4bdf8fae46925d8c3b725b9265610980588897182c00592ef0016423c49e8931258e423c49d8e8b12724374970860b0016486c1c1814508962ec4305908f1276051449e89311d1624e486e924325d5112e1d38145211e2514438893d22c224e448c90dd0a961d2c3d687b50f661ee4974916d0896))) (q (ReplayFast.packedGroup 6 0xf5c41f4cdf8c360b6c3ab8d130ab6156426c845d096a3444021842299b319a468c8d1d102a20da27ec6691a32197c68a866b1a2200d401f8cd91a1233fa146c5af0b6216cc2d084fd1a1e0a3413c82a71a190a361408d0f051a225c88884fd19be35e46bb88af1b0e34bc15b8e209b0f0ad41598d389aef35dc6a24d799b6e0ad46e54d77813609bc36793e90522387a66fc28d112e444488f8cdf0da225f413780071b0635166a282b3055a348a6a2cd2f055e365a687c4fd050208446858dd91a8a0a6c6d48d0f112e447c8888d771bca0b1c1658d91115e34a26bbc6d112fa09bc6948007058a360c6c84d4589fa37646858281050a378c332820919af225c88f82bf05720b046948d911bca27760318d82905301bc016479d8a4e4bc227ec2811a8a13f413c828d112e447c1e382a50552341467e873980c6087227ecd450502342c1428de30cca082444b911f09fa36441e3887d043a1a340318de5058634a227ec2851bc619941048897114221540fa861b0c3a0af415d8de51a52089c27e83c9078e2d8227ec4fd01aa335c6eb838b071e1b2c30e83c710521ce439a89dd0c6a1be437b860d10021e742f14d4585ba375c1c68da89a1f07d42d785b10b661684105884707d6343c01f8de709ce126c6a24d7385da20da146c1f50416211c1048035007e197c3348665051a353c1488d1119b233fc6848d189a9f33d46a78e431c4e34262c093c29a07360c6ca4cdf85c20b7c30d8d090522371c33286cb0412228442a8cdf0dfa1bdc25a874f0ab236fa66fc7ff107a374a14bc06304410a3671c82911a290a061088d03050235cc14b8cdf1b0e4fdc6ba828d056a35dc6bc53f79b0a0b5c14d83a507624fdc9fe4d858d26186c36a87690e91337e66f82df1b0a35eca008d529b0b1cb430d861d076e361266fcd7319be35eca028d75051a0e346bc54058e5a186c30e82d71b0b0b4c1678d6f814201d40734cdf9ae6337c1d78d850535337e1568cdf0d1a35ba9fec83d1b1536166c5877b107d360e3468220852f08441408d731a06360c6c2829727fa354c6bc94011aed500e3a593caa8030fbc6c553ff8e1619529fec2111b0a362c41d93fb8e2a20fa9fac0a101cd360e6c186e927ea0ebc6bc53f986f221ca9facd73073e0a6c6bb82b519be1a0c6c34d77871a35ea66fc2ad056a0acc6b78d871a42437c471c8d112f90a061088d030c3a0a0414282791af236146ba827319be238c1eb83db07be354c6bd8d7707aa36261bd81f291c70a146c28d830cb209e46ba875b0502186c16d88bb1172215c453894711c636246c387910d961a0c37c86b1096a473622e85569b130b0c15e8d211ade35f603186890441238e6c28d791b161d6c16d88b911c620dc3ff83a299bf080430e8cdf1ade0af415c82bb0d32361c6bd8d210d961d441ed82db1b1622dc4998d7d0e7613e46c0878707920f1c1138b669afb0b6c45c89470c524f5489584b50ffe20046c4866f106e1e1c6c084bb1afa104402891cd2261337e9fa8cdf1a414fde3b88d8aa7eb029430d861d057e0b0c6bd8d8707b61d4434682db1176229c110805b01cd337e30d80ef01e6337c6c0848f0ab61e1c6c553f38be217940e353f181424faa9f3c6250c4e176c2c68502a17f16fc85f4e1fa7ce387a693c0ef1a4d4fbe11086b127db24d445553eb80d6039a9f4c5af0b6216cc2d08d0b1a2e0ad468653e79c820b1c6d043418dda09ba19fc3410b360cfa9f2c3270b020c929f1c03520f54f8633293d927bf43c437c53dd8d064f6e32f936527b300ec83d53d7890644529eac6290c5a1be29e9c09904dd4f460f881bea79f035429a918b03a14f36222852d0a054f2e36a8720a7931d049e3c4550a311c3e30784a90a9e1c3c21a84eaa78b036c85a52c18c2a4b029e1c4890ce2012c21f53c18b8e14b431053bf8b8e189a87dc65921f545a62c6859922d218829dec617018e071a96fc5cd0d5a4b7a280c5330e6a4eec415858f0b2e18845068500a77726944d3891f228614042c68620a773012c338848908794ede36d867904fe1c927bbc7d71eed4ed609a8584a76725b449f53b188ba1b1a9d7c6770cf6207a9d6c32d2757044c17d53a995761ab453c53a789c215629d2c38305d21002472c8e5274743bc83d4fe387223f8a92fc5bf24bd4e864388944815f02bc2ff5311a6221fd29cfc08b273b0214016539b8d2a1fa299cc7d726714e66248825f0925079e0f681e6a72f172431153958bb61882980c6c526014e4e2d383d121194e463028620a71f181429f8620a71b038406d802ca71703bc77f5389857609929c3c5cb0a8e0204313916306e14e1649e907ea7071034343844d2703255c358537f8aae4df63cb85150f1d4a4694886b0a6f707fc0fe8264a6f3014c02b8584a61f184c8a75265829a1f6c2e483cb24834c3c93251858a46189a40ec93122c220722c1c5c90a8a49048c245718ba6160c2b887ad02364c2a992d32512754dde2e88172837b17440de481d8ba2425440e8172a6171f6c9855375a132208a8bec0ef1e1904f69ab81c9211a06740f2813d02ba45f29b9c22b0d453dde3f98f7710554dc6258802ca6df174c2b8536d8db212ca9b5c5d309314da608c802c925b0134028858483cf06740e241a5a6ae079c0f2815d03490726309908d26ae06742d3815d03ca) (q (ReplayFast.packedGroup 6 0x1562689cd291a6a34e4673c75505b5336e1258ce71a5203d466d4ce781d603a46734d1184c6361416a4d0f89ae277266eccdd1bae0f646ea4d0987b2357a682c203044e08a49d5864f0059340e67e8d6299ff0e4c4734ce1875e0a0405a8ce119fb17c42f28cf3038d33de6ba8ddf1bc2377423193dc99eb37fc1ef8dea99e71874674c13303e5339630e83d499c30a041d785e50be202d40e24cd99ac2356c1ef8d5e8e7320ec71145558b6216cc30e83d5058a0d7a27ec05f1b050fae1ea82ad06bd0cee19a887c85030ebc140428d813609ba140c28104220a3416b84fd07d600d442388971132447c45c873906760a8c68b8d850aaa345219dc21105020a3427e83eb006a211c44b911f113222e439c8285014a0cea32bc05f04450cee30d85ef0c3a179407780fb0cae039c16182bb057e016c7078da31c42087419d833507b637bc6fc82db06061d2c41288371c8d195e69c8d330cae0b6c1eb8d3d0eea20fa39cc2d703ea0a6c14c873919c233646c28ce501de34d486c8d2299cb03ec1658ce50e961db416d8e1b07b6381a672c61d0c360284073805b0daa1d2434082211226367266cc61b0c3a383c6d1805f043a0cbc1c68e2107aa0f5c16d80fb0e963362670c61b0c3a35bc67080ef1a71338630d86d50d3a1d243b680ef01f634ca39ccdcb1b0a370c86c8d8f0592349a1f5c4fd051a0b5c140821107d60a6c14c87391b96383c67b88c51a7222bc6d1861b0c3a092c71d865f0412226445c8391071a37bc710835107aa0f5c16d874b0ebe33669d38e30918b186c30e93f08e73186c30e8d850e72370c67988c527e234d2462cd851c1222bc6cf82c7071a387239cc65f0412226445c873919ca33a44628cdb115e33841c682c719d52316462874b0ebe0014489c4e12699231616d83db059633aa39cc65f0412226445c861b0c3a1ce448993f10cbe082444c88b91a06231416d49138c3613843b68558918b1d7c6df8d33115e367239cc6d50c360b2434e87490e961db468182da87d713f414083eb050a345c6c28d150cbe082444b911f0aab155415e8d048aab1a241108063058633f21f5c4fd051a0a041f588991172186c2aa82db0e960fac44b911f0cae33dc720875b0eba38ec718848f0ab5195e3a5861b0dc20af43a482c30d021a4c32b875b1a6e0a5c6d046579b3e0a5c69a45558aaa0f5c30e865707d60f7c44b8d0f19b2447c15f83d5058234e419787388caf383c1608e008aab0f5c30e83db19ba33fc67444fd851a0a0430d861d09fa34242aa8285014a195c48982db118a039c15f806b19d60f6c67448c585020a3427e8d090aaa0a1432b891305b60f5c30e88c51a2633d41ed8cdd19ff33fc6b04cf592260b6c1eb8cf51a21344e1eb8ce907b633d61ef8d0e92271d444898cf49a23365415c8e00918b231426b83ea9a1f187466c82b907aa364c6c48d5499b318746b18ceb19fe37ca462c72d05ae187410d868d13ba21f416a8d37065e1d4446243eb83ea082c423820907d600fc32f866519b1340e6818d2d01e6381a681c3d70c3a0f7c68180f31a3e33fc6954d038c3a359c6fb8cff830a07ca489c61b0e961d443aa89130ab6123c71c4cf9835e0c9266ec3db07ba37c232bc2851a12195c48982db01de03ec6998e0707b60afc70d49138eae1d447164657814a0a14684865708ba35040638035108e228442a8897223e186c30e85590e960b6c07789130cca1b2c37b87ff19ba34b407382bb00b6340a66ec3d707b620ec69e82bf1c45244e71c87871c89195e063861b0aad1556140828d09fa0b5c108829b0cae225c44f911f2222139466e85551226186c30e8d0f01de03ec69980a101ce016c03a8d831b3933c6368826e922701ec30d85af0b42124c24b84e10efa15622aaccf9008619ac3748d090aaa11746a089128aab33fc2118d110eae15542708cf09a2333fc30d8d0f19e214c42a38cb90e2e326a687c61b09c2155a678c61b0c3a33c267fc61b0c3a12d42ab8cf10c361504295853d1901155630d861d0e961d5c2aa8cf19b7e33c4368897d04de34cc04a93ea922733e422e8425084615843048cff0da209bc04f809d1a1e1d5c4894d0f8b5e168448985230922186c2a0852b0d8a32e267fcdb319ca370c2478dbf0eae0b6c1ef825f1b5d33e668886d11b75337632b805109ce19dc8a4843d08ba33e46a08cdc8caf211c32b820899bb19dc02884e7087a33fc3689149112e2274888887b04de000c687813f19b933e622e8d4119fe1b4401a8cf90dda211a67fcdc31a2633fa6a0c65f0eaa1a0c9b2820899f3117401a8847113a228443d893519f2197c698c7551a331a0c3584cf999f2370c689c48101f636fa67cc56f19f203ec09f8d4d0902352a688cdbb1c0625f4137838d1a62001c70b8d83058a3662687c05109ce452421e856f19f233fe67284891b8533e6137800d024d195e334865f0cd6195c0178035007e33fc67c8e031a9238a418783911bd933e6273843d19ba126c71e93b919f1337666e84891a9934260fa88bb116e43bc888820b108e08240018035007e195c315865f0cd2199466c828504de33fe6dd8d411b9e139c2c0933a99b3353c71c44fd851a0b5c1408211054633643a5934119fe22ec877884709fa082267fc2db1a3a337e1eb883a99b33364104889f1132139445c8d1d19be) (ReplayFast.packedGroup 6 0x4cc1c3818b035b01140d64ddf833e080c17d864f21751fde2b0860912051fc63f8858f0fed37763a28bc89bb3443c6cb48318fae1cd441891950a09357e2e18d5e835b06b406482111baf0cb419287a305f5375606e8e789ba7276c4ef802c9b9f2804501802c9b970554043818c9b8f02442154dc3826a43fa505c133141533be1de83a119dd045e1d99197025a045c0e24dbf827e070a677c7d70c121ed46774dbb8de62d526dbc60d083247226d9d10f24e136be30493169b530574088802c9b4b18349a4499f8ba2267a6d1c5c7251d25de0a689769b43170473f4d9f8b8e47e2699c6db1a6534be1c18d2e9b3b180c92f4d998cbe082259bd331166d24162df927890a717448fb43718ba20dc2087c565021d158e2b18904894f103c253440d881a214a226c40d0899343633d8d0c841712c49e241f583ea082a6cbc3bd24e1365639a882e9a9b0f0c89348dd8732237446d8861134235326c9c51f0a3a115c9b84d91833a07ac0e1461f8c3e151449f896d0ecd363e86e8e830332165447345178bfe02b428b49938fae264a456c1eb1159362e19683250f461f426c4c4111b0f184c09f85849b0b127c9e64d7b87424d226bccf5d07b20f6c7ac4d778c3207126bac38507fd35be4d08e8b1005351e3098d469adb0edc1ff4d69874a101a6b1c4111a8d35863fe85fe9abf1ed468e4d5d8c3204fc3e692bc9ab704cc0df4d59a0c23ffc3a890629aab1f5c9784d538bfa208a6a8d3a9156d353e16f92ba9a9b0664460c3c91181352e2eb841108261b1484b4577879215da6a4c411082a4baa6a3c5d5276935163028527093e4c9485f4d3d8e2a0ec440f4d398c261612699c27b0e4934be10882e904d534b61b693769a5308441934d1f8962146a68ec60b243a15e2686c581087d1b7634986dd0ca9342e2e492609a13446c8b84d038d4a4fe2680d18b03a533f62e493ce99ef174498391f699eb07c40f14cf380a219dc8a4473f8e861cfc32a4ceb844e0d7a66fc61b274d336630d8e371c8a4e9c68e4307860e0a0400543eb83ee43621b1c4d720f50c1e30e83d707d60f541bc861d07ae0fac1ea8227060e0d8c15982e519b220fc6b64cd987ae16cc30e85a119e607cc0c8824f107e369469e8dd3115e362a1b1c3070b6616c430e83d707d60f54113835f06c6168467a8cd919e607cc0c88d2905a234ac2aa93f9061a34ca183c61d07ae0fac1ea85b30b62089c1af82f504060d8c1838281014a0a9c13a8cd90c960c1c1eb85b30c3a168467981f303223376022939c8e7318148fe45558ed620fa1f5c36307ae16c42d983eb1c02344c39c924e87d70fac2aa8d091ac515561f583d70e72358a1f5c3d70c3a0fac2aa473986f2344a2aac36307ae16c42d9861d0b4215540f98cf302ca064439c8d1310f3090c1b0473986c615542d885b3048609741b08e1d049e351c6bd832d064a00fc3d182fb0cbe041c83d85af9d5e04822aaccdd19bd0d8e18381b507660f5c67b430786c60c1c1de85551a3e34046b182b319b2357c15f82cb058a35646b48d550da21a349e988b121de229c470887d1aa60ccc1828d5c8aab0ef418383d70b5e16c42d9861d0b42155439c81f319e60acc15482b71a8a05946868d471b6e388401c80990da209bc45888a710f204840048d828e73352418383d70e7115566a483bd06c60c1c1eb85550e7334e469e45558e72376468583b3057e36a404c85548e730f5c30d861d19d601ac07383b3012a02ac39c855587ae0b2c2aa83051076374c6c58d1d1c8e00ec42386d1068133ae1eb8ceb0c3a0f542aa8351060a0982675c5af0b6216cc2d08d0d01ea33aa66fce011bb20f7c6f9436386f20d8c66f83bd07ae0ecc39c4cdf86c60f5c6898d0286c70f5c1b143eb870e07ca183c3d7060e20ec69783d719f90c1e18383d706f234b41b1c61d06f20f52183cd2f19be0fac67a836307ae16c42d9861d07aa089c1af8307065e0c1418483511a3a35447248d8b1b4a00e4334907b00c6135c10e43eb9a5e337c1b183d70c3a352c1ea83eb06a20a9c6c58dd3115e36926a5cd4b27e60c2c1f54d4b860a0faa66fccdf1a9234ba67ec3b319f90fae2d885b30c3a0faa6a4c3d719f934e61d9883a99bf0ecc66f436387ae33f41d9883b1c460f5c689822706c534de42e889e9a6b19043924d338bde1794412883a9a5f0f5c2f885e5038a0ecc67b4d2d9a26388a280c49f0a0134ae3b8883e9a53231467e4d2780de01ac1684cf599ea3852691c0bd005928261388a089a4309cc14d4d1790424fec4124d15843e0a6a689c3c7077a18741e48b5a86c716c42d9836305fa0d82376c97d0dda41ea688c6cf04dd33de41d8d6c99c31b4497a4cd78d961be2140c3af050202d467082df19ae336e108829899af338416f83af050209c466d8211070633dc6ba8dd919ae238267bcd1319ee3442689c61b0c3a03ac69780f501ce01ac6754cf7857e0fbc67b4d1187fe354c15f82b90582238468f8d551a1e35a267bc0eb1a792f1e3f18bc699b70edc1388ce105be0a04108838319ee336c6ba80eb1a4133de30d861d05764fac1304cdb8502238444c88b9113e219401d83af19c20b7c1c193a5042202d498683d71a220af466d826b1a2603ac6f28d151bc21a0c3a587170e221e049ed8cf708ba012c21e4d15812e186c0768ddf223a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f1c20b819d02b618145318a5f0c3a188c49d8541122a002c1d781c7016a02f485884c7005a316c24e845301c217fc4ae87fc8af302ac0af815918d217243028b11033a12d42bc8c710c320ecc0e380b50c4625142a088711b5207a406580a101fa0de46ce87ad065a013c10880c89b3b31a42e48623127a24c46ce816d125536a62e48d55876e35522bcc0ab02b21ed42b78c690b9218145888623120a24ec49e89450a823a2c49888711a16002c1d7892b0ffe0d940b682110fd6200c262810505ae4fe20acc3cf02b215e459d8c31191a17441b58da902360f3c618813f1986182498b91ff124136a61e78c310fb607b40ce935519a236dc7ae8cc28af336a48318579027e43626d4d0630af236a2831c3a70af2418c0f6819d0386184c86ccb35270e3222831c1ed079e06746158f5d8c26264e1d381c28af30f3c2bc811b244a2c7486c8c148af3172430283cf03da4d542bc89931fc21ed49c38b4293270f3c0f693550af232549218b1c8af315bc2e4860520c61ed461c4159879e056459d8c310ba20dac2bc8cc3027e184c0f6819d26aa44040e18cd10f5a0e7c30689928af30f3c61887db06d62ad455b81ed074e15e47ae813b19a218640f383d11a4515e61e78c31074e07b49aa8cd10f6a42544c1910f106e49c41db840505be2fd20acc57902b236a408d85c9027e2cd41b59149828e45926d4c3cf027e30aa0acc57902b21eb41e79101166a30ac1b581ed26aa0e0c41b8f7c8af305643da83a70af204ec6d491278b92447630285411a12188286cc36b028e4a126d4c5c90c0a0f3c0f68a3d147e30e430c81e70fae348c1db854125e1348e0ce8da9211915e61d381590f6a0f3c0f6935518722d0c1b581470ade1eb425a92850ae60e0c9798f7882b30f3c0ac85791a4536a60f280a11b51348e1e781ed033a0e9c0e1811b027e2cd4615836b261515e63098b351a4630aa0acc5c90c0a05649ac811b0af21adc49d8cdc82b30f3c0ac8b431872348e84a898b228641fa4e3ca3d147e00b20acc5c90c0a0f3c0f68623120a24ec20b86b72366046c86c815d02b218142e48623127a24c41d381bf0b9244743ed90950fde271c4e486a526c22bcc0228d22a23b28f451f8bb91c1e348a86cc939221e07b48c1908ca037348c0054bb187020642055c0ab16ee38e463449f7875e002a055c0ab1762406c4fb8ba0a16f07c4099918c93ef17244fd89f703e2183425a8133074e0e149e8818b008a38ec5cd87b51fc2385c5c250978cee4cea831cc2b1fc2305280dc1f10ffe12d409983a727a2406c90c91770bae4b2c41b855d0e72330c646853d20c3106482b487990f20ffa80dc3a702664f440f883850316011430687ff096a20dc20382d720362adc55a8c311c76438c66189a10b861ed435b85750832371c646501b8266062c03d80b50c1a172431189450a82478271dc1331c7539fe74586b70c1a170c3da85751cfe1fda7f0c539083242dc3104e3b8baa378c8728dcb21752ec671d8ae31fc22ec45b348198fae20625d8cba101561ffc1bb88370fae0e9c2e88bb12311405e3098e449fc32e8457180ab0c1a12d41d385d10c46490c49e8b9b1262184c09f90950f5a0e0c7224e3b9c7625bc59d4fd78a3a1484227855c9ebb046c09f91df19853d6604091ec9d5f105c2c442f586ee0e9c174821122160c9414d930d05ea029492e4e459c8a454273fc4b71005392610887eb27f138ee05583830c1a1ffc71d4e458ba6496a71dc5c90c460e9c49c910f106e4bb2055c0ab1752334430291fd19a106b688a8588815706b40554cdd8a824e425cac1fd064906b60d68b9503e20dfc4fd89f7075a04cc8cc93d10316067c0d08cdc972b07c41bf83ad237212d48bb85d71c12157439c8cc3191a14f48b744938baa370a0d6c1f1075a12d40999199070a4f440c5819f034206b21bec37d246102ae71d8ae31742181425a8b950ba2188c4b28b670fae24e4887882b0e5a20b41db89fb13ee4a6c1bb82e3044e0b3c16a835901560bd47228981005a0d8404480e30b4a156422984929c8b023c10982609c7725bc71d4b959c8a2b8c5d08b85172a4e1c5b34b959c8a1f5c57185d1174218145c285390c4224e488784b510561cb441683b7128a21c448c83ad0c320df4171822705aa032c2ae8d8501022e5400280fd01c602d4049927b16aa01240e3930d04c617ec38d93c70d8d39164b78e449c8f186409f87cd24b5085610a832c9c8b1f5c59d8b1d0c0a172429c8e4387924bc2720d163216538f611682689c772cec71cc60512d138de70783af245538c60a291ca9c134b2c704843a8e570e843954e2d91d60f8a714c49f01aa073495f850287cf23ac1f34e27a21e3872711c199077646aa710c7d707860f9470fc99d11d138761e192709c370ef43508d9686b70d6c4014e178266371a707c0c1075e382609d81be9c0f068405e81c49c070de410882609c0338047f0901b072240d2700ce011fba0e2c7eb4e01872e0e3480b4dff882615a42dd4df9804a15b49a24df79a8e17549338dc29be7169c91d4df1a05240bc2628ee29bdf167c2d6818e9bdb16949444deb82aa01e2258c1a1096202ca6f3c20303fe0d7a407c6190bfa203c0e244938932124c6f2c6712261378e0998d470c2617546e1867b087a263c496818b062a06fa6f0c1a1033e) (q (ReplayFast.packedGroup 6 0x4c2e98582df25094c2e4b7930b178e2bfa985c3c924e206644d088db0fae0f344ac80cb044e0d6416682f104da0e72885d10b012507ee0fc81fb07394c1e9d68326a5eb18e431d87fc941f184c2c491012162283a979c7e70fca4262976c6130b1244040df90b125054bae0718078a5c7120c4c7843ca57b06ac2ff52bb8db609d2947c22d04c113360fe82010531132626485db09994a263569064a50b25bc57840ad815a12ca929c48124a5239633588e4a367170c8d9527984224c32171c2e307fd4986021866b23c6109292fc6db0e4149763208720a4b739d49c58f68a4af0ba4203524f85da101a91dc2df1eb948c63d087fca45708a4132522581aa140a90ec1fd065547e614a8726a3ef18e432487d0a3c30a2c39351df84220cb28e2c2790de946ae33d918d80a244c22c5d0170b1545d60a292e286a70d541a985ba835b184c18c81aca2df0edc6b75149a5322bfa6b7cd6f24e1449e14887268b4316842ff50b18cea19dc2c450178c7619243904e3985ce101a597c5c30b9a321a4bac527272102ae71c80aa904f0d6c3f946f5814a0322055c0ab00c225bc4e189c5023606641e4927113421adc1d3813f26622ccc3048e7f0fee4cbc98b8b3f093e1eb458d88350c32209c5978d3d0aa2113c4ba42f583321bd2055c0ab05ea405c57083a7028e45c41e389a30706161280bcbc705e9392630981ada20206b22c5c6750fa116161b587db1262232c84a83430f5a0bc419444e388ae14821abc6a500f634ba17ac0ab00c2162c5b28377074e0bd43988ba485eb0ddc1d38ae10ba212d430682f5076e1f5c93889a113463a2c4988b5305da0d5c40187ef0dd21a9472484e286af1eb43da901717310bd61d383770c1a1ffc2e889f313e212d45a982ed07fe084419683250f5a42c440186e905ea0a8c2d283571c06098c9dc81b70b0a4342858c7d7132e24c4681cd030fdd421e30985fe8b1702ac030896f15fe162c59f8be9875a2fa22c5c06103320ddc1d3860d096a1f5c1e492711342268c4d38e8b1cfe24c44308b3315e2184c72282ed0f5a200c374858b0fde421c1e49271134e21844d08199247a15dc2ca8b2f1206127426350878d4a0e9c271c4e304220304151458b8b22162c2e681d512062c6c06580d5093a081c5974e47871a3f6a6eec0e30059113622693809b5317ec28d4d438c760bea68ac6130b112bf63c787450aad02ae89380aa82cf059c1354877844e0b3a37ace7f134249c22b2d3cf15f902ae03084b5074e02ac30987390aca2b541bb8e450f5a1f3457388770b92181456c85390c4224f4498893b1d160ddc1d38ad305da084440186e90dea0a8a43bcda915a5159603087390aca02ac43b82e7096a0e9c309837724b61f5c3d683770b920f3483f893d1262089c3f783590d4a0c3413148778c260e9c2e48605096a2d742a089db13be0204310893b127a3a2c485916123da0bbc1c1925b1c8e1f3c3e38b6b168e084419282fb002e200c27186e90d76345237ac0c10fae4a54271456581561a7c20b91010f5a4a6c2b78ddd05ce15946ce8b588acb11743eb85c90c0a150483f92f1233e24e449d893d071e443c48a8e8b126220ac40187ef0d961a0c37a86b112a2254c49a893310ee22fc39d82db093e42c447380b90aca049c6a14e498d8a0844192835104c537763d685c90c0a2dac83f8939127624f48878e8b12622d1c17688030dd21f5c3f7882b0d4a1cb469784830f21368e10b82a294bb1c1432a44f58b4a13d2271cd2f0422059e271809282b7067c0ad40e18aa21e42055c0ab0e7203845c08b630b92181429c8377074e0bbc3eb92f1076e471c7248b5081c302ac39c83a71bba0ddc3eb85c90c0a038456c85411b464bc457383b7238d038630285c90c4624f449889390fae158452e922501c2059c0b6925694bb18142e487d70a824bc41db91c714ba2e226eecb5d15aa020407040ab81560ddc1d38ddd210d43661e49270a10f0f34831c2e707fd3d761e683fe94130b5450482d29bbb078c6d4c2ed1b3b1b146b6c21127f1297630285c90c4624ec7458939221e1ed49388805071e39fa055c5410fae02ac3028a5c94c30edc202c2e7080929762e483a725e20bbc1c18d6c81571f5c2a086050b92188c49c910f01562d8c1e4882c815702ac3028a5d106a18142e48623127a24c41d392f1076e29843f987ad1a7a078a530c365238929764b48b6a898f15446ee40ab8c0a1724311893b1d161ed44028e7f071e4bc2030c0ab00c2131c63491450c0a15046d444c7826607ac25a9355106e07ac0a98e8f074e0e1485b93d1080e0114050815985d20322030c0ab02b231a45888061188a131c9c38c08898f311404080e118c604fc3028c450a7202040708c630c26131c00545798766391a263c15f0b9218844a28871033a0ebc0e380b501fa032c6d481e881c3172430285390c4224f48b0890b1fc210648ba84710fda166483e40618156056463485c916220384604836b00c2046c8a44061828e0dac3ed845d0b92181452e8a61033a188c49c893b127a15048a48915126241f442990950cb61eb48808c630ac2490c3d88573125231c43438619076601840e380b5210d03860558159033a0384096813b02be31a43028a6314be15046d48aea81c302ac0ac8c690b9215e463185670c264bec880869f2536) (ReplayFast.packedGroup 6 0x12d45978133084221346cb8aa9154a07ec4ac89a3198e032c06a89310c320ecc65a87ef044e1a943568cc305ca1d1413482631ada0b4402480850dea43f2426c7d70c121064490857488432cbc3eb8a7314ee321c6cb8959239618244d080d1019a052435b8575265e10844264dc39a3e05646ff890f0f5a124c5978dc31c424744661930d05ca1a946b68beca3a3056429e8d1f1bfe1eb42498b2f247d45be1d991dea0371f5c6cb895923e6472a6e1ce1b261a0b5c3528d6d17a5243e4878158924326744904d6f9dbe3a340748f049a3f37fc68f87d71b8637fc0ac8e1b05b2175c4ac8bc701aa30c46b78c229b870d94048923d0266050c85e4d6f81224c0268fcdff02664ed24bbc56b0fca16ea2c3c27d0de905666ff89770b0e18640ac83b3178e301c0998a5b14b2055c0ad837b217a0234043901b21f925de0ac8c431bfe161c89e8c61083218241d981330b9a0f2493889a10d6e15d43d68387274e0cb22c3c15918da47440ac8c6d1a3e301c1e5883b1bfe04cc2c385d70c1a296c52c8dc322de1eb43e38d6f0dd21bcc634800b12ee0354170873f18b215443c94d1f9bfe161c0ac8c6d096a1f5c68f91d198c243648e889a09a3f04cc0ab837b217a02340ad8a5b14b2021c01685d71a8e184c8b792e308f6256406580d51a3e31622c3c15918da18346ff84b5188617349ed8c070b0e318420c87b50aea4aa44904587980e1f6c62185cd1a8e17546e18df7222a1eb43e380172532488c44783650b0d488e94c82fb111a4f947459222a7d7184c2ea8df7131e06429edc1591bfe310c2e68c6d0c1a12d49ed8c6108321ed42ba892127d3443c86c53db8c26175409a8df7131e2ec29e3c677087124362e6890ca78b0ecc0df53b582ae02441c090bca75b18348964bb182ae2ec2940c7cb0f8a1952710c2d91c4148fe3eb8d97247a386c20c895923e7268c2cc80ef250143361d988229c53089c132499b8f5a1fba492c14d1c45245e14d82990dd247ca487c7d71b2e472c4d185910b0d24362ba89250d6e24344c2923e8dcb43343f945958dca12ca0fdc60d03f644b2237c90b08dd132606a849f0c1a06641dd81d11c5222342ca890283f707ec1d083bb033214f430689911332266c86e8d8f121e23c474181d1096e0f8c2cc80ef08e1103e745860d100507ee1d083bb033214f43068807132226644cd90dd11b2363c48b88f1039e07440fd839b081e128425183e30292052c075826f099222c420d8848a75314ac281440d8442103445553a78422002a472c21105ba4fe414d82730d850e8e47283a2a74b23b41f2538b86da17443eb83c326294e0605e8980a4d7046c935536585ba35b2961c2dd26c938a624f80d50a5638a40e685932585357e08d8d5e909b213443d8120a2931f6c1b487f291170da444550618cda1b1a3bbc369029a1dda6ffc96f033205646ff8b0f1b2e269c4308af1075e418459f9149075e2c3c6cb89a710c2268c49889a111b61f5c0cc8dff138627149c083650422089c16e8d6d0d4a3a0c4ac859101961fbc3d6832705e20bdc1ce826d05360b443499098a7032c3c6cb89a710c23a0c70d859105ae4c343528d6ca0c3365c4d08e8b11b612d430683a1225a33bc1cc87ad16660bc48305371893e1fda9b2c2271c054d2609f916e9bdf17ac6f74d8b865a19d46c5530b8f6a201292ec5fb038d45be3e790fea0c304fc724832a9ebb1f2438d88249c7306842ff4dff87762c3a6f7c5fd038d378e2f985209ac318dc92e4a0b8c8a193c3f48dfe87db193c32584151ac1075631e86450d8d056698581f107ae12d40ac83ad02660e148cc93d1141620d40308de1096a04cc1c28a0b106a07c48cc83ad27a242dc6f6815710f20fb40ea4a0b875a07c4203861927a2062c0e18def008a17c42fe92ab0522208a17ac815054507560f8818b008a024404281d50c7e191c0ff81fd0d8e098a0eac4b50aba06840cf802d0c7a19146a885430d8e3e820acd30b03e20f5c25a8de3074e07541c2840705ea331c17380610a8605647048c910aba41820acc13327a242dc0f883850bae45dc0ac42f5a61607c41c28133074e075420390b707ae0bd40308a0b0f5a093c1964a0b8de618340f8838522de100a17ac3a7261607540f883851c7107561d3930b02664f4485b804500f60e146f181d5198e170c0f8883705ea0cb405a8609096a385c1088c910192106429e80a1014e242465e8d430b4616dc5054d438a421dd428d42f5906e07541d3930b1bc6331c3d683850c12170c0f882ef1c2e0ffc64883b7083215d46d9892083ab4c2c1c281d5106d05660ac824f05e90566022802502b10bd66c58d430649075698581f1074e04cc0ea832d20c6378c10882f483ab4c2c1d38de303e21eb417783ff076e0bd49a486e903aa170c7ae91d1833239fa7aec7d7130a4d920eac1f107fe0edc3d687d724e206644d189a7126221847ae8c29029a075406580d5196a1d149b291d1165d4d963f786a504220a6c9aac2b904c53d760f88f5ca69318346b742f5876e0bd45f64de3a61607c409a86131ac617546a384b5269212d46f1930aa6934bec6e583a721ca0e1490c8e3b1bbe07f49f24de383e2378a9a2c1351a8e07c41c4818b0122012c6fb53258752495e1c19256a62f020473a45e38b3a178a985c38326154c363eb83c92401))) (q (ReplayFast.packedGroup 6 0x159405581cb03e644f409983b307761c4c30b85c9267a031c9de85fb234a4614278533d87762ed484791a59b6624e20a6d1a5029a48f28d2c0ab0aca072c5f4c1f3227a1cbc60245658fae072c05581f3026617245f48565234a0da41df884d1a3e32d41cf87ad05e24b161c38328a34b46944ac4565981a159494c936f21ba312449c89b4a34b032c06a926f184d2fa60e580ab03e61ebc2e48aa71272437494c85c9154e24ec74589390c0e185c5f48c050ac224143da92c5082e200c24e86e909e6031c0054be98b922a9c49d8e8b0c0e124c3d6919f10060e7c374800b04220b9499e4b2987be04122b2cc0d234a319a055c5c903960f5c0f88b290e9602ac3eb926512de159457d91bf165a20d41e4895921b2269c8a182e7079a189c0798ff8936b151c31345658aca2fa4a0e4565a83a2ca441a896f24ca07c42e489b5136642940cc83c90ac950764b781f1283a46fc3978b38a83b172409f936f237e436459089a70a8e450c31354178f9a207a681c2271a060d628e1c61b23852fa65f48b2992de50740f8926516022ca4a0b822f0e5e2cd2a0bd1bf1685340e3d6830d1a051536254854d282d473e2a38081239d507e81f880120d1377606e8ddca7d3152c9f4541d8a9650562e493e98c4e482e9f48938886b185c21a51538c2e1c7c90593bc8e0f1cb43b1422f8f9a08ba21ac5fb035213ca117c617027e162421a91530b4e16941bb83a70652080c117836107de505440f85fd09ce071a117c4110c2e1c1c117920e8e0f10441178706a83716d403c53fb91ee254a923c98106c12ca61eb81cb01562ca20adc12d02b545e604091789eb304fc7ac51c9a392071a884c3cd248d208e25486190e3e031c411881f09e215349fd41038102040a852c6190e2612a42a790a5279213c40da9109275e483a9cac89121ba247c49c93950a054fee2fe85f927f6071aa0cc5dd0c4149f6065927ca82f185c214936f035e13b2a0ac3b32321497692e84eca8270ecc3e6813f2322207c2fe8a0ea81b50344d051df870e477a8bfc5ad02aa45faa08d2991811503e1e28c04a81b236c1cd540b8cee44c2a04c035280f199483d5405a7e63df2a00c66504114ff61b4836d15fd4fee2798d0d80aa34329fbc5450c4d4fce7b483df1f114fc685091e70bba39029f2c93711554f6e0ab83d4a627133c47752018fae4802383d2ad0e0e2092986cdb313054c0644c907aa4531f5c9148d96a5fb0f641ee8f5aa5db050488046c385ee1b0a96ecd791efd4b2e9d79130a56f0ed470352a9827e1f341d992ed1ab94a1603d811b0315498e33b8675229d48fe1e28db6a47304cc1d393d0a447268c49887eea42b49c447e8e20a393185c2fd9239217545ae2fd81c4a1af0edc1cf83fe80ef01dc86b510d8caa1f1c9564db78c0e45aa413c7d723922a8c25d882691c701ac01648d98b864b7220dc7b50835222e3069214864317346db414b82960f0c1eb81cb11b1052e1e183d710763e541138f4702963da415382b505663d547d88eff11c627720a5c3d710760f0c1138f471116055c9118379065e0f7c7c48199247a05240a588dd043a0bc4452835f221a37b417983210f363eca445d22306da222c1eb883b247e3da416e8af6a47f222c911836d167e0f0c2e487d724e2269c4ac914301e6189a911c3d706f247ce41d8f7c978b2f1427651df811604dc0c551d189b64b2a8d9c63512f1387607d862691170f5c0e583c310763e541ea888b02660f0c445837b044e055c6f6835f07420bc40cc88dc911738744d391431e3a0e847c483af25091ebe44587aea2ab151c08248d9907645523d7c5c9154e24ec745893911b24374303819907760e843d751338742467a6c7d133154d248606383af037d1ebe8968d8f1d060e6c0e88399100e1ebc366814901362484179515791e20f8a89cc60b0f6a44b284ec1990aed424e335907aa037028c2594f2185b20f92449c893039d389e2e483c30fae05147138f1f9272455c84e4f1d8b922a9a710c60b236537fe2148d469bc3182c8964dc384be3e826b6c547277d32d63ed814d068623348a188611969347e8a48983131643748a18cb5a2ae424a597c617018e0712553c6070c452a9649b88a0954717249894a778b224ada539c5110b75248689c826e839b05140e6490f8e8a1e3a20dc53b083524362939262909b17241b492fc88df351c6fb81350096062a210cde1037d049620c81248837182420c86ad121907ee24f93a882b30e1c8ef41258b8618242ba40d19a3e05646ff80d1024a1eb42498b2f03f614f420d83690fda29dc614441b82b2347c06881fb0a7a37fc09287ad09262cbc70d8bc72036106461441fb978e304a092c0d10fae0f2468f81591bfe059425a8125121e0d944908143239504965978bc70842213461440d18fae347c0ac8dff02ca12d419781571b860d944908b2f03f61fb4539853d154a365c5518aa712b2472c23781331346034406685990292199c20d890b08e6213c421822701de227c454887520f608740928f211e3a094478f4aa594e614f46e184b51bfe347c0ab8365124207ec3f68b2f02b229de20c846f8fae365c8e589a30b3211ba539c4b51bfe347c0ab8dc306ca24840fd87ad02b2321c677813319220ecc196821117a5248609a93ea83f705646e183650fae0f2468f8dff02ca) (q (ReplayFast.packedGroup 6 0x6740f3881703c145060ce81e4868f1f8c1a3483385c21cfc3c745e1a48a048a2c9c60525a9040e2a3810289f7164c27d89028a0f141c284c5971055074e0e981d10b32166c2f08509232a20ca6d7c9391b5d44360188659098a440e2348422a1db0ee48d750e38f6a467a852c19907760742117c1491cc608bc0f88d6d211e509278fc0e325bd398e38189389b9706648fd86269b5f074c0e88591283135ee29a858d9e3e24e42c64d4d82ca08ba054d18b015134162df932a99d316fc8a04cc18b8236ba65fc5d71b9520761b5881c996f03c48814c938b9a43b2598c5c11cc52abe3038d4c9213044c682457186d615c2461c5c51185230629289088aef18346bd454d8792066406a85350aee45a49ca44f18f2a13643c743f58b8e151c06a9422865337bc8a5422f839607cc0a48329045e1c0c49c908f155e2ac459b83c926c2163441a90a5196d08be0a484f1045e24e46b688c10a9a0fd444a89a919262cc45a083c91b29324e2e590830c4e14d465f48c19926420c58f43f5a13a0fd2117d0dd039607cc1948149045e5042381c199221e437446044f1839607cc19483f7875a1c4c41a941687eb12ac59843298652052496c91fc865305241948ce9198215341fa8939234a35b48418c9287eb072c0f983a7065243740e581f3095605248718b448653052495f84a90a9e0ca426392d92652188c49c90dd0e050ca695f81490a9a0ca486e89391ada46fc64b4329a57e15342a784a9039607cc30b814909e2151c19483f507ee06d480293671dde13b475d80eb086e024c0358f1289e312ac58f432982924afc2a6918f039607cc19484f08e0749f40cc83c903a10ca630d85670c2e17f41f6854f06ee056c09f8a55038e02fc061802d08ae1cf491887fd0f520ca2278c70f0ace12a42a793c90c2e470c0d381a909da13c4208870306ee2954886518f8332504486e89391ada463c60b5411a53212ac58152bf82923304674c53519d224e486e909c998346fc660458d81aa14d4a0886270bba176c2c681d1257e4892a12cc651bfe311a8abd1571289508e2229394a8431c5c279541d8a6a3c7aa08c5350c4a3c7c49c53eb8e8e14829f4d10f105d45661e188e922b2443c85550e382921ffc41b91a51272443c871910916054f3e8b18170a6c3423c313854b19913c0e20a841109e53b1676280f51e054cf61e58c3aa48322048b090dd127a490296fc4a909c54b663038603199908561c18214a49b450c4309241a166177490b43cb8b9605141e587e32481475696c89a6a34b33a42a58b409e3f246486e80d51a5b074c0e8859923a9347e2e58aa699d3189c31285cb0c0e2d1264fc09119d126d60a285c90fae36cc78f4149a34a327c0a48d1f1a5a04cc9da913d0e721cbc2e489b518ed347e8d28c9f029202ac9268d1ea4ff1a6c3f4524d8b9244f4926860524db2e54311524d8e5e499460c521d8ada0bea8d2c0ab193e0524696913d0e724692905c05124fd46963978c4ca30b10649264ce98bae4d840c84c9f993e02ac0e58ce8a17b1ed44014c9f839602ac0f98149217a327c3d787390b924fa46584c9fa17a1ebc1dd8739033217248c287d721b247f44ac93cf02ae0dec4d386030196327c8a18ca70e8a189c9f585231bb542f62e4920b217946169328c20a17b2a9c311860518a9388e0aa819099131c7c150494b8ad2252a540c14506da388a426c607100d05265408d2d109a052485e81330b922e5484786270a96151c9da8c88a17b21345408d2d029204cc1e187d70b922e54311908f0c4e177441689a710c207442a380cb01aa4ed49378c7e936b2e544da4a819a5a2134540913d1bfe17243eb83c323122e5431385470a9632525cacdd912712a06696913d1a5a21340a485c907862a048d289b4950317243eb83c32312351c21b8411092619ec3d68dff026a17540ab8617150237644c189390fe6189c1b285230a6a0644642808502b61f1c25493c9005a195405f870309e1208e1da8822969314d461f47618d5a1d82275c7130aa613aa426c5c9109a482c4da4a5584062e52426c1491a5a0dec0ab813302b602ac2e4920b154e423c313854b109a4dbc85e8c6718c6295452b8087011a2d24016484d989244f4620414d840648720a4c149015617240e5884d0292053405585c91a5a461493692c58a96189a8c2c5c9258a318c8c2908ea58b44f46388aa7230b24e486e94109a5b02ac68fc1cb03e52fa61d787cd22a5226e0a28d2c839f181c553889b100d05260e580ab03e604cc0a48be91a3e0ecc30b85c90e3e454c06393bd0f5a1f140cb85fb033e0bec27885230c4e24e449e90dd12620eec0e78a7706ca08441924d1f829a347a8a0c6030ae93cae2b6856b05f5347e2e483bb1772152c8d2862697d305240e580ab17d10526055814d039607cc0998165096a17244208d1f230a152c313893921ba4b1406383af277a065c0e583bb07aa07440e78eeb1e5603340a480390242450405d52c5815605340e581f31a3e1ebc5de51858f5e30e268fc133181a30242a5800b075e4ef468f87ad0f6a124c6024d1f8b922a9c49d8e8b127a181c40186e9086a105c96f890517fe4dbc6024cb585b22ee2612c54b0a6a30922b2c2291bd5053605585c9039605342b2884d86d20efc4268d1f196a0e7c3d682f103e604cc9624565829a) (ReplayFast.packedGroup 6 0x7e404d805d1085217e499873a8caf447c4ab885f0cae1acc1b58082943b010450e5411821a50429f4d11f12f14e96241889101254d3e2b98f9ea697014421e9101226108363bf820ca62b1a24a3b52ad80962f2a8f6c6b3269e020a8c8d11f07d5455609f8e48a26b117404940a38e4e1c9430c87fb014544962b980410f3542ae0ce88929d5b3a2c6f04e09828e2072696c3c327d122466fb843a8a0f22544d48891123e035439a85069a47268444690ab1d05246e48d888d1a5901fe8d181f4802301fc0084cf9906a0eac9a54cb5a4e616ea61cd45b217d0fa630981350baa0fa261bc54723f530c6301945898570da48764c258b8630763da87d7262930260f5815301ca3a3a5dcc7f925592d9e30c87cd027e16241d991912826207c2738dee96031ed47564a3f812600120b5d1ed023605bc0b887ed02d5271e30885fe9047022c0c84421a74218920e4c1c91872271c6048c31186e108465a883f23f615046128823183910864e38c09186e1084580892186da386a46fc08122a910862108b67033a072461c889383d64662210cc31138e30240e48c39186e052446f89211856224c71383b3232e10845804921829207249548c3891bf30dc46f8c2b138e30240e48c391c4e44f458048df8292224c4908bb89127271c604908f127a458408d889b02662c0236fc13f21fd12ce36f84b287c745849d241c9938e30241de81c9138e30241d0889303d630c458086070b96188c49d89451d1623c4402880707c20f8c3d686e906ca0b5c65a83af04220cb40d782a291272d9c0cc89c718120e844498b01026630c4303913507c20f8c1b28cb5075e0844192832d05e21eb446f4893833207244e38c09074244ec0a2872b111a224c1b288db05ae32d41cd8399075e084413682f119f20a6251ec199077636da0e4cc37138e30241d081c9160230c48cf87ad0f6a51f20e4c9c71812072461587b51bc226648a18f1d186107264e38c0906da1ffc0a58b67074228f451f813f03920edc61891251e3930560cc8db6938f271c5808c1516ce051491e8c36982b0f440f68a3d147e0e9c60a8c390c324d640f3804d1a45305651f8a3d07a207b48468c1524e6383c5dc4c15947e28f41e883a7182a30ac0f691411862028406d81bf184a046c6858c36982b07b430994610391271e6189481185651fc60e89c7182a10642ae854103e23e5ca418e08938f04cc2eb81f1197e520c0df8bb9017a03044e38151070a063aa41c3a9177152069a2947f9862185ca3f81350baa0fa45b38dff182a398e2e385471cc6189aa3fcc2b28a62d9c3978c30a87702149244df38c2e50ea0c9cdf3032551f62498c2aa3d7185438f91eaa8f7185c8b584f286b3080c0ff8358a2071974881543f8d1a1b44a1f4949a23e444486f862d129151e60f58e8ea8ef08849f686aea8eb052406854738cda1c828d0c60b0f6a468285cc091217151c623a82bf26ad48260aa88bca1d3482431140afa1d21b6c057487983e221e2a37c3691d710d6e46c87b506b551b6099842a9d9b3b340748e68a1ef43dc05d546ba03617fa943d1f7250d116e23e807108b551a60ff820105a145fe0a8917e90f3055c1c29177216e169443c518b8b66462aa33c133216e093c19252238fae488c86c52f9a09a1fb482151e3a3c6108a386c70d25f15196019865b08d215cc21293fb0d650d8e01a83630cad433e33293d88a1324648878509219d518e2e591889ad30b7c6b4440587a21012995c13b07a24caaa30c1e728bf04ec995543d87a207b41ff48dd83320f2446e52978b924a5a267c58f099d46ce8d987bca627181c2e59313287951762b585ba91bf237c402545ba34a24e2a2cc5c924d945664749159221e515e2c7882ca8730f4ca1c54558b8e15143b3897122864fdaa29c3d1228905ce0a3836b02e551461b38eb8a5fb1f5c1b69084a5cb154c6864dcb9cc6372a96ed3e92421164e29393910b2624e28a6c40b25c93dd696e8d7925fa3dd2858d14d129125fe858858922a2139c2e9928291f7199c47d428d8d9e0a3247dc573143a23ec3e0479b8f3604344bf544f9e9e3dfc1c583971e994636338918c9e9f0e2c1c88f4e9a1f343c83d544d81da3b32a25cf691dfe03ac76954498cca41ec44b91110d9e2522a23c75119ad51163a78cd69e5b00fc0218f2ca8871e6c17954418cd200fc83d54118666504245ac8ab116a50fe110800704dd50f61b390eca6330d9c98c51938b9e464aa1dc3a9018e079a9a3c3d1268d347608d8d1ca873057c0729437833a07a2a1ac13b0182071aa19c3d3228950c60868120a85f3a9c234903aa85b00a400d80c8a857009c00c80c8a85319ec9415427913207d2a12c4af0a41508e3aa875b20ed20c62948830a7c313149f054198e6a4692988c5c92621505e84593a1a7420402a08d11f1112195c31782f28f771eec3f75395a0161fb48095361a6c2402c3a99004a6c31d5c3aa9064a65706bc69153298cba0fac21192d591ee229295fc5910b3211ca93ec1ed132505ae2e7859902d611ca6b3c153247242dc1d381331d1e011440bcf57102d264e0ce8613027e264a6b2cd651ace17fa922c61d033a252a8fdcb952371470e2cd8e1ea373172431351a59232443c28351958ba20db43f9518f83e20dfc8dc518b8bfa067c8bf43e9a28a36441f488aca2d3)))) (q (q (ReplayFast.packedGroup 6 0x18642758a8d093e17445ca8ac3028e0ee43ed8d97235a26844d188cb25360d0c55483930fed2e563ed8411185623b4498914911b21eb45ca8aa8944f140c13a8a2701552e562e9930e9427352c2964503957602ac29a8275157602ac2968b95139a2a84558908f1272437489d89ff221e246430185bf077a4bc450991070b2e2b2c521815f07a650dc0658503144a127c54f8a94972b2a845588b951a962b2a5cacd85157524761de873525b914b613a80ab123a14b45ca8abb14fe171c5e093f6972b09d448e8b951c853d3e4f980d115192e56055852d0b9214cc5ca86268a5b29ec5658ab70a5a47ea721c91d03aa35443258645156e02ac3a4883f0e6a41ca6c2c533217e2f0649c910f142529e61b391929423365c4d388612139247613a80ab123a29fc53c85c91b2e269c8a1897514da2a7c508491d923a390c05582750b8e25d449c89191b0a443c7a780cb178245c491b8a429e9f171c5ca89749c8702ac48e852d04ea390c8fd8a949c872a7c13a891d015614b48fd8a249a2b04fc68a491d923a36565468a9f143528fe3078d62923b2aec055844504ea104425a85250aae365448e8469147e03bc1728ffa947f02ac24f8abb2752247c4d28d96923b02ac55d84b50aae149400d8023147e149424f8445123a489472189f2923b1734208891d121611c420c8d471551390e0a98525093e111428180cb28f1365629285cd088a36542398dd9120d365603d8081138a03444f981eb28d92f0655d89ff14fe14d41dd83f49543174c6c448778f6a295a13ac2750156298c29b8a670e6a4a744d391432372296a13ac0ab14ce1f5c208864b0052296c29a85c9178220ec30c8d9504ea390c52484451542176c301841d14ae1cb46a382e513724e1c7188a2d13ce0f4c43b4e438b9214d43eb8411082a352c27589b9149e41fc302896512724bc45168509076e089c39682e5059d36562e485350fae0bac54f8a4f093e18144ba92f11c8624e41db83c713ce2464516815f286e032c6ca4bc18a6a192c0148bc1149e127c302897525e2390c49c83b7078e279c48c850905ca28b4396815f044e50dc16780cb04ea36569e68d9d14912f0620884150c96193c30b8a9f1782352c27589b90ffa38c492289e69783192c01482750a6a292455086070c0629a45b38a5695434bc49e083b7078e24e4516910f05ca089c902882a953f185c2088415018e508254ec5bf1fc12a6e7bf8f4f1ed92a160cc917494a747548b8458d803600ac01480230392374c29b858c94270ef46ca49ed828e2f048b849bf86da1f5c46c40ab8156294c4df8aa1153a181c4f649bf8156294c54e89bf1536180c4f6d459153d26fe0558a53077a27b44df8a9d0b962a7c1b687d725fa516498687f3073e18143d68a13150a04fc8a949ed953a10446a38a9b0c0646d44f690ab154127b654f80ab14a61ebc4f6914516030edc94b44a5877e1292519c5c902362c02413c7b50c0e172441349938b922c02055ca9d22c628cc54f926512ca27b43018a9b0156264a1d2c3a524f1458e8b18a9d23a62a8489e8a9b0c0646da8e9ca9d0c0e46de1e791b5a3fa27b28b1ca9f137e0f3c4b789ec815702ac0f689eca23720543904f798bea17bc2dd4f578bca179c9964d538bda354a52ec71114b937fe32d8469143930e636793d297fb185c0e24bf981d63c325f9c0eb1c992fae0a3836b26ee458c9cb4139827246d25f0d27122364e5a5ebd457154d2ef60fb868d129d2ee6299873518712d661b3836915e90f8e1f1817695ef47fc4404a2985b20f04a4991d2903b0dac70d47338f8a2ee210acbf90e66002c10a8bbd17fa20745ac943917d6289e29a91fa903b1ccc0058dff1c4e2bda399c215177a0f3c5ac8dff29122bda252c1990e65085610a8b591bfe2bdc0a3923d17f911360a387db10a649541b8421597fa37fc57b8bf9028e4e1c5eb821517e615c42e98be120fe24f4309881c842b37fc57b8bf9270e0dac3ed85cb028e28a451385610c06423c4918939127a251403e88c7125224c48b088f1212a214c9bb87ad0f6e1a1c08d8573042a002c1dc834307c20f9467f82d925221294226421583da0e9c1c182151eae06fc9a58f789bff46dc5de8dff17f2525e684908ea36f46dc5ac9145236e0f4c5ac51b79bfe1cbc5fc4dff97f2525c5ac8dff0e722f826ffcbf3236e37fc5eb5497a92a2fca8dbcbf91ada24e486e949516b246dc8c79299177946dea4a8b5909261eb449e893117f2171c005949717fa124c3d6813517f245240a491b71779525e5fe8bf90b8e45241c08bbca92b184c09a84930baa07ac0ce90c5115943e669690f8a4231c0c90854918a6e5242756cead09f9524e8878d9490f30e9c43c45078a0e4272a48c3c303a5523e0a9947883a71cd428380d503a552361d091aca90f0d9ca43548b8e6a1422a44c96f17f9135e26b83ea9d5b135c9f149858f6a23647568984a90f0e8475c52918f6e1ec4948548587a245028b9c5cf22e5520e0ff81fd04c55076247855c9b5f032c9378be487eb03541fa941d1b5d440e01b9102a2d304cc1d38a549187046c46150a18332428209ec1ed07a204f20f3c19d03ce45a402681c2a903458c98c547f8daa1dbc392547d89b6494aa3bc671250551860b680330105516e34191918d6246444a853ed8d121ac49f690dea827) (q (ReplayFast.packedGroup 6 0x1174234846d1b7247446de40b39b4e00246c68d070166092c8ac40b39a0e00ec6d38847113e139444e887b1b82454c6e89163036234fc0598db9103644948578dcd061250c46d55125896a12f42628dbd1b8a1e042ae481b9b72370401d8847113e13942d4859f08ba12446a08a110b2a372425a84c51b9a1dd46e2881b0cea4f2a059c0091b1a01bc32f8d070076211c450893510aa07fc2fb85f30ad215b4025802d016644948b2c04b0ace489c946843f1b9a12d433b87ed1b8a1d6c9ea86aea2c7369c683915981ea338a8a9cdc11b4e341c32f803b108e226445c88a1126a00246c680eb1a4a0b246e487550d061abc1b682daa24b11746a091138592372282ec5f30b52155c6a1855c801300241998dab0ad60cbc90e40098c5e225c88f905d0011421e07d8dbca0bb21f410e868d00c637241658d249ff7200410a4fe181d203d469282b31b4d18be31785671ff500262b38009114a22647f08ffb8cd619946dc8dc519e623846834fe18012229444c862fa0f600fc01d8d3f1a0e18a60d78d56801336d419a85670012222444b862f2406088c6e0862920f6010c01a8db92786338a317c5670002017c83d867319c619ac6e093c31b7100266da833510fa36d419a862f1fc236ac179800904393f862d583650b5a086c1b08f2a9eff0e2c6d548e3808a15a42b680a111c516862cf85a09edb1a344ee93e50e753c8ea08885a98ef422c6b68c7698f7151c2a58c7a9c87159c8434dd38b8246726e5c5430a9631e26cecd9d1dda415c25f905c9b3b367483484bd1de5367625d84c51ddd36567918e8502da3f6a013c01d004e00a405090fc9a6f00d44238d3701050d8e3468362979711745e548d18da213f4468826e92c71f944b14d8588c628426b5c6070b924ccc94e41258f6a04920dcc1b920f5359e3bf91269a971de49a64d498786456247dc04111f5340e01b9328972b14ec5ca4cfd8776372a649c5cf239d28460218a1082e717440b94c1d8cce44922b2c0850ac907be0f78d668af34a6c2bc4a9d8c0a2a72538c02914e1290e3358a42889709fc2254be9870a45a250ec1eb241116563338a1c82971ffc0a540b1816216525e6c3791a052f062e69178941351a45044585828e161211bc359046d045e30c81168a8b15146494b958b864612554c5cb22c92a7e2e593f087db15a41f64a71804e45b2530c13f17d129162e591e6835b04fc0d64a438086109a51dc263030a099251ac541282d28c684c92f3145308cc1b04a2782da020a509c6170c2644c2508c66b23c5282e0288cf309ce4dac5e54a03979a404a4dec68d12eb0b6c889887c92373ec47d4874f1f5d209e5cc8ba50f6a2e8a3cecb7b16e61ed45bc45938b262b0a2a6c2110fd514b683290690e9a41aa284c7b51eed141e1b292128a031f6c0a3892889d714b453841d38a6e074a202c60507eb127c9dd8509105624e42c7862087271db43b58eef01d6401213ac94510e203f20eac6050a0102ae13a81d507ea2b2c05589ff157610141c989cc880b420c49c910f22e20f3c52140ab83aa2aec0ea83f5159602ac299850687eb0754055879d080a15344e68abb0b9618642088415079212ac86e893912ea2a546a484eb0a460fd453f454d88222aec6a38ab10c0616fc2a6440583aa27fc13a84050f3b075413a80ab15a22aec303879d13fe0f3c521853514a51e760ea8abb237e2b422c9c7b51551140e1e392f083ab140c2c989c512de07522c9c79d0a06075413a80ab104e05242e4819912de20d46b589b1153e164c4de482783aa140c41388798c0e25a2413c9d1079226d23cec50303aa1e7405588270a6650540ea482783aa140c4b789c48f3b25bc4e4458d955a1ed4567452d8f6a2a0a281c50303aa09d4055852d079a21e2296c02b0c9e0bec0f881cb070a0e9ca3383ff076e2f1c2c68a3a8a0707540cc80ab079233f41e484111a8e06645548d9501aa127c29587f71235075613a80ab08220754281852d1a8e27bc2e189f30fae14d43ce8835104e280a3cec4111a8e27bc4f986030b8607c41d3879c904f10446a389ef0c16006c0158029004614d497883b7078e21e46e9479d8fae2984978452d8a06075413a80ab0a5a1e7441a83ad135a174400d802b0052008c4f985350c4e24e4887927122e20edc6e9837708011e760ea85030a5a26b405580290046280c07389f30fae174400d802b0052008c30394630a6a0edc1e386211ba624e4887882b0e5a4942296c2e704e9140e0ea827501560e4c28182e7074e07b41e7819d0c3a15a41f686010c26185c99883d107fe0d943eb852d148a2b0c54c83c70f3914b62968a3b15520f1c60e452d8a5a0f1c51a8827146114b63eb8c1d25e2149c544450384ea10161d6883503bf07b420241d583be075428189ac83ab02ac0ef89f313f614cc13a81f11c2e27a40ea855b0d5a3e82281c0ab03be27cc4fd8735253a269c8a1908285c70e0c1d382e283bf09d41c183cf0c3a140c50581ed074e14b40ef82e28a5b07b4a42450384ea07b49c94393a8a609d62818275015628442968a270726140c13a8ab713e60b6496981eb12422712296ca271476289c1c98ab704ea140c1b48a2901550e4e513850304ea284c29689c506da0e4c70d82d71b3a286a1c9c5030a5a09d40558a271a9628ec4e293fd0ba2104420a8b951586) (ReplayFast.packedGroup 6 0x36d2111c0b31b4e36c40048d7106620c5c0dacdad07be4e9a059c0091ae206d41438db10512341c1208ce301660c2c6d5838b1fc236d2059c0091ae202cc0dac24119c600246b881b5064634fc0198239049a09446c68dad1b82017c34482fd1b7211a4513885b223e088c199830d1b550bf602f80091ae20c8c69f80330ace25ec22e830d144e3c8c6d541b5848200246b885f50ace16a42f3859f1b9a0bf411c824d04a236346d68dc10cb61fb41898ced12f6126418e84d903690c4e6e0868919c6017c0048d711b7211a43598951223e088c199830b1b550bf60048d7105fa09346d642fd8482338c69f8033001235c42b3816d047209446c68dc100be1a2432d87ed28ca36e44bd845d23d90906004824f1ae106d66d888251ff63712059c5f70bce0a2414381c6801300246d6824104b202cc69f80091b5a0c4c0da82050c520a6214ec68900c64d7c42340b3801236b4120829d1a4a00fc0598dc1108e225c88f8d7d048e363214ec2fd1b9a00fc0598dc10cbe09040da80091b5a08142d4859f053a355c0c284611b4e211c450893507f6011447192c903fe11749cc8d8d1a6211ac1f88dc909af1d2c9a64461801236b412c8240853b00246d6824105fa373401f85670096489c22e82590166370432f8da7108e228414e89351b1a34c488943fb862a0a621fcc04b28150bf601f80b31b82197c83d8241001236b417e8db907f2363412c829d8166370434482410096228449a8897223e06d410285671b4e0a5c692829d087e117424183f10ebe36f214ec63f0cee238c14e43f9848200241238dac87e3197c34486b085fb06d401f80b31b82197c83d889f09ca227443d8897223e09040048dad040a15cc2ca845d04b2091c6c68689052e34941f892c9008a049c0868dab05fa0a621f8c0091b5a090412382590166081451d8d56861303cc69242418482135c6d3800904b636b2120c4d71b4e338c0da80091b5a08146e0830908da09046de846105420fc46e8878b107d0c266e08ce3006a211c45089350cbe135c6d380091b5a0c246e486830d621d2c6e883fb107d0c266718035108e227c42e84d71b4e00246d685f70b5a0c24692805d0106355c0b283f903e60ad40f4430989ae369c6718035108e225c88f830889af338c8438ce309ae03bc69244d799c60b5c28084d71b8215543b9845d0abf14542ad455599c60b5c28084d70aaa3702280cce30a0203d4683450199c603bc69285011b8211ac2af85698ee64d322afcdc119c6155601a8847112e447c0048dad1b9213f41248d8c8a0300d442380ef1a4a228449a8897223e197c6988dc905920fac6c644d7836a08141208461053911ae25a84db142236e2230c56708ba11a46dc84d9278d0c2615b82af1b9213f46c642f3914a226433942418ace0c220dac0091b5a06d41208d8d04b637042308ce305e619a401a84d720f511860da800904b236b21f9c4691a050bce17981b51036373417985671ba2205494342f39b8a37340da80091b5a0c6c69f803f1286225c44e888910f60b5c6d68dd107f6002c6e6831506360c0c6d58d3f021a36c42b3812102ca486c093838b07ca23b447789312286423c5fb86e522921f5417943318bee179c0e341b5801236b46d381b506620c546e643319b4e0cc40da83b304290cc60da8669001236b41048897113a222443d83131a7e00fc19882fd1b550cc66d683131a7e37441f9800b021a510ca18812726261ed45fb41b59b6200246d683831ba217d42f381b51b920cc46e684610aaa2092230cdd1042a20e4400876b1b890cc66d880091b5a02cc6e08383001606d432f8209114224d442a84610f5a37246d683831ba21ffc40a8dc5107e1d6c37b87750c5a36f435886af08d63dda0dac0b31b82197c6d880091b5a0e0c0058209114224d442a8dd10eaa1a0c6a086af06f20e1c19881b508c10cc66d8833108c30e8410a43318b9a37442fa855f0ace179c412833115e62fbc0e48bf5028e423c491893908c21402198c45d0ace1c4c3c093c71b7a118c6dc41b58ffe20544a68dc4816737440048dad0166363412f838319c600d46958dc909fa229444c8846816700241248dac801300246c680b3036a1b24317889d1132235445c833087df0fbc6e843319aae369c2b48d25066237422b4c0ef0496338a198c2c50d3236c46d383df03fe15ac2b68db505b61d2c64f856902ca0dbc197833105f636aa2b4cdb11b4e0f7c2b585690ace078c84c8836993f369c6d883df05b637143a891128d9306d46d380b31b620f7c6e0865f0412226445c8c9f0d92371264fcf7f193e355a7bfc567008600ec6dc8cf31a0d327e7bf8ce3036a369c6e0865f0412228449a88550ace327c8b2848319e636f482ec0f91a0d327e0048d8d1efe338c03781b51b4e02cc6d88dc10cbe082444f886507be07fc1b282050ad2159c2b68db920ba341c14c81e31ba2022c0bf8c9f005a449404a80baa0bb00246c681ff11c606bc69f915308ba118c6de84e120ba37428a9c1b51b4e197c104889f09ca00246c681ff0ad615a46a085951b92373434e92ee9eff06d41b2820500f609aa0dac0b31b6200246c682ad0ad615b40da822705f506d67bf8db48167355c0da915319c6341c05980091b1a0abc0748d24a2a702cc00482431b19206e3c18dd08167355c0da80b28613))) (q (ReplayFast.packedGroup 6 0x1e5a6d8c22705c20de49b290ad0d761b0417b865504e634d26d6c5290a09244648888ee863f1b2c18f435d8fca0d726d5c31d0535369e7d782911da5368e8a1908a994f0eac9274ca59dbe3b1c0798eee99431d6c7d04c4d9fae156260cc5e90bf220825ecc3d120c52e2e2e48db4964b1c0c49c92c50b22163c8e54661877a0e8433047319b4e4bfa1d6c3ad0e612a261c38213150d03160628da2950f022c1304a438a4202aa480c53323491c2e3858273053d1f8626d82a286ff2a1c5448ca106fe31343f083bd171624040f5819d14862c941cf83a1194e2f6430c9435194630640ad887c9947172c88383670d42051c4d189a722c2450c70e817692030dfc62687e117164b4c1bf8c4d1b5a0dfc62687e11716328460c819d220e443c1de86191202466459249018b960d9c6d8437f86fe2e2c0f6837f17162404a298b2492030dfc5c583cf18320f1c3f18ca11202518c653490186fe2e2c0ce8a89150e4d641d6932b1aed0dfe650837f237e329a1bfcdab120230641bf8ca1075a32942e4870312724b143988ca29b7307c47c44db5a58a448c7904db1828e44126d6cca70742290a6d5cb2512de32926d3c2d922ad326616c91d898ef07ac7c44a4394863264650853523f63292521c7e11716290ca1c8c18948751bc65247e1920230646508ca50fc2052459291770bae1c0c49c8c76920332849328ca48fc3389c6504661a5fa181c2e58eb3154e462449c893b0fba1f848878e8b105e201c33086cb23651a8688383670d41177e20e85df120101fe03f8a428a7314e49df4d8d8b9643a24a5c0ab0c36252a6b8c79f0fd1355e0688bf69a7f168c2d286a29a6b1cfc1674d2b8826105428c80aa9a4b0f241e38b649a0f18246e94d0384021cfa671cbe115fd1cfe3a280ab0e7d271e2b389c699af11d40d24c9f8b92188260ec6110b112f5e9b38eba972b0b5c07d80ef1d892d6631b9268966f152c894908295e7152c9d0908295470c946eb81c3003e377a54dc97b165d289e3028a5292f717f42f693508a032a6ca278501071a3d2a4abc7812235238e30385770a7e4b6a1c4c389273e062a46bc3c1263506360a981eb031909d613a90be91ab4a145ca48d3a21e450c5eb48d1a2c2161408d8172917b469c93848898e9e1d5c7b2430986122d645dd487f83624232411c387104521f60af83d315d5216e0ce9273117a045a428d281241e452a238c5cf12164584951847090371d3466b47c18cc600f4211478b8e9a4a7a372c6e501e603ec72c46e59cd203c477c46c99ec239bc07a8ece8c5f18dc69a4629813223422f3c2f90f55167e59b93310b7e171459e45558d1242c2280d44f1ed50e5e81b83972031133e0ff8201059d11ae8b08172872f0e5c7ef4461a4c61c821fdc199247d0fbe1dc903686eb0b247e7436f87821a8489b4333877a0f8484284cf11dd0c7e33293df12850c7619688151b150c4e241928c8623180c551430986da2d6457443058ea21b2c26286f885fb1db49e54293912e211a111c66920f506d619980b38d1a21f2004c0091ae2088c12b81b51aae06c469f80b31b7237040048d710ace0c7c1888dcd1b5a15cc3f6821117e102ce0048d71044602cc6d381fd0ace25ec2418dbd0526238c18442938ace00246b8897b0446120c6de80b320ba369a111c1b5001235c411183111b590a1e272896112ae4f543584241a7f61ac2111c2231b82338c0048d71036a0d9418e8d3f02da167c2d68191063e37343f6821115e9088e67182231a0e02cc07a8da6844700246b88ce306ca06d42d585ad0b3e0a4c18e823f060a34fc0c88d8d06be36ac0b6833315d106d60da8629044506d66d881b50742090400493a71ae106d61208db10166369c0048d71036a34fc17e80091ae20bfc6d585f5063237342f38825042a088c00482871ae10bf669f8223001235c42b38cf31b720bf417f83191b5630746e642fd801235c41208db10166369c2d585ad1b5a0f7c17e830d1b560dbc11e8d8d06be0ccc1898c0c86df34fc17e82411b6202cc6d38dad07be16b42cf8ce3032205b458a8313902a374217ecdb10166369c6d683df0446159c6798db9048234fc2d6859f1b9a0c4c2b98667161a0fbc0c842419a7e00246b882230ace16b42cf83d7070636b4120830d1b9a0bf4189836f1b7215cc3338375052a0fbc0c88aee87df088c0048d7103fa238c12b823d1a4a37046c687ed1afa4fa43e043759a7e00246b88241061a0bf42fa85e706e90dbe0048d71061a373411180b31b4e15ac2b3856d19da33cc25a84db1b8a36f4330875d0dfe257c46982fb065e0dba189cdad044602cc6d380091ae207f42b3816d19c6238c69283131b7225ec24180f31b790c4e6e680091ae217d42f3831306eb20941088214862702cc6d380091ae207f4111816d19c6238c69280f31b7a059414a84e104ae48cc6e0845d0fda23ea17ecdcd070636b41eb82231b6200246b885671002371414a82fd02ca078c6ab42fd844600246b88db1100237142b38cf31b7215cc0208dd10ffe04a443f885111fe235c8578375096a1fb48fc877b1b8109066d88dab07160902143c567183a36e40638cec84470a1c11180091ae217dc2f38211070608f412b81c71b8236346d680091ae216ac2d68323061637346d5835f0fda0ccc5dd42878166458a120cd5707de) (q (ReplayFast.packedGroup 6 0x47ec16d44479f7e19ac01e907a860b3ba487b822d22c640fc8b383051fee155c5fc825726f90c168b391631dd208b487b807b019e0a8c82484c51fee2f3c2e3874b207e198c2ab80eb1ada13dc786893d0a2a4df4485904b0d4a1b2c182847312b6111c42f5167a2c6157481f51639dd208b48acc0f91fed445607a8ff6a21b1b3c7ef50f7845a3fdc8948ee8897f0aec786422da21a08b4956903b221a3ba488a822d0f0a40fc25f877f2086429c01e84630cba1e3687b8422845b44543a5910d1dd241243c6903f0ef2155c82586cb049e3efc8ac903b0096224496492d105d60bbc12c822d00160c248125159a7c23ba20c1c185030606fa3c6c52304ba1e340769123856e3c3288ad10d1dd2033c2ae903f097e31ea886cee9224644348248ea70f0a444a886c74b1d4e03dc81f87890ef2412c88684f70aad443636590430d063a9c886903b222a3efca04885f112d4436341865908d209048865153837e4784191861922ce35da853c099012e429a8a5c0f71d4d448e7538ee90aba444e07b903ea19719dc94144bf897e12f482492ad2075429e6e88f0c9eef12fc262903f090640ea790c2af209618a47e74eb988ba0974121848320863f3c81f875907e1377e1618f0c825305b4094437586ea412a6e2cf29035e3e226dccea7019203bc543c0a11e191a7e1278251150d08b6197805b02c208b422b8fcf00f2097412790431f7e480c45288991b310e6e34880690441077e02281c6832b03ec81f40cf832a0e6c06783d3206e077ca1c83bd065e1d2c6278c590a5640fc2ab869f1fee089c3628fcf208631de34489748d3f0b8400540cf832a0e6c63b8dc5077a40dc6dc8f0d05ca3fdc3a580f301de03ac81f8ea71dd2011406780930aae08a427b87451f9e412c1688f6d05061b2c82440cf85ca3fdc7c480eb1dd206bc79480ef1d4e37141de80f3207e1d2c22e90cb0906123c81d869f2086102c0208ddf28a24bf451b8c2918461ad408e80d3019e4b5a6e2c2e51fee077c60383c71b8a40dc6dc8f0c9b8b03bc7c481ed180e2c3c8b889a322c20dc46354c7798ee06526dcc1dd1f1133ae161878e950f50bc82146a7a076444c774439b950e06541cd86a718d20ef481b83d318d207246758eb88d4f1a9c81f8db91e42452a6dcc39b0d4e40fc6dc83bd206e37148534f218a76372a6dcc543189d1a9e1cd855d08ba1a9c072948f2872377c6dc94511865377e59e8db9a7fa46b2353c0e5291e50e478684f71c22313c6038b0f22e21f8c1e381471342268c7458931119636946368b6718c217142ce806518d6051c1b58853068e1a9c2064ceb86d2333a543c559207e2a1c654852b19712a1e2ac903f0a86454a1cdc1ed1f1106566dc8195073528ee186835e8737448c790815714760f247bb81991bbe348c46e870305ae236c17888e907360f841368365044e33ac3e98959019603cc07782d1207e3a9c3a280910aad28ee79091231f122dd45d189f313e20ef48d6903706ca056c09982e5044e4ed45a98a3b15122a1c6fb854ca213306c0688c329eef313c0688c6a9e433c848848b74832b3ddc0cc8f8903e2458c1e4819522b13dde5d18f8903e23ddc570510987aa0f2481b4db99b724424891516d84ba3a9a884cdb9221145a65d08bc7039145961588fcea2133e248849163178e0f248ac5163a8ea25bc593510995c22e8c7bbcf7722122d927bbc36b070640926dccdb91f12458c7bb9475189e45946ef4f7798d63ddc6675165989e0b64654516396ea2e848d48ba29b8b0b646e25159a06e0f346195157995a034466951538ab2326c29b903ea297157463c8549207d44a607a8ea6a24b0f241de8b76a24707cc7c450f3857e40da701d0f319e136b65938ae101a22cf26b9c6e30ff923568b88bbb21b22d1a0b3c04502cd177e46a8cc0880735cc201452f8e6a36b2222c52f0b9e1f8c39a84450bbd28a63f38a289a43084417582648feb1f6c1b487f487630ec440a8d2125012a1e10883b10e2a0bac151933f014a08441bd8a8706a208b48de8324950f08441bd8a871c0528ee175821114752a1e543939c92031cd4480511b86d22e2a69bc05f1a6d444e2629048a20b1a9413150e9845634d2293c1d90b7510162938404a15f1a3439d4d939a56364a843c3af2869206e32c881a95370ed454d4027802a009a4e9c41313a53b3601a86728f8313143e04a71803a29c22e6c05128f911362e8844c82d717340b540a3817a028a0f3c1ed03cd2f062a48bc087271dbc1c945b38b6645fa691c3c91a452fce10094708f171a0c3c54315a6063b340778bf282733adc18a8138a0bb1f9c82e506387a636c282ec5b50fca4a827fdc4f91ed939860758e609e1f3fe40758f0e9fc3144c2dd4525893e14924e9c63d0c9e274a7bfc9610df13dde5d18f6b85b2377a521c413082a290a7a5c42909dd3c8e0b0822d06bd149629292929e430f541de90368d430f043504e698ace498c88c4e598a3602aa6e0c6f31b810b360ff82010599345e2f685fd1a2d374e6e983269c3b0afc81a4ddf878648424e9c73f082a274c0554137826e0ec410b832c9a530ec46944dd3a3ca0c9266dc2dd19b537461548fde8e3b1c749ff4dcda06e0f748124823826e208a6dac2eb1b6937268eb8f689b8b0ad47fb4dc18a7e1d8a6dec367240e4c626dac7110d82) (ReplayFast.packedGroup 6 0x48c81f83050f2e0d062a08c7a860b4ee481d84bb0a8e2842091d0491f7e15742ab84f7121e1d2c9dc87732076412c0fa86cb112e24cc857808384963f3a006c031001a020c824825120860a2402791c501923f7c05086cf1e1a08e42aa8fce810700c400680cf1fee3a9c04181951fee3a9c091845d22fa07e682490430cb23fdc3ad804f0142032413e8fdf0d9e04a47e782c920961e3c69886830ab2254427b885e82531a2435889351169048e7fb8ea722fa4dfc2ae40839fee3a9c82481951fee3a9c8be8ea7024611742e6903b006e198c205804f014215a4064904b04fa3f7c09481f90d961d4402f84fd0d1a229445488ab223e253c4a3885d116e1f7437b808305b60ef4a31422d82b600b2091d17d0aba155c2b4874b09ee412c3658123025308fc7e7412389fa4f94857400d9d4e412401880cf1f7e19940948ff72812228449a800d08ba03bc786812320861d6c69883f106e9048e0ca940908ba03bc78688972222384429185cd207628449308605096e42fc49c85692096048ca0480ef1e1a225c88f84fd036b0aec7e7400d9d4e033c0188129036a003457e855c801b033c0188fbf1fee4124a0481b50a46225c888911f1c2251dc81d800d1422498430284b7217e24e42ae8773209613f47e7822d02473f7c678809d11cd0036018947720763efc01a9049281206d44508855113a21ec44b91110cca0c147ef829b0d9e0a3478680a101921574026874b0ee63ca437c904b083233c4006808102450c167fb9409112e447c2ae8773209613f47e7822d81de12fa0dac1951fed04a68248fbf0cca3a9c094903f281206d444b88a10b9a01444998935208647147ef822d08ba17848258d4b1e1a25248b2422da07e15742ab874b0ef213dc84d904a836b40ec205903f0cca3a9c01a81f5112e227c450885d126a06d42ae845d24c208b40268f290682410c2f0904b1a960aac78683051fbd17863a68d188683091412d8fcf204a017ca30422da07640fc753866503ea228449a81b50aba117405a91c5045a3f7a182c05d2826020c08e8dc4845b498485f894510e207d444b911105ae08b47e782af051a3c32116c949020106d63a587890ef2410c82584691a3104a67df8129207601443328ea72812228442a85410a96471488686f882533efc753846500af12ec50840319dd206d4182903b0062120c81f83411f7e0c1481d80312772410c77481b5090640fc06791590cbe3ba401d90a700ae4e8c43140578a8202ea018cee91d4e4454182903b00ae33b47748ea70062455411c824d0251015e7748ea700ae44547df8ee90bc23a9a02bc305207606d422e8ee92092015c24193b91eee40fc1168341849e4562116d043209240fc3ac8ee91f7e0d047e7822d05461e5c5ee422d81da08b21a0c3f126c6433a02bd0491dd23a9c02b9114825304fc0948fcf204a0c3479488752822406202bc30520763ba40da83410cfa015c5098ced03fa3a9c208845d0db640fc24090430cb21f047868d4b20961d34a2d8fcf00ea04fc87e47c181d23ba236dd14b1dd104a62b781ad027e40940948f2886833a9c88a8fbf1d4e11748a5903f0902410c0748f0d1a96412c3a693dc860b06d4182845d0682219c7748ff70f8241244b0848f2086197436d8fdf013203ac78684bd209633c445888571a611b6e247847d0cf201240fe86db276e09fc39485510eda186494d80ab0122022412988512176409495981c50612078a4b0cff71dd203e481f47c188ba3ddc33187c109ca03e43c680eb12c240fc04c8f0d179e3f7a433c341049e0c12422d04b1bbe3f7a1a0c3051dd206d422e8fbf0cd6219c82483411fee03e481f848f20862114450893501d637566988f0d209612f63b6934c86833ba40da830510ce41248538fbf0cd611743c684bd207e1e1423e85591a663f7c6e8904b0da20d040fa46ed8dda3c326e8cd4b05623c347e78949112e07d2699c27b0556375495d478d807a1e32433c03d08ba3ddc3e084e511fe258443380bb0132025c7ef8f0d179e40fc07c82a91fed2f3e24782c32086206c82543059dd20c148948ff6860b3a9c774803d1c2638541828bcf051619e4a3f8d330f0a478439291530c321b5c36c9117104215640d38319061a3f5c79482af204a40647e7816d282221d4a184d33a2263a9a5e7cea71dd200f40da845d209213143e088ff10ce2f3a673c2c320952f3e07480bb1e1a02646e843059d4e3ba40da845d1f7e0c1482485e181ee40fc85385e120863b3444b911101d23c346a582a9209633c47ef45e18f0a19b46998fdf01d2156478685151e410c167df84c5142108b61578f0c836b3ba41168ff721ee06d481d928d009637dc07592c91e1906d687b822d1fee3ba41829167179e1d2c07c903f0efa1db4821904b0cba17844318857114e410c3418253047a40943578fcf036a4be418690188bc301240758f0d2592155c11e82530a263f3c0b2803d0cba033c7098e111c2a3e240f8817f03d6061c0be8f290b761f4c8ba80b7211624e488785e11a62254449a911f117e02cc8838ce68bc307dc20585c708be10644948067021217828bac0eb1e1a033c05d800701324c547ef82bf029237345b7516388c6108a5e7d1670e960c14774822d1fee033c7df866b088e228444c8935117203e481f877d0eda410c82586830d5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xca03409f8cca51144ad895f223e43bc6c18001280d01fe16482bd1e1a3f7c36790e70519015e8248fbf00ae3ba401d8ff70cca003425a9407112e22848888855187201fa04ec24b006101fe07594471089015e8248ff71f7e1994018800d096a384402284db2076010c02b90430eb6501c508807f112e2274450845d223e21ec42a893510364f5437f86f920961abc30586cf0d9a3f7c98582c31322266478688e7124e35f47108fcf0216048403781650125015e7df804320923fdc3328e110d4a092c7e79407142201fc44b88a10b82447c8888855288e412c02b8fdf1a220e6c12f8007013a409202bc52300f638441618f0d00c60a5c1cd821d0d1e11cc4838929067a0b0481b403180623a9c7fb8195001a138402b40319d4e3fdc02b8ea71fee00c40ca409585963c32018d04900623a9c7fb800d096a136c81d8663012a410c3ad942f050e440a04acff72092025482587730d26027a051cff71b9a1004005409f89b6137c7098e1501de3e247868515086a432204ec6cf0cc6225c44f88a1223e44442728855043a344421386fd06720cdc04e809f0c16178a04ac4db2076198c25a944712b6257c88f88f909fa440c7e7823f208500c67538ff7001a00c402b8fbf096a1384273903f2076119450840319d4e3fdc018805781ea3ba2018c00d096a3fdc8248fbf0cca3a9c01a940711422154a23904b006245f47df8ea7006a501c44b911f05923f3c130805f0706087400582cb07dd00c6063800d819e00c40068057012a028c1278fbe8147385470980950522015c02280c90146410c05380a1034247147ef8109207e048c3b79127068218bc30c92a52191048e81f8f0d20961d4c27c86d11eda090c7e740a38efe19b40514109812a0a4402b80450192028478680a7238a3f7c7098e150f0a048c0fc91270ab2410c9d78fd720760ac40218fcf0d120bcc86f409580ae025414a8257208608f47e786791fee01147098e150b0e03247ef80a101463c343a58d7d115624dc08480f3207d042612b90430cf24f5c0da903b2096197484d93ed09ee473204ac057012a40fc7fb80450212032405083748213015c04a903f1f7e3fdc0228285017a3f7c10690430ebe0b1c36a830508ba042481d841119e619dc50984bd1f9e07fc037869d08da4bb432a87c30e4111b67098e1500de11b41ba44bd8cbe1a241f8895112a6447c44c8221000241ea236c1ff0d3a42ec52e92ed0f42145a182d2ad2076118c08442c7a086197c7fb903f20961e541a0845d1a6225444a99111113233c4001907a841b0a147ef93b92076020c8258769068211749dc903b021315045084083a642225c88f9111287e020a04acfbf1fee011437480b50a460b1c37a80c91fbe0254084904b0eda221c2ae8727275e117410642c78a461ba405a82851fbe0424825876d269a1574786845d0906026c106d03b2642498450888970c0642fc888893b04de245436984ca82130424821865f041a11742418d312076254c44c9320841b042482187550aae4ab427b903b21362a9499041098efa507202bce131c2a015c1488109009e094433c8239208651fc82581f9207e1d4c8258fcf009e161c0648fdf01421b447fd8f0c83f30a443c280a3019104267df81092086197c0fc903f1d4e015c1488e131c2a50b4a15820d092a014433b8a0b14264aac22886d7241e1ca2106c46d0682432c6e5876f2076412c34186b112a623dc2a091028213015c1488e131c2a359c1068619021107e67538fbf00ae0a4416b86e90a461e142ae8559224e11742278d330c323f7c0fc90430cbe0b1c3968d4b28fe3c349d7903b092e16f41588fcf27da0fcc3b182eba7664e3a163cea7224e18640fc904305220b1c33a93af209a208481d85f91fae0284064804d1e5251048d18dfe858f449c30c82911c263854084872483f30a447098e15041a042688b81a91f11015e0848056836b1db44434109809e0a546dc8ff680af3a9c7fb81951d4e3fdc7df803500ae410c32f810908ba41ec32f88a1126a03bc6ea41099f7e197c7fb855d0eda412c865903b285e34c4a13895280af3efc7fb85cd207619ac3be855d08ba148c37480b527c6498450888970c0642fc88f9111127603bc48a8f0d099612f4251904b19e213f40da8fde801b00c4067800d0212093c7df904903f20b1c0fc903f08ba015c81d86651d72254c44c8208858f40fc4eb82eb068107e602291c51fbe19943678123208607e422e8483207637440fa904b114224d42f041f98246410c2ae877920961a0c02291c51fbe090c1758fcf019242c454341238f125072084c031001a033c08490491fee048c81f875d008a161c7ef86cf03f2117412b90430cb204a411e8fce83f3048c81f834104ae1e5a091cff7008a41249eb903b0cc6161c7ef812308ba123c0fc90431e1a1d6c14693ed116244447e78857116e34c416d825320960b1c6e641238aba155c12b890e821341247fb8fbf001a033c091845d021240fc3ae805720764ee43cb83050a822f72182d0491f7e3fdc091845d207e0a6c182837581e63c32182d03f00ae40ec9dc90430a821e2c673410988ba199470885230906123c81d9043008607d4930875b113a22842df90bf10f6215449a8939127a1ac435a89310c5a1a1434386f71252342c46c816902120482091d0491f7e) (q (ReplayFast.packedGroup 6 0xf1c5ad43ef8fb648821dfc3bf0eed0fae3da837e8737365c5b44375875e085219ec3d3255d0ce607980f91c950cde07b8ec2860b182c98542f3817a42ec0d79368858f19e414a8728852f14ac2a08c58851b18640cf85fe850f2c3c1b58c06850b185c92e424f833a0f52126c413082a3962120c617239108fe30c820d841a06fa11cc19d1aed08b605f8ea9249108360e3819d03e507e637d862b0dfd06d62dc941a80af015c7ad41ad88ba1572036c06d131906562f5850e830f17b493a41678a92372a094c5470a62326a091c7f913aa1b72085c18702fa16ea084c2ff0f55033e30e8cb4819349cc74740bba4e607a2059c1b72036000a02bc0571df502be3d482fa813f059c135409d93020d7a04ac1ad19d901fe0ee81f280bf4444a1f405781de39aa01bc231045900360c28f84800f117421e4003836e06a42ff40018002001c02b824f1d4e003401b8ee9013e003425a80010006015c1278ea704a2410c158809d1f9d00de1278ea7096a139c128903b208608e4126869f0cba00dc8818fcf204a23d427288ff00be1a2432b40579f7e001c0018001001a12d403f8ea7012a3f7c02b8ee9007600c443190ef20f6197c12e904280af0ac47e78fbf056e3c3412e90430d12015c96a90de814700c49a181f480ff000c000807f207e03c4891407f9f7e001c00684b509b2138481d8ee90cd602547ef803126864f8a003c00100064124003807f208502761f9903a80ff0ac47e7868905563f7c36790b12245001e0008003000e01fc7e7409580020aac001407fa09209447df82ab1fbe0adc7868949112e50248b6400780060ac400040038002003425a904b0006001c1278ea700fe410c04a8fcf013a3ba41f9903b013f1364889409d8d063a9c25a84e109ce40fc81d942f0ea619741209102812b000411c800680ff0004128800680af197c25a84e109ce40fc81d804322c5001e7df8003001a12d402b90430cbe001c7ef807f1dd2020e018934327b101fe25a84e109ce020c81f40579f7e000c000800d000e3f7c825825d048a3a9c7e7862909fa3ba445284e7113207d481d40078002000c7df800d096a0aa478682831dd2429c01d80bb10c6001c81d84d901da40fa003d0ef2125000e8248001000e410c0018057049e3a9a02bc0032096003425a881b12b6447c02b83eb1f9d015e11c80008007412c00684b51036256c888911f0002000c7ef897d1e1a0abca1f8fce806300ec87a4003801a12d440d895f21de3efc7668ea710ae256c88f874d0402000c7e783f1219e501c4ee81f508ba3ba401f8f0d20760294794806b08223aa4968400780020944000904922da3efc332904b000200c47ef8007006a199415786ec8063199400180079d5a3f3a001c2a500033fdc003903f00ae410c03f80030062003404e8ff70ebe12d4273903b047a19742318fcf0d121ac44a88953223e23dc11080010845015e02b807f9f7e3fdc03f9043000e40fc001800d096a025203fcfbf1fee0034001807f000e40fc04e87690d2612d4273903b14221174830407f800e40fc7fb904b0eae000c018800d00fe015c821809f1fbe1b4404e84e7207608f4231865d02523f3a04fc007209601fc02b8795000600c481f8ff70eae00347098e1504fe112c30a825317f6409497c8811015d01fe003903f00063fdc00684b51f7e01fc821809581f23ba427380839b0a40ea03fcfbf000e40fc7fb8375000e40fc7fb904b000600c400680f91dd2139c03f903b01063f7a03fc285057e097c05140078006001c018800d09c23ba426c903b007a12d403f904b0eda095c821865d012a3f7c04c80bb0f1a218c22e88a7047a3f3c6be855f1e19025603f904b000600342708ee902123fda03fc003000e00c400684e11dd2136481d803d1fee12d40338fdf04fe094c05182bf17f1019e04c8e030175001e001800d09c23ba426c903b000e218c8778446800f001c8258003001a138477484d9207600f47fb84b501d602ec7868099013d001e001800d09c23ba426c903b007a3fdc25a8447112e227c88f886501d602ec786800701323f7c15d8d831f9d000e001903f2092025482186591fee1d6c00684b500ce01fc7e7868901e6033a04fc2c31fbd01fe03f904880cf412404f904a8007412404a90430cb23fdc3ad80030062003425a80671dd202cc825823d1f9e1a240648fdf02130b0c5fc40b3a092027e0068031000602547fb90430eb612d440d895b10aa447c88888bf047a3f3c6be943f01660b6c7868fdf078243ca033d049208612d426d80670cb23fdc3ad84b5047a3f3c34480c91fbe094c13e82c10145019e81d904920863fdc708904b047a3f3c0fb86830d96102c32c875b0f16206c233845f12b6257c42a911f0c6a215c45f80b304421f7c35782db0782019c5df9270812b000c02bc2570061000e7df8ff70006410c02b9049207e1d74332800d096a02547e78689013e03cc82580cf9e1a0b0c7ef80c98d9e4bdc45a40959f7e3fdc0018057209240fc01880c9057a0a6c12380f3012a028a064c0311fee410c81f875d0cca003425a904b288a1e2c341895f08ba118c87788572076091ca0386af204a00fc97c8d0d1e51027607c8ee8800741247fb8057207e1d740068fbf0cca12d404e8fcf013e412c0798f0d05863f7c36786f912b6257c88890ef1a22) (ReplayFast.packedGroup 6 0xcc1a293871712174c2b88e09270a2e4a019c14706d61f6c1d4838302923df441b82ed07fe0edc920924d153e0dc44c588cd023600cc42990950686070c32d81971b6e1e6a1abc5c9154e24ec745893d0c2605ac5ae936f2202215c5af43458b920d5a174c2e9068a117c3ef4345868a117e1d4838308bd17765b283c592de2bfa1a2c2e907060d1461a8c2916ca034460d80c704220e943748d5f08150d162ee82e907060d141e288d325310d161b587db028e0e0c41391bb133e046c03d83448bbb0ba42c28b3f15fe2b846d68b330c16031c3da9299111a3a2c4c383a485d30e0c17483a908bf0b7ca1e42e985d216142cf92d90ef10ba617481ed07520e0c5ec8383106e35a2174c5850b3e21e42ee814905d22dac5b187d708be4622174c38305d20d5e553893d126245841ab45dd90f216142cf83a907061774992883705da0ffc1db8b01136a2daa2eec38311e60edc31a888f127a3c74311908f0bba485c5cf48798b0a1fac582887915a91fae2c287eb0c0e2592479c38308051fae3f58ae690c71c5c0c343458a9a34ba174cb9f211e0ba41a2435790a60d5c1b847df8c5e2e8a3d5c7df175516160f8886324722fa406387ab0c26358c2c247ab85be04cc0f883a907061eac479840691eb0ea409a9345018e4f42479c2110e6215349aa48e58f0e1dc469548d38c6a223a193c3cd1b61044e1968113064d0d163ed893d25d20d123c5c78b0b6e115c4b9478b9cf214842fd80ba88bf172c5538939221e4a743eb893d126224ec74586b70c0e158487187b51a0a241446c838f10061fbc0b48e7f0b3a117c3c548d1a4e218d44d148bf8aa63d2a201c40307fd22de5f383ee91573fbc1c88fd491171814301837e910f4b9c0bb485f95b6181442f45818e3e031ca3d8b2f21461604906487f80c22e3a43ad10916c9219e19182a290c70ea4060813127a1217e2e48adb15aa1f5c2a08502908b04d497d884490bb2e940688cac90af1eb44454851827e06fa422ccbf21751dde2a0877690533f8c80e4823a4ca0722284c5c30a11206e7fc8eab01ea3baa3f0c4d90fc120468ab8ba4900f390452247eba4ca2d121adc7d706b51f7e99e8b448f83172c0a2885921651ee62e58145279e42ca3d9c16b12791eae1d78d748e931b543a447798c4624e4381830916d1087e151829f0432087a3bbc54b171d1dbe1d7832d13120a6a398c3af1b551ca607185648e4f011c196470b9bba178a062c733075e1c7c38580c505460a7c10c82710caa260451447258baa23cc411939c8acb115c2b2470d876e4852062c3af01891bfe827838d1fcd1bf629a8c5a8df7080c0fe83268df320d465343f387a20fca37ac74d20051bb6108832a86bb1a0c1ac906285ef0bdc1ae46dd82363aba36dc21310f91b4e08d832c868b24f4498836b10a61a941a246cf8a52522a143d3fd050d1ad602593a48d630f0465146af875e4c1a34fc3af1bad0c4e97183128d3b0ebc72243ef86d60fba146c56d051905661d781588d1f0ebc66d4685875e1c32195c3af06550cb61d7832c864f0ebc1934325875e0c92341c65313a519f61d78a54868b0ebc1a2465986b228c232bc3af11c918d61d788d08a9b0ebc2a645e3948628222c2c3af1c7511d61d7858488e30ebc6e9431d875e0c7221bc3af2415102e1d78d8a827304e43f543b381ca02ac23a43af876604e21bac47112790c268c39170827304e41ba41d1a0fe32ca09cc309086e0ebc09c840b077a2fdc93889a710c22d4c0688199213a2f6c6d781d082730ebc184839f0c6a054c8a281eb02720edc2f191a117d9178e18485e28c6b0c2420585e3075e0ef41cf92fd15e118be5e38c328613181c2058309075e0e9e8fe945916ad0c2620583bd06120e9c303839f02a620ec1d781eb291e451409c82bf05960b147a392970b0e3acc7aa8fb10d1a288c5f888070f721ecc3678bbd11690cce39f879086130ebc1d3839f00160c2430383bd23fa2b4c97e8b5686130e9c0058607073e0ef4a2c833315ea0c24a31833d82be1f4c19e462d8f6a228a30ac535189517b615982cb0f21161e4c888d31331070609d8617038110de1ba84370c2a10dc2f683a70b0e0e7c7b589f68bdb10dc1cf85ed02a618b40f591450272333c1db91a1198518b62f68153086e0ebc0f5948f02724b4c0728bed0c160e7c31789a11d1618b2317d17118664ad4611462da6162fda2f6c4370bda18561d78bf48bdb0ebc21b839f081617b45789451176d17b61d7839f28720b6448e8be4886f0dd41d3861502b60ebc2f68607086e449494b91fd174d10de0af84370c0e51645fd4437873e297c5318c6f00c24a5c8cf8c51076e1eb43da861710fe50dc6318589086e11d230ac40b073e17b41d781c928de2fea2f6c40b077a0e7c30387308bc70ebc5fb41c1818607022f0c3b906d20f822e0c22b04c9161e1d78b528ad3158430589028abf151c2a08c3c8273184c09c416b8a920204498890b22c205ac5e044739dbe11cc8074555a3ba30aa28bd21f0995143e1e081c889f31eb468344df9cc2395a25fceb11cae131475f4473898a3ff2236cf1b269e3eca233c0eb01f23c4a232c3bd07e1112e9389137181502766f388290139111e13884b0801f17441b69139130a26642cd800e884f45c457c440b874e27da1f8c3c907e10fce9ab8cd687e3))) (q (ReplayFast.packedGroup 6 0x5360ce8613075e04fc0ad81c707c21eb40a643e1827e067430983af038e056c1f0814d9a2a0534208847580a221f21bac0811ada151c1ba446f986e2bb21f0c00b0f9a08548998af1040f0db4a46413d936226bc09e41c183822fb20f1c88b0c4507061f08aef0b96081c5a8819d142e2854237800b03c60f3c5da91710fc60f1c18489a728c6222c1d79143042a2ff40e08627017e216c8ed446f87c22bbc1038b510d622ed4a1c8be30a6a47ec5f843e1840e2d44a47914502a607ac06583b708de002c23a8bd10ae22f8c29a857b0bb60f841b290b88bb711bc005820716a207ac0ce83a10b23466410a457b91d223bc48c914327cd15c61038c0916a111d61038b51291e24bc237800b1ada24e448c85470b8e081c5a8948f019645149e685db11ae0f4c5da446f840e514c5a8445fa37e0852103cbf10fae0f2493889a722860f248fe8d7b164a222c4ac8d6d17c62fbc0658bd10952081a1a0c2d706820d12200c0c719110fde3088f5c875b04d46c843ab94a21cd452f43a582ae28a21c1d361202241cc3af906a86b30d647ff90070e9e40221acc3590eb21d4c80643598dea40021a2cd590eae1d7483743418eaa1d7c833432996de052462943278bd245aa17ac23706590b7e4bd93bc846f207c14a832883db17d42f7932d241d074e2a4900480670d040f68032818b483c9ba403380660d141a083ab070607c4062823715722cf45d18abb075a0b7c6a783cd199e0f2425581d3112a32ec4d4882f0e5a056c17a870a846f03141a081f100660d141d58383075a0b7c6a783cd06b2056c17a823708be27fc5d3846f21062e4449c86cf221e2e5c3858ddd0e5a0ea441587d3064d08de1c1803307560b7c1a28d4f05ea1ccc0ad83cd068207c41d6861907ae0fdc117857911160844961807b0f72046c8b7831d0e62202c3e583a504e609c40d4894b046d0fde5928b40818b0d040f88033068a0eac1c183ad05be353c1e68359018a0bd4200896f13e62e842378579171a2e642a1821126ca4b0c352807b08ea17745c187e71b42046c1fb44758e660d6423a4401938a11bc6d640c587060d141e68359068207c401983ab1a9e0b7c1d6861907ae05242e4815b0e660bd406292c5127224f4887893122c24b0c03d84010fae2f348b7811b034e06bc0b883a5028620344a5865888eb11d43848656880326b495a929d08022b72062c35910fe27ec06242f58182434c10b82f488df0d64062c0c701891006396870a87ef0ec419643c5a6f224b4151434587ee0f141a0834503da2da21a2c34103da0fdc1e2834500660eac1c189df13b62b545b286190ba21f5c20081c9238e20d438a8cf90d0a34f41db87f910661eb4986929488030b7c3eb85d113b6277c1d58383210624e449e910f126249c495a929d076e2d843968401042211bc3d683b10fde08ac882446f8422434c8b78d29022637741d4890905a90ffe8bd86ae87ef0d041a283c500660ffc22f81ed174645c42e589a70ef2450c302860321062e445ce83f7174d117e0f68ae487ff0d040f683ff078a00cc1c1845f1a4a234222fc3ab07060f5c22f846f238e20d438a83b7103e4c34925446fa70e21fc5c2857112ca180c5cd445f9a12420a1ffc341068a0f1401981ed15c217241e38be122e2180c4d3885f15be450c063871f1ada4b1456c88bf15c50f161a283ff178e0f12203c5910a921ab491192bf0f5a03bc8f4881e878b072c1e287de87ff072c1a2834102922f1c58185cb1a9a307c3028778868b07c41a0c57b068a0d0422f8ba2868300cc1a2857b07061be41a083d7174237cc2374341806615ec1a2845f07560e0c91d834115c217441d586191c0e0e0c5b2836b05be33dc98286a50f5a383c1088aa31a522424131434188be0eac1c1923b07560e0c5b282df24ae23d45cc8341171a45c44d089a30d6e242c2ef8e1717050d162bd838300661be41d5923b08be0ffc5d389ff16d234241a243ff80660eac1c186f90af60b7c22f83ff080e0d043bb83b70b024aa444545818fae172497843458a9627f484190bf15ca2e742c083448af70e0c01983ab247618d431780330c32072c1d58bc70c6a21d4063871f0b022a6c40790a3104a51ec614811b0f5a105c2e190d911fa15ea31ac38300661be45e38b2503910d0630c80c70e3e203c85188671049059e1a08166864f0d64193416782ce323429e8ca88bbb442c961458586b2030405e8447006e0d82223c0c127010ea605e8446864f00dc923403380660ea41c183cd1a9e0d6441b936511ca0c9a281ce7f071e0c1223ac35908e9137e369917288eb084485686c327f111be0308ca8880747f45714357823e04744244345a1ca211423742ed8a96140a174c84521c90a066b780e189be03bc07a8ec68067117c01987df0b0a00cc3d5860701c2172c3bc40e1a37e2b9204fc0c710c64ef2019c45f006616142ee803305d20e0c04f8d2524e2268c09f8474813f00cc2c28bc715c100ce2e482e90c2616141d4838300660d1420189db16d6277c3eb8aa70c0e24e449d893d221e3a2c498882b0e5a0a0409f835703920bb4108832d0d3e1dbc3d687c7003e005c0cf82731ae6200c3f790fd277a37e437486a501c2027a201c033068a0ea40a488f3076e26d21a2c58507520e0c56a8b0502924a5c1db840280670ba4309856f0fd6) (q (ReplayFast.packedGroup 6 0x1e3450882d901323f2480982771fd9019e291863d0c8a1b1c19e803310820a3c1da8411049a0ebc1c485c906fa13ac821905b1de200f4310861f127e25b43b0872d00ce290c7f482bf20a20f6c43b8a68876b00cc301860715650e261478033067a193c31e87d11562299c53f8389139a04cc0ac428f876a0a3c1bbc37700150a3e019833d14b60f4455b82d91576164c327863d0fa2210480983b50c961914391829104f60a3c1d390d51aa241d21e8c1c1076b0f843418a8d157600cc2c98ac3067a193c31e87d10c962adc390884122bd0df601986ad09d50936019858d159500ce19e803301560df41f0824d0a96148c695872d0e8a298c4fd90f9155909361be803307c215ec19e803313ce0ef4126437d87a2002a126c03313fe27bc4f986030b0100ce00583b5006602ac20a84130d060394a1c883f0a420934291837d07e60b6416e864f00560bec7fb8fef11560e2c1608ff887e72b2c8fd8ab687d3067413343e19e9e2aea1ebc0ab082a104c6a180cb0036008c049841103e627a404085470382460407e8e6d13d61e042628e7087a31c7c1bb43cda62607221bbc0c706ed0e9e0558411082a185c06393228713152404082d901561054209908f166e24fc065896d0e0e14821c2c80d00050df60558a5714b6180c8fe89e714a650e451643778c2e3c0a1b5c3af053d0cf6019800a85df0ebc6ad42ed876a002a14fc29f00150b9e1ea883d08ca3e52150c0c7001508fe00d802b0ca60ecca47421591161892109cac30a822a620e0c0ab0a9e1d1469541978542002a0c7d429037d04f64a08aa681ab03bc07d8d00802b33b48d5832c801704f400a81c101aa084c0c7800b032e07cc249913d0f5a08541d08eb4832f063c0058213002a070409f861301aa07bc0a68197155e08543e682e6831f084c00a81c101aa063c11f85d305da398c57642ed842625bc00a81c1047e174c10980d51cc62f5211fc0150382084c06a91b108bd063e09f86130baa351c1c2923903e22fa44968411031e462c0a64213802a070409e80d516ae1724109800b047e08545538939221e0bb48c788d485db035409e801503822d5c2e4823f042a2a9c49e893112763a2c94b83b70c0e1f5c09f861315a60bb42e9936f220238245a687ad168e200c6dd82e517990bb609e8ad3002a07045ab823f042a03542e48aa71272443c94e872d127a45844858931252e0edc109800b0fae184c5a593870a8e05ac7ac8b4716aa1fbc1bb82ef0d4a4944113837d09ea4a2a11fc213001604f400a81c116ae184c06a913d16ce4a6c569883516962d543d98d6c842700540e0813f075e04f430983d70426085489e87cd047e07cc173c97f1759084e06a813d0c0e0e9a0a6c613075e36fa09ec0150382184c06a8213027a002c1d783ad15ea17240a68ae907824d7410a929b08dd04f6109801503820fa409e421381aa067400a81c10c260ebc93e813f0016071c1098a21143e288c51286b11776056c33082150f9a11d468a4213802a070493e800b02ca05341b68015038203548fd948d0d62151c10a929b175d07be1d78850802b0054109819d03de03542df860306124b3c5dd4015802a002c61880d485c71ffc1d0883d1f11099e1d78d7683df07bc0f5821381aa180c00a83a7001507be0f780d50b7e180c3118939221e45c400a800b1b2e2eea0f7c01503e603542df86030c4624e4887801500160ef419e882c802b15bc1eb8cf504260054a4b80d4802b099c06a81c9211e035430191fd168e06745038a0505ce0fcc0098015022e08540f78bba84cf03541718b25168e06741e8826685c71f8c06a85bf0c060bb2133d141268e032c5dc8bb284270f3417141ef8fae24e449d893d221e3a2c49881ef06ca23620f7d27121ae0c120f3c19f071105d69ab83b3228104e61d781be81ab03545db8139178e2d4a09cc0d5176e45c44d188cb22c224c43f1817500160ef409c83a1042a42ac57886a1028e0d9c8c982d9068e2f4c94d81c10b3e2fdc2b091490fea16740bb87b70d0e464209cc175001603545db9171135223c42f08bf681ab05d400580d516a60f845fb40d582ea286450d85dd0e06055c483896b17ee034491e92a717b6032c06a837917ca0ebc099815b0aca42a4937822714e200b45e98bf5107e1c940458213080e04e4133417582ea07c47da417597ee07bc5db8175042a079c578896f081a2d4c93e81c083df079c57883cf169d079e0f381ef16a5079e85b92390b2204cc1d78a1914362fdc068943b17b505d630c83af17ee11ac5ed92a901a207045a985c30c1207bc1e7935903ce2bc45db811b0b4e050c2db8cf706d645c435289a113461adc8b091f1198205d420b92cd17a511ae5fb85df16a607bc1e7935915e22edc08d917108d6268a2efc7d70bbe030c1d78a19143638c457890b7010a08b22efc3af247208e4578896f16a510363da930880d301a4348840c87c30f842ef948d04290f861b68af103d6523c8ef83e08bbf06744498af117ee17442ee8b53033a286450d8e1b077a480416b86a502b61b6c9fc45dd93b22bc22c8c0c3008a01445ed90b71a8e002c0e085dd06ca0dec5db8bf701a21f6c5a98985033a07ac2c845dd8266062c0f58d5716a5176e6d9888111350f261e4940d24e115ee44591fc8ae3181c97843e1875e07ac0998817037d) (ReplayFast.packedGroup 6 0x2a327ca9b0015192e8b7800a8a9b153400544138826002a322c917001518f68f5800a87db0fb4005463594c2002a317d2c30015189e9b2800a8bc7178c00546259c1e002a1f0c3e10015183e9de800a8bdf4d0400545dfa1a6002a1bec37d00151676384800a852b0a54005428b8516002a10bc217001509f613e800a85130a2400542918522002a060c0c1001509fe13f800a84ef09dc005427b84f6002a13cc279001509ce139800a84e309c400540bd817a002a108c2110015132e382800a85c30b84005449d8e2e002a151c2a300150d1e38d800a85c71c4400542198432002a14cc299001508de38f800a818b0314005421f893a17e48fa84ca83e3087c0054069867a01a2011c1f1004501a66348069174217bc59d913b112a26a46cb8cce80d331a403486190c26185c6688cc30c1e32a2034c5ef167631a411b84f7287207241e087e306ce051c3179171134645844659193068e323494d8cc30ac21714034859c846f002c0ce90870bde2cec6348ab5046e046c09f812d198611ac2e281c915ee4c6211bc6250016067484382e3060e17bc59d83af18d22ad49de81c7017a02ec1db83d303921f8c1b385df0c4e18bc41f82370f5a4c246674237846e0caa317cc6919a20e8484246279e560bec32487a90165177e2f78b3b028e31a41b381a305e2177a312c00b033a421c2f78b3b18d22ad41d9812d02b6068c0e482f106ce051c2efd3370bbd0b8e0ce83af00162ad470782e30386381c096861f87660322171c3af18d218641718cd08bdf0ebc2f7819d03d64394661800b165e32a463490ab19a2183e6778cce8bdf45a45d081330bde0ebc0058ccf107e034416f8ca88bdf31a40058cd107422374178858c8bbf0f049ad44018802002a116c3af0385030e061822c8bbb0cf45bb415982b2002a2d9c13102560eca2c9c619256d164630c882480bf447c02f458d84220de419245738ae6411a2c2c1bb25790f260cc83c885d31b841bb401b80360ba2223c01b088d07b600d81ec818b006c06245658036161210fc01b043d13d600d8ddc89d7006c3c544cd80364e3204ec01b01390bce00d82f28247006c091422d803608b2120c01b048100de00d8036819f006c06740c98036032205dc01b01750ec600d83b0898f006c82e44bb80361c7223ac01b1b6111be00d885a88d7006c43e445f80362baa20ac01b12c5104e00d8a5c8823006c38041938036064a206c01b2501102600d9272880f006c5f943f3803616ca1f6c01b10650fae00d945e822f006c08b43e1803638da1ebc01b2581069600d81a487a3006c90743b580363aa20a0c01b02810e9e00d90fc8713006c85d437d803642621bbc01b0ca900b600d802c866719fc19942eb9732034466240bf817e030c14dc01b24e64232147cd7f1b0217fa11fc24d047e14ac29a8ca8849b14dc2a1854b193508fe65c8541193908560d183b284271c5400541e7a67e002a0e0cc99258906c64bd800a824b1e140cb40c7836206bc055c4cd0015019e14d800a8067381c0054029803608048ad4023803646640998be90342079a00dc03300ce00a4208833d0156006c54c8a691a8e362430989d10ba62b0c109836d20fe2a0c649893d0b3624c448591611eb2465200dc0c70d0600a42088d470036008c6c485d301260cf40f98125149226e4040883b1ce9049619e80290822351c03380ab07c23c744a2887103e6006c0118d890ba6024c063814b135a27a41eb9316818f00a42088d470c7a02ac19e80670052191442080c71b12174c09281670d8e15745419289159d049601484110036191431e80230b7a174c04981670d8e157483290571d7634ac6a884690e5a29b453d82d90381031e19e88410c7a02ac3258721005229a452d8a4f14c648b4550855c815700a430780ab067a28fc06381f3033a186c1f640c780520a840f7406780662b4401484111b1216f455d86071a2a1eb419e8d8f14cd00ce01484110f9a3452015c8fd024900a601980ab082a0cf41478067005229a45338a57149e1ed454e8a49098e00cc19e802914d2299c52b87b500ce293c327863d0fa2192c390884122be298a014c067051e02ac014802b0d061d146958523042a24e411f824d0f5e031a126d0dd01561d1452180cb0d0642944ff423f851e019c014802b0d0609340558745082a131c11f424d952a1ebc4f5423f85d62ac454e8a7e805700a4033828f076a00cc19e864f0c7a1f44208864b0e4221040158acb155a093454885c90f5e417c83c84bb0c4227ec49e823f126226fc4e4402b867a00cc420863d0c9e1f4416e802b05b2404a015c2dd067a00cc420863d00ce192c390802900561bcc16c900e80570fac54a402980ce00cc19e864f0c7a1f44208864b15662a64014872110822b3c16c802b05bb0b74005402b940611cc0d78f68805300cc0338a9913562acc568828f01561044204801b082a00ac01480230d06131c3a28dcf150634aca3a8a9d08321ec47cf8f9d0f021e1c7cd90fb1f310bae14783b50b9234ac291862112763a2c9d641c185d63702063c7b513dd019e0e0864b0c7a00cc1bb87230dd212d400d84150c2e031c1d38bc50a46019c1be838915950df6327863d00661f4432286c7067a210483a8ef7051e0ed42e4862112763a2c1be8a63159e44e4556437d8822417c32e86ad1492)))) (q (q (ReplayFast.packedGroup 6 0xebc4238fbc8b5f0ebc2d78ff501263ef41578fcd05260aa47ee4293806a017c14945af875e03ec81e4243913216ba049c3af1e16090c0498ea5075e03bc7fa45af875e2392049c3af11ba3ef446a809300b601bc7e68d83114a22640fa90390b9a36648204093875e235445888dd008a090c7fa8fbd119a410433985af012519ce1d788a68b5f0ebc1eb80451f7a019c052802d020e05941da8f27007e19cc01f85ae91ab0ebc1218ff511aa3c2a458c3af04863fd478588b111ab03cc81e48b1875e23741218ff51f7a22c4125806f2082197c15086b5207207d44508935035a34c2458c3af11ba3c2c7de8fcd00c6360c4528899075e07d481c84db09061572453c45d0906197c698903912a6010c9804243875e23a475288dd04f23f74785897d1162229c12183af11aa3c2a474c07b075e3c2c46e8fbd1d4a03c481e82791fba25f445890ef11cb3b3482085cd03ea40e246ec3af1e163b9c46e80e91d4923761d782a304ba0ebc0cb82a3054a0ebc7de90410cbe3b9c01d8d0f1f9923564ee8fcc85ff0bfc81148d38cde1e8a468c2471f9923361d787872091077e1d781de917f0ebc7c1487786560cb43d488768b230ebc2c8489b875e0f442c843fb98c230146338b0d07f62dca1f9c5d5125a0fca44ac4691fd114e6506853891270b247a34827808a028441344d3912641cc8388751201512ce26984b29127508c807874d0eb64042410c63f0c9a1c841eb43e387c6470c1f247c990420a7a0e1c0330282070a3e1c7c30f920dda134c2291a4e09a2433c86718d91c5630d8fe0852f0a5c62746fd8dfa1c54034488f91d644b2382c2c30e0921fe0a993da90fb08442a6826a8e9f102422f46578ab2195a38fc71f201e40443a790048caf08fc7d441958cae08dc0ca48798dae1ff243bc37905f51c3e334866b20b1153e099867c87af07f41008066838b13d4271802c831f159c2a784a90e1e4f241eb401b892604d46a3801b031d030e06181c5026206fa43ac73306f9070e0df81c3125a0e22433c14916f5218e0ad885a90bf13d46c9485b833a11aa220c1b7222e110405948579dfe03b476948538652313a428c74501ca147a3b7c2030edd21262a0810510de24fc84543118fae0c42422c547169120de15581968dc31b8436a8066906b0a9c141878e90670e84329482f875e04fc3074239833a186411c83eb0385209e035802c904b17dc036838890431b843c748178ada000a407c0bd00590cc61d78330846b08d4351480586aa1fa20b3c523047e376c0b347eb8266102a38ec5ad0b5215b438e47e38b46169c03c47e1837e2ff40238388838b185c06183890389049609282988fbf0114026818a8f131e243be82a288232084208881e8c17172ca408d1e880302c49b6806683bf01ac0ef42e58c8e0b92176c2ed08010d6e305835a8f731db44894693867a33921d4c1ff0d250ba610082e881bb03741d447a384061e8c1bb47b3871217fa179c0c105e51b0e19e86c2806f07fc01b474187b64012392c7410e4910463fc84108f63086c03d86c68f570b8411382e51a6a104c10c80668f3717441b692010d4a189a0f8c41305c207c23bcc77905311e2e1d091a08f07101c06442e58c8618dc17290e88ef31e0c0cb477786f60b841088085251d1dbe32887d106551c7603c802c8e0f1c743838ec101f23be2383c0f328991b963728f611dfa03bc737402b805649c2283c0c1042e0a8a19ccc250a0e485219bc337000a1c1c19c8e5a8b2b468c2ca45579cba03cc74343378aae0cda0efd27b03be024a3b0c13b025a00b2398c12d027600a2392c4550d764aca349c0a100ea00b219ccb9506710ba634982e88e470bc436944b38a1a12ca38fc71f0eae1d7483b471fa0d21d44835470781e603b4727455781e21c1a19bcec501f60cda289c61b14e5137626e909e88b7144c22d84510aad1c767b08ecf01d63bf238dc5410a8601a237ec7150df91c5e2a5854717091c562a5853718b11c46175837e8153172c054470b823200b2384c035108d1c1e5ca8ec501d23b721acc3af03890d1620481e086830d641a0875b06891c1616080ba8e030c5c17f81a28df3395467441c7875e071a37ac3af1c0902fe0ce80bf17f91bb61d78f848ca70ebc7c44593825a0eca2c3c069067a2c441de8587166a0b7c5a192971681161e19e8b110c0651645a04403833a0f3e1d78652875b01a42c983ad166a0f3ca198b9a879f46fc66543ad8c260f3c8c784930f5a0ebc90c83ad0806181c8928587252e20141d08c6e880733540a48ba8879f2d0c3038b41079e516458843cf879e100a2c9c023166a01a4011859315c604fc89f8e631639164e1e782df907e2d9a011c023107e0b7c000c3af00010e7e1d793f285bf01a416f806105be0e7c657860523fa42ac5d3439f873e365c4d38b672286423c1bf439fa156181489285410b010186628806118dd0b7e1cf813305bd002e2c9800a8b1b163400543a98752002a16fc2df00150fde1fb800a888f111c00543c5878a002a17ac2f5001515962b2800a813f027c00546db8fc2002a369c6ed00150d761ae800a85e70bcc00543b18762002a363cd2100151b0e68b800a8d1f1a3c00544bb8976002a09bc13700151a46694800a8d07369c005447588ea002a32ccdb50015195e9a9800a8cab421c0054653965e) (q (ReplayFast.packedGroup 6 0x458435880fb02de046c10682a10182303c5be8a6b10c504ae05081310256187a3c5c933013d036ea478a1d1152036c1da4177a27a2e0206ac0d502ed1ca6150823704220b74151409f991e0cf43d88c4314ea365c4d388610f162e0c068909d178e31e404f8c13044e1ca4099861705420b7454483a68f170cf462183bd292a1e2c8558c908f630cf462183bd1636323c1b685d11b2e248490089a305b21a948b088cb00d2189c60983ef0f620dc2407c0c1101d176e1e185da8e831d04827483d867a20f42ae4933877a4a5a463c7b5226520662e48607233e0f6440c478b8f16321a420c33d108200023d7c15b033a1c8e32a846a8bc3231c3918342813f320419e87af18fe320c61f85e1027e2d9c41f91fb0a46150404f8c748f5f0cf461f8c31190516cea4785b311511786642833d187e1ebc5bf819d14de0e8464185c911462a9c3d687b5128a31fc478813f0c26525468a85e1041a3044028815b08d51ebe19e8c3f126632143d78c8292670cf461f91fd0e5e33f43028c7f0a4631d409f809f05bd24be0a38a78923b011402482a2922f1ea43d0832a922702f4489423588b208d2489c271053102ee0ce80ba8e170e24385490984c60af40334615817a036413890b4852f0cf414b85410c291f2626587c8920b0f0c48249079e3e1d82482cd4907c9061e19e82a1079e193c11b93c511aa1b0c0c392e5107d240e0fe820105d923fe2fd81c691fb17ac2fe835889c704c409580dd09ea138c1da48f98b7a34e42cf43af9de63c5c0748ebe850b0ebc14246a7875e1a9a092c3af02491f261d787c890430ebc41041c3875e070a47bc3af28090f5e1d783d691eb0ebc9654239875e08e20cac3af03291b861d786e080370ebc00d47e1875e1f823c4c3af0f11141e1d7850683070ebc0c148f3875e43aa200c3af08011eae1d787aa83e30ebc0f84411875e10423bcc3af0ef106c61d781b08c1f0ebc307421f875e087a2f7c3af0bdd02fe1d780be80670ebc01942f5875e0bd231ec3af0c79079e1d781e691df0ebc7a4420d875e0832055c3af01550fde1d783f6864f0ebc19343c5875e0f12062c3af01890ffe1d783fe813f0ebc04f46db875e1b6a475c3af1831048e1d7812280af0ebc02b4241875e0902474c3af24191b0e1d786c2872f0ebc1cb4027875e009a472c3af1aa514061d7850091bb0ebc5fe4645875e191246ac3af28f50a8e1d782a291a30ebc6f748cf875e507a466c3af1ee922c61d78a0e91530ebc6c848a7875e275214cc3af053122961d790e490d70ebc86d43a7875e0e9a427c3af2075207e1d7881e90730ebc8254837875e3e1a3f6c3af1f7d065e1d781968f7b0ebc79b4067875e019a3bac3af1e511bb61d78e128d6b0ebc7f946b3875e3b92344c3af1ca519ce1d78ea28c670ebc7a14631875e3b6a315c3af1d1116be1d78f4c8ae70ebc749455d875e40fa21ac3af1f9d0f761d7902486e70ebc80c4351875e3fda1a7c3af206d0bfe1d78ff717f23ba214fc4ad1c71090e1d78f8081870ebc06141a5a6ae07fc1d481a483ef080c19541df869e0d4419241bf875e06fc21a860e812f0ebc6e4409387a220ea01cc33d107100361d780391fea025c78580eb1dce0a841d780971e1600e47fa80eb1dce077c13e8fdd0136024c0778ea5001a411412b90411f0a41243ba833d0ab215749eb84f708ba40e432e823d1f9a018c6be88a910d6035c0e5868912924fb44a882d90d6651d442941df875e003482280391fea025c78580eb1dce024c03380a509663ef47c280ef1d4a41243ba833d1c1638340ef855d08ba120c0d7800320723c9c41e9261101615ca0efc3af00723fd404b8f0b01d60a847734097875e003482282c3075e0034822809320921dd49a6803905420a7a049c3af00723fd481e80f91dce0cf404982d90a96150c1508c4e81270ebc006904500723fd481e80f31e1603ec75282cb0126094c161806681270ebc81180391fea40f482480f31e160cf40069045206a0f7441f877120820b247e6833518ed00e61d7800d208a090c1d781df1dce024c7e6800d208a03a475285af04ee0ad41d7903504ae41043448fdd012e018c0fb89492162088446789790c5618cc31888a91c020c2c1868f27208e00e442782ff066a1fb43de811d06e516be1d7800d106e4112121c2b71e15083e45288990e11077e1d7800d208a0aac7ee80931f9a0a247de82b7115e3c2a049c3af001a0ac4822400d84220ebc049800d041e019c15186ed04863a9403582bf206a16bc7e6868d1fea3ef40d481b705421ad481c866b03ea225c450911f126a0cec811818503be11742478d312081090e1d785af04863f322d7c3af0126083c15d806684870ebc10782a3001a090c7de420f875e3ef41078ea5001a024c15782a91f9a065c121c4fd04862292107c3af041e0974820420f875e3ef432f80930412225c1d782af05523f3402f8fdc801b0ebc2d78ea5041e09641d785af1d4a083c46883af012640f42d78ea5041e3fd4151875704be3ef48208045001a4b2422e84bc801b0ebc006420f875e408c7de88a71e4e00fc4588673075e024c15d8fcd1f7a225c88f820e91630ebc7de88a71e4e00fc45888970ce5083e1078e1c91630ebc888911f01263f7403382af287e3f32453c3af012616bc75283af00d61cc416e80668ce7) (ReplayFast.packedGroup 6 0x117a147c29912261934320864900ce12ec209859d0db21b84116819f00720a3a149c0451a4e0e22147c0c1038a195a01bc29905420a643708913018228fc3268299006e038e0ad8826806f290c14c8067006e1674326832f0dae1b6437080e3051e007c2b680030c3a186c9fa428f8182217c1d4823f035206dc05a86e9000a0a3c149803919b10a4e0d481b70b42000c7348d9b1c5e33cc1b1866b1c49038e14c8a43018200dc32686e102b6217c1d4823f000a3d447d28f3b05263d1201bc0670996019c14c84e10dc200dc1688a4501c61562522c64d072500de14c80c1122600da521c4cb00cd28fe01b82d0947709cc03347b393ba3f2a35acfa31f4a1d447b04689881a20ea339c60324ed12ce3b083a6814f029c25945958b2a510224bc497013918c630c87b28aa7154c04e462b8586019a106c62b041a1ad407b8630841b03ec106462b8c5619cc07c8688942b0a8c33a8a14946309c43b04a2d825a04ec1d94a2b8f0200e2512c2bf0531288e41d88f68c6720dc02f863294430de471e4a1f8072413a2f5c5eb0bfa08b250ec2030b1911be30c819d0caa00cc2374009801238641c686f494374a6c04e4a19854208dc1514a1782aa203a50ac2a324be0a62507c3a1039d2836044809c941304ec02281388bc31eb42f04a07a2424202227c44f013924063e68d5d03de345427392a8825718640f5812a8a6714cc48089392101281616182b70531280e24e89ff846e00e21c9c15b101d03b6652839301da03e4782439387263c4a1fdc2e10f220b0c1b5433d867a0fea049c33d0125219e19e886690ff0cf443f4853867a214a16fc33d05bd018619e80608dfb0cf437e42e7867a0b9a1d5c33d07550ca619e832893f70cf48f9444b867a112a1f8c33d07e1119619e8464884f0cf42134287867a0a1a127c33d049d27de19e912480ff0cf403f479d867a1e724f9c33d281d27be19e8d1293cb0cf44f249e1867a27824f1c33d13c527ae19e8a6493d30cf452c41f3867a07ca4dbc33d136d279e19e8c0c93bf0cf451549d9867a312a4ebc33d16dd275619e8c5293a70cf460049d1867a31424e6c33d1495272619e8c4e938b0cf452649bf867a31724dcc33d18ad26d619e8b0a93630cf45b849af867a300a4d6c33d18b126ae19e8b0c931b0cf4602498b867a31824c4c33d18c9261e19e8c5e93030cf4638497f867a31b24bec33d18cd25ee19e8c7292f30cf462a4973867a2c224b1c33d1625258619e8b1492bf0cf45874953867a2be241dc33d107520fe19e883e92a30cf45bc494f867a2dd24a5c33d16b5252619e8b72928f0cf45bd4941867a2b5a1eac33d07a924d619e8c0a92670cf463748f3867a31aa467c33d18c5221619e8c0690c71f1c1bb486184ae097c196825f04ae434419248458f460c922f3c5e706361e8c08c4833919e41b23efc3d709ce02aa3d8cf0501da4012183c33d060d070e30981c28f1708441bc832c8edf0c6451d472391d21f2c3e28d02892b125404e47178c7e07f43b747138c264a6c3e68d150d86195421e44639f563ea42318f9e8123024404e46b385760a6233cc237110918d65e4809c8abf0844135450385c20844209806687871524944434f8d56020a14dc36b053208d633c8720831f0a6c06081388317071c05a80bd01822bcc0c3c0cb017504c60a488f328da477c0984177877602a2098c0850711027e86e90a4813b027c0988177013a062c0c386b125a6305a0c3c18f02ef04c404e8b1f0262027411a818b02ee29f439781870036322a0bbc177215608d2095c3e9115204aca474235867a062c098809d107620cc64b420d81ea1aca0c5c131031606740f5809f013a2c7c53e86b1182e056c106833d02620ef404e8c9710760e84117c3d3069d083630c87228317062c0c7c131013e02745c383bd182a1cbc8fe8c971916181431a8c7c831704c40bb809f013a2c7c0cc872f155e322c89e8c9682ef04c404e8b8682e749ac3174131867a05dc624817318820b7c19e8131148e05cc6209495160e05dc6248619033a187404f818b210224e4887813f0f9a08342c4917100a2218c5ff418b867a21140c7855e82e70cf4623833d013e423c49e916102ee3124098819d148e062c4b387ad21562c1c0b98bff02b60de42ef846a83170cf40bb8c490c3204c408d88a9041a067404f85bf0c06291c1848bff246a056c06f880e82ef0cf404f81770c26185c6208c3d211e24ec7458c470a064a5a0bbc33d013e04c40bb81eb160e172c5538939221e45c419e8bff067a056c098819d148e1c8a0bbc33d026206745238359045a0fac1db833d013e4a5c6234131867a2db404f8b2523fa311430386030c0a31246208c3d0e2608bc6ae409d813e1ec404e8b250e961c5c8fd409d813a1e2c430409d8f6204c404f809d077a2f843018176813b04c401187b1013e0f0c98681490fae1724177919903420e1c3ef931d11d21eb43f786a5067a466447487cb0342067c099867d05de1f7c0168ded03160b8449988cd10fe0f5404e8733061a1cfc11a83b09267084c4724861867a1ec4098809f10762e2464a814905c20e1c47b47b18262027c0ce914503d60edc479860117c104c66cb89a72286027c78e9459211e18140988b21163218d458b4131867a365c4d388612276248404f91fb13460db4a2c86050c02))) (q (ReplayFast.packedGroup 6 0x17142e985870b96188c49e91610286046c09d812d263207240af8e8f099a2aac5668993158d050e2e9858700721714008819d029a01a44458061045a17a42ec8e8f03ca3bfc0a185b702be0edc28d81c90a460d9c50380ef20f9176607280108ba700e42e28c090021171603485591f52150429a8c9c894718740168077019101860308011033a0a84307882f0236233c034896709461eb420b863d1302264c49944ad895a18522dfc2c1106911060d48440843f17a410f455b8be220922a8c64112bd143e100870489b722ac1a8431d86f20c7208bc00b022d128e2df8672853f185c14f44a18f4e201224cc05109b5124632f870e83ef07f40fb445d88ba156a247c45d0bb110e622e8438887f117421f443b88ba10ea04ec49901391236248809c886310c404e448b8aa20272240c4810139120e241809c885310a404e442d885a0272242c485013911f623e809c88f711ec04e447988f2027223bc47701391226362809c811f023c04e447f8d7a0272229c6b9013910be217809c886710cc04e44518d7e02721f7c48b01390f7e244809c875b123c04e439f88fe02721cec48d0139021e043809c811b023404e439b8ba602721aec45301390d1e228809c863b0f4c1ae41938736252a0b9c54f0325043e68f85cb028e0d9c42c401180d2004418e810f02e60d1c4fa89f90cc10d1e0b9801100d228f418ec01100d2043c1a3831d174e0eb42879296868f043c03485dd12660eb4411410f80d20044303810f002201a418e88c7174d0c768df806880230044034898119aa2ea49328e2703921cbc1d6426d9bfa37a41ef86ec82e701a400889810c0e043e8fe85dc8023008c00883ef0b0e05cc49c810e82e7204c2c3410f80d242cc83f90810c02274429186fd054219e206ac45527d500461f780230b0e051416f810f19921c0c5e385c5110207240b983ef00222f1c0e482df06f2084469188db033227dc3c5831d064a0bc41ce826d032e030405e80d4821f008c4b7858681ab0fbc011858700221eb489d888d11b6066440a89f727162f1c7188ac703921f4c0ad802d04220de479182f105ba0e741368066802303541f78011178e1e2c0e4401181aa18648a383ef0046161c0a287f9103e08dc1a3811b0bb60b7c1cf83650df603146648ac9158a32bc34886811c62066469187030b8a1fdc30482f10fba1adc440932f0946128408791f102e2199c008439f87de008c2c385db13ee33242e290a081ab008c2c380690b960fbc0a2861903e6190c31b822d13ee239492082911ed20e7c06a46378c8601a401181f30c6e161c1f781450f5a046c24d89671f3e27dc9208a9f22e60e7c93082891e7d190e034802303e618dc2c383ef028a18643d688fd0272433408d849b13ee259c7cf9241153e45cc1cf926105163cfa31bc1f30c9d0fbe01185870bba2e9c2e8836d13ee49c470d920113460b5c32186a522c2232c0e4837107de01ec10d86368c87008c2c3879b0bb918de10882648bfb05fc1d345f58dae3aea253cdc70139121e2d48de2888f129c7bf436186f60d82206c211054504de170837b0e66055c1698a2904e607c4206827d026e044c2f1443787a210da21ec161088e0e9a12cc2591ecd10de1be880887ef17c40e342599ce603d47684015811204cc0448619002a060c0c2822d0bfa44f421b40158112012c44880870c3219f41d3913d0029025617087910e0a019a044c0950096022421e9267251a0fdc09f92d1003e21da044c61908f6121c32180952772012c94d91310c6e18ec31f87cb101217d435786e1060e1fa404482590b760a8c05e880f0ec2045419546e180964ee404a929b22620de4357c7cb0c76189c357464387f24a6c95645799ffa3fc48098f25272a23ea208c6430f8a104204acced012a15e236cc4d928151b5e832846920ad136e26d91308d270b841bc88f68caf1aec3608213113500de13980368c931aec3608845022519061d08b3e8c73161c50380688baf3a447f780f51dc11686170821304221aec51d840c8b0b0b8448741bf854206fa270cc3519a62cfc45b931888db175c04e436388ae4baa149c86712f50a3e10c82e300cd059e7b48fa90ebe3eaa01bc03700ce1b5c36c86e10c92193432086390532167420984bb01820a3c6938293101e041c2b681670b0a000c2ff8e4314260d8c7cf8f3f1e36010c0fa889d10f6049c3e8846c86c71934033859d0c821924209803882cf187466f89ef118a059c1ea8a1e851f0a6432686410c92019c25d84130b3a18e414781ab03760d8c2d0856d09c2187488c45a185320a3c0d781bb0c9a19043248067097606ac060891308261b5c36c86e1038a08fc2ac8d6486c700dc14782990c9a019c36b86d90dc20b4416986930b0a15b4114880e851f0a6432686410c92019c25d84130db21b8414781b706c631343724363851e0d8c320864d0c92019c2098299036e12ec2ce80e5047e15641d4c0391f510d8e14c828f036e1904326864900ce104c2ce803705cd0a3e14782990c9a190432480670976104c2ce80370dae1b64370836305a631340b383a903e6187400180391c690ea60f583d486c7019c36c86d705320a3c0d480c11226193432086490976104c2ce80370dc218e41b181eb09c20ea41ea82ce89c3007c2b693f50c3644621b1c1a900fe07cc30e8409102e) (q (ReplayFast.packedGroup 6 0x18cc2d7423b952e150455f411781820e2408b883b006105d615080c101e2059c05e86e504aa122424a823b0b46113c0e180e719e617b40ba423b892a03cc505823b0c560d0212ac2a1018203c40b380bd006200bc008871b0a9614dc4e48c9b05b2113c12a84951ec6282c3ac8f6484ab0e2412a80391e661864508822d1ebe05046f24167805e007c1ae8a0d0dca01d407984890022152c29b871b09ea326a079c09d092a09941cd8cec81e30a8407880f3005e122450680110e361b942a5853700e601d41b18c9a81e703c406082a1006200bc24480110e3600e42a58a8b0712045a078c21129060304017826b141a203c1c480f31e7a3ccc3af80110d6a03c2079c26b054200c401780f300221c6c2a58a1113920b647af8015007103ce060948304d628341c4880f01e20a0c484834081e3019c0f3814d025a102a018c02f01e23da407d80f301f239d477f8ed3008a0a841378fab02ce1abc00882950cb21e5479f8031097a224a137cf6901f639d412b825f27723cfc47b8f9f03ea19ac021889f09ca090c21184890e35090e29e8547139103c60c5802f0486246c7d787591f56097473a80f1056e3bfa121c02f0a92150c2a585370486326c2278291064e4b1c42b42438ca600bc150861708063b4c1938857006613b407b82a91cea3d54035847b071a039c9938f948063001c231402f9f5200bc7a88243071a09bc7b08f8d00620ad47d2403184223cec0188f97005e07d444b8f5100be0ab47a2426f84ee09bc01c82111e7600c47cb866b0086090c3ff81b884ef09bc16c801084df084401782e103ce20ec7d44031842200bc15780310137019c273829880630abc150809b1166219415784b504223cec0178f5100623b3a04dc2af005e3d44121809b09ce3b3c04c826f0da20e3413b8fa48137026c7d142af866a00bc1088f3b277239bc01a82af00ce3e8c332907b112e444404dc02f1ea2090c688809b071a3bf41598f8c855f0cd43388211005e0abc3bf829900a2001c24442af866a4ee4737802f1ea20cec1488ecf01d23bf41578f450c520adc7d2433b866a4ee47378671005e084479d824305321c240288cf3113a001c2b7912f08fe3ea401c87ff102a3e9c33386690f7e080c3cc837c866b00bc1088f3b1f42197c19a8f6100ce0a64679867709ce01440038d4104123ea47d2889d0ed64f2c897801526f60ea219ac211005e3d441218335032e3b3c19d838d1f1a07bc1fc8e6f01d20acc77e43a99f520e6c2b782111e763e8432f87ff0b3a20543278fa7068e1efc3cc83768677084401782e105da0ea219ac2e105223e8c0088fa10e9a3e940178f5104860ad41c68f8c84ef0ad47c6402f805e0cd413b801105c21c1c36482c304950cd616e802f1e763b3c1218f610e0e1b245128a0505763e344708fa51e8a0f6c44b88990d1a447c45c833b05b63dec3aa8dc284ef00bc13b827f1ec21b247d182570d71092e13f8257068100be19a8f6105063e8c13e8f3b0ce600bca0388991172092c16186610d7919ce19a8f61050609f412582c305760afc2038fa50cc23d147c6868d0ce625d41978464866b0aa4125c2791dfa3d84372827d05063cec7d19401112e226488f88b904963d1403189dd1afa08747d28fa104be3dec19a82c11f19092e121824704963dec35c884a8d7b19cc16d46b98eba328235ac2830d5e24741008a0d0712045c41d46af82ce1a463cb80108cf31224008467380ce090c79d8fa307b60e843328f8d2802228442a86f70d960b047d246679ea20e447b746618d6a22247b3875d1f5917961c88f7086830d041c9c791002108c60ff823107250fde2f283f68caf17a447f4187816a030405e81870841193e24680150139190e2a686268c83184c09f81c68bfb0e6c36f45f38a3603946d4455b809610ea136c0871ada251443885470026156c038806b003e01ec183813300da17cc19880b5020a0b5c16c826d0022183c6a184428117022c0428617018717f40614143826a050a31cc37b0a9d18de32b801082a3054450b46018c3207cc11645dd8c1e04e42edc19d03e51766227851f0ba71d1400845c588d2125a2c7c49d0021161e1ae85ba888701ec05a880f010e01b46b68547239a251437a8df510e22ca21f1c443245e113a1e7c2a1000d0f361f183e50b1e387a18fc1eb08050726245844f0919062e17080108287184c0e34069889e147a030c409005a0d748f74023833a18640c54011802207240a180230b0e01a43588060802300440a1861900c201a416f87af1206222ca2c8ac6828700440ce83cf0c1e0f3c0348011028607ac030831f159a2084547867d03ee0b5c38d83650f5a18e440c8ac6863f0c7c65880690c0a0184a2c8cd4863f01a40308011028607ac2c383cd0022067428d855902b611ac91a85c500d2050c0f585870b9600e403080c1042e28141d08a0f107a1fb441c8541063d17161e7803900c21dd41d08039079e01a4008814303d6161c2e5819d00c232c438d93911e5e24f42ac91612632072428dc0e524690f3e1e78143035e01a400881eb0b0e172c03081fd04022b340cb86e9141d0f3e09f812d0276050c08d801103d6161c0ce806900c2146c30583ce8a3701a42e58011033a0184665908f127a458498c83cf88d607220a1c011033a0f3c008819d029a00e403080691116) (ReplayFast.packedGroup 6 0x19dc14f80510ace0f4431841ab85c206aa112c06719e60a620d5c76d00cd015e16e8056814f17ec2f4933b0932071a03ac14309260fcc11285bb0f3e0dda02bc05728d20b44108829900ce33cc33b803700aa1204241839f122648ac115814106ee1f1c87f405784220a640338cf30cee015c0fc80550902120c1cf8075058a099203ac2990142019c01b82cf099e01d40a090ff12ae3fe482890551a823f0202bc21103f201541cf83b70356015c16e803700ce0a6416982cf099e244c33b8cf300ea050487f89570001015e0d5821100aa120c16e81f900ce0a643b687b919e60a7c05385590002015c2b3861b070906ae1db821103f201541cf82fd05ba00dc03382990cee1db43dc8cf3053e029c2ac82cd0c22035430d83d10f86271c0d5915085fb0e341db82dd05f908ee170823b09d50bf610881f900aa12041cf803700ce0a6416982cf099e244c33b8cf300a201d4509814122a2255c7ea8fb71fd635047f4429f8cee0bf211dc2a901ca07e42ac420b8a4215620fcc2a109b2065a0f2c56726760cc20d2c5ef14560a0202ac1e503f2082c02a8211034a10e417182a280ab082c0fc91cd03ca084411d849300aa014405e85cd036618fc17180670b0a0a7c0728783035e43fc2d1883b04b2350a14fc0510e8a08fc24981f3029908fe2fd819f0389015610581f9239a079410882a30cee1e04003804b00aa0a0409c80e503e508ee309820b03f20794108867b0afa06cc00383c506261e24092878127120a02105c2e103c907f600481f283f3079410882e10db5079610881ad05ba1b6a0ddcef11e2a03a475e41b380a20f3a0d2c051054210ea0bdc4f102f30e0c00840ed8ed603b2079c35d141a08a4079412f803e04bc1d340af8b7602bc2ff415d8c3a07ca094ce23074d044624580108213430434d8376817f0c64084405f9d0e157c0888e9d00be3a640948e9b0ea202fc00841298abe017c74c877d0251017e2af81111d3a3a1c3ab801102f2017c03385570576098402fc55f02223a7474d86cb1d0e1d5c00885230f2603e4728855704fa3a040ae8e7d0d1a017c45a895b126e1cec29581f90ffe20ea0aec27d1d0215cc162815c82f31dec750415d871a3a52088c1110ee604a641f8ea0822305747438e99022200443ae8e9b052a39dc09484b509ce15245088e9682533a1c74c811100221d7474d866d02523a820aece871ca205741b582c302f505760bc815d1cb905ee0758e5c82f33a1c0758e5082bb1da40ae86d50a2a05e2094d3cb102a04a20aece871ca203e474c41299d0e03e4728815d052a04a20aece8701f2394474f85731cee19a40ae866d0ed20a0c00882d90a92150c508931f1d2e1ffc04d93ca82bb3a1c094ce9b0eba0044088c7711d4102fe3c38ea081633c240778ea0815f1e946b940ad82f607ca029c0e500a5002600480ad0402057451840ad815a04ec05780530012082c20481fd0ef220fa057c053001205741cb83eb04161d82029c2dd00a502b60d783eb04061402029c053015a00242d6819d0c3a02bc0d7804d07d606ec0d281fd0c9a1944a3582cf0162079c3fe40b18c8e4322057c05304220a62029c00902ba1cc410083eb015a02c4004815f022216b40ce861d03ca06cc2ff80af00a602fa063c129092d02fe16e80bf05fd014e16e820107d602b405880090b7216dc2d685a700a6011c13880ce80a70cdc2ac87810546014c30a80ce815b00240ae815f022216b430e80ad04061d84057829e817f02fc1c580c6815b02b4004815d072e12b43b040c79e1e3baa05fcf071fde03ac77040ad895a067405681e5017e031c004815d0ec102fe00485b90b6e16b42d384ad02760b840678903007102b600481d9017e08042804009a11a50dc09d812d067604b409d8463211a06bca1b8009047650dc15480ad032e203401c4009825a04ec231908d036606bca1b84f5001208fc0fe8201032d08fe516943680130024056c1fd0765002615480e5076600e44818559033a1874176859d047e002405685fe89eb04b409d908d047650da269c0b126da0daa25ec23f0ab200120b3c1670929118e09d94370b260e5e1018201072e118c1c6838b1fb1118e101820110520e5a211c0110e36152c54543db9c8e409a07bcedf01ee3a321d4c81b0716175a19dc2e10477031c1d94129a39a17d429e8128836b06040bf83b5036a08ea19ac387066909de0468276866b02442af42afa2e226ba13bc087005909be28b8802836320fc0d842598bd217e440442558582019a11dc1550b0d083e4f99089131905d62a385f482cf15242fa405b8422016a07ac4d30f1e004202dc31505320aec18a82990586096407a8f411e66059c02d40f5862a0a64161825900b603d47648ecb02cf083c27e405b84220a640ba8e67062a0b0c12c868d1c9a39944708897223e088402d816682eb0c5410886b282cf0c543988138822f00442ac8c9b0a6e00ba078c02f004214f42a385310542326c2a480110182007c3a2885e8043030415080f1022e00840b340f181e20a8401780110e36152c54589c902ea0b6412f82531ec63ccc3a9875914223d9c7b28f5f0cee00549e54117854200c4017874b0912045c10181ff03fa08041eb81e70ed623bc11d825504de082432f8f530bca22fa137c7bd1e6a0e447984255912e226445c82db0742))))) (q (q (q (ReplayFast.packedGroup 6 0x324140818500921faa064c60f033e007431c80df08ba0374254861700aa13cc06a84bb0ad61f9405181c51a8e08dc1458059030a1faa051c61b0a220ad408582808107138c0c08512803b037c22e80a303e60674307800903ba020c0239135003a4b7a053cd1b1a7603ac6f4401d803a143c34740a38c2e015406f845d095213cc11b8a2b010604e4023913500d6512c04180df08ba12a430b805509e6004425a828b04f609747d58f3f1eaa0d3c76940838c2e015406f845d095213cc37480830146032405383148193037c0518617010600cc09c845d0a2a03241cb890681930acc1088a248147037c30b805508ba12a44ff84f28107185c02a80df08ba12a42798237145607cc0ce860f0012077430b805501be117425484f3046e1ba400884b500020384140828b04f6050c04186a528aa032472b8e8501463ac2064c0810aa1020e25a81bb01921aac0418eed08d2395a06fc2e1013501861d9806081933f9444a8e8481371274206406d80da44d2042cfc51fa63c4c4578fe680eb1bfc000407385ba014a034c83b00ad016e229801080af1e540bc4053836a01a4167805500a60d0426781b104e20b54141821104ca012c0358a130965014e02a81b100a606cc0f28211006e01540d88069099e014c150918d036a0b3c14181b3269611fc24487c3002200e438f405380a606d403482cf04e20b5426780550362084401b8057010a11e404d85670c26016c2148431025e00b442f807309a601d42d88695082a032486381a721fd01d62b380770be201d204dc3df08f2026c10882a3212e01541068a0307520c04130409b80aa08340d8805704220a8c1fb83310cae1464073801300ee44c420a939b1406026a042c2110546014c0da8069059e09c416a80550362037c21c8085093a1a5c9d840df80aa06c40da806905aa0b3c138805300ae084426780370c2604fc1fb90ff038e17ec06480e70a321a5c43140c98ace01cc03b932d082a35c202dc1c300d6016a02bc5a3090a02142bf80570271021621c843f23362f0a02bc5d503e5014e0da8069059e09c416a84cf00aa06c410880370c3a014c06f819d0c1e063c0ec8085019212140d9805708710326307805503620d0414181c70c320502042c60f00aa06c41088085226210e4028804b0546071c19886190e4204d402a820d04220a8c99684790ef6104c2dd809b8f4e0ea2042c5670c2643fc0e38283101e0bcc08a834080d306d402a81b1042200dc042861d122603cc2b394950c26026c0bd81ef00a206cc1cd81f928d20b44064806908120a0c0ff80b3068207b46b941f9833a07740a6417b83624ee400a834102831c8409ac83b0f29026e3098567033a0844489861d00aa100c04d82a114321f7c30781db03ba0a8c19b81410afe135403880ae810b0214079c055036203cc0f78051054244c2079c21100aa06c402593c322620d0450c849d007205ea042c1b500aa06c4108891303f2021407982a103664ee423d834105060b4469380e7264e07cc2fd814c81e702140fc804b0c2608444898055036202ac097802d026a4ee400380f2826b0844151849d00aa0044214854903e620fc7d4408583f2012c3098135040202ac04283a6840301540d881b3012107e60da81f883df015410882a303de0a620fcc61300aa06c4108803704ca09840fc80670532026c0d9839b091246c423041f98c2608442b38055036200dc10082bf066e0a840d9806908fe0ddc0fc802103ff06bc0d4815d26961e84a3541f987020f520f7c283057e0cda08ac115265a1e8a0dac21100aa06d4028804b05320aec19b41b583fe01540d88211142606d414c82bb03de0e9c037833683df084448981ff04521d820dac055036206cc0da81e5835e00820dac05503620a84898821103fe00dc9a5822b10c506c633b8671068106ae15a8254834b19dc2b38cf303c9058e9a581c682c307bc2ed864082873c0473d80e91da902b636a9424814f1a0c73a80e91dfd01d6309814303e60d6202bc19d0c81015602a84810906084402b80ad2712015c02a8483090208440568265057a1b6c03a847702c2156429085e90bf2029c33b867b01ea202401c416180aa120c10880ad090248ac02b82710402058c016856d02c1058e02a8483042201440d2850682c3015c10880ad0db60154241848104ca0ae415e85c1245638a403a8271040211dc1cf86d922620e2405d82a301ea19ec183863b02c24bd43f485bb02a2058c30041618b2220ea056c07500ae015423b82e105520aac0568433085a029c10540ad80ae0aac15482a7054a09e417082710402015423b84830e3a02ec0d58559015a0e246f5807903e605840d882e6815b237430780ad03e601e41da41ab8c36148411f85e9064e071c0da81f280eb015c138820100aa120423b8483042210c421481ab03f2156403a8279054e0aa411d8521047e0c9c0a181f280eb015424184810422099402a842903f2156430d8211073e120c240805704e610bc21881ab0ace080423b82bb0572148427585e90bf217ec03a81f306b2496c11682830072126c12c41f980aa10a4218842f00ae1204241821105c209c40d582010c2607e4097922b005907e6170828301ea1c4c41d41ab85560af4132405780aa1204241821103f2015c0d585590c3614343a382dd24564dec0338299044a) (q (ReplayFast.packedGroup 6 0x26420c2cba30f6a170c09981371bc226644cb89271262341c8a4846d16ca02445d84141802205045c68ba5174644f417581371b2e268435b8133070e192c27c8284828300444088bc702820aaa0acc5d3038905060ad863903de08440c5880f037503e604b8141237e050439c801102b244f454b80f90035056600881410e5e0dfa0a0c137077a05042e48137026606141d08159114506160088141030a44f45c9860517c10616008888b17c1050612e8141175600445c88137211624ec7458605026644b40acc7ad02b1050600881371722422c49c910f0a8218144fe81b50c3244f417188e5103e05040628b9d14a6064c32a87ad22621f9c54e818484bb004441d8b91211624e488785410c0a27f4529825d03250616008815b06f6055c30c8133060e11b40c28bb104da110c1d3425d8266056412e8626855700448844137826e03da150c63913bd061630d81c90222113c167805b026a0614150413780220aac4eb8541056a351c4a490bf1272443c09b9171129504de00882ab056a351c4a489d70a8242fc49c910f05ce25444f182ed128e1f5c415872d02ae04cc1bd81370e66056c51481e50aca209c2d28bb085db004415582b51a8e25244eb8541217e24e4887893b1d1625441828e7f071e49c2173c011076e0aac4eb8541056a351c4a490bf1272443c9388950856b00444eb85410c0a0a2c03989b10e5a0fd2155c0110e722714429801b0af50a9600886070c0a25e204bc011012e257c4a0873912e5025e00880971b590a2e2e98072812f00440f9818b012e148c2a085470a6a00c40108b23107619e42ec81b50515025e0f9802f012e189c07082a481471814a2c4097831607cc051883b07aa025a051c01103e6240444591fd01450a86a2e8376850b062c33c833483fb09ac131806f2269074e29c852482cf00445e540f781ee253a07cc011196605245c940f78022272406888f281475164572401d92a200744794083842206ea00ec01103961ce4429401181ee0a8400e82ed0c2e00440f980f9064e13b41088167140a512c42b82ab00e90046176801105420074051821100e628140fe82ab066e329404182ef03a507f6150868e82cf01cc10882a1056a0b0414c40f980e603dc150801d03e6185c19384ec81ef03e4039821101ee1ca4201831f03fa4b842c781aa81f303dc1508729003a13bc970858e81ef0844150840301f20c7c256819d03fa17740b3804701ee143c15a829881ef03dc00e82dd00ad059e15080f7003a0a040c582b500e6059a0fec2a103fa1772120d01306a2200480740f9833a100c173860e81ef0b7417982ed0022007415080ab01ee03e45eb806b0fc20904173817f03e503e607d80f90eae395c77a8257140903de00e90050a9203dc1ef808300620a1417ec2e703e50bce176801d054232943d882ef803a119a176c0110e524b82008c18b05420042173c1dd00110b961558072803b0a8400e409b8e961d22008c09b00210b8e2088010835b1d2c0d64137826e0042170c74b0ab1045e3a5811685bf1d2c21142d38e964ec204ac09500210b3e2288010859b0ccc00842c58e9612f20e4c1c900210a963498010853f1924008429b8e962852147c58500210a2e1fd801081db03b400842718e960a6a12ec5a10021095614780108477140c00842378e46004211ac7c9002108963a5884084271d2c11a4125824a0042106c74b1041082e2df8010840b0fb4008420190a200420ffc2e5002107e63c4801083e31c9400841ef8eee00420f3c7ab002107960f8801083871d2c16f41bf8d8e00420ddc5ef002106d61098010836711d400841b183ce00420d3c74b0755065618e8010831f33ac0084185898e00420c0c73f002105ee3a5911882f3104c00841438e9651ca0a0c685002104d639e8010825f1d2c6b041158e96405a085c74b0b1503ce3a5912681cf132c00840e18f0e004206fc785002103563b6801081871d0c00840af8d760042053c2e300210266360801080ff1d2c41f4039880e0d1200ec211014e035406185dd003a02bc0cb80df03e6002403f80391456050a01cc55300aa12d41d680391f863b547db8fc7013219743c640df803a154c06a80af00723cfa053c0d500aa029c46a827f14063cfa053c0c30bba00742a9861700aa07cc0ae81a70012076c03f82a70582029c15180df00720a041d680f481bf0c8c31e40a7846e029a06ac0c3015e03540f980de81ab081400e80e101aa065a070c0c308061774004807f03b6067430e80af003a185c07080a789a209ec51580a681c3030c2ee8009040a0a9c15140af803a154c02a883f0329029e140839d08fa029c05740df803a154c02a84b5142200e47cf40d5840a0bb425a861d033a284451580551c56213c7f284dd072221e43d4901e81870154051cd470266028c0df40838c2e060c043808d0a9e030a00ec01d05de037c22e801d0c2e015425484f3046e351c04180c982661c5a041c0df0c2e015422e84a909e6020c28a801d1a8e12a427180a3846e022e10883870815020e30b805501be117425484f3046e28ac00e8083072e022c30b8055095213cc140828b04f612c405183b500b20e9a051c45702aa4b7c15880788107185c02a80df08ba12a427982371456007418f8d4707aa21fc06e80d50c7212ec2b587e50106183c0cf80a3038a) (ReplayFast.packedGroup 6 0xc60088007014200660228939221e167c013888b002f18640da8097031601241eb80508027025c0ce80390276005c00c80130062001c014880f042e218402c40398c321952018c011000e00a433884390cf1001e00880290d4a009c04b819d0c2652540a6816123624d2436f8d87125a1eb49dc800724a611e401882a512c64e5c2e487d70f7500c641d8027012e062c10080391d7615743a0900501de07747894029805200c48d893490dbe20ec3e3818b07ae0812018c0a1012e011449c910f0062186402589b700a31ebc213404b802200c405080451272443c2cf8027111600a4024c0270c32025c0c583d70612365c3d78b02808b00442cf81e3004d00c6008883b0142167c013888b0052025c0ce818b051e1a4407a80390e5a188449c910f257200c402a80c70b6e07a416481be8063025c41d818b01ea1cb495c803102be0482018c18b123a002407a80c307ae06740f4845f042a063c17c823a805302840088027036a00a402286e91116167c291862112763a2c018804928b22d12024c0110dd206d4013888b0b3e188449d8e8b00620e8442640479396273c46389c0806325844d590bd12c500a600880290fa616d40da8027006212342a385c71b0e222c310818b127201a4887915c8063004401381b5107600a42da80310b56025c0ce861d00960fe433b818b142604fc36f80570f8e042450e927e80630044023809d0cee282c0b084388053009c0da883b006200a402382110092014404940498022029c0738027036a20ec0188029008e069404b819d0c3a502c0b38a1302c21b7c04e844f246251aa023c175092900a601881b51076025c30e80df00aa011c014813b025a012414080770e6208440924049812e06bc05e937b094500a60da883b0062015401480478b5233ec71585c51c7d00a600881b5012e011401482950e2e02f406084090506015406f803110761874067804724b601248e684550a1605e448b80028093030405e81c9068e0d7422081790f521c2a023c011018202f404b80cf0812187403b8715101e1c2c8e682f9068e08ea014c011012e01140da871700aa009c44585230b3e188449c910f01be00c441d819d0c3a08d4140833102722344053899500ee07640ee85bb0e2a206c8e6834702f200a405f82f7077a109a014c2990816179c0144045827e015469c4031802200c40228613027e4d241898d38808b004401880d5036a025c30e806b008a01240238a090662102c055845b0a4d02ae0088045008e0cc4013888b0a46167c310893d121601ec04b861d015616eca1b847d076e47341bc93390ae22cb41f18b388157004402280470cae16dc29091cd011d01ae01880d5012e1874035847d015606d40138097141a03244e58717139e28cc4e040c9817a033c2b6880e8157025c30e803101aa01ac06f8211015501ae0089135239a01b40358486815711f4055809726e60794489856b019d00c60da883b0316015c01880ed04222812018c011036a20ec0648097033a187405e803102ce0fe40d2847b029a033c2dd81db072d00c6008818b036a20ec02b86d5058e1cb46c38011036a20ec013888b0b3e00c431181af1272102c887837902434ce441540c9836a20ec02280490127062c14c8057058603b2029c18b123900e600885410a6a2c8a015c18b018208440fe4027804e00ac0a08b3c804f00ac30c81210056032459f8b3d12be365c4d488f11346232c4988aff078218640da87db050e009c4e18097033a0f9416b91b10caa0844599859f037606c448992010fe6143c01c86a50f5a1edc02981af01ea1644369867f012621dc17886810b82007c19f8343226a053c9f740c9802200ac593860d167a2bfc3ed8287004e257c4c28b330dbe1eb444790ec804f00ac0c48aff012e061400485a7033a07a4064802712be0f040a94189812e032401589c30f5d032601580c907362ccc59e8619167e00440158b2719de257a0c2c02b01920e6c5998b3d12be062457f8287030a1f6c30c8985167d06261e98096830b025c0ce865500562cf457f87db050e0edc064839b166616f44af89c3130a2cfc0da8d970316268c498892b0f5a096430a8153025a187c0d7840c82a716f40158b3d01920e6c599895f15fe1f6c1438985167e365c4d1893112561eb490086a5119606d404b819d0caa270c36982f1067e086c10881bf073a0252090c9c30f5e025a064c02b091e032459e812102832cfc41d802b12be025c1d0948d077a08bc1434121802200ac04b819d0c26071c4e181b50f9a1c4c06080bd1a2a3924338805501290326015813f091d00ae04b80a1026600ac0f5842a805707ac4548619005606240c58a22814304cc04b818d03d604e4022948f014252544548619019201ac016810702a61c2c456914505f21c04181818b05960afc01b8255107601cc1bb8f3f1eae3cb4248907b113a21ec0908f1a805700ac479413788da04cc45640f981ca26b2015c011292a262c4e49145076e04cc45480f90c3211b4015897e81f352544c59145076e054c0f588a90c320ce44bf4097812e03e400881410ffe04dc0c28b8d195606641d083bf0556089c41d84350fae25641e488af04221fb20c2c011030a034409b87ff0742132465d828b1a8e1c441428193883220ec42741858c1a04dc5d1818505d6124c3d6912d1bb2))) (q (ReplayFast.packedGroup 6 0x365c900929113461cdc8b092a30839011e0a38886808b48a4619403f82221762015c18b036a019c15c83d7000e059404091350056017a018c011000e059400981f3001e18640ce8655036a062c1eb8211037602f42048027286e0ef40d78067060e203c1148031141a01c40d5869f04be082c04a8523239a056412c87ad07624dcc3e9882d1346269c4989161228646544979081186500c6008818b037602f40da83d70c32099438e87e300f202640f68457080217fa013c00f031608440dd80bd002606d41eb8619000e05940f9819d0caa07743a7800f031608440dd8013035e06d403383d7000e05940f981a30576009c130802b84ca0c0c31b40278022003c108818b060e001c0b2801303e606742b681b5037602f430c8655003e032c1de83d7081202d403d91350cf20254291839d08b603f42dd886d0fa62672009c00f036a1ffc0098027001a062c46682110f7a1994a0088a110aa1bdc36581ab106d004e0c5800f0c4a002c0da83d7002604b418d83170ec209640ac8011001e06ec0da83d701e218dc8e68a0d2455004e00781b507ae004c30c87ff232e04e45d683e1033a0c0c18c8067046e00ac078858d01c211947c78f191e723e447c9894d21e2250a015c00f232e0de412740278026003c31289010c3206d40139197027217ac5d6867d0bee17ec0cf87cb0f8a203c0c58d79049e10f41188181005609f43b786e70fce1a22015c67d0f8a1f2c0c08307000e059419283b106aa11643518353091e016a013c00f036a009c13388e90646062c0dd4027825a004c00781b5000e05940c583d7101e084407880e1005628341354013801e18640da90cd11ca207c32988fd0bd60c3c8628f7311ee0e4413c8f54801f003c00980270022001c0b28161027e0c1c0c585670422030405e8037006206740ca814d107600fc059828b0ba6361c68a87cf0f8e03941cd9469031600dc0038165008a0ddc00f9135015e1702022c4090ba606740c583b30e9e00b434f822906c60b4412f820a807f245c3fe40318022001c0b28161017a030409f818b0c2607cc500814d07c217ec0cf80f102b200a602a91cd0736361a013c3a1001e001c0b2802703e620ec329402780220844003816502c204fc2b7819510761dd43f6803f108e227443d8127020e043434f837305f60c0c31d934b1a29004e0078007028a004c741888d11b6001c1d0872b077606641cc836505e2084409f8324802700440e580072276437449c88111c4e0742007c011005206540138013001e30ea014c0290026003c00385cb1116188c49c90dd22762eaa014c013001e334a013c013001e334ca4b8ccc8027001ca4380110026003c00381650b3e30cc60f8c2d1a3e24e40c5821121ba0e84507913b0dd22da42838067122606742878073032619e400cc83b01e9004e1d0801305ae0de40038165032a07cc5114013831620ec1a8400f801e081c003400f8022003c00980070ba2006455e8cad198e2b0461a856122e2011c4908cf7261227b44d2808100fa03ec077865b0d0e4e0c48f85050e6e4a4200cc01111165162007c013001e005e0c5837910f9004e00b800706da059400981f306f227ea009c013002f004408d800f000e0db42e881650032009c00483b7005232b46638c3509c24c6410d88830d6e330400b40298022001c1b6800f0ba2222c6c6862317d6020449c893b128a308461789190d6e23c433c8aa923e20f942cc841701de07ec24a8111184d009e008800710ba222c5f5880716d50066008811b000e0db40b288c9003207cc388814b0c162d8a00cc00702360db446485d100120edc1d0813d1b7a30a2007c011000e01ec1b6800f023605bc440910f0032009c40891830011009e003836d023605bc8b088ed004e00241db91ae801f00c4014871710c208440c586270022001c03d804506da003c1bf85d11852347c09e8a0f0a8225141db86e910e20a8c48e8913016a4ac405d40458aaa0dc2018c07b00620114023c00706da30d40a383710fb6267c1dc85e111010116003836d0ba21e2c3d692288063004400385d1111649b2014c01100f6001c1b685d10052204444586230f8224f45cf893122c2248c1b88a7716d61eb43c54029800e05940f9807b06da052c0148d1f021e24f4498916109d2166c53b88d90f5a1e2c5b140298022001c03d800f0e21009e00880070032232438840198022001c4458d8c802f19e40df40078022009c003801708da151c04b948f03d600bc07291cc802f004401380070b7a00a45958541272224e48878605002e0062014c0110032001c2de8027005225cc3028541272224e4887801680530064008802728b247ec4458547143500660088027003200a44b080a3165900a600880070b4e025c0ce80190fae009c2de802912e615042b883b703d2032c9c8893b127224646b5860701ca26d40e9890d073613ec4d5838f0c5900a6013860728b200665a28963074200440138b450c0e258c00385bd1656150446b8b03139620ec04b86530aba073c02a86e90f5e06dc353401387a60022003c029000e004c0508031025a01140088018808b011449e89311272443c2cf86a5004e025c0ce8049008e365c883846b160500c600380a1008a24f44988939221e167c01486a5006201246cb91070a9a0de4581404992c226ac4b187b507f9) (q (ReplayFast.packedGroup 6 0xa00fc111089e007c0e4403f8022005c007852304860a5c2a0844f0392271400fc135003d009e0088007002e004c3d6800f004e0a5c840893d126200fc4c49095032a2632014c011005100fe0088007002e003c14b9081127a24c401f8011000e05940b080130f9a067430e80bd031608442008e43008a004c3e687c71ae50116008800f002e0a940038297210224ec48a80130f5a1914033849f0dd2103c4c3403f8022004c00386130f5a003c4e289d5212a1ebc4e940278022067430e8007002e172c00987ad001e009c4e289d506fe1f3c3e387cd054a188c49e8931212a274c0f88377095e390c371823a804f001c00b80130f5a003c0b2908b127a24c4013816113124254a1c898c804f00440098007004e01ec0408111089e00fc8d5857d0cf2027201fc6790929009e05a8017000e422c4a288710a8218142e58013001e03f408280cb05ae02f40608027036a1f341eb89891aaa02ea013c0170a8202d4845894510e2041407e80cb018202f416b8939221e24ec00987ad001e009c20786e907ae02ec1db8031a872112a013c00700261eb4007897b133e50e44f3401780261eb40078007002e01ec01388f301ee267ca1c8884804f003c07b80270dd2003c00b89e90062056c029885a804f003c00b807b00261eb40038027016a00fc442899f11e500fe007800702ca05844c581950022003c4e48609002e01ec00987ad000e05940f9894f027205144614027801e03dc008800f139226b424f829700261eb4013897f0c1a09ba013c00f13d2004c3d680070c3223cc98487af1109005e0078027001e005c4c5800f01ee184c007803e804b1f340094017801e23cc00987ad000e009400780f7002e186401fc9e90f5d005e00788f30ade03dc4bf8031002e046c38680088063003c013c8f3000e004c3d68025a6122212009c00f004a03dc007802511e600940c58013000e059441d8027032a0a1a013c0110fae003c012802713162724009897f06b6142419086e90e5a19e407a4027800e009c04085fc804f04fc0088613001e004c012897f139218342c490ff082e03dc2de839b033a071c05a88c1051626b2012c013001e001c15280270102009430980311b1a1b741ba4031804a08441b2813f0659009600882110062004c0138025000e020400782430b960a94311893d22c2242c01f8365065a046c0b892bf0316430a01fc011000e0204007824320fa0dd40a389d308322632018c0450022003c01382430062062c802821120da3f1433490e1041100c60088013004e0094003818b006202040078243054a015401f821103f2098c1b2907d06ea051c4e984191a2a263201fc011004e47342e98027000e05940609135008a011c12b803e808f004401380070062004c040800f0486172c1528623127a458448580470d4a097c95f84de808f001c2e5800f054a188c4a28871016a03f4065818b01ea0a0c1684045802620ea01fc18b04a609f41344031800e0594037823d048e1c9c89a4025802200941978007004e003c12185cb00260a94311894510e224e48878919044e00c4a1c9237239a032c41d81030a4a3f4c4df89750d1a4a72018c011044e062c197800f004e090c003801302ca07cc01791cd0ba620ec0078f691e8e26f47d84025801e004c00385cb054a188c49c90dd004a004400780070956275a015c00f000e251c5428986804f009c00385cb001e004c1528623127624e488785fd005600c44c68011001e274c49a844b1cfe0e3c87140318026001c2e5800f054a0c22015c00f22e2279a013c6790c4d00961e9800903ee0f4c0d9401f859e016c1bb4013836a062c1eb86370c4e00440da818b07ae18dc00985910ff218640038165003e10dc10c832b0cfe244c044922b0ec1007e00881b503160f5c31b850700261864474800f000e059411580c300e60e4c69f8523229e007c01281f307aa03dc13381ff05aa222c05480b504fa032c2108f931f1e3e2c4eb89491e7210646a04025836a062c1eb850704b223a40128593036a062c28383d70c2a10240f081af01050096061822b036a062c1eb8507002623a430c81c70656085413e82d0803f0edc23282d500120852009c0130406007c0c58637042221ca00fc01f036a23a430c85910ff20c040e3801306920d2c101818b0c6e099413e81e6803f06d447486190602071c00381650c02004c1a6834903d2080c071401385e2080c0da85910ff61fe430c88e90ffe001c0b282fb2756195400f8025038e180405a818b042218dc3258067012a0d94287852300aa23e460e867f06ee17041158d3f00f644d40e4847d26e61f4c008800f000e004c442898d13a626bc6a28849080a1cdc89589350f6e0c42009c3c7008d003e0038165002607cc0ca8011077a001c0b2801303e6003c30c819d0caa06d40c583d7042206ec05e8409035e019c01394370062007c0d182f905720b04039803711f201141b28303005600fc60e86370cfe0b3444581bf086e148c23e93730fa64bc2022c29f04c500fe008800702ca004c007818b042206ec0d7802703e606d403380bd0c32067432a83d7081250dc01881a3058201cc47c803705720be4178801f077a0c1c0158a1b0cf200fc13181bf012a37e4181807b0a460e7423e867f1ef210dc3e98681008e308c6148c33146e306c51c8045093e) (ReplayFast.packedGroup 6 0x26c01181bf0c32003c67e8029012a1eba0dfc09b215644f4053800f23f61cbc05041bd8e6621d400380c5818a1f2c40f409b801e02ac8fd80ae8007026c00141638a5a000a008c01102c506ee00884d7000506d638f8002836700448c641ad802206b400141b18006004417041178006004408b41a78022156a0d2c2d30005005600880148337000c00882c4832b000c008829a832714cc001418f802209c4001418da236000a0c5c3c3000506261128002830b000c00882128303000c008820c82f7004447a401b8022006a0bcc01110a505d6008871082e3070c001416f802220420b6c1a7000505ae008832882d300446d6416782d6000a0b0c6cf00050566a0c80028167004405941538a5e000a0a7c44500050536592800282972bcc001414591c6000a0a1c1d500050506001801102f504f6a48800282774ad400141398836000a09ac0110286000a097c003002204ba08ac011022a000a096c0111161042e008810b000503ce00880f30005049e008869c824b20c400141238aee000a090c0030022500a08fcda5000504762c180028223397c001410f837a000a086d2ff000504265ef8002820f2cc40014105996e000a081c545000503f66cf800281f71d5400140f18d52000a076d0830005039e16c800281c71cd400140e18de2000a06fc75b000503563a8800281a71bcc00140cd8dd6000a064c01112aa000a063c011164d030e0088caa817f00444ec40af802232ca055c011195902a60088b5e814f00441bf40a38022275a050c011172102660088b8c812f00445954095802226ea049c011145d02260088a928107004457d407f8022307a03ec01113a901de00889d280e300444e6406f8022306a035c011139101a60088a8a80cb00444e2405f8eba000a02dc5290005016629d800280a714fc00140518a86000a025c54b000501260088c9a808f1d8c001403f8a92000a019c6ad000500b60088978805700444b9402980222b6a013c765000500963b380028047004400c80251836307c0118e2716bd0096001801105c200942e8836d02ca009c0f98029171607041db82dd06f235e2014c00300220b645408b8c804f0044001943905c10096008800f195605dca1c8b908043008400140238022000c16c8c21145e306c60f836d17160edc010c0090045006600182d9001e01fc009c2dd2009003e00180110a9615242a18523049a272422782d91956005c60d800f002227241dd8012801f000c008854b0a8627240078cad05b232ac1d088bc802f0da41b740138be62e32007c0030022150c2a589c905b20b7c12685490a46001c655800f08da2484593400f80221864227864f114e003c3e2847f0189003e4759147024618d2003c07f000700440038165001e000c0f9802502c2004c291824303160082009c025000e059400181f300261eb400b80190b9605340cf85fb0c0e2a9c49d8e8b10061ba43128613006600bc014818b07ae0562012c0110032000c007802513ae001c00b816503e6004c3d6894912ce046c09c80b5153a1504017811113623514377849f0df2107c08f811d0ac227944f085cb154e24e448c893b0c0e228c67f87f70336009c13a850503f601f434585970ac64962013c011000e005c2e580130f5a00640078003004a25244eb8a9d02ca07cc2a0802f022226c424f8aa712761fdc0cd8967023604e405a8d45023e04744f289e101a60d5c421818b1176225c16d894304223cca012c017000e172c00c8aa7127243740b2800303e6003c60a8199150a0edc0e6862501960334012820f1372056c2e9818b0bc5009600987ad002e006430380070b962a9c49d8e8b10061be42b486630d9a12dc2234019800e059400181f3002e004c3d6800f004e422c2a08025127200bc86e801912fa2a74088802a8033005c013908b127a24c43028003001e0064016893512d2252a016c00702ca000c0f9800b002e009c01280130f5a003c01f89e312922a740ad86250cf200b40c58a0d144100fe00b8739004f00440018007001e275c0a2923d13a9009600b8605004a003c001894723fa005a00fc39b1a710066001801700261eb40078007212a0f2c4a84003802e004c3d68027211e24ec00f893d1262000c0ca803f04222a7433c8e8b0c0606740c5891310061ba428380670a1e006201fc0130f5a003c003897b212a279a00fc011000e005c013908f127a24c400987ad001e275484a819513a5000e0088027002e003c00189c50a82007a001c0110006168c007803f0a46080414b403f804e15bc00381650006123c01f800f004e005c8478939221e0654022d171126900fe0ce801700261eb44b3811b0c32071c05e80b50072001c00b80130f5a423c49e8931128a21c449c86f912ce180c2b085cb06221f5c0b681690fde03f4494865d0196019405d9383076e13fc99a40038022067400b800700261eb40138967023618640e380bd016a1f1401c908f128a21c449e916112621be420b89390ac2172c007803f003e000c0408a9d11be03f44ea82d70196113418887d7042202ec4e983650fde077c882401f802e004c3d689670236003c4f5867d06ca0c42001c011002e004c3d680270df2105c3e2801f0cf206744b3811b0c32071c05e91970f9606d430e818b042210040018497141a203c146880b0409000e2d4834707a2)))) (q (q (ReplayFast.packedGroup 6 0x48dc28d80cb0326261a016ca5313cd008e011802b003e008c001897f0c0a00b44b289e6805b4b4c00f8023000603dc39c89468057007c001897a8047007c005802301ee27a4479819d07d208e406083b7068a032c23781251359008e00f816502e2167c003800b0c3218140299391127224ec8878915004602d4060821f005e06c4015819d045a00241db8581006d00ae00f91710c0a47f44a889e312964a74396815b0389008e00f805302ca05c42cf939112761adc30283e904ce4f1436191fd02361eb49978948803f008c00f802b00d603b449c910f005a45c403b402d8046007c015806b005a067428d9235017e032c0c9402d804600b200fc023003e00b60518023029a01aa00fc023003e42ac01640238046007e00f83a10ffe062200fc06b0c0e012c03e8c9f127a24ec7458939221e17243ff801f005600e40538d0b2486046c03b83790c8500e6498807d0c26059c1cd86df0f5a042200fc065003e52540bc801a803f04cc3ff883b0072022c00f403980d6181c025807d193e24ec35b85c9014e1ed42ba8417026624f43ff883b06ca00e408381ad0a9a1b5a01cc13308da129c456816a803f01f4035804b0c0e1ffc64f893d0072029c309813f02060e6c36f800d003e40aa01cc607193e24f4498893b0d6e17240388d0b0f6a236407e85750fe21f6c3ea87d9008203c403b914d06f2033481740338006011401c805f1f7600cc8148055001e40aa019cb67007201647718dfb07ba130c01e84b90cd606e402b82d704f600cc7ed405f87ba09fc7ed8391202a0c3418582f480af3fc401e805707b901661ee8295052233cc7dd8ff12052010c02bc0e7074500e65b38dfb07ba23948178057007203847f8817b00b10116001804500ae3fc481780e11bf60f74028902b00aa01668148df1098212dc14482791f763f6c02181b900670e340194057a05e037c02f80d5205a40ac81881ad03760eb40584045800608447dd8dfb07ba01448158055035a40a402181f50cd606e444f80e709ca3fc421280f304f60f6c3048ee31fb60edc25c8033872a24441f240038006039c0344003808a1ffc41d80d301ee18740ce80510006184c09f8033003e020c8344003808a23cc4c5813901ee000c09b804511e6262c2e187b50ffe20ec07b80510006034c02c805702160a1c68e878a80b301440ce80d3205e41a4143851b0361015e07b819d0c3a1ffc41d902b00aa015c47987ff1076262c08587b520650116022860d23f9015e309808300f1011602b860d00a6011464f893b1d16000c3ff80d30246200c3da87ad1076067437d8c9f1272443c2ef80330422044c196846b023604cc4c68beb084d015e3068053008a327c49d8e8b0006034c3ff812310061eb43ce8613027e049a022c045028a2542022d08b127224ec8878e8b024600dc0a189be806f50e402240038ffe01fc006860d006e015c2b787b511e6014c85f8939221e016400191fd0f3901661bd804480af0e1c1b287ff001a20ec03f805700b2000c1bc833c80b3183406983650dbe184c09f839b00b2022407b819d0065022664f81031279015e47989890dbe34543098eb70736105c1ba8962806f183406988031322266488791430112014c66e90bf193e16f436f8988806704fc00f812d20d1000e069800d06ca000c479895f06f222141ad8cf7131600cc2fe4003a11624e4887837900a2000c1db844a80070b740c08211122600dc41d800d00121b4c00188330a0e06c407280ba800704bc08a813505f61c6407281b10006015a044c37922e2221203fc0e706ca0e841f3812280f34c3c0d6839a80cf19dc0908072801b01fc12d807f0cde0c6c18c883b001a1f1c03380370269019e033801f05d206d2006c319032a0c0c18d8307030201fc33791f702162d643e881a504be09241bc83870ad61e8428380bd001a07cc05981a30812113c2668078801b141c41d818124b6019c1618215057e11947fc800d01aa415203fc07f06320b740ca407f86320e1c16e807f0cea00dc064407f817a030441d806701ea01fc0d4850f03e501fe41d807e80f301e4407401f835a015400f400d801a40841c59052810719d40858567028101fe7d78f6901be3eaa037c675019101761d1855c806b3ee403382731e0a403c33282a306a23a3401a805d00de3f2c83d8897223e1ecc110821d20221a041608ff907160ee47f788d304824c7a037c273201e199405283d706a21a6415c8ff907163fbc4698241103e06e406083bb07b20ee405d8ff106962daa01dc05504f601bc03f803b057a3f2a01dc03b053901fe02a806f050609ec76f406f850603ac77681f5112e447c6be82bd1dad01a61d0811f077a38b2026c19d0c32003c1f4800b045a02d402680690201005e02480e7002e18640378ab90b6501be07386a1167901a606583448093008c302800f14a500a60ce8009030e071a011c0230052012403483b90d62063404b80a1094a44f4053406987721ac40c680890256025a024c0af07720632014c0230156030c07383690052249404c40298c3201a4073807f103a031a011c023013600a403780c70c3218e403f8099027a012489e80a70e06260c099837b037a1f9c11984550e8e1a8c35280c3000e1f5c2e1899b05e901fe0f580db022d00a604d80230052020c03f8619012642ac09880a88053) (q (ReplayFast.packedGroup 6 0x1660bb800280af24840014053a6e2007a028c6a10005013e6ce801e808b348c001404181a2007a01ec86b000500ee262801e807302dc00f4037896e007a01ac4b9003d00c6261801e805f181400f402d86da000a012c0e70005008e260801e8043016c00f401d805632f200dc3bd0005000616e8003003e0074072801900aa072c00d800101ce113c27b8edf08e6402c78280b7017202b40c7806f030a404c7dc82230076225c29088690cae035c004806305723f2a00ec0030056006400d883b00aa0004073844f01ba0b740c08f6903e611b40188183010e023413b817f02fa0e2408c8579061a065200dc001089e02d416e801d1076007c001802b01ce3da400d81f2803b000c00c8055017a030416e8181016a0004073840901ca50e4a47943710760edc7fe802100f60072010c01f0056000c0738849167e30d41b383cc803b000c41d80e7003a3da40d78f24803b157c0068211202616547dc401b88da00c403d884902dd000616e80030036039c000883b1dbd000600181810002067400c83ef075a039c227861b01ca20ec6f4925b036e257409a8035009e02f413e84090176033c26d932d0941006e00f801d016a006424083ad089e20ec0108f11098a006c1d7402181ca000200ec01f016a006424083ad089e032c074883b097e006e05681348003006429183ad0902006c000802b0006007c35280e7107605bc302810d127e25b401286e9098a11cc25f8f9f048a09440f98fd11f86059469b4001800600641d6801b0d4a039c41d80011dbe3b4c72b81f30266195c00e82a905663b641c68eea803b00ac00f844f1d8e1484082801d12e2368c5d2401b85ba006c00c83ef075a008400f800300562e94302810d127a24c4352883b1756496c2e487f503e606bc5d88b6a804300ac0018181003600641f783ad01ce20ec0b7925b03e606bc0a8819106ca241200ec0030032039c291872d004e34b44b5401b8006007c01580b50032039c29180cb020228d4436809f1749004e41d8012803300640014015944e007a005c173035e0642002d08b003d000e00f8003000a07ac00583f107aa003c003904f00aa351c0118609003a160407b400b803e00140ab8639001611b4001800f03d6007400a800701ee1f5c0a485c90c0a008497889b1076e186c227897700361f9c1198360803718641be80c48017007c0018005001e07ac0d6801d002a001c07b87d70292172408e818b0c0a294c9788365114e252c1db83a50349001600f8005001e257c302802123fa294c4da89412872254a001c01f000a0144001800b1356257c0a690bf128224e40ce910f259e109a005c13f0c26000c002822d033a25040a6895e8007000c00d88a5000e18e412783968007007c0288023005e42fc49c910f22e20a8449d891500420534001800b0c12001c01689b112a24a7439680370bf608fc27180c1278900de00f861904ce08b405a821f09c500b600f8051004600bc85f8939221e0084016402f805e4b4c07b402f93d2000c30c88850b662f1c4a74003803e008c017800312fd00be00f8051029a008485f8939221e00b40018946805b0674a4792cf01ca0aba011c98b029a00844a48c09137100860a1801e802b007c0018292800b007c00a8081005a008420c801f035a014400281a7000e415a010c01f005a008400a85cf02ca008c0f9819d00a2262c9c889391232146c08889b8805b007c0108051002a06b40b2802303e6184c0178037005a05b43d74037803e059401181f3004200540d6805107a648dc161800700e900be0b2802303e650e4010402d800e41aa010c01f002a06b404085cf02ca008c0ae81f300a200b4010802f0c0a4e44184893d1216460407280370e5a121c28f851d0b4616d41f185e900da263c4c64037803e00542e7802f0c0a0c2402893911272443c94e8934805f0054442810f11e500b600f80e3080a053c4424021803e26b488e89ae802b00ac00a801f00a225fc3028165004607cc017802c802b007c003802b002a059401181f3033a014416e8039006e1a949bd8021007a269448f80410362066c4d6900501de054a020c165004607cc0ce803900560054003803705ba1a949bd8021007a268c46587d701ca50e406e8281110a0a1c0d780c1028e0f1c1a1806105e2068a01ed1710276221428d89ac8043007c2e880510c0a4e445f08939076e443c01080fb253900e600f8165004607cc0ce805111e618142e59391061224e449a81610a3626fa01bc01f02ca008c0f9800100a233dc01b862f110900de00f87d70ba218640ce860527224bc4988893d076e0e341b2893100121fbc0e38d950f5a0a0c40f4031813a015424b402b8006007a00aca0d00f6059401181f3005600e401b803d076e005400f8165004607cc02880311346269c8b09143210222141b888f2802b007c16e801500a206c400390571e2640140758eef035e3cbc020821100ba3f1201ec619033a002438c81c7101e001c1cb4037803e059401181f300a2032c0ec81dd006e21b44378159127e420407c4039803e01ec0158015011e059401181f3033a014491b851b07a60b7417e80d9000e06c42ae90571e5e1bfc020805d0a1e092c7e24037803e18640ce8051001207a48e081c68057007c0b2802303e601444bf85cb272224f48b0802b06e2279c017c97f033a) (ReplayFast.packedGroup 4 0x2f40a883870015003600086190096009400f801d02ae04cc1bd81bd0fce28a4119835f001a0084186864a8043001c010400d82b604cc0d881ad01ba11b40064021a00a0a9c1598084803b007c1c3801d035a006200ec00108da04cc30c801d038e06840cf82770d3e085c094401f803e18e402489da803f42ac0004011829a004200ec025016a030405e815100ba01ec0054013804a001c16e8f68802300440e5816880232f1c0008041039630cc89e8199008a05d40298cbb003203740208ab9035a11b4099815b001b09dc5d84001800206b4012803f0025000641d80230042007c00081b1042200740138613085e01cc0d582e51f5200f40cb81a9035e003400840278362009c172819703660ac40b1402783620b940cb81b302c60adc042402380ce008600081b1003a007c1088fc50aba38cc16b905700421ba4148827b1dde3f9c01c8031006a0e5447381f512d6225c6708046804300040d8801d003e08447e290570086157471982d720d2013c01d8037004609e47f381f5112e447c88886ff072a239c436896b004201ec15680ff28923f4a010c2d7092a1a941568027287e3f4a00fc001003a00940d8883b2009007602580210039000641d8000802f00cc00f40038056005c001404980560124001405d9092007a02dca070005))) (q (ReplayFast.packedGroup 3 0xffc187847080130044005815f07a600040018025033a1864a1b80090196071c05a814a8023000c000800b0c3200440168ab90f5d00460038379002d002e00581f300250036000800306ca172c0178619004a071c19680b50f5a112402e400b82ca000e00d80190a460044001800b15ca2b840178580800700040068025001e1864005801d005e005401483b70006338c5814015801600544d9401d80020034005800315fd0036a1c800702be06c41e9800f0aba0094802943705521bfa005c0110032000400690ab13e204cc02a81ad08da024400e815502a22654005401d835a11b40489090801700040998619074e) (q (ReplayFast.packedGroup 1 0x6001802500ae000c0008005128a21c449d86b7001e016402485cb005e18640128007001229045b4804d0052075c0b8801b185a016c108800d06ca) (ReplayFast.packedGroup 0 0x18009004a000402b80511865)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40905 : (runProg 6 (evenMask 217) (s40905,get4 s40905 0) p40905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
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
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [40] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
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
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h63 h64 h78 h84 h87 h90 h112 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s40905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3176,Z7674,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4246,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1673,Z5664,Z1673,Z1673⟩,⟨Z2329,Z6572,Z2329,Z2329⟩⟩,⟨⟨(R u8 Z159 8),Z3432,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1129,Z4614,Z1129,Z1129⟩,⟨Z1875,(R Z5797 u112 112),Z1875,Z1875⟩,⟨Z2575,Z6808,Z2575,Z2575⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3644,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u90 Z1336 90),Z4998,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2017 u47 47),(R Z6040 u16 16),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2762,(R Z7081 u64 64),Z2762,Z2762⟩⟩,⟨⟨Z604,Z3854,Z604,Z604⟩,⟨(R u84 Z1447 84),Z5279,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2201,Z6328,Z2201,Z2201⟩,⟨Z2880,(R Z7364 u16 16),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3207,(R Z7729 u64 64),(R u65 Z26 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R (R Z4358 u22 22) u124 124),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1749,Z5685,Z1749,Z1749⟩,⟨(R (R Z2457 u16 16) u47 47),Z6620,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨(R u65 Z221 65),Z3496,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1146,Z4668,Z1146,Z1146⟩,⟨(R u45 Z1898 45),(R Z5823 u112 112),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2617 113),(R Z6847 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3707,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1352 90),Z5027,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨Z2048,Z6112,Z2048,Z2048⟩,⟨Z2781,Z7210,Z2781,Z2781⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3882,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u29 Z1523 29),(R Z5303 u112 112),(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u107 Z2227 107),Z6388,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2924 113),(R Z7383 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3316 u112 112) u124 124),Z7787,(R u1 Z44 1)⟩,⟨(R u84 Z1020 84),(R Z4502 u124 124),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1782,Z5755,Z1782,Z1782⟩,⟨(R u113 Z2511 113),Z6692,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3553,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u87 Z1189 87),(R Z4703 u112 112),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1960,(R Z5850 u124 124),Z1960,Z1960⟩,⟨(R u84 Z2667 84),(R Z6885 u16 16),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u90 Z505 90),Z3762,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1382,(R Z5051 u124 124),Z1382,Z1382⟩,⟨(R u8 Z2064 8),Z6184,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2819,(R Z7308 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u78 Z719 78),Z4098,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u63 Z1579 63),(R Z5465 u22 22),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u43 Z2244 43),Z6430,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2972 u26 26),(R Z7467 u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3372,Z7833,(R u1 Z92 1)⟩,⟨(R u84 Z1036 84),Z4575,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1847,(R Z5774 u112 112),Z1847,Z1847⟩,⟨(R u49 Z2527 49),(R Z6747 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z344,Z3598,Z344,Z344⟩,⟨(R u87 Z1231 87),(R Z4932 u112 112),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z1985,Z5976,Z1985,Z1985⟩,⟨(R u113 Z2720 113),(R Z6991 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3816,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1411,Z5251,Z1411,Z1411⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6260 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2861 u64 64),(R Z7337 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z772,Z4213,Z772,Z772⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5486 u22 22),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 Z2310 45),Z6476,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u63 (R u43 Z3016 43) 63),Z7608,(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3184 u64 64),Z7679,(R u1 Z9 1)⟩,⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z4329 u22 22),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1678,Z5668,Z1678,Z1678⟩,⟨(R u45 Z2334 45),Z6584,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3439,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1133,Z4628,Z1133,Z1133⟩,⟨Z1879,Z5803,Z1879,Z1879⟩,⟨(R u49 Z2579 49),Z6820,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3653,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1340 90),Z5013,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2022 u47 47),Z6052,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2769,(R Z7136 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z611,Z3861,Z611,Z611⟩,⟨(R u84 Z1456 84),Z5283,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2206,Z6344,Z2206,Z2206⟩,⟨Z2885,(R (R Z7369 u16 16) u64 64),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3229 63),(R Z7753 u64 64),(R u65 Z30 65)⟩,⟨(R u87 (R u84 Z968 84) 87),(R Z4363 u22 22),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1768,(R Z5693 u112 112),Z1768,Z1768⟩,⟨(R u49 Z2490 49),Z6648,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3505,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1177 87),(R Z4676 u112 112),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u109 Z1918 109),(R Z5828 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2639,Z6857,Z2639,Z2639⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3716,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1356 90),Z5032,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2052,Z6124,Z2052,Z2052⟩,⟨Z2785,(R Z7264 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u78 Z699 78),Z3886,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u78 Z1559 78),Z5308,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2232 107),Z6404,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2937 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3321,(R Z7793 u64 64),(R u65 Z64 65)⟩,⟨(R u84 Z1024 84),Z4556,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u43 Z1793 43),Z5759,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2515 113),(R Z6712 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3574,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u87 Z1193 87),(R Z4711 u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1966,(R Z5857 u124 124),Z1966,Z1966⟩,⟨Z2681,(R Z6917 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u43 Z525 43),Z3767,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1387,(R Z5212 u22 22),Z1387,Z1387⟩,⟨(R u8 Z2068 8),Z6208,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2834 u127 127),(R Z7320 u16 16),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u78 Z723 78),Z4108,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u63 (R u29 Z1588 29) 63),(R Z5469 u22 22),(R u63 (R u29 Z1588 29) 63),(R u63 (R u29 Z1588 29) 63)⟩,⟨(R u43 Z2248 43),Z6438,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2989,(R Z7488 u64 64),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3382,(R Z7839 u64 64),(R u1 Z104 1)⟩,⟨(R u84 Z1040 84),Z4584,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1853,(R Z5779 u112 112),Z1853,Z1853⟩,⟨(R u49 Z2531 49),(R Z6767 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3614,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u84 Z1238 84),(R Z4954 u22 22),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1989,Z5996,Z1989,Z1989⟩,⟨Z2734,(R Z7008 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z568,Z3825,Z568,Z568⟩,⟨Z1420,(R Z5255 u124 124),Z1420,Z1420⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6284 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2867,(R (R Z7342 u16 16) u64 64),Z2867,Z2867⟩⟩,⟨⟨Z776,Z4220,Z776,Z776⟩,⟨Z1652,(R (R Z5491 u22 22) u124 124),Z1652,Z1652⟩,⟨(R u109 Z2315 109),(R Z6490 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7626 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3189,(R Z7686 u64 64),(R u1 Z18 1)⟩,⟨(R u90 (R u84 Z920 84) 90),(R Z4336 u22 22),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5673,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2361 109),(R Z6597 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3464,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1137,Z4636,Z1137,Z1137⟩,⟨Z1884,(R Z5809 u112 112),Z1884,Z1884⟩,⟨(R u49 Z2591 49),(R Z6838 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3668,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1344 90),Z5017,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2028,Z6076,Z2028,Z2028⟩,⟨Z2773,(R Z7157 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z615,Z3873,Z615,Z615⟩,⟨(R u29 Z1471 29),(R Z5289 u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u43 Z2214 43),Z6356,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2889,(R Z7373 u16 16),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z7767 u64 64),(R u1 Z36 1)⟩,⟨(R u87 Z979 87),Z4484,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1772,(R Z5698 u112 112),Z1772,Z1772⟩,⟨(R u49 Z2499 49),Z6664,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3521,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1181 87),(R Z4684 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 Z1931 109),Z5833,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2651 u20 20),(R Z6868 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u78 Z496 78),Z3735,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1361,(R Z5039 u124 124),Z1361,Z1361⟩,⟨(R u8 Z2056 8),Z6144,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2790,(R Z7294 u16 16),Z2790,Z2790⟩⟩,⟨⟨(R u78 Z709 78),(R Z4064 u22 22),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u90 Z1563 90),(R Z5446 u22 22),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u107 Z2236 107),Z6414,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2949,(R (R Z7396 u16 16) u64 64),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3326,(R Z7811 u64 64),(R u65 Z68 65)⟩,⟨(R u84 Z1028 84),Z4562,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u107 Z1818 107),Z5764,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2519 113),Z6721,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3582,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u87 Z1197 87),(R Z4724 u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1972,(R Z5864 u112 112),Z1972,Z1972⟩,⟨(R u49 Z2694 49),(R Z6929 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3793,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1397,(R Z5216 u22 22),Z1397,Z1397⟩,⟨Z2081,(R Z6232 u64 64),Z2081,Z2081⟩,⟨Z2844,(R Z7326 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4116,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u87 Z1606 87),(R Z5475 u22 22),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u43 Z2252 43),(R Z6446 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2993 u124 124),(R Z7551 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3399,(R Z7845 u64 64),(R u65 Z118 65)⟩,⟨(R u87 Z1071 87),Z4600,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1859,Z5784,Z1859,Z1859⟩,⟨(R u113 Z2551 113),(R Z6775 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3619,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1254,(R (R Z4961 u22 22) u112 112),Z1254,Z1254⟩,⟨Z1993,Z6008,Z1993,Z1993⟩,⟨Z2746,(R Z7030 u64 64),Z2746,Z2746⟩⟩,⟨⟨(R Z587 u16 16),Z3831,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1435 u20 20) u26 26),Z5270,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨Z2174,Z6298,Z2174,Z2174⟩,⟨Z2871,(R Z7348 u16 16),Z2871,Z2871⟩⟩,⟨⟨(R u78 Z815 78),(R Z4234 u112 112),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1662,(R (R Z5496 u22 22) u124 124),Z1662,Z1662⟩,⟨(R u109 Z2321 109),Z6536,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3074 u64 64),(R Z7651 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3199,(R Z7704 u64 64),(R u65 Z22 65)⟩,⟨(R u90 Z927 90),(R (R Z4350 u22 22) u112 112),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1742,Z5681,Z1742,Z1742⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6606,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3489,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1142,Z4644,Z1142,Z1142⟩,⟨Z1888,Z5817,Z1888,Z1888⟩,⟨(R u113 Z2605 113),Z6842,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z455,Z3680,Z455,Z455⟩,⟨(R u90 Z1348 90),Z5023,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2043,Z6096,Z2043,Z2043⟩,⟨Z2777,(R Z7180 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3878,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R u29 Z1489 29) u61 61),(R Z5298 u112 112),(R (R u29 Z1489 29) u61 61),(R (R u29 Z1489 29) u61 61)⟩,⟨(R u43 Z2223 43),Z6376,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2893,(R Z7378 u16 16),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3312 u124 124) u127 127),Z7778,(R u1 Z40 1)⟩,⟨(R u84 Z1016 84),(R Z4495 u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1778,Z5703,Z1778,Z1778⟩,⟨(R u113 Z2507 113),Z6676,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3546,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u87 Z1185 87),(R (R Z4698 u112 112) u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1950,(R Z5843 u112 112),Z1950,Z1950⟩,⟨Z2660,Z6872,Z2660,Z2660⟩⟩,⟨⟨(R u90 Z501 90),Z3758,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1369,Z5045,Z1369,Z1369⟩,⟨Z2060,Z6160,Z2060,Z2060⟩,⟨(R u63 Z2804 63),(R Z7299 u16 16),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u78 Z714 78),Z4084,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1573 29),(R Z5450 u22 22),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u107 Z2240 107),Z6422,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2963,(R Z7433 u64 64),Z2963,Z2963⟩⟩⟩,⟨⟨⟨Z87,Z3339,Z7825,Z87⟩,⟨(R u84 Z1032 84),(R Z4570 u112 112),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u107 Z1830 107),(R Z5769 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2523 49),(R Z6732 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3589,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u8 Z1221 8),Z4928,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1981,Z5956,Z1981,Z1981⟩,⟨(R u113 Z2713 113),(R Z6970 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3800,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1407,(R Z5220 u22 22),Z1407,Z1407⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z6244 u16 16),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2852,(R Z7333 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z755,(R Z4196 u22 22),Z755,Z755⟩,⟨Z1626,(R Z5482 u22 22),Z1626,Z1626⟩,⟨(R (R Z2294 u112 112) u124 124),Z6464,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R u43 Z3007 43),(R Z7587 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨Z139,Z3415,(R Z7851 u64 64),Z139⟩,⟨Z1124,(R Z4604 u112 112),Z1124,Z1124⟩,⟨Z1866,(R Z5791 u112 112),Z1866,Z1866⟩,⟨(R u113 Z2555 113),Z6787,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3635,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u90 Z1290 90),Z4992,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2006,Z6024,Z2006,Z2006⟩,⟨(R Z2757 u22 22),(R Z7056 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R Z591 u16 16),Z3842,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z5274 u124 124),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨Z2178,Z6316,Z2178,Z2178⟩,⟨Z2876,(R Z7355 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4239,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1668,(R (R Z5501 u22 22) u112 112),Z1668,Z1668⟩,⟨(R u109 Z2325 109),Z6560,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3137 109),(R Z7666 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3179 u61 61) u64 64),Z7675,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4248,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1674,Z5665,Z1674,Z1674⟩,⟨(R u45 Z2330 45),Z6576,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3433,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1130,Z4616,Z1130,Z1130⟩,⟨Z1876,(R Z5799 u124 124),Z1876,Z1876⟩,⟨(R u49 Z2576 49),Z6812,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3649,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u90 Z1337 90),(R Z4999 u124 124),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2018 u47 47),Z6044,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2763,Z7112,Z2763,Z2763⟩⟩,⟨⟨Z605,Z3858,Z605,Z605⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z5280 u112 112),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨Z2202,Z6332,Z2202,Z2202⟩,⟨Z2881,(R Z7365 u16 16),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3208,Z7737,(R u65 Z27 65)⟩,⟨(R Z960 u20 20),(R (R Z4359 u22 22) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1754,(R Z5688 u112 112),Z1754,Z1754⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6628 u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z225 65),Z3498,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1147,(R Z4673 u112 112),Z1147,Z1147⟩,⟨(R u45 Z1899 45),Z5824,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2626,Z6850,Z2626,Z2626⟩⟩,⟨⟨(R Z481 u14 14),Z3708,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u90 Z1353 90),Z5029,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2049,Z6116,Z2049,Z2049⟩,⟨Z2782,(R Z7226 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R u109 Z657 109),Z3883,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z5304 u112 112) u124 124),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2228 107),Z6392,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2928 113),(R Z7384 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3317,(R Z7790 u64 64),(R u1 Z45 1)⟩,⟨(R u84 Z1021 84),(R Z4504 u124 124),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1784,(R Z5756 u112 112),Z1784,Z1784⟩,⟨(R u113 Z2512 113),Z6696,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3555,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u87 Z1190 87),(R Z4704 u112 112),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1961,(R Z5853 u112 112),Z1961,Z1961⟩,⟨(R u84 Z2670 84),Z6889,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z512,Z3763,Z512,Z512⟩,⟨Z1383,Z5052,Z1383,Z1383⟩,⟨(R u8 Z2065 8),Z6185,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u87 Z2820 87),(R Z7311 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u78 Z720 78),(R Z4102 u112 112),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u63 Z1582 63),(R Z5466 u22 22),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u43 Z2245 43),Z6432,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2978,(R Z7473 u64 64),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3375,Z7834,(R u1 Z100 1)⟩,⟨(R u84 Z1037 84),Z4576,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1849,Z5775,Z1849,Z1849⟩,⟨(R u49 Z2528 49),Z6758,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3599,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 (R u84 Z1232 84) 87),Z4933,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z1986,Z5978,Z1986,Z1986⟩,⟨(R u113 Z2725 113),(R Z7000 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z559,Z3817,Z559,Z559⟩,⟨Z1412,Z5252,Z1412,Z1412⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6264 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2864 u64 64),(R Z7338 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z773,Z4214,Z773,Z773⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5488 u22 22),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6480,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7611 u64 64),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3185,(R Z7681 u64 64),(R u1 Z11 1)⟩,⟨(R (R Z906 u20 20) u22 22),(R Z4330 u22 22),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5669 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2335 45),Z6586,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3460,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1134,(R Z4630 u112 112),Z1134,Z1134⟩,⟨Z1880,(R Z5804 u124 124),Z1880,Z1880⟩,⟨(R u49 Z2587 49),Z6823,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3654,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1341 90),Z5014,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2023,Z6056,Z2023,Z2023⟩,⟨Z2770,Z7141,Z2770,Z2770⟩⟩,⟨⟨Z612,Z3863,Z612,Z612⟩,⟨(R u29 Z1467 29),Z5286,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u43 Z2210 43),(R Z6348 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2886,(R Z7370 u16 16),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7758 u64 64),(R u65 Z32 65)⟩,⟨(R u87 (R u84 Z969 84) 87),Z4474,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1769,Z5694,Z1769,Z1769⟩,⟨(R u49 Z2491 49),(R Z6650 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3506,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1178 87),Z4678,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 Z1924 109),(R (R Z5829 u112 112) u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2640,(R Z6862 u64 64),Z2640,Z2640⟩⟩,⟨⟨(R u78 Z486 78),Z3719,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1358 90),(R Z5033 u124 124),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u8 Z2053 8),Z6132,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2786,(R Z7271 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R u78 Z702 78),Z3966,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1560,(R Z5310 u124 124),Z1560,Z1560⟩,⟨(R u107 Z2233 107),Z6406,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2942,(R (R Z7391 u16 16) u64 64),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3322,(R Z7795 u64 64),(R u65 Z65 65)⟩,⟨(R u84 Z1025 84),Z4557,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u43 Z1801 43),Z5761,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2516 113),Z6713,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z300,Z3575,Z300,Z300⟩,⟨(R u87 Z1194 87),(R Z4712 u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1967,Z5858,Z1967,Z1967⟩,⟨(R u49 Z2682 49),(R Z6918 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z530 43),Z3769,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1388,(R Z5213 u22 22),Z1388,Z1388⟩,⟨(R u8 Z2069 8),Z6212,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2840,(R Z7321 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z724,(R Z4110 u124 124),Z724,Z724⟩,⟨(R u63 Z1591 63),(R (R Z5470 u22 22) u124 124),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u43 Z2249 43),Z6440,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2990 90),(R Z7511 u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3388,(R Z7841 u64 64),(R u65 Z115 65)⟩,⟨(R u84 Z1041 84),Z4590,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1854,(R (R Z5780 u112 112) u124 124),Z1854,Z1854⟩,⟨(R u49 Z2532 49),(R Z6770 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3615,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u84 Z1240 84),(R Z4956 u22 22),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1990,Z6000,Z1990,Z1990⟩,⟨Z2736,(R Z7015 u64 64),Z2736,Z2736⟩⟩,⟨⟨Z573,Z3826,Z573,Z573⟩,⟨Z1423,Z5256,Z1423,Z1423⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6289 u16 16) u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2868,(R Z7344 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z804 78),Z4224,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1658,(R Z5492 u22 22),Z1658,Z1658⟩,⟨(R u109 Z2316 109),(R Z6492 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3056,(R Z7631 u64 64),Z3056,Z3056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3191,(R Z7687 u64 64),(R u65 Z19 65)⟩,⟨(R u90 (R u84 Z923 84) 90),(R Z4344 u22 22),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5675 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6598 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3465,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1138,(R Z4638 u124 124),Z1138,Z1138⟩,⟨Z1885,(R Z5811 u124 124),Z1885,Z1885⟩,⟨(R u113 Z2602 113),Z6839,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3671,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1345 90),(R Z5018 u124 124),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2029,Z6080,Z2029,Z2029⟩,⟨Z2774,(R Z7162 u64 64),Z2774,Z2774⟩⟩,⟨⟨Z616,Z3874,Z616,Z616⟩,⟨(R u29 Z1472 29),Z5290,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u43 Z2216 43),Z6364,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2890,(R Z7374 u16 16),Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7768 u64 64),(R u1 Z37 1)⟩,⟨(R u87 Z980 87),Z4488,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1773,(R (R Z5699 u112 112) u124 124),Z1773,Z1773⟩,⟨(R u49 Z2500 49),(R Z6669 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z244,Z3524,Z244,Z244⟩,⟨(R u87 Z1182 87),Z4688,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1939,(R Z5835 u124 124),Z1939,Z1939⟩,⟨(R Z2652 u20 20),Z6869,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3737,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1362,(R Z5042 u112 112),Z1362,Z1362⟩,⟨Z2057,Z6148,Z2057,Z2057⟩,⟨(R u63 Z2792 63),(R Z7295 u16 16),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u78 Z710 78),Z4074,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5447 u22 22),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u107 Z2237 107),Z6416,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2952,(R (R Z7397 u16 16) u64 64),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3327,(R Z7814 u64 64),(R u65 Z69 65)⟩,⟨(R u84 Z1029 84),Z4564,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u107 Z1819 107),(R Z5765 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2520 113),Z6722,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3583,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u87 Z1198 87),(R Z4922 u22 22),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1973,(R (R Z5866 u112 112) u124 124),Z1973,Z1973⟩,⟨(R u49 Z2700 49),(R (R Z6931 u16 16) u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3794,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1398,(R (R Z5217 u22 22) u112 112),Z1398,Z1398⟩,⟨Z2087,(R Z6236 u16 16),Z2087,Z2087⟩,⟨Z2846,(R Z7327 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4193 u22 22),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u87 Z1615 87),(R (R Z5476 u22 22) u112 112),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u107 Z2270 107),(R Z6448 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2999,(R Z7556 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3403,(R Z7847 u64 64),(R u65 Z125 65)⟩,⟨(R u87 Z1072 87),(R Z4601 u112 112),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1862,(R Z5786 u124 124),Z1862,Z1862⟩,⟨(R u113 Z2552 113),(R Z6776 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3620,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1278 u26 26),(R Z4962 u22 22),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z1994,Z6012,Z1994,Z1994⟩,⟨Z2748,(R Z7033 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R Z588 u16 16),Z3833,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1437 u20 20) u26 26),Z5271,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨Z2175,Z6300,Z2175,Z2175⟩,⟨Z2872,(R (R Z7352 u16 16) u64 64),Z2872,Z2872⟩⟩,⟨⟨(R (R Z828 u72 72) u112 112),(R Z4236 u112 112),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1664,(R Z5497 u22 22),Z1664,Z1664⟩,⟨(R u109 Z2322 109),Z6540,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3075 u64 64),Z7654,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3202,Z7708,(R u65 Z23 65)⟩,⟨Z936,(R (R Z4352 u22 22) u112 112),Z936,Z936⟩,⟨Z1744,(R Z5682 u112 112),Z1744,Z1744⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6608,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3491,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1143,Z4652,Z1143,Z1143⟩,⟨Z1889,(R Z5818 u112 112),Z1889,Z1889⟩,⟨(R u113 Z2612 113),Z6844,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z459,Z3682,Z459,Z459⟩,⟨(R u90 Z1349 90),(R Z5024 u112 112),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2044,(R Z6098 u64 64),Z2044,Z2044⟩,⟨Z2778,(R (R Z7187 u16 16) u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3879,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R u29 Z1490 29) u61 61),Z5299,(R (R u29 Z1490 29) u61 61),(R (R u29 Z1490 29) u61 61)⟩,⟨(R u43 Z2224 43),Z6378,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u49 Z2902 49),(R Z7379 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z3313 u112 112) u124 124) u127 127),(R Z7781 u64 64),(R u1 Z41 1)⟩,⟨(R u84 Z1017 84),(R Z4496 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1779,(R Z5705 u124 124),Z1779,Z1779⟩,⟨(R u113 Z2508 113),Z6680,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3547,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u87 Z1186 87),(R (R Z4700 u112 112) u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1955,(R (R Z5844 u112 112) u124 124),Z1955,Z1955⟩,⟨(R u84 Z2661 84),(R Z6873 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3759,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1371,(R Z5047 u112 112),Z1371,Z1371⟩,⟨Z2061,(R Z6166 u64 64),Z2061,Z2061⟩,⟨(R Z2810 u23 23),(R Z7301 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u78 Z715 78),Z4090,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u29 Z1575 29),(R (R Z5451 u22 22) u124 124),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u107 Z2241 107),Z6424,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2968 u26 26),(R Z7452 u64 64),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩⟩,⟨⟨⟨Z88,Z3351,(R Z7826 u64 64),Z88⟩,⟨(R u84 Z1033 84),(R Z4572 u112 112),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1833,Z5770,Z1833,Z1833⟩,⟨(R u49 Z2524 49),Z6736,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z341,Z3591,Z341,Z341⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),Z4929,(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z1982,Z5960,Z1982,Z1982⟩,⟨(R u113 Z2714 113),Z6973,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3810,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1408,Z5248,Z1408,Z1408⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z6248 u16 16),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2853,(R Z7334 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z756,Z4206,Z756,Z756⟩,⟨Z1627,(R (R Z5483 u22 22) u112 112),Z1627,Z1627⟩,⟨(R u45 Z2299 45),Z6466,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3009 43),(R Z7596 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨Z141,Z3417,Z141,Z141⟩,⟨Z1125,Z4608,Z1125,Z1125⟩,⟨Z1867,Z5792,Z1867,Z1867⟩,⟨(R u113 Z2556 113),(R Z6792 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3637,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1306 u93 93),Z4994,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2008,(R Z6026 u64 64),Z2008,Z2008⟩,⟨(R Z2758 u22 22),(R Z7059 u16 16),(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨Z592,Z3843,Z592,Z592⟩,⟨(R u90 Z1442 90),Z5275,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2179,Z6320,Z2179,Z2179⟩,⟨Z2877,(R Z7356 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4240,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1669,(R (R Z5503 u22 22) u124 124),Z1669,Z1669⟩,⟨(R u109 Z2326 109),(R Z6565 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3139 109),Z7667,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3181 u61 61) u64 64),(R Z7677 u64 64),(R u1 Z5 1)⟩,⟨Z883,(R Z4322 u22 22),Z883,Z883⟩,⟨Z1675,Z5666,Z1675,Z1675⟩,⟨(R u45 Z2331 45),Z6578,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3434,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1131,Z4624,Z1131,Z1131⟩,⟨Z1877,Z5800,Z1877,Z1877⟩,⟨(R u49 Z2577 49),(R Z6817 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3651,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u90 Z1338 90),Z5000,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2020 u47 47),Z6048,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2764,(R Z7117 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z608,Z3859,Z608,Z608⟩,⟨(R u90 Z1451 90),Z5281,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2203,Z6336,Z2203,Z2203⟩,⟨Z2882,(R Z7366 u16 16),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3209,(R Z7740 u64 64),(R u65 Z28 65)⟩,⟨(R Z962 u23 23),(R (R Z4360 u22 22) u124 124),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1755,Z5689,Z1755,Z1755⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6630,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3500,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1175 87),(R Z4674 u112 112),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u45 Z1904 45),(R Z5825 u124 124),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2628,Z6852,Z2628,Z2628⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z3712,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R u90 Z1354 90),Z5030,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2050,Z6118,Z2050,Z2050⟩,⟨Z2783,(R Z7237 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u109 Z659 109),Z3884,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u90 Z1556 90),(R Z5305 u112 112),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u107 Z2229 107),(R Z6400 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2930 113),(R Z7385 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3318,Z7791,(R u65 Z62 65)⟩,⟨(R u84 Z1022 84),Z4508,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u43 Z1789 43),Z5757,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2513 113),(R Z6700 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z292,Z3557,Z292,Z292⟩,⟨(R u87 Z1191 87),(R Z4709 u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1962,(R (R Z5854 u112 112) u124 124),Z1962,Z1962⟩,⟨(R u84 Z2673 84),Z6895,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u43 Z519 43),Z3764,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1384,(R Z5054 u124 124),Z1384,Z1384⟩,⟨Z2066,Z6188,Z2066,Z2066⟩,⟨(R u87 Z2823 87),(R Z7314 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u78 Z721 78),(R Z4104 u112 112),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u29 Z1584 29),(R Z5467 u22 22),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u43 Z2246 43),Z6434,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u90 Z2979 90),(R Z7478 u64 64),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3378,(R Z7836 u64 64),(R u1 Z101 1)⟩,⟨(R u84 Z1038 84),(R Z4578 u124 124),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1850,(R Z5776 u124 124),Z1850,Z1850⟩,⟨(R u49 Z2529 49),(R Z6764 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3601,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 (R u84 Z1234 84) 87),(R Z4934 u124 124),(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨Z1987,Z5980,Z1987,Z1987⟩,⟨(R u113 Z2726 113),Z7003,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z565,Z3818,Z565,Z565⟩,⟨Z1413,(R Z5253 u112 112),Z1413,Z1413⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6270 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2865 u64 64),(R Z7339 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z774,Z4215,Z774,Z774⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5489 u22 22) u112 112),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2313 109),Z6484,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3041 107),(R Z7617 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3186,Z7682,(R u1 Z12 1)⟩,⟨(R (R Z907 u20 20) u26 26),(R Z4331 u22 22),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5670,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2337 45),Z6588,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z182,Z3462,Z182,Z182⟩,⟨Z1135,(R Z4632 u112 112),Z1135,Z1135⟩,⟨Z1881,(R Z5807 u112 112),Z1881,Z1881⟩,⟨(R u49 Z2588 49),(R Z6828 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3656,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1342 90),Z5015,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2025,Z6070,Z2025,Z2025⟩,⟨Z2771,(R Z7144 u64 64),Z2771,Z2771⟩⟩,⟨⟨Z613,Z3866,Z613,Z613⟩,⟨(R u29 Z1468 29),(R Z5287 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u43 Z2212 43),Z6350,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2887,(R Z7371 u16 16),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7762 u64 64),(R u65 Z34 65)⟩,⟨(R u84 Z970 84),Z4476,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1770,(R Z5695 u124 124),Z1770,Z1770⟩,⟨(R u49 Z2495 49),Z6660,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3517,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1179 87),Z4680,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u109 Z1925 109),(R Z5830 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2645,Z6863,Z2645,Z2645⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3722,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1359 90),Z5034,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z2054,Z6136,Z2054,Z2054⟩,⟨Z2787,(R Z7277 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z705 78),Z4056,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u78 Z1561 78),(R Z5444 u22 22),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u107 Z2234 107),Z6410,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2946,(R Z7392 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3323,(R Z7796 u64 64),(R u65 Z66 65)⟩,⟨(R u84 Z1026 84),Z4558,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1807,Z5762,Z1807,Z1807⟩,⟨(R u113 Z2517 113),(R Z6715 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3578,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u87 Z1195 87),Z4714,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1969,(R Z5860 u124 124),Z1969,Z1969⟩,⟨(R u49 Z2687 49),(R Z6920 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3773,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1389,(R Z5214 u22 22),Z1389,Z1389⟩,⟨Z2076,Z6216,Z2076,Z2076⟩,⟨Z2841,(R Z7323 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4112 u124 124),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u87 Z1603 87),(R Z5471 u22 22),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u43 Z2250 43),Z6442,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u90 Z2991 90),Z7535,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3392,(R Z7842 u64 64),(R u65 Z116 65)⟩,⟨Z1042,Z4592,Z1042,Z1042⟩,⟨Z1856,(R Z5781 u112 112),Z1856,Z1856⟩,⟨(R u113 Z2549 113),(R Z6772 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3616,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1242,(R Z4957 u22 22),Z1242,Z1242⟩,⟨Z1991,Z6005,Z1991,Z1991⟩,⟨Z2737,(R Z7021 u64 64),Z2737,Z2737⟩⟩,⟨⟨Z579,Z3829,Z579,Z579⟩,⟨Z1432,Z5268,Z1432,Z1432⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6292 u16 16) u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2869,(R Z7345 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z806 78),Z4228,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1660,(R (R Z5494 u22 22) u112 112),Z1660,Z1660⟩,⟨(R u109 Z2317 109),Z6508,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3067,(R Z7632 u64 64),Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3195,(R Z7696 u64 64),(R u65 Z20 65)⟩,⟨(R u90 (R u84 Z924 84) 90),(R Z4346 u22 22),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5676,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2363 109),(R Z6600 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z194,Z3467,Z194,Z194⟩,⟨Z1140,(R Z4640 u124 124),Z1140,Z1140⟩,⟨Z1886,Z5812,Z1886,Z1886⟩,⟨(R u113 Z2603 113),Z6840,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3672,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1346 90),Z5019,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2032,Z6084,Z2032,Z2032⟩,⟨Z2775,(R Z7166 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z617,Z3875,Z617,Z617⟩,⟨(R u29 Z1474 29),Z5294,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u43 Z2218 43),Z6368,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2891,(R (R Z7376 u16 16) u64 64),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3305,Z7772,(R u1 Z38 1)⟩,⟨(R u87 Z981 87),Z4492,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1774,(R Z5700 u112 112),Z1774,Z1774⟩,⟨(R u49 Z2505 49),(R Z6670 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,Z3525,Z247,Z247⟩,⟨(R u87 Z1183 87),(R Z4694 u112 112),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1943,(R Z5838 u112 112),Z1943,Z1943⟩,⟨(R Z2653 u20 20),Z6870,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u78 Z498 78),Z3739,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1365,Z5043,Z1365,Z1365⟩,⟨(R u8 Z2058 8),Z6152,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u63 Z2795 63),(R Z7296 u16 16),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u78 Z711 78),Z4076,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u78 Z1565 78),(R Z5448 u22 22),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u107 Z2238 107),Z6418,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2958,Z7402,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3328,(R Z7816 u64 64),(R u65 Z70 65)⟩,⟨(R u84 Z1030 84),Z4566,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u107 Z1827 107),Z5766,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),Z6725,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3585,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u87 Z1199 87),Z4925,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1975,(R Z5869 u124 124),Z1975,Z1975⟩,⟨(R u113 Z2708 113),(R Z6945 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3795,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1399,(R Z5218 u22 22),Z1399,Z1399⟩,⟨(R Z2096 u112 112),(R Z6240 u16 16),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2847,(R (R Z7331 u16 16) u64 64),Z2847,Z2847⟩⟩,⟨⟨(R Z750 u47 47),(R Z4194 u22 22),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R (R Z1621 u93 93) u127 127),(R (R Z5478 u22 22) u124 124),(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R u107 Z2272 107),Z6456,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3002 43),(R Z7577 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3412,(R Z7848 u64 64),(R u65 Z126 65)⟩,⟨(R Z1093 u93 93),(R Z4602 u112 112),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1863,Z5789,Z1863,Z1863⟩,⟨(R u113 Z2553 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3632,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u90 Z1283 90),(R (R Z4963 u22 22) u124 124),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z1995,Z6016,Z1995,Z1995⟩,⟨Z2751,(R Z7035 u64 64),Z2751,Z2751⟩⟩,⟨⟨Z589,Z3835,Z589,Z589⟩,⟨(R (R Z1439 u20 20) u26 26),(R Z5272 u112 112),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨Z2176,Z6304,Z2176,Z2176⟩,⟨Z2874,(R Z7353 u16 16),Z2874,Z2874⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4237,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1665,(R (R Z5499 u22 22) u112 112),Z1665,Z1665⟩,⟨(R u109 Z2323 109),Z6546,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3077 u64 64),Z7656,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3205,(R Z7711 u64 64),(R u65 Z24 65)⟩,⟨(R (R Z957 u20 20) u23 23),(R Z4355 u22 22),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1746,Z5683,Z1746,Z1746⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6612,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u1 Z211 1),Z3493,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1144,(R Z4656 u112 112),Z1144,Z1144⟩,⟨Z1890,Z5819,Z1890,Z1890⟩,⟨(R u113 Z2614 113),Z6845,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z463,Z3683,Z463,Z463⟩,⟨(R u90 Z1350 90),Z5025,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2046,(R Z6100 u64 64),Z2046,Z2046⟩,⟨Z2779,Z7188,Z2779,Z2779⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3880,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R u29 Z1492 29) u61 61),(R Z5300 u124 124),(R (R u29 Z1492 29) u61 61),(R (R u29 Z1492 29) u61 61)⟩,⟨(R (R u43 Z2225 43) u47 47),Z6380,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R Z2916 u61 61),(R Z7380 u16 16),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3314 u112 112) u127 127),Z7783,(R u1 Z42 1)⟩,⟨(R u84 Z1018 84),Z4498,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1780,Z5753,Z1780,Z1780⟩,⟨(R u113 Z2509 113),Z6684,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3550,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u87 Z1187 87),(R Z4701 u112 112),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1956,(R Z5845 u112 112),Z1956,Z1956⟩,⟨(R u84 Z2664 84),(R Z6877 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u78 Z503 78),Z3760,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1377,(R (R Z5048 u112 112) u124 124),Z1377,Z1377⟩,⟨(R u8 Z2062 8),(R Z6168 u64 64),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2816,(R Z7302 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u78 Z717 78),Z4092,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u63 (R u29 Z1576 29) 63),(R Z5452 u22 22),(R u63 (R u29 Z1576 29) 63),(R u63 (R u29 Z1576 29) 63)⟩,⟨Z2242,Z6426,Z2242,Z2242⟩,⟨(R Z2970 u26 26),Z7457,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3357,(R Z7829 u64 64),(R u1 Z89 1)⟩,⟨(R u84 Z1034 84),Z4573,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1837,(R Z5771 u124 124),Z1837,Z1837⟩,⟨(R u49 Z2525 49),Z6738,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3595,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 (R u84 Z1228 84) 87),Z4930,(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨Z1983,Z5964,Z1983,Z1983⟩,⟨(R u113 Z2718 113),Z6976,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3811,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1409,Z5249,Z1409,Z1409⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z6252 u16 16),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z2856,(R Z7335 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z758,Z4207,Z758,Z758⟩,⟨Z1630,(R Z5484 u22 22),Z1630,Z1630⟩,⟨(R u45 Z2301 45),Z6468,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u63 (R u43 Z3011 43) 63),Z7601,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3418,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1127,(R Z4610 u124 124),Z1127,Z1127⟩,⟨Z1870,(R Z5793 u124 124),Z1870,Z1870⟩,⟨(R u113 Z2558 113),Z6796,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3639,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u90 Z1334 90),Z4995,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2012,Z6032,Z2012,Z2012⟩,⟨(R Z2759 u22 22),(R Z7062 u16 16),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z596,Z3847,Z596,Z596⟩,⟨(R u84 Z1444 84),Z5277,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2195,Z6324,Z2195,Z2195⟩,⟨Z2878,(R (R Z7361 u16 16) u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4242 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1671,(R (R Z5506 u22 22) u124 124),Z1671,Z1671⟩,⟨(R u109 Z2327 109),(R Z6566 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3153 u93 93) u127 127),(R Z7672 u64 64),(R (R Z3153 u93 93) u127 127),(R (R Z3153 u93 93) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3182 u61 61) u64 64),Z7678,(R u1 Z8 1)⟩,⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z4324 u22 22),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1677,(R Z5667 u112 112),Z1677,Z1677⟩,⟨(R u45 Z2332 45),Z6580,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z176,Z3437,Z176,Z176⟩,⟨Z1132,Z4626,Z1132,Z1132⟩,⟨Z1878,(R Z5802 u112 112),Z1878,Z1878⟩,⟨(R u49 Z2578 49),Z6819,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z406,Z3652,Z406,Z406⟩,⟨(R u90 Z1339 90),Z5012,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2021 u47 47),Z6050,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2768,(R Z7127 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z609,Z3860,Z609,Z609⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z5282 u124 124),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨Z2204,Z6340,Z2204,Z2204⟩,⟨Z2883,(R Z7367 u16 16),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3210,(R Z7747 u64 64),(R u65 Z29 65)⟩,⟨(R u87 (R u84 Z967 84) 87),(R Z4361 u22 22),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1756,Z5691,Z1756,Z1756⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6640,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3501,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1176 87),(R Z4675 u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1913,Z5826,Z1913,Z1913⟩,⟨Z2633,(R Z6855 u64 64),Z2633,Z2633⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3713,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1355 90),(R Z5031 u112 112),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2051,Z6120,Z2051,Z2051⟩,⟨Z2784,Z7261,Z2784,Z2784⟩⟩,⟨⟨(R u78 Z698 78),Z3885,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z5307 u124 124),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u107 Z2230 107),Z6402,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2934 113),(R Z7386 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3320,Z7792,(R u65 Z63 65)⟩,⟨(R u84 Z1023 84),Z4554,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u43 Z1792 43),(R Z5758 u124 124),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2514 113),(R Z6708 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3572,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u87 Z1192 87),(R Z4710 u124 124),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1965,(R Z5855 u112 112),Z1965,Z1965⟩,⟨(R Z2675 u124 124),(R Z6900 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u43 Z522 43),Z3765,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1385,(R Z5210 u22 22),Z1385,Z1385⟩,⟨(R u8 Z2067 8),Z6204,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u87 Z2832 87),(R (R Z7319 u16 16) u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u78 Z722 78),Z4106,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u63 (R u29 Z1585 29) 63),(R (R Z5468 u22 22) u112 112),(R u63 (R u29 Z1585 29) 63),(R u63 (R u29 Z1585 29) 63)⟩,⟨(R u43 Z2247 43),Z6436,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2982 90),(R Z7482 u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3380,Z7837,(R u1 Z102 1)⟩,⟨(R u84 Z1039 84),(R Z4580 u124 124),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1851,Z5777,Z1851,Z1851⟩,⟨(R u49 Z2530 49),(R Z6765 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3613,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u87 Z1236 87),Z4935,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z1988,Z5984,Z1988,Z1988⟩,⟨Z2731,Z7005,Z2731,Z2731⟩⟩,⟨⟨Z567,Z3823,Z567,Z567⟩,⟨Z1419,Z5254,Z1419,Z1419⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6272 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2866 u64 64),(R Z7340 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z775,Z4216,Z775,Z775⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5490 u22 22),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 Z2314 109),Z6488,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3045 107),(R Z7622 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3188,(R Z7684 u64 64),(R u1 Z14 1)⟩,⟨(R (R Z908 u22 22) u26 26),(R Z4332 u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5672,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2360 109),Z6592,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3463,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1136,Z4634,Z1136,Z1136⟩,⟨Z1882,(R (R Z5808 u112 112) u124 124),Z1882,Z1882⟩,⟨(R u49 Z2590 49),Z6833,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z429,Z3658,Z429,Z429⟩,⟨(R u90 Z1343 90),(R Z5016 u112 112),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2026,Z6072,Z2026,Z2026⟩,⟨Z2772,(R Z7151 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z614,Z3868,Z614,Z614⟩,⟨(R u29 Z1469 29),Z5288,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u43 Z2213 43),Z6352,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2888,(R Z7372 u16 16),Z2888,Z2888⟩⟩⟩,⟨⟨⟨Z35,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7765 u64 64),Z35⟩,⟨(R u84 Z971 84),Z4482,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1771,Z5696,Z1771,Z1771⟩,⟨(R u49 Z2496 49),Z6662,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3519,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1180 87),(R Z4682 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 Z1930 109),(R Z5832 u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2650 u20 20),Z6867,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u78 Z492 78),Z3733,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1360,(R Z5037 u112 112),Z1360,Z1360⟩,⟨Z2055,Z6140,Z2055,Z2055⟩,⟨(R u63 Z2789 63),(R Z7282 u64 64),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4062 u22 22),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z5445 u22 22),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u107 Z2235 107),Z6412,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2947,(R (R Z7394 u16 16) u64 64),Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3325,(R Z7807 u64 64),(R u65 Z67 65)⟩,⟨(R u84 Z1027 84),Z4560,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u107 Z1815 107),(R Z5763 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2518 113),Z6719,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z304 8),Z3581,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u87 Z1196 87),Z4716,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1970,(R (R Z5863 u112 112) u124 124),Z1970,Z1970⟩,⟨(R u49 Z2688 49),(R Z6926 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z532 43),Z3774,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1391,(R Z5215 u22 22),Z1391,Z1391⟩,⟨Z2078,Z6220,Z2078,Z2078⟩,⟨Z2843,(R Z7324 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4114,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1604,(R Z5473 u22 22),Z1604,Z1604⟩,⟨(R u43 Z2251 43),Z6444,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u90 Z2992 90),(R Z7538 u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3395,Z7843,(R u65 Z117 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4594,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1858,(R Z5783 u124 124),Z1858,Z1858⟩,⟨(R u113 Z2550 113),(R Z6773 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3618,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u84 Z1245 84),(R Z4960 u22 22),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1992,Z6006,Z1992,Z1992⟩,⟨Z2742,(R Z7026 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R Z586 u16 16),Z3830,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1434 u20 20) u26 26),Z5269,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨Z2155,Z6296,Z2155,Z2155⟩,⟨Z2870,(R Z7347 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z809,Z4232,Z809,Z809⟩,⟨Z1661,(R Z5495 u22 22),Z1661,Z1661⟩,⟨(R u109 Z2320 109),Z6524,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3073 u64 64),(R Z7642 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3197,Z7701,(R u65 Z21 65)⟩,⟨(R u90 Z926 90),(R Z4348 u22 22),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1731,(R Z5677 u124 124),Z1731,Z1731⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6604,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3488,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1141,Z4642,Z1141,Z1141⟩,⟨Z1887,(R Z5814 u124 124),Z1887,Z1887⟩,⟨(R u113 Z2604 113),Z6841,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3677,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1347 90),Z5021,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2038,Z6092,Z2038,Z2038⟩,⟨Z2776,(R Z7169 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z618,Z3876,Z618,Z618⟩,⟨(R u29 Z1477 29),(R Z5295 u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u43 Z2222 43),Z6372,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2892,(R Z7377 u16 16),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z3311 u112 112) u124 124) u127 127),(R Z7775 u64 64),(R u1 Z39 1)⟩,⟨Z982,(R Z4493 u112 112),Z982,Z982⟩,⟨Z1775,(R Z5702 u124 124),Z1775,Z1775⟩,⟨(R u113 Z2506 113),(R Z6672 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3545,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u87 Z1184 87),(R Z4696 u112 112),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1949,(R Z5840 u124 124),Z1949,Z1949⟩,⟨(R Z2654 u20 20),Z6871,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u90 Z499 90),Z3756,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1368,(R Z5044 u124 124),Z1368,Z1368⟩,⟨(R u8 Z2059 8),Z6156,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u63 Z2801 63),(R Z7298 u16 16),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u78 Z712 78),Z4082,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1572,(R (R Z5449 u22 22) u112 112),Z1572,Z1572⟩,⟨(R u107 Z2239 107),Z6420,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2960,(R Z7422 u64 64),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3333,(R Z7822 u64 64),(R u65 Z71 65)⟩,⟨(R u84 Z1031 84),Z4568,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u107 Z1828 107),Z5768,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,(R Z6730 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R Z326 u23 23),Z3586,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1201,Z4927,Z1201,Z1201⟩,⟨Z1979,Z5906,Z1979,Z1979⟩,⟨(R u113 Z2712 113),(R Z6958 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3799,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1401,(R (R Z5219 u22 22) u124 124),Z1401,Z1401⟩,⟨(R (R Z2097 u72 72) u112 112),(R Z6242 u16 16),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2850,(R Z7332 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z753,(R Z4195 u22 22),Z753,Z753⟩,⟨Z1625,(R Z5479 u22 22),Z1625,Z1625⟩,⟨(R u107 Z2277 107),Z6460,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z7584,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3413,(R Z7850 u64 64),(R u65 Z127 65)⟩,⟨Z1122,(R Z4603 u112 112),Z1122,Z1122⟩,⟨Z1864,Z5790,Z1864,Z1864⟩,⟨(R u113 Z2554 113),Z6783,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3633,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u90 Z1284 90),(R Z4964 u22 22),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z1996,Z6020,Z1996,Z1996⟩,⟨(R Z2756 u22 22),(R Z7036 u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R Z590 u16 16),Z3837,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1440 90),Z5273,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2177,Z6312,Z2177,Z2177⟩,⟨Z2875,(R Z7354 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4238,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1667,(R (R (R Z5500 u22 22) u112 112) u124 124),Z1667,Z1667⟩,⟨(R u109 Z2324 109),Z6548,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3078 u64 64),(R Z7659 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3206,(R Z7717 u64 64),(R u65 Z25 65)⟩,⟨(R (R Z958 u20 20) u23 23),(R (R Z4357 u22 22) u124 124),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1748,(R Z5684 u124 124),Z1748,Z1748⟩,⟨(R (R Z2456 u47 47) u64 64),Z6616,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z213 1),Z3495,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1145,(R Z4664 u124 124),Z1145,Z1145⟩,⟨(R u45 Z1892 45),Z5821,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2616 113),Z6846,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z474,Z3684,Z474,Z474⟩,⟨(R u90 Z1351 90),(R Z5026 u124 124),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2047,(R Z6108 u16 16),Z2047,Z2047⟩,⟨Z2780,Z7203,Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3881,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1519,Z5301,Z1519,Z1519⟩,⟨(R u107 Z2226 107),Z6384,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2921 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z3315 u112 112) u124 124) u127 127),(R Z7786 u64 64),(R u1 Z43 1)⟩,⟨(R u84 Z1019 84),Z4500,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1781,Z5754,Z1781,Z1781⟩,⟨(R u113 Z2510 113),(R Z6686 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3551,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u87 Z1188 87),(R Z4702 u112 112),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1959,(R Z5847 u124 124),Z1959,Z1959⟩,⟨Z2666,(R Z6880 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3761,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1381,(R Z5049 u112 112),Z1381,Z1381⟩,⟨Z2063,Z6182,Z2063,Z2063⟩,⟨(R u87 Z2817 87),(R (R Z7306 u16 16) u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u78 Z718 78),Z4096,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1578,(R Z5464 u22 22),Z1578,Z1578⟩,⟨(R u43 Z2243 43),Z6428,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2971 u26 26),(R Z7460 u64 64),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3359,(R Z7832 u64 64),(R u1 Z91 1)⟩,⟨(R u84 Z1035 84),Z4574,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1840,Z5772,Z1840,Z1840⟩,⟨(R u49 Z2526 49),Z6742,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3596,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1229 87),Z4931,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z1984,Z5972,Z1984,Z1984⟩,⟨(R u113 Z2719 113),(R Z6981 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3813,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1410,Z5250,Z1410,Z1410⟩,⟨Z2102,(R Z6256 u16 16),Z2102,Z2102⟩,⟨Z2859,(R Z7336 u16 16),Z2859,Z2859⟩⟩,⟨⟨Z767,Z4208,Z767,Z767⟩,⟨Z1636,(R (R Z5485 u22 22) u124 124),Z1636,Z1636⟩,⟨(R u45 Z2306 45),Z6472,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3015 43),(R Z7604 u64 64),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3420,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1128,(R Z4612 u124 124),Z1128,Z1128⟩,⟨Z1874,Z5796,Z1874,Z1874⟩,⟨Z2574,Z6800,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z376 8),Z3641,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R u90 Z1335 90),(R Z4997 u112 112),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2015,Z6036,Z2015,Z2015⟩,⟨(R Z2760 u22 22),(R (R Z7067 u16 16) u64 64),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z602,Z3848,Z602,Z602⟩,⟨Z1445,Z5278,Z1445,Z1445⟩,⟨Z2196,Z6326,Z2196,Z2196⟩,⟨Z2879,(R Z7362 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4244 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1672,Z5663,Z1672,Z1672⟩,⟨(R u109 Z2328 109),(R Z6568 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3158,Z7673,Z3158,Z3158⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40905 ok40905)
