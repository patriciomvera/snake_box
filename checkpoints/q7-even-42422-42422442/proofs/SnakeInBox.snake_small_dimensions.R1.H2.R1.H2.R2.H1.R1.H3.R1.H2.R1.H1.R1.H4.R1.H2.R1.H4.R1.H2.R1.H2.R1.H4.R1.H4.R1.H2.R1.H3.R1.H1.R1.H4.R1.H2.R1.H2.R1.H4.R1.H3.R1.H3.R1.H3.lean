import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s33217 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080971124227833896) (lf 57349) (lf 57349)) (node (lf 4362477609) (lf 7600923351756606799930) (lf 4362477609) (lf 4362477609)) (node (lf 132505178595529) (lf 8707691946493453205524) (lf 132505178595529) (lf 132505178595529)) (node (lf 16846315699) (lf 1099005865044639848) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 1080969474624847936) (lf 3422724115) (lf 3422724115)) (node (lf 4362543145) (lf 1099000914557960212) (lf 4362543145) (lf 4362543145)) (node (lf 1007643) (lf 882806692772347960) (lf 1007643) (lf 1007643)) (lf 14093884496544902398014)) (node (node (lf 8191210140627843072142) (lf 7084387480700872769566) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 7010402333927667777544) (lf 17114325151) (lf 17114325151)) (node (lf 15906709733) (lf 1098981674178215972) (lf 15906709733) (lf 15906709733)) (lf 3375413)) (node (node (lf 128104447402149) (lf 9371954888128416448552) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874249) (lf 936836692953399310) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429734148749317144620) (lf 9002947953457562779696) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3244399))) (node (node (node (lf 1105927) (lf 123158389325868) (lf 1105927) (lf 1105927)) (node (lf 133603213598867) (lf 9371900854828492554298) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704470204565) (lf 828752502127525924) (lf 134704470204565) (lf 134704470204565)) (lf 2023667)) (node (node (lf 12282159251) (lf 1080977167783411747) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648939) (lf 116012436684880) (lf 103916399648939) (lf 103916399648939)) (node (lf 1040479) (lf 1098986071956291652) (lf 1040479) (lf 1040479)) (lf 17249067201)) (node (node (lf 3020234789) (lf 7822347315643144585246) (lf 3020234789) (lf 3020234789)) (node (lf 141300197744825) (lf 140748226887688) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040927463) (lf 936852087726800934) (lf 16040927463) (lf 16040927463)) (lf 3547567)) (node (node (lf 128105521160329) (lf 1144016568389681196) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262138234951729288) (lf 8781587005880947834894) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175194319) (lf 1153022671622438962) (lf 16175194319) (lf 16175194319)) (lf 3416479))) (node (node (node (lf 4899020807) (lf 1008906383028650038) (lf 4899020807) (lf 4899020807)) (node (lf 1387139474911428628) (lf 9371954901322555981888) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 1777863) (lf 1062940782262845478) (lf 1777863) (lf 1777863)) (lf 17248985305)) (node (node (lf 2080595979) (lf 1080987066810892384) (lf 2080595979) (lf 2080595979)) (node (lf 12953559227) (lf 116011094556710) (lf 12953559227) (lf 12953559227)) (node (lf 1153045214564909264) (lf 1153012775078117412) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3375377)) (node (node (lf 11342766215) (lf 1144006672784916520) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933595545760) (lf 1153018270757289992) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282160193960348811304) (lf 882808892466692138) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3424597)) (node (node (lf 59926672416805) (lf 1008922871206674476) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 6272631656766815633428) (lf 1695823) (lf 1695823)) (node (lf 62129722499121) (lf 1044938479991849016) (lf 62129722499121) (lf 62129722499121)) (lf 89620801224734))) (node (node (node (lf 5301723147) (lf 1008913531397734458) (lf 5301723147) (lf 5301723147)) (node (lf 101717107957927) (lf 9371954912317672259668) (lf 101717107957927) (lf 101717107957927)) (node (lf 729173) (lf 1044931881311469616) (lf 729173) (lf 729173)) (lf 1007731)) (node (node (lf 1548449) (lf 9371702681051725103134) (lf 1548449) (lf 1548449)) (node (lf 140200686117051) (lf 116011631607876) (lf 140200686117051) (lf 140200686117051)) (node (lf 1990891) (lf 8707664933691781955620) (lf 1990891) (lf 1990891)) (lf 3522847)) (node (node (lf 31338833174537) (lf 7600923341861002149928) (lf 31338833174537) (lf 31338833174537)) (node (lf 15369674949) (lf 9002866866674037407752) (lf 15369674949) (lf 15369674949)) (node (lf 7449976939) (lf 1153022671488221232) (lf 7449976939) (lf 7449976939)) (lf 3539297)) (node (node (lf 16040583339) (lf 8855301946572114755638) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092016033906830) (lf 6567833605142233874452) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419347121) (lf 1044939579771912254) (lf 141303419347121) (lf 141303419347121)) (lf 1080971123556745246)))) (node (node (node (node (lf 1204359) (lf 102265520603180) (lf 1204359) (lf 1204359)) (node (lf 11216124835161333661736) (lf 9371810782835944980538) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16175079633) (lf 882808890990297108) (lf 16175079633) (lf 16175079633)) (node (lf 958579) (lf 140753327587436) (lf 958579) (lf 958579))) (node (node (lf 12013756563) (lf 1144021520621748288) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719529) (lf 116009886548010) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728715) (lf 140749837697080) (lf 1728715) (lf 1728715)) (lf 141304358985975)) (node (node (lf 15101075617) (lf 8855274911780210950174) (lf 15101075617) (lf 15101075617)) (node (lf 1441187619047669808) (lf 7674512142180183867400) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443613413) (lf 1153055656032239652) (lf 16443613413) (lf 16443613413)) (lf 3359031)) (node (node (lf 101716168335497) (lf 900819985864507436) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485861384) (lf 846767998940528654) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1957999) (lf 1153049059767681072) (lf 1957999) (lf 1957999)) (lf 3408241))) (node (node (node (lf 4765048839) (lf 837769597188259894) (lf 4765048839) (lf 4765048839)) (node (lf 1089973376418857106) (lf 7600959383852160712768) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098995421161226388) (lf 936838893184614436) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17114783987)) (node (node (lf 819742003734659206) (lf 1144027565989544014) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911276699) (lf 130856044986478) (lf 105015911276699) (lf 105015911276699)) (node (lf 2089183) (lf 140751448309840) (lf 2089183) (lf 2089183)) (lf 17248821441)) (node (node (lf 11275640994) (lf 8855392005370522796062) (lf 11275640994) (lf 11275640994)) (node (lf 106115557171377) (lf 1153011673687425032) (lf 106115557171377) (lf 106115557171377)) (node (lf 16577847527) (lf 1098981674312433702) (lf 16577847527) (lf 16577847527)) (lf 3293509)) (node (node (lf 8560118005452542083208) (lf 1008911876090232876) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5302214667) (lf 765699907515662356) (lf 5302214667) (lf 5302214667)) (node (lf 16040911055) (lf 1044938479589195826) (lf 16040911055) (lf 16040911055)) (lf 3539325))) (node (node (node (lf 4899282953) (lf 1080971125167358006) (lf 4899282953) (lf 4899282953)) (node (lf 34638441930803) (lf 9371873840927309676616) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023635) (lf 828755800662409258) (lf 2023635) (lf 2023635)) (lf 17248887001)) (node (node (lf 1532059) (lf 1144037463741677664) (lf 1532059) (lf 1532059)) (node (lf 35738356244511) (lf 1004403883784994864) (lf 35738356244511) (lf 35738356244511)) (node (lf 843877) (lf 9002776810074652622884) (lf 843877) (lf 843877)) (lf 3490065)) (node (node (lf 15503646887) (lf 7822239234749645635624) (lf 15503646887) (lf 15503646887)) (node (lf 565315) (lf 846777894142672904) (lf 565315) (lf 565315)) (node (lf 132506789404841) (lf 1071960076816597034) (lf 132506789404841) (lf 132506789404841)) (lf 3408215)) (node (node (lf 11879669903) (lf 1144037459110920236) (lf 11879669903) (lf 11879669903)) (node (lf 100948774286038799349235726) (lf 846766899831537684) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577312604388730732592) (lf 140750106329144) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 837759151492251678))) (node (node (node (lf 13892837519) (lf 1080971125435793466) (lf 13892837519) (lf 13892837519)) (node (lf 7010591510958326464662) (lf 116011094310920) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272277) (lf 140749300826160) (lf 15101272277) (lf 15101272277)) (lf 17114816747)) (node (node (lf 10551960965571011592206) (lf 900806791724892190) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575583) (lf 127557510332520) (lf 12953575583) (lf 12953575583)) (node (lf 1990819) (lf 7010591500505180471332) (lf 1990819) (lf 1990819)) (lf 3309861)) (node (node (lf 26940786647049) (lf 9371810772940340330536) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893181639) (lf 8707800026287440527368) (lf 13893181639) (lf 13893181639)) (node (lf 16846266603) (lf 1044938479454978096) (lf 16846266603) (lf 16846266603)) (lf 3178857)) (node (node (lf 855780697633505422) (lf 8855337975369133785142) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 5436465225) (lf 9002803822876323872788) (lf 5436465225) (lf 5436465225)) (node (lf 132506789224625) (lf 936856487249707076) (lf 132506789224625) (lf 132506789224625)) (lf 107213658357800)))) (node (node (node (node (lf 1597587) (lf 105557613084716) (lf 1597587) (lf 1597587)) (node (lf 132504104607913) (lf 8855337977568157040698) (lf 132504104607913) (lf 132504104607913)) (node (lf 1745107) (lf 1098981673104474132) (lf 1745107) (lf 1745107)) (node (lf 16443662549) (lf 8707908152260916215888) (lf 16443662549) (lf 16443662549))) (node (node (lf 696341) (lf 1008916280780783688) (lf 696341) (lf 696341)) (node (lf 105565532897448) (lf 116010423418930) (lf 105565532897448) (lf 105565532897448)) (node (lf 1663131) (lf 127555966599272) (lf 1663131) (lf 1663131)) (lf 140204578824383)) (node (node (lf 319523) (lf 8265006123018195828766) (lf 319523) (lf 319523)) (node (lf 1441187619047669808) (lf 801728703729385480) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443547813) (lf 8560081975002093977638) (lf 16443547813) (lf 16443547813)) (lf 3506491)) (node (node (lf 97318121808009) (lf 1080963973643681836) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455598217) (lf 846777894545326094) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503521126143666995278) (lf 1153052358302613552) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3539313))) (node (node (node (lf 13355786375) (lf 900819985864507427) (lf 13355786375) (lf 13355786375)) (node (lf 7852204083) (lf 9371846814931498893376) (lf 7852204083) (lf 7852204083)) (node (lf 974931) (lf 1098968479770247204) (lf 974931) (lf 974931)) (lf 16577781943)) (node (node (lf 1261038683465875464) (lf 1008922871206674499) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 102816351084699) (lf 950357388916310052) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738600517712) (lf 1071986464424575084) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195139)) (node (node (lf 15302172834) (lf 819747494782402600) (lf 15302172834) (lf 15302172834)) (node (lf 141300197728433) (lf 846770197561163784) (lf 141300197728433) (lf 141300197728433)) (node (lf 15503777959) (lf 846773498377797674) (lf 15503777959) (lf 15503777959)) (lf 3457353)) (node (node (lf 10994736881380184383522) (lf 954873077803057196) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1712331) (lf 103364831641620) (lf 1712331) (lf 1712331)) (node (lf 62129856946281) (lf 1153025970157371442) (lf 62129856946281) (lf 62129856946281)) (lf 3441023))) (node (node (node (lf 109962438189190) (lf 878307492936286266) (lf 109962438189190) (lf 109962438189190)) (node (lf 65424767508519) (lf 9371954905720602493000) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826967) (lf 1062942981286101034) (lf 1826967) (lf 1826967)) (lf 1153056760913527000)) (node (node (lf 10805797013) (lf 6715371534432717832222) (lf 10805797013) (lf 10805797013)) (node (lf 69823350956063) (lf 950373882396278832) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925349) (lf 846773497975144484) (lf 1925349) (lf 1925349)) (lf 3424537)) (node (node (lf 1384489) (lf 7084387486198430908456) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 882808890184990728) (lf 1613893) (lf 1613893)) (node (lf 132506789388489) (lf 1153051258388316202) (lf 132506789388489) (lf 132506789388489)) (lf 3440987)) (node (node (lf 16040468647) (lf 7600896327959819272246) (lf 16040468647) (lf 16040468647)) (node (lf 131405666967695) (lf 9002749779680795328532) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419363561) (lf 8707800052675719594040) (lf 141303419363561) (lf 141303419363561)) (lf 900809546275553310))) (node (node (node (lf 5436219407) (lf 900827140743299136) (lf 5436219407) (lf 5436219407)) (node (lf 9076653869361651826838) (lf 122608164126734) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843417) (lf 882803394237464626) (lf 1843417) (lf 1843417)) (lf 1144052310303654074)) (node (node (lf 86441664369572064459407374) (lf 1080950779504066590) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015911309471) (lf 134154580099188) (lf 105015911309471) (lf 105015911309471)) (node (lf 7852597349) (lf 9002839860469435924516) (lf 7852597349) (lf 7852597349)) (lf 3227943)) (node (node (lf 57727112224777) (lf 9371846801737359360040) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165191) (lf 1153055654153191432) (lf 13893165191) (lf 13893165191)) (node (lf 16040943819) (lf 140750106263600) (lf 16040943819) (lf 16040943819)) (lf 3342697)) (node (node (lf 1071961176731336846) (lf 9371873831031705026614) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62128917192777) (lf 7010564470111323176980) (lf 62128917192777) (lf 62128917192777)) (node (lf 9445818464107209818288) (lf 1098986073835339844) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 837761894164414504)))) (node (node (node (node (lf 4630585349) (lf 113262784528428) (lf 4630585349) (lf 4630585349)) (node (lf 7718002739) (lf 8855364999165921312826) (lf 7718002739) (lf 7718002739)) (node (lf 1744981) (lf 747687708834709540) (lf 1744981) (lf 1744981)) (node (lf 8523800691) (lf 1153052360450097232) (lf 8523800691) (lf 8523800691))) (node (node (lf 253975) (lf 1144024267454660680) (lf 253975) (lf 253975)) (node (lf 11585104751532957909034) (lf 14161510560) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 794717) (lf 17181409440) (lf 794717) (lf 794717)) (lf 9445881518900173848766)) (node (node (lf 1368227) (lf 7822320294045380313118) (lf 1368227) (lf 1368227)) (node (lf 106115691421857) (lf 1044923083607834632) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047274535) (lf 8560118003799113007142) (lf 7047274535) (lf 7047274535)) (lf 3440961)) (node (node (lf 128104447385737) (lf 927843783054671916) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906121) (lf 1062952875682791438) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507192058063) (lf 7231952437086679138354) (lf 132507192058063) (lf 132507192058063)) (lf 3187075))) (node (node (node (lf 13356032135) (lf 927841589735833654) (lf 13356032135) (lf 13356032135)) (node (lf 3825508373) (lf 9371873836529263165504) (lf 3825508373) (lf 3825508373)) (node (lf 974871) (lf 801732003874881574) (lf 974871) (lf 974871)) (lf 17249001705)) (node (node (lf 1261056277933637640) (lf 1080980471888609364) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 9224227824150620029082) (lf 122608164306980) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345441489) (lf 6494001601647080685604) (lf 141302345441489) (lf 141302345441489)) (lf 3293443)) (node (node (lf 10847144904496058220550) (lf 927833887449907240) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 141300197695649) (lf 7231916385199915925512) (lf 141300197695649) (lf 141300197695649)) (node (lf 13282160193960349040712) (lf 846777896424374314) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3457359)) (node (node (lf 128655344099490) (lf 954876376337989676) (lf 128655344099490) (lf 128655344099490)) (node (lf 1712325) (lf 1062937482922655764) (lf 1712325) (lf 1712325)) (node (lf 62129856913457) (lf 1153055656971763762) (lf 62129856913457) (lf 62129856913457)) (lf 107212987195422))) (node (node (node (lf 2885804043) (lf 954870335869190202) (lf 2885804043) (lf 2885804043)) (node (lf 93694038668630720082395158) (lf 8855446074954330406990) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002143725928598) (lf 103365905481776) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1153056760108089528)) (node (node (lf 12684845205) (lf 7600815249972386922526) (lf 12684845205) (lf 12684845205)) (node (lf 69823216672799) (lf 140751649767472) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925351) (lf 6789203550022498926628) (lf 1925351) (lf 1925351)) (lf 3408159)) (node (node (lf 57727112241189) (lf 8264979106917989695528) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940565910645915652) (lf 1071960074534895624) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145129) (lf 846777896827027504) (lf 16175145129) (lf 16175145129)) (lf 3440993)) (node (node (lf 12819194023) (lf 9371783759039157452854) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125297862) (lf 6789167512429386874900) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419363505) (lf 1153051259327840312) (lf 141303419363505) (lf 141303419363505)) (lf 954870333990141982))) (node (node (node (lf 149538950479886) (lf 954870336271843392) (lf 149538950479886) (lf 149538950479886)) (node (lf 3825655849) (lf 950349691261059092) (lf 3825655849) (lf 3825655849)) (node (lf 761883) (lf 1098976176351641650) (lf 761883) (lf 761883)) (lf 208915397443676)) (node (node (lf 105014031999119) (lf 7379517371482252951582) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551866527) (lf 17181696188) (lf 140200551866527) (lf 140200551866527)) (node (lf 7315693637) (lf 936852087592583204) (lf 7315693637) (lf 7315693637)) (lf 3244331)) (node (node (lf 57728185999369) (lf 8265096200508301541416) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453701) (lf 765699907113009166) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234301610) (lf 8560172052492199690288) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309933)) (node (node (lf 3288703017) (lf 8855446061760190873654) (lf 3288703017) (lf 3288703017)) (node (lf 14027448521) (lf 1153019371074240532) (lf 14027448521) (lf 14027448521)) (node (lf 7852679219) (lf 1071971073140834384) (lf 7852679219) (lf 7852679219)) (lf 900827139132686376))))) (node (node (node (node (node (lf 90117) (lf 1144021519011135528) (lf 90117) (lf 90117)) (node (lf 62126769446953) (lf 7822284280641524072506) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353743) (lf 9002839851673342902292) (lf 132506252353743) (lf 132506252353743)) (node (lf 9224480056519836713138) (lf 140753059151976) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 1080969471201927232) (lf 10134659219) (lf 10134659219)) (node (lf 532537) (lf 140752454844436) (lf 532537) (lf 532537)) (node (lf 104576584825608356753915930) (lf 1044936279357980728) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14093884496544365527102)) (node (node (lf 8191210140077751713934) (lf 7379535385880762466334) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9371810785588751548574) (lf 1152999579059339272) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16443580645) (lf 140750106165284) (lf 16443580645) (lf 16443580645)) (lf 3391797)) (node (node (lf 101716705222823) (lf 9372026945722454507560) (lf 101716705222823) (lf 101716705222823)) (node (lf 99135754527527676485877828) (lf 1062937482520002574) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175177963) (lf 1153035865627951152) (lf 16175177963) (lf 16175177963)) (lf 3309935))) (node (node (node (lf 1006706695) (lf 131954482479148) (lf 1006706695) (lf 1006706695)) (node (lf 837769598262853778) (lf 8855446063959214129210) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098997070630109380) (lf 103365100175396) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2089207)) (node (node (lf 10671546503) (lf 1080977171206242382) (lf 10671546503) (lf 10671546503)) (node (lf 138001394393267) (lf 127557510103144) (lf 138001394393267) (lf 138001394393267)) (node (lf 778271) (lf 1062963872007028816) (lf 778271) (lf 778271)) (lf 141304358904001)) (node (node (lf 24741763391493) (lf 8265069173412979130398) (lf 24741763391493) (lf 24741763391493)) (node (lf 106115691323553) (lf 6493992579054663139336) (lf 106115691323553) (lf 106115691323553)) (node (lf 16577798375) (lf 1044938478783889446) (lf 16577798375) (lf 16577798375)) (lf 3178821)) (node (node (lf 6789194545579406164104) (lf 900825483422728236) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769480) (lf 1153052356020912142) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 17114718443) (lf 855787295239290930) (lf 17114718443) (lf 17114718443)) (lf 3441021))) (node (node (node (lf 73733) (lf 1008906378532118582) (lf 73733) (lf 73733)) (node (lf 1387172460663029780) (lf 9372026958916594040896) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 2023641) (lf 1098969579281874982) (lf 2023641) (lf 2023641)) (lf 17248985273)) (node (node (lf 3959676955) (lf 1080987063388209219) (lf 3959676955) (lf 3959676955)) (node (lf 12886450362) (lf 116011094589482) (lf 12886450362) (lf 12886450362)) (node (lf 1013431976446263456) (lf 6567806592340562624548) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3408145)) (node (node (lf 15503532199) (lf 6863008542915004121128) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595480224) (lf 846774595607740424) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13282160193960214593576) (lf 936852087995236394) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3490133)) (node (node (lf 1351139265060642858) (lf 1080980466318344236) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 61028331806735) (lf 6493992585651732906004) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129454063665) (lf 1062952878501363768) (lf 62129454063665) (lf 62129454063665)) (lf 107212987269150))) (node (node (node (lf 5301854223) (lf 1080966172666970147) (lf 5301854223) (lf 5301854223)) (node (lf 101717107957911) (lf 9372026969911710318676) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288969) (lf 1062946279820984368) (lf 6510288969) (lf 6510288969)) (lf 1007675)) (node (node (lf 1548437) (lf 819741997224263710) (lf 1548437) (lf 1548437)) (node (lf 12953575607) (lf 114361826435152) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 9002812838871671652388) (lf 1925315) (lf 1925315)) (lf 3178789)) (node (node (lf 57728185999399) (lf 7822284270745919422504) (lf 57728185999399) (lf 57728185999399)) (node (lf 1026937276696404162) (lf 1153025967338799112) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315742763) (lf 855787295105073200) (lf 7315742763) (lf 7315742763)) (lf 3195235)) (node (node (lf 16040419471) (lf 9371810780636921724982) (lf 16040419471) (lf 16040419471)) (node (lf 1712209) (lf 6789194534027151147028) (lf 1712209) (lf 1712209)) (node (lf 132507057660081) (lf 1062953978281427006) (lf 132507057660081) (lf 132507057660081)) (lf 1144003926154002462)))) (node (node (node (node (lf 1335431) (lf 107214866432044) (lf 1335431) (lf 1335431)) (node (lf 12953460905) (lf 7600959380553625829434) (lf 12953460905) (lf 12953460905)) (node (lf 132506252353737) (lf 936852086518841364) (lf 132506252353737) (lf 132506252353737)) (node (lf 7852679253) (lf 140753461805166) (lf 7852679253) (lf 7852679253))) (node (node (lf 7748434236364146507923) (lf 927851485340483656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 122606956314666) (lf 12953526455) (lf 12953526455)) (node (lf 2056403) (lf 104466222415934) (lf 2056403) (lf 2056403)) (lf 141304358985967)) (node (node (lf 123158188531870) (lf 9371783745845017919518) (lf 123158188531870) (lf 123158188531870)) (node (lf 1441187619047669808) (lf 738678308946083848) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676933) (lf 846770199574429734) (lf 15906676933) (lf 15906676933)) (lf 3424567)) (node (node (lf 128105521160359) (lf 927841584031383596) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035271) (lf 846770197963816974) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826572574799) (lf 8781713125362212110384) (lf 69826572574799) (lf 69826572574799)) (lf 3457393))) (node (node (node (lf 9597689991) (lf 878304194132918326) (lf 9597689991) (lf 9597689991)) (node (lf 8929061901273685835922) (lf 7822320312737077985344) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729159) (lf 1044925284241702948) (lf 729159) (lf 729159)) (lf 16577880247)) (node (node (lf 3825393673) (lf 1144027568137027662) (lf 3825393673) (lf 3825393673)) (node (lf 138001528610995) (lf 17181597856) (lf 138001528610995) (lf 138001528610995)) (node (lf 1826975) (lf 1062977066146562152) (lf 1826975) (lf 1826975)) (lf 1157564758318907584)) (node (node (lf 125355601207458) (lf 8855446048566051340318) (lf 125355601207458) (lf 125355601207458)) (node (lf 106115557171361) (lf 846767998537875464) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911047) (lf 140750106181670) (lf 16040911047) (lf 16040911047)) (lf 3342661)) (node (node (lf 8560118009301034123400) (lf 1080969471201902636) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1695947) (lf 792721505279934484) (lf 1695947) (lf 1695947)) (node (lf 17114718415) (lf 1062952878098710578) (lf 17114718415) (lf 17114718415)) (lf 3359103))) (node (node (node (lf 110512261111943) (lf 1144014371850010678) (lf 110512261111943) (lf 110512261111943)) (node (lf 31339772796967) (lf 8265096218100487585864) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728663) (lf 103365502828586) (lf 1728663) (lf 1728663)) (lf 17248886969)) (node (node (lf 10671579283) (lf 1144046257687216240) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956091) (lf 116011094638640) (lf 69823350956091) (lf 69823350956091)) (node (lf 876647) (lf 1153014974101405732) (lf 876647) (lf 876647)) (lf 3522833)) (node (node (lf 15503515783) (lf 8264961092519480180776) (lf 15503515783) (lf 15503515783)) (node (lf 1614019) (lf 7674674271766769500168) (lf 1614019) (lf 1614019)) (node (lf 15638257865) (lf 1098981674580869162) (lf 15638257865) (lf 15638257865)) (lf 3424599)) (node (node (lf 16040468651) (lf 1144046255204073516) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644900102929465358) (lf 7010501419716539875348) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192107241) (lf 1153025970560024632) (lf 132507192107241) (lf 132507192107241)) (lf 878304192522305566))) (node (node (node (lf 113260302033030) (lf 1144016570873266234) (lf 113260302033030) (lf 113260302033030)) (node (lf 9076653869361651925158) (lf 122608164077576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368585) (lf 828760198708920370) (lf 14564368585) (lf 14564368585)) (lf 17114816699)) (node (node (lf 10551960982613777399830) (lf 927828389891768350) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114341567) (lf 127558315638888) (lf 17114341567) (lf 17114341567)) (node (lf 8929278100447367282850) (lf 7674674287159932289060) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326245)) (node (node (lf 57727649128485) (lf 7600959370658021179432) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503794375) (lf 8781587002582412951560) (lf 15503794375) (lf 15503794375)) (node (lf 15906726091) (lf 1062952877964492848) (lf 15906726091) (lf 15906726091)) (lf 3211625)) (node (node (lf 1071961176731369638) (lf 9371846809433940754486) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62128917192783) (lf 1153018271562596372) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419117745) (lf 1044942878306795588) (lf 141303419117745) (lf 141303419117745)) (lf 819747502097350696)))) (node (node (node (node (lf 106663500726406) (lf 107215269134380) (lf 106663500726406) (lf 106663500726406)) (node (lf 131954281685160) (lf 9371846811632964010042) (lf 131954281685160) (lf 131954281685160)) (node (lf 1728707) (lf 140750106034196) (lf 1728707) (lf 1728707)) (node (lf 16443547861) (lf 8781695128555888640080) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295408787) (lf 1080973869248479267) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 122607493185586) (lf 1531963) (lf 1531963)) (node (lf 2056347) (lf 129754989854828) (lf 2056347) (lf 2056347)) (lf 9445881521099734106334)) (node (node (lf 352291) (lf 8855301933377975222302) (lf 352291) (lf 352291)) (node (lf 175926222979120) (lf 828750301493657608) (lf 175926222979120) (lf 175926222979120)) (node (lf 15369543845) (lf 1153018272770555942) (lf 15369543845) (lf 15369543845)) (lf 3350935)) (node (node (lf 128104984289445) (lf 1144014369366392876) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595131529) (lf 882808890587643918) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203907735787) (lf 1153055656837546032) (lf 140203907735787) (lf 140203907735787)) (lf 3391859))) (node (node (node (lf 10134610055) (lf 900819991971561526) (lf 10134610055) (lf 10134610055)) (node (lf 3422855189) (lf 7822347334334842257472) (lf 3422855189) (lf 3422855189)) (node (lf 778263) (lf 140748495519780) (lf 778263) (lf 778263)) (lf 17249001717)) (node (node (lf 1261056275651919880) (lf 1008922877850550356) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 138001260109995) (lf 1004400584444756004) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585320401457348696) (lf 1099008062188847212) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3219847)) (node (node (lf 1368103) (lf 837761893560320040) (lf 1368103) (lf 1368103)) (node (lf 141300197728417) (lf 7674611221371986198536) (lf 141300197728417) (lf 141300197728417)) (node (lf 9076870068535266164902) (lf 9002803834970951778346) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359055)) (node (node (lf 10994736873683535806474) (lf 1008916274136809516) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15906463941) (lf 882793497827508244) (lf 15906463941) (lf 15906463941)) (node (lf 62129856946257) (lf 1153035865762168882) (lf 62129856946257) (lf 62129856946257)) (lf 3473791))) (node (node (node (lf 109962438189190) (lf 900827140340645946) (lf 109962438189190) (lf 109962438189190)) (node (lf 34638307680295) (lf 9372026963314640552008) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023623) (lf 1098971778305130538) (lf 2023623) (lf 2023623)) (lf 1153056760913526968)) (node (node (lf 1319067) (lf 6862945487022662680606) (lf 1319067) (lf 1319067)) (node (lf 34638576148511) (lf 1044951123838697520) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990885) (lf 8560081973902582349860) (lf 1990885) (lf 1990885)) (lf 3473689)) (node (node (lf 26940786663461) (lf 7379535391378320605224) (lf 26940786663461) (lf 26940786663461)) (node (lf 11953940565910847266882) (lf 936852085713534984) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15638241481) (lf 846774598292095024) (lf 15638241481) (lf 15638241481)) (lf 3318163)) (node (node (lf 12819243151) (lf 7822257256844736544822) (lf 12819243151) (lf 12819243151)) (node (lf 113813078204559) (lf 1153011674492731412) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192074449) (lf 1153035866164822072) (lf 132507192074449) (lf 132507192074449)) (lf 900827138461597726))) (node (node (node (lf 5436219401) (lf 927847087293972544) (lf 5436219401) (lf 5436219401)) (node (lf 9076653868811560468630) (lf 950373880114577422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777865) (lf 936846589766008882) (lf 1777865) (lf 1777865)) (lf 1711434936395595868)) (node (node (lf 88521357582479) (lf 1144001175226777630) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200551866551) (lf 17181409363) (lf 140200551866551) (lf 140200551866551)) (node (lf 7047258181) (lf 1153022670682914852) (lf 7047258181) (lf 7047258181)) (lf 3326247)) (node (node (lf 31339370061833) (lf 8265069178910537269288) (lf 31339370061833) (lf 31339370061833)) (node (lf 15503777927) (lf 720657313769357326) (lf 15503777927) (lf 15503777927)) (node (lf 16040943787) (lf 7674701315354766327856) (lf 16040943787) (lf 16040943787)) (lf 3178861)) (node (node (lf 1071961176328683662) (lf 8265096208204882935862) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 6510223433) (lf 7674647256766074994708) (lf 6510223433) (lf 6510223433)) (node (lf 9445818464106941382832) (lf 140750643232836) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 878304193193394216)))) (node (node (node (node (lf 2483200005) (lf 116559171977260) (lf 2483200005) (lf 2483200005)) (node (lf 102816619585683) (lf 9371873833230728282170) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 765702107344224292) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800679) (lf 8781713156148537688168) (lf 8523800679) (lf 8523800679))) (node (node (lf 450583) (lf 1144024269602144328) (lf 450583) (lf 450583)) (node (lf 11585104751532957909018) (lf 14966816928) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761941) (lf 140750240350270) (lf 761941) (lf 761941)) (lf 9408965512754617893054)) (node (node (lf 1400995) (lf 8265042151815214858270) (lf 1400995) (lf 1400995)) (node (lf 141300197744829) (lf 1062937482117349384) (lf 141300197744829) (lf 141300197744829)) (node (lf 7449927719) (lf 1153022670817132582) (lf 7449927719) (lf 7449927719)) (lf 3473729)) (node (node (lf 101716705222793) (lf 954865381221548076) (lf 101716705222793) (lf 101716705222793)) (node (lf 8560262142083443769540) (lf 1071960074937548814) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175194343) (lf 7674674294856513683506) (lf 16175194343) (lf 16175194343)) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 927848737836482614) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7852204069) (lf 8855392024062220468288) (lf 7852204069) (lf 7852204069)) (node (lf 103367511432038938879508502) (lf 828753601639153702) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17249001657)) (node (node (lf 1261056277933621256) (lf 1144030864524427348) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 9224227824150619963546) (lf 1098994318561935396) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709622460577) (lf 6789149506826970382372) (lf 123709622460577) (lf 123709622460577)) (lf 3326211)) (node (node (lf 88859811120682653817520134) (lf 954855485616783400) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197630113) (lf 7674638242969750470664) (lf 141300197630113) (lf 141300197630113)) (node (lf 13282160193960349040680) (lf 8707691958588081111082) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3539279)) (node (node (lf 26941055131685) (lf 1008919572671741996) (lf 26941055131685) (lf 26941055131685)) (node (lf 1941713) (lf 1071944682177413140) (lf 1941713) (lf 1941713)) (node (lf 62129856716849) (lf 855787295641944120) (lf 62129856716849) (lf 62129856716849)) (lf 123156241842243))) (node (node (node (lf 2885902347) (lf 1008908577555300387) (lf 2885902347) (lf 2885902347)) (node (lf 93696104730989123407855654) (lf 9371954909019137376334) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 855780696961564720) (lf 1777753) (lf 1777753)) (lf 1153055660596461752)) (node (node (lf 1548443) (lf 7822176178857304195102) (lf 1548443) (lf 1548443)) (node (lf 106115691405495) (lf 140752455073840) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990887) (lf 846774597486788644) (lf 1990887) (lf 1990887)) (lf 3440927)) (node (node (lf 31339370061863) (lf 8855274917277769089064) (lf 31339370061863) (lf 31339370061863)) (node (lf 14295834821) (lf 1098981672299167752) (lf 14295834821) (lf 14295834821)) (node (lf 132506789159081) (lf 7674674293757002055728) (lf 132506789159081) (lf 132506789159081)) (lf 3473761)) (node (node (lf 11476983951) (lf 7379562420672666271798) (lf 11476983951) (lf 11476983951)) (node (lf 8191291231262545068174) (lf 846770198366470164) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419347177) (lf 1153055657374416952) (lf 141303419347177) (lf 141303419347177)) (lf 1008895937332641822))) (node (node (node (lf 1225023082331226120) (lf 1008911880586788928) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 466999) (lf 1004392886789505044) (lf 466999) (lf 466999)) (node (lf 680011) (lf 140749435043890) (lf 680011) (lf 680011)) (lf 208914994790492)) (node (node (lf 8191075032088930599054) (lf 7600878300367170224158) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819292319) (lf 1062965524495695952) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 1044938478649671716) (lf 7315693605) (lf 7315693605)) (lf 3326251)) (node (node (lf 97318121824421) (lf 8855392010868080934952) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874309) (lf 792721504877281294) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 8560226095687728234544) (lf 1941613) (lf 1941613)) (lf 3342701)) (node (node (lf 4362477613) (lf 9371954895824997842998) (lf 4362477613) (lf 4362477613)) (node (lf 15101206735) (lf 846777894947979284) (lf 15101206735) (lf 15101206735)) (node (lf 111830139851395719213236274) (lf 140751448539216) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 954870334661230632))))) (node (node (node (node (node (lf 90119) (lf 100066497314860) (lf 90119) (lf 90119)) (node (lf 7583703081) (lf 8265006138411358617658) (lf 7583703081) (lf 7583703081)) (node (lf 15101206729) (lf 1153022669609173012) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 1071986466303623276) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 1080971125838446656) (lf 12013707411) (lf 12013707411)) (node (lf 466985) (lf 116009483894820) (lf 466985) (lf 466985)) (node (lf 1827019) (lf 1062950677867495480) (lf 1827019) (lf 1827019)) (lf 14093884494345342271550)) (node (node (lf 12953329823) (lf 7822257243650597011486) (lf 12953329823) (lf 12953329823)) (node (lf 1581121) (lf 720657313366704136) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 9003074047650059616292) (lf 15638241477) (lf 15638241477)) (lf 3424565)) (node (node (lf 97318121824393) (lf 837769590141796396) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135164195684672269221896) (lf 1071944681774759950) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175177957) (lf 8707908134668730171440) (lf 16175177957) (lf 16175177957)) (lf 3342703))) (node (node (node (lf 2617319431) (lf 139648916504620) (lf 2617319431) (lf 2617319431)) (node (lf 1089973376620322978) (lf 9371954898024021098554) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 972894631594852500) (lf 855774099891798052) (lf 972894631594852500) (lf 972894631594852500)) (lf 2023655)) (node (node (lf 12282224791) (lf 1080977167783411779) (lf 12282224791) (lf 12282224791)) (node (lf 138001394393259) (lf 129756533358700) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843423) (lf 1071971071261786192) (lf 1843423) (lf 1843423)) (lf 17248952545)) (node (node (lf 6778363941) (lf 8855364983772758523934) (lf 6778363941) (lf 6778363941)) (node (lf 141300197744817) (lf 846766899026231304) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638257863) (lf 1062952877293404198) (lf 15638257863) (lf 15638257863)) (lf 3195205)) (node (node (lf 8560118009301034123428) (lf 927847081589604396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443753096) (lf 738678309751390228) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943823) (lf 882808893003563058) (lf 16040943823) (lf 16040943823)) (lf 3473789))) (node (node (node (lf 335881) (lf 1008913531129298998) (lf 335881) (lf 335881)) (node (lf 1387172460662915092) (lf 8265069196502723313736) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1777815) (lf 140748629737510) (lf 1777815) (lf 1777815)) (lf 16443580601)) (node (node (lf 1302683) (lf 1080987068958376032) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 122608164356138) (lf 1564735) (lf 1564735)) (node (lf 1153045214564909216) (lf 6789167521225479897124) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3440913)) (node (node (lf 100616656707719) (lf 7084369471799921393704) (lf 100616656707719) (lf 100616656707719)) (node (lf 9445602264933327044768) (lf 7674647250169005228040) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16175145191) (lf 1044938479052324906) (lf 16175145191) (lf 16175145191)) (lf 3539285)) (node (node (lf 11879669927) (lf 1144030862041055276) (lf 11879669927) (lf 11879669927)) (node (lf 61028197556295) (lf 6567779561946705330196) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577312605488510795824) (lf 1071960077756121144) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 819744752982736926))) (node (node (node (lf 10671480967) (lf 1080966176089964602) (lf 10671480967) (lf 10671480967)) (node (lf 101717107859607) (lf 9372026976508780085344) (lf 101717107859607) (lf 101717107859607)) (node (lf 794713) (lf 1071953479075741744) (lf 794713) (lf 794713)) (lf 8523833403)) (node (node (lf 103364831690900) (lf 837756396002181150) (lf 103364831690900) (lf 103364831690900)) (node (lf 106115691372703) (lf 116012436914256) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925283) (lf 1153019372147982372) (lf 1925283) (lf 1925283)) (lf 3195173)) (node (node (lf 57727112241161) (lf 8265006128515753967656) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 7674728314962298044424) (lf 1630279) (lf 1630279)) (node (lf 7449960491) (lf 882808892869345328) (lf 7449960491) (lf 7449960491)) (lf 3309923)) (node (node (lf 16040386703) (lf 7600959378354602573878) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412361) (lf 846773496901402644) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419314385) (lf 1098982775300456510) (lf 141303419314385) (lf 141303419314385)) (lf 1144021518340046878)))) (node (node (node (node (lf 1597575) (lf 105557411594275) (lf 1597575) (lf 1597575)) (node (lf 16174686377) (lf 7822320309438543102010) (lf 16174686377) (lf 16174686377)) (node (lf 1080987069898670280) (lf 1044938477575929876) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 958565) (lf 140753864458356) (lf 958565) (lf 958565))) (node (node (lf 1220629) (lf 954873085252239432) (lf 1220629) (lf 1220629)) (node (lf 12416639145) (lf 116010289201200) (lf 12416639145) (lf 12416639145)) (node (lf 1728667) (lf 107764757299268) (lf 1728667) (lf 1728667)) (lf 141304358887615)) (node (node (lf 1335331) (lf 7379562407478526738462) (lf 1335331) (lf 1335331)) (node (lf 175926223028280) (lf 765699906710355976) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906676901) (lf 6789194543922755797030) (lf 15906676901) (lf 15906676901)) (lf 3359035)) (node (node (lf 128104447402121) (lf 954863182198259756) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614601) (lf 846773496498749454) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324303) (lf 9003074054247129382960) (lf 69826438324303) (lf 69826438324303)) (lf 3482023))) (node (node (node (lf 10134560903) (lf 864791194952532022) (lf 10134560903) (lf 10134560903)) (node (lf 3825623077) (lf 8265042170506912530496) (lf 3825623077) (lf 3825623077)) (node (lf 974937) (lf 1062939682751217700) (lf 974937) (lf 974937)) (lf 17114783975)) (node (node (lf 3825377289) (lf 1008922871206674467) (lf 3825377289) (lf 3825377289)) (node (lf 105015911211163) (lf 17181696160) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 1099005863165591656) (lf 1843297) (lf 1843297)) (lf 3162371)) (node (node (lf 125355601207458) (lf 9371954882630858309662) (lf 125355601207458) (lf 125355601207458)) (node (lf 141300197728441) (lf 7674593206973476683784) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911015) (lf 6567833617236861780010) (lf 16040911015) (lf 16040911015)) (lf 3375433)) (node (node (lf 8560118009301034107016) (lf 1144019866924613676) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1925323) (lf 801728704534691860) (lf 1925323) (lf 1925323)) (node (lf 9372026984762366017742) (lf 1098981675117740082) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3383707))) (node (node (node (lf 11275411590) (lf 1144021519950659638) (lf 11275411590) (lf 11275411590)) (node (lf 34638441930791) (lf 9371900862525073948744) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827015) (lf 882798996190953514) (lf 1827015) (lf 1827015)) (lf 17248755897)) (node (node (lf 12550660251) (lf 1144046259834699888) (lf 12550660251) (lf 12550660251)) (node (lf 35738356211743) (lf 122608164405296) (lf 35738356211743) (lf 35738356211743)) (node (lf 106994141370981130044981282) (lf 6567833613938326896676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375385)) (node (node (lf 127005875298439) (lf 8855256902879259574312) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630403) (lf 1153022668803866632) (lf 1630403) (lf 1630403)) (node (lf 15638257833) (lf 140750106214442) (lf 15638257833) (lf 15638257833)) (lf 3359067)) (node (node (lf 12819243175) (lf 7084387493895012302902) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929432590) (lf 7674584206371291693076) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303419363565) (lf 9002893914660080746552) (lf 141303419363565) (lf 141303419363565)) (lf 864780749256523806))) (node (node (node (lf 3288457225) (lf 1144021520219095098) (lf 3288457225) (lf 3288457225)) (node (lf 9076653869361651925142) (lf 122606285078542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777877) (lf 103366039699506) (lf 1777877) (lf 1777877)) (lf 16846315707)) (node (node (lf 10551960982613777399822) (lf 954849988058644510) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200686117023) (lf 129756533588076) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876069) (lf 8560118002699601379364) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 31338833158153) (lf 7822320299542938452008) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512007) (lf 9002947931467330224136) (lf 13490512007) (lf 13490512007)) (node (lf 15906726059) (lf 1071960077219250224) (lf 15906726059) (lf 15906726059)) (lf 3228009)) (node (node (lf 1071953479747289230) (lf 7822347328837284118582) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 6510223439) (lf 6789203541226405904404) (lf 6510223439) (lf 6510223439)) (node (lf 9445818464107210014896) (lf 1062957276816310340) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 837761893560287267)))) (node (node (node (node (lf 1409359877) (lf 113254932512803) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 7822347331036307374138) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 9003074038853966594068) (lf 1990867) (lf 1990867)) (node (lf 134706416615636) (lf 1153049061915164752) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 14228299922) (lf 1080973869248479299) (lf 14228299922) (lf 14228299922)) (node (lf 34638576115755) (lf 101165807853624) (lf 34638576115755) (lf 34638576115755)) (node (lf 1126021966727823514) (lf 130854501482606) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 9445881521099733975230)) (node (node (lf 417827) (lf 9371810767442782191646) (lf 417827) (lf 417827)) (node (lf 106115691421881) (lf 103364831543304) (lf 106115691421881) (lf 106115691421881)) (node (lf 9003074085041038983332) (lf 846774597621006374) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375425)) (node (node (lf 101716168319113) (lf 864793387331960876) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311039013001) (lf 936852086116188174) (lf 119311039013001) (lf 119311039013001)) (node (lf 16175194347) (lf 846777896961245234) (lf 16175194347) (lf 16175194347)) (lf 3252619))) (node (node (node (lf 13355835527) (lf 900819985864613942) (lf 13355835527) (lf 13355835527)) (node (lf 7852154917) (lf 8265069192104676802624) (lf 7852154917) (lf 7852154917)) (node (lf 974919) (lf 765703206855852070) (lf 974919) (lf 974919)) (lf 16577896681)) (node (node (lf 1261056277933637652) (lf 1080980466318344227) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 7010609527555859234970) (lf 1004403882979688484) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1585320401457348688) (lf 140753327358060) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227907)) (node (node (lf 10846928731713944436742) (lf 864783491727196200) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 106115288670369) (lf 6789194527430081380360) (lf 106115288670369) (lf 106115288670369)) (node (lf 1908841) (lf 846774597889441834) (lf 1908841) (lf 1908841)) (lf 3408207)) (node (node (lf 10994736881380117200906) (lf 1080973869248479276) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1663173) (lf 936836693356052500) (lf 1663173) (lf 1663173)) (node (lf 62129856946225) (lf 9003074055346641010738) (lf 62129856946225) (lf 62129856946225)) (lf 3506559))) (node (node (node (lf 109962438189190) (lf 927848738104918074) (lf 109962438189190) (lf 109962438189190)) (node (lf 34638307581975) (lf 8265096221399022469198) (lf 34638307581975) (lf 34638307581975)) (node (lf 1630359) (lf 140748898172970) (lf 1630359) (lf 1630359)) (lf 1153056760913395896)) (node (node (lf 12684894363) (lf 7084306415907579953182) (lf 12684894363) (lf 12684894363)) (node (lf 69823216705591) (lf 1044957720908464176) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876163) (lf 9002803831672416895012) (lf 1876163) (lf 1876163)) (lf 3522841)) (node (node (lf 31338833174565) (lf 7600896320263237877800) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953940559313576148996) (lf 1044938476770623496) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241449) (lf 8707664940288851722288) (lf 15638241449) (lf 15638241449)) (lf 3375457)) (node (node (lf 16040583345) (lf 8264979114614571089974) (lf 16040583345) (lf 16040583345)) (node (lf 131405532717199) (lf 846767999343181844) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192074417) (lf 8707908139066776682552) (lf 132507192074417) (lf 132507192074417)) (lf 927831144039825438))) (node (node (node (lf 149536802717704) (lf 927848738507571264) (lf 149536802717704) (lf 149536802717704)) (node (lf 1515577) (lf 116009215361044) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 1044932980823097394) (lf 761931) (lf 761931)) (lf 208915397509228)) (node (node (lf 105014166282391) (lf 6863008537417445982238) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819325087) (lf 17181597884) (lf 12819325087) (lf 12819325087)) (node (lf 7047258149) (lf 855787294299766820) (lf 7047258149) (lf 7047258149)) (lf 3162411)) (node (node (lf 57728186064937) (lf 8855364989270316662824) (lf 57728186064937) (lf 57728186064937)) (node (lf 8486430125394151096454) (lf 738678309348737038) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250155) (lf 1153025970023153712) (lf 16846250155) (lf 16846250155)) (lf 3195245)) (node (node (lf 1450033) (lf 8855392018564662329398) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 8707664924895688933396) (lf 7583965257) (lf 7583965257)) (node (lf 9445818463007429755056) (lf 1044949475376562256) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 864783498371137576)))) (node (node (node (node (lf 4630683653) (lf 116561319460908) (lf 4630683653) (lf 4630683653)) (node (lf 133603213631667) (lf 8265096210403906191418) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400632900) (lf 792723705108496420) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800631) (lf 1153052362060709992) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691241495) (lf 954876383787122766) (lf 3691241495) (lf 3691241495)) (node (lf 105016045559987) (lf 122608298491966) (lf 105016045559987) (lf 105016045559987)) (node (lf 794719) (lf 1044942876427747396) (lf 794719) (lf 794719)) (lf 17249067249)) (node (node (lf 1466531) (lf 8855337962174994251806) (lf 1466531) (lf 1466531)) (node (lf 106115691389105) (lf 1071944681372106760) (lf 106115691389105) (lf 106115691389105)) (node (lf 7986798631) (lf 855787294433984550) (lf 7986798631) (lf 7986798631)) (lf 3506497)) (node (node (lf 128105521225897) (lf 1008908577555300396) (lf 128105521225897) (lf 128105521225897)) (node (lf 7969930299079227113608) (lf 140750105985038) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203907735759) (lf 8707691962986127622194) (lf 140203907735759) (lf 140203907735759)) (lf 3375485))) (node (node (node (lf 1122313) (lf 954870335600754742) (lf 1122313) (lf 1122313)) (node (lf 7852204053) (lf 9371900858127027437632) (lf 7852204053) (lf 7852204053)) (node (lf 1777875) (lf 103365234393126) (lf 1777875) (lf 1777875)) (lf 16577798329)) (node (node (lf 1269787) (lf 1144030866671910996) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 1099000915631702052) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345441441) (lf 846768000416923684) (lf 141302345441441) (lf 141302345441441)) (lf 3350935)) (node (node (lf 10847144912192639614982) (lf 1008898681950535720) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7121298999747529801888) (lf 8560081958509419560968) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 108807456308923179341512744) (lf 9002839863767970807850) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375445)) (node (node (lf 59926672416811) (lf 1080977167783411756) (lf 59926672416811) (lf 59926672416811)) (node (lf 1941701) (lf 1098966279941685268) (lf 1941701) (lf 1941701)) (node (lf 62129722695761) (lf 882808893406216248) (lf 62129722695761) (lf 62129722695761)) (lf 756694358199435294))) (node (node (node (lf 5033517067) (lf 1008908582051905594) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407855638) (lf 9372026966613175435342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288981) (lf 882802294725836848) (lf 6510288981) (lf 6510288981)) (lf 2056315)) (node (node (lf 1319061) (lf 8264898036627138740254) (lf 1319061) (lf 1319061)) (node (lf 12953575611) (lf 140752455090226) (lf 12953575611) (lf 12953575611)) (node (lf 1892547) (lf 7010564478907416199204) (lf 1892547) (lf 1892547)) (lf 3473695)) (node (node (lf 26940786663433) (lf 9371783751342576058408) (lf 26940786663433) (lf 26940786663433)) (node (lf 15369576645) (lf 140750105935880) (lf 15369576645) (lf 15369576645)) (node (lf 15638012073) (lf 8560118009296671146032) (lf 15638012073) (lf 15638012073)) (lf 3490145)) (node (node (lf 16040419495) (lf 7600923349557583544374) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125297806) (lf 8707628896098669903892) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057856689) (lf 882809993186279486) (lf 132507057856689) (lf 132507057856689)) (lf 1008913529518686238))) (node (node (node (lf 149538950479880) (lf 1008913531800387648) (lf 149538950479880) (lf 149538950479880)) (node (lf 4362543159) (lf 1004403881905946644) (lf 4362543159) (lf 4362543159)) (node (lf 1007691) (lf 103366442352696) (lf 1007691) (lf 1007691)) (lf 2089087)) (node (node (lf 8191210140627843104918) (lf 8855256897381701435422) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325175) (lf 720654014831771656) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 1062952877159186468) (lf 7852564549) (lf 7852564549)) (lf 3391789)) (node (node (lf 101716168335525) (lf 9371900844932887904296) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120437257) (lf 801728704132038670) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584194661) (lf 8707800048277673082928) (lf 7584194661) (lf 7584194661)) (lf 3162479)) (node (node (lf 62126769446957) (lf 9372026953419035902006) (lf 62126769446957) (lf 62126769446957)) (node (lf 16174948559) (lf 7231952420594004721684) (lf 16174948559) (lf 16174948559)) (node (lf 16846332147) (lf 1062977068025610344) (lf 16846332147) (lf 16846332147)) (lf 1008898686447255592))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107214597963820) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7583834161) (lf 8855301948771138011194) (lf 7583834161) (lf 7583834161)) (node (lf 16174948553) (lf 855787293226024980) (lf 16174948553) (lf 16174948553)) (node (lf 7852679253) (lf 1099008064067895404) (lf 7852679253) (lf 7852679253))) (node (node (lf 12013723795) (lf 1144019869408149568) (lf 12013723795) (lf 12013723795)) (node (lf 4362543145) (lf 122606553661476) (lf 4362543145) (lf 4362543145)) (node (lf 2056415) (lf 1098979474886524984) (lf 2056415) (lf 2056415)) (lf 115457101795695841518534718)) (node (node (lf 15100813471) (lf 8264979101420431556638) (lf 15100813471) (lf 15100813471)) (node (lf 35738356228145) (lf 846758102933078024) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638241445) (lf 1153051257985663012) (lf 15638241445) (lf 15638241445)) (lf 3506485)) (node (node (lf 128104984289447) (lf 864791188308672556) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485877768) (lf 846766899428884494) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 131957302051044) (lf 8781695110963702595632) (lf 131957302051044) (lf 131957302051044)) (lf 3375473))) (node (node (node (lf 2617368583) (lf 139651063988268) (lf 2617368583) (lf 2617368583)) (node (lf 1089971177395601554) (lf 9372026955618059157562) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098997070630109332) (lf 882795697656070180) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 2023607)) (node (node (lf 12282159239) (lf 1080977173353726030) (lf 12282159239) (lf 12282159239)) (node (lf 105015911276715) (lf 129757338665068) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827023) (lf 1098992669026058320) (lf 1827023) (lf 1827023)) (lf 17248952513)) (node (node (lf 88255274378863047984037892) (lf 9371873817837565493278) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744801) (lf 7674584199774221926408) (lf 141300197744801) (lf 141300197744801)) (node (lf 15638257831) (lf 1071960076548161574) (lf 15638257831) (lf 15638257831)) (lf 3227973)) (node (node (lf 8560081976655523119240) (lf 954868679756480556) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663051) (lf 747685509006147604) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 936852088532107314) (lf 17114718439) (lf 17114718439)) (lf 3506557))) (node (node (node (lf 598025) (lf 1080963977066709046) (lf 598025) (lf 598025)) (node (lf 1499191) (lf 8855365006862502707272) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 792727003643379754) (lf 1728711) (lf 1728711)) (lf 16443449529)) (node (node (lf 1269907) (lf 1144037461594194016) (lf 1269907) (lf 1269907)) (node (lf 35738356244535) (lf 950360688256548912) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214564843680) (lf 846770199440212004) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3457297)) (node (node (lf 12282290311) (lf 7600878305864728363048) (lf 12282290311) (lf 12282290311)) (node (lf 1597507) (lf 1153019370268934152) (lf 1597507) (lf 1597507)) (node (lf 132506789404873) (lf 1062952877561839658) (lf 132506789404873) (lf 132506789404873)) (lf 3359063)) (node (node (lf 12819243179) (lf 1080987063388209196) (lf 12819243179) (lf 12819243179)) (node (lf 100949364644900102929465414) (lf 6789140490831622602772) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488242360368) (lf 1098981675520393272) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 878301993499017246))) (node (node (node (lf 13892706439) (lf 1080966172667043898) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669479) (lf 950356287525617672) (lf 135802102669479) (lf 135802102669479)) (node (lf 729161) (lf 1098975076840013872) (lf 729161) (lf 729161)) (lf 17114816755)) (node (node (lf 1302559) (lf 864777994169057310) (lf 1302559) (lf 1302559)) (node (lf 140200686117047) (lf 122609506680912) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990851) (lf 846777896021721124) (lf 1990851) (lf 1990851)) (lf 3227941)) (node (node (lf 31339370061861) (lf 8855301938875533361192) (lf 31339370061861) (lf 31339370061861)) (node (lf 5302198343) (lf 8560226073697495678984) (lf 5302198343) (lf 5302198343)) (node (lf 16040960235) (lf 936852088397889584) (lf 16040960235) (lf 16040960235)) (lf 3342691)) (node (node (lf 16040583311) (lf 8265042165009354391606) (lf 16040583311) (lf 16040583311)) (node (lf 62127843434569) (lf 8707655917696434176020) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419314353) (lf 140750240579646) (lf 141303419314353) (lf 141303419314353)) (lf 92369915838504)))) (node (node (node (node (lf 1335443) (lf 105564055535660) (lf 1335443) (lf 1335443)) (node (lf 16174817457) (lf 8265042167208377647162) (lf 16174817457) (lf 16174817457)) (node (lf 696403) (lf 1062952876085444628) (lf 696403) (lf 696403)) (node (lf 958549) (lf 1153035866567475262) (lf 958549) (lf 958549))) (node (node (lf 5704425491) (lf 1008916278633300040) (lf 5704425491) (lf 5704425491)) (node (lf 12953526441) (lf 122607358967856) (lf 12953526441) (lf 12953526441)) (node (lf 2056395) (lf 114361827065936) (lf 2056395) (lf 2056395)) (lf 140204578889967)) (node (node (lf 303139) (lf 7822284265248361283614) (lf 303139) (lf 303139)) (node (lf 175926223028272) (lf 792721504474628104) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443547845) (lf 846773498109362214) (lf 16443547845) (lf 16443547845)) (lf 3391803)) (node (node (lf 101716705222821) (lf 1008906378532012076) (lf 101716705222821) (lf 101716705222821)) (node (lf 128106595147913) (lf 1153018271159943182) (lf 128106595147913) (lf 128106595147913)) (node (lf 13503584177088541573222) (lf 1153051258790969392) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3506545))) (node (node (node (lf 11208302727) (lf 878307492667850806) (lf 11208302727) (lf 11208302727)) (node (lf 3825623061) (lf 8855337980866691924032) (lf 3825623061) (lf 3825623061)) (node (lf 729111) (lf 1071946882005975076) (lf 729111) (lf 729111)) (lf 17114783927)) (node (node (lf 5973155861) (lf 1008922875703066708) (lf 5973155861) (lf 5973155861)) (node (lf 138001528610987) (lf 950356289404665892) (lf 138001528610987) (lf 138001528610987)) (node (lf 12986944728738600517712) (lf 140753058922600) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3187075)) (node (node (lf 125355601207458) (lf 9372026940224896368670) (lf 125355601207458) (lf 125355601207458)) (node (lf 106115557105825) (lf 1153012773199069192) (lf 106115557105825) (lf 106115557105825)) (node (lf 16577781927) (lf 6789194546121779052586) (lf 16577781927) (lf 16577781927)) (lf 3424585)) (node (node (lf 1400875) (lf 927851479636181036) (lf 1400875) (lf 1400875)) (node (lf 14027415749) (lf 828750302298963988) (lf 14027415749) (lf 14027415749)) (node (lf 1974385) (lf 140750106279986) (lf 1974385) (lf 1974385)) (lf 3408255))) (node (node (node (lf 13422895238) (lf 864793393975787578) (lf 13422895238) (lf 13422895238)) (node (lf 31339772698647) (lf 8855446071655795523656) (lf 31339772698647) (lf 31339772698647)) (node (lf 2023647) (lf 1044928582776586282) (lf 2023647) (lf 2023647)) (lf 15638143161)) (node (node (lf 12550627475) (lf 756691601769955358) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956087) (lf 950367285326413872) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892581) (lf 6789194542823244169252) (lf 1892581) (lf 1892581)) (lf 3408153)) (node (node (lf 8486322021408760414342) (lf 9371765736944066543656) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663171) (lf 855787292420718600) (lf 1663171) (lf 1663171)) (node (lf 16175145189) (lf 9003074050948594499626) (lf 16175145189) (lf 16175145189)) (lf 3391835)) (node (node (lf 11879637135) (lf 7379535399074901999670) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644899552838074382) (lf 8707601874500905631764) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192107185) (lf 8560226100085774745656) (lf 132507192107185) (lf 132507192107185)) (lf 878307491057238046))) (node (node (node (lf 5435940873) (lf 900825489529700416) (lf 5435940873) (lf 5435940873)) (node (lf 9076626847213796245654) (lf 116011094360078) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272265) (lf 855781796473192498) (lf 15101272265) (lf 15101272265)) (lf 16846250171)) (node (node (lf 10551960982613777367054) (lf 1008893184392396830) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819325111) (lf 129757338894444) (lf 12819325111) (lf 12819325111)) (node (lf 7315726437) (lf 8707691955289546227748) (lf 7315726437) (lf 7315726437)) (lf 3211559)) (node (node (lf 57728185999397) (lf 8265042157312772997160) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503843527) (lf 1153035862943596552) (lf 15503843527) (lf 15503843527)) (node (lf 16846282987) (lf 1098981674983522352) (lf 16846282987) (lf 16846282987)) (lf 3309929)) (node (node (lf 1071961176731369614) (lf 8855364996966898057270) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 7583965263) (lf 846774596413046804) (lf 7583965263) (lf 7583965263)) (node (lf 8892402629997261095088) (lf 1071964476071067716) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 837761900606865448)))) (node (node (node (node (lf 2483101701) (lf 113254932701228) (lf 2483101701) (lf 2483101701)) (node (lf 3959873587) (lf 8265069188806141919290) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 1153055654958497812) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 8781713142954398154832) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1080973874818842696) (lf 1237015) (lf 1237015)) (node (lf 11584834533905444192282) (lf 116010826072120) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510321749) (lf 134153036365940) (lf 6510321749) (lf 6510321749)) (lf 9445881521099197104318)) (node (node (lf 1351843) (lf 7600959365160463040542) (lf 1351843) (lf 1351843)) (node (lf 106115691421873) (lf 936836692550746120) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449944167) (lf 846777896155938854) (lf 7449944167) (lf 7449944167)) (lf 3408193)) (node (node (lf 128105521160357) (lf 900822184887795756) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035209) (lf 1044938477173276686) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203907735783) (lf 7010591508201761865778) (lf 140203907735783) (lf 140203907735783)) (lf 3449251))) (node (node (node (lf 11208417415) (lf 900827140072210486) (lf 11208417415) (lf 11208417415)) (node (lf 7852154901) (lf 8855365002464456196160) (lf 7852154901) (lf 7852154901)) (node (lf 581655) (lf 792724804620124198) (lf 581655) (lf 581655)) (lf 16577896633)) (node (node (lf 10330573028832359645192) (lf 1080980466318344259) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 9224227824150620029098) (lf 116011094540324) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585320401457315920) (lf 140753864228980) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3252619)) (node (node (lf 10847144912192706764834) (lf 900812289283031080) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 141300197695665) (lf 846773496096096264) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129453998121) (lf 8707664936990316838954) (lf 62129453998121) (lf 62129453998121)) (lf 3440975)) (node (node (lf 15772115115) (lf 1144024264971190316) (lf 15772115115) (lf 15772115115)) (node (lf 1941707) (lf 1044923084413141012) (lf 1941707) (lf 1941707)) (node (lf 62129856913489) (lf 1153051258925187122) (lf 62129856913489) (lf 62129856913489)) (lf 3539327))) (node (node (node (lf 13423149193) (lf 954865386523361338) (lf 13423149193) (lf 13423149193)) (node (lf 65425170161703) (lf 9371900865823608832078) (lf 65425170161703) (lf 65425170161703)) (node (lf 2023575) (lf 828759099197292592) (lf 2023575) (lf 2023575)) (lf 1108019664322756792)) (node (node (lf 1269909) (lf 7379454321087469649950) (lf 1269909) (lf 1269909)) (node (lf 69823216705567) (lf 1062965522348212272) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876131) (lf 1153018272636338212) (lf 1876131) (lf 1876131)) (lf 3359007)) (node (node (lf 22542605918217) (lf 7822257249148155150376) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 1062952875280138248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175145161) (lf 9002812845468741419056) (lf 16175145161) (lf 16175145161)) (lf 3408225)) (node (node (lf 16040468623) (lf 8855274924974350483510) (lf 16040468623) (lf 16040468623)) (node (lf 131405532684431) (lf 6494019607249497178132) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419363537) (lf 9003074058645175894072) (lf 141303419363537) (lf 141303419363537)) (lf 927848736225869854))) (node (node (node (lf 149538950201352) (lf 954868685058244672) (lf 149538950201352) (lf 149538950201352)) (node (lf 4362543159) (lf 122606285127700) (lf 4362543159) (lf 4362543159)) (node (lf 1007709) (lf 1071954578587369522) (lf 1007709) (lf 1007709)) (lf 208915397509212)) (node (node (lf 105014166282383) (lf 7084369466302363254814) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325179) (lf 17181409375) (lf 17114325179) (lf 17114325179)) (node (lf 7852630117) (lf 882808892064038948) (lf 7852630117) (lf 7852630117)) (lf 3195179)) (node (node (lf 57727649128457) (lf 9371873823335123632168) (lf 57727649128457) (lf 57727649128457)) (node (lf 1646665) (lf 747685508603494414) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 7674728336952530599984) (lf 15772246187) (lf 15772246187)) (lf 3244397)) (node (node (lf 35737416605737) (lf 9371900852629469298742) (lf 35737416605737) (lf 35737416605737)) (node (lf 7584096337) (lf 9002812830075578630164) (lf 7584096337) (lf 7584096337)) (node (lf 1990771) (lf 1062963873886077008) (lf 1990771) (lf 1990771)) (lf 878307491728326696)))) (node (node (node (node (lf 4630814725) (lf 123156241842220) (lf 4630814725) (lf 4630814725)) (node (lf 133602945163411) (lf 8855392020763685584954) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762974726248130400632852) (lf 801730904363253796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986798647)) (node (node (lf 10671546515) (lf 1008919579315667022) (lf 10671546515) (lf 10671546515)) (node (lf 105016045559979) (lf 116011631378500) (lf 105016045559979) (lf 105016045559979)) (node (lf 778319) (lf 1062957274937262148) (lf 778319) (lf 778319)) (lf 17249067233)) (node (node (lf 1351717) (lf 9371846796239801221150) (lf 1351717) (lf 1351717)) (node (lf 106115691389089) (lf 1098966279136378888) (lf 106115691389089) (lf 106115691389089)) (node (lf 6912794663) (lf 882808892198256678) (lf 6912794663) (lf 6912794663)) (lf 3522881)) (node (node (lf 128104984289417) (lf 1080966172666970156) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560226109437932765320) (lf 1153025967741452302) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 17114734831) (lf 9002839868166017318962) (lf 17114734831) (lf 17114734831)) (lf 3391869))) (node (node (node (lf 73735) (lf 1008906378532012067) (lf 73735) (lf 73735)) (node (lf 7852040213) (lf 8855446067257749012544) (lf 7852040213) (lf 7852040213)) (node (lf 1827033) (lf 1044926383753330726) (lf 1827033) (lf 1827033)) (lf 17248985321)) (node (node (lf 2080595987) (lf 1080987063388209187) (lf 2080595987) (lf 2080595987)) (node (lf 9224227823600260169882) (lf 140752454975524) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345375905) (lf 8560036937906308562980) (lf 141302345375905) (lf 141302345375905)) (lf 3547567)) (node (node (lf 12282306727) (lf 1080956277062205480) (lf 12282306727) (lf 12282306727)) (node (lf 9445602264933595545776) (lf 8707655911099364409352) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13282128667113555558440) (lf 855787294702420010) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391829)) (node (node (lf 59926403964965) (lf 1144027563506122796) (lf 59926403964965) (lf 59926403964965)) (node (lf 129756332376260) (lf 140748226986004) (lf 129756332376260) (lf 129756332376260)) (node (lf 62129722695729) (lf 936852088934760504) (lf 62129722695729) (lf 62129722695729)) (lf 878294296917508126))) (node (node (node (lf 1171471) (lf 1008908577555374138) (lf 1171471) (lf 1171471)) (node (lf 105015777091763) (lf 8855446078252865290324) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973385289) (lf 936845490254381104) (lf 5973385289) (lf 5973385289)) (lf 1040507)) (node (node (lf 12684894357) (lf 8855193846986918133790) (lf 12684894357) (lf 12684894357)) (node (lf 106115691405471) (lf 1099000916973879352) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892515) (lf 7674647265562168016932) (lf 1892515) (lf 1892515)) (lf 3490079)) (node (node (lf 57727649128487) (lf 7379562412976084877352) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377215173) (lf 7674701293364533772296) (lf 125908377215173) (lf 125908377215173)) (node (lf 8855486620552901755048) (lf 8707691961886615994416) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3514795)) (node (node (lf 12819193999) (lf 8265006136212335362102) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125265038) (lf 9002776801278559600660) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419347153) (lf 936853188714823742) (lf 141303419347153) (lf 141303419347153)) (lf 1080953531370700830))) (node (node (node (lf 1204243) (lf 1080969471201902627) (lf 1204243) (lf 1204243)) (node (lf 3825655849) (lf 116011094409236) (lf 3825655849) (lf 3825655849)) (node (lf 614427) (lf 855785095008075832) (lf 614427) (lf 614427)) (lf 14093884496544902529118)) (node (node (lf 8191210140627843104910) (lf 9371765731446508404766) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200551833759) (lf 846754804398145544) (lf 140200551833759) (lf 140200551833759)) (node (lf 6778560549) (lf 1071960076413943844) (lf 6778560549) (lf 6778560549)) (lf 3178801)) (node (node (lf 92919941079177) (lf 8855446054063609479208) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 103364831592462) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584194605) (lf 8781587024572645507120) (lf 7584194605) (lf 7584194605)) (lf 3211631)) (node (node (lf 7583703085) (lf 7379562422871689527354) (lf 7583703085) (lf 7583703085)) (node (lf 123709085573321) (lf 7674674278363839266836) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443662515) (lf 1071984267280367720) (lf 16443662515) (lf 16443662515)) (lf 1008913530189774888))))))
set_option maxRecDepth 524288 in
private def p33217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c426184c50d3e250475682c5059e0b4449888cf014a38b2756c69f12823ad43cf87a10f5e128475683fb12713af676a840f0c0a3b7c3d0873f0f3e3af4777c091083d3af622d845d127a1294262869f1d793b7e76a840f0c0a1d5c717893d094a11c4262869f12823ad43d3875f0e860244230841e9dab103c3028edf119e041c49e84611da93bb672886769dd71e843cf4edf9dbe24d4302809908c2103c24d828301223b3a774c461081e3b5624b8ed49dcf128c16480c301d53b7e2078605058224cc24d8edf020a0424467893d08c2024425180c30132107c39f87a10db21b3c3ab80e9016601bc2584edf9dd20b0449986630936103c3028ee708b63b7a774c2c11266198c24d840f0c0a129449e845d1dbd3b9e24d840f0c0a3b8449e845d1dab024476a4ee59dc224f422e86630936103c76fc0911dbd3b8e10b82429dc31aa42624edf883e3b763a1875f0f4e19da76dc6771db3394471747418f2e1d0276bc40f08ba3b5620f8e531c5d3b4e250865f1da33ad4340879f0f421eba767c41f016a3b3639f87a10d9d3b2e07584390d013b2617b869485c319ac31184a90d420b8434a4e519ca21e7a763c6230952151427586690b261a4a762c4110c2615bc2754e33893218141668e331d8709dc1864e3389461c5438b87ad0f421b5c3cf8e33090219da760c6050ced3afe3af86de9d7b3ad44a04ebb861a3ae636b8eb78f5a1c5275ac65f0ced39b62528e6c9d6711b432a4127803e049a758c46b08493abe1ad84249d5b1a9434f893f1282162c32f86828a5f14c429784589d5719ac754c62f0d292d1608c85311689022627084e5011208a20dcc11b03712d2e2b681b8964f11cc22c4b0996962d4c58b8115164e08e45844ea789c2161a584c0df16111bde08e86f69d4b1594751403380661162751c05903653a8631384730aba195a27ec4fd16a53a1e08e85ff044d3a1608e8601044d1ca63a987289cef1bb43714e75876e1252739c36b074539be1da849496db0db40094b698692106c1ab4b6788d611625b2c5cb0abd2d1601c814e8cb717fc11246538ca6110c32d476d8f2a1db2599c5670b0d033e0678012965b17342c3477b8a0e3a423b3c6f90d6e39aa356c6ad000d1ac635880068dab14342c346bf8b7214ea359c7950eed13f60708b1687670d2427e841b06b108661d98494841302e409bc6bf0da904c6290855e8257045c09541159cf204541048293022e04c45a586b3168a3a4c5b6823d0ef504c67498b6d02622d143b38b528263065c5b384f102fa2cb428c8151022a082408b8219042e04c4286851316d22d941a48e6f1666158c09b84cd0dde1e6c3b14e6f9c4604541048293022e06e23b3c11504120a4c3b386fe8ef72c24042813109a608a23b3c11504120a4c14482c28dff045c73746f7810a39f235ec6bd0ef51bb63cc86ec822b04545a281131d0d08261048e78825f045c288812e8de31bdc376420984122d1408b81310a222db411b8b5301c62c2235bc6b70de11bd626686bd0ecd1ace08b82311ce91abe1a6803507ae14ac1ba42099d0a2cec08b8e731612021409884d30a0e14341148b6716d216fc3598209037a39da104c15104121bfc35786f516be39de73b8b3296bf158c0d846b39ce62c2408b813109a63884123808504523a1459d8b5305420a745998b5f0d660c1c5a54e9f8ad215ac24a414d89d6004c0a684eb002618c474ec0a704e139ce7398e879d0e2cca74dc6b70eda14ea743c1171d2213445a982a1037139ce7428b3b022e39cc0de8e8716d139ce7498b6d047a2d2c0cb8b671d0a2cec7398e908def1abc3b4853a8d6705447428b3b022e05f40cb8b2d16ce146409b86ef0d661bdc098850d16d2158c0de81b09d0b045c73d8b4b1d0a2c2411e8e759cea2db274cc79b0ded3a5e2f085869d2b032415c4e938a223a4608b81309d1f083410789349d1b044409b4e8b822e141c0954e898f321bd2743c50d02613a1673d8b4b022e04c409484d30a0e14440bd8b6d16a608c45a280851c4208a4313829d0cae3a0e22282709d0311ac2134e7f8f2a1c9a73ec5ff045139ee0c78e79822e04a2096c1170a2604b2373c7950dcd15de2bb81b89cef0a845a94e758a2204c2739c4ed0a1a2da42b185bf036239c62c086f50f321dca737c22509a604c2736c469098539ae0898027027139a63d686d69ccf047406380c90451399611f8b069cc7009428c81388e631e343984e61894a104423484589cbf129423886a50989397625283fb07560f6a07dc0c501f5375672e85c30b82375272ecd5d0b7a357a72dc56f0b59396615e8e578cde19b427543a59c6e004a1cfc3a508820e7a2b8c1170a2604c22b7c5710ade125272ac0c70025394e3ab85438f421cfa2a0c54309921502728c7a10ead393e613818f18b910ce21c84330d013936253836907560fe41ed4e4b894a0ffc1b483de9c930da425283ff07b5391e33586969c8b129420284c09c870eac1df4e41895218bc335869b1c7f078c15d4e3d8dae1eb43664e3b8d021b7c15bc75f0f690ad615b8493056938e628b85650b2138de04f80cb020538d606680fc9c670b347154e318b6e16cc6fe4e2f893a117424b84b29c5b031407e4e2b813a03aa714c49d07ee389e23284b69c4b11942574e2389ca13440984e21810a089a70fc10f024d) (ReplayFast.packedGroup 6 0xc3a792c27d06212d96290850116c93c8e103859f127d3c862518ee701de3c744994f1f885e12ca78ec4a900c624e417b85ab0d353c6e0e882709e3314d413a86589e2f085c6d74e278c22184c15bc5a30b4e13aa02ac055056e2504713893d0d3e11c4254865b8812130202ac2b71282389c49e869f0cb624d402a893f0426081c6b84e278932119424e84b30eae1d743d0875f0f3e1c7478b8e269ddf103c7774e278c0a0adc4a0865b126a389c2548623127e3c4449982f70d2a190c31f8055050619ec18985bf1b813c5e15b89410c4612a4302869d1c4e167c3494e278cba19da32dc65b056e250431184a90fce1fa435082e11266389c34c8693058a0c8c17682e70bfa233c49884a3018638ac36b8ebd0f5a24f43aa849908ca38a4258893f07c617cc2818ec69c4f196c7138105119d389e15b894105c224cc2518ebd127a026478a86d70f5a1d54714893f0b3a24e41f68e269e2b030c25180e900c616ac49c4f138cb23b6628186148d1b091c1698ed88cb70adc4a084a90cb624f4238869f0989196e15b89410c4612a402a849d0cb60b1434688cf1e2624d416482cd126624c43358eab0d361a742c485ab127e24e424c83eb096a1d543d686d70e663c540318b7e9e2b017c72083cd017a10dc0744f138d1a233c32d82c5056e250402a86a105c20d04499828b05a624c2346c65b058a0adc4a086230952015434689350d421a5434c83430926075c07f468d8cb6015464c8305056e250402a86430d3a31f4183821318b1196e15b894100aa1a344678c8b0fce0bfc17c89310cb624ca788c6630ced3b661128e33842e368a346c2b712821a3449a82e100aa24cc3f38c8b05ce24c432dc2170cb631b2346c68d0cc624cc15b894100aa322c71982f312611a3615b894100aa181424c86771932322c3cf863f0d3a1a343d08c91127e325438b85b9061d164e2c9859709d53b4e13d825c9d9712847694ead8f5a1d52228c4a11d950b9625582e5014a03f215bc2b71266114449d849b0c0a199475686769da712cc3aa87ad1d971b5c3d58eca9d5b181415b893308a224ec75689351d7a3b6449e4ead893612841658eb51da61e7c21c842d0f421b643ab8ead09663b9c49e8107119d3ab624d8eb50f3e1e843ab8ead1c5e24f2257c4a1095d3bfe103893e8e7f0a0c39f42b79dfe24d4141845112763bfc49a82b7119e0b4425086050e7d3b3e230840f1d9d3c3e7178f0d861a3c2e3ae875f0e391cfe20784610132024405a86cd0d9e1eb43d086d70e7e03ac23c841e9dff114449d8ebd1dfe24f2784c4730aae196275ec4a508e23af2783c65f1c5e3be4782c7551e071eb43d54f018aae17d215bc2b71e02041c49e4f0188a224ec77fc6051dd13bf6250861d059e1a02778c08d01c90ade228893b0936181477884ab1c6a02944988efd126a187404f80cd01fe197c228893b00aa01a449c82b706863a1c0e482b4856f128435486a7127a24fc717858b0eba0adc33f4efd84fa0b3c64d864318fd3bc617882df12623bc449a4efb8686190c19e4ee18f421e7c33b445188a224f432f84a10c0a3b8277cc4a10c3a0b643404ef7836e13aa770c4990cee1e7c3d0875708613b5617880a51c691146252846d08a224d475ec1091dc11146252846d00aa181406a84c50c860a0c63e40d58cbe128408388cf0506026477b40558c0a1f9c3f48ebd12760154228893d01aa042408389350586233c14184a301323b544a0865f1def0b4418687150e2e1eb43d086d70f3e03ac76fc4790ced3b56252861108da188c335869f0d261a5476282f30a420a4432c474d9272100c49f445188ca015406a8ebd1276126424e86110c0a1f9c3f484b30eae1d743d0875f0f3e1c7433b865d0cbe198c4a089330952188c160893505060c341628ede80ab181402a84ab08a21294254844f119e24f44a084990cbe1d3433b89350f3a1eb438682c11266030c16b8d97053624c410a828b05c609b2218c4650965015675e893b08da015446784a3086224d476a893104ee0b34719893d098a1a7c4a0865f0c3a3bd63408ef38f561eb438a830c9dab3af449d84310586032402a88cf0c2218143f387e90c4e3b544a0866b05e63b7e779869a9dab24d43a6893d1cbe3b4649f893505a2084c1778db1840e316a3a6c2d1094612be24c8eb51da61e7c21687a10eae12ca218c055119e128c75e893b08da18143f387e905823b84499893d0cc6030c24c8d97126236c44a082d70cee1e7c3ce87a10f5a1b643ab87af0e9a1a0c3408589087210b421880f1095e120c02f83c307c60e9c1ee89389b630a2c313861108da1a8417386590d2a1a6429084931d89365e06186630946027410b82d305361c3c3d086d901d5015675e893b0c2211b430287e7018a3b7c22b809f01460294113893104f6015476a893505823b84499893d042e3b4477a894105aa36c41968d969deb18443f387e90d421a64779c5a71d893b5606283051daa0b0c07f8ef1128219ac34d81e3057d3bc630e82cf1da50156498827b093224f477084c31cbe24d41488405127e24dc1098055008e081c59a4edf9d7a24ec23686051c5a3b4449e8ee105ea0b0a768c2c5093a126476a893505820b94176893312622504331861d1da13b56162830505860be41788941126218747694ebd89363af2756c49b094a)) (q (ReplayFast.packedGroup 6 0x15432985350e9a3af449e868d020a233c23280990dbe24c4313865508da11cc791893b126e015c3ac804707e61e5c5b8872f0da20e2420d80b28dbf1d3434681050dbe233a346c12900aa32dc7af89310c4e1954236868c9ebf3d7c467874d0dbf3af449e80f50dbe25027afc74d02520314172893104f632223a6c12900aa24d47af893d094a11c432a84c50c4e041c49888cf04fa1d327afc9351e7e24c402a81290c4e1954239893700ae011c1418b4c9ebb189c32a4f5b8cbe3be27acc04701653d5e25584a10c3a1a0433f82c505aa162c4998939019a01a407f4f5589560b7c71a4f5380d2040a78fc7150e3a1eb43af86d70eba3c7c0754431886202643b080eb0dc31c843704aab98fa325c11d8c22825303d44a084a102520a2c498861d1d7a24f455583390d4e0c8449f865f09323cbc3aa87ad0f563be433f88cf0b1612ac06280ff00d224e2555c1291d7a24f4145893101ea25045558105119e1b7e16c86de955704a475e893d08ca0a2c498809b04ea015465b8aab0932183c797893b0eb211b42138797011a1b4405a470b8f2e1c2a7a8c0b51e9f1d647a6c7970da138f6312862109d51b7e07a8941094238f477c87ab0f6a1eb43af87550dbe3cbc23c8e2a825324d407a89410252233c16882750942015404c865f061a1c5438b87190e3a1eb43d087970ebe1eac228879f0da21d7434084790cee10b4797860f016a24f449d808d1e9711c4799474d81ea250416884a1013a197c79f8ef9127a1eac3da84a508e21eb43af84c10e2a1b7c18880ef040e018c3a64129825224d413a8107127a3cfc49880a51e9303d44a080c5095601543f387e90cbe126479787570eba1e843af879f0e3a19dc186860f058a24ec081841108da109c0328f478126004a79fc0f512823b4632f84991dfa3c147974ebb9d7603aa6d8c7a10f3e19e2094c93504ea03d44a08db1119e0b440948f3f127a1a9449f865f040e0c4438a87ad0f56114477c80c312623b444994f3f81ea2504168827509420264232830d1e371c5438e87ad0ebe1b5c3ae80eb08f212ca71ec0f51282128424084771c563ab47974129926a36c446780f512820b4464d829100aa32dc3f3825f18f608d40948c329b6324d413a80f5128212ac7a38e3d1e3624f4352893f1e7e38b40528931059e084c6d84f3f81ea250432f86a5127e0b1410383110e2a1eb43d58efd1e7d3d1e255827501ea2504250844508b611b42388e2d127624f416284971e1a12ca7a2c2cf1de53ade75b87aa9e871c541854f1b895624d478d8e2d014a0a4278dc46504ea03d44a08055058a0bd44998665061a1c5438c87ad0f2e1eac36884331dca02d278ac4ab1e2938f649a827501ea250471e82c505ea24cc3328f1b1e7f0bec4984f1b81ea2504779cef31df938f62558e3d1c593c5617a8e349c7b326c05282cf12611a36307893a81eb0154254862301ea24d435082e112661a3432a8441088a11b42388473127624f449b8497093a3cfc71e8e250eaa1eb436b8105119e030c04c80eb1e2a0b1434c4e3d893a38f478d88cf018602640758ead1c493cfe25483e307e20f9449f893907563ce62ce83d89e3738f446784a9058a0b4c34c83451e3624c271ec4a905da03f424986948d1b03d449a82e112661a8431184a900aa1f9c13a828b1262085c3468651088a11b4238893b127a024471e88cf05da1a54249866701fa08941958f3e9c7b026c79c468d81ea24d4170828b12621a84311868d1c793cfe3078dac9c7b015407a89350c9e3b941458931013609d417089331d7a38f449e88cf1e730b4c79f4ee5811a024479c4e3d81ea24d417089330d42188c25480550fce1fa41768e3d1276183c7724f4189520bb4716468d926612a43f3832b063e041434a88cf0cce1a32756cead0dad3cfe232849d018635d40754f3d8cd2199c2754f3b882a199c3014f399e6624ea79bc4a90cd60be434d4f358c1e3ba2799c411084d108e1ad84229e5f127421844b58932127438a87550f3a0c3c25a85c10cf13cb628085869e3b10442114eff8ebe1d72761c085044538f620884a90d2a1a6433486670a42108c28284ea9aeb38f405a4ad981323b9a07acec3119e188c254805501ea1a7434f893f127a1264103849d07ee12d43ae87610ebe1c8438e878f0d962b646ba869b0b12171c29a8eff0cae09d41894eff888a11cc49b804700f6017c06281029aeb3b0c46780f50d3a24fc103869f127a0fdc24e8499096a1d743af871d15b21d8439086cb0952124c33589331dfe0b1c49880a50206017c03c4ad9858a0c3a07acec3119e188c07a838b89520c042cf869881eb188c76188cf1e3a0c142548055127e084c6348ad91e5e194407a845907163cb207ac4a901ea029434a8d75126219ac163893287170e2c1b48d8307de24e2798c0a306da1162797c4731e5b24dc023805716813cae33582c29e4711b42388473127624f449b849d092e3c861f98e249e3b12a479183010d313b0e31184a901323c74335893305923b9c36b87ad0e2a3bfc1878f230d320bf476189309d8f153c7634eff8d3a3bfc1874f1d8132128c31184a91e561a7434f893f127a38a41fb87550f5a1b5c3998ee71e4224cc1628f1d0d3603a42c485ab08fe0f2c49c4f2b8132188c25486950d260b147918f211e531b5c3d68f278e2a) (ReplayFast.packedGroup 6 0x8926b0c11d1c410406255810098b712ac71640fd895603f207fc4ab01fd1a5625486948d3312a434c4b8f88de3e4a5a5c2f118b50b9608282e4966b18a479d4ac982362d2a2bbc11b0aed1e7e2378e448e4312ac71b40bb817611c4390865b8d4a196a390c05513561c8410982050f3e01540228471094a3d8c2608b411ac20e5c13f8ac79f5a19623cfc0551356081402282130f3e268c02b83f5161e12fc59d479f88e23e4c02a89ab04261c8425f828500aa08140228d5b166a0fbc4d283690e5e3972390c9ab08e2129402a8213008a081439084c51ec613045a0810707fe239c4d280630e5e2e3a390c0551356081402282130c961c844d180571ee51c86321864b08e2101402a89ab040a084c39083ef134a0da472e83a30e5f00ac02647219b02183c21189a681771cbc02a828501751b4605286cb85f6040e25581028967017c25484b311ce031417f80a5020512ce254805f00c6269417e83690b560f84247869a8177015402289a908ca127405d84b3169a015c23985570cb2189c4c3809b1f4602e2259c9a9017601540228465093a1a744d6849909661d5c3ac87610f421e5c390879f0da21b2c05c80970872026404d80f511ce261c16284ab018a040c02f8ac713460fcc03b4ac78c4e1a744d689a9093211cc7ce40bb80aa011423289ab042638a410283f70eb22b2405d8d5b166a2b1c3cb8473071a1b4405c8097013611647d6c627130d3e8e36887970eb212642594f919f2202d27d0c099012202d2094c4a902513abe1b584588e5f26a47d1849904ea119424e805509661d643cb872f0da23e844d384111d5e268c02480b10172023421b842506a20fcc1c24eaf882226a42328499093a12cc3ac87970da23e8c13a8055008a02c40468eae9f5703a423f83c89f53002404a4fa7930e3e9604d8e2588ca127405c8f4f1c493e8e23689a700aa09d47d0420984121d827d0ce2f01221d643cb86d11f3f01140584f9d8cfa197c35586770aae3e6e3028656871314d41c44f99847a08fc6734f978cbe26b27cac38f08b13e4e252840509853e4604d89868e4f08142e346b38d661c9a7c7c7430f4d3e3630286528cb7129432d4f8b8a0e157a7c4c6230d3a3b26254866b1d913e1e24e84b29f0b0eac7c1c3fb077d3e06251809901d53dc61f28f709eff3d3405c4eb79d6e0c2a7bec7970e5d3dee7a780b09ef31b443cb871906193dde33284a105aa18743404ecb9d9610bc216893e9d5312ac17f8ea89eeb3d7c1894f738a6e2cf249ac4a312693dc61b383869edf196429284589edb188c32a47539c9a269235cc0070ea61ae2218c4a308613dae04c80b49ed3054c62b4f67808a02e2715c4a305b238aa49dc4a9127504a61f183ed0252269279cc3691e711d0e3af87429ecb1c843654f6380aa015c0228b408d8b3d3436247338f5a1cca05dc05500ae011459a40b1817610bc0584f618ca23cec7634f5f816a3d5e7a687189ea70fb44dc44238822108a7a4c4111d5d3bd63b0871f06251e2e3c6878a9dcb111422b86549dab18942a286509d77128c75d4eab859202641868eb91dcd3a0677587169c830bcc0668e4118b538ee16b893f894224fa71ac4a11de9316e25580a5019a040a4a0c3ab092903d624e84990cbe03d2135c58b192909a6134845704d524fe71d80ea927b12ac76a493b85e63aaa49bc2ef18b524d60758eb9062124ce75b830e92631044740470f8f421c3a384c7ad0e11233e2d187e68fd30d9c3a3c7ad0e8e10ea3f3c6290c5a13aa39fc4811df11ce6252840b08de130238fc7210e3d1a363d984518f1a1ce2213c047017104a62ce836907560f6207ac6811e0a12ca06ac4ab05f238d202ac68d08a224f4352893f1d7a24d439f8207042611c409480f51282015414180d50c1e2b1c6ac893b01be109a39fc451127a3af449a81290d1a1a9449f8213040e0a0c62b46df894a041c36f445189323cbc3ac87970da21cfc4678465013211442368473127624dc3d5c0470daf0244059445181ea250436b865f00aa126479787550f5a1eac39f88cf08a224cc16080c91df224c431381290fce1fa432b8ee5126e154c2a5875d9cae1d72772c05509323cbc39f88cf013211943ac87970da2011c77280b296e308f4059445185ae030c2284b6185b60b0419e473f8d1a1b5c24c8f2f0eaa1eb43d580f51282197c353893f020a3d5c49882e5818a0b9236bc0f51282128449a86d708da24ec5b088cf05a2183c39f4b618dae11b449d8e2f0ec21c843658473126e111421f8935018a0fcc0238b61058a040c02f807b060e3d225b0c6d708e624dc02383f300ae03d44a0865f08da24ec71787590f2e1b4439787570f421e7c3aa87ad0f56125c22d8b711262128402a84330d0202cc21a838508363c445b082f112653cfe141830c9ae7105424a475d85de0ae415d821d1ded1b5e49a80f5128204a402a8b711262189c32b875d119e0b4429a84ad0d1a1284355865f093217942ab85e71e5e24dc3aa875908c60fcc3d687971d961b5c3d5872f01861a042198933086a03bc1c3806d05de35ca3aec5350d1a1d7449f85e50aae24dc02b8f2387e624e602384fc8ebb2dc449880a5018a12ac49a80f51282081c71483f70eba1d7c3c785c70b1624e417d8f5296e33cfc49a474d892e183c76b46df814a0bec716468d8252))) (q (q (ReplayFast.packedGroup 6 0x3b3676680b09d3b0bec74e4e2b88fa19fa3b1c4810d011d4e7348f030e7f1cfc715473180be018c3a946d38ac213bc29e85810ec61daa1efc2b3092904a60948fc107be269c4d586d307ea3f4c4d146d382520f7c4d3846909821a7c4d6865f0822041c47384a50da6268c023846709fa1cc44c387378c4e1cd6758804e8e633be41d281370f6d1b4e7ea83df8252041c47389ab07be0fd41f789a3134a1e7c1b48e4d00be11bc24d8461013202ec2ae869f073626b41a8865f14e6261c71686051dba1072367c43b0a571b6c39b879a87bf04a423884c10d3e041c47384a50a56268c02387350da61b1c7ec812908e2130434f89ad020e239c252852b0e6a1b347818f5b130e189c05d828d0da61b1c39886cf1dd6268c023865f093611844d583df070e14d432b807d0c0a16fc33947359346011c76d452b935a126c23089ab0176203c409855d0e6a00f40258e551f8a1b3436786d31e06150c3638f5b130e0a347ec852a9f8b26ac24d89ad0e6a00f476dc46101321b5a539c2d91f8a3be2295c9ad135639344d2858b00c62e84539856f0b5a18942958fcd0cad1cd605d855d08c2103c04c84a307460d941b489a50b16018c1e687350e6e150c21d8edb0c3a3f9614689869fc710dc1c24fd780be1b2a7e7c4ab08aa0d942238369092a26941d383c70792162c02f8fd713593f2e4c383a5813609ec05c41299f9e26a424c846501760e941f983ed134626942ad8fd302520eac1b489a7135a0f6432f85891f0e1d543ab8f030a8619fc30e898708e63f3471643a582163f3c1d289a71352126423284b10eb23d347e989a3008e13f47e58fde9f4f02ec13a828d1f4d3f2e24c84b10eaa3c0c4ca43a59352126423284b10ec23d9406283a500be3f2c4d1804700ed3f2e7ce80bb0ab2126423284b10ec23d943ab85431db600f403b43a59f3a02ec2ac849908ca12c43ab8543074a268c7e58eef0ca53f2e207849909621d643aa8f03093a1a744d6865f07be26540818097014a10ec30e89869f3714ec3a5876a874b02ec2ac87571dd6150c3aa8f03093211940a884731f9626b432f8edb00960e942c48e8f132a17bc081857b08ae3e6c3394edb88e63b6c1d1835108a63e6c20e4fe19352126423289ab07ee12c43ac8f4d0eaa3c0c7f04fcf9352126423289ab07ee12c43ac8f4d0eaa3c0c0858fcf1fc3268c02384fd132a3f7e4d18047018a3f6c0818fdd8056013a7edc097014a02e413d8986932b0c0417d82f5135a261c7bb89949fb3017c03b4fd78602040a7e7cfcf1fab269c7e9c35b01ba39127e8c5090b0d3f3e4d4849908ca26ac1fb84b10eae150c05d855d08e63e747e586ab0cb2194c2298fcd8c0a0e6c1a8841c9f9711cc7e4c6230cae3bbe3028eee9f8f0eb424a47ad814e1eb27e2c7b51d7e03ba7e1c0c913293f0623886a509813efe2d083dc9ca738bc729841c9e0b3c147c34fbd813e004a7ddc65f0d013ee623284b69f6f3ce41d04fb5812e026407d88e69f670b4c0754fb187560f627d7c05f06ce0f327d6c471098524fe33282d3127d3eae23f83c89f47027c0454f9d88ca125c04884b11e9e3cc27c9c6b909993e4676680b29d3b04fc1384145828a3a727b9c13f03553d8e05c8f4d0eb212da7a0ce691e771d5425b4f3988a6195a798c0bb04ea0a347c84f219d2206b278fc35b1db53c6e09f82689db715741cf4ed78c8617b2763c6270cad3b16018804c9d8709fc7d243df86ca10d41b3867f134a16241ef4eb1814e3a8e01884589cc70d8478e4b5f8a12142c328845307350e9640788130d060b141d247ad8142004a3d0c6111d891e6e24f8faa8f33126476d4797893a3c6a3cac49d1e3d0e9625583a48f271a74763478d892e3b5a3c2c4011e711df624e8f20824f13fc093477589563cc23b8c1111d451d960b28e628ebf044c5af40ed894603b209ac111026912de24e84b68273044409c413d822204f20d9c113036506c608981b0836b044c0da435586920d521abc34906ad0d4e1a4835286b30d241ac43c9893e0f2220fc40f083d1076207841c8d03128434040f1894603c2074c4a301d103be25180ee8d071284341467f894219fa343c4a10d0d0f3e24f83ce879b127c1e643c7893e0f1a1e5c49f07951b263af86c88d6b1e5435a474b8f361d2a358c79b0d611c963cd87248dcb1e6c37247638f361dd2363c78d0d8d10ee3cb843a8e0b1e5c38245fb8f4217ea3a4c7a10e911c0e3d087028dfb1e8437e470d8f5a1c32389c7130f091d4638987708e571c4c39546ad8f321ab23a7c7990ef917ee3c985fa899b1d94266474b8ec61332241c75109051d263a7848288771d2c21d46bb8e9210ea003c6bb000d1ad635a80069c7719940618e3a8277044409d4ea5813a03ae25180ea9d431194258c49d0961108e23584228d0b12843424e7d820a3d02723c11d1d8539162088eb0876700741d94e3782263a92716c28d1d4103ee25580fa9c43047473e4d818952391a1b1c34b06c5180e20a86028117105c045414f8232053a263c4a5098d131625284c48987129426144c1894a1302214c41108511096208842487b7129c1ed4375869a0dd21eec4a707b90f6625383d887bf129c1ef43e1894e0f8234dc4a90d351a4e25486928d2f12a434b4229823a08a2115c11d0455089e08e8226844704741114225823a) (ReplayFast.packedGroup 6 0x79413849a780c6269c1e550158c4e1814716865700aa08140228b37072e359a809c55d0cb140460228e251d860264807c10511c540360db82baa017018c03b500980c603a21c4c0c30711401e1d683bf01a63a7a802c2e3067d400e2308465138140067228e2e9fff0a3c02a832b06720cd41028d708e571cac3754ffd808a12647614ffb8ab2194a49fc09d127d3fe630e843b0f612a5654a80e89fef0dc40338e5c9feb1a7c7b64ff39dfe3e1a7f8c06317013fbe335869a9fdb04fc0d44fe186d20f62301c6210c053f7e28783629f9f018c0764fc382063efe03280129f6b017c7d3c3fd07563efa7cece5501c93e5e1b38f9c9c870ff47214f8f828200ea7a4c6230d253cc610e86029e3f18747dd4c9d8aaa13aa54ac437079126b616980c31d4926ae2c589a9879a0f2c21b89a788fe03a24d2cf030e66268e32f858b0cfe10d41e64987805e0692473c7690e9e163a406c45307c115f617f80fc8a63104424a83b5084912ce2c4867e87130b5c7c041378c023582094c41d01773e3c3394007800e02ec4d5812909660f8c1f983ed134626941b483ab0b420f6205dc3e302520fdc1fa89a91fb6268a003c129000e119c23289a3171e26a2003c129026e269c0038389017612ce72f89a88177126425887591e9a1d5c77580bb0ab211b47d383a5130e189c32b86590c0a1a747cb8676871304dc4d380471346001c05d803d080e3c7a003c137134e04a40038389093226a42348e6d171e0fec4d18731134a023404983671022239c1dc8f1d134626941b3812908d2131434f86430c6626b44068531130d0e260948137134e0e2423484c50d3e26b40038e6d09661cc4049808d13460fec4d283670afa3c743218633101a261c40888e70a63029449e80fb1cc2388401a83750a6209ba408c09900c602cc295cf4d0a552036250809b074a09ec30e86cd152a1d1a2bec129026e269c2be83888e630ee421244b382522e3c1c4c389000e04dc4d38411025226a425887590ec23d347b283a5130e11b425989a30e620d44212808d016602647da88e71fc201a4206473189621d647be87571dd60e141b389a50cee129c1d5865d0cc63f0c24a44b388d626a405d8fe90aba3e9c31386590d5612cc03d81f5027e3a440d24389800e04dc4d381290c0a3fb44d1846d1e3a0d441c4857d877239b21c4c9a909623e9c3ac8fdf1efa0e22003cfcf1352126402389a31fda04dc4d484b10ec23d943ac8f4d0eae3bac3aa8e691356011c4d1803d134e02ec2ae800711ce031405d855d1fd204a41a9808d1e623a440d681a9039e073407f435388d63d22003c9a7008e268c021803f0252204440680990e6203a424080bf018219cc003857d0e560d4c1ad80790b7e32727f6c137134e18142114fe588ae03f27edc46f09853f660628f91814a0bec07e474586ce018c7f7852a8e7b3e4420f41379fb204a47f28471098a1a7c4d6865f1fda239c06280910d9e1cf43a28f03026e02cc7ed843901fa0b143404fef9efa0e1a7f6cfd91fd702647f3c0911f221b3a7f2c49b1fca26a27efc6530cae188c3554fd99e4226a47e7c129008e2e3c4d14f2189363f92722c757101f150c367c49b1fb11b2e052862f05fe09b2094cf211346119c02386cb02520f8c36789a7101e26a425d8403020e2694473836700c602642958f7d1e9a0e140598ac786a20234212480f8d9e269c24c880e932b10dc05c480f9e42268c233812907c612c43ac8f4d008e265436580bb0ab211b456346cf89361b3c72289a88d9f1b2c05d8559081e3c844d18467132a04a41f184bb0806041c40789a511ce185c24f836700c602643674e458d9602ec2ac849b1e42268c233899502520f8c2588e450eb13c86365840702512b1e1d28fa7158d39160488fce932b39144d18047025212fc4d484991fce269c1f18465096e1d647a687551e06042c36585eb0bca02ec2368fa7074a261c31386570c2626547ef8f209c8b3f9c4d3846b025212fc20883e31352119425b87591e9a042c25586cb0bd6179405d8e45011a3cc47f48e91035a00f41c683911fb63c7431984589fd311ac309835f1e3939162358e451e66143c1c886431e413f9e09484bf1352125c1f184651fcb12dc3ab85431fb30244307841e9fab18bc17f869a9f9f11847a687411e623e3420f480f8176203c32c809b1fc924fe061893e9f9b02647cec0630f351b2e36581071f393f2e1808fc98cd61a527cec1290d96239c7ce83fb13493e7604c8fc91346119c02381290d9612ec25f83e306ce018c2958f9d1efa3d341c38f1901713f2609484050d953f1622886dc9f3b189c3118987135a197c539480f8cb2194413a860501223b3a365c129101e103409483e3021626a423284990962268c02380690eb23d3406283a51fb61b2c4c348138cbe19fa407c9a908ca04a41f1849909621d647a680bb1026269c2358f4908460d6c046880f0aba3cc47ce8659007a189c7e54f9d817615747988edb0741203e23584111352119409483e3093212c43ac8f4d0eaa1ccc08580c5095626ac05d86ab0c661574309880f08b20e8401e8fda902726a4232812907c6126425887570a8602ec4098091083e18147ce855d0ca53b6e2298658902726a4232812907c6126425887570a8602ec35584731f3a15747e4480f901e204c1b58f3d1f9d)) (q (ReplayFast.packedGroup 6 0x3ab67568ea09eab1cac1aa40cb81963e8a04fc09f1ea941b604f8c5aa0d703140724ecf81223b3a834c48f0d2d3ef60518fbca0cf011c058506585da1a52831c72d07091fa624f87e8a0c301a407f505f807a0e72800c091200140167a683a481e34014078505d8b12416e1758698a0b3031c072505781920b040724ecf89363b3a6bac09d1aea3a92408c36710213b7676e841e8e0f06e40f186690d35090e20f870704854156230849b0c1e1b3c3a087a31e21414e3838ee2a0a306ec0e08d46a09f06fc6b55031a06202d2826c0471c49204602388108a4b11dc7c345238a4a148c22c504b822606ec09350499c1a36bc11a8d02a083410464b5047813602d2822ceff0961410e2ff8d60a003126c800504198da08d461147078e861c1a81fc3f71d4140f6166809d20731e5c18650198192406281bc6bd0b0140d61458627101d40c67a687591c5d409e23985570735400604d860f20013d761458f5ca023082c7b9500f808a01ea1e2c00702120f12805c62f0e7940167e283cca007167c34b500184f63b3a7f5c38901860b5c33286d90db61c3c7a68f53816602e4117829a9e270244783c27b016939163a987548e9300bc026473f869e1252108c28904220cfa39ec59f0d310f16003810520060f1439e88ef11da23a424b8e448e7b1cf48018f13078a1cfc0038749138227144e184991e0e3b2c4cd47498132001c39e90031e260f1439f874920613c86145820f20091d2624b87491e0e3c847a98e459c8a1df27a9cecb132d3c8604c9035136d3c1e353828b16bd394e3b08f6500f51d2604c903513691cfe0038105201e1d2404c90310132001c08284971e0e40dc35383f30efa40443aa8e530e7e264c76acecb1309394e0038b5f85823a3a1e2c00720061cf41e2828b0c4e203c4e19001138d203e3538f08878b001c0829003078a23bc80088ec878b3c4c80183c50e9327044c689c50947187416c80f4878b026425184731e26001c801873d081e394c4e3898f13921a9c2ab849b0cbe187416c880f204e267478486530712030c22986050db21b6c75f85430e9210ec3da841d0d0e0d441e2839b080226ea407c09920062d7c20089bb00c6203c0774e8f841e3c82729c4730e7a001c24b8f070d4e155c74783e3204e3c2432984530c0a0e6c1a88e5296bf155c3538473058203245af8f090ca6112422784530c4a0e6c1d1834b0a1e0ef41da85f5092a08447f58e5696bf155c3538473063e0cd414785f30bea159c5af8f530ca23b54229862107360e8c1a584eb1fd7002c0264f538c2a17f42ff82b89d1f155c00386a7092e0264239901120763c2432987550eae1d8422986050a863d9420e835107420e6c01e84011ea61cfc00382c11d1d3d4e805898a9d1f001c7618e8f1e430b7419f4f0793963c1c4c84f13800e0414801873d0c461a847a982e70d323c4c790859f11e13c8631186a10d323c842cf89c29e43026431186a10d3240c479083f307da3faa818d03513653fae4da859d135d3c4e31186a105ce1a5433384731e253d4e003810520061cf47a98feb201f23b480788e9013640d27f5c00705c23fac4e089b1131a266c24c903113593fae04c8feb131240d60238fe69fd7001c35082e10c4640d47f59038a06b3fac81a503b892e12c281cc99707e6267281ac997133a38bc3aa8e690e6640d2818ce690eaa1df27f5c9ad101f203c36c4f538d42188c08290031ea63fac47788f1092e3c24808831f07da1a642ce88ea9ea71a8431189c1138612647849011063e3d4c2ce86989fd702643508623206226447f58f08a063026423986a105c2188c8138f090cb2267c2ae89ad00aa1b6c022827f1efd409e04c8feb851e01540228fe68e7b001c084873c9ddf0cfc10580568e7b3bbc003900313821cf44d98047020a3fac4774f138d420a2c3178f131ed940563078f109ddf001c082873d1dde11142219003202a0a2c80088ed136212641fb8e290132011c3aa8e251cd21ccc7cb89b9206227141c4899b05b6409c13850318d420b9c8185015800e041481c88ed131a38a43aa8e691e0640544d682e1133540e68019000a06f23a44c48f07136d40d604c8f97206a26144c580c31f020b148185035935a2664819c2eb206316ac34c502f88ae040a777c73d20063bba816c13f028a09a4815c21b002540a6145901b8d2a1a6480d8fb38cb219a433385210a0613aa777c007020a3bbc80088ed1362271424c83f71c52026402387570eb238947758f4d016608f475a473f9e0639a439f89a101863eca777c0071dde0b9c31786a10516196432a86950a06199c30a4eef800e041417083f71c521d543ab8e690a863bbc476898d135a266a777c6230d42125c8088eef0ca9404613a828f20220152813c13f204d1cf6239873ca04f0a1402a50258f621cfa811c13f00a93b2e06182d70cca3b2a810c50d1d21407e105901d827e069280ac9c5131a1cfc4764fff8a12159c275473d800e3ffc39e89c11c520fdc3aa8e691e06405424c8e290eae3bac788899b05c23ad44e25015820a23b4302901b138a3d6c1c4898d1336189c16090150ca9406e3508f6c8e7b001c8018fff0936001c80081050c1e024447780991d9e1cf4142827b007a01544c786270aba196419d8f72a02b0cec80a44cd899a1ca41aa50198cd60ae280bc0a50206) (q (ReplayFast.packedGroup 6 0x18c03c4b6d869a2db28bfcf4d058a45da5d0c1fd06252e165d084bf170945f63608078a2f70d9c7e651798b120f628bbc719062145d631782fd0d3545ce31782fd0e792d9e3d6862f16cd3b760488edca2e318bc17e8698a2df06ec681516d8cbe198c504516b85a20b344fd516983ee0c4a6d8c717090236c28b3c3730a65384e3d68b6695bb339c6ca823317f514be297814e957f139c271834f1c252a0e0c8812e89072afc541823315b910ee21d84828d8b1b1403d5165828a013a8b1c0850451458606b849496cf0db45b3515f819219ac15d515d8b563fba8adc36d00960e820a0c141034d456603183c8a2af198c32f895ca2ab04fc050c26904e202841145153828e09c28a8c0992011428e8518c01179e08b45fa514f8c5e1a628a6c43f0929452e2548577092a19a40dc514986da0e8a6bac2d91ae9409636d902486e30dc41f0431f863e32628a3ccc31a0545160338012930f261c0d65143808e273a8a0ce511e213a0e2218e82930f261c027513f85d61cf2805c2e70d46402a1a1c20f0685447e200911e9bab375462d513d908e2124009513b81d2017c1f050118512404203bc0ad00ed44e67b58f4f1e5d44de2218445053144d63c5871a9c77026471d50c5859a0b244ec48ffa18a23fc4854ddf991612fc6ef5133840207ec02a513183f60c4a77cc2d11d76120471a4d75813602d46ba86cd09023c0c77c512da25a324a897cd71097e359a896ce09097e37da895c59f05fa07c2894c09501c9449e6f18d47052a36aa892ce23037136361a6841308b1353e0e881cd0d3534ce0e381c504e133266648d33038206ec6a74d339b1a06fc6994f8f86da3e3a891c36d007523fe16488fea24300ac028511f8b423f823e3c7c50f8e004a88ec2f520e1446e22084c2a23307ec1854dd58146020c00948ff858e0b2c47f4d5b9baa356a767c60f1d9d3f9e2308fe694e7027453947998c1e1e62860c2cf2181096e11e825a97ef08b45fb504f8376413a88bc65f1df944560c287489feb11c47fa457d814a15f2367c4610d9d1e162548784824f043c093510788d21092842c58b210a1a0a388c29b0e221c3c75f87af220d2d9e2088b66a227119423088b2a223370c703823b19f93b763078edca08b41143d3510f88da3c727c1c34b069e3e0a886c4691e39208e40c88270b16208a709c671092938467088d7b0b6a384a885cbc5180608b45e85109832204aa323c413069a191c31b8458a20f030c882c2d722071a04880c43901d543fe2ac81aa9c4b011471242ad855a125269dcd5f1a7607046974d5f837606fc6af4fcf85ae3f3a813c34b069a409a87ec1931d1543ee2368424a1f3029413850f7842e31b287acbad046a2e9220fc69d1e9102ee24d80bb083d0a6609f82ef04e10a5e14c8481052d32762a68c9c9f6711c434f86231fea1a647d986948cf707fc87946758cea11dc33d50f38afe1712878c1dd034943be23b84810861439637087b70d052b1656690e5158943b616e8ac8a1d7166c2ca84eaa1d3047408d82bc8ecb04443b250e7823606e42718012a1cb06ec55c4aad82162ab2547caef159a070455c4a8b950e2a3c0dd8a8a954f2a1c55381c1151d438e0618f80a1c3156435550df8a0e066409550cd831a433286ec19f21b717a410950d9895212942f586aaa1af12a425285e10d5543562ee8212a1a70e5c02850d1805e00ac0f64a6d80c629b285ed0bd1229433e16b89cca19b149c017814ea197158c0d950c98ac2160271cc3c31c7124fe30e893ea18f126476550c585a20b3c16588f4a18712a425286aaa16312a425590b1095212ac86188d505ae25a2861c4a909560b2416588e0a1830b6416a8900a17f009485550bd85a6282285dc24d1d1942e602c81b2a16f1bb474650b58b7242ce28b853c8d77009c85545fb8bf61aea858c95111a642be168895ca15b009c09c50ab8a3604e2854c0270a3204e2853c3ed07ee25d2852cea1096e11d421583c8a077117481d4d9b87da12da675c1390a7a337e3a886f297ff00ac035425b8472340212cc25b087209625f9c0171c3d132626484cb0b012f360348b4a81f32f345ff8ceb0466366a079c0f901e60d125e6cbcd17e608e466f4bcd845a08bc5e650a3a14608e41178ce0a14733bc1198d9ca1432efc61982391911427e01680528b3316641b783d8a13b0eac1fe858506c20efa7dbc4731f6d426e28085090ca1426623184b69ba33c347c34dcf8aaa195a6adcdd11ab616fc6e750979a8a33ec0dd8d68a12b307c61c815918e9424e0ac815f19a142466b18cf50382378a6cfcf650ec135561fd84c09a6f15cc0dc4cc9999234140de8cd49a5b08b46194ce3837e2ee263fcc7f045a3092661c1911cf12fb65f68cc31aaa06ec6704cc3837a06fc6664bed9a6e34b40e08cc2978b2fb45fb8ce3047a2f125fbc23b04722fda5f6cd9f17da08fc66c508f8a1a04aa846c4690989422e06682b5039203fa844c3cb096311d42584e459c8a3e1a843c5490b3617ca842c47d078d420e080849108aa0f82840c06d173941de83b8c5aa0ff156c1d1507d828614ca83dc353081904de15d813705691f9e3f38698a0f3316c83690778146004a83ac1ff18c5233e79e86978d2a233c34b504d87e64132839c48f077d41c606680fea0df111422a83a09f4731b45d882331845) (ReplayFast.packedGroup 6 0x282c24c865f008e252433b421181321ccc73492571f2e48dc16289cf0422254a882c0c31e0639a43329104a4a31d5c2a186cea2b302647f34fc580c60fb492884b708f211d421580ed1f8a456239dc42f0e75497623c8ea08e77018c39d83caa4b7188c92552598c4647fe2d5924aa34f018c1f692511d420b143aa869b1cd21ccc2c491fe8b3b16748d351b3a3661d8292bc3ed1f5549561f99098a4a70a04189525187da3a847d58754a49f0c3c7d5871496130dac1cd479b87e6011c584477d8b12083c2f944b187da018c231877d06ce1d5425887330f3549362368458a4970bdc7f7524987d6463a90dc59f083d1e5e2ac865884db09b425680e705c2042a342ce691e061a0c342848122011496288861488670b4438a871d0f2e3c0c77f8525086509b613680e7095a0c14085520f8cbe3d1613b8f44a36f0a3432b51838c1e46b284ec011012941ee04280949eb73d3c0594b718a1218524f8ce93236e3a422ccc605235909b606e826c86c31574808426d81ce12b40858465232e1d5c2a186cf0eb61e2c3b08f651dd612642cc80c906c20f141368a6316e20fdc2bf81ff0cf6295c33c80790b12129c32e805f243509b623291970eae3bac24c865f13e219e4136857f11712dc653181ff213927c623291970eae3bac24c84a30cbe485c4fa49ed8cbe19e21b0c0c901ce12b408582c105ba473c23291970eae150c36787591e9a3bac3aa8f03093210444f890fb06960ee41da836104da27b425384951cae16a41b78fb084db0b0416e91cf0516189c13649f186a6039c256810b05820f0483d923b1d260fb46fd8339067618fc4c3805709fa302c056920e92932dc405c459981ce12b408582c1246a11948cb87570a861b3c3ac8f4d1dd61d5478184990192039c256810b05820b748e7820f0b3225244f6c0dd13da3d6c1d28047230527b64f889ed24763a3e3028eb4929311948cb87570a861b3c3ac8f4d0eaa3c0c07384ad02160b044a4827b1eb60e9489c808d0d4e3a3c14783ed1bf60ee487d804512f9252623291970eae150c36780e7095a042c16080dd0d4e3a3c14783ed1bf60ee487d92371291491e20b8415044d421634284352109491634e86231eda19442ac8290a4873bfc8cb4f738ab23dca920c46504fa40f220ec351083948fe72681d723f90dc61d5837084ff011413f50038d46400a91eceff1d7e3cbc23c8f8089471194251523b88da3cca91cc465227140ae03e820503fe0152136c7ad04e209b40a3902a84ff09fc05c407781321d847b287591e9a01dc05c523780c60fb43aa8e69013248cc23c80e8a46b1a9c1458e8ea467119404c87611eca1d647a6804500ee38927d5c7331cd2018c07780ed086e3eaa918c09901dd16662d08599234d48be23291968b33123c1fe8fb10b320d3472b8585077e14142f751a7894e0eac1fe91a71f613c2e78584b68aa30bbc902875c8a8f15442a384eaa45b1624879473f88261cfa915c3f7096d48a61f68a28a44f0fcc1fb8a2ea44b381c6a581bd1add488e24c8eb4a4430fb41e443dd87560f7290fc663243b12648cb8e519ca219e220ec4970839486e1d591a707c1486633192178afe19e290ac20703f626428c0c3f707da27ba84ec3ed23012a5620884a707560ff42cc909c9283129c4a0447d8e6639a4240847d15293ed67da80e8a23f0eac88f5213894e0eac1fe85991c8616142c18d72a423030c4d680e900be018c7d389f09ec70fcc0238f629357018c4d5520f9bf60ce46df520d86a61bdc211520b87760edc1ec5205829207c28ffd1ff2409482629e8355240f1c943b5520587da269a901c063135148063d68270a3ff10dc1e6407780ee02ca2e4c57f03fe17228fec3ab07f23f82383c70703d547ee06189ad22a227ba8fcc04700f512c636e8e6908a21d5425883c8a30729241a98a56a13b42748c14d7389d6395c6b951f78c5e0b9c34c51f58eaa3a828f9c06323e303a4844c6dd1cd211443aa90888f0b0eac3c251ef8436022a8f6c1330b1207b28f5c36f08b147a67a68f6aa3cf04fc0d150e9819243a28f2c1bf1895478e61981531889478601e81aaa3bf07f418751dd8f2a0c3a1b1c51306c5476e38986f2a15f0b2485751d99fe61c728ebc09d059a03ba8eac11d023209ca862c2d12189474e16482d1142547461838c58a39f047408d82b4a39b142c2848f1c8e771cec37080e8a39715fc64251c985a610c28e3c4d90b0d0fc68e383f107ca28628e3ca0b07d628428e2c4e50b0d470e02489b29dbb126c76e4033806a00ca218c499086144e624c9138a38300ac00951bf859a46f604e8934a25704fc89551bb87e601f28dcc201161d46de1b08428a36b19ac8ca51b38e3e0c3a8d8c207061d3f3e0618fcea35f07ec1874f579eae0c4a8d6c57f0ce903ae79480eaa35704fc31782fd04e146a67d4804ea34f111c24a51a586b60e7a8d1ce1306a5468617b9018a2370fec88d8fb0a33f3c2c8cb519d87f6130a8cdc1951cf146661b0910c9c27384c7a34579875a06dc2bc519789323e1a8cac59f22e9464e04c8ecea3231ccc4d3518f83fa43ca8c6c5ab22e91e963c587a48407080c189515d8c5e0bcc8ae50cf85b2433a8c5c59f0b5629628c4c2ef027e08340f851878c5e0bcc7f743ff88de0ffc2605185840e0c4a75cceb901dd460e72b8494a303))))) (q (q (q (ReplayFast.packedGroup 6 0x12041e7868d0d0d417e0838c5aa06719ac349502d81220d5a815c4e1045140461bf8354a007489c51683f5147d3fa61678fd39266445a7e2c2c706193ed6238869f09893eae1038ef5207d3e5e1688f3e9f1f025c22a913a80cf019c1b84f678d42188c81949a7934e40ea2a9c5530a963cf27a9c7331cd2480a39dcea1096e11d439d49a980c639a43998fab058a1a642c489a89e830fb47d587551f891eae03b84ad01ce042c350862320661eaa798c4992431398e309846d1cc53c867a090e29ddf012c7c74b6f85063aaa47fd0c511fd287e1759002942b18ac79848a385de40b23d5c07701ce12b40858465143e1eac734875516de285423986230d420bac34c8695091e199c25b83e307ee229c45182b706ba426c1df4e518f42108a50ac6230d4228525b7c7ab1cd21d5450f80770c46039c256810b0d42119450a8a19096d285603183ed20ba42223d5ca1f00ee188c07384ad02161a8404c826d142a11cc3d580c3135a438c07482c500c61a6434a866716de0fdc8c088a711460adc14585530cb12dbe07384ad021601dc3508623143e09b450a84730f56438c16286990132030c07480630d2a199c24c8ea10eae3bac5b7828b1eba19642a98e51067e037c1a986149ca30a2c31186a10d321a543338d9b83a202825b7c499135a01dc07384ad02160c1441d91fb10720adc90c8fe907891eae31186a10f55285650f80770c46039c256810b0d42026413687ab0186438c07482c500c6038450a8a1987ee0fcc5234a15895a103424c8ea10eae3bac50a8047209a13f413a8eee942b12645239219135d1eae3d58a1505d6286434c84990b123a843ad878b0cf6266252bc0471ea5287e07384ad021601dc50dc6230d4244fa50ac09900c603a40778479058a3a8434c87550b124642406c80d0d3125561428e2487e30d6c1a9846b011a024c5b6905f0165084621a868680ef084403b83f1218e030c04c8fd312aa38a43aa8e6901d2018c02f8e4d14ae125c4d3c7571dd640524aaca631c5e1d5473480e900be018c7268a5c8daf12648a0919687e3084403b90c70dae0fc423284b70eae150c4aa821100ee431c36b809908ca12dc3ac8f4d0eae3bac9314955808e1b3c52646d787ee0fcc52943f181320fc423284b70eb23d343ab8eeb08ca026436b80b3011a48ec30284991e211b5e02384990cc6485c4db43f188ca12dc3ac8f4d0eae3bac9328a5280ef084413683f100ee289c71487570a863f4c3678a20896715741d043618bfe185203bcfd301ce12b4085826d094601dc1fb87ab10d221944eb8a1f1c9a47f414586271c5e16243aa8685058a12ca03bc4a308ca02647e980e7095a042c13684b70eaa39a478183611c9a47f402f858901d2120433f86170eaa39a404c8e4d00be03bc16280e908f20fe41b491fd08ca11cc03b9233007a0e741d1834b0aba250c3f7828b09670794900436184da128c23284b70eaa269c3ac8f4d0e6639a404c83611356285436b803d008a12ca1b0c4651432018c91b807712b600f41b047ab87ee0fb450c44b386c225521f8c21104da2dbc7dc87591e9a0fc42598a211426026423287aa93a301144a944b38cbe0264232826d04222dbc7dc87591e9a0fc43ab854322f6011c07384ad02161d543a98d9b0c4e0a2c4e88a1b07561d847b28f7d1e0601dc02f84b3070e14d4790809908ca011c059826d16de02447284f2185c6459480844b386ca10d425983e09ca3011c8158a1e9b3702644e991431fcd286e232809916de3ee43ac8f4d142a1eac50543f184da08445b78fb90eb23d343ab8eeb07e2289c509809908ca011c4a491ad13410fc61368b6f1f721d543a980e7095a042c50d83f096df0fdc1f98a1094370eac23280990eb23d347be826d1436011c0598077011a017c87d8351070a0d941dc83da94371d5c7758a110932197c90b89968f37126472843f1813212b420683f1134e0a2c31389d114161e6c171916500ad27463998e6913563e5c50849a78e6639a44eb89ab13a110761428f66842308443aa922e8423039c256810b1cd2084420e9105134e40d404c9210934f269c71792551499269e06187591e9a02647da80c301321194074806314921eac52b441d842209b45b7911f083a38bc50a877d88ca366a20ec40701ce12b408585570e6639a43538099083a1d4c50d83ed0efa269a20ec4650eb23d343ab8543083a09d4147828b017201144a1441d88e6155c353880f0ca6114c3138605073610744e94b6f842209b45b78e2f24aa28325b7c26d01ce12b4085821124ae0ff41d580e108ca02643538f2107e6011c7b1807716de09d402f805707b6156476dc4411db5495e92b8fb90eae150c3998e69013245ec7cb80471fce28528bdc6cf1419084673480e7095a042c8bd8211018648bc9338fa700be026407452679cd244143ac8f4d0eae3bac061809908ca03a40318a4924cb011c931c49912923c428bdc46d0d4e101c2ab835b073e0e6c22980310cb20a3c026421181ce12b4085826d04220ff40708f2107e645ea790ca130ea63c828bdc6a71bf53c863538f21139d084613692571f7209b492b917b01ce12b4085875704223bac06f9261a4761814911525f88f23ad28bdc7331cd2284c8bd8a1a8423495c3538210a4af0fb41f98a0a84231d4c3ac8f4d0eae3bac04c84650422) (ReplayFast.packedGroup 6 0x27d476489fd07e22642423c94d257a275c05989e1108e21241418f1513f2041c47e80991d9e27d44c883f113fa0bdc7d943f1929a041c47e80990166278489887191e9a109c4f488471df210b420283f09d733ae47cb4f158166278414189efa45e1d8438f91311321253605989e113de27e491787610e3e493c4238849129a09d4965494da49e4af44eb8f15223602cc4f7924f259e253495e89d7108e2124222845723f2011c4f4855d0cb21aac17c9078a3f302cc4f082831625446e05989e113de27e491787591e9a00f488d809708ca0a0c05c511ba49e4af478a89d693df4b1c92792bd13ae02cc4f0884710924b2432f9215061e1c5438d8f030d8e1a0c2c4911b171e27bc4f483e9223a017c8fc524f8166278447e8991242a4b144fc84711f6a130c4fe83e307f60b4492789eea58b02cc4f092bd13ae126491787610e3e46bc16292c4a2ff45fc05851779e9a45da967c0b313c2080496789f9050e011418987170e32150c7a680b1011a4b4436789f4a5a3054405989e104020a1c8838213052204b4667812113214b3e05989e1040248bc3b0871f24a54b1616889fd0cd6188c34d91a70b5627ba95ec0b313c2198c4238849257a23f406292c513f212643cc89f508da4b449678f110c0a3ccc232808d0126465c3ac87611e9a1c7c05a830d25a7025c1628fc2a5a302cc14189e0a59f1e9c966ceff245d4b2e18692c9858a41e2962d2bd11fa041c96292c79f6a27f2962c0b313c20a4c95e88fd0506041c062866305960c3471a8719087210b47a680b5011a0b0c07246c98d921c7295ec0b316de27828f8cf110f3a1e9c7348eff1dce10bc8cb40b3a57a02cc16292c111fa10c406182dd13ad46060618430816702cc4fe86230d421a642d5918081674b0447e80b302121eac4fc40b3a58223f405982c113ae030c16b843119361aa44fc40b3a57a4b0447e809908ca12648cb8ecb0eb2275c7a69057011a44e40598275008a0cf4105894ca3034b0447e89ef00c6026475e82e124f227e44eb858908ca460406191f0a587133c29086150ca14b064248847257f0ba40829078a57b3af44fc52bb88e60e8a95cc11d023209a2808c4f320214ade066866b05f20aea0d9c51b0aca06ca265c6ed1d1239ac26587708a4711342208455088e148c0cf838f0abd1bc63788138a56b0c04034869b091e124c1f0845502054ace75990e10cad44ae7df81df20d91c1e09f912b0b3e1c1a7bdcf7b1f0d4ac6254866b092a0bdc3358449248e3fbc0e582bea55f047408d82bea55b1054114457d818a15f2955d133000e07e40ff8966a38f133c8e341ed8232046c0f6505188ce411a29bc53700a92c9e2af8627164d38c68288e311bea16c46fb50519bf237fc2de8e04a09f4aac828904f1a614aae6688cfd037a331a954cdc91a0605546954f999f322fea6cacd95046208ec66d4d9599ce08d46ca4f999f32371a953c0851ac20b6c11440f186ce0fa403180f0a54b0fbc7a952a3802a13c41bf841b06ae4a86903853ea53f0a84114529d9baa03921a1c2e906851c4633280c305ae1c4294dc2d70861406e350901aa5330834749901c9fe710b47f9529789320b442198f96a52b0a348d54fc185060c4a201c4031f814a4e3118ec98d3e3b22948cfc709d50f761fd83dca51f0bd46ea528d820e24f2945c6a50f2547662388793820e131220fc7930cce107a7e2c49908ca47647e2528985fa3eca101c28104054a1e0f28b4a88671c5421987951e061d8e2168762a0bf029482f525d85f64972942ce091a0606fc6a64f0b85061194785830ca05f40bc34d528385a21a1479351bd84ee46f2940c58509d549fe2808652899b0d24266527d9916474463e527b85ba06e23b3c7670ee149e63118698a4ef2ec464b823d18f942e62b190b8a4eb0df41aa5273846608dc618527199160a546254b459d8230ca01bcb45029e00dc22c526f945a0fa451a526da4da2f24680823719b549b69368bef046a3042936c23f046636b2935c5b5219149a62d990c8a4cf1bcc37d81b3827200140d952659932326c18b8c689f8b09f47e2504784fa411a931c46f0981109e2338426a0c30ba4830525d814a01a492bc0c5020545f60318f5322f93b360488ecd0d9d422612f822297f32fe411c82331b412fe6602822d17f1344e0ab81691a253b065df823318f538566818c13046636ba6cfcb5d06fe37ca03ccd9f00f136267608f4a8f1f1e3c8444d839c2a36242db8d829c2b16ec2dc8e14a46f17fc1124dd581ba3752919c4ef0a320e042de853ca42313cc3b2920386aa480639286eea05b13fc392902c9c7f308c0dd8c4a886f03343358e3f1e6d02ae233843701560e1a85dc15b217547ee2ba81b8a32336b4680822d1b8d28661f68a18a2f712ac062873e8533189c146829887971ccc78183caa2cb0a0c767502985ce18bc350846d2051450e23884c0a28315b42b482baa27f43ec30a513b80a60a44313864d1d6143166678ced02be32ea844cc1d184205d46154bc7978e08dc6784e2b818a03fa3c7c78f02d6059c641478f98c205bc62b442b8f0e1e3c3998eff1d4212dc23a842b078d305e60b8ddb0472342239dc411082a1852346c3f323f11a1e16f8dd520ad11fe317869a87970f341e584351c550f3e1f68f530eaa497439d40ed81de03b421b843908fe)) (q (ReplayFast.packedGroup 6 0x425613e8f428f2f11c43528796a0230fbc8084fff9ffe42fa842cf030e66162c1f7908498df0a2c1a249b598fe31ba4d7cebd000d03b62c589a300c603b24c4cb8f1312397c4da4989971e3af4003898911d23ed44db847109860f8c1fd9011135d26267da8ebd000e2e3c10389b708e2130c1f183fb135e162c8bb8997127a425413e8988a2ef197c1658932a12b24f488e898900be0b3c1e58f42a0a7075c0ea8e2aa023026403182d1134603ba499c9330d0539de73b87649fff39dc5f94e9d814a189c74e4fa185063e827acc4671eb114ae03183e906ce026429584268e8b119c02387449def189431085f51ffe17ca0f7cef703dd3f9613d8c6a9f9300648084f4f801a00440548d8c9c9f183c04886cf04f6414a719c27d1a3345dc21345538c4611cc2a986589a1b34640b58d0c9b370a0c7664c3f983205ac61f4ce3882e1044246912899030bf417582909893026c2134b7988ca09fe04d827e943f2a544df46c585da287c1c584931fc91ab61638e328b97011c36284268a733d3c82344cd8a02172c2c343638ace173c7e8411f823e2de461183630586133461380db150e2a1429c82a31cdd14e608f8b79184614e462480e3174a08bc60f4363823e2de46118363037a1ab460e4c4fa29e18bc6cd4c478a32058c6714b798a7213345bc857119023a4c65080e3047a2eca5bcc4cd0ae2323229cc4cd06c606f408f85391846323462c818f025914e629c8e911cf2144c727453996f230746138539077230a229ccc47161614e488a8c188a5f1164133852e8a73066c194872f04264b542de84ef0ac6313c3b4853918bb0ddc02b45398a3214e2627cb75004e146402c86ed1d121d3c09e81b5189e38e46174c4f8526167c0ea8c250202430416982c71229311e2de84ef070201bc5ba8c47039e306462681d7185d313628b853d257a1da2623c16525452de66238e7b0ae23172266c363037a047c5bc84cd189a311c73d877b18c1311e60e8c2b065206746238212989b133408f8c4d189230ac6278351174a08bc60f8c350a06320e2ff913e989f038c5bc4c4d899a2de43bd80e31d2632b4641823d176d311e2f38c3289ef1d3c2c844cd96f20d8c0de811f099a0ddc1bf80e309ee311c73c818f032a2c3a623cc1d1616066c02b44f7899a0dfc1b181bd023e13dc5d28b0519862eaa27bc11f09ee13341bf8b0b06f631246148a87150a0ddc5bc8c35045e307c2ff80db0762125415182290012013a61ac23d186113de266837f06c606f474984f71f9213dc661823d162513de6338cc3163d13361b181bd023e30d42668e791839133661a8e79023e2de42668c1909f2074461784f7188e0d5227bc5170b621ca427b46ad866230ca266c11f099a306c58544cd989a146408f8363186a14d45bc872f16ea13e42b180e3174a009c02c81330692044c26683550bee1c8c37686ad1cd604f403f8081212a091c1134c4d823e2de4623c01d254130d65bc8363023e311c00c801d254231340de8191186931360de8c4d161d311e5bc8363037a047c627851923f2307461b817d188d47e6627851916f247e40c7817b18763a4c621823d242147e608f8c4f0a32145c8fc52a3839e3062950c0e3174948460718ba6a3f330640e88c2e989f054427c92a106a9313660e8195188f3a4c62b80e318ce08f45d54c3596162c3c0c78b131d26038c58f823d16092de61b181bd023e308c62c8b790322064c0bd8b15192230f460dc37f003248425bcc11f1cf2308a586c5eb042513de3b7853886c7047c60d8e791896054427b8c4d023e306c1b18e9321fa330c0bd8c53189e2c3461a851925464b1a1b1c11f183613dc62684f906c60ddc0a88c471d26314c7488507189e16fc2a0876b0e4a4b1c5b4c01d16d113de08f857118350d8e08f8c1b06c62de40c78c4b1d26314c07184f696f3047c73c8c1a89ef47e45d44363823e306c73c8c4b01c6047c60d8b79161a2ea427b8c4d13e20d8a27bc11f1836311c7498c5309ee4b64394876f23f205440be8197186a313c28c837f0b7e14f296cc015023e306c7498c5309ee2da41bf877b189d2de608f8c1b21be313c27792d9188e16fc73c815102fe30d428c853b0ed21bb48568fdd16f14b6608f8cc318354b5e0ac92c8a5ab00b40264ceb82b214640138ceaa5a3067c1c98056a59f1464671c0270de1047e0df857b23ca338c08f92c699c706fc6718c530c863152671c57b23ca038c11f8ce2a5970a8c161411f823e08e4624cc21037e3122671cce3175147968f28c92a05b40b43b552c98a321bc2963c0e317514b162298650a57b1bb43b2524f8a324a828fcc23d189146ee0c78652a237481c2a04e3f9c7e3162834c377009d3f2611e8c569bbf377c6f34f6188c23b72793c2d10d09268e37087b70dba114403189a29e2b11cc313828d20253b2627f83570e571cac09349fd85a21a147a149f9885a02e24fac2d1220a3c9a4f7c36707d20f324f4c6231ec1107e311869d083e19424f0d19f061d275e16682d3140d26463118fc887bf0ac41ef480da0d220324a6c04f09f923f63548471098921262c48682908f10e47dd407980f23a821f8c047237502ce4238275129a02cc4f08849020e0fc447e86170c46026477c89fc909302cc4f0884704ea27bc4fc43f1908e09d44a692bd13ae041c47e80991d9e) (q (ReplayFast.packedGroup 6 0x342398d8d012e1c9c169804d074214d4380858901e609d432284230b8e3b3c45c45c788ca0fb4714842b0eb2171c7a68205016a02443fd4701802200348fb869905da02a2079c2110c4612a42398d8d0d421c9c1a6834b001a0b4c02683a10a6a08a4078858905d6025c1f6829301e61c043f087bf040a10ac2e3470188ca0fb406191f281e70fb427184dd001a4bcc0a780f310023ff405940f38856171c0fa80f3037207a2169c473101d03c61088623068e0344149822909ce0044006887d0d4203c4176906524f2124c169822b0e0211cc3e3804d101f0a3c80947c788e621141a5834d09ba00341d0855d0ffe053c0228b2f16c6094c5a3472788e60d2c1a6880f0aae0a3c96a83a08e030d1c10880d110fa08a4006804f11220fa402386dd94361c02169c28b202d03c63508623095241743ee80990186018c07486dd0f161144078828b13de224423990351e2a196446287ff0a6a0fbc39340f18fba026406188451e9e0b4c23980f111211b6e17292c0842308a4068834710aa1994149834b09c6139c33888ab10fa1f1c24d917b11661f7423684250132018c6cb8fcf011a211436d8f4d1eb2224481a88c507de08424d3c46714ad1f1e1a380d110fa1f1c172870b10891f1e1a380d110fa08a4006806b0fba0b5c0318d971f9e211437087b705c61f1c5cf48ab86960fb424c8ecb1d421d5c775917b134e3c443ec8605221d215646483ed0526138c27384990ce23a843aa8e6922f61f9441dc0c322a11f5e5e88bc5046208d45e347c785ae1a9c765885511891ee631186a120b518661a7841301b212522c6c6150ca510c63509278881708e4635440983aa1a521a3c0d108123af414983470f9d102606180e701a208a4006806300d6196c75e888501320fbc33190090422222434f879f009e21c40238b0284231b843db86dd08a2162c16b821107990f9634f86a511990d1e23884ab082603143c9869f157d09ae205902681a3102411488ab19e20b2c068826b018610c43eb426b84d60a1c13a86631e8a1f1c16583470f721f743df8465232e03d425787550eb21d8421c861b0c3218147818f7d1e9a1c7c716868310aa0c3c3e9858d0fc207d41f2813f0ab24782135c2cb0cc63aac1868e350fba1c74216924281a3104c1498409094a08a455f8471115633c41a584e309ba41545b787d90cb610942d687e101a2036413547c78022003441d87c70c2e38ea32dc4710cb533c65b787e49157139c204829309c619c48bd48a7851a08347b9489f88e64bca1f2c36707ca3dc405c838509e60a1c7cd489d81363fe47bb4875851a3a7242ac6650b161a0a3cdc8c9109a02943d4440996de188c204834b10aa1f743cd8fb5012e45943ec80dd220d2156331834b08ca12648cb87571dd63c44302910f1ec21f6241dc011001a02a43cd883b0f8e3f143ee483b8592030c755843104fa21123ebcb6f0fb91c160238701881a13f21c5c62307151026114905508110e2e34e838a88131c048ec8701081222cc88986231f8a465c41e8755014a4bb475482ff0e6611cc249914f111a040c2c483e51f5d1c0620486230d3a1a7c45c88b322263f148cb883d0ec24bb438f864d1d3a080c3fd440988da1024382869f0c4611b497684a91b1a025c1a5834f0826023438047058952188c2368d8d012e4bb4204808d08da0d2c1a784130f261c06062910f092a181432e8701108a11941418f51232d1c0613e82c71dc6085c38087050e1a1e8c76f829a88130d2c2124229881222ac44f869f094a11c43118cf110aa08a443a87930fad2066252910a8faf2dbc3eb47a98c4e1e6a204c65f08123d8444e4409913e0d2c1a7910d0c0a1ea433a857b077e102440c91ad114d1ea644f8469045221d43ce87a91e061c7c88b883b0c4e4bb47cb87d6a11711b43138d8c913f422c455822910ea227c23291970eaa3c0c88b883b0ec21c7c3ab85430d9e3e5c44e87d708da4bca845c89f2116215489cc66b0952442e064873ea117188c114887508ca422c3eb86631f8a20ec976846d1dba2272845c22916de21d2678c93b1f963d3a601c0c906052fde32f879897a32f14885822f046633c23cdc4a508e23632114c79b213a1354273879b0c2a2274307809104523a445e84229a11620ec145879b113a183c26a84e70c2a0244601801117ee30441608228a1171e6c800889ca063024404d827b2061313e8f28c228f370044273879b044e20ec75e889f0696313c42a92f104f6119488790fb011a44e43eb82df020a422c77d479b9d7a227c627885505c222ac32f92f1093248d44538f2f0f3615fc40c4c4f9d7a227c2368c4f1156431c3eb870b10764bce31392ec989f0044273829304524bc43508c4f1e2e20ea627c6a109ce0a2c1738c4f067d4bc61a592ef81c643ea976c4ab014a3632975c48b090e11627b8c4631ee14ba609f8212a5cf0b24513474581321d12972ce9f1e592da6278837f16d14b8e238869f0ca14b860ef833e934f12644d352df811a4b7604d8f06a5b73bfc7dc47b1a32e10b47dd470b9eee1ec438582d50c3a3b4a96cc09b1c654b1e89a85c49e87081c16790851e853ac6758804ca54705546ae52a1876212523cbc627051a1e5a929c491077d154e173862f05161a842a986949da7026c10b8ed2a423188c7f751f98402494a8bbc69d22e5) (ReplayFast.packedGroup 6 0x11c3f98f1510a509ae3238079015203fc114800d04d616bc05e806b00c600341f284051136013c0238afd097e2c0a1f2c34b069e138c26a8587077d09ae1f2893b119a09ac3cb889b10060a1c295464785a201e405487a9012e08a40318eb8829f1c547cb40a980f203441148011001a02a4415865b227a02f4808884c81db0fbc07640bda52601e2054c07901fe0344054814f10da0b342528413222e1ed475f8abf017a3a920a7c471094a188c7a740a980f24a4c03c8471094a03fc008800d241e02a47a7827d00f211c425280ff04520d2c0069001117a441c88686330c8e131403580df00c62e4203cc07901a221840a791391191053e03c80ff0fba08a40a78727118a0fbc95287870cf62082393c0790e4e21f4068886105ba01e4393887d01a2218407f87dd04520034035806305821a9c0068b5f246a0a3c422804d0ffe0b640228b00829f01e4393887d01a2218407f8229001a16242c588c505ba053c107806b03e11c9e03c80ff0fba0d2c38388b321f6023404c82831f2e3be438c842d23d11c1e32f8f608e030fbc4d140ff81fe01e438080d110c21c1c25988c90cbe1c9c90788448e4f12ac97980a52116116c76e88b28e0f01e438080ff060a08a427184dd118a0fbc38388c90d5616b42c587051c32211444f840c8e0f01e438080d122722182380c10701fe01e438087071f6a1e6c13e809b040e0c4c38c8f4d084e2e3c44d47078e0211c41f287928e0319f423892f30452138c26e87010b5e16b40068b8f009e162c58e8047106e1c1613e8f428e0319f41828e5f0e0103fe07f8ebd0d8a11c497980d104522144417888507de206432e866b11121b742c587b30f1619ec00346c588e24a2a07fc07910fa041403c80d110c20b84464822901fe162c38240ff85be033407f805f05c2232441086c50e0b231416083428d8b0fbc1e5849e8d47017c1e591f48d1b05d40b78b228b8f04fc14690fe874311cc1d0414f8d4e137400682c116be48d4147814e893f1e1c33d43438d4e0d0a03cc22907da0d2c23285c70d4645ec03c846d1e3a12dc302865d0e4e1d5a03cc5c700f2119411483ed0d8a127c17280a51696017c25b82990ec23d9434691330fee07e4003449f84520d9c03c85c7093e49543ab85432272119400887050e0e1b3c41e47078eb23d343aa809b084e1c1c13e840f10f11c1e04d827d0e8e18744444705819a0b0408291288d8b0fb4446925120751a8e03c85c708e61b1497986a308ca08a41f684ad09c6135489c917b020a197435584b70eaa3c0c2c380e10e0e1c1470447078166233477e88848e0b1c1436e857f104d1c162bf88068e0302cc466920f11091a8e2e384730d8a01e41a584e309ba135489c85ad0b0e1a8c07187051e3a3a4464a88230e02313c16f8efb039241c2382c079213a1a8a380c4ad0d563262351d17b227212b41a584e709aa415c87d906b0d560a8c30a8bbf18f608dc65b45c7801a01ac11483ed00f212b489c86a3009e1c04382840d1fe2171a382c46507da1c1403183cf15fa162402387bf113612647229189106d1c163e987c3008e2c5c59086a70bd61f3c0fd8b0e8e0300340278079227208a41f684ad04da042c3e982c1008e1c043538b5c8e031f9411484e309ba16b420687e10b162daa351c079227208a41f686c50d4609b43f287e10b1610ac89c826d0fca162c1f6867b0f851a8e271807922721b14064800d00d608a41a7841309aa171c03183cf14da208c24a85871706047c1528b7e8b8f0fb43f287e10f86162c215867a868f0a0c058407981a208a41f6834710d2171c4298fb90eaa1d647348f4d0e021f2c03183cf01321a8c804885108f2081c03c470188ca11cc1a5834d25e620ac5bc87f30aba0e8401e83a48dbb162c30e867e8b8f12b41148377081a0ddc1f6800d008e25321a3c0d10452104c00686c510a6171c428804f008e1b7425580c5020a0d1c55f46dd81a208a4006806b0f96018c3d58afc8b8f202c362885303f6171c3be87550e6639a41b383ed1f9a1b7406287ca8dbb118c1f688110f961d643b08f4d1eca3d64823868d012e3f5c41545c78696171a362c407204d1a8e2c4858b0f7221b22e3c08d21f6024442c44b38c461a747e543478d461b12169c6650596162c499422b814a495a108c2fd0c5e083438340f39a9a35c40de8e0881e33a4c88640d181a20d1c10880f101e61264115822907da3a843aa8e6905a620bc4d687cf071608a4068821101e603c424c83ed1d421d54734834704560b4c00684b308e6013c38288708967126475087591e9a11942e3834b069a00f402384b310e1171e1d2882e85a70a348d58e9d012e1f3c0619008845708a41f68ea10ec23d94006804d0fee0114761882f09fa45dc442840d040a11cc03d92f300c61f3a079c2d3001a03cc02782110d4208a407883ed068e0a4c27380110b8e0a3c50d82eb23561b74206822b008e20dc7078dd3049236ca2e3c00d009e08a41f687bf0db90b4e07982110d42188c26e84d5088a171c32c82d30e011efe02380450ff10b4e1a3821101e203cc31186a10b8e111432c8ee50c0a0034027822907da15641698e290eae198c393c4991dc11c0650d855e8b8f025c079822901e20fb413a828f0932389482687f885a7103449c889681e70844350822901e2188c254834b069a)))) (q (q (ReplayFast.packedGroup 6 0x370c0e08ce69d0b08543884e539ca6322a707ce0f1ae20c8c6f34e0f864e383a729cc99064a316244dc2c7042e226c1854e258596368a44dc89b053536ce6d9903e8b270bfc2c98ea89c3f0ce46454e0f8676358a6f2c5832501376e9078a62906f141c41b43e187c201e26e9d2db0f4d372e311869a9b7335c419c8c589b67081c8d9461b840e3bd2060c2c9230102fe162899080470a0c75d401581320b4432f8f970c12183414187150e2e1c6471a8ebb1cd23c9c7758f4d085a186c05f80c1246227b44a48f6b0ac2008c00a8f929b4711948cb87610e3e3cfa6d0cefd04fa3ada6c6c201050e01146afc30f1c6a1c6421c842d1efd1a1e34382c105be473a395c72b0f712cb627284d71659355e08e811724d934ee141827b128933962328f7a8e7f01e4253873e9863314c61881bb18cd2c0e69d8cf895772c0c6d08ce5047636e2558c23f1aad29e653c8ab1046e2aea559cab314f608dc55e4d5d986631ec91b8e4719e732dc11f8bbe96072c0c67982351bb5110e22084430a65354e67881ea9a77350c0dd8d669a5f35348b78d7087b30d341a783d900f1344610b8fe49a1b11049624d09a1e217b242acce71a7206ec6ac452d8a5a2152678c5a100f243aa677cd5917ca08bc6a94bd397a62f0a676c05518d23114665815f1d1632ba665d1e318d12fe66658c1719ad2f5e5fc8bd698df0b8c6374cdda572212a66cc11f19092f5e5eb8cce99a7047c6288cd318c5314608f8c5099a706ec6164cb9a1be32e2662c17f1cf132fe7498f1c98b732e462d8e93192d32e67498652992f189c7728270982f06ec0de8d0697f334ec66281bd19dd2f4e5e081bd179d268e5fc89a317a53016313827097e317fc0504be3a3f612525ecc23f17c606ec5ec4bcb982e2f2c11d823d17a52f2e602823f19e523665e588d917e12f2e116822f1795316e0c08e8a97cf089427081b897bb06fc5f34bd79abe34ba5e0cbdd17ae07045e04c2581920aea316c5a70c5a492a603c04711ad2f461fb8e531c512e165e38b8515561bdc5cf4b85970a2f1e63e8c6d045a08c464b812f18452f1626b84e90c292ec63c385c497470ad474282ba973f31f4611823917612e165bd812f24ed2dee8b184d302552dae1fb904496c736ec67a8b63047608e46f286f7180d2d8e6dd8cf5045a368a5afc6230d292d365a6816d02e6334a5a6cd5d02d233b25a3c66b057d2c8e18787150e3a1ec67818eff0f612c762d985bb18c52c0e11682311a112c0660c8c2504a6307a57ec0df18b51e5606182c90f2a0c32561c0a505f63f0a55fc4490ade38f24cac32d065631a21c2c4671efa3d344ca8384951316c486446d38b621b4a536ca6d00e201cc57e4a6d961e01bc5bd4a5789ea05c470f48cf80f2233c2d64a15969e2cc414a8b428fcf199c33482b70fcd25364a68c9a935b49c463649ab9bce26ac6d745938cce19a42c987e693570a546a649a399e608bc67246f18a3213d43784897912e2caa473c46d11ce184c32842898512407a4bbc28922a925366e5832b1bcd251e06191c891cf14142818f1c91b308e466e48cd858e379a464c4ef0ac2239c29d48c58c4611c47fa85030cb1225e44b8d22917b184c7a548ab8c8636ba44fc13f051a028244dc70d0e29225e0b88cbc911b105c95648899d6e3c7a438d1011f7521b633282cb061a38d47f9871c90d317bc3554861928e25dc16c88d890b3057c8544855834a058c02a46bf8a2e13c40ba86be90a7146c7464851882a10442924823832a01323bcc8231585132639487790ede132429e484da40e14f241ec1971d1520de2888656905f13d40ac85190a7920ae264853a9047038454448198826105c8e04811887a4532407c51b0d7620368ed85908177118405d48038a121cea400c41109290f4e253844707a612523ffcf9904b62f2411d8c108ff736548c842ad855e0ab23fcc37b0d811fde146822486af0dfc1ab47f3824225fa219c2d1086510de17c84368fcb119c7b146c1803e1b0205ec46701791f8600f8ec88fbb13e493a47b989fe1ee23ecc1bd21711f4e31192e2899b159c26645519f0601e20f6c1ed0aa1053695c814c8f9f0fbc4d547cb893640523e3c4651ed51efe16890ce8f73007c1ac47b5880e1a9c78047a9818612648ee47a5840e46fc18884790e3a3bfc81f479b829209c2393c66d14291b0627f8f55024d1a2627d8e1e82c71b0434490c502b6058c66946c18d8234340b3816f1a211b0665d8cb902ea32fa344c15302b24a8a323cb4d02ae33ca215c25319b103f62558495089603f2205c4e109a218521f2c4fb17e509ae119840a81ab035422b8f36845316ac95a40ff860216ac034880d256a1a2481740d187d610ac92440bd87d22042054c413157d01e603c8ebd015203fc06887cb00f208a4271865b017a13742d687e50fc21f3c2c583ef04d61f8427184d50f86161c2bf80e31c0909ae1a591070fb21f0c24d857f231e1e944f640a9815209ac32383e5017a2222323c67d015201e407f822909c6137400683e50c8e1a9444285ad0b1601ac03183ef1709191e1f282290152018c00680ff00d601e432d867d0452138c26e88850b5a162c5d143e59d7a01e2135c0a900f2034475e8850815301e406882290152191c135886d07ca45dc43443e58d3e189c03183ef040e26a4360807b008a) (ReplayFast.packedGroup 6 0x68c7048e0309de35c42df805b070e03cc0ee81e31a562e7428ec15f259d0e1e2778d710b7e3314695815f0a3210ec6a68387032a01521c3c1e100b9016e7048e0309de35c42df8e0b0bda3314695805b01e6466c6b88d2b1c06057c08b8387259e2e721c3cdc91ae22bd457c802b03be4b846f38f01110a093472a80130166387c950821b23f5016e0af851709de16fc02d8a8884a3000c86f81a2800b0e5c29740039a0635c40018e0302d600147048dfb0b82070427d82511a5614641c380711c1613265ce81e31a9a10ee2b1903724cd09466818d710006380c0b580051c1237ec0d181c1087601540c4807104a2017221dcd711c0605ac6fd85c1038213ec70592690a2e016e74d8776800738246b880051bf6170468181c109f6016c6958153070e382c0388b9d03c635342b185810ee61ddc74486e72196000c344438782a6070427d92690ee61ddc37686e721560004344405b8346063402d424f8ac639c43ec405b834635c4002872f0053453c6fd40059c1235c468181c109f6068c1dc8df3003e001470185bf02d61a2437586bd0ea220aa002cd03003e38246b881c109f62bcc57b8535049e34ac0a986890d821cac37186eb08be1bb474486bd24d6382c1c38d4d00aa432c01481a1000a016c6e4438787c600f45798af703c62e7401390ad005204d428e83870e5a1d1c12a81e11bcd093e017818d21a506c688d8fc88347068c6b881b116b9068e70481a31ae2093c0798b5d21fe2d741dc8df30876382c0ee8d2b18361dec701443b9be613e45ae877b1c0605dc1accd9f1f92481c859424f96ba35c412790fe84a3079c5ce424f9c12068c5ae8d71077237cc27c877b1c0616fc0bb8d9f09923f2202ecd711e020cfc003405b89f21b8c37486ed1d121ca409a90cb0ebe0d64128824f00b6017424d86630875068e5ae81a31ae206c61dd90fe834735c47048d0309f607045ae801702d21a2437586bd24d6382c8408d031ae207045ae816900aa005c34486e31d121bb40f181e51a9a34ac0d18563004a0a3c0d88135000e079c46645d39c7244aa297c5d31f150e5682586e30dda3a240d98e371a562e740c69120871b407c5ce426784ce1162028d2d500a20e341ca852ea29f01c45ce514d8ea2150289ec1511cf142ce2d890b2a2131434884512b839e2e7288ec37b06a93e2e29081991f15442e0eb8b9c806f18f401b50f18322064c8784fa18ae237ca28fc4611f4100a628f80290271440600a8eb51d023e5a87fc0731bf543e68b58a4105b2277a864c045219143c66cf8e029ea33d4451282c713f5301e0228c06a1d742745ae50cf9b2e252a864c04712dd40460619010863f09ec18f50af83a234aa044c08909290126024909d215e0b2c02288e0a15f011c4814049a13a42bc02491d29213242486492e714852426489892f05962422864c2d105ae281a862c1d1255142e60858c989fc716fc753c4ef25912f762698ea68aeb15d43384bd3823e32c25e0cbd3178206ec5ee4e1f92ce3c6c0594813823e2ee23e7c04708ce3df47a68fe28f67047c649479b850a339a380d1cd1ee105760ae8cc08c6304840fc8c1c864f18c43cd432199fa08b46d5431f864e387c190831e864f31f46e483271b751146380858b20121f3c21c84510f66204a84ec047008a257a70fce1f1bcd422e43a8054a10b0cdc19a8c989fc73f8c7ac508385d241840349082a0ef0c841928d58a0bb018c8c5505b8a3604e48ed858e9aa706ec8108c22838715ec0e141438286354a826cde5077d411602f911c8f530b243d4503b8a3616422bcc66f0af12a262778a88932b0ca44ca435789e60d5a71cc5b71c7140b60b292329ddb19ac7764a57802e295a462c69f11891f7600c87dca037188c80d401b803640b2626c165189927a634e89e88d0f04143434ceb89ea33aa817c11b22551b4e28b86d28e8b0fa43a2502796da0e8a0f7ccf1240a07ba80fc3c3101d405e2b880f09faf3ef47eb5015808e0fa403e501385064612114c62f04511f9e253863123d50f861a6834f07c11a5e3f38696a0230b240754ffd8e4e189c23884a5051a195c2a680cf1f9d1f1e14187c69e533ca47c04ff984fa1e9616687a49fe70a0c7d541ef99e207ba011c09900453fc690780b2856f0adc9254da1859e3682758c4111d613f96311822892730fd449c4b0988e21e7c202835b0846184431f8b091f9d02e6022828701713f5e06682f5255e3f0a7e7c4111cc6395c9484f7b880e3dea7e3c6251c7a395c7e34fcb928219bc72b8e3d23d53ebe313846d051a4aca7cfc65f1ebd3e661418f5f9c6a0c3421c842d1ebd3e4e14391689f070f6c03c4f7f8a8a17ca7bdc55723493de608c811b03d13dce1638edc9ee33a7c2c34f6383be378a7aac2770502252a7a8c2cf059627525d8c3ef0b1642145d84f4387f63ec279fc4bf16b93c9e1638db29e2b14142af4f019bce0c1c6e44efd84fa3d5c8234ef985063bd222bc62f05fe43e2080c301020241b403c907682030c04114806908ae0402776c2f9019a0afa772ceed232d0ade2d58079056d3b8e79e8f48913709dc44d4ee1859a46f2055cf5907ea02aa76fd2191d02477a76ec27d1ef2411a764c04707d201ea761c2cf25b101d636480749d7f10e42134eb98b123cda75bc2851f3d1246247849105713aa629086589d3b)) (q (ReplayFast.packedGroup 6 0x1104328435995e22b8420d8a7e864701b458a40378a4e193c01b425784f602ca12ac1c11bf90146017805084a3308c0e08c92849f13fc00f8355240e20ba0d1c5170a36348a091c07300da2e52047c51b101a42fa02ec0d30929016e08d8e5723f500a66d58233181d000e001802900b601748848b5d21fa380c0478165215d023e001805b00ba44245ae83bd21fa423c6f98e0302f643c42798fc9249e34aa02ec0290006016c2e78af515f2340c02e8151218a023c5ae81d11a56056470185010a462d941cc863d25aa1162047cd0302ae42ba02ec05b0052000c0478d4d03a234ac68181d7173a1334701851902464804735405b8052000c704805b1c060174681913d00ba340c0e58d4d0ac6068c5ae81d11a5614640c8812d1be62a0c70681d11a56072c6a6872f03aa2e7402c8e6b0dde3a6439281b507660a4c4d58b7b1825068e02e8d0303a234ac12781a31bf5093e1dc8c1b1be5068e816876b0e4a3f247d0405d83a234ac0ac81d11a5614640e58d4d037e158c3b3910a80b700a4001805b00ba34aa047c003039600a202ec5210baa382487e8d03039635342b181bf034605440ab8b5d03ae2e7401380590ee21be402e808f1be5017600f805c834743f468181cb1a9a06fc29085d503ae2e7426586e307ca049c5ae8df3033e023e1c98f1480b700a40e880028053000c705805b005244245ae808f1c06068c69581650a2e2d741dd83bd1bf637cc6cf85b709e621347e441a38006016c014817b211d023e00190fd0053016c7058d03011e380c0148d2b07760ef40918dfb1be61ca42db837b0ede20ba091c4f507760ef46fd8df3003e4472014ce0b011e380c68184f500b6000c0148d4d07760ef46fd8df3003e0dec1aa87230e9e174a047cd0300b6382c00185dd0a02068c695808f07760ef46fd8df303da2d74291819f1f62048c86a92a90e5e07cc5ce83230786131c09c41ed89fe007c0ab802506fa480c85541a3839e2e741dd8dfb00de44545ae413992ea0fdc4b9412384261cbc18e81f2811f000c02d85dd0ada3cb202ece7f021e0d243dc86b5083201fc04780951825016e70580031c12016c02e81231a9a06fc8a341239986382468184fb039207145ce8d2b004e048c70185b125ad048e68181c51a56146c0e48b9d004e071c6f384fb0ac22bcc57b81390246068c6fd85b3078616443c0877f0d6e39fc09e825504ae094c0f692d11be507b608783490f720d543a5845f0c0e0de433085fa8273009c27d856121561bbc09c8df3049e0ee42d98dfa82731c9428d810f03d901767058e0900062d7409c90fd1c0613bc2d88251227a0172128d0fd1c0604b41dc817b1bf634ac0d9c381189904e65ae805b1c1638242b080031a0613ec0df8d4d027234ac0ab81b31c0616c402e824f877207241c68dfa8367382c28d81571c12016c0df8d4d0ac206cc5ce86bb0dde093c6f983b91bf616cc80f424f8e4a382427d810f0ac207b61a487b90e96106430585f71db238320d9c1c9000504e6704805b1a0606fc0148d4c80bb2d741ac8df280b73824001805b1c06017409c8cc316b904e602e8e0b15121ddc73f87730dda3f246f981390eca34aa09cc00302f604b202ece0b15121dcc74486ed0006340c02e8d4d1c6e2e740e78d2b02b206ca02eca890eee1b9c6818a5716ba1db43b986ed0b6200a46958159105e1aec1bb805c80b7016c87e800280b73824705800300b62d740cf8d0309f607b46a6824f173a38dc37d86bd24d204e46fd424f89f600ac89090d306ee0e4c6fd8df324d2007c359835483db340c27d8561039207145ce8d2b0a36068c6fd85b324d20f0c27b87728347067c09cc39700ad016e68184fb1c16000c09c8d4d00b613ec0e78b9d1c6e1be437d86e71cfe1af41f2926902da37ec6e483b91be61ee430786451c1904e627d802900b734ac0ab8ffe80530714001c0291bf6093c701805b0006068c6b885c3077a423c6f9815102fe13cc1bd8d2b0003146429e87690ed61bb4392813900020d5202dc05b005237ec0018d711a06093c70185c303da34bc0ee81e3077a34ac5ce8df306f633aa0f6cd031ae2093c701816b005237ec0f68002849f000c266805a80bb3f745ce405b805237ec00181a307b2016c8108e0b1ae22bd457c8d031a5e0ef46f9801f09fe0174701816b06f60d54067d207216901761db8ac9055a15b408d850100ba07c401580cf1ae63cb42a4872e80bb140408d802f219a076c02e405b80b64084001405b805237ec0018d711a06016c701816b03db0ef43fc8df280b7340c0148dfb1ae2016c8a7405d9592033c0f6405b9ae2382c00181a300b634ac0a983bd00ba37cc6a686c106ee0e5202ec05503be068402e405b80520f6400181a315ea2be40c690cd0a4e046428091210f5a0e3c1cc8b2708b2160c315854680530eec001c05b1bf638241288e0309de35c42df8003005234ac0af8519049e03cc0f1914e849f01c426440299c1235c40f28b9d03ba3534079824e8007094402d85f51bf635c47048e030b7e000c0d18e0b07b2158401480f3198a34ac0af901f173a00ac4118dc9022e35c401592e103be004c6f38f01049a02cc70f821b224900a67048e0b0ac2016c1288dfb1ae2380c2df81a3000600a454487730e9e0e1c695815f20760fa4369438782fe1cba02dc2510006) (q (ReplayFast.packedGroup 6 0x11f43ce43c7878e0fbc47d447588e246745c78ebd0e8614f435282c308ea28bc51b85cb122624f412b45cb8d3e290c5789017008e02f411c8b0a88eb3af4352853d0e861a7c1618fad07c611c48ce84a508ea24f447b80070afe0b0c49e80c9078e1c044f190750b16414c65844758a7a1d0c75e869f08e246740038fad07c61b745c7857f08ea0f1c2e58a3088eb3af4352853d0e860b0c064800708e2467403c8275094a405c380907504260a647f682ef014e18fc95c8ffc878f197c2bf8ae10cf61e1c3c487331e063bac33f89ed086a11d424d83c714651b7647b86dd13c709ec4ee48f784f6278a36ec65f10e21e1c78188850dba227603188f68943128444e47438d3e1a943a1853d1d7a03847d680e308e2290c3988af18e0e28ea570c58b11f529769398c79047e307a4bacb0f18c205c460e47438e863af435286430a7a001c0ff80e11f5a0eec52e828d12e929760708fad0776038c00381ff0afe0a44631818f14b92a0e383890e94bb30b4659823f177125d62bf821318c520de41b8e908e8703843a148fb8e0e28ca3dfc7bf217a278a3a1c8fb08e21d0c25286a501921c0429e8ebd12e91d0e75e8fad0a7a001c52e87431479297675e853d12ea15ec5c7865f1ec2172c5154975a396001a380c4110e0123ee75e82c28f7f1efc47d497183c641c247dd0c111ed236e2bf81fd23be03ac23c8db08b97011c1dd8b1a8a7b0c1447d81070d3e3eb41f188db029e0b0c49e840512e2172c3a1853d1325172e49e8a4d13ee0a0c04d8207208a172a4b8c8fb020e236c4b8897513120a0c0238b130c862c7a4bac283124125c60838fad0c0a0ee48874743a3061e9c3a186ce92930a0c624492197423a048d648fb81c2236c0a786a511d70a0c238919d0d3e3eb447588f3131214ac4df48eb83fa15fc1dd83050506318c6428213031e190c6168cb3047e038c5dc48db91b6053c352869f1395236e0a786a511d602cc13b88db020e2e3c34f8a5303f6026c7ab842691b71a9418282c30192053c46d48eb860a0b0c064814f0d4a4a3446dc81700f2129434f88cb125e297414180990a5645945298b0914c520e61468212902b0b444b8414f94fe1a940a78107241e20e449e8805100e205241cc10711b623ac03c8207241e24f414183130e361e2c4388839102923ae238919c91b724f47f8481585ea41e20a7ca7f11f6053c064865f094a081c40a82d1102e01e446d87c111d63d84141858b11da0c4c58487150e3223a47818f4d12e9236e03c82070cbe12947b0828306261c5c38c871b1dd63d343c591ad0c0a21c43ea89211e962c240469067122d21c62c583ef0cf5205e2388a82902b081c32f830f12661c5438b87190b1639a47818eeb1e9a3eec21c842d129220544758f6111b5205632f887108f2485c40b881522012526103830f0e2a3c0c7dd842d08721c647a687171dd6197c2528ae112921f0c3e08f61050623b468c8b0911d12526103918311b746b43028283016a252468c808d008a3d2c46d8e2d12312b861038ae0829f1a942388a83029d2b86941830f0b121c547348f031f7610e40778a8980be0f720a7c0790192197c252814f05a21f7c49288f11ec20a0c0fd892906262c2438d891d0d8e40520a7c0790cbe12940a787df11e23d8414181fb125238d458484391a3224720a7c14f1cd23c0c7dd8871087211e40778063114a228488048fb8d4a3fc423888fb150703848ce48fba41e081c54182d111f6238c2c583ef05062e8489a867a9507483c32f830f12661c5438b858b1cd23bac47d898b1f0211e490b4a7f860a0b0a4bacebf0cfd25c688084790045233649a84792201225e17b8b46910b0fbc4d2484d81324042415c79d24bd203608f8b1a8ff302347758d888eef011c4b845f98bf23e6a133c6b50eed099613282668fb3152471e8f0886af2c9458382331685006600c83568eff021c11147779bea2d4c1bf8de88ee7015c026847300620e6a3b8c46d0c2219423b7c0c518051db61a6834f1f051bc601386f08ed715648474767808a2cda3afc559051e069239dc00f01290de61bc85328e5347f403545498a1249fa091c1230a922cda37dcb99037a2e2a37cc047162915262a48d6686470c8c62c41b186fe06c2374c02d1d451a3e0128ea68c7b18f432792d51f2a015a204c62308123d22294c56f0a521a3c2d6437186e21032373c47300ad04c628381308dc734e46e181bf19cd1b4e18181f28d830a4c91b46bd99fe06fc6a446b58d6a37ac1c08b508d6b0dec1be8b548c5718ac6fe46b3964a2d5c0df8b308d271a4c66d822f17911a4e116823917dd181e3038df68d2334fc67a81bf1bc505960b288968d13200430a45fb8bf63492315ccfb037e35120b2c62b02b205945924661970e06fc5c5462b99f62d540ab8d228c17104492646079a8606fc67c45fb997a174e0df8d0a8b033ed422f86911f6620f474987d28a9301bc5c645478c223aca29ec09b22c914be26d85292585149e2ae840c8a47369c67c8233181513ee04c916489ef037439d913f0bfa0172265cfbd01f513266118b7f192233ac61e44c79f7a040a091c12316a601c457f432386462dfa22fc0d325411106313829087cb400451d43998892122c349439783f622121cac44900b90e3e6948d1f08362f521c6c561203d0e1e0398c8e86f3) (ReplayFast.packedGroup 6 0xd6c1c182c1086a11de63089c6886b26cc1c182c1051611b465f8627086a195c32c842120ae11dc19d89870a6d11de6e08cfb0472303221ac0c908da104440f88210a0a0f2e3d68af68707267416b865f051611b465f862701320e2438891051c761b8410a872d0d9a1e7421684350f6e1a0c1e586050c2219d41c190fb011a02d4142897700a90e0e2368cbf06a210844d186a7138e0d6c2d985b1070626ca1e5c28b08da3ccc3fd8f5d01be0c6c4da434189321e5214dc47908ee0a6a075d1ab00a903561f6846507963cea060c10711e5027e04f857d1385027e06a834111da027c4e080c1138a197c1038da1131a27d44cd809905a246c449980eb0e2e11e477582ef0cf216cc519457d813e196c4e04341813e270406a81071cbe270c0608207131227147618fd91319035604f89af1381030604f89c1135e027c4e080d90182266c06a88ed020e03144c480e50afa119c0468f731319035604f89c10182266c40d8eab04ea09f4462869f0da62632060c09f2526270204fc0c111da0d0406a898d1696017c232809f000e2f344dc834387da12dc3b08f6510ea1e1206ac09f000e035476889c481ab126404f8007018223b413e83411f5612cc4e1409f868203044768465020a0b7c838805f058203544e282e5013e03145d181e3232e420c3aa89b9110a0d0c4e14341933603044768341000e0b944c6881d0e16271240ec0c111da0d0400382e5131a11948cb87591e9a09fc02a828f018223b473e8445103a206c51e434188ca03044768341058a0b1c165898d138a029492e92571372017c1f6825d096e1d847b2878504220a0c8c289c28f0b0154899900e868311941a087150e3a3c0c77f8e2924aa12dc7c389c313620fb423b89b90f0a47f442489c486830304476830d061e09f489988751319097638a871d0e663bfc85240c18182271412e84a31319097604c825d093227a400383c505160b6c1608b6106821a9c4e183f70416255402a49e988ca465c3b0871f01823e5c4e246ff8cae438402a425d81822714863899a8183030400386a104ba26348fb8589079e3d9c4dc425d8182001c170899b0d42091c10b83c518f61bfc6ae40c18182263424c82cd013a207440d8277207a0c3475d845b085a1c5438b84810e123bac12e8677042a18144f487a5138503066c380c11335361e8c385890b560f3c4dc426583ea367c6d34039807209926c2c3ef07d228ba6c1c2ef239d35f66c18d911c3a170c70c4b6b96d635ec6c285b31b0d2dae5b585bd0b6e362a5b5cb6b1af9369e70885bb0b82386a6cfc5b90b86385a5dccbb9175d25c6619926503763152128c33904a225c26c4ce9d1ab132fe2b88cbe87c3072c0e483e09aff374c9114d518cbe1efa6a4c4650932300c609823d0f7d34fe30887269a5b18947544d298d9e24a268dc0991fd5344e52f90551445337e7078e52998311b406e8f328177183c04880ba924b0fb44924b2f9a362cbc0b68cc0990b16f46b44c63809645225a9c47316a5316e62d8456965305545944c5ba50e461a4a1c94318b6234a4a1c943219e030c4a3929b129d250e4ac894309462572630c6a70005316e468870b11c12d0649f8a649633391c82c822292eb25d458c8b0b02ee30aa0aecc5b1682344c0ae4c5b96822ca40a98b2e96832d046898cd698930ee428a4b1992ea05ac0b48b18982f089c3fd4c1388ca02641048f2e9807119404c8f5b1e5d2fbe60f822f18412f662b385ac97a311943df47718ee237225dcc23b17492e7617891ce97170fcc914499587da28da4b8c99512e12dee6968c7a8497322463d824b18892dae2d88d7e96a718947574b27808a08145e84b1b87e61f3a589c6431c2925c68428db881ab03544b892b6836716dc0d940518312014201bc18b006d232628b88c8961f03648964b0989de42ca3b8c31b20ed08468da82108c4318843b845478c42151a57bc4a71f9507be7bc81ee95e711247e34af1894a2c22570c28b18b518d631a8ef6957f08ec5ec48c98b622322541c6251edd25de1718976947b0bac80d4a3381b2377a4f1c0d9225d269664e8656922b01a403c8fbe8cdf19bc80648ff85a223fa219c2d108651ec67828f768f4f1e743d887a691ff0c3c219c715086639a4781847908ee440a217c29b085e08c436b48fb823a046c776884e8f7f126477246d38da61efc03c422b85fe08aa47bc49916d63cc2475c3f50b9120be08f8cb4902f363c60b8d508f7f16ac8b84789833619623a2d2371e951316963831281b30364262474399be20ba369c2fd0d2d131623880e109891b262958f190e891aa604c82cd1c6511d647f87be878f011c7f3414f8062397206cc6a908ea12943a1869f029e10447318789009e3f74005800d005e1b2471e86330c4e18841d68f4b01b2200455f8fc70aea1b4a0a7c69f08ea1d0c352814f0d52205c1e38a3a902f1aa40a788f7013223ac23a43c78d52053c40b83c7000d23de541891491d700f47f3478986a6037c5c7414f8d3e053a3c3c4a523451b76364804e829f11d401e814f0d4a1e1c0708fad07c623ac36e89ca8f0f11d43a1c107171e19fa36ec28303f614f489846c9805a00c4730467f8cfe0034027467f809e002c01584ca8b97197415f453d8d9201f223ec9a50f0d11d60708474878f0f1c48a8a39147a018c1f791831ec2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1416179809f08da11dc3028f33011a10cc65f82df084602f41458f5d09322aac198923918060a1401e91e700a910ce16f80bd252e001a1c1c43305a20c3216fc2df011a14da16fc0bd05be141447492550eae3bac179809f08da12641c1453785be02f4232850511d2011c92a87591e9a0e9447183f308460bcc04f84110f9e3adc1a8872b221e11b43138e9316162a1c39a4505817a119416f87c10f860bcc04f846b06b60d4c0468093232e1d647a68eb700aa004c2ae915a87070bcc1c1809e884702f416f845d08ca0bcc04f91970eb211b423b86051e663c7404683511636108c4744477817a11946a8445d8f5602f2228c26d0179100e0238d4887cf18147d7435f84ea48e216fc35f07ce0b0416f91cf07fd0f9e1af82e507ce0ffe08280c520c201e495f435f87fe02f42328499232e1d5c7758e8f017a11948cb87611eca1c7c179809f08da001c062867d095a443c799834b011a024c20180a51f5e0d7c49e82f101be473c7e14403817a11948cb87551e06445c3ac8f4d018a20141418da325a602d21ffc007017a1194179809f0cfa12b433282cb08da126407a87bf10da185c302827505021bfc32a43e790121c2c40243cb8e4e44dc4d243c785de0c9c3ae435f80aa029400380bd050e44cc18882c524ba495c4cc805f07da1e1218fc45d092e3e1c3ac8f4d0a3d0bce9288e2f01790ade1458b6081833b5405ec0bd018226ba075c5a91e85030607580bd01820b4432f82831f2e3d840118f5f0e2e027c23c87f884ff39348fe805f0b12439491840eb817a196c05e80eb020e030432f88f1040e3684471827f07c612fc18280d90506372441c89e284ff02f407581070182197c47882071b42238c313827f0f861f0415b8f610f0e027a15bc8f101b223a402b83f5051a0a0c6df427f820e036413f86a50e7223a40238b5c84ff041c3e187c10cbe036447882071b42238c3138f61013e1e1c47480471e7e24e2075c0bd13120ddc060865f01b2129407584711e8a2a6437c873711c503ae07580bc848741b448a8e2a81d726241bb867f01b21be2060c0bd01d6090c4d080c11d56213413e82072266264c3cb89ca818303ac05e80d911e603044c48377008e19fc58a4243817a03ac412882701b2032412188f301824a3c072424381d613ec04f8283017a026412189b70a56109c4df8f4d0e32461420189ca8487032405e80eb104a209c57840eb817a1a7c0754133a3fe262a075c0eb000e02f47da81070266027c9498283232641544724133817a450c1f1862301d63ed4083800711ce04cc14182430f821b4c47280d911c63c5c7238744848703ac00380bd01323aac40588090d2e0b1418687150e3226a47a68999084e0ffc4cb4133a52602f2075cebd017b03ac15b80070486267416380bd131d03ae15b80070486267405e8283131e0c3404d82170e2a1c643848f4d1da60964213842d026626cc76e83a504fe11cc0468091007a015404f855d197e24c40d482c3246e22aa05ec2b7000e02f407588ee856f090c4ce82b7020a23bc17989c9127e0f2c4c742f38486267415b810511de0c141e2881f1042365c814898e856f0adc4c78243133a0bcc38589c885e71a8415b898f0486267410b8e4f013e11b465f8d5c856f207c41082e511de02641e589c90aa640a44d983c7013d090e12182b705c2272215bc2c1056e23bc1e5898f05b30b6418f42b790421a1a121c81f1042001c05e88ef01d6263c141809b048627242598623138e081c800809f0626104423687191e9a109c4d983530eea3d1a121c007017a23bc22880eb85ca001c1798b4b01d6027c04882e5000e0a0c230849b1b36183c38380450486272402a8215051a1b2a075c0a5018a12ac40f8821082203ac4ce862708da182c01a82b713761f9c1e98f471cae184c79940eb85ca03ac00342b785ca001c15b82f3933a03ae33180eb13920b2c6c6908a81d70b9400380a505e609d414380ea856f017c40f882100ca3d1c1728007014a12ac40f862708da0a6487d8f331d6244cc28782830c220c4c15b87150e36272444286c7138e3b247bd89b285e7198c182829305860bcc4e482cb1c6a0c3421c87170e323bac7a687cb013e3d7c046842707cd0bce313881f1042415404f82f30d3a239c2c942f388da189c255830505e60d7c146805504263ac43b3435f88ae4ba46ac42f3840e271a05ec2f3017a2dbc4ce42f3860a039c23b898e817b032405e84a90132039c40f8821230e0a0c8da89c70b4e4594179809f00aa104423687a1040615bc79987271e3a1c6404684eb1e9a02c41af91c2817b0c1407380bd13910bce4778b6f133a0264182881f104202f423b91651392263c04f8623051a0bcc8c3846d028a3d1c7138f3288ef23bc04c800704fa0b34767809f061a3aec23687170e3211e42408eeb1e9a19dc3028f33011a108c82889b2817b001c05e8451a41e263a05ec65f11de3d8405e809e886b0bdc92581cb22bd0f9e1a989b2879702f4383809e817b11b404c80bd000e0b441418ebb061a11e424087171ebe3bac04683839d1e3cca05ec38307ce43ec8878605017a0324887861308da104440f8821079502f604689bb017a40d44e3858b08a20fbc7a9882a817b26ec05e89b287cf0e0c1608351086a26ec1ad89b308ee0d9c233858b07ce011c7a99062886b) (ReplayFast.packedGroup 6 0x3487383e122721aac6b840a980f20adc0548f6700f2129c1a784e309ce104c338805c815302a403c84dd09aa0e5c1e285e904160fe42af43c58eda075c1ec4397801a004415b90e7015201e4253834b09c6139c26a83c50ce20e5c30c8329066243ec2c64397800e138c26a820b0256313c1078586856f02a426a82b7041604aa15bc0a9056e0f8426a84e30b0e0b040038c4f06764a1215bc07906960d3472185cf241502a61cb800700f2129c1a784e309ce104c008800d07961a8415b90e70ce202a402e80db0f650ade1fe82b707fa032403c906107fa0b0406483cb06960044201910f22510ff616083cb06960e5c00384d501ba0ce487d8e9107f9100e03c84a70c8218cc7a743fd81921cfc27384d5209e0acc30a87fa87970f2c160800287970e5c0038079094e004426a800d21ce0f1405480db1d22413a1e2cf6700f10e5e27184d50182161a1afcccd19aa08dc5e142e783fe0e5a14dc6ab250904ce61d8c39045a3062060c07907fa16841ec40bf8776130205ec11f1926312c6a98c58813f0eb474f83be80ab12a45b34037858e085c18687150e3a1c3477f829b1f0d001e02a80bf000e02f40998499018211948cb87570a863bac367809f08da00dc4d08f1105bf181416f4037817a465c3aa8e690c461a8401b86050dae1efc404880b09021974814869520ca26141628ea511c900de3508623095211b420881331eda19447ae832b06520a3c01b8cec817f015453f813280ab04cc06080bd0582001c24c835f017e23cc14192410132304c7d587e513260b9c02289cb136e01542ab828d253102fe1af80bd026612641608007078a119414191971f561d84478871f0d3a02fc18643c58cd612a409982c1000e032405e8283013248e48b2808d013e11b4298435f878a0be43118fef132219ac09980bd08ca465c3b0871f0eb23d343ab854301924abc25582c1000e0a0c3678313013e07d4236873f197e0d7c0468afd012e02d21e2c0bd0266126416080070182209c41284650506465c7d587570eb21d844e585431dd63d3438f86cf061a0c4c04f82c503ea44cc83c80df08da21d42ac90fb197e3ccc4c9850f0c0a18441d28cf10cea00f42bd8ed703590d7e2368f3308a2190c31f852c85e70a341e542e7817a04cc24c8f2f0eb23d3404c82c1000e45943e3809f011a48ea172c46d05bf038c7994211893247c2099c2df0eb23d3416f87611eca04cc10882e705ca0bcc04f80070182209441380c9017a0f145a5835f00be01543c28b2707da287c4e543c5800e030405e84ad11e6042c77887c686bf21d409942f3800e030405e84971c5e1d647a68283012233943c68eb7008e181402a8e2d136d0b9605e82f305ce04cc108835f1536030482b808d05ca23cc4128827017a12646018047136e189c709435f81820b9c09982e508ba23ca173c21105c202f417382f39e6a027a173c211026602f425680c905260d7c720810b19c619ac31784a90e7e039470991b523fe4a8450c8c8e842302f423291970eae150c21181330422001c179900b0c5e0b9c350846d051610c47b388e71a5a4ae42d188ce85e703040998211000e268406082e511e6026406180bd08ca465c3aa8e6901d2017c41d89bf0cc6393420189b6842308446d180bc85db3c348cb421182660bb416482df0eb21d847a6871f0182268405e8465013202e402a82112026267a176c0bd08ca0bb417988f124560d0e3b0871f20250bce06088f322ee04ca176c2c5017a04cc052925700be119406082ed24ba0d0c4df42ed817a04cc23282f3232e1d8438f83c505da0c4a1e2c21122650bce09982f3078a21d489943c5858a02f4052925700be0f1492e89bd07da097418943c5817a119477a922a85e704cc176c275050e408c22b42dfa45e02f2099c2df000e04cc17683c505e60b3416388e485e70b7c09982ed078a001c05e82f304fa026c05e846520710f1606480bd095a0b7c176810b000e04cc23291970eb23d34778904685db04cc05e846505be001c8cb87591e9a411c04687570a860f141768301239e18b406280ff00f212a431184371e6e495c222842308a31e8479943c5817a11948cf82ed05be001c09980bd1f8a09f48c2838b133d04ce17683c5130a19ac05e849908a2238c31191a70265114617683c5130a19ac402880705f2188c21b87211fad0f1617682df000e02f42328499232e1d547348ad911c602f41c58ff301650d7e08e811b101219ac15e42f39f8a2392176c2df0182264c060800704fa02f404d87e5136e11948cb87591e9a411c046835308a10b7e17980c1078a0b7c4c988e3100e201406282ed25390b7e179835f05bd114605e846508a10b7e05e846505be1146818809e8867026c78942df81820b7c4d082f308da2c6465f8217208234443218d5c878b0b7c06080bd078a10cc4a389a088670bcc1af43c585e603044c9835f8d423262179c0bd0f56041418283c505be030405e88e511e6238c04d86a104f61f94474920d1e2d0b7e06082f305be041417088f285bf02f423282df232e1d647a6835e88471b3c04f435f813602f42329057011a3c1a179c0bd08ca465c3ac8f4d08a2415c0468f6b04f60b7e06082e11325030605e82f3013e108c16f846d197e11dc3028f33011a03041af8aaa8183141421982df017a0b0424c84a30181)) (q (ReplayFast.packedGroup 6 0x85e272811b09ae047417a82b5000e161c108c0e1105d043608d811d112d00de086800f093211947e28283232e21b43b080370e3e09fc90a8fc0821b003c08b811d021a05361a0827504221814118823b1b2a1f5c06f8c1e821b003c3ef828308ca3f148cb82ed0f8a1d8416292b90e3e0a3410187bc81f3045c08e8c3318f608d465b40379196119401b884b014a189c8ea82c507ee3c2a05bc61b2455003e0a6800f01f20c243ed80b7040e0e2c46040b7829a047408d800f001603e418487db1dda217413f8841058e085c33182830f76043444d830b08f21c5438b87190e121c343818eeb1e9a096414b87cb1e2219e445786050c1218342b1846d1e664914046809b1da62304120842d0c3e486405b86f502ae1bac5f94309823604745b7885d0192225a13fc62f0232047417f80a504e50536007869f029907de33590e8829b036408b811d1c2a03640a680dd2119057608b811d02b903e6005887b001e03e40fb8623228611c420283fb10de1b2443941f78016003c34f887a81f3002c3e681071f69003e005830901f207dc18a800f062e036408b811d04fe0cac1a58e150c8605760ae8adc8697002c18b80d921d20cac0a6848f094a135c0468421069613dc72f434b8f9a2204076887301b2473c17781d503a620b4725827b1aea119c437432b81b2045c08e8d57063b0374820414d89d2135c0a6427f8f9a213c332865b110238ec21680ed1a3621cc023827f10dd0c5e005831701b20bd48e74317909e002c38586df10590c2607c81f7062a003c18483170cb61f7c14181f50cbe0c2c38a87191e063d3434086830872162c3ea923f084e1f4218bc00f062a07dc06c80f903ea0a0c08b811d06220b9c046926d16262b72184c347011a0a0c7cf400f862a07dc06c80f90236003c18b8309018a0c7443582f517450c76083884b01b2047487b43099096002c44380d9023a0c2443583030d590c2642587e3013a002c443827701b207d408d800f01922e8c874848f03a60c2438a8e6901de1aa403188991c9222a218bc00b062a07dc06c80f90dbe1f8c18b8d8310d50c5e44381f501863ca218ac1f701b2002c08d811d058a0ad418a888710d61ab4164884b20be1f8a18ac11b023a07dc06c82c5056a002c18a884f05aa0b5c41686df0f990c5608d811d01b20b1415a82d1059e0b2c3e486df105107de005887b118e07dc16282d1059e1f6c42080a504f3189c8ea41f7801621ec46380f903ea0a0c18487151e06197c7dd84391ec23d7c457808d06a6346444740f98016045c08e80f904ea07dc43d88c704f2197c18a824b062e0c7442082b7126e0b0a18ec3171de50c6e302923a862f0b4416782cb0fb6210449e885c862b046c0718279050302f400340c18236045c08e80c084f3037407c8117023a0384125ce150c8649b20fbc11b022e036407e81f701ba355c27484d7077a44fa0fbc0d909d2135c0fb8469029b185412540f98236045c07c80d9029a2154003424b8e76355a0fbc3bb0985053607c80d9022e046c07e811d0ff6057406e814c82bb045c08e869281f3002c43d8117000e057407c8281024207dc667415d8236045c1258d2e829b2f141dd8e6c81fb413c00340f9822e04643fe831d0d55002e00580f906360cc408d811901fa2cb40f540fd801603e41968331000e046c08b811d17ae2fb4071822f178103e607e828f01fa05740a6800b0582045c08c81a501b2001c274811b09ae047407187d7227e15641dc83bd01f22fb410b834e81fb002c18a815d048e053400580d9000e13a4272811b022e135c08e827905821fbc10b8bed01c2036c2c383b7143619c407e894284f304640038121023a045c13c832b16010576005815d062b0c54125c117023a038c4d1415d829a045c08c824b062e1d7c0ae431d8ab206920aec11b022e04643f581e90e5e0572125c14d000e139426b858704960c5e14592b88497046c08b80b30afe205a0a6c00d0016001c27484e5022e003c26b811d062e0ca40a6824b041e161c059857f1b6e37641168d068497002c194832f023204741254279822e046408e812104f233a42158cba8017001c08d811d063a139408b84d7072e002c1a5834d1356336c0df8e97224d0e5e003811b022e34bc08d8117000e413c26b84e50d4e161a18ec00709ca046c08b84d7072e413c2c386a706390e5e192831c869f21741fb8864863b001c08d8117023a340c6d78d4d1a5e08b40dd831d0ee1002e08d811d056a001c08b800b04161fbc090804d008a2c921a6c34b0236047415a8117052a2d8c19b8de68697046c08b811d1a6a331c1168d39066e26aa080c10702010d1e06c810720d50b9e38c8f4d0e2a3c0c7348f810ec63daa15bc1fb000d0a6e006811b002503065e08bed046e3322006c0c1001902a632f90e480f302441a3400d856e02a400680d900f221e479a887c80f3003406c82b70152001c1738079094e104c1a6829b1166444c04882831dfa0c4c7ba88450e32025c3138f4d08b202c4239804711210a6e15b80a9000e0b9c1a1829b11710d0e1a18e288537125c23082831dea3e1a006c4e309aa161c0064011a4ba042a006c0a909aa3a442a8800705ce01e4008800d0216034c07f829a856f02a41a584d521f63a4407180dd0023138c26a8587000e0b9c627800d89c613542c385510022) (q (ReplayFast.packedGroup 6 0x2b8406f88d885c303bc16c80b31a2623041f042d981de230417482dd0c1224ac07785cb05c20b6453242e181de0b84174ca2305d2186427b42e981de0ba41758b411255186607788c10c13041412145cb81de0b0451188c107fe13de6cb892a8997245426540ef800e28fc07785cb09ee299430486191256029417d8afd24ae497402f81fb2262296438d86c71d92293c383835314bd186630484f714ca28fc45f88c305a2008c186847909021c5c775860d802a19da304c283147d13de51f8609050613da304c5cb01de0bf416180c91e5618bc34a91750b4e12a451f88c11256029443a8afd12fe316c022864d1b36114452f44f78b9603bc16180c91e5645d42d3918b0b1212a451f88c12262417438a87190e663d344f78a4f09ee147c52f45cb947e172c0fd80ef02160a0c63e883918b1172e2e580ef24ba296417d80a524ae019402f8a3f03f6230414191311a261c6c1a783530d8e3b2452745cb81de3904355800281df28fc077892b0c1a288c17a81fb016609f430480c51182172c3118437098d172e51f8a65059e172a306c0b3147e09f430482c701de24ac0fd92d922321c547818f7714ca0c046dd8d63042606740cd8183031e37845a78d1d19ea1d0c3b24609858603bc49580c5095602cc51f88c105ea07ec7f4900114ca297c316824308da037c31184511e6d03be0778a590166027451f82cd03f61824511830f0e2a1d4c92c8a648c1307ec80840ef8166027451f82cd03f6018c0778e692129172e5328889147d164e17791528b1b1de456581bb156d16061a384748afb34745a78ddd183637822afd2bd0e45154e06b8e748aa3047c61645379bee33e40e08d668a63324c61181c118b114b61998cd2831707740c585ec80ab189c1a68270801b003402a4451801a1142179c00d05e50f1e00683c68a0b00348a244f7801a3942275c00d0f0d139e00687d889c700342c0405b801a016a265c00d0995131e00684c689bb003477141ef801a07ba26bc00d209913560068af0892f00345794477801a3f3a22ec00d15ed10c60068de48857003471e4423801a2b0a210c00d1f85107e00692888827003431a4403801a40ba1fec00d083d0f86006902887b3003490943cb801a35ca1e2c00d15290e5e0068dd4869f00347a3434d801a1eb21a5c00d19390d1600688a2865700347ce431d801a1e8218cc00d1e790c5e0068e54862b003472b430b801a3962184c00d09d5004e006801285db2f1c5559043173d0afe26b91c484ab33ec12a8d68852f0364355427f850a34ea13cc27904fe08e461a427f990e08fc610426b84fe09ac5f7427f975a2ebc1168ba484f32ee45de426f8a120d82044c08904970b045644089a04209bc199824b01123f44071800704f2307462b8abf04722fa213cc00704f206ec13f8abf1a7909fe0dd8239157e2f7a13cc00718422e9411e8c30811315a42689021077a0edc137833304962f7400382c101c644fc54580890fad09be5ee826f0a120ef4071913e84df4084125826f068a037c5e5426fa0420c64162800721da25c2125c24b0416423a125cbdd04962dc41988abb17960b048b1424b877a4bba044c88d01110906196829082c32cbc32381611651057611b8c8681f303e40ae8d9d046e375a0aec0f9047a08bc6da40f9982a2fd41188c0081830b0404b40b5847a3322055c20b1cf1025e2bb80db17c500de0658914801f047c651400b801600dc04b87cd001e119424c80b5232e02ac3ab80911dd621dc2368f330c0a1b5c47d8eb5110d02d601b800b012e1f34007808d015711948cb87550eb23c0c7a680ab25ba20b2055c119023a189c13f80a5110e09bc8ea8275058a211c05a4097806e002c0078499022e046404b808d1e5e48e4601875904ea0a1401e8f7d1e9a1fd40d485350ab2157444080ab10dd025e07c80991d9e21dc2368f330c0a119424c86d7109e03044168e45110e025c12540c189323cbc3ab8eeb0c0a119436b884f0182190c49d9223110d030623280c081f3119408b811d04ea09ec3eb882d0c0a030695c8097858a43bc3df4037812e038c00780f9006e057416282410cbe126423282831f0e1efc3ab87610c0a3bac38f89ed062615ec0fa80c1000d090624c87e3018a11947c387570a861b3c45d831b0236047436b87bf0b9621aa0aecda3001d053623282831ba100de007803701f2368c162824b029a0e2c3e4414d858e0e2c8bb87c481f300dc00784e9022e135c08e814d02ba18543eb8275048203e416282cd049645dc414424b823604740648b4681f33c3c42b869d04da03e2120c2170236047416282d1117621ac3cc80c90b95057608e8117001e053408d815d058a0b44120886b01920afc32e846d1e6618145e84241806e07de34e86230e79057610b800e821b189c1394097801e04340ae808d012e045c08e84650dae181418e4097850611948cb87590ec23d3438f80b5208e0c3404b8829058a09e20aec117023a092c0ae410d801e07dc8e782c50236045c08641f783ee473c16282170fc62e744258277061a4b3438e421785060902086c7a7093227b4591857b03ea03f201bc00f093200dc0868ff310c9043600780c9021a085c465825904ea09dc66e82ef1095096624c8faa84830c3491e871c842f002c00784ad0192043435582830706085c24c8fab0fbd) (ReplayFast.packedGroup 6 0xce409b868705010aa615582a91ce91a1e19d832d0a5b1a9c044433b826e001c29680fc866f308c64a868119190cc62f08c4e864b15b42c34137815604da176c6e9009904de09b820b064a0cec19b833100aa0bb201dc44b088e105c01d46618cc22e62341c11f195504de198833b026e071400380ab189d1a0600f816f05b104de19b833b0416423c1988b9f06760714105820f064a0cdc19880d7238e2e1415a8137043a021473180948cef0e5c1a3466f91fa084a304c609155d19962848659877a320a29cc4650a7248ba32ad1250a61191e34f8f48890302641688311126a1c5438c84811e063d344fc86808c7b057c7f142d98b6e0b622c9d19b106d0de6312837880ab4ae402a414389be050a053c0a70b2510ce23084328c6b466c65c45758c0215d210ec2ef239e0c5415c866f043a0c22318c11d0bfe0c22271c11709c510ee0de843a8c5b068431e4497889e125a209c6330825050e26d84cf041a050a01dc03b0025186e06e87fe8aeb0acc2ba460d956e182657681c11595171e3bc8aed037e2ada2d3ca6d18be2e040368b168b3f2d5c59b81c1164916662b280590369147e5698ad5092913ee15291fa829f0ddc1fd8939009e00ac0a744cb96f6322224fc6010ce1014e029909f1d450d7e1af849f17c208d45f4449f84662ac2228ccd717d608fc6c943a594ba43d45de42e7809e00c4016860a82e32d341738171199d07ae130825f03d50c7611f8bb485cf05dc5a642e599e630ca16fc0930995069e80181a723fa0a5e0408994834f03bc8fe808080c30fdc030413d81b2237400a896481030fdc1f78a3480c30fbc06c8923002a28d200ec007023e06b40d38329038a072410985af038e072c73c80db05be0a94150829705ca39bc1738c19174a30bc60f8c2716022dd408880810ac2146c1a4801d004e04f437786f30d621c4c030859085cf06b473c8007023e071c0d3832905be0a8414b80db054a0b9424a81c50392084c2d781cb02420b9c1198ba717762dcc2b0901f07622ed2173c121023e07140e482130b5e2df463b8c390ac2407c6398b0d1d810b7e73c82df012e2234172ca8514ea08cc54842df950e2a7409090b0834f001c08f81ad1cf2069a0d6c20b000e047c0e581c7035a063c14681ef058608349088216852f2a1c53b82331525085e06c86ab168907be1508be6835b001c08f81ad03de069e0e281a683df071c0e580d91d264494329820d24221aaa0d6c19d030e43f40d3c007023e09e413585ff05422f9c44681c70142113c04b418b847a204a074c5db052d008e3a68956802b0e9453f80150046001c0748283042e0e0c162818b13ee48bc33587610c121c7c5d080b28317008c141838301d2001c0058499245e304c3b0803d0e3e3f047c98ba103ea069c8c3893b0c5e1a742d1897b05e60a340c541a792fa171c53140e9863e008e0d38007035a008c07491870b12036431391b523fe03bc24f8a5480470b4401141ad800e069c06c80990506147c04884611e9a3dd438c81fd061a03bc16891b501d1069e1d280d909f627ca011c0d90506008c186847909021c5c1738eeb012222c4456860c81d3036427d8a60802b29fc0d682d1002a069c07480e7060a036408580d9236a001c141846d0c4e32fc0f7820d130204840228a871d622c2a0f7d1b5000e11b465f80d903f618c462b828d130106b62368283061a1c5c7758023090211e416f8676802b069c07483a5060a0364421883f050606b4011830d08f21c5c18e8eeb002a27ea0d6c0d9060a3e2487c41a7800e036407480ef05062e8438b8eeb000e0364077859905c903a61d28283070612649178c130ec200f438f8fc103ea1144074921505060c1406c80071f262e844c1828d1f5e062e74991e681d3114491787610e3e3f040fa87571dd60a0c24c8c13007a48e40468383074a03a423680071e6632fc7c98605129e19d42ac81ad0af607040d3864303162fe2074d22f0ec21c7c7e081f50eae3bac3aa8e690506126491c808d042e0b1404c846d21f63ccc28786050c2219dc24081ef01d111461419239042e0b14908808d0952002c06485a708a10c76064869d236a0c722cbc31f13a50ff62cf83fc874b0e94003431d88da002c2548f2b1e9249142cb831c874b186c16681fb1e4a1c5473491d70e3a3bfc38c8f4d1dc211e42328ea100de0e9230dc3050c360b0c04e82cd01b2236c7c480ee8c37027416680d911b6483c07781fb1e4a1c5473491d700be018c7d38a5a88a311b422846199e56486a304c69d16bd127e95283ef093d11f61f7847d10e1172e2328f2089ef022c00943e181c2334a175c1b9019a131a174c50d166509965b582650b7e369a170c53306110b6e2b883be85b313cc1bd8517241107be02f81ee85130a241a3428b850a259a00ac0151d690a2617a8396842b3af4077c0ef05c2000a077c2e101de0b6436d892b01660ba4532865f0516085451180c901de0b6405982db0516189c460866f1ec2297c2368cbf05d60a2431f82f285d7001c4bf87f30f35085616c80b301de001c16b871119be085417181f91e3625fa174c6a101dd0b8607782d90db624ac05988c10582288c68982e1065a0ccc1f080ef05b202cc1718a6505ae1c442368cbf18fd0b8607782d901661b6c49582c114460b8c1708a6505ae1c4464d894d042a)))) (q (q (ReplayFast.packedGroup 6 0x196c2f08049189e042c09086d105f6073c3489073184a465436982cb0b2104961cf8c8f09e22dfa024c493099200f42f0808f000e083c10680d30192031406b8c4f0236071c0e481c50372134409291950ba6012464545d386560d3489144c9824217840478007041a132406280a50da20f1439786b28993179c2f0865b011e001c107820d0b5e042c62781c9038a2c5402b8377099116460b2877682431554047820f041a0a4413f8dc90bd604846df45678d1a305a2a8d04301ae0ae2299cb9717122bfc60d8b9289e3059435a86c88883380c6f98d2b18362d721e1c3bd0ee5084604783730422023c2d78ce706e633ec68186430bb217846808cff19fa13c428b8561119214ec3b486ed0e9e16441e18b87039e074c65e8cf5059e3a321e2c1c70392495a1b9ccf90bd6340a092c20f041a0a440924211841e08344b283ed07e6258488f895e824b0834095821106e60486047800719ce048409283c50dc617846e443c5811e16bc0e581c9038a37145c88d17004e407c96485611b8217746e14373811e36fc2f58dc884e31af47024211841e083413f4161859e0b3449383ed125904f6430813d07da252a09ec2cf059a2382099c10b18f9037e4b2807711a9023e0708373041e08340478fd904fd023e003808f1986038406f8121186603840478cc30bc2110206fc0df041e083406c813d011e00f446a896912ca197c6a4408f86e60a140998373041e037c06c820d12ca058404785e10bc609d476d8f232576257a0b0c20d041e04cc1b98275038e071413f8e8304d2189c1388ec70542021c710408f841a083c06f8373011e16240e881d50b4214bc1e2408f841e037c10680d912ca001c2d780e1023e20346288bd30aca20bc2f58533001e073c1f6808f188104ce1b9820f01be001c10685e70bba17a474581610266072410841338aa2038429981c702660a84161413384ea09a409989b5049a25122a8c1c5039e0384299c00f023e20340378b8282c305840e78373000e04841068e8b0bba083c29980c50da209fa0b0c20d1d160dcc13a85e702c114ce06c810b08810dce0708373041e0ebe161800b05ea090a1b9c20f01be001c10683730b1217642d083c5024239e41d743c581b2259446a83cf12c10dce1b98555041e037c09e8007041a159c1e24441985a038c00e43c581b225944b48bf712c50ebe0708c3286e7155409e80df01b2001c107820d078a0f8c2f485eb08821814349820d041e001c06f813d0aaa0f142f485eb0882184c31085e3058604842e9837301c215421b9c0c90822002c0e282a5036e0c242998373089a0d3c24a83af21f5174e31b85d2888311b432884410ca50f1606c83c50c8d1a4e4b28d7f12d1191e0858c29024225944b488d508ca197c91c823f0f7d0f1616180c908da0f142ab835b073e3b141cd43c5801603641e28619971649ba2e9c0e11841037e2aa800701be159e09080e301c2007461685e1186515561068e78827b083c30c40df81b2083c1068525027a037c1c5898081bf0364292820d041e04f41418007018a07d4898865f1fd23d8438d894b12f21b1c7c886d124ba037c02f897306a63b244b7452f84ea09fc0528c048a4b11940fa919f1f81137659280e11615107e6fe8c1b1bd910262e98d2487330a3c73c40bf9d7a1a7c2388d55017d04c67678ecd0132011c48640bf817e04c4005869f0c4611c426e83990a5e102484d88c50a22107c34f827509ba11c41cc8793017e075c09886050cb6036494981d50396001c33086910a4a138c2aa85668a4b248405989d7058e4004482441f8a4a002c20f4525817e196c41c439989ba1a7c05f813101b2191c333852516e2188c34c81c70731159e44e89dc8aab365c727890e89c7280c80089cc89bb1a7c7da914308e203743984409863210221ccd285000d0c163498adc84c7067c3c440bf860a02fc06c826301fa4a4c69b43059f6a098c34f8623206645c406e8131246e1a7c06c8e1484c704c428882630c8e199c80b861484c7098c34f8471098212a427142638262214434f8399017e036407e848b03c22d7a05fc69f08e202fa111cd65166e35a460d8d0e82633fd43e9800b0d3e188c23880d909521b2c1828131032e15342aa828d09ba0cd41a59293082a2cd41118263001235541ba43358ae6159c07e4131860a1b2c3e981310d3e19ac19a86cb01b2015c36d4335860a1b2c3e983350263196c34f80d916be191c5b2813103c203f219ac0d90d3e196c3e986cb060a0a4c2458493066a32047fa4335a4f22d94098914b01f90c163658ff50fa61a7c06c819d060a3ed402b833521d51b6e5ae86d3808e2742182c7d31fea067432d830504251b2e34f879e8d93235c031896a8d6315fc00346ad8056004a354ce7b089210f441b463d804a18f2277c4ef0a3210ea34bc6970b7e170c57d469795a216f456b45078ae2141a178c2f10402081451d42f192c6081c4bd42bd891a122c20a841705760af417882268a0f045c20b843d1cf23a44283915b00251a363ff80850ff51a1e070827884c7193c22c82630efd0cee81082da82f305e434642818d4e0cec3438281026e001c7e885690b1a2b142a983bd17ba142489f45b78b8616dc6b642ab81ae4b92140c137000e1a1c2c68ac506760a0415586958c360cf2155c7ff0ff6154c30092a68503) (ReplayFast.packedGroup 6 0xb148aa400f81c2003c0718015000e3a4c0308179023e4084044c0b519b101860ae8061177a08bc63c4061846208f45d64015800e003c00a819502fa038c04485711d2601840bc80d9176e2e9c5828c1b176503660d280d9046e310c0c58b1e81b32c4461c8c1b18e1018674985710112047c81088130d0620346208cb3193e157c5b4401d88da46da007c007001e038c0d68061001e038c0d6801d150a2a1c16180c909260a8c73a401d81c60074030c6430749007600e81bb01c60b0c150864301bd0076071800f183a2eac11c823f18ae190c633401581c639e40078015063a001a00ac2e103d2038406c800f0c8618ec1d2869d002a0b0c00391ff09260eec030801c83d3038406c800f01121e3c4ba86430482320439783a504c207a40f882a11a6d005646f801512cd03660078007063a038c1208643000e0364355800f06c239e41f085cd03d6029a1b0c64305860a840708e7907490c7607180e11cf206b613c826b0cca124a06fcc53047e2ea200ecca7063a30a2007c0070092036435582c301be48442d181d70c4647fc0e5866b1a9e0384064800b01c609cc00e8151001e0d8c17983b72561003e17082c30cd612a406480890d062a945c18c411cde009c64f92a109e6003c03092c881bf0b0c14e80e301c2037c0d6801d2146190c09541ad9cf23a4c0c781ad01f1037e16180d90bc2037a170c0e1075d0a5e223841505c108d650390551475020614b808101dd06c68988006834b32b411b8c7482bb31ac0ae8bae8317306c6504179854244920b1c19b04e504ae09581631b6a08cc60a4163847e08d45fa412b9a0a2f3c11b8ce0816b062c65940a781c20e92044c63f0ef6038c044864b0fad022631f80a7065a0b044468089224a038c0bc80968113029c0448137065a001c31f877b016903a62f3819d0425029e00380e90c9618e4324863f05860a8414e9211099a029c41b80b4814f03a4161829d2422038405381d71c55029e07482c321fa0a7490884cd0542192c31f80a681d303640b180e8814f03640858cd9023e029a074c0e90c7e036416182a1000e1aac325854f0ab204ac05a417982f22b7c55e8239150105e60bc823b047e29f20bcca7b047a2ad20b8c009205606e20b1c5e70d5502d607180b517ad05866e68bfd046e366205ac0b51781022619685db011104f6357925681bf0bdc35540a7996608ec61640878396372a03bc5ff1cce001c3328e930c1a2a3c07e80e5042a0acc73790fb00ee133c1b040778bfe399c00386651d262a3c31986410c1a190c07280fd042a029c04384590436002431f82b3254214dc4a082a721220dd403b87b50cb617bc90d81e303ba1c840d28163027a037a03bc5ff1cce001c74986650c7e0954321860d151e03f4072821505664a840b080bf02f201da0b0c5ff1cce19940038e9301ca18fc321816101fa2a3c03b825502e21a842ba81790c1a4a820bcc2650d2e250472d41719d262a3c07e85ff1cce18cc31f86430d5605c40dc80a7043619ac92591ff082e4a840ee85371ab606940b1813901020fac7aa4161826e3a4c32183050bfe399c07282730c8218fc005816102f20ee4206915b0216004c2558875082e4a84112866b0d5505e609b85ff1cce09cc32086330c7e190c749800b0d5612a40b883090a1e0efc83984891a9e06a43748013010e46ac21a822482e312a433483ad1002102a053c00b00263a1c31380a682c303743ff85ff026e18fc13981611c4208940048fed247e013a0b0c0dd0ffe1904319800b01a647fc1a292471d0e021c355845d0a1e3e1203bc0771ae201dc547860901ba0c1407e8215056601741da8d650ffe18fc12a81610b3e06c40bc817082c3037410a80d30ffe1904319830500161ba4009808723de095c6ac407781ba0c143ff85ff0016034c0fa860d01fa2a3c10a84e9054e0acc0db92ab21220d2c0d2901d03ba076c0598e6f2542250487d84c70a6e0584319869b00ee0b3c1f241619322450c0b081a689d3037418282b3019239bc87d80dd021203bc08287ff0c0a3ba41368928842b15dc8fd805c80ef07ec5218105042a01dc49744e59c0a070467f44c9a342452a249c2c305420f82204c5ad04c90f160be8e7886f312945564331805600bc0f48d3703e10af66348cb5195e311431e8b2084e701241094211822e046c07e420f86061604348420d9b0a28dc1fa8a2883e7434402640498aaa0122092c0c50845048617b915e821b097c13081f28093023c024820f0cb642e409080c5000e02941e28049011e4a1425580a505f60f1492b810d1f22083439781d7039e012404785dd0bc6189c13982111d3e04941bc8e750c020c242768e0b1bf634ac70181b316b9084615e888c824b142406e8658821b01248b9808f000e139427491cf23aa112494286711ce9012632d820f0092049408581210da2073c32d820f024a042c086812105f6091c1068007011e17642f585e10bce1324303862b070200f4297808f000e18ac32d85af02ca09c42a0821103461da485b8408824b0434003808f06610436092820f011e196c2648049007a046c0e381c9038a00ec263810b15360484737834d23f60acc08641258092132401e85e70bd6196c047820f041a124c08d81c7039207147d384c702160492249c4c9041e083401e85eb0bce0e7c84e8007011e)) (q (ReplayFast.packedGroup 6 0x16341254225801e10542c6811b0ada0c220a5c00f02963a4c0bc8d2e8297003c7498179158a1634125814b0449092e2b4856b22c108960078e9302f216345628509076e45842fe800b0611052e2ef84df0826052a0bcc00f023615b4284828107760edc0bc81b901ae0374209814b15360f2a0a5c4db02960d3c5b8417982f2166c7bf4179801e037402d82248297052c0bc4237801e2bd2118c00f0a4508660078dfa842f003c37d8b8c83df003c7498e790ef638040f7818f1b8206ec06e823d181907be007877b03de37d46b48e931c02085c06e8c90842f003c73c8c0d047a37040ca807316a907be007877b204237f46b481bd1a8a44947498e0115d22bac06492a10cd615d46d481bb01ba08dc60641bb801e32420dbc00f0f6505c6007850300b618c415c413d801e38fa079c00f01e504ce00787fa81c7003c64c40ab8672057204bc097009202ac2fa86a7012e012405585ef0bea1a94071800f01fa078419a81e304220bac08540e3801e012429840978092025a053c00f2509025e00780ab01fa2a3c30683b90a2a029c88780e30bda193404b40e39a6e166c064805b2541029e00780a701c504ae007853081c7003c93680fd0c1a2a3c10883fd0aea117c29840ab809202aa070c00f189d036e10a85308157156474580ab012a192c00784511a06070470440ab801e156474580a781ba14c204ac00f0ab23a2c3ff868d014e179c54780fd012a003c2a2854f00b61564745800b0d1a004c3fd8171056220041da910e814f003c2ac8e8b014e3acc2a386270acd029e2ac8e8b012f003c34680950ffd023e2368094801f003c07180e1012d003e16180e3001e023c0708bbe811f02ac74980a701560234064800f011e09bc5b88803090617f473a40ab81c20234007808f20420b92053c08d001e029c214857101c20b92053c08d01c2002c053829d04860b0496590fb08220324007808f06f20862047c0e1011e001a053c00f1d260aaa047c00f011e20ba04bc007011e003c417902121420ca4047800f18aa30cc0dd8c68811f001c05580a701c6025c04780e101b6003c055829f0396360474982a1042d036e0558097065e0ca4150820b025e04f2055c2c3012e02ac197832904d207bc09e4097812e036c05382c281b7038c749809701c2036c16140978496025a06dc2a10461025e00784fb0582038c07080db0aee06e426884e118de3a440f7809709061a2204bc1b909a23a44071835f025607045598a79012d029e09982a101c6029a099c2a1054a180c0db80e1026506de005800f0ada143484786d50ed6343415e413385420a9430181b71cf2003c31a800b069609ac329817d02650af6678842b20fa0c22155c0e116890a9e6048bd518363032151c62705e50a5e1a7832a8503142419242798d0e1ffa135c193237509a6313800f038a071c1348bf1192d094625484948463003c5a2413d801e132a099c00f0579020e09e8458805b003c01680e50192057404181c715921952041c0e50192046c195833104e606440cd8b9e805b057406b808304e6072c0c8819b033e071c01685e121ae0ef41dd813315522a8c54b8a9f150a1a04550413395920eec0ae800f023e40647d686aa805b046c007815d01ae020c0e3824304e6067c0cd8191039600b4099804904622a6454d92a11cde323c19b8c90834b15dc5f1402d81ae12945c7802d0aee47ec40091a8805b2e3c0278031005a020c0ae800f01ae071c139819f033606440c281cb023606dc0d282511f5a11c41dc92eb085618cc28a4251971e12949508e6d235106960db811b087a112424584c31a660a5c2a88c488107003c0418251153614c486f800f0106094406b826b171e06948d4426b82ba003c54c81e104c215dc1d882f710d109861568be284a30edc56482af044b2a6c128408381ae046c0ae800f044a013c0098b8f082e020c04281eb099209845648e95153619b43558b53086109865c7815d001e14c419d84070d5508960158031005e003c19881f1036e08941db83bb0b9a0f6c8e385ad09520364128cce322c10896112800f0a6108960078a9b153208940d28fa8844b003c015802f03e208940ca927d0096035c0ae824104a23e9c30c8c8e84a30574355862305ce3ea2120d2a10bae08c606c86aa844b39e40ae800f0a622a6c1dd85cd25562a3415583c283d712442bb41e983d2170464241e99bea16fc6b341ad9ad637f42dc8e04834b39b41dc80f082bb06b409b8007001e0694749815d0a6106960d68137001e07a40d29021208107a60f4833d000e0e6429841e9800e43b493d8e230a6106b60038137001e02f20d2d02100c105e62ed85cd22ce10c203bc5bd0b8635aa030c17901ba018409b800f00ed04e609c90a703170fbc0774179826e003c0038061050214c409b800f02bb43b477d40618502057403080df001e021407283390ffd057603080df02ba003c89483390c35057603083bd221d047e56482b31ce9037e1588ac8811302247034061801e001c128806081b319ac8fd40c1847e33f2044cd01038235ba030c137001e03f403082a70d29018609b800f01fa001c3068a8f0aee06e48fd84e1044a0b8c02e833c801f038c007832d0a5a003c1968333026e001c030827904d6334c55385ff253e105c06040619d2601840bc811f011102d6308923a802b) (q (ReplayFast.packedGroup 6 0x14470485d707a2017c01480271ad62bb4577800703fe07ec0778a37079e244c06292a101aa1a2c5214077821a01460078029004e35ac10880211c0a2bb45778df700e201cc5cc8b571926079c6f1805101a6041c7ee872f0ade2ffc23781e30b520f541eb85a10b5603f40cc8dfd073601dc28983cb1211014600780271ad601440ff800680a3003c0108e05004e35ac6fb8071173201cc5ab81e70056014441181e301f901460078dc3004e35ac6fb8c931c1201c45cc8029004238145768aef1bc60c1c02885d11bfa05d42d0861903ca0ddc692824d0a323a348a686f280a302041ea805d0d161aaa014c00f004e35ac0108e050052078c07e826f020a01446fb807316ae2ffc1ea833a80a3003c0108e0507a204147048bff015604fc5ab4029801e009c6b5800703fe00847028aed15de2e640388c931bee042406980dd25423824607865d0bae02ac0778dc3015e4872013c00f0542003c137802716ae00a46e180dd015a303a014c00f04de00a40288645053d0146007802716ae014469280211c0a075c5cc841f00de0ee46fb40c19cee295a014c18f04e5009e00780211c0a00a40078e09001e03046fb80211c0a0144692827303aa058c0eb81510322067c6f18dc3173233f46fe824d004e13d428c813b0de61d4406583f50a7d032e0078dfd09ea34946238dc28183003c01e826f00a234940fa80211c0a0f8c0eb84bf00fa2e6413990dd0d8e3d940c88dfd0eb61e4467e85c519d642640774051801e00840e88e048053176470440218052003c6b5800700a237dc010858900e201cc0fd8b9916ae324c01590df021e17bc0d381070e523f72028c00f004203040ab8d25030237f40658b57005235ac02883b91bda3f24279837f019d055e00780cb16ae00841dc877b083d04fe0178dc2821f045c7ee91fd07fe2ffa065c0cb1fba003c01485890042055c0cc81ad1bfa043c692805106ee0e4409f4157801e043c69280cb005600a402885892242434c1bb83911bfa06b409fcded000313cc000410f998a0082065c00f0052032c01091ed198a3492065c00f004200a46b590df1bfa145c060819502fe370c69280cb1732043c70386bf0ed21bb485d8f62821f3a4c01040cb801e008442c86f30ea21afc7498e06818339e40104029801e014401080290322064c0bd8b571bfa34940d190bf0de61d440608ded09e6032a060c5710041014602881510051014600781511ad6014414e8b5680a3003c0108d6b02a23314692815f1d1637f2014c2ab04e500860078cfd004200a4060810f16ae00ac007815115da2bbc8698dfd02b205bc0288d24821f003c0b48157027d0306007826f018203f40148cfd15da2bbc06e8c0f046636ac0878214824f01741598214821f0acc22f410d87c62c3a060c00f19fa03045ab80290042043c0e781c903a634946a3851b217e159437783b91bda0d2427f874b0bee002c155810d222209cc6e181a9064208e42818c0f1ac21bdc733834d064e0872086c00f19fa03045ab8021039e349485f802907721bcc3a8851b1c12003c6f6813701d237f427a80cb86fe14fa060c00f0042049c0604029801e00a45ab810d0196049e15581628197003c010802916ae04343978269001e00846fb802916ae04342c481271ad616ec07e818319fa37f427a82110d5a00ac5768aef1fba0ddc18b91fd034a077c0008bff1bda0e5c06582b31cdd060e0d0872e824f003c67e81271ad603f40a9824a824f003c67e81831bfa05640934183801e2bb4577862c827f35ac093c1cf1a490436007802100522d5c060cdc3001e33f419082390016303c04286ac8053003c0608d6b0052003c0178dc3033a0a92014c00f018235ac67e8df71bfa13d41558273036634940c18dc3047200a2060c00f00e637da010c00f173203046b5802100da2d5a017c00f015a00a660780dd1925008600780c11ad633f42c4810d005200840178d2502a642ac37786e5024e003c07e8aed15de0ec40f88e0904c2034c0164029821a00a4203804e80a301446e1410d801e2e64060810d1ad500a600780c11ad62e64014810d80e237da014c00f018216241588029031a00bc0c481ad1b86003c07e821115da2bbc18b81d9027e4a840d28de301660acc1248daa8053003c15880c101fa33f42c48aed15de0ee41d88ded03e213fc13082ad021a035c06390890051049e09383b91bd90ac63a4800f19fa03046b58d2502a62e6401390ab0dde1c9407e82110b122bb457792ab07720ec46f681f1003e13fc1308355062e0ddc75e83708183003c2c480c116ae0aac5cc8cfd04e60ac40a88185033e38c469286f11bf90ac600780c116ae33f486e827302c637f40c284f5021b003c0a88b991a4a1aec37787251b8633f41dc8ded003e0d543dc8377083208e48d48c0e818300f400782ab192603746078cfd04e60304007819d021903060078cfd17322d5c155806f192609cc15880dd181e03040c1810d8472370a060c00f19fa351c0a88b990b1234940d486bb0dde08cc0608e991b56381c2cc810d0d810ac600780dd181e37dc1dc81c51a4a08e46e1819d083d0aae00782a0854b09cc150c1371c110a7e703800f01820374607429d801e05dc0b48dfd1d1633f2137c00f192509a60c48d248497076c6924179801e34ba0a5c00f02963a4c0bc8fd1158a) (ReplayFast.packedGroup 6 0xa460308a2905224a5c52442a380c212645148ecb0f5229240ae8207148d0a460308f89148e0d0c514428f889616ec0e48eee850302641f68ead201109fe02882c302d6137a117c52d0c860c12113c6010bfa14b20f5c1b901f905f60be8e79000e0124055417d82fa4084024807682fb01240be813b000d05f62ac81eb02fa06542b8844084370314263420b862e13da0f5c1eb1ff615640248e931a1203f20f5c00b03d616542ac84e7009240844c341eb809215642f683bb0be50586064830a82bb0e2c34e80bf00c2042c071413f82ba252c0b081eb11a2041c003866f027d07ae030815d129625140b080b3017e253c0d5c09905a2058e46d800681d70dbc075416182ba196c4a5413f80c225140fd813e82bb01844a28145a45e1d8438f8283036104fe030813f04fe05d209fc0610521047e056829d01ba0d7a072c2811b9e0c92055c07702750186072800300c20574055811e8277055c09bc13b0749007e00f82d8823f037418240f981f20012072c0e51cf1043e84781b681f3058c2d883d681cb03e416e80e481f303e4105828f027d03e607c80e4820b07fc8be40f99d26057405580dd021e3c6c07c833f06e208bc17040f9800e05740828ebd015604dc35380dd13e23a4c81085710a9e03e40f785bf01de095c13681610666106c494410f8d4e001c0ae80dd13e23a4c810810501923a4426984d1099e1dec2b88ebd0d4202ac09b8117028a07ac1519247044e00240878837089e06ac15990211d26170c06e811e835725049508408821f11cc02781ab021e41cc13281dd01a9043e21f924701ba0ec4093810d821e04342e141eb81de119425b87591e9a0a8c059826d086624a20a2cebd02ba0414064813707c605149239073128216b413281eb01dd0516055821b0c4e051400941eb87c60324923907304da2504492400f801e07aa133c00f04cd07a600781e8854f003c15345c5801e29c22e1c00f24490a5e00782968a67003c299420f801e083a220c00f0881022600780888423003c10845b7801e16da0b2c00f02c916ee007860c89cb003c2724223801e088a1b9c00f06e5048600781208b73003c2e345a3801e1aca10ec00f043909c600782708b3f003c3714123801e048a2c8c00f0b3d1636007862a8afb003c3034575801e1a422b7c00f0b19159e007857c8a6f003c29b455f801e285212ac00f04a9155600791a0878f003c1e34551801e36221abc00f06ad0c8e0078322870f003c1c341a3801e068a1c7c00f071d0d6600783588a9f003c6774547801e2aaa2a0c00f173d14fe0078b848a63003c581452f801e26b2296c00f24d9148e0078e30886f003c21b451d801e450228ac00f24f9144e00791ce8a1b003c8e84305801e0c12284c00f0cc113ee0078ac489eb003c54744f3801e425a12dc00f04b513c60078fa289db003c80c432b801e0caa274c00f1cc90c2e007830a89c3003c57144df801e32f226dc00f157113360078ac08997003c57544c9801e348a249c00f1be112460078b928913003c6de4483801e37ca22cc00f16a111460078d40887b003c6b24435801e3692215c00f191910a60078dea883f003c68f4415801e2e52209c00f1bdd102e0078df887ff003c6b643fd801e2d621f0c00f1bfd0f5e0078e0a87ab003c5cd43d1801e37121e7c00f1a4d0ebe0078bc8874b003c6814399801e33fa1cac00f198d0e460078cf686f3003c6114377801e339a07ec00f01f90dd60078bda86e3003c6084363801e30221b0c00f18d90d7e0078be4867f003c6d6433d801e2b2a19cc00f15990cde0078ae6866b003c5724333801e2fea198c00f160d0cbe0078c8a865b003c5a14329801e302a193c00f15310c860078a68863b003c54d4309801e29aa15cc00f05710bce0078a6e85d7003c5a742e7801e2d52172c00f1ad10b8e0078b5a85c3003c6e342c3801e343a160c00f19a10af60078d668577003c69042b5801e33e2158c00f17110aae0078d14854b003c61e42a1801e345a14fc00f16550a760078c5884df003c5ea4269801e2c52125c00f1b7d09260078c7c8467003c59b4215801e2e5a0f3c00f170d074e00782b48367003c6a141ad801e312a0d4c00f1a15069e0078d448343003c6a64199801e352a0c7c00f1a6106360078b308313003c57f4183801e2e420c0c00f16fd05d60078d5882df003c5a44163801e380a0acc00f16b9055e0078d70827f003c19f413b83820012072c00f000e000c09b80ab02ba039481080dd1d223a4c26881b9244a047e087810d847a043400240e5815604dc003806101ca036e00780fd0c1a2a3c06d410f801e00145ed81bd17c904360078d39037a3562084c57f00090396007830502961fea06fc00f019a0bd415d40d5801e3092067c00f191d032e00783bb01f902f600790408103003c05e4003801e000a03bc00f000e34bc56483b715f201dc2c2858302360eec0404077801e001c6978af9046e01dc057c0df023d020684380c9079501de007908f2092052c70a4051801e424c6b4815319f500a600780e4804f12a41ca869a8043003c2fd4005800e003c03b80271ad602045cc806d16ae00a40108e0500a238242eb92ab02fe34940ff80051bfa0ee46f684f30a3901de0078027192601dc7048051005200847028aed15de03f406982408103003c0108e0500ee))))) (q (q (q (ReplayFast.packedGroup 6 0x196c01a800b009e019424c805305063b440a68383058a090c47c40a3815202f4051847100a6467402781ab05a2001c04c804f03f6236c4268a10814702a405e8053009e197c08480a31b423f644e74109809e0d1c046865f05963e62082c0070776042205ec061015202ee33e86ab00a6038a054c04900c2002c029867d0cb6019405e8105017602a419783030ede0b7c0144105809e0b3c16589ce817b196c0328105017a02ec05440bd80c2013c32d806504ea0e0c1468053064e002c23680e3053a0c74321864b227648ec78e81bb04d204b40bb80bd11ae097c1cb410580c2013c32d806500a619f428a82c5017602a429f83e7095d02ee32d8bf700c902a60278e251419028e02782071421014e02782b700a602ec02780a3005e162c94140a38146013c02982d1015227f418885890e2a39a454492308147018402980e70215014e0518053009e02ec08280650932049401781ab0b160fac3518b4a824b018400841058cbe002c0518053009e0324252810703563d8448c8d3f01d611da07fc287008a1202051c04f241e02dc418883500ca028c08388f88177013c05d865b020e247444a8893014502ee0278065016f3be491740a98506013a041c06507da49740174053809e014c08380650106013c029810700ca3b4491789cf0ec21c7c43a8313050e254a029c053000d028e04c82d105062332029c04f00a6196c03288ff009e014c32d80651206020e23282cb13c1014e02780531422240c16880818132236a029c04f13ea018402782cb021611c425287d1123a0b4c0178edf0afe126c00289191fee0c5c380404f80c2014c032804f146211948cb87591e9a1d5c77585430d9e28ac04089db25ba0234930408180c2014c032808108ca465c3ab85430d9e28ac4378083247602dc30286d713fd020e030805300ca020423291970eae150c3678a2b10de024c092404f8102031407f80610102014c0418a2f00ca188c232804f086e27fc47b8006809f018431180830102014c2068065244e28bc7dc875b0f160c0423292570146013c27e80a900da001c47b90f31d7227fa054c06100a6020c0329227081a1052041c38b0103018402980650106020405484990cd60324486826d0b3a00a4017866b1e82469c162862f0c52358415c40a980c20204041805300ca28bc9138fb90eb61e2c003867b0b12496a040c061121a014c0328081244e28bc04186ab000e09b42bf8ca9077632d2040c0610092020c064890d00a601941368029011a001c437817d01021d3414e8a2b03f211b41a7895f197e00b42ac814081070184486805300ca27fc04190c71461020e0ae806100a601944ff8a2f244e3ee43ab8eeb1e62001a029c0bf00c228c432f808300a624344378ff701520f747a1805f08aa0dbc53989db017627fc082834f1d0a082a082c06120aa28aa05dc06100a6032414c821d12be398c1428131145502a60308a3100a624342c480a9017627fa054c38905ae02a205dc0611462197c32d8a2f010616a42d283ab094a21bc06483cb1cc6001c515857f0175020e0308083017e28c2041c06100a62434017865b041a28bc2c58105000d014e030886f020e19dc16286c5145e02fc2388a31000e46740ff857f176200ba01ac0610c4e05740328465050600d40fe841108da197c3df80830706181418e8faf00a6301c13441fd8506197c3cc8383123100d61418065014a00d432f922f0f321d8438f831304020a644b640359696029425586270016182c01a834f016f2d2c05284ab0c4e182c01a80c923de004a041c4650cbe1efc3028cc080cb018451681fd14a2197c0328f4513cd019603081fd14a2197c0418a0f145a0a4448d80c90da201947b080b7149507f60308a2d0106283c254866b000e0bdc090921b09da021c07781fd0afe0cf4057800481070184041891b145a0b241518a5102163aac197827d05fa279a041c06105462944516815d01de081c03082a314a228b404189e702ba03bc16386631e4a226c38b84791dd6062e90c80068107018451682a314a212a444780a505fe18bc82a8a4b08220574236860b010611fc731831906de00bc0c582128547018451682cb0566246c38582a313cd0ace0308b6f14590a8e43a82fb00ae4324175429180c22944073810b000e02640fd82d111b60a7402480ee83170fb40c5424d80c2086412686aa8427084c003424d820e3eb2109c1fb04261b7c2064213857a018443a8212835700bc0d5891b017e247c32d891d0b16081c1f782830d6213120d5c1ab00c200bc48e83eb095a103408580ce8357018425681ab11f2042c126891f0092389448182ef0a2a0a3446b8057180e46e2126c69d01c506ae017824d0356246a126c0bf123e1c1432d891c835700bc25684990efa1d547819117123e188c0ae891d081a06ac793890283571df43aa8f03222e247c1f684990cd6081c7d58db3057a09346a782ba816f029444780c5069e47bc211402f80c202dc522888b145202fc524865b0cbe291c0d58917068e041c33b808d1f5a19fc16283bb000e15fc7af802f04d106ae0308a29016e291405f8a490cb606ac52340b780c20a4448b8a290546282c232922f05061d8405b871f148e3f042598201149225ac768887513c90a8e0308a290522245c23282831c4a02dc524838b148d0a4614882a31415) (ReplayFast.packedGroup 6 0x47e3bd82668233036402e812a80ff047c0ba403f83fe07ec133807f056e00fc190830907760ec40028591037a06340a580c9055a06b414481190262456408041ad80060904908814c82970d0c0d2411981e24434883814b0b2101fe32d81f904ce01fc0ac80c10bbe046400281bd031a076c0ec832302d7086c085407f83f2099c03680030182177c00281bd00fe101c0ed81f3002101fe248821506fe010e2038010807f01b40ff81fb04ce0b8415b83bb076200fc10b83230b8a0bcc248821501ba049c1bf8369002100fe00181ad04ce07ec0ff83bb000a03bc170806d02d6127414c8291056e0f8c1fc8473074209b48ad836516da01ac03f88750166026c021803f1f7211943aa8733079a0f242b0847b07521d1c35c861d0c3e1e0c2c741ad84ce12fc130818f880a00420b9c173000e030435483bb031e072c15d81b7097e034c950868b0299063e00383bb000a07bc2b885b107fa0f3c60d841282e7001c0ff83b9044503060d685df0bd6063c07e80c101ba001c1d884f50b7605ca060c12b06f20a9413480c10375063e32d81ad031e0ee4203801104c309a40dd837f0855063e0d685eb0772101c008818f046b08cc13f82e4831f06b42eb83b9080e004419f83b10bd6177c10885af031e08d41908309031a037409380d304c207c401b810a846b001402080071d4e07ba0f9c1a706fe11420c7c1ad0772101c008833f0bae0d040d185df000a17ac2d781af0876063c34784f9085106b61818266831f08cc14f82e709de06320c1c29f07fa13f41c68188827306b406e837480af015c09c416b808e004209cc27305c20a7202bc0dd1d16192c31f827880a301bc0c1402d805a034c06e80510bb614041638f710bb609cc208833d077a0bc431f835880a309cc8478051094a129c26d8339099605ac00382e103f6177c151825d07da0cda028c051005a034c139813900ae0b8419e818f1cea036606c814c80af00b425f8389009a015c1b683bd046904e61c485df078501461c486e70712015c1dd8273211e0f5c02881f302720e240d783bd000e0e6c2b7845305d904e625284a702720cda0f9c5cd071209cc0d781f287af1d241c443a584960ad615a823906510e261de83838776099a016c273053a00b413483bb070d00b60038273005a043e087813c82e7049c117416d82da17042d983fe82db0af42da840a82d305a40b9823302da0b020b9c17302ce13720b4c16f06ee05a40ba427f86fe10f2028c05104fe13221b8c0cf08560dec0dd436f857a0b941bd843c86d315741d0906f06da082a1a1c0c922490d061fe841306fe0f8219fc29f083e0dfc2644267873e099c008400d801a0a5a025c04b00210cce005862709d61b7218cc14d00050c2e1b480108607025c00342ff806e086a17ec46f00210bee9318010846b11bc1cd406180c208d2120c061048103a603080e885e30184178420f80c2083a17bc06109c50836030820c8517018414542ef80c21602170c06125550b76030847485b3018448442d780c20f92169c0611f5d0b4603092e8859f018486d42cb80c245b2163c06121850aee03090d88573018486b42b780c22202159c06110e50a8e03089648533018443f429180c2220a142c06110f509ce030827282170184085426d80c228da12fc06114710976030896084b30184500424d80c22772121c061146908ae0308a02845301844b3421380c223520fec06112a106ae03089cc83170184502417780c2213a0a6c0610d550506030891082630184489412580c22402084c061060504060308a3a81a3018452140c780c2290205ec061141102a60308a06814701844ef4097877a01242b880970192036a03bc5db00ed025e2b880a3077a0ee404b850f0092025c2fe821101fa016c67885450bdd028e03083bd076a0ee440880a3088e105c20885710b7616e408d809704e6004c7ef804b20fd028e1de83b5092a15c402484f4813b00a427880c701923882032c39f0021013e1a98010806b0eac7f08011809e00440a28064805f07ec05b4011802200d432d80bf14a50046027801104ee00bc05f806504b2013a008c01100ca0d0c02740118022027447c8833020200ba04ec04f040e00bc008809d00ca0fdc71480a30eb61e2c7fc89cf05ee001c9169210813b02fc017c007006a00444f5804f0afe0014017891f00a60194041c49904fa3eaa029c10707763eb2017c04f006a004402989ea802301842d7802f013a1aac03280350106284c071826d00210276027802f006a020c50980c90b5e4a3448f8099000e236c2bf82c5000a14747e88587233245945264083805e00d404180118022247a041cb6f009d0046030802f0b5e1b7c7ec808300221034126402f805e02fc04e8065093240fc3ab8eeb0152062c48140a9805e02fc027809d22ba06aa017c0bf0c5e013c03280a9017a461c2c4804f000e47fc068802e817b02f41628065009e48bc3b0871f0eb23d343ab85430c5e1b3c3e38203141a02344a980b5113d02f603284991b66013a054c2c90186198c1a084b51cd21c342178ee681470b242e5409d8456017c02785af01060194114802f04ba10341038313057a09d40e7845680a7027416688da806b00d40518053009e02a44498895102a483c48e893d016502a60548053017704147d640a980c202ec01ac0a3009e)) (q (ReplayFast.packedGroup 6 0x968688316804703f42b4856b09b2134411284fb092900866518ca50b6a317a00dc14d027500660118958802f35dc1bf8d7a800700fc013800321fa39ec01485111f6e0104001806d0052144401f802721fa099c0128019000a005c139817b02a2045c008840d06820cfc01d83c10ac2008400d880f010a14140c44041800600fc01390fd04ce00a428880f1080a004401d802120f6006a01dc027007e000c87e827302f6006400281ef004a054419f80411d4d00a67488002804b006400b803f0006009c87e826704e605ec0a8817301f1008600c8005002e00fc001802721fa09cc0bd815108b20ff417382e3066213e40d185b10766481c29d401b8032001400b803f0006009c87e827302f6054422c83fd053e0b9c171832d069213e40d185610b6204442fc4019807e009c00190fd0705005e013803f000643f413383bb007e009c00190fd03aa075c0e5827302f605440028533002e11640c6829f05ce0d2427c81130ac6016428c90a90dde3a64392874b036a17dc149855f1d26458c17183b30661005e0018e91007e072c001802721fa09cc0bd81d70a6606dc0ea85671cf6134c28881ef0036008400b80188043122460d82a08037114460d81a8802f016400b4019800600fc13981ef02f61bbc3b280ad01ba09ba00bc0050ac607bc74c8725036a0a4c14a8017092610d48b1823d054d005e60d80190556458c1c74003807e000c0e88017007e000c0e585d50036168c13981d70a1201bc2be81b7004212fc0534021863216ac293401b8a022cca00bc02704ce0eec013803f0006072c00285a30b1a008460d8391037e1142001c003007e071400b40038036005c012803f0052071c001803b01b2021c0a6403b804e099c023818e805300fc013827302a20304220402589ba009c00d826706120c8400b802509d20d5c17185ff1cce0ec40938028804b0374134401b802e046c01f8273033a006c26e816f047208ec116833105c60cb428190430dee035c1a683c6803700fc00b802704e6067400d837706f203741d780dd004a096a00dc273033a061c0e4801b0076092418e83270a82151c11683610dee0ec41ef403b84e6067406e8279004b0c142ff850301ba44fa00dc13701ba006c15a806f03ce0f5424881ed0561006e028824a802f009c01f8073003600ec1fe841301d213fc00b827302a206740c383bb07a20f3c205802506fa016c1aa40e9804e0e0c00d403b803601cc01380e907060c24190803b007e09cc0ce816f1e5a15a42a98239066103a60398027007e03a4133811f04e606740c382390231047e00d802701d2099c2808073007600fc08f8273030e04d40138267007600fc0f680031e5a0ae42669007054904d619b83350652035c7b8411f86c6037421540e98776006e0398027007e00142d18271037e11440d0827302a203a40d381f31612006c09c40e9800a06fc074859f047618fc0cc40738732009c1c88073023e00fc26e81350afa0b3c0ce859f015a0ebc06e81b6826b00143ee806f0e46079c37681cf04e600840a890be823f009c1c88073000a13e41ca84dd007e099c2c683e306fe145c2d88273189a054426f8b090ed23a243a783730aca0b440e781cd0166163c284857505aa1662039c02709ba00fc1c18273033a0de41bb80dd00e50466125848907a207b4150405b8e461bb413d81348077009c01f85e30bba099a013c3bd007e01241da8571023e016c008814b004e002c2528119038a072401d805c8297016c008811f0ae200fc1dc83b504e605441de80050916121c08c81cb038a072409380dd046200441fa80470305046602385a280b700fc024800300b6046406c811900b600fc02480030ae209cc0a883bd000a0c642ae867d0d16163446482708233046408fc03f0772047c0e48269026f033c0378180823f0ef40db4119877a0ed42b8805b007e0124013c00301a604640e581c7004e053208cc5b904a20c6202dc57107720ed401f8273077a12947ed805b00ba105c2dc828f0535016e1dc8fdb007e000c25e835d0ae209cc1de80bf0aba4aec7398c6308aa002c08380dd062a409c02d820b041e087c3fb8fec80ff001429181cb0afa16f42c64073815a0eba036c049007f00fc1de806d04ce00fc280807f007e047c0398339067a046414e411f807e0c84184811904d101ce0398387066e0cd408cc0d31ee101fe01f85db02ae0864039815880db0eec01fc03f046601b408c83c500fd00fe036811f07721dec01f411980da047c1dc877b007e088a036c11f000a164407e83b9023207fc0fc81c100da00fc09581e703c613942b081db09be009482d867d026e179425f814c8247076c1914119823e03f41dc8119002208d427a85bb0422048c06e80d706464a840d281e30af219b40ab85e50696015a091c2c106be08e411f85510c8a022208cc11f01fa13d42dd84070762101408c8156823f048c0d681df01ba052c0698353023e16ec27a859101fa036c03981e306be0b041ff81db058607b421e823f06ba39bc044866d0c29077e134807305390766242833a829700440a581ad8a6e047e2b8811e829700140d681bd03f2052c091807307d20c841848591031a09a40f183fd03b6077c2b0829f05d6146c81d87810d6e214c85d825302de0cb441e8127076a099a0d6c0470465052e0ff83f50579) (q (ReplayFast.packedGroup 6 0xb7408483f5146502661418480812304b40978f1c810f063c17d40199b46006405b4039893604a2019c65b0019006600582c50072006433b805480330264256801d00720b14005815d003227645fb865f13a611943df8605072e48ea00cc039095a00cc100887512ae024400c4033840211b42088039014a189c0ae84ab058a002c92b803310ea455c23287bf069e0c6a01cc0a900aa021c103800d02ba0b7401c890b08ca465c32f87590f7e3d34302923b05a6023475b88d28073081c006815d05ba05f40548055010e0c1c0fa84992472304c046803d21f648ec4538039025a190c0b440a98cb60266103800c810f12b400e80870b2e23d2043c087051a08044ab831f11a5021e25682c503ea042c28a40398132039c18382c5095a07d423684110016081c3f2810b001a044428a80e3052e0c7401c80c080c31684006401d80aa00740ae806100aa3b44043809b04fa1f94074824710d648bc29c8761011a1c7c799830d246e0b1417f4087848e015408580a9059a0cbc13b81090f4a021a054c0550216038c00e8ed10d3a242a043c15d0019018613b8055093201847d5800d20023b441c58a2080c3091c02a80611e1e0b1416e81f70039018602a92411209015602a815d001a062c04389d504ee018404d8ecf230a287438b87190e063d344a4811921f6443c0468605048a24843f084890c86120a043c06112b20a340c58283049221d4085407580920032030c06102160154311804502a212a4193853f04d2038c32682ec80c3062c1438045040201547f2838b142e00341f7853d062501560c58a2500aa2564100806113aa3d447e94061944a197c0c5805512b20804022828700c2241c0528d5f058a495c02f807500aa25648fc818a8107047c185813080c3080407f4055944a216c42f818b00aa2054483405583162894907887513a900ee06b813080530b3404d8162803b020c006c00d01de051400e400d801a041c014801d017e3f64059809b1bb6459400e40298016003408382df068d007602a8101007603bc23280290152465c36b87590c0a3d34236923b1e3a02341a88eb725ba2c6c11480b3015a007202ac4190052018201dc2b7001a19dc01480a906021b7c068870b016500a601d8055001a4a340778465014a0adc2558627232e1d5c3ac85430d9e0404208846d0c16239c043831501ae2a0c02383f304ea00a2043c00d095601540528627251a03bc23291970eae150c36781010c160d943aa87331696017c066880107a60e9c910826c80ab015401dc03b001a0adc144814c80ab00ec068800d019a02cc8ec80ef00aa0b5c04d846504ae465c3f2875902323d34034d2df0849015630e800d088a116c2368073232e03d40808755058a103c04d81030fd201a4136403b801a0be406682b70c4610dc263400d8076188c043805501de003405c80a90186251c05940c38076021c31180b90152048413685ab001a030c02a80ef09324634247846501323cbc3aa87591cd23d347c79295083a08a2090c00d018601540778499050102e602a80ef010e126401d800d0cd647fc8d3826c810f0154077922f007602e408587610e3e19ac0908007010e44c428691ae8173003402a80ef026e0b1416682c90166042c2328099245e1d647a680b912b60a342928514826f01546d180ee80ff01fc0374087838e021a00ec627003904d633e82ca80230e8c008413187360042093c39d0021047e200801082330d6c00841138ab60042088c557002103c62a5801081d70e4c00840e988d6004206cc36d0021035e1b5801080e711cc008400d8076003405f80ee801b001c00680b30262000c01e922f08ca026c13e820880ab02fc01d400d807602fc02a80110fbe00ec077810b245e1d5c2a1800d1a510156098803b00aa24a402380bf08da03bc91783f3050601ca02ac0471b3604c201dc0550076126c8b286cf0c1e02643a0892f0f463ad202ac0d10e0e00ee18c80550262040406880d70452011420882b70516036405480c91cc61354008852b04da00ec4a040d99c7610b468d40d780aa034432f83190262026408082b701b202a416c80c321c6441471d893f0db21b3430b80b30e1e269c06b40d98192015406883190262026408082b701b202cc12b90251e9a109c26a801081b3015415b8627051a0d1202ac05501b222dc45a881514c5036606c8b6f144e218c433881481b30c6423484110132032406c80e900160a0c73184d5002214ac21380eb0d9a11741fd83ab0d0a11548bc40eb9142229440a40e98632232c0648e6309aa125c36e8003000d036616680b3058a026414185130c4e06c406c871880ab24a4074805505b103a64978319241e02cc31382830cbe1f7c1868e350e3210e406ccf4d084e035e275801080ab032418c8283125e483c05980d908d2104416280dd247622f410e814901ae015206cc31904920ccc1468269008a237a06bc62706321294146812f0c8a237c1768164815b1574008407380521d62037c1e9000901b600282e5037a069a02dd0df088e141c40c83db0022016c0fd820d0669016e246848b159e2b441bd851e80b315dc16d4017873e004402c805b002e2cea02dc37b07022ce202cc39f002235ec59e837d1af1014674980a6808343f42be403f8322000a01dc0eb062900a67a68385158e02c2013c27b1f49) (ReplayFast.packedGroup 6 0xc0c09840518dd241a2027c10b019d011e2f9800c808317cc6be800c807f05840084019807e03741cb811d003100fe08d8396807b18cc31d8132807705b400240278076034c06e8273001600f401385e117ba05341de90fb0c462dc4001819f0336195c085844500e60c0483480090841009e0138273008e00fc2ac80ad00820fd4006403f84e600fc023807f00e9011e01e803b004e09cc2f582bb001a05340018cc3033e00142c685b90b6209c4345845e807b00ec06980dd097e12f4352800d094a00f431f8e9300fe2f743808b70808b067c001403d807a09cc01f8278807b00f4139403b804e00ec8a1804507760142022c27304d600ec8a180270776029a01dc00b04e6009c022803b004e09cc2a68625009e029c8e380030b9e06142218262808b011c0538549007b066c001403b81a60374013803b0916121c74880a71ee2089c218403b81a6009c08584ab1d2208dc73a80a6804f000c0fa81af039601240068273033e009c01e8045010e0fd403e86c30dfa070c07c4027808a09cc0cd819f0076012400680dd097e12f41d283f500fe0ef401380e4808b071c0e4811b02d500ee0e381c90236086c08581c704e61aa402481c90322064c01d8045097e013e74880478a2209aa022c48f067500ee08d821b001a00ec1d883b500ca0fd4023811480770174252810a8073111422a8130805f01cc09840299f5a0532013c453026100860f1801c801f009c014800f027a04ac01781e30042000c025804e80430c2c905400fa042045c0148027036e00840f181e10b4e012c00981ff001a0cac04b83bf012641ec007402180420074089800c805300a42b8877b06e100a609e812b0ada0ef401c8370804f009c014803b000e04f409580cf07e6014c19281fb0089014e0148007025600ec280850b06e100ee0038029004e00ec09e812b03fe033c0fd811b1592003415180c9012e0fb41ec825c808b196c151403b85fa130a017c0cf00e20602014ce8b004e423c0dd806f019e04b41b8826708561d24038872f00022dda010c021163a31942e08cb0804f00bc0148045004e192c01d404f880601aa01dc03b1ed23082013c02f004e332a022c02f004e332c014802f0076009c3258c3a8077009c01d8c3702ce306201dc15b02aa3072017c02902a23a2a013c02f02a2009a01cc0771e5900be017812280530a7489e8029187e25d4017c1510e9100a60af815318550076132801c804f043c003401d8bde003200cc52f03a6004200ac0f10075004600c8027002a01143f887ed002202fc4ae801d102a234a00ec015004e011400e86df027d009e00a801d004e04fc00c86df0022006400a8027017e257432d800d040e02644694027804e006602a80190021009e0088201050e00e4188802722860f8c29e402780220804143803906221c647a68079005e0234005802908e202fc00a86a5001a009c0488f4b013a190c25f83a507ea013a01cc02f011a00441438201001600a405f8015058a0bbc313865b001a00e410187191e9a01e40138f4b016a190c050816f028e013201cc0110402196c006914307c614f4101402f80220a1c1008f57016100a61a38677011a45fa013ca2109022412008c007002a07f401380550cb600341028471094a0114139802f04b215fc0a7919d07f60c2c72e872f01a6299c00892e5167d009e00a81fd08ca001c0fc91970ec23d941f88465000e465c3b08f65002a07f40fc8045004e00341fb807c804f009c02f8465000e465c3b08f65002a07f40fc80451f4e09641f6807c804f01cc2328007232e1d847b2801503fa07e40228b2700f600341f68111012e020c12c4015800e00540ae801500521564146802700e64a647634027802a025c014879700aa0fcc92a87550eae39a43998eeb004e02f401c8e4304b20d9c7e68875024900e63cb8055093215ec4f64027805200543cb8026802b003400a80551c521d6c3c587610e3e1d5c77583f708ca07fc014828d0afe126487985c90b1214d40338039017a014c90e4067801a15fc8d786750cf20b14302865d0ca611fc0a6405380aa197423f8fd5058a43bc09240398cfa04d40a68f8d0ce500560068029051a02fc2388015059615fc0178259029e0fec056830b02623b1c1a881190c0a08ac2308038805f02fc05e857f02ee07fc5d8847d058a018c33b8124802b11c400681ff00520a34313857f000a2f740178015061d00be2bf828d0e2e1c6c775878b0cea1814763853511d602b2014c01d035600a4006857f000a00bc02a80bf00a623d416e8080805f007401781aa805300740d5865b004f006402a401d804e007401486c500aa11948cb87591e9a2de40fe855900ce00f4023804306060192033c02700521b1402a8465232e40143ac4029804e057400e8125017a00a425180548053196c013401d804e196c00e4027801a00a4013801d017e081c7f4890b020e02ea013c029001a05dc092802700aa19dc05f8107068e0b1405e8f1f0f5e150c0bb86cf05be08aa013c49907ee3ee43ac8f4d08ca091c17b802708da01a402381188053026c12380e70052015400e8465094602f424c91970eb23d3408580a502ee12c47ac8259011a16ac033832a814b01cc17b811900d100a600680e7048e02fc16e8029017a03b412c80a5061604d4539805f1cb902960738247017e)))) (q (q (ReplayFast.packedGroup 5 0xedc05980bb017a076402d8025013d008e003803b004620f401f819d04e500fe325813a8077008c01d8065107a01da01dc0070076008c064803f008601141398050808b06740cb8178807f008c00480548077008c325803b0a0202d401d85011e9219a406d4023800e00fc0228023000e01460ff8156808b008c00381ff00120af401183f5015a015a011c023001201d40228051000e025c1df83ad0ef60352022c075001200ec03d8083000e02dc079403b80ea1dec03b4023800e00ec011804500a218fc04a40458ef602aa01dc0750047001c06f83f5001207fc01180c9007e000c01d817521be03ac29081e10ae60b0492980cd04760222011c023008a1dec07e404584e6064c03c4023804600fe02282728047140405980a9012202841db83bd07ea0024024803f0172008c40881d901a2437c223812681bf002400381ff01be0af2064c5010191037e004805f804e033a004c009000d01762d78bd88023017c008400d80ba003206dc5af0b0d0166149805880b716bc02d40298b5e00a202bc5af00ad035e1ef801081ab0a4c0f54097812e0032055c0ab001903461548010819b05c40084095812a0032065c0df002101de03b800c819316bc19240c385260692060c293093d02fe0a1800c817b16bc17440bb8b5e1b5205cc0d5002102de14981b8816b16bc59940b38b5e0afa058c555002102a62d791c6814f16bc5ee40a589ae0032050c5af1e5902767d3800c81370f2c008409985262b22048c3150021023e1108010811b160c00640878b9a0032041c595001902062cd800c80fb16bc2d6407b8be20032034c585001901962ee800c80a3176c006404981920042021c5af0299006e17a8010801300241dd80490036036c06e80031d2644948cd810c8037002402483bb0036449406d401b877606da004c0490776032400180090036129432d818f07f63174834817f00860034252806900a1010e01580490892010c29490d1055e07c2028c1ff00ca0142034c00d03fe12e425d8c6880cb15fc56b401b8192006c02183b11022000c2c9800880871124032401b800601241dd866b003601a407980430bae4344834401b8cd601241dd807b0086006a03dc0490776000c004803d1cf20abc335817f003607c42eb817c807b00ac834401b801a05340ff857f1b1d002600180c900920eec1d880cb09ea16ec95083df0cd6006c09d822f007a41a4004808f0dd1006e0248043031e006a03cc02701c101260248105001901a60a680f280cf001416181bd0351019622792a080bf0bd40668f79098d01762fa908f01550156327864b09810056039801480a710fc254844d029a) (ReplayFast.packedGroup 4 0x25c0118009003a01b400281e5037a019c00084508043002404f8495014a199c060401b922a105c2558025012e002400d8019006e023c01080d7017e0292010c0230012123c1db80210195003601481fb03f200240128023007a003412e83ed007e0044018403f801200b429b800500b206f40d9403d893200bc01481fb00120094019804b062e004c20b803d07da003c085846504361b440088301049a1ec412f403d804a00cc01d803d0956030c008403d8012013a01dc025012e008c0048531032a3a4c0398f39026100c610987ab019d00be01783f3004a118c004803d019e034c19a8031243e06f40d98337018500c60198011021500be0128029007a07ec019824307d200bc1b383e903f60094019800900c6033c0a080d304361b4400883010146119c06384e1094100be004841480530094014803d013900a6004802500c200d2012c0250012008c037402583fe008c00483bd002e0094018802f001207fc01183bd06dd009600481ff00460ef400b80b3002641a41de8023001200bc1de8023001200e420b8025013201242b680a9089a0c2c05780b1011601f406e80290081009600481ff00460ef405980a9004a05e41b784fb0ade14c427985b700760364185805d0d160c5c73a403b804600240174025801207fc01183bd002e)) (q (ReplayFast.packedGroup 3 0x9404b80230002005c00280fd001b008c00480730262114c2c94005a042009400080970046002405584f30a62021c21e802d05820ffc0a8801e80030094019800903f6000408b811b04220a140558531010e0fcc1f6803505650006012809700460024133802500660024000810b001d0006000802f03f6009401981f9000a0a8c0258009012e004c20b8317004600e4255821b01f6004404f8301018600ec06e80710416085c0608e74800300bc0004005805e0034000c0290012009404b802b00d6013400d8915082e031425580c300020edc00280f7001d001648a8417018a12ac00c80bf004200da000c1f9004a) (q (ReplayFast.packedGroup 2 0x16000800900ea0fd402f4001804a025c011800900020dbc0058009004a025c0118033000a0034034808d01320124008804700a600540074011800a0094006809900920234034800b0002021c0408adb001f0edc04d400d800a002401280970046000400b801d03ba003412a843d0582093c16140058012) (ReplayFast.packedGroup 1 0x1c0008075000a009c00480a7016609cc001804b0322066c009832b012602145b881328013000400482730006064403a802300fd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33217 : (runProg 6 (evenMask 217) (s33217,get4 s33217 0) p33217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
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
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h30 h62 h64 h70 h76 h78 h87 h90 h102 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33217 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4300,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u8 Z1218 8),Z5710,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2081,Z7253,Z2081,Z2081⟩,⟨(R u113 Z2937 113),(R Z7789 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4574,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1424 26),Z6228,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 Z2311 45),(R Z7355 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z775,Z5258,Z775,Z775⟩,⟨(R u87 Z1618 87),Z6740,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2549 113),(R Z7459 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3563⟩,⟨⟨Z1019,Z5411,Z1019,Z1019⟩,⟨Z1856,(R Z7062 u16 16),Z1856,Z1856⟩,⟨(R Z2757 u38 38),Z7676,(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3821⟩⟩,⟨⟨⟨Z88,(R Z4352 u86 86),Z88,Z88⟩,⟨Z1299,Z5742,Z1299,Z1299⟩,⟨Z2201,(R Z7297 u16 16),Z2201,Z2201⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u107 Z554 107),Z4657,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1497,(R Z6270 u16 16),Z1497,Z1497⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7381 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u26 Z894 26),Z5292,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1658,(R (R Z6778 u16 16) u64 64),Z1658,Z1658⟩,⟨(R u113 Z2602 113),(R Z7533 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3620⟩,⟨⟨Z1035,(R Z5463 u86 86),Z1035,Z1035⟩,⟨Z1887,Z7160,Z1887,Z1887⟩,⟨(R u87 Z2823 87),(R Z7696 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3875⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4494,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R (R u26 Z1328 26) u30 30),Z5782,(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R u107 Z2228 107),(R Z7316 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u124 Z3090 124)⟩,⟨⟨(R u45 Z633 45),Z4694,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u78 Z1548 78),(R Z6366 u30 30),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R Z2482 u110 110),(R Z7410 u64 64),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3392⟩,⟨⟨(R u87 Z968 87),(R Z5326 u86 86),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1674,(R Z6828 u64 64),Z1674,Z1674⟩,⟨(R Z2653 u60 60),(R Z7598 u30 30),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3710⟩,⟨⟨Z1108,(R Z5494 u86 86),Z1108,Z1108⟩,⟨Z1996,Z7189,Z1996,Z1996⟩,⟨Z2856,(R Z7736 u30 30),Z2856,Z2856⟩,(R Z4194 u86 86)⟩⟩,⟨⟨⟨(R u8 Z304 8),Z4536,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1388,Z5856,Z1388,Z1388⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7338 u16 16),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z5207,(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1602,(R Z6574 u30 30),Z1602,Z1602⟩,⟨(R u113 Z2515 113),Z7440,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3467⟩,⟨⟨Z997,Z5375,Z997,Z997⟩,⟨(R u102 Z1774 102),Z6861,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2682 49),(R Z7651 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3764⟩,⟨⟨(R u87 Z1189 87),Z5668,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2048,Z7227,Z2048,Z2048⟩,⟨Z2881,(R Z7771 u30 30),Z2881,Z2881⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4326 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1223 u23 23),Z5716,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u102 Z2089 102),(R Z7258 u30 30),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u62 (R u26 Z2953 26) 62),(R (R Z7793 u30 30) u64 64),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R u65 Z449 65),Z4588,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1444,(R Z6242 u16 16),Z1444,Z1444⟩,⟨(R u109 Z2322 109),(R (R Z7361 u16 16) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3238⟩,⟨⟨(R u78 Z819 78),Z5264,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R Z1646 u16 16) u30 30),Z6758,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2553 113),(R Z7488 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3572⟩,⟨⟨Z1023,(R Z5445 u86 86),Z1023,Z1023⟩,⟨Z1863,(R Z7086 u30 30),Z1863,Z1863⟩,⟨Z2787,(R Z7681 u64 64),Z2787,Z2787⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4470,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1305 u90 90),Z5754,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2206 u110 110),(R Z7301 u16 16),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z559 u76 76),Z4670,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1504,(R Z6282 u16 16),Z1504,Z1504⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7387 u16 16) u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u124 Z3309 124)⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),Z5299,(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨Z1662,(R Z6792 u64 64),Z1662,Z1662⟩,⟨(R u113 Z2612 113),(R Z7537 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3639⟩,⟨⟨Z1039,(R Z5468 u86 86),Z1039,Z1039⟩,⟨(R u45 Z1905 45),(R Z7175 u16 16),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u87 Z2832 87),(R Z7700 u30 30),(R u87 Z2832 87),(R u87 Z2832 87)⟩,Z3879⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4500,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1361,Z5801,Z1361,Z1361⟩,⟨(R u107 Z2233 107),(R Z7322 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4708,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1575,Z6456,Z1575,Z1575⟩,⟨(R u49 Z2490 49),Z7421,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3397⟩,⟨⟨(R u87 Z980 87),Z5357,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6839 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2661,(R Z7602 u30 30),Z2661,Z2661⟩,Z3718⟩,⟨⟨(R u87 Z1177 87),(R Z5502 u86 86),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2018,(R Z7193 u30 30),Z2018,Z2018⟩,⟨(R Z2866 u64 64),(R (R Z7740 u30 30) u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z4210⟩⟩,⟨⟨⟨(R u87 Z346 87),Z4540,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1407,(R Z5994 u30 30),Z1407,Z1407⟩,⟨(R u107 Z2269 107),(R (R Z7342 u16 16) u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z746 u16 16),(R Z5213 u86 86),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1606 87),(R Z6582 u30 30),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2519 113),Z7445,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3495⟩,⟨⟨Z1001,Z5381,Z1001,Z1001⟩,⟨(R u107 Z1815 107),Z6870,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2712 113),(R Z7655 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3793⟩,⟨⟨(R u87 Z1195 87),Z5676,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u8 Z2056 8),Z7236,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2885,(R Z7776 u30 30),Z2885,Z2885⟩,(R Z4256 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4331 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1245,Z5721,Z1245,Z1245⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7263 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z2975 124),Z7833,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z4604,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z6250 u16 16),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u109 Z2326 109),(R (R Z7365 u16 16) u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3252⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5272,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6768 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),Z7507,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3595⟩,⟨⟨Z1027,(R Z5450 u86 86),Z1027,Z1027⟩,⟨Z1876,(R Z7128 u30 30),Z1876,Z1876⟩,⟨(R Z2810 u23 23),(R Z7686 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4477,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1311 26),Z5760,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2217 43),(R Z7305 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4675,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1509,Z6306,Z1509,Z1509⟩,⟨(R Z2457 u16 16),(R Z7392 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3319⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),(R Z5315 u86 86),(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨Z1666,(R Z6809 u30 30),Z1666,Z1666⟩,⟨(R u113 Z2617 113),(R Z7569 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3656⟩,⟨⟨(R Z1064 u23 23),(R Z5475 u86 86),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u102 (R u70 Z1973 70) 102),(R (R Z7179 u16 16) u30 30),(R u102 (R u70 Z1973 70) 102),(R u102 (R u70 Z1973 70) 102)⟩,⟨Z2841,(R Z7711 u64 64),Z2841,Z2841⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4516,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨Z1369,Z5810,Z1369,Z1369⟩,⟨(R u107 Z2237 107),(R Z7328 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u78 Z698 78),Z5196,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1582,Z6470,Z1582,Z1582⟩,⟨(R u113 Z2507 113),(R Z7425 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3434⟩,⟨⟨Z989,Z5363,Z989,Z989⟩,⟨Z1731,(R Z6849 u30 30),Z1731,Z1731⟩,⟨Z2666,(R Z7629 u64 64),Z2666,Z2666⟩,Z3737⟩,⟨⟨(R u87 Z1181 87),Z5656,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2032,Z7200,Z2032,Z2032⟩,⟨Z2871,Z7755,Z2871,Z2871⟩,Z4218⟩⟩,⟨⟨⟨(R u8 Z363 8),Z4556,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1411,(R Z6136 u30 30),Z1411,Z1411⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7346 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R Z3153 u126 126)⟩,⟨⟨Z750,(R Z5218 u86 86),Z750,Z750⟩,⟨Z1610,(R Z6594 u30 30),Z1610,Z1610⟩,⟨(R u49 Z2524 49),Z7451,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3501⟩,⟨⟨Z1005,Z5389,Z1005,Z1005⟩,⟨(R u107 Z1828 107),(R Z6883 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2719 113),(R (R Z7659 u30 30) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3800⟩,⟨⟨(R u87 Z1199 87),Z5692,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2066,Z7240,Z2066,Z2066⟩,⟨Z2890,(R Z7780 u30 30),Z2890,Z2890⟩,Z4271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4344 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1261 26),Z5734,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2155,(R Z7293 u16 16),Z2155,Z2155⟩,⟨(R u43 Z3011 43),(R Z7841 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4618,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R Z1488 u30 30),(R (R Z6258 u16 16) u30 30),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z7369 u16 16) u30 30) u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3262⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5279,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1654,(R Z6774 u16 16),Z1654,Z1654⟩,⟨(R u49 Z2579 49),Z7526,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3616⟩,⟨⟨Z1031,(R Z5457 u86 86),Z1031,Z1031⟩,⟨Z1883,(R Z7141 u30 30),Z1883,Z1883⟩,⟨Z2819,Z7690,Z2819,Z2819⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4486,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1321 26),Z5773,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2224 43),(R Z7309 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u124 Z3083 124)⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4680,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1515,(R Z6316 u30 30),Z1515,Z1515⟩,⟨Z2478,Z7399,Z2478,Z2478⟩,Z3325⟩,⟨⟨(R Z959 u23 23),(R Z5320 u86 86),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1670,Z6822,Z1670,Z1670⟩,⟨(R Z2649 u60 60),(R Z7588 u30 30),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3684⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R Z5488 u86 86),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R u102 (R u70 Z1982 70) 102),(R Z7184 u16 16),(R u102 (R u70 Z1982 70) 102),(R u102 (R u70 Z1982 70) 102)⟩,⟨Z2847,(R Z7732 u64 64),Z2847,Z2847⟩,Z3906⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4532,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1381,Z5843,Z1381,Z1381⟩,⟨(R u107 Z2241 107),(R (R Z7334 u16 16) u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 Z3103 124)⟩,⟨⟨(R u78 Z703 78),Z5201,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1591,(R Z6490 u64 64),Z1591,Z1591⟩,⟨(R u113 Z2511 113),Z7434,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3462⟩,⟨⟨Z993,Z5368,Z993,Z993⟩,⟨(R Z1756 u38 38),(R Z6853 u30 30),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u124 Z2672 124),(R Z7643 u30 30),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3760⟩,⟨⟨(R u87 Z1185 87),Z5662,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2043,Z7217,Z2043,Z2043⟩,⟨Z2875,(R Z7765 u64 64),Z2875,Z2875⟩,Z4232⟩⟩,⟨⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z4568,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R u26 Z1415 26),Z6174,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 Z2301 45),(R Z7351 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,⟨⟨Z767,Z5249,Z767,Z767⟩,⟨Z1614,(R (R Z6600 u30 30) u64 64),Z1614,Z1614⟩,⟨(R u49 Z2528 49),(R Z7455 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3521⟩,⟨⟨Z1009,Z5403,Z1009,Z1009⟩,⟨Z1838,(R Z7055 u16 16),Z1838,Z1838⟩,⟨Z2731,Z7668,Z2731,Z2731⟩,Z3816⟩,⟨⟨(R u8 Z1213 8),Z5698,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u102 Z2076 102),(R Z7247 u64 64),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u49 Z2902 49),(R Z7784 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4312,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1219,Z5711,Z1219,Z1219⟩,⟨Z2083,Z7255,Z2083,Z2083⟩,⟨Z2942,(R (R Z7790 u30 30) u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z434 65),Z4575,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 (R u12 Z1425 12) 26),(R Z6232 u64 64),(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨(R u45 Z2312 45),(R Z7357 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z776,Z5259,Z776,Z776⟩,⟨Z1621,(R Z6747 u64 64),Z1621,Z1621⟩,⟨(R u113 Z2550 113),(R (R Z7460 u30 30) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3564⟩,⟨⟨Z1020,Z5414,Z1020,Z1020⟩,⟨Z1858,(R Z7064 u16 16),Z1858,Z1858⟩,⟨(R u102 Z2763 102),(R Z7677 u64 64),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4356 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1301 u90 90),Z5743,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z2202 u110 110),(R (R Z7298 u16 16) u30 30),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u107 Z556 107),Z4658,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1499,(R Z6274 u16 16),Z1499,Z1499⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7384 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3299⟩,⟨⟨Z895,Z5293,Z895,Z895⟩,⟨Z1659,Z6781,Z1659,Z1659⟩,⟨(R u113 Z2603 113),(R Z7534 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3632⟩,⟨⟨Z1036,(R Z5464 u86 86),Z1036,Z1036⟩,⟨Z1888,(R Z7171 u64 64),Z1888,Z1888⟩,⟨(R u87 Z2828 87),(R Z7697 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3876⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4495,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R (R u26 Z1330 26) u30 30),Z5785,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u107 Z2229 107),(R Z7318 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u45 Z634 45),Z4695,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1567 u86 86) u90 90) u126 126),(R Z6414 u30 30),(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R (R Z1567 u86 86) u90 90) u126 126)⟩,⟨(R Z2483 u110 110),Z7412,(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3393⟩,⟨⟨(R u87 Z969 87),Z5352,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1675,(R Z6830 u30 30),Z1675,Z1675⟩,⟨(R Z2654 u60 60),(R Z7599 u30 30),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3713⟩,⟨⟨(R (R Z1119 u6 6) u30 30),(R Z5495 u86 86),(R (R Z1119 u6 6) u30 30),(R (R Z1119 u6 6) u30 30)⟩,⟨Z2006,Z7190,Z2006,Z2006⟩,⟨Z2859,(R Z7737 u30 30),Z2859,Z2859⟩,(R Z4196 u86 86)⟩⟩,⟨⟨⟨(R u8 Z309 8),Z4537,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1389,Z5859,Z1389,Z1389⟩,⟨(R u43 Z2247 43),(R Z7339 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R Z5210 u86 86),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u87 Z1603 87),(R Z6577 u30 30),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2516 113),Z7442,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3488⟩,⟨⟨Z998,Z5376,Z998,Z998⟩,⟨(R Z1781 u66 66),(R Z6862 u64 64),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R u49 Z2688 49),(R Z7652 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3767⟩,⟨⟨(R u87 Z1190 87),Z5671,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2049,Z7228,Z2049,Z2049⟩,⟨Z2882,(R Z7772 u30 30),Z2882,Z2882⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4328 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1232 87),Z5718,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2092,(R Z7259 u30 30),Z2092,Z2092⟩,⟨(R u26 Z2956 26),(R (R Z7795 u30 30) u64 64),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z455,Z4594,Z455,Z455⟩,⟨(R u124 Z1446 124),(R Z6244 u16 16),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2323 109),(R (R Z7362 u16 16) u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3239⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z5267,(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z6764 u16 16),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2554 113),(R Z7492 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3575⟩,⟨⟨Z1024,(R Z5447 u86 86),Z1024,Z1024⟩,⟨Z1869,(R Z7098 u30 30),Z1869,Z1869⟩,⟨Z2795,Z7682,Z2795,Z2795⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4472,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1306,Z5755,Z1306,Z1306⟩,⟨(R u43 Z2212 43),(R Z7302 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u12 Z573 12),Z4672,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1505,(R (R Z6290 u16 16) u64 64),Z1505,Z1505⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7388 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3314 u126 126)⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z5303,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1663,(R Z6797 u30 30),Z1663,Z1663⟩,⟨(R u113 Z2613 113),(R (R Z7538 u30 30) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3641⟩,⟨⟨Z1040,(R Z5469 u86 86),Z1040,Z1040⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z7176 u16 16),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u87 Z2833 87),(R Z7701 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z3880⟩⟩,⟨⟨⟨Z177,Z4510,Z177,Z177⟩,⟨Z1362,Z5802,Z1362,Z1362⟩,⟨(R u107 Z2234 107),(R (R Z7323 u16 16) u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u109 Z657 109),Z4718,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1576,(R Z6458 u30 30),Z1576,Z1576⟩,⟨(R u49 Z2495 49),(R Z7422 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3399⟩,⟨⟨(R u87 Z981 87),Z5358,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6842,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u124 Z2662 124),(R Z7603 u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3719⟩,⟨⟨(R u87 Z1178 87),(R Z5505 u86 86),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2020,Z7194,Z2020,Z2020⟩,⟨Z2867,(R Z7747 u64 64),Z2867,Z2867⟩,Z4212⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z4550,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1408,(R Z5996 u30 30),Z1408,Z1408⟩,⟨(R u107 Z2270 107),(R Z7343 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z747 u16 16),(R Z5215 u86 86),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1607 87),(R Z6584 u30 30),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2521 113),Z7447,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3496⟩,⟨⟨Z1002,Z5383,Z1002,Z1002⟩,⟨(R u107 Z1818 107),Z6871,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2713 113),(R Z7656 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3794⟩,⟨⟨(R u87 Z1196 87),Z5679,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2057,(R Z7237 u64 64),Z2057,Z2057⟩,⟨Z2886,(R Z7777 u30 30),Z2886,Z2886⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4332 u86 86),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R (R Z1253 u72 72) u86 86),Z5724,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7264 u30 30) u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z2986 124),Z7834,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u78 Z492 78),Z4605,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1466,(R Z6252 u16 16),Z1466,Z1466⟩,⟨(R u109 Z2327 109),(R (R Z7366 u16 16) u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3258⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5273,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z6769 u16 16),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2558 113),(R Z7511 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3613⟩,⟨⟨Z1028,(R Z5453 u86 86),Z1028,Z1028⟩,⟨Z1879,(R Z7138 u30 30),Z1879,Z1879⟩,⟨Z2815,(R Z7687 u64 64),Z2815,Z2815⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4478,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u26 Z1315 26),Z5768,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2221 43),(R (R Z7306 u16 16) u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u124 Z3079 124)⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4676,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1510,Z6308,Z1510,Z1510⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7393 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3320⟩,⟨⟨Z936,(R Z5316 u86 86),Z936,Z936⟩,⟨Z1667,Z6812,Z1667,Z1667⟩,⟨Z2626,Z7576,Z2626,Z2626⟩,Z3680⟩,⟨⟨(R Z1065 u23 23),(R Z5476 u86 86),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u102 Z1975 102),(R Z7181 u16 16),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2843,(R Z7722 u64 64),Z2843,Z2843⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4520,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,⟨Z1371,Z5813,Z1371,Z1371⟩,⟨(R u107 Z2238 107),(R Z7330 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z5197,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1584,Z6474,Z1584,Z1584⟩,⟨(R u113 Z2508 113),Z7429,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3436⟩,⟨⟨Z990,Z5364,Z990,Z990⟩,⟨(R Z1752 u38 38),(R Z6850 u30 30),(R Z1752 u38 38),(R Z1752 u38 38)⟩,⟨(R u124 Z2668 124),(R Z7634 u30 30),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3756⟩,⟨⟨(R u87 Z1182 87),Z5657,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2035,(R Z7201 u64 64),Z2035,Z2035⟩,⟨Z2872,(R Z7758 u64 64),Z2872,Z2872⟩,Z4220⟩⟩,⟨⟨⟨(R u8 Z372 8),Z4562,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1412,Z6146,Z1412,Z1412⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7347 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z755,(R Z5221 u86 86),Z755,Z755⟩,⟨Z1611,(R (R Z6597 u30 30) u64 64),Z1611,Z1611⟩,⟨(R u49 Z2525 49),(R Z7452 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3506⟩,⟨⟨Z1006,Z5398,Z1006,Z1006⟩,⟨(R u107 Z1830 107),(R Z7037 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2720 113),Z7661,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3810⟩,⟨⟨(R u87 Z1200 87),Z5693,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u8 Z2067 8),Z7242,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2891,(R (R Z7781 u30 30) u64 64),Z2891,Z2891⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4346 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1292,Z5737,Z1292,Z1292⟩,⟨Z2175,(R Z7294 u16 16),Z2175,Z2175⟩,⟨(R u43 Z3016 43),Z7843,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4620,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R Z1489 u30 30),(R (R Z6260 u16 16) u30 30),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7376 u16 16) u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3263⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5280,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1655,(R Z6775 u16 16),Z1655,Z1655⟩,⟨(R u49 Z2588 49),(R Z7530 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3617⟩,⟨⟨Z1032,(R Z5458 u86 86),Z1032,Z1032⟩,⟨Z1884,(R Z7142 u30 30),Z1884,Z1884⟩,⟨(R u87 Z2820 87),Z7691,(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z3868⟩⟩,⟨⟨⟨Z139,Z4488,Z139,Z139⟩,⟨(R u26 Z1322 26),Z5775,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2225 43),(R Z7310 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 Z3085 124)⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4690,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1516,Z6342,Z1516,Z1516⟩,⟨Z2479,Z7401,Z2479,Z2479⟩,Z3327⟩,⟨⟨Z960,(R Z5321 u86 86),Z960,Z960⟩,⟨Z1671,Z6823,Z1671,Z1671⟩,⟨(R Z2650 u60 60),Z7593,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3688⟩,⟨⟨Z1096,(R Z5489 u86 86),Z1096,Z1096⟩,⟨(R u102 (R u70 Z1985 70) 102),(R Z7185 u16 16),(R u102 (R u70 Z1985 70) 102),(R u102 (R u70 Z1985 70) 102)⟩,⟨Z2850,(R Z7733 u30 30),Z2850,Z2850⟩,Z3955⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4533,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1382,Z5846,Z1382,Z1382⟩,⟨Z2242,(R Z7335 u16 16),Z2242,Z2242⟩,(R u124 Z3104 124)⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z5202,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1599,(R Z6492 u64 64),Z1599,Z1599⟩,⟨(R u113 Z2512 113),(R Z7435 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3463⟩,⟨⟨Z994,Z5369,Z994,Z994⟩,⟨(R u102 Z1768 102),(R Z6854 u30 30),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2673,Z7646,Z2673,Z2673⟩,Z3761⟩,⟨⟨(R u87 Z1186 87),Z5663,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2044,(R Z7218 u30 30),Z2044,Z2044⟩,⟨Z2877,(R Z7768 u64 64),Z2877,Z2877⟩,Z4234⟩⟩,⟨⟨⟨(R (R u8 Z378 8) u16 16),Z4570,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u26 (R u12 Z1416 12) 26),Z6176,(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨(R u45 Z2306 45),(R (R Z7352 u16 16) u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩,⟨⟨Z772,Z5251,Z772,Z772⟩,⟨(R u87 Z1615 87),Z6658,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2529 49),(R Z7456 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3525⟩,⟨⟨Z1016,Z5404,Z1016,Z1016⟩,⟨Z1849,(R Z7056 u16 16),Z1849,Z1849⟩,⟨Z2734,Z7673,Z2734,Z2734⟩,Z3817⟩,⟨⟨(R u8 Z1215 8),Z5701,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u102 Z2077 102),(R Z7248 u30 30),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2916,(R (R Z7786 u30 30) u64 64),Z2916,Z2916⟩,Z4292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4322 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u8 Z1220 8),Z5712,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u102 Z2086 102),(R Z7256 u64 64),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2946,(R Z7791 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z440 65),Z4576,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 (R u12 Z1427 12) 26),(R Z6234 u16 16),(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u109 Z2319 109),(R Z7358 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u78 Z806 78),Z5262,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1625,(R Z6748 u16 16),Z1625,Z1625⟩,⟨(R u113 Z2551 113),Z7484,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3566⟩,⟨⟨Z1021,(R Z5443 u86 86),Z1021,Z1021⟩,⟨Z1859,(R Z7065 u16 16),Z1859,Z1859⟩,⟨(R u102 Z2772 102),Z7678,(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4366 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1302 u90 90),Z5746,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z2203 u110 110),(R Z7299 u16 16),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u107 Z557 107),Z4659,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1501,(R Z6278 u16 16),Z1501,Z1501⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7385 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u26 Z901 26),Z5294,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1660,(R Z6784 u30 30),Z1660,Z1660⟩,⟨(R u113 Z2604 113),(R Z7535 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3633⟩,⟨⟨Z1037,(R Z5466 u86 86),Z1037,Z1037⟩,⟨Z1889,(R Z7173 u16 16),Z1889,Z1889⟩,⟨(R u87 Z2829 87),(R Z7698 u30 30),(R u87 Z2829 87),(R u87 Z2829 87)⟩,Z3877⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4496,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R (R u26 Z1333 26) u30 30),Z5797,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u107 Z2230 107),(R (R Z7319 u16 16) u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4696,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1572,(R Z6416 u30 30),Z1572,Z1572⟩,⟨(R Z2484 u110 110),Z7413,(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3394⟩,⟨⟨Z970,Z5353,Z970,Z970⟩,⟨Z1676,Z6833,Z1676,Z1676⟩,⟨(R u124 Z2659 124),(R Z7600 u30 30),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3715⟩,⟨⟨(R u87 Z1175 87),(R Z5498 u86 86),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2008,Z7191,Z2008,Z2008⟩,⟨(R Z2864 u64 64),(R Z7738 u30 30),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z4206⟩⟩,⟨⟨⟨(R u87 Z343 87),Z4538,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1394,Z5865,Z1394,Z1394⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z7340 u16 16),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R (R u78 Z720 78) u110 110),(R Z5211 u86 86),(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨Z1604,(R Z6578 u30 30),Z1604,Z1604⟩,⟨(R u113 Z2517 113),(R Z7443 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3489⟩,⟨⟨Z999,Z5377,Z999,Z999⟩,⟨Z1784,Z6863,Z1784,Z1784⟩,⟨(R u49 Z2694 49),(R Z7653 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3773⟩,⟨⟨(R u87 Z1193 87),Z5673,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2054,(R Z7229 u30 30),Z2054,Z2054⟩,⟨Z2883,(R Z7774 u30 30),Z2883,Z2883⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4329 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1234 87),Z5719,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R Z2100 u72 72),(R Z7260 u30 30),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u62 (R u26 Z2964 26) 62),(R (R Z7796 u30 30) u64 64),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨Z459,Z4600,Z459,Z459⟩,⟨(R u124 Z1448 124),(R Z6246 u16 16),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2324 109),(R (R Z7363 u16 16) u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3246⟩,⟨⟨Z830,Z5268,Z830,Z830⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6766 u16 16),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2555 113),Z7502,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3589⟩,⟨⟨Z1025,(R Z5448 u86 86),Z1025,Z1025⟩,⟨Z1870,(R Z7109 u30 30),Z1870,Z1870⟩,⟨Z2801,Z7683,Z2801,Z2801⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4474,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1309 26),Z5756,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2213 43),(R Z7303 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u12 Z579 12),Z4673,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1506,(R (R Z6292 u16 16) u64 64),Z1506,Z1506⟩,⟨Z2435,(R Z7390 u16 16),Z2435,Z2435⟩,Z3317⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z5306,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1664,Z6800,Z1664,Z1664⟩,⟨(R u113 Z2614 113),Z7567,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3652⟩,⟨⟨Z1041,(R Z5472 u86 86),Z1041,Z1041⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z7177 u16 16),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2834,(R Z7703 u30 30),Z2834,Z2834⟩,Z3881⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z4512,(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨Z1365,Z5806,Z1365,Z1365⟩,⟨(R u107 Z2235 107),(R Z7325 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 Z3097 124)⟩,⟨⟨(R u109 Z660 109),Z4720,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1578,(R Z6460 u30 30),Z1578,Z1578⟩,⟨(R u49 Z2505 49),Z7423,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3432⟩,⟨⟨Z982,Z5359,Z982,Z982⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6847 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u124 Z2663 124),(R (R Z7604 u30 30) u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3733⟩,⟨⟨(R u87 Z1179 87),Z5653,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2021,Z7196,Z2021,Z2021⟩,⟨Z2868,Z7752,Z2868,Z2868⟩,Z4214⟩⟩,⟨⟨⟨(R u8 Z359 8),Z4552,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1409,(R Z6108 u16 16),Z1409,Z1409⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z7344 u16 16) u30 30),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z748 u16 16),(R Z5216 u86 86),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1608,(R Z6586 u30 30),Z1608,Z1608⟩,⟨Z2522,Z7448,Z2522,Z2522⟩,Z3498⟩,⟨⟨Z1003,Z5384,Z1003,Z1003⟩,⟨(R u107 Z1819 107),Z6872,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2714 113),(R Z7657 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3795⟩,⟨⟨(R u87 Z1197 87),Z5687,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u8 Z2058 8),Z7238,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2888,(R Z7778 u30 30),Z2888,Z2888⟩,Z4269⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4341 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1254,Z5732,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7288,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7836 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),Z4607,(R (R (R Z509 u66 66) u76 76) u90 90),(R (R (R Z509 u66 66) u76 76) u90 90)⟩,⟨Z1477,(R Z6253 u16 16),Z1477,Z1477⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z7367 u16 16) u30 30),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3260⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5276,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1652,(R (R Z6770 u16 16) u30 30),Z1652,Z1652⟩,⟨Z2574,(R Z7513 u30 30),Z2574,Z2574⟩,Z3614⟩,⟨⟨Z1029,(R Z5454 u86 86),Z1029,Z1029⟩,⟨Z1881,(R Z7139 u30 30),Z1881,Z1881⟩,⟨(R u87 Z2817 87),(R Z7688 u30 30),(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4479,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1316 26),Z5769,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2222 43),(R Z7307 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 Z3080 124)⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4677,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1513,Z6312,Z1513,Z1513⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7394 u16 16) u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3321⟩,⟨⟨(R Z957 u23 23),(R Z5317 u86 86),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1668,Z6819,Z1668,Z1668⟩,⟨Z2628,(R Z7579 u30 30),Z2628,Z2628⟩,Z3682⟩,⟨⟨(R Z1068 u23 23),(R Z5477 u86 86),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u102 (R u70 Z1976 70) 102),(R Z7182 u16 16),(R u102 (R u70 Z1976 70) 102),(R u102 (R u70 Z1976 70) 102)⟩,⟨Z2844,Z7728,Z2844,Z2844⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z4528,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1377,Z5838,Z1377,Z1377⟩,⟨(R u107 Z2239 107),(R (R Z7331 u16 16) u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u78 Z700 78),Z5198,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1585,Z6476,Z1585,Z1585⟩,⟨(R u113 Z2509 113),Z7432,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3439⟩,⟨⟨Z991,Z5366,Z991,Z991⟩,⟨(R Z1754 u38 38),(R Z6851 u30 30),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u124 Z2669 124),Z7639,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3758⟩,⟨⟨(R u87 Z1183 87),Z5658,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2038,(R Z7206 u30 30),Z2038,Z2038⟩,⟨Z2873,Z7759,Z2873,Z2873⟩,Z4226⟩⟩,⟨⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z4564,(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1413,(R Z6170 u16 16),Z1413,Z1413⟩,⟨(R u45 Z2299 45),(R Z7348 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩,⟨⟨Z756,Z5247,Z756,Z756⟩,⟨(R u87 Z1612 87),(R (R Z6598 u30 30) u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2526 49),(R Z7453 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3517⟩,⟨⟨Z1007,Z5399,Z1007,Z1007⟩,⟨Z1833,(R Z7053 u16 16),Z1833,Z1833⟩,⟨(R u113 Z2725 113),(R Z7666 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3811⟩,⟨⟨Z1201,Z5694,Z1201,Z1201⟩,⟨(R u8 Z2068 8),Z7244,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2892,(R Z7782 u30 30),Z2892,Z2892⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4348 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1293,Z5738,Z1293,Z1293⟩,⟨Z2176,(R Z7295 u16 16),Z2176,Z2176⟩,⟨(R u43 Z3018 43),(R Z7847 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u43 Z531 43),Z4652,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1493,(R Z6264 u16 16),Z1493,Z1493⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7378 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5281,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1656,(R Z6776 u16 16),Z1656,Z1656⟩,⟨(R u49 Z2590 49),(R Z7531 u30 30),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3618⟩,⟨⟨Z1033,(R Z5459 u86 86),Z1033,Z1033⟩,⟨Z1885,(R (R Z7144 u30 30) u64 64),Z1885,Z1885⟩,⟨Z2821,Z7693,Z2821,Z2821⟩,Z3873⟩⟩,⟨⟨⟨Z141,Z4492,Z141,Z141⟩,⟨(R u26 Z1323 26),Z5778,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2226 107),(R (R Z7311 u16 16) u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u124 Z3087 124)⟩,⟨⟨Z618,Z4692,Z618,Z618⟩,⟨Z1517,Z6344,Z1517,Z1517⟩,⟨Z2480,(R Z7402 u30 30),Z2480,Z2480⟩,Z3328⟩,⟨⟨(R Z962 u23 23),(R Z5322 u86 86),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1672,Z6824,Z1672,Z1672⟩,⟨Z2651,Z7595,Z2651,Z2651⟩,Z3707⟩,⟨⟨Z1099,(R Z5490 u86 86),Z1099,Z1099⟩,⟨(R u102 (R u70 Z1988 70) 102),(R Z7186 u16 16),(R u102 (R u70 Z1988 70) 102),(R u102 (R u70 Z1988 70) 102)⟩,⟨Z2852,(R Z7734 u30 30),Z2852,Z2852⟩,Z4190⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4534,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1383,Z5849,Z1383,Z1383⟩,⟨(R u43 Z2243 43),(R Z7336 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3105⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z5203,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u87 Z1600 87),(R Z6532 u64 64),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2513 113),Z7436,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3464⟩,⟨⟨Z995,Z5372,Z995,Z995⟩,⟨(R u102 Z1769 102),(R (R Z6855 u30 30) u64 64),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u124 Z2674 124),Z7647,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3762⟩,⟨⟨(R u87 Z1187 87),Z5665,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2046,Z7223,Z2046,Z2046⟩,⟨Z2879,(R Z7769 u30 30),Z2879,Z2879⟩,Z4236⟩⟩,⟨⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z4572,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨(R u12 Z1419 12),Z6196,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2309 45),(R (R Z7353 u16 16) u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3211⟩,⟨⟨Z773,Z5254,Z773,Z773⟩,⟨(R u87 Z1616 87),(R Z6732 u16 16),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2530 49),(R Z7457 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3528⟩,⟨⟨Z1017,Z5407,Z1017,Z1017⟩,⟨Z1850,(R Z7057 u16 16),Z1850,Z1850⟩,⟨(R u62 Z2745 62),Z7674,(R u62 Z2745 62),(R u62 Z2745 62)⟩,Z3818⟩,⟨⟨Z1216,Z5704,Z1216,Z1216⟩,⟨(R u102 Z2078 102),Z7250,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R u113 Z2924 113),(R Z7787 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4324 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u8 Z1221 8),Z5713,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u102 Z2087 102),(R Z7257 u30 30),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R u62 Z2952 62),(R Z7792 u30 30),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4586,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1430 12),(R Z6236 u16 16),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2320 109),(R Z7360 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3237⟩,⟨⟨(R u78 Z807 78),Z5263,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1630,(R Z6755 u30 30),Z1630,Z1630⟩,⟨(R u113 Z2552 113),(R Z7485 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3569⟩,⟨⟨Z1022,(R Z5444 u86 86),Z1022,Z1022⟩,⟨Z1862,(R Z7073 u30 30),Z1862,Z1862⟩,⟨(R (R Z2782 u86 86) u126 126),Z7679,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4368 u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1304 u90 90),Z5749,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2204 u110 110),(R Z7300 u16 16),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u107 Z558 107),Z4660,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1503,(R Z6280 u16 16),Z1503,Z1503⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7386 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u124 Z3308 124)⟩,⟨⟨Z906,Z5297,Z906,Z906⟩,⟨Z1661,Z6787,Z1661,Z1661⟩,⟨(R u113 Z2605 113),(R Z7536 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3635⟩,⟨⟨Z1038,(R Z5467 u86 86),Z1038,Z1038⟩,⟨Z1890,(R Z7174 u16 16),Z1890,Z1890⟩,⟨(R u87 Z2831 87),(R Z7699 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z3878⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4498,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1360,Z5798,Z1360,Z1360⟩,⟨(R u107 Z2232 107),(R Z7320 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4706,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1573,Z6454,Z1573,Z1573⟩,⟨(R Z2485 u110 110),(R Z7414 u30 30),(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3395⟩,⟨⟨(R u87 Z979 87),Z5356,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1678,(R Z6838 u64 64),Z1678,Z1678⟩,⟨Z2660,(R Z7601 u30 30),Z2660,Z2660⟩,Z3716⟩,⟨⟨(R u87 Z1176 87),(R Z5499 u86 86),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2017,Z7192,Z2017,Z2017⟩,⟨(R Z2865 u64 64),(R Z7739 u30 30),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z4208⟩⟩,⟨⟨⟨(R u87 Z345 87),Z4539,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1395,Z5982,Z1395,Z1395⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7341 u16 16),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u109 Z3143 109)⟩,⟨⟨Z724,(R Z5212 u86 86),Z724,Z724⟩,⟨Z1605,(R Z6580 u30 30),Z1605,Z1605⟩,⟨(R u113 Z2518 113),(R Z7444 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3491⟩,⟨⟨Z1000,Z5378,Z1000,Z1000⟩,⟨(R u43 Z1789 43),Z6869,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2708 113),(R Z7654 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3774⟩,⟨⟨(R u87 Z1194 87),Z5675,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2055,Z7234,Z2055,Z2055⟩,⟨Z2884,(R (R Z7775 u30 30) u64 64),Z2884,Z2884⟩,(R Z4254 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4330 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1236 87),Z5720,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7261 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z7807 u64 64),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R u26 Z469 26),Z4602,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u124 Z1457 124),(R Z6248 u16 16),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2325 109),(R (R Z7364 u16 16) u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3248⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5271,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6767 u16 16),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2556 113),(R Z7503 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3591⟩,⟨⟨Z1026,(R Z5449 u86 86),Z1026,Z1026⟩,⟨Z1873,(R Z7117 u64 64),Z1873,Z1873⟩,⟨(R Z2809 u23 23),(R Z7684 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4476,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1310 26),Z5757,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2214 43),(R Z7304 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u12 Z581 12),Z4674,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1507,Z6302,Z1507,Z1507⟩,⟨(R Z2456 u64 64),(R (R Z7391 u16 16) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3318⟩,⟨⟨(R (R Z933 u66 66) u90 90),Z5309,(R (R Z933 u66 66) u90 90),(R (R Z933 u66 66) u90 90)⟩,⟨Z1665,(R Z6805 u64 64),Z1665,Z1665⟩,⟨(R u113 Z2616 113),Z7568,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3654⟩,⟨⟨Z1042,(R Z5474 u86 86),Z1042,Z1042⟩,⟨(R u102 Z1970 102),(R Z7178 u16 16),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2840,(R (R Z7704 u30 30) u64 64),Z2840,Z2840⟩,Z3882⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),Z4514,(R (R (R Z189 u66 66) u72 72) u76 76),(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨Z1368,Z5807,Z1368,Z1368⟩,⟨(R u107 Z2236 107),(R Z7327 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u109 Z663 109),(R Z5193 u86 86),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1579,Z6466,Z1579,Z1579⟩,⟨(R u113 Z2506 113),Z7424,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3433⟩,⟨⟨Z986,Z5362,Z986,Z986⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6848 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u124 Z2665 124),Z7628,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3735⟩,⟨⟨(R u87 Z1180 87),Z5654,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2022,Z7198,Z2022,Z2022⟩,⟨Z2870,Z7754,Z2870,Z2870⟩,Z4216⟩⟩,⟨⟨⟨(R u8 Z360 8),Z4554,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1410,(R Z6134 u30 30),Z1410,Z1410⟩,⟨(R u107 Z2273 107),(R Z7345 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z749 u16 16),(R Z5217 u86 86),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1609 87),(R Z6588 u30 30),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u49 Z2523 49),Z7449,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3500⟩,⟨⟨Z1004,Z5385,Z1004,Z1004⟩,⟨(R u107 Z1827 107),(R Z6873 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2718 113),(R Z7658 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3799⟩,⟨⟨(R u87 Z1198 87),Z5689,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u8 Z2059 8),(R Z7239 u30 30),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2889,(R Z7779 u30 30),Z2889,Z2889⟩,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4343 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z1255 26),Z5733,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7292 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2999,Z7837,Z2999,Z2999⟩⟩,⟨⟨Z512,Z4608,Z512,Z512⟩,⟨(R Z1487 u30 30),(R Z6254 u16 16),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2330 45),(R (R Z7368 u16 16) u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3261⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5278,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1653,(R Z6773 u16 16),Z1653,Z1653⟩,⟨(R u49 Z2576 49),(R Z7522 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3615⟩,⟨⟨Z1030,(R Z5455 u86 86),Z1030,Z1030⟩,⟨Z1882,(R Z7140 u30 30),Z1882,Z1882⟩,⟨Z2818,Z7689,Z2818,Z2818⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4480,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1317 26),Z5770,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2223 43),(R Z7308 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u12 Z589 12),Z4679,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1514,(R Z6314 u30 30),Z1514,Z1514⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7397 u16 16) u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3322⟩,⟨⟨(R Z958 u23 23),(R Z5318 u86 86),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1669,(R Z6820 u30 30),Z1669,Z1669⟩,⟨Z2647,Z7584,Z2647,Z2647⟩,Z3683⟩,⟨⟨(R u87 Z1083 87),(R Z5480 u86 86),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u102 (R u70 Z1979 70) 102),(R Z7183 u16 16),(R u102 (R u70 Z1979 70) 102),(R u102 (R u70 Z1979 70) 102)⟩,⟨Z2846,(R Z7729 u64 64),Z2846,Z2846⟩,Z3886⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z4530,(R (R (R Z193 u66 66) u72 72) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨Z1378,Z5842,Z1378,Z1378⟩,⟨(R u107 Z2240 107),(R Z7333 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z5199,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1588,Z6478,Z1588,Z1588⟩,⟨(R u113 Z2510 113),(R Z7433 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3460⟩,⟨⟨Z992,Z5367,Z992,Z992⟩,⟨Z1755,(R Z6852 u30 30),Z1755,Z1755⟩,⟨(R u124 Z2671 124),Z7641,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3759⟩,⟨⟨(R u87 Z1184 87),Z5659,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2041,Z7215,Z2041,Z2041⟩,⟨Z2874,Z7764,Z2874,Z2874⟩,Z4228⟩⟩,⟨⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z4566,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨(R u26 Z1414 26),(R Z6172 u16 16),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u45 Z2300 45),(R Z7350 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩,⟨⟨Z758,Z5248,Z758,Z758⟩,⟨(R u87 Z1613 87),(R (R Z6599 u30 30) u64 64),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2527 49),(R Z7454 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3519⟩,⟨⟨Z1008,Z5402,Z1008,Z1008⟩,⟨Z1837,(R Z7054 u16 16),Z1837,Z1837⟩,⟨(R u113 Z2726 113),Z7667,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3813⟩,⟨⟨Z1212,Z5697,Z1212,Z1212⟩,⟨(R u8 Z2069 8),Z7246,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2893,(R Z7783 u30 30),Z2893,Z2893⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4350 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1296,Z5739,Z1296,Z1296⟩,⟨Z2178,(R Z7296 u16 16),Z2178,Z2178⟩,(R u43 Z3019 43)⟩,⟨⟨(R u107 Z551 107),Z4656,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1494,(R Z6266 u16 16),Z1494,Z1494⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7379 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u124 Z3296 124)⟩,⟨⟨Z883,Z5284,Z883,Z883⟩,⟨Z1657,(R Z6777 u16 16),Z1657,Z1657⟩,⟨(R u49 Z2591 49),(R Z7532 u30 30),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3619⟩,⟨⟨Z1034,(R Z5460 u86 86),Z1034,Z1034⟩,⟨Z1886,(R Z7151 u64 64),Z1886,Z1886⟩,⟨(R u87 Z2822 87),Z7695,(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3874⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z4493,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u26 Z1327 26),Z5779,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2227 107),(R Z7315 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u45 Z631 45),Z4693,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1518,(R Z6348 u64 64),Z1518,Z1518⟩,⟨Z2481,Z7406,Z2481,Z2481⟩,Z3339⟩,⟨⟨(R u87 Z967 87),(R Z5323 u86 86),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1673,Z6825,Z1673,Z1673⟩,⟨(R Z2652 u60 60),(R Z7597 u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3708⟩,⟨⟨Z1102,(R Z5493 u86 86),Z1102,Z1102⟩,⟨(R (R u102 Z1990 102) u110 110),(R (R Z7187 u16 16) u64 64),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2853,(R Z7735 u30 30),Z2853,Z2853⟩,Z4192⟩⟩,⟨⟨⟨Z300,Z4535,Z300,Z300⟩,⟨Z1387,Z5853,Z1387,Z1387⟩,⟨(R u43 Z2244 43),(R Z7337 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u78 Z709 78),Z5204,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1601,Z6564,Z1601,Z1601⟩,⟨(R u113 Z2514 113),Z7438,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3465⟩,⟨⟨Z996,Z5373,Z996,Z996⟩,⟨Z1771,Z6857,Z1771,Z1771⟩,⟨Z2677,Z7648,Z2677,Z2677⟩,Z3763⟩,⟨⟨(R u87 Z1188 87),Z5667,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2047,Z7225,Z2047,Z2047⟩,⟨Z2880,(R Z7770 u30 30),Z2880,Z2880⟩,Z4238⟩⟩,⟨⟨⟨Z406,Z4573,Z406,Z406⟩,⟨(R u12 Z1421 12),(R Z6198 u30 30),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2310 45),(R Z7354 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z774,Z5257,Z774,Z774⟩,⟨Z1617,(R Z6739 u30 30),Z1617,Z1617⟩,⟨(R u49 Z2532 49),(R Z7458 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3545⟩,⟨⟨Z1018,Z5408,Z1018,Z1018⟩,⟨Z1853,(R (R Z7059 u16 16) u30 30),Z1853,Z1853⟩,⟨(R u62 Z2749 62),Z7675,(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z3820⟩,⟨⟨(R u8 Z1217 8),Z5708,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2080,Z7251,Z2080,Z2080⟩,⟨(R u113 Z2928 113),(R Z7788 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4296⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33217 ok33217)
