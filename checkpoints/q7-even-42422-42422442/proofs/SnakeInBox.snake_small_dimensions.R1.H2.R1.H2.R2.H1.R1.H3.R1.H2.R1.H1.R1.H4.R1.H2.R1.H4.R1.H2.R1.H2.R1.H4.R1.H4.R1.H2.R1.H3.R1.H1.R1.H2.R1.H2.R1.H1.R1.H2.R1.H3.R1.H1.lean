import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s31848 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9408965512754617893054) (lf 6789194542823244169252) (lf 57349)) (node (lf 26940786663461) (lf 9371702673355143708688) (lf 26940786663461) (lf 26940786663461)) (node (lf 7010609527555859234970) (lf 846751502306869256) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1008925627771322520) (lf 140748897206284) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 110510650499207) (lf 3359031) (lf 6789194546121779052586) (lf 110510650499207)) (node (lf 24741897609229) (lf 113259898847256) (lf 24741897609229) (lf 24741897609229)) (node (lf 35738222010417) (lf 140752454991910) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047258149) (lf 6936723447322287325198) (lf 7047258149) (lf 7047258149))) (node (node (lf 44533509398537) (lf 3375473) (lf 9002893910262034235440) (lf 44533509398537)) (node (lf 62125695639569) (lf 837761893560336424) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311039013001) (lf 6493893499862860808200) (lf 119311039013001) (lf 119311039013001)) (node (lf 7584194667) (lf 6567833605142233874452) (lf 7584194667) (lf 7584194667))) (node (node (lf 1269787) (lf 100066497314862) (lf 8707800054874742849596) (lf 1269787)) (node (lf 93696104730989123407855638) (lf 102266795671606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948553) (lf 738668406630367244) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107209818288) (lf 130853695766576) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1597579) (lf 3514795) (lf 8707691955289546227748) (lf 1597579)) (node (lf 31339370061833) (lf 102264245534736) (lf 31339370061833) (lf 31339370061833)) (node (lf 499757) (lf 122607894986764) (lf 499757) (lf 499757)) (node (lf 2056347) (lf 855785088431357964) (lf 2056347) (lf 2056347))) (node (node (lf 7379454317793767399556) (lf 3522881) (lf 7674674290458467172394) (lf 7379454317793767399556)) (node (lf 97318390292645) (lf 774706000413687838) (lf 97318390292645) (lf 97318390292645)) (node (lf 141300197695665) (lf 1062972119552196658) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449944167) (lf 6936777490517815869454) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013723795) (lf 3359103) (lf 6936804531906789441586) (lf 12013723795)) (node (lf 864788446778294416) (lf 123156577386536) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 15906513099) (lf 103363220307976) (lf 15906513099) (lf 15906513099)) (node (lf 62129856700463) (lf 9002857866071852417044) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1540250) (lf 1080966176089964602) (lf 8781695128555888640080) (lf 1540250)) (node (lf 9076653869361651925158) (lf 109963645616186) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 936830091722391564) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443654356) (lf 129754720993336) (lf 16443654356) (lf 16443654356)))) (node (node (node (lf 13221568645) (lf 3375385) (lf 1153049058962374692) (lf 13221568645)) (node (lf 128104447385737) (lf 711652307095502872) (lf 128104447385737) (lf 128104447385737)) (node (lf 69823350956063) (lf 140751649538068) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348696) (lf 140750239547404) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1206988890263601156) (lf 3490133) (lf 8560226092389193351210) (lf 1206988890263601156)) (node (lf 26941189349415) (lf 7084369466302363254814) (lf 26941189349415) (lf 26941189349415)) (node (lf 13490495621) (lf 140751649865788) (lf 13490495621) (lf 13490495621)) (node (lf 13282160193960349040680) (lf 1153049057485979662) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 2080579607) (lf 819744752580083736) (lf 9003074055346641010738) (lf 2080579607)) (node (lf 4094107699) (lf 8855364991469339918380) (lf 4094107699) (lf 4094107699)) (node (lf 114912858267791) (lf 8560036922513145774088) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856946281) (lf 127554355527716) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 319523) (lf 14228676692) (lf 319523) (lf 319523)) (node (lf 106115288719513) (lf 116561118134336) (lf 106115288719513) (lf 106115288719513)) (node (lf 974919) (lf 15972810764) (lf 974919) (lf 974919)) (node (lf 1007675) (lf 129755526299716) (lf 1007675) (lf 1007675)))) (node (node (node (lf 11208417415) (lf 3211559) (lf 6936804525309719674918) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 94568200896536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 140200686117047) (lf 1004399484933111844) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876163) (lf 90169483231246) (lf 1876163) (lf 1876163))) (node (node (lf 711647915559436422) (lf 3162467) (lf 8560118009296671146032) (lf 711647915559436422)) (node (lf 61026049777679) (lf 7822320294045380313118) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166948361) (lf 765686706262343688) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992018976014504) (lf 134150351650836) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10330573011789929414664) (lf 1080953531370700830) (lf 8707908139066776682552) (lf 10330573011789929414664)) (node (lf 4093943829) (lf 12885426222) (lf 4093943829) (lf 4093943829)) (node (lf 62128917192777) (lf 9002839845076273135624) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074449) (lf 104465013653546) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1026915284114751620) (lf 7084234350616960499728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 94905178124558541550665770) (lf 9371900865823608832078) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1630359) (lf 828753594659684364) (lf 1630359) (lf 1630359)) (node (lf 14093884496544902398014) (lf 17181818990) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141303419248833) (lf 8560081973902582349860) (lf 77978150488493595035746308)) (node (lf 31339370061863) (lf 819734300642885648) (lf 31339370061863) (lf 31339370061863)) (node (lf 9224218816401005428890) (lf 140751649439752) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1007691) (lf 882802288551657484) (lf 1007691) (lf 1007691))) (node (node (lf 84122371432581) (lf 3391803) (lf 8560081977201117233194) (lf 84122371432581)) (node (lf 59926403964941) (lf 131951596797976) (lf 59926403964941) (lf 59926403964941)) (node (lf 1441187619047702576) (lf 1004400585250062384) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6778560549) (lf 7674611224670521081870) (lf 6778560549) (lf 6778560549))) (node (node (lf 114910844559503) (lf 3506545) (lf 8781587024572645507120) (lf 114910844559503)) (node (lf 91882494582086001678942224) (lf 6863008542915004121128) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8560226109437932765320) (lf 8559928836122088685576) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429734148749317144620) (lf 1153018271562596372) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1302683) (lf 1335342) (lf 1153055657642852412) (lf 1302683)) (node (lf 101717107957911) (lf 109963377180726) (lf 101717107957911) (lf 101717107957911)) (node (lf 16174948497) (lf 846754799297871884) (lf 16174948497) (lf 16174948497)) (node (lf 16577896691) (lf 103366038880306) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1089541) (lf 3293449) (lf 7674692301558441803812) (lf 1089541)) (node (lf 97318121824421) (lf 8265006115321614434320) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953559213) (lf 122608297689100) (lf 12953559213) (lf 12953559213)) (node (lf 761941) (lf 1071957873766367244) (lf 761941) (lf 761941))) (node (node (lf 2885804043) (lf 3227973) (lf 1153022671085568042) (lf 2885804043)) (node (lf 130303739125925) (lf 7600833264370896437278) (lf 130303739125925) (lf 130303739125925)) (node (lf 1153027620231151792) (lf 140751649783858) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16577798375) (lf 7674692289463813898254) (lf 16577798375) (lf 16577798375))) (node (node (lf 5704425491) (lf 3473791) (lf 9002839868166017318962) (lf 5704425491)) (node (lf 1466419) (lf 11543101484) (lf 1466419) (lf 1466419)) (node (lf 15839396042) (lf 127552476479496) (lf 15839396042) (lf 15839396042)) (node (lf 132507192090831) (lf 1153035863748902932) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10551960965571011592206) (lf 13087752250) (lf 1153052360450097232) (lf 10551960965571011592206)) (node (lf 9076653868811560468630) (lf 9371954898024021098554) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311307415701) (lf 11006148620) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986896951) (lf 104466221613116) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 882795696851320965) (lf 3359007) (lf 1153055656032239652) (lf 882795696851320965)) (node (lf 128105521160329) (lf 7822131139562495524888) (lf 128105521160329) (lf 128105521160329)) (node (lf 34638576082975) (lf 14161362986) (lf 34638576082975) (lf 34638576082975)) (node (lf 1153045214564909264) (lf 1044949469739221004) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 43432789811215) (lf 3359067) (lf 8781695107665167712298) (lf 43432789811215)) (node (lf 34637904994343) (lf 7084387480700872769566) (lf 34637904994343) (lf 34637904994343)) (node (lf 15369543813) (lf 140752455237700) (lf 15369543813) (lf 15369543813)) (node (lf 13282160193960214593576) (lf 1153055654555844622) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10671562903) (lf 10200834072) (lf 1153055656971763762) (lf 10671562903)) (node (lf 4094058533) (lf 123156845821996) (lf 4094058533) (lf 4094058533)) (node (lf 8781650092566125297862) (lf 1153014972222357512) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856913457) (lf 93469628776486) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1368227) (lf 15033720928) (lf 1368227) (lf 1368227)) (node (lf 105565532897448) (lf 9372026958916594040896) (lf 105565532897448) (lf 105565532897448)) (node (lf 1777875) (lf 792723697592205324) (lf 1777875) (lf 1777875)) (node (lf 17114816699) (lf 129756331606096) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 22541666164741) (lf 3195179) (lf 9002839861568947552294) (lf 22541666164741)) (node (lf 129205167038635) (lf 10200924184) (lf 129205167038635) (lf 129205167038635)) (node (lf 140200551866527) (lf 1004403882979688484) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892547) (lf 103363622961166) (lf 1892547) (lf 1892547))) (node (node (lf 927828394321764486) (lf 3178857) (lf 1153022671488221232) (lf 927828394321764486)) (node (lf 35737416622121) (lf 9371846796239801221150) (lf 35737416622121) (lf 35737416622121)) (node (lf 99135164195684672269221896) (lf 855758700151930888) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449960491) (lf 6789140490831622602772) (lf 7449960491) (lf 7449960491))) (node (node (lf 10330573028832560971784) (lf 819747502097350696) (lf 1153051259327840312) (lf 10330573028832560971784)) (node (lf 11363464596172407341076) (lf 954876376337989678) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 12396716473473078771728) (lf 7674692286165279014920) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 141303419347177) (lf 129753781469226) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 88859811120685952419553314) (lf 6346391609265000529936) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 105016045559979) (lf 9372026966613175435342) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510288981) (lf 140748628738060) (lf 6510288981) (lf 6510288981)) (node (lf 141304358985975) (lf 8560036937906308562980) (lf 141304358985975) (lf 141304358985975))))) (node (node (node (node (lf 1335429) (lf 1157564758318907584) (lf 6789203550022498926628) (lf 1335429)) (node (lf 57728185999399) (lf 6863008529720864587792) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738222026797) (lf 116009482878988) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827019) (lf 1071953475719790604) (lf 1827019) (lf 1827019))) (node (node (lf 92919001391241) (lf 3244351) (lf 6789203553321033809962) (lf 92919001391241)) (node (lf 33538393350157) (lf 6715371534432717832222) (lf 33538393350157) (lf 33538393350157)) (node (lf 106115691421873) (lf 950373882396278832) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638241445) (lf 9002776797980024717326) (lf 15638241445) (lf 15638241445))) (node (node (lf 936845489248256136) (lf 3219847) (lf 8781695110963702595632) (lf 936845489248256136)) (node (lf 132503030833321) (lf 102265856147496) (lf 132503030833321) (lf 132503030833321)) (node (lf 1663051) (lf 6272559592575707807752) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 9002812830075578630164) (lf 16175177957) (lf 16175177957))) (node (node (lf 10671579283) (lf 837769597188259894) (lf 1153052359242137662) (lf 10671579283)) (node (lf 135802505339063) (lf 9371954895824997842998) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353681) (lf 1062927584632881164) (lf 132506252353681) (lf 132506252353681)) (node (lf 16846315699) (lf 129754318340146) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 9002857874867945439268) (lf 4630585349)) (node (lf 97318121824393) (lf 113259361976336) (lf 97318121824393) (lf 97318121824393)) (node (lf 35738356244527) (lf 127558314950668) (lf 35738356244527) (lf 35738356244527)) (node (lf 778271) (lf 882808885621522444) (lf 778271) (lf 778271))) (node (node (lf 13624270987) (lf 3440975) (lf 8707709972986590625834) (lf 13624270987)) (node (lf 130304812916909) (lf 819741997224280094) (lf 130304812916909) (lf 130304812916909)) (node (lf 1614019) (lf 1098994319904112696) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 7674701296663068655630) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108257235091) (lf 819744752043212816) (lf 8781496953679609561138) (lf 117108257235091)) (node (lf 102816619585683) (lf 7379535393577343860780) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523106831) (lf 17180983304) (lf 44535523106831) (lf 44535523106831)) (node (lf 140203773452495) (lf 1153055654958497812) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 86441664369572064459407374) (lf 12885450816) (lf 1153052362060709992) (lf 86441664369572064459407374)) (node (lf 3825655833) (lf 7600959383852160712768) (lf 3825655833) (lf 3825655833)) (node (lf 972894631594852500) (lf 11945787404) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114783987) (lf 129754989428796) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2617368583) (lf 3490079) (lf 1153014974235623462) (lf 2617368583)) (node (lf 8560118009301034123400) (lf 7084306412609045069848) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 69823216672815) (lf 14161428530) (lf 69823216672815) (lf 69823216672815)) (node (lf 1153045214564909264) (lf 140751447654412) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 81605370723237347941498886) (lf 3318163) (lf 1153051258388316202) (lf 81605370723237347941498886)) (node (lf 34637770743847) (lf 102265185058846) (lf 34637770743847) (lf 34637770743847)) (node (lf 15503794375) (lf 140753327775852) (lf 15503794375) (lf 15503794375)) (node (lf 132506789388457) (lf 97866467393556) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12282159251) (lf 1144003925751349272) (lf 1153024871048380472) (lf 12282159251)) (node (lf 7852154917) (lf 864791188308672558) (lf 7852154917) (lf 7852154917)) (node (lf 8781650092016033906830) (lf 8560081958509419560968) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722499121) (lf 114360350015526) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3020234789) (lf 16107724912) (lf 3020234789) (lf 3020234789)) (node (lf 105565532782744) (lf 9371873840927309676616) (lf 105565532782744) (lf 105565532782744)) (node (lf 1777815) (lf 882795691481792524) (lf 1777815) (lf 1777815)) (node (lf 7852630077) (lf 129757942218856) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 40134926082057) (lf 3326251) (lf 1153024869840420902) (lf 40134926082057)) (node (lf 8633913990596238000266) (lf 7084387477402337886232) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9371810785588751548574) (lf 1062965521542905892) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1925283) (lf 130851414065166) (lf 1925283) (lf 1925283))) (node (node (lf 26939175854093) (lf 3342697) (lf 8560136023695180660784) (lf 26939175854093)) (node (lf 62125695688721) (lf 8265096195010743402526) (lf 62125695688721) (lf 62125695688721)) (node (lf 110514274869385) (lf 1062924286097981448) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 1153011674492731412) (lf 15906726059) (lf 15906726059))) (node (node (lf 119309428007061) (lf 94568939110444) (lf 8707718990081450033212) (lf 119309428007061)) (node (lf 11363716799950965997588) (lf 14227767342) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 16174948559) (lf 1153025967338799112) (lf 16174948559) (lf 16174948559)) (node (lf 141303419347121) (lf 97868346441776) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 127005875314855) (lf 7084261372214724771856) (lf 127005875314855) (lf 127005875314855)) (node (lf 138001394393267) (lf 9372026969911710318676) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510288921) (lf 846770192460890124) (lf 6510288921) (lf 6510288921)) (node (lf 141304358953151) (lf 6936741473815424745508) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 1153019372147982372) (lf 1335431)) (node (lf 57727649128485) (lf 100065222246416) (lf 57727649128485) (lf 57727649128485)) (node (lf 4094124077) (lf 122606955347980) (lf 4094124077) (lf 4094124077)) (node (lf 2056403) (lf 1062947375842476044) (lf 2056403) (lf 2056403))) (node (node (lf 7379382255801213173892) (lf 3408193) (lf 9002812842170206535722) (lf 7379382255801213173892)) (node (lf 59927477723173) (lf 7822176178857304195102) (lf 59927477723173) (lf 59927477723173)) (node (lf 141300197744817) (lf 950360688390766642) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443547845) (lf 8560081961807954444302) (lf 16443547845) (lf 16443547845))) (node (node (lf 3422724115) (lf 3441021) (lf 9003074054247129382960) (lf 3422724115)) (node (lf 106114751733905) (lf 105564391079976) (lf 106114751733905) (lf 106114751733905)) (node (lf 15772278987) (lf 93467615510536) (lf 15772278987) (lf 15772278987)) (node (lf 1080994218402152620) (lf 8707691946493453205524) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12550627467) (lf 13087719478) (lf 1153051260133146692) (lf 12550627467)) (node (lf 105015642841239) (lf 8265006138411358617658) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728707) (lf 765693303332175884) (lf 1728707) (lf 1728707)) (node (lf 958565) (lf 104465953177656) (lf 958565) (lf 958565)))) (node (node (node (lf 4630683653) (lf 3375377) (lf 1153029267752779812) (lf 4630683653)) (node (lf 97318121808009) (lf 9372026932528314974224) (lf 97318121808009) (lf 97318121808009)) (node (lf 35738356211743) (lf 140751649488910) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826975) (lf 1071960072789655564) (lf 1826975) (lf 1826975))) (node (node (lf 9887652990688889487364) (lf 3342673) (lf 8707718980185845383210) (lf 9887652990688889487364)) (node (lf 1062946280693907620) (lf 1008893184392413214) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 11953940559313576148996) (lf 950367286131720252) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266164902) (lf 8781587005880947834894) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108257235077) (lf 13087408144) (lf 9002866889763781591090) (lf 117108257235077)) (node (lf 1089973376620322978) (lf 9371783753541599313964) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 100948774286038799349235726) (lf 8560027915313891016712) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144046262788374734) (lf 101166076067876) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 999903581552459918) (lf 13826023502) (lf 1153055660998295662) (lf 999903581552459918)) (node (lf 4362543129) (lf 8265069192104676802624) (lf 4362543129) (lf 4362543129)) (node (lf 974937) (lf 13153894412) (lf 974937) (lf 974937)) (node (lf 16577781943) (lf 129755123646526) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13355786375) (lf 3227941) (lf 1153018272770555942) (lf 13355786375)) (node (lf 25841543503883) (lf 6862963498122637312024) (lf 25841543503883) (lf 25841543503883)) (node (lf 106115691405495) (lf 14966833214) (lf 106115691405495) (lf 106115691405495)) (node (lf 106994141370981130044981282) (lf 1099008059235991564) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113809185431687) (lf 3473761) (lf 8707664940288851722288) (lf 113809185431687)) (node (lf 61027123585067) (lf 8855301933377975222302) (lf 61027123585067) (lf 61027123585067)) (node (lf 8486430125394151096454) (lf 639585914816921608) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080992019110461608) (lf 114359142055956) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 6715326495144419672198) (lf 819744752982736926) (lf 9002893914660080746552) (lf 6715326495144419672198)) (node (lf 7852236857) (lf 12482723886) (lf 7852236857) (lf 7852236857)) (node (lf 44535523123217) (lf 1153019370268934152) (lf 44535523123217) (lf 44535523123217)) (node (lf 141303419363565) (lf 96768432144426) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 774711505958748292) (lf 5829855753602429288464) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 33539064487979) (lf 9372026963314640552008) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827015) (lf 1071946878649925644) (lf 1827015) (lf 1827015)) (node (lf 14020074998952721350716) (lf 130857722298476) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 79791760605869320014209030) (lf 3244337) (lf 1153049059096592422) (lf 79791760605869320014209030)) (node (lf 33538393350187) (lf 105563317338136) (lf 33538393350187) (lf 33538393350187)) (node (lf 1581121) (lf 1099000915631702052) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 6936714440123032567822) (lf 1876069) (lf 1876069))) (node (node (lf 44533509398543) (lf 3309933) (lf 1153024870511509552) (lf 44533509398543)) (node (lf 62126769446957) (lf 9372026940224896368670) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912455598217) (lf 78074452492296) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846250155) (lf 6789167512429386874900) (lf 16846250155) (lf 16846250155))) (node (node (lf 972878684850667668) (lf 927836092177694764) (lf 8560172059089269456956) (lf 972878684850667668)) (node (lf 34638441930791) (lf 16107044910) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858284177) (lf 1153049057083326472) (lf 114912858284177) (lf 114912858284177)) (node (lf 132506789224625) (lf 107763951239216) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1035927981128999074) (lf 756683905322778640) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 105015911211163) (lf 139654083887216) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 1044928579017981964) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099734106334) (lf 8781415881189735350308) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 90117) (lf 141304358904033) (lf 6936768495413189017636) (lf 90117)) (node (lf 31338833174565) (lf 6715389541134645952528) (lf 31338833174565) (lf 31338833174565)) (node (lf 9224227824150620029098) (lf 950362884595482632) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 761931) (lf 801737494051029004) (lf 761931) (lf 761931))) (node (node (lf 92919001325703) (lf 3408183) (lf 6936768498711723900970) (lf 92919001325703)) (node (lf 59926403964965) (lf 8855392002071987912728) (lf 59926403964965) (lf 59926403964965)) (node (lf 11806208975238779568176) (lf 1004399485335765034) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 8560036925811680657422) (lf 7315693637) (lf 7315693637))) (node (node (lf 10035389090457605750792) (lf 3408241) (lf 1153029268558086192) (lf 10035389090457605750792)) (node (lf 62126769446929) (lf 864783491727212584) (lf 62126769446929) (lf 62126769446929)) (node (lf 128107132035209) (lf 6936615357632695353352) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584194661) (lf 6789194534027151147028) (lf 7584194661) (lf 7584194661))) (node (node (lf 2080595987) (lf 102265520603182) (lf 1153035866433257532) (lf 2080595987)) (node (lf 93696104730989123407757334) (lf 9371783759039157452854) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027399313) (lf 765690004797243404) (lf 14027399313) (lf 14027399313)) (node (lf 9445818464106941382832) (lf 134152230699056) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1335443) (lf 3547567) (lf 9002839860469435924516) (lf 1335443)) (node (lf 57728186064937) (lf 9371783738148436525072) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115557187757) (lf 116011093688332) (lf 106115557187757) (lf 106115557187757)) (node (lf 1126021966727823514) (lf 882806686598234124) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 1138699) (lf 3547567) (lf 8560118005998136262698) (lf 1138699)) (node (lf 103915728511147) (lf 6715389548831227346974) (lf 103915728511147) (lf 103915728511147)) (node (lf 869299194305118384) (lf 1071972721737187378) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274535) (lf 1153019370671587342) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013756563) (lf 3383707) (lf 7010591508201761865778) (lf 12013756563)) (node (lf 1080969475564863656) (lf 139649252048936) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15906463941) (lf 104462731952136) (lf 15906463941) (lf 15906463941)) (node (lf 69826438094895) (lf 1153024868632461332) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12617728148) (lf 12482723875) (lf 1153049061915164752) (lf 12617728148)) (node (lf 9076653869361651925142) (lf 113262180548666) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632900) (lf 1062930883167813644) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706416615636) (lf 130854232637496) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 11074183301) (lf 3408153) (lf 9003074047650059616292) (lf 11074183301)) (node (lf 101716705222793) (lf 6862900447727854010392) (lf 101716705222793) (lf 101716705222793)) (node (lf 34638576148527) (lf 140752454844436) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401457348688) (lf 936856480001851404) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1206988890464952324) (lf 3539285) (lf 8707800044979138199594) (lf 1206988890464952324)) (node (lf 34637904994347) (lf 8264961087021922041886) (lf 34637904994347) (lf 34637904994347)) (node (lf 117111478853765) (lf 1099000917376532542) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807456308923179341512744) (lf 8781713106670514438158) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3691192343) (lf 900809545872900120) (lf 1153051258925187122) (lf 3691192343)) (node (lf 3825623077) (lf 113261241024556) (lf 3825623077) (lf 3825623077)) (node (lf 131405666967695) (lf 1153012773199069192) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946257) (lf 129753378816036) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 352291) (lf 1144030864524427348) (lf 352291) (lf 352291)) (node (lf 101717107875993) (lf 8855446067257749012544) (lf 101717107875993) (lf 101717107875993)) (node (lf 581655) (lf 16375513100) (lf 581655) (lf 581655)) (node (lf 8523833403) (lf 134153572876356) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13356032135) (lf 3227943) (lf 8560118003799113007142) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 9371720692151699734552) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 140200686117023) (lf 950357388916310052) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876131) (lf 91268994875406) (lf 1876131) (lf 1876131))) (node (node (lf 7600770206283894702214) (lf 3195235) (lf 8707691961886615994416) (lf 7600770206283894702214)) (node (lf 1450033) (lf 8265042151815214858270) (lf 1450033) (lf 1450033)) (node (lf 57729259970569) (lf 792708304429219848) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 17181081620) (lf 7449976939) (lf 7449976939))) (node (node (lf 10330573028832560988180) (lf 10940039198) (lf 9003056044246666379320) (lf 10330573028832560988180)) (node (lf 7852236837) (lf 1144019866924613678) (lf 7852236837) (lf 7852236837)) (node (lf 53331750363153) (lf 1153022668803866632) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363537) (lf 107763548586026) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 30239724216359) (lf 7379382255796850196496) (lf 30239724216359) (lf 30239724216359)) (node (lf 94905178124558541550665754) (lf 123159127523406) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023575) (lf 846767993437601804) (lf 2023575) (lf 2023575)) (node (lf 14093884496544365527102) (lf 17181868148) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1106053) (lf 141304291786976) (lf 8707655926492527198244) (lf 1106053)) (node (lf 26940786663433) (lf 864770297587679248) (lf 26940786663433) (lf 26940786663433)) (node (lf 9224227823600260169882) (lf 140752454746120) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 614427) (lf 936845484885409804) (lf 614427) (lf 614427))) (node (node (lf 92918464454789) (lf 3440955) (lf 8707655929791062081578) (lf 92918464454789)) (node (lf 33538393350181) (lf 9372026936926361485336) (lf 33538393350181) (lf 33538393350181)) (node (lf 1441187619047669808) (lf 1004403883784994864) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906709733) (lf 8560054940210190172174) (lf 15906709733) (lf 15906709733))) (node (node (lf 114910844559497) (lf 3252619) (lf 9002947953457562779696) (lf 114910844559497)) (node (lf 91882494649641645356941328) (lf 100066832859176) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8560262138234951729288) (lf 8707502788712033533960) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175177963) (lf 6789203541226405904404) (lf 16175177963) (lf 16175177963))) (node (node (lf 1269907) (lf 548910) (lf 1153029269497610302) (lf 1269907)) (node (lf 135802102669491) (lf 9371846809433940754486) (lf 135802102669491) (lf 135802102669491)) (node (lf 132506252353737) (lf 855761998686830604) (lf 132506252353737) (lf 132506252353737)) (node (lf 16846332147) (lf 104465550524466) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 872488965) (lf 3326217) (lf 8560136017098110894116) (lf 872488965)) (node (lf 101716168335525) (lf 105562780467216) (lf 101716168335525) (lf 101716168335525)) (node (lf 105565801365676) (lf 116011630624780) (lf 105565801365676) (lf 105565801365676)) (node (lf 794719) (lf 1098979471933243404) (lf 794719) (lf 794719))) (node (node (lf 5033287691) (lf 3342661) (lf 7231970447087142141994) (lf 5033287691)) (node (lf 130304812884139) (lf 8855211861385427648542) (lf 130304812884139) (lf 130304812884139)) (node (lf 1153027620231119024) (lf 140752455090226) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638257863) (lf 8560136005003482988558) (lf 15638257863) (lf 15638257863))) (node (node (lf 5704458261) (lf 3506559) (lf 1153022671622438962) (lf 5704458261)) (node (lf 3959873587) (lf 6863008545114027376684) (lf 3959873587) (lf 3959873587)) (node (lf 15839346884) (lf 129751499767816) (lf 15839346884) (lf 15839346884)) (node (lf 140203907735783) (lf 1153049057888632852) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10551960982613777399830) (lf 1144016570873266234) (lf 1153055658985029712) (lf 10551960982613777399830)) (node (lf 1515577) (lf 131953878499386) (lf 1515577) (lf 1515577)) (node (lf 134704738771093) (lf 11140382732) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523800679) (lf 107764756545596) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1105927) (lf 3408159) (lf 6494019617145101828134) (lf 1105927)) (node (lf 6789194545579406164104) (lf 8264852997332330070040) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 69823216705583) (lf 14966669354) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709958062288) (lf 1062963868517138444) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 43433863553039) (lf 3391835) (lf 1153049059365027882) (lf 43433863553039)) (node (lf 26941189316623) (lf 7822257243650597011486) (lf 26941189316623) (lf 26941189316623)) (node (lf 8412670170696942895236) (lf 140752455336016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404873) (lf 90169885884436) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10268893319) (lf 10939990040) (lf 7010609525898806263864) (lf 10268893319)) (node (lf 4094058517) (lf 131952938975276) (lf 4094058517) (lf 4094058517)) (node (lf 8191291231262545068174) (lf 6789194527430081380360) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856716849) (lf 96768163708966) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1400995) (lf 15033172035) (lf 1400995) (lf 1400995)) (node (lf 105565532897432) (lf 139650862661696) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827033) (lf 801730896981164044) (lf 1827033) (lf 1827033)) (node (lf 16846315707) (lf 130855843250256) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 22541666230281) (lf 3244331) (lf 1153022670817132582) (lf 22541666230281)) (node (lf 837764100167843978) (lf 1143997876691910680) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 140200551833759) (lf 950362886474530852) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892515) (lf 104463134605326) (lf 1892515) (lf 1892515))) (node (node (lf 927828394254614662) (lf 3211625) (lf 7010609521500759752752) (lf 927828394254614662)) (node (lf 62125695688745) (lf 8265069173412979130398) (lf 62125695688745) (lf 62125695688745)) (node (lf 99135754527527676485877768) (lf 882780298318807048) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040960235) (lf 6936714443421567451156) (lf 16040960235) (lf 16040960235))) (node (node (lf 84122774184073) (lf 11275624488) (lf 1153055657374416952) (lf 84122774184073)) (node (lf 11363716799950966112292) (lf 1008919572671741998) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 12396716473473078722576) (lf 8560136001704948105224) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507057856721) (lf 130853293113386) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88859811084653856798556166) (lf 711647909048991760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 138001528627387) (lf 139651802185806) (lf 138001528627387) (lf 138001528627387)) (node (lf 5973385289) (lf 792726996127137804) (lf 5973385289) (lf 5973385289)) (node (lf 141304358985967) (lf 1153012775078117412) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1597573) (lf 1157564758318907584) (lf 6936777502612443775012) (lf 1597573)) (node (lf 57727112241161) (lf 7084369458605781860368) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362575931) (lf 122606552645644) (lf 4362575931) (lf 4362575931)) (node (lf 2056415) (lf 1098975073886666764) (lf 2056415) (lf 2056415))) (node (node (lf 110511187435657) (lf 3277119) (lf 6936777505910978658346) (lf 110511187435657)) (node (lf 59927477755949) (lf 6862945487022662680606) (lf 59927477755949) (lf 59927477755949)) (node (lf 141300197744829) (lf 1004417077924724784) (lf 141300197744829) (lf 141300197744829)) (node (lf 16443613413) (lf 6936768483318561112078) (lf 16443613413) (lf 16443613413))) (node (node (lf 114361021636750) (lf 3375485) (lf 9003056039848619868208) (lf 114361021636750)) (node (lf 106114751766673) (lf 9371783751342576058408) (lf 106114751766673) (lf 106114751766673)) (node (lf 1695947) (lf 1153002877594271752) (lf 1695947) (lf 1695947)) (node (lf 132507057823917) (lf 1153019371074240532) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671579275) (lf 927841589735833654) (lf 1153055657777070142) (lf 10671579275)) (node (lf 101717107859607) (lf 131953610063926) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855446076609906933904) (lf 1071934784021839884) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9224480056519836713138) (lf 134152364916786) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1409392645) (lf 3293453) (lf 1153024869706203172) (lf 1409392645)) (node (lf 128104984289447) (lf 116557896908816) (lf 128104984289447) (lf 128104984289447)) (node (lf 35738356244511) (lf 134154579509260) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843423) (lf 936852081955274764) (lf 1843423) (lf 1843423))) (node (node (lf 11476885643) (lf 3457359) (lf 8781496949281563050026) (lf 11476885643)) (node (lf 130304812884133) (lf 837756396002197534) (lf 130304812884133) (lf 130304812884133)) (node (lf 1630403) (lf 1099000916973879352) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 1153025967741452302) (lf 16040911015) (lf 16040911015))) (node (node (lf 14295408787) (lf 9663963152) (lf 9002857882564526833714) (lf 14295408787)) (node (lf 133603213631667) (lf 7600896322462261133356) (lf 133603213631667) (lf 133603213631667)) (node (lf 61028331806735) (lf 6125057697579801018376) (lf 61028331806735) (lf 61028331806735)) (node (lf 9372026984762366017742) (lf 93469494558756) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 105014032031887) (lf 13087801408) (lf 1153055660595642472) (lf 105014032031887)) (node (lf 35737953558553) (lf 8265042170506912530496) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098997070630109332) (lf 12348489740) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577880247) (lf 134153036005436) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9597689991) (lf 3522847) (lf 6789194543922755797030) (lf 9597689991)) (node (lf 8560118009301034107016) (lf 92369177608216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 69823216672799) (lf 14966734898) (lf 69823216672799) (lf 69823216672799)) (node (lf 843877) (lf 1062977062656868364) (lf 843877) (lf 843877))) (node (node (lf 87420906365067) (lf 3375457) (lf 1153055656434892842) (lf 87420906365067)) (node (lf 25841409253391) (lf 9371783745845017919518) (lf 25841409253391) (lf 25841409253391)) (node (lf 13490512007) (lf 140753462091886) (lf 13490512007) (lf 13490512007)) (node (lf 128108474212521) (lf 101165002326036) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671546503) (lf 774708756708950046) (lf 9002866893062316474424) (lf 10671546503)) (node (lf 7852154901) (lf 1008906378532012078) (lf 7852154901) (lf 7852154901)) (node (lf 1712209) (lf 8707655911099364409352) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 129753513033766) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88255274378863047984037892) (lf 1144046257687216240) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1531963) (lf 116561655005256) (lf 1531963) (lf 1531963)) (node (lf 1728711) (lf 936838887815544844) (lf 1728711) (lf 1728711)) (node (lf 1711434936395595836) (lf 130857453863016) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 79790579942186610048679940) (lf 3391789) (lf 1153025969352065062) (lf 79790579942186610048679940)) (node (lf 1053944578863022218) (lf 102264782405656) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1144019871287689374) (lf 1062972118612672548) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1990851) (lf 134149948997646) (lf 1990851) (lf 1990851))) (node (node (lf 44531361898509) (lf 3178861) (lf 8707709976285125509168) (lf 44531361898509)) (node (lf 35737416605737) (lf 116558836432926) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912455614601) (lf 1071931485486940168) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846282987) (lf 1153012774004375572) (lf 16846282987) (lf 16846282987))) (node (node (lf 119309428007049) (lf 819749701120606252) (lf 9002866895261339729980) (lf 119309428007049)) (node (lf 1499191) (lf 1144030862041055278) (lf 1499191) (lf 1499191)) (node (lf 14027448465) (lf 1153029265873731592) (lf 14027448465) (lf 14027448465)) (node (lf 132507057660081) (lf 101166881374256) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 127004935774343) (lf 8264852992934283558928) (lf 127004935774343) (lf 127004935774343)) (node (lf 103916399583387) (lf 139652204838996) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973286937) (lf 855777391849848844) (lf 5973286937) (lf 5973286937)) (node (lf 141304358887615) (lf 7674611236765148987428) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 6936804524210208047140) (lf 1597575)) (node (lf 31338833158153) (lf 9371765723749927010320) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362575917) (lf 116010288283660) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 1098976173398310924) (lf 1728667) (lf 1728667))) (node (node (lf 7379454313395251101828) (lf 3440961) (lf 1153019372550635562) (lf 7379454313395251101828)) (node (lf 59926403915789) (lf 8264898036627138740254) (lf 59926403915789) (lf 59926403915789)) (node (lf 106115557171377) (lf 1004403883919212594) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443547813) (lf 8707655914397899292686) (lf 16443547813) (lf 16443547813))) (node (node (lf 10134659219) (lf 3473789) (lf 1153051258790969392) (lf 10134659219)) (node (lf 132504104607913) (lf 7822320299542938452008) (lf 132504104607913) (lf 132504104607913)) (node (lf 13893197963) (lf 96766150443016) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 9002839851673342902292) (lf 1957999) (lf 1957999))) (node (node (lf 12684845205) (lf 1144014371850010678) (lf 1153052359644790852) (lf 12684845205)) (node (lf 105015642742935) (lf 8855301948771138011194) (lf 105015642742935) (lf 105015642742935)) (node (lf 1990867) (lf 792714901499052044) (lf 1990867) (lf 1990867)) (node (lf 958549) (lf 107764488110136) (lf 958549) (lf 958549)))) (node (node (node (lf 4630814725) (lf 3440913) (lf 8781587017975575740452) (lf 4630814725)) (node (lf 128104984289445) (lf 139647641436176) (lf 128104984289445) (lf 128104984289445)) (node (lf 69823350956087) (lf 14161182740) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 140750105313292) (lf 1843297) (lf 1843297))) (node (node (lf 1206973497100812292) (lf 3375445) (lf 1153025969620500522) (lf 1206973497100812292)) (node (lf 1062952877965025450) (lf 10603577374) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 97926681115941660810297348) (lf 1004410481660166204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243913) (lf 1153035863346249742) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14295408773) (lf 734173610880778264) (lf 1153025970157371442) (lf 14295408773)) (node (lf 1089971177395601554) (lf 105564659515436) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 100949364644900102929465358) (lf 1153011673687425032) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144046262788341966) (lf 103365099356196) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 999903581552427150) (lf 14227767331) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 3825541145) (lf 8855365002464456196160) (lf 3825541145) (lf 3825541145)) (node (lf 729111) (lf 13959299084) (lf 729111) (lf 729111)) (node (lf 1144050111280365750) (lf 134153170223166) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 10134610055) (lf 3309861) (lf 6789203551122010554406) (lf 10134610055)) (node (lf 58827026571307) (lf 7379472332187444281368) (lf 58827026571307) (lf 58827026571307)) (node (lf 106115691405471) (lf 15839518828) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892581) (lf 140753326931980) (lf 1892581) (lf 1892581))) (node (node (lf 113810124972175) (lf 3490145) (lf 9002812845468741419056) (lf 113810124972175)) (node (lf 61026049810447) (lf 105563719991326) (lf 61026049810447) (lf 61026049810447)) (node (lf 1646665) (lf 666607512983797768) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 127553281785876) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1253401) (lf 878301993499017246) (lf 1153029269094957112) (lf 1253401)) (node (lf 3825508373) (lf 1144016568389681198) (lf 3825508373) (lf 3825508373)) (node (lf 62128917192783) (lf 8560117987306438590472) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107217) (lf 97867943788586) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1026915284316102818) (lf 6346364587667236257808) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 34638576115755) (lf 139651399532616) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023647) (lf 1098968476816801804) (lf 2023647) (lf 2023647)) (node (lf 1711431637323710524) (lf 134156257230956) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 79791760605869320014209028) (lf 3424565) (lf 1153051258119880742) (lf 79791760605869320014209028)) (node (lf 26941055131661) (lf 7600959361861928157208) (lf 26941055131661) (lf 26941055131661)) (node (lf 35738356260921) (lf 140751649669156) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315726437) (lf 7674584203072756809742) (lf 7315726437) (lf 7315726437))) (node (node (lf 26939175837705) (lf 3342701) (lf 9002866888664269963312) (lf 26939175837705)) (node (lf 62125695672337) (lf 139648580960286) (lf 62125695672337) (lf 62125695672337)) (node (lf 128107668906181) (lf 6051171642093026263048) (lf 128107668906181) (lf 128107668906181)) (node (lf 15772246187) (lf 8707628896098669903892) (lf 15772246187) (lf 15772246187))) (node (node (lf 7969822186296669536392) (lf 1080958479508570156) (lf 8781532987974186729532) (lf 7969822186296669536392)) (node (lf 34638307680295) (lf 17046683694) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085573265) (lf 1153051256106614792) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419117745) (lf 114361021104176) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1035920284480454790) (lf 7379454313390888255504) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 138001528610987) (lf 116007603634184) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272265) (lf 1062942977795899404) (lf 15101272265) (lf 15101272265)) (node (lf 9445881521099733975230) (lf 9002776810074652622884) (lf 9445881521099733975230) (lf 9445881521099733975230)))))) (node (node (node (node (node (lf 90119) (lf 141304358904001) (lf 7010555471708161441828) (lf 90119)) (node (lf 22542605918217) (lf 6862963493724590800912) (lf 22542605918217) (lf 22542605918217)) (node (lf 9224227824150620029082) (lf 1004406080123928584) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007709) (lf 828759092217905164) (lf 1007709) (lf 1007709))) (node (node (lf 110511187370119) (lf 3424567) (lf 7231916403891613597738) (lf 110511187370119)) (node (lf 33538124898317) (lf 116558433779736) (lf 33538124898317) (lf 33538124898317)) (node (lf 11806208975238779568176) (lf 1004406082405629994) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693605) (lf 6789167509130851991566) (lf 7315693605) (lf 7315693605))) (node (node (lf 97316511015049) (lf 3457393) (lf 8560226095687728234544) (lf 97316511015049)) (node (lf 91880723694654925561987088) (lf 11274666024) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8560262142083443769540) (lf 7010402333927667777544) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194605) (lf 8707655917696434176020) (lf 7584194605) (lf 7584194605))) (node (node (lf 2080595979) (lf 131952334995502) (lf 1153049060572987452) (lf 2080595979)) (node (lf 105015777091763) (lf 105565330604086) (lf 105015777091763) (lf 105015777091763)) (node (lf 16175079633) (lf 792711602964119564) (lf 16175079633) (lf 16175079633)) (node (lf 9445818463007429755056) (lf 17181311024) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1597587) (lf 3178761) (lf 1153022670682914852) (lf 1597587)) (node (lf 57727649128457) (lf 7379562399781945344016) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953559227) (lf 122608163454988) (lf 12953559227) (lf 12953559227)) (node (lf 6510321749) (lf 1044936275599491084) (lf 6510321749) (lf 6510321749))) (node (node (lf 1006739467) (lf 3178821) (lf 8707691958588081111082) (lf 1006739467)) (node (lf 130304007577771) (lf 6862963501421172195358) (lf 130304007577771) (lf 130304007577771)) (node (lf 9445602264933595545776) (lf 1098994319501459506) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449927719) (lf 1153022669206519822) (lf 7449927719) (lf 7449927719))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 7231952437086679138354) (lf 7748434236364146507923)) (node (lf 1080969475564863632) (lf 819749693805674540) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15906513093) (lf 107761266884616) (lf 15906513093) (lf 15906513093)) (node (lf 110621361578709332567834670) (lf 1153025968144105492) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1540244) (lf 12483584058) (lf 8781713142954398154832) (lf 1540244)) (node (lf 9076626847213796245654) (lf 116560715481146) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762089264516544363790356) (lf 1098959680723648524) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706416615636) (lf 134152767569976) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 13221666949) (lf 3424537) (lf 1153051257985663012) (lf 13221666949)) (node (lf 128105521225897) (lf 7084261376612771282968) (lf 128105521225897) (lf 128105521225897)) (node (lf 34638576148511) (lf 14161313828) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401457315920) (lf 1062957271447273484) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1171471) (lf 3424599) (lf 8781587021274110623786) (lf 1171471)) (node (lf 26941189349391) (lf 100066161770526) (lf 26941189349391) (lf 26941189349391)) (node (lf 15369674949) (lf 140752455188542) (lf 15369674949) (lf 15369674949)) (node (lf 13282128667113555558440) (lf 9003074035555431710734) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3691241495) (lf 954852741401444376) (lf 9003083062545895768114) (lf 3691241495)) (node (lf 3825623061) (lf 116559775957036) (lf 3825623061) (lf 3825623061)) (node (lf 113813078204559) (lf 6789167505832317108232) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946225) (lf 134151425392676) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 417827) (lf 1144030866671910996) (lf 417827) (lf 417827)) (node (lf 106115288604825) (lf 123158187999296) (lf 106115288604825) (lf 106115288604825)) (node (lf 974871) (lf 2097164) (lf 974871) (lf 974871)) (node (lf 17114816755) (lf 17181474884) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 7305658333200028598407) (lf 3326247) (lf 8707691956389057855526) (lf 7305658333200028598407)) (node (lf 90068884532267569981440010) (lf 864774695634190360) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 105015911309471) (lf 1004400584444756004) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925351) (lf 96766553096206) (lf 1925351) (lf 1925351))) (node (node (lf 927820697673220230) (lf 3228003) (lf 8781478938181588418608) (lf 927820697673220230)) (node (lf 35737416622125) (lf 8855337962174994251806) (lf 35737416622125) (lf 35737416622125)) (node (lf 57729796874249) (lf 828737101985054728) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742795) (lf 6493992585651732906004) (lf 7315742795) (lf 7315742795))) (node (node (lf 84628054252196339615170568) (lf 13087522846) (lf 1153049060304551992) (lf 84628054252196339615170568)) (node (lf 7852236821) (lf 13422362670) (lf 7852236821) (lf 7852236821)) (node (lf 62127843385361) (lf 7010609499510527197192) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363505) (lf 114360618450986) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 56628540203047) (lf 7600743184681767469072) (lf 56628540203047) (lf 56628540203047)) (node (lf 94905178124558541550600218) (lf 9371954909019137376334) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002143725928598) (lf 1044926379994693644) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 14093884494345342271550) (lf 6494001601647080685604) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1138821) (lf 141304291786944) (lf 9002803831672416895012) (lf 1138821)) (node (lf 57727649128487) (lf 9664053264) (lf 57727649128487) (lf 57727649128487)) (node (lf 1548349) (lf 116008409006092) (lf 1548349) (lf 1548349)) (node (lf 1007643) (lf 1044931877552914444) (lf 1007643) (lf 1007643))) (node (node (lf 110510650499205) (lf 3506491) (lf 9002803834970951778346) (lf 110510650499205)) (node (lf 26941055082509) (lf 139648178307096) (lf 26941055082509) (lf 26941055082509)) (node (lf 1441187618913452080) (lf 950362887279837232) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443580645) (lf 8707628892800135020558) (lf 16443580645) (lf 16443580645))) (node (node (lf 96766755192968) (lf 3449251) (lf 1153035865627951152) (lf 96766755192968)) (node (lf 106114751766697) (lf 9371765736944066543656) (lf 106114751766697) (lf 106114751766697)) (node (lf 8560262142083443769480) (lf 8781289765007005958152) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507057873069) (lf 6936777493816350752788) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1269899) (lf 1597486) (lf 8560226103384309628990) (lf 1269899)) (node (lf 105015777091751) (lf 116560447045686) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085524113) (lf 936826793187459084) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662515) (lf 107764085456946) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409359877) (lf 3178765) (lf 8707709969688055742500) (lf 1409359877)) (node (lf 92919941079177) (lf 9371810759746200797200) (lf 92919941079177) (lf 92919941079177)) (node (lf 1564735) (lf 122608700391436) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 140749836845068) (lf 778319) (lf 778319))) (node (node (lf 10403045515) (lf 3424585) (lf 7674692304856976687146) (lf 10403045515)) (node (lf 103915728511141) (lf 94568603549726) (lf 103915728511141) (lf 103915728511141)) (node (lf 1153027620096901296) (lf 1004407182856798264) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638257831) (lf 8707709957593427836942) (lf 15638257831) (lf 15638257831))) (node (node (lf 5704425477) (lf 3539327) (lf 7010609522600271380530) (lf 5704425477)) (node (lf 3691405331) (lf 7379517379178834346028) (lf 3691405331) (lf 3691405331)) (node (lf 15839396036) (lf 130851011411976) (lf 15839396036) (lf 15839396036)) (node (lf 132507192058063) (lf 9003074038853966594068) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10551960982613777399822) (lf 12885426211) (lf 8781713156148537688168) (lf 10551960982613777399822)) (node (lf 4362543159) (lf 9372026955618059157562) (lf 4362543159) (lf 4362543159)) (node (lf 134704470204565) (lf 11408850956) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800631) (lf 114361826410556) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1006706695) (lf 3440927) (lf 6567806593440074252326) (lf 1006706695)) (node (lf 8560118009301034123428) (lf 86871619387416) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 69823216705567) (lf 14161412144) (lf 69823216705567) (lf 69823216705567)) (node (lf 140752589668568) (lf 1071971067906097164) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 43433863667727) (lf 3440987) (lf 8781713122063677227050) (lf 43433863667727)) (node (lf 61026184060967) (lf 8264979101420431556638) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302198343) (lf 1062977069569114216) (lf 5302198343) (lf 5302198343)) (node (lf 132506789404841) (lf 93468420816916) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12282175639) (lf 10201096216) (lf 8707709980683172020280) (lf 12282175639)) (node (lf 7852236851) (lf 139649520484396) (lf 7852236851) (lf 7852236851)) (node (lf 8781650092566125297806) (lf 6936768480020026228744) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722695761) (lf 101166210285606) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1466531) (lf 15033983072) (lf 1466531) (lf 1466531)) (node (lf 101717040758936) (lf 8855365006862502707272) (lf 101717040758936) (lf 101717040758936)) (node (lf 1777863) (lf 828752495148040204) (lf 1777863) (lf 1777863)) (node (lf 16846250171) (lf 134154378182736) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 40133852274697) (lf 3260715) (lf 7010609516003201613862) (lf 40133852274697)) (node (lf 1053944578930204834) (lf 8264961083723387158552) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 864796144299327646) (lf 1004407181514620964) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990891) (lf 114358739402766) (lf 1990891) (lf 1990891))) (node (node (lf 1187857) (lf 3228009) (lf 7231970450385677025328) (lf 1187857)) (node (lf 35737416622097) (lf 8855364983772758523934) (lf 35737416622097) (lf 35737416622097)) (node (lf 99135754527527676485861384) (lf 936823494652559368) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846266603) (lf 8707601874500905631764) (lf 16846266603) (lf 16846266603))) (node (node (lf 101715094462601) (lf 13087604776) (lf 7231979464182001549372) (lf 101715094462601)) (node (lf 11363716799950966112276) (lf 13825065006) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 14027448521) (lf 1153024867827154952) (lf 14027448521) (lf 14027448521)) (node (lf 132507057856689) (lf 134151828045866) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88859811120682653817520134) (lf 6715326490739862650896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 103916399648939) (lf 123159530176596) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385241) (lf 801734195516096524) (lf 5973385241) (lf 5973385241)) (node (lf 141304358985919) (lf 6494019616045590200356) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 1138823) (lf 141303352131776) (lf 8707664933691781955620) (lf 1138823)) (node (lf 31339370061861) (lf 7600878292670588829712) (lf 31339370061861) (lf 31339370061861)) (node (lf 4094124077) (lf 116009617113100) (lf 4094124077) (lf 4094124077)) (node (lf 1826971) (lf 140749299908620) (lf 1826971) (lf 1826971))) (node (node (lf 110512261177481) (lf 3350935) (lf 7010564482205951082538) (lf 110512261177481)) (node (lf 59926672416781) (lf 7084306415907579953182) (lf 59926672416781) (lf 59926672416781)) (node (lf 106115691389105) (lf 140751649767472) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676933) (lf 7231916388498450808846) (lf 15906676933) (lf 15906676933))) (node (node (lf 936845489248256136) (lf 3391869) (lf 1153049059767681072) (lf 936845489248256136)) (node (lf 132504104607917) (lf 7822284270745919422504) (lf 132504104607917) (lf 132504104607917)) (node (lf 1925323) (lf 90169080578056) (lf 1925323) (lf 1925323)) (node (lf 16175177901) (lf 6936804515414115024916) (lf 16175177901) (lf 16175177901))) (node (node (lf 12550660251) (lf 954863187500105782) (lf 1153035866970128452) (lf 12550660251)) (node (lf 135802102669479) (lf 139650191573046) (lf 135802102669479) (lf 135802102669479)) (node (lf 696403) (lf 9932275724) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 17181327410) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483134469) (lf 3326221) (lf 7674701308757696561188) (lf 2483134469)) (node (lf 101716168335497) (lf 123154966773776) (lf 101716168335497) (lf 101716168335497)) (node (lf 69823350956091) (lf 17181597708) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827023) (lf 1044938474622779404) (lf 1827023) (lf 1827023))) (node (node (lf 13624500363) (lf 3490127) (lf 1153024870108856362) (lf 13624500363)) (node (lf 846773498580123812) (lf 864777994169073694) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1663171) (lf 140751649833016) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 7674728318260832927758) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268876933) (lf 10939924496) (lf 1153024870645727282) (lf 10268876933)) (node (lf 133603213598867) (lf 8855274919476792344620) (lf 133603213598867) (lf 133603213598867)) (node (lf 61028197556239) (lf 6493992579054663139336) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144046262788374758) (lf 96768029491236) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 999886538786652302) (lf 13423108168) (lf 1153052362329145452) (lf 999886538786652302)) (node (lf 31339772715033) (lf 8855337980866691924032) (lf 31339772715033) (lf 31339772715033)) (node (lf 1098995421161226388) (lf 12616957964) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783975) (lf 17181409340) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10134560903) (lf 3178789) (lf 8560081975002093977638) (lf 10134560903)) (node (lf 1400875) (lf 774702701878804504) (lf 1400875) (lf 1400875)) (node (lf 69823216607263) (lf 14966784056) (lf 69823216607263) (lf 69823216607263)) (node (lf 876645) (lf 1071984262045827084) (lf 876645) (lf 876645))) (node (node (lf 113809185431691) (lf 3408225) (lf 6789203556619568693296) (lf 113809185431691)) (node (lf 61026049810471) (lf 7600923336363444011038) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893165191) (lf 140753864646772) (lf 13893165191) (lf 13893165191)) (node (lf 132506789159081) (lf 103364025614356) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12282224791) (lf 878296495940796446) (lf 1153025970560024632) (lf 12282224791)) (node (lf 4094107685) (lf 12214255662) (lf 4094107685) (lf 4094107685)) (node (lf 53331750412361) (lf 9002803816279254106120) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510795824) (lf 130853024677926) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 95119098552453) (lf 17046986878) (lf 95119098552453) (lf 95119098552453)) (node (lf 34638710399027) (lf 123158724870216) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023635) (lf 1044925280483049484) (lf 2023635) (lf 2023635)) (node (lf 1711434936395464764) (lf 134155988795496) (lf 1711434936395464764) (lf 1711434936395464764)))) (node (node (node (lf 79791760605864921497911300) (lf 3178801) (lf 1153029267886997542) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 7822284261949826400280) (lf 1417261) (lf 1417261)) (node (lf 1144019871287656606) (lf 1071972720797663268) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990819) (lf 17181032462) (lf 1990819) (lf 1990819))) (node (node (lf 26939175854089) (lf 3195245) (lf 8781496952580097933360) (lf 26939175854089)) (node (lf 62125695672361) (lf 123155906297886) (lf 62125695672361) (lf 62125695672361)) (node (lf 128106595147913) (lf 1098953083653816328) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 6494019607249497178132) (lf 16040943819) (lf 16040943819))) (node (node (lf 828746454143238280) (lf 878301994438541356) (lf 1153025970828460092) (lf 828746454143238280)) (node (lf 34638441930803) (lf 15033172014) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085573321) (lf 9002947931467330224136) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419314385) (lf 103365904662576) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 127005875298439) (lf 86871082516496) (lf 127005875298439) (lf 127005875298439)) (node (lf 138001394393259) (lf 131956428636256) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101272277) (lf 882798990016725004) (lf 15101272277) (lf 15101272277)) (node (lf 140204578889919) (lf 8560054952304818077732) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 1204363) (lf 3293443) (lf 7010591500505180471332) (lf 1204363)) (node (lf 57728185999397) (lf 7084387473004291375120) (lf 57728185999397) (lf 57728185999397)) (node (lf 532541) (lf 122607358050316) (lf 532541) (lf 532541)) (node (lf 2056395) (lf 140749434142732) (lf 2056395) (lf 2056395))) (node (node (lf 7379454317793297612932) (lf 3473729) (lf 6936804527508742930474) (lf 7379454317793297612932)) (node (lf 59927477723149) (lf 92369580261406) (lf 59927477723149) (lf 59927477723149)) (node (lf 141300197728441) (lf 1044951123972915250) (lf 141300197728441) (lf 141300197728441)) (node (lf 15369543845) (lf 8781442890692871716878) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403094675) (lf 3506557) (lf 1153052358302613552) (lf 10403094675)) (node (lf 132503030800529) (lf 8265069178910537269288) (lf 132503030800529) (lf 132503030800529)) (node (lf 15772246155) (lf 97865662087176) (lf 15772246155) (lf 15772246155)) (node (lf 69826572574799) (lf 1153022669609173012) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1261716) (lf 1144021519950659638) (lf 1153055658179723332) (lf 1261716)) (node (lf 135802505322663) (lf 105565599039546) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728659) (lf 801722100888010764) (lf 1728659) (lf 1728659)) (node (lf 134706416615636) (lf 114361557975096) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 10000343173) (lf 3457297) (lf 1153035864822644772) (lf 10000343173)) (node (lf 101716168319113) (lf 6198817661073102192664) (lf 101716168319113) (lf 101716168319113)) (node (lf 35738356146207) (lf 14966489108) (lf 35738356146207) (lf 35738356146207)) (node (lf 12986944728738600517712) (lf 936853181466918924) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9887652990688889487364) (lf 3391829) (lf 8707746001783609655338) (lf 9887652990688889487364)) (node (lf 1062952877763674276) (lf 1144001175226794014) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 11953940565910645915652) (lf 1044951124644003900) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129454227529) (lf 8707908115977032499214) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 954846693886673028) (lf 774708756306296856) (lf 1153035865762168882) (lf 954846693886673028)) (node (lf 1089973376418857106) (lf 8855337969871575646252) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 100949364644900102929432590) (lf 6494001586253917896712) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144045712696983758) (lf 104464611000356) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 8191210140077751713934) (lf 14228414548) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35737953443865) (lf 113262583201856) (lf 35737953443865) (lf 35737953443865)) (node (lf 974931) (lf 15570108428) (lf 974931) (lf 974931)) (node (lf 2056315) (lf 17181425726) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 6936777503711955402790) (lf 11208351879)) (node (lf 90067113590792198824411146) (lf 7600833261072361553944) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 140200686117051) (lf 2097375) (lf 140200686117051) (lf 140200686117051)) (node (lf 1925349) (lf 140753863868428) (lf 1925349) (lf 1925349))) (node (node (lf 113810124955787) (lf 3514795) (lf 1153019372953288752) (lf 113810124955787)) (node (lf 34637770711055) (lf 9371810767442782191646) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729796874309) (lf 9126903816) (lf 57729796874309) (lf 57729796874309)) (node (lf 1049465172316979368) (lf 129752305074196) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 31337759285257) (lf 837759151492251678) (lf 9002947957855609290808) (lf 31337759285257)) (node (lf 7852204069) (lf 927847081589604398) (lf 7852204069) (lf 7852204069)) (node (lf 53331750412305) (lf 8707691939896383438856) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107185) (lf 101166478721066) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8412490009117514285188) (lf 684626311284719632) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 67623924949035) (lf 8855392031758801862734) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826967) (lf 140748494503948) (lf 1826967) (lf 1826967)) (node (lf 2089087) (lf 17181802604) (lf 2089087) (lf 2089087)))) (node (node (node (lf 84122371432583) (lf 3506485) (lf 1153055656166457382) (lf 84122371432583)) (node (lf 59926672416811) (lf 109961363914776) (lf 59926672416811) (lf 59926672416811)) (node (lf 35738356260913) (lf 140752454975524) (lf 35738356260913) (lf 35738356260913)) (node (lf 7852597349) (lf 8560027918612425900046) (lf 7852597349) (lf 7852597349))) (node (node (lf 44531361882121) (lf 3285391) (lf 1153025970023153712) (lf 44531361882121)) (node (lf 35737416572945) (lf 94569274638376) (lf 35737416572945) (lf 35737416572945)) (node (lf 119310502109321) (lf 6124958618387998687240) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234301610) (lf 9002776801278559600660) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 972878684850667656) (lf 11544059948) (lf 1153029269363392572) (lf 972878684850667656)) (node (lf 93694038668630720082395158) (lf 7084387493895012302902) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178595473) (lf 1153055654153191432) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818464107210014896) (lf 127555160834096) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1035927981061849222) (lf 7600815242275805528080) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102816351084699) (lf 122604673400840) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272217) (lf 1071950177184858124) (lf 15101272217) (lf 15101272217)) (node (lf 9445881521099197104318) (lf 1153014974101405732) (lf 9445881521099197104318) (lf 9445881521099197104318)))))) (node (node (node (node (node (lf 548871) (lf 141304358772929) (lf 7674638258362913259556) (lf 548871)) (node (lf 57727112241189) (lf 94567664025616) (lf 57727112241189) (lf 57727112241189)) (node (lf 9224227824150619963546) (lf 1062965519663857672) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 761883) (lf 846773490995822604) (lf 761883) (lf 761883))) (node (node (lf 110512261111943) (lf 3359035) (lf 7674638261661448142890) (lf 110512261111943)) (node (lf 59927477723179) (lf 123155503644696) (lf 59927477723179) (lf 59927477723179)) (node (lf 1441187619047702584) (lf 140752455024682) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 6936741461720796839950) (lf 7852564549) (lf 7852564549))) (node (node (lf 114908697059465) (lf 3482023) (lf 8707800048277673082928) (lf 114908697059465)) (node (lf 91882494649641645491191848) (lf 1144006672784932904) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 7969930299079227113608) (lf 7674485120582419595272) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693613) (lf 9002803822876323872788) (lf 7315693613) (lf 7315693613))) (node (node (lf 3959676955) (lf 376867) (lf 1153052359107919932) (lf 3959676955)) (node (lf 101717107957927) (lf 9371810780636921724982) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101206673) (lf 828740400519954444) (lf 15101206673) (lf 15101206673)) (node (lf 1990771) (lf 101167015591986) (lf 1990771) (lf 1990771)))) (node (node (node (lf 7158066364012550996100) (lf 3227913) (lf 7010609514903689986084) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 7600923328666862616592) (lf 57728185999369) (lf 57728185999369)) (node (lf 12685107373) (lf 116011227922444) (lf 12685107373) (lf 12685107373)) (node (lf 794717) (lf 1062950674377408524) (lf 794717) (lf 794717))) (node (node (lf 2885787659) (lf 3195205) (lf 9002839863767970807850) (lf 2885787659)) (node (lf 103915460059301) (lf 7379472335485979164702) (lf 103915460059301) (lf 103915460059301)) (node (lf 1153027620231151800) (lf 1099000916571226162) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040927463) (lf 7231970431693979353102) (lf 16040927463) (lf 16040927463))) (node (node (lf 1220629) (lf 3441023) (lf 8707691962986127622194) (lf 1220629)) (node (lf 1080969475564830864) (lf 837764092583591980) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 13960298692) (lf 114358336749576) (lf 13960298692) (lf 13960298692)) (node (lf 140203907735787) (lf 1153029266679037972) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1302559) (lf 12482797626) (lf 1153051260938453072) (lf 1302559)) (node (lf 9076653869361651826838) (lf 123157785346106) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632852) (lf 140747420631052) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443539668) (lf 17181376568) (lf 16443539668) (lf 16443539668)))) (node (node (node (lf 13221798021) (lf 3522841) (lf 1153052357497307172) (lf 13221798021)) (node (lf 128104984289417) (lf 7600770210677578252312) (lf 128104984289417) (lf 128104984289417)) (node (lf 69823216705591) (lf 14966620196) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345441489) (lf 140750642249740) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 25840603766799) (lf 3490135) (lf 1153035865225297962) (lf 25840603766799)) (node (lf 61026184060971) (lf 9371765731446508404766) (lf 61026184060971) (lf 61026184060971)) (node (lf 14295801989) (lf 1062965523690389572) (lf 14295801989) (lf 14295801989)) (node (lf 13282160193960348811304) (lf 1153051256509267982) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10268893331) (lf 1080953530968047640) (lf 1153052358436831282) (lf 10268893331)) (node (lf 7852204083) (lf 9371900847131911159852) (lf 7852204083) (lf 7852204083)) (node (lf 131405532684431) (lf 6936741458422261956616) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856913489) (lf 17181212708) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1351843) (lf 15033172003) (lf 1351843) (lf 1351843)) (node (lf 864792845495894168) (lf 131954281152576) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 103367511432038938879508502) (lf 765702099425329164) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816747) (lf 127557308317776) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1122313) (lf 3162411) (lf 8781478932684030279718) (lf 1122313)) (node (lf 102815948431499) (lf 927825091356901400) (lf 102815948431499) (lf 102815948431499)) (node (lf 140200551866551) (lf 950360687451242532) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990887) (lf 101164599672846) (lf 1990887) (lf 1990887))) (node (node (lf 927828394321764490) (lf 3309923) (lf 9002839867066505691184) (lf 927828394321764490)) (node (lf 26941189365777) (lf 109961766567966) (lf 26941189365777) (lf 26941189365777)) (node (lf 99135754527527676485877828) (lf 846751500762972168) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315742763) (lf 6567779561946705330196) (lf 7315742763) (lf 7315742763))) (node (node (lf 10330573028832560988168) (lf 1144003926154002462) (lf 9003074058645175894072) (lf 10330573028832560988168)) (node (lf 7852040213) (lf 1144024264971190318) (lf 7852040213) (lf 7852040213)) (node (lf 62128917192721) (lf 7231970428395444469768) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507191877809) (lf 127554758180906) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88858040197222780681601030) (lf 83572547584016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105016045559987) (lf 131955220676686) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777753) (lf 1062940778772611084) (lf 1777753) (lf 1777753)) (node (lf 115457101795695841518534718) (lf 6789149506826970382372) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204357) (lf 141304291655872) (lf 1153018272636338212) (lf 1204357)) (node (lf 31338833174537) (lf 1143993478645399568) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362575931) (lf 1826828) (lf 4362575931) (lf 4362575931)) (node (lf 104576584825608356753915930) (lf 1062946276330831884) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 92919001325701) (lf 3522875) (lf 1153018273038991402) (lf 92919001325701)) (node (lf 59926672416805) (lf 756691601904173086) (lf 59926672416805) (lf 59926672416805)) (node (lf 106115691421881) (lf 1004406082808283184) (lf 106115691421881) (lf 106115691421881)) (node (lf 15638241477) (lf 8781415869095107444750) (lf 15638241477) (lf 15638241477))) (node (node (lf 114358941237384) (lf 3187075) (lf 8707908134668730171440) (lf 114358941237384)) (node (lf 97318390276241) (lf 7084387486198430908456) (lf 97318390276241) (lf 97318390276241)) (node (lf 8560262142083443753096) (lf 81372987424776) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726061) (lf 8707664924895688933396) (lf 15906726061) (lf 15906726061))) (node (node (lf 1532059) (lf 139648916504622) (lf 1153051259730493502) (lf 1532059)) (node (lf 105015777091735) (lf 123157516910646) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178546321) (lf 1044913185854963724) (lf 132505178546321) (lf 132505178546321)) (node (lf 16577880243) (lf 114361155321906) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483101701) (lf 3195149) (lf 8781496945983028166692) (lf 2483101701)) (node (lf 128104447402149) (lf 109960827043856) (lf 128104447402149) (lf 128104447402149)) (node (lf 35738356244535) (lf 127557509644300) (lf 35738356244535) (lf 35738356244535)) (node (lf 1040479) (lf 855787287454646284) (lf 1040479) (lf 1040479))) (node (node (lf 11476787339) (lf 3359055) (lf 8560136020396645777450) (lf 11476787339)) (node (lf 130304007577765) (lf 9371720695450234617886) (lf 130304007577765) (lf 130304007577765)) (node (lf 565315) (lf 1062972119954849848) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 8781496933888400261134) (lf 16577847527) (lf 16577847527))) (node (node (lf 10268876947) (lf 774708755769425936) (lf 8707709977384637136946) (lf 10268876947)) (node (lf 7717969971) (lf 100067101294636) (lf 7717969971) (lf 7717969971)) (node (lf 1695823) (lf 134149546344456) (lf 1695823) (lf 1695823)) (node (lf 140203907735759) (lf 1153051256911921172) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10551960982613777367054) (lf 12886237248) (lf 1153051262549065832) (lf 10551960982613777367054)) (node (lf 3825655849) (lf 139650460008506) (lf 3825655849) (lf 3825655849)) (node (lf 1098997070630109380) (lf 11811553292) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7986798647) (lf 127555966140476) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2617319431) (lf 3473695) (lf 6789167522324991524902) (lf 2617319431)) (node (lf 8560081976655523119240) (lf 9371657641756916432920) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 34638307647519) (lf 14966718512) (lf 34638307647519) (lf 34638307647519)) (node (lf 140752589668560) (lf 1098992666072973324) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 81604190059559036492267526) (lf 3490139) (lf 9003074050948594499626) (lf 81604190059559036492267526)) (node (lf 61026184060943) (lf 8855274911780210950174) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893181639) (lf 1099008065611399276) (lf 13893181639) (lf 13893181639)) (node (lf 128108608430249) (lf 96766955749396) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671546515) (lf 13087473688) (lf 9002857885863061717048) (lf 10671546515)) (node (lf 3422855189) (lf 837769590141796398) (lf 3422855189) (lf 3422855189)) (node (lf 8781650092566125265038) (lf 7674638242969750470664) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695729) (lf 103365233573926) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1351717) (lf 16107462768) (lf 1351717) (lf 1351717)) (node (lf 864792845495894168) (lf 113263120072776) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2023641) (lf 846766893925957644) (lf 2023641) (lf 2023641)) (node (lf 1144052310303654074) (lf 17181573200) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 40134926016521) (lf 3309867) (lf 7231970444888118886438) (lf 40134926016521)) (node (lf 1053936882281627786) (lf 100065759117336) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1144019871287689398) (lf 1044951123033391140) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1925315) (lf 129751902421006) (lf 1925315) (lf 1925315))) (node (node (lf 9346855575561) (lf 3309929) (lf 7674692308155511570480) (lf 9346855575561)) (node (lf 62126769446959) (lf 113260301500446) (lf 62126769446959) (lf 62126769446959)) (node (lf 128106595147973) (lf 1044909887320064008) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 9002749779680795328532) (lf 15906726091) (lf 15906726091))) (node (node (lf 101715094446217) (lf 1144006675268616232) (lf 8560145037491505184828) (lf 101715094446217)) (node (lf 11363716799950563344404) (lf 1080980466318344238) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 15101206735) (lf 7674701293364533772296) (lf 15101206735) (lf 15101206735)) (node (lf 141303419347153) (lf 17181261866) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 100616656707719) (lf 6862900443329807499280) (lf 100616656707719) (lf 100616656707719)) (node (lf 103916399648923) (lf 131955623329876) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510288969) (lf 828755793682972684) (lf 6510288969) (lf 6510288969)) (node (lf 141304358953199) (lf 6789167521225479897124) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 9002812838871671652388) (lf 1204359)) (node (lf 26940786647049) (lf 8264961079325340647440) (lf 26940786647049) (lf 26940786647049)) (node (lf 499771) (lf 122606686879756) (lf 499771) (lf 499771)) (node (lf 1728715) (lf 828760191729549324) (lf 1728715) (lf 1728715))) (node (node (lf 110512261243017) (lf 3375425) (lf 8707664936990316838954) (lf 110512261243017)) (node (lf 33538124849165) (lf 7379454321087469649950) (lf 33538124849165) (lf 33538124849165)) (node (lf 141300197744825) (lf 140752455073840) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676901) (lf 7674638246268285353998) (lf 15906676901) (lf 15906676901))) (node (node (lf 114361021636744) (lf 3416479) (lf 8781713125362212110384) (lf 114361021636744)) (node (lf 132503030833297) (lf 8265006128515753967656) (lf 132503030833297) (lf 132503030833297)) (node (lf 1663115) (lf 91268592222216) (lf 1663115) (lf 1663115)) (node (lf 15906676909) (lf 7231952420594004721684) (lf 15906676909) (lf 15906676909))) (node (node (lf 12550627475) (lf 12215148598) (lf 1153049061109858372) (lf 12550627475)) (node (lf 105015642841255) (lf 7822284280641524072506) (lf 105015642841255) (lf 105015642841255)) (node (lf 1745107) (lf 738671705165299724) (lf 1745107) (lf 1745107)) (node (lf 958579) (lf 103366441533496) (lf 958579) (lf 958579)))) (node (node (node (lf 4630618117) (lf 3293455) (lf 1153025969217847332) (lf 4630618117)) (node (lf 101716705222821) (lf 131951059927056) (lf 101716705222821) (lf 101716705222821)) (node (lf 35738356211759) (lf 17181696012) (lf 35738356211759) (lf 35738356211759)) (node (lf 2089183) (lf 1062952873400696844) (lf 2089183) (lf 2089183))) (node (node (lf 909820593553129611) (lf 3539279) (lf 7674701312056231444522) (lf 909820593553129611)) (node (lf 8707709976289488486564) (lf 954849988058660894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1613893) (lf 140752455139384) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 8560226076996030562318) (lf 15503777959) (lf 15503777959))) (node (node (lf 14295441557) (lf 9664225296) (lf 8707718984583891894322) (lf 14295441557)) (node (lf 837769598262853778) (lf 102266124582956) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 100949364644900102929465414) (lf 7231862342004387381256) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080995317913796814) (lf 97867541135396) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 999903581552459926) (lf 13423370312) (lf 1153055660864077932) (lf 999903581552459926)) (node (lf 4362543145) (lf 109964048269376) (lf 4362543145) (lf 4362543145)) (node (lf 729159) (lf 12751192076) (lf 729159) (lf 729159)) (node (lf 17114783927) (lf 114361960628286) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11208302727) (lf 3195173) (lf 9002803832771928522790) (lf 11208302727)) (node (lf 32438747504683) (lf 6715389545532692463640) (lf 32438747504683) (lf 32438747504683)) (node (lf 96114251527134608856891438) (lf 14966816828) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 876647) (lf 140753058463756) (lf 876647) (lf 876647))) (node (node (lf 87420906365063) (lf 3440993) (lf 6936777509209513541680) (lf 87420906365063)) (node (lf 34637770743823) (lf 7822284265248361283614) (lf 34637770743823) (lf 34637770743823)) (node (lf 15503777927) (lf 140753864745076) (lf 15503777927) (lf 15503777927)) (node (lf 1080992019110461640) (lf 104463537258516) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12282159239) (lf 89620801241118) (lf 8707746009480191049784) (lf 12282159239)) (node (lf 4094107669) (lf 864793387331960878) (lf 4094107669) (lf 4094107669)) (node (lf 62127843434569) (lf 1153018270757289992) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488242360368) (lf 17181229094) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 125905692598437) (lf 17047249022) (lf 125905692598437) (lf 125905692598437)) (node (lf 34638710399019) (lf 131954818023496) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728663) (lf 1062939679260966924) (lf 1728663) (lf 1728663)) (node (lf 1711434935858593852) (lf 17181769832) (lf 1711434935858593852) (lf 1711434935858593852)))) (node (node (node (lf 79791760605869319544422404) (lf 3211569) (lf 1153035864956862502) (lf 79791760605869319544422404)) (node (lf 26941055131685) (lf 8265006119719660945432) (lf 26941055131685) (lf 26941055131685)) (node (lf 1144019321196298398) (lf 1098994318561935396) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 8929278100447367282850) (lf 6493992582353198022670) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44531361898505) (lf 3244397) (lf 9002857881465015205936) (lf 44531361898505)) (node (lf 35737416605713) (lf 131951999451166) (lf 35737416605713) (lf 35737416605713)) (node (lf 128107132035269) (lf 140746615259144) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943787) (lf 6567806583544469602324) (lf 16040943787) (lf 16040943787))) (node (node (lf 972861642219094152) (lf 837764099630121004) (lf 7674728343549600366652) (lf 972861642219094152)) (node (lf 31339772796967) (lf 1144037459110920238) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178595529) (lf 1153035862943596552) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419314353) (lf 104465416306736) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 819747502366670982) (lf 9371657637358869921808) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 105015911276715) (lf 139653010145376) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 936842186350477324) (lf 14564368585) (lf 14564368585)) (node (lf 140204578824383) (lf 8707628904894762926116) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 8560118002699601379364) (lf 1335435)) (node (lf 57727112224777) (lf 8264979093723850162192) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362575917) (lf 116010422517772) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 846777889042399244) (lf 1663131) (lf 1663131))) (node (node (lf 7379454317793767399558) (lf 3506497) (lf 7231952432688632627242) (lf 7379454317793767399558)) (node (lf 90673421238059478307602444) (lf 9371702681051725103134) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 141300197728433) (lf 1062965522482430002) (lf 141300197728433) (lf 141300197728433)) (node (lf 9003074085041038983332) (lf 9002803819577788989454) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013707411) (lf 3539325) (lf 1153055656837546032) (lf 12013707411)) (node (lf 132504104607889) (lf 116559507521576) (lf 132504104607889) (lf 132504104607889)) (node (lf 14027415749) (lf 101164197019656) (lf 14027415749) (lf 14027415749)) (node (lf 69826572574767) (lf 7010609506107596963860) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12617728148) (lf 954870335869190202) (lf 8707908152260916215888) (lf 12617728148)) (node (lf 7010591510958326464662) (lf 9371810782835944980538) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 828743699054886924) (lf 1744981) (lf 1744981)) (node (lf 16443654372) (lf 127555697705016) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 11074084997) (lf 3522833) (lf 8781695104366632828964) (lf 11074084997)) (node (lf 128105521160357) (lf 6346391613663047041048) (lf 128105521160357) (lf 128105521160357)) (node (lf 69823350956079) (lf 1062965520469164052) (lf 69823350956079) (lf 69823350956079)) (node (lf 12986944728738600517712) (lf 1062953972912341004) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1206988890464952330) (lf 3424597) (lf 1153029268155433002) (lf 1206988890464952330)) (node (lf 1062952877965025444) (lf 6863008537417445982238) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14295834821) (lf 1044957721713770556) (lf 14295834821) (lf 14295834821)) (node (lf 62129453998121) (lf 8781695092272004923406) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1237015) (lf 878296495538143256) (lf 1153049059901898802) (lf 1237015)) (node (lf 8929061901273685835922) (lf 109962706092076) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100949364644899552838074382) (lf 6789149491433807593480) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1974385) (lf 114360215797796) (lf 1974385) (lf 1974385))) (node (node (lf 303139) (lf 14227767363) (lf 303139) (lf 303139)) (node (lf 106115288719529) (lf 8265096213702441074752) (lf 106115288719529) (lf 106115288719529)) (node (lf 778263) (lf 15838576652) (lf 778263) (lf 778263)) (node (lf 1040507) (lf 114362363281476) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13355835527) (lf 3162407) (lf 1153019372282200102) (lf 13355835527)) (node (lf 90068884532267570048622626) (lf 8855211858086892765208) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 106115691372703) (lf 950356289404665892) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990885) (lf 1153002877996924942) (lf 1990885) (lf 1990885))) (node (node (lf 113810124955783) (lf 3539297) (lf 6936804530807277813808) (lf 113810124955783)) (node (lf 61027123585063) (lf 7600959365160463040542) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535120437257) (lf 738665108095467528) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110232232) (lf 130851816718356) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10330428896601853558792) (lf 954852741804097566) (lf 1153035866164822072) (lf 10330428896601853558792)) (node (lf 7852204053) (lf 954868679756480558) (lf 7852204053) (lf 7852204053)) (node (lf 62127843434513) (lf 8781478916191355863048) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419363561) (lf 103365502009386) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1026913085091496068) (lf 6715299469142098378768) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 94902964506261946789871642) (lf 116562057658446) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023623) (lf 765703198936973324) (lf 2023623) (lf 2023623)) (node (lf 14093884496544902529118) (lf 134156391448686) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 92918464454791) (lf 3522869) (lf 6567833617236861780010) (lf 92918464454791)) (node (lf 33538124898341) (lf 9371846792941266337816) (lf 33538124898341) (lf 33538124898341)) (node (lf 35738356228145) (lf 1062965521677123622) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047258181) (lf 8781388847497343172622) (lf 7047258181) (lf 7047258181))) (node (node (lf 44533509398541) (lf 3342703) (lf 8707746005082144538672) (lf 44533509398541)) (node (lf 62126769446953) (lf 819747494782418984) (lf 62126769446953) (lf 62126769446953)) (node (lf 128106595131529) (lf 6272532570977943535624) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 1153014973027663892) (lf 1941613) (lf 1941613))) (node (node (lf 972878684850651272) (lf 13087637548) (lf 8560226102284798001212) (lf 972878684850651272)) (node (lf 93696104730989123407855654) (lf 8264979114614571089974) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101206729) (lf 9529573388) (lf 15101206729) (lf 15101206729)) (node (lf 8892402629997261095088) (lf 129754184122416) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1384489) (lf 92368640737296) (lf 1384489) (lf 1384489)) (node (lf 138001260109995) (lf 14966390792) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564270233) (lf 1098971775351734284) (lf 14564270233) (lf 14564270233)) (node (lf 9445881518900173848766) (lf 6567833613938326896676) (lf 9445881518900173848766) (lf 9445881518900173848766)))))))
set_option maxRecDepth 524288 in
private def p31848 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2421553338766122a998c5bb0c814cbe177848aa65b1f0420987d4a6571c9c3958676a5cf107497353298e3e1f8a993c3b107014b6e31792daa64b248c4695323909206aa990c63908be05540db531f882e1f5296dc64111a6248c424892125b54bee31792faa403054c900531d8326034c0da48438772210a96fc5ed0b2a4b7a98dd1c9090e4c6646d88bd91ba227a421c5950bda050409581631082210c4918917109222f40d586070b4d4c5e3df91c926164c56469931392462482988c62f0f5a10ec3f0530f824e067a986c137033d4c2e31787ad08a61f82984c46502aa473a983c6070fa94c162f88640a6071f84980c92125ff248c44b8486a5fb110431892fb8c4e4b2497189150b72245c46a8640a5f3061c3e08631028a0cac22283e31112245c42581aaa5ef1eb421d92e2a5eb04d40978026a5e705548e352f18c661932977c8b50fa94bb648b8914a3db17b42ca862523d94bae3188433030e06aa8f6c12b23d90db6195836ca5d3230446e891d0fa94b9e3ea88b5239122fe48688bea5cb16542f491ed8b4e47b48e452e38c5e1efc96487e125c3245448b8924a5bf169c0b192dd917a245c42152db835617143f052d9829205e245ac8b512294b5e0648102a5ab0eb424352d391ba2142968c487259f2124966c923112d4b2e0a687b707454b263df87d4a45318cc91452c7832606da0e9c03b03a54b162fb85b0a58712fc2d8485f80ea217c48788248d6b1adc35a85e4a5831f2495fc7b70ff54a8e0e483c9072a179435b92a2a57b19b4338812306794aee338866500ae07ea946c69925194ae634586d8a56f1a3436c52b5855610aa93ad27510ad23f63598734912702cc311486d912623f443652b38de209b2958c66d0e314abe24f842a91f7073447d52ad8dd20b6c0548260a5571ab41199276a5530384953c05b0bc94a9605482d304c14a8e03181faa54302bc13744bd895e12f294fc86710a94a760e6878d06754a6e0e6879106754a660e6865f06754a5e2698026a52b029c06044bb895e168425d433f839a199433681fd002e0cfa949c1cd002a00740fe8667067d4a46346925ca51f17dc2f2528d8b5a1e9a476c90b11d94a2e3758718832f06640cb8026a5131204183482f922220ba40bc81700114a1e34b8718a50b1be431151bb838e46ea941c5230c45211e0b388239046211a940c61d0a51077e0e3869103bd49fe34b927d838e077a93dc05f0bc949e603185e4a4e31b9c0e180a724e149de02e81faa4eb244443b52738d36076e0e381daa4e348b4130526f806e029c920870891f7047c91c481f903e23ea936c90f10bd49ae0e380470d3a077a431c6a70db1206e40d8862a4d312cc02f85470d62136212fc6e704bd499e37686ef0c454996183885f121e21d2931c677004e07d433b80270f7249860ab83a6a4bf0074133833c83c3071c34d878d03c2003c19d525d8f1a1e7a92dc0a704f6097292cc86110d3244443452478452071c92c81dd0cb619749235259801600340fd866504dd495e378826ea4ab1dc438c5253838e00340f05251838e0782927c867105948ae0e3922aa49b1fcc409524b8962011c34e84caa493071c34881da90cf243c433524783f6005413752458ba20e9a921d1f103454906060923f91f220ce4688832a47b17dc2d9523b906222a648588a8a4731e3419e5237814e0a2406041d9838e076291ac1c7008e1a740ee48f791ee21664858858a4671bec05a8270a46320b406048e59036239432c522f8dee09ba916c70911e7219c48788f2a4570f9c19b8339001e197c0f052298bea192a913c2b10e3148960e1805105a607aa911c8392443248c424521f8d1e1b5a074c61f0a4d039e073801501d148760e6818b031e0cf290dc79b1465486602786a303d5485e0e691f1004e047c0ce5215976e484e1dc8a7ca423094412586910dad483e0c6920d816a188a905c5cb0b9202b4904c0b10c45481e05786f104e5481618b81128dc31b8457352038c6617ec2c6864aa403035c8fc46e1953a1afc57b46df8dc2196c36f51ff8ef60c9a8fec6330b2e17d42f24d39841a080469c51fb8c6615bc289854aa3f306240da51e78c6a479a27dc4fb09de17928fbc6f70e6d309e6138c290bc947d637c826ea3ab1f343e58676837b47540de850f8326009a284c50f0b9a14228f9c1c70d3a0782523c0c7148d1bce37a86f30c45291e52080cb148d47c60c5818d004d47be2ff817ca3db2354364c91711791b1e36486530d8d47ae0c980b6916b245c46a47e98c6e17943f486228feb18dc2f287f50c45208641088b48b7f17142df87e0a3d318d426785130ada152a8f3c4cf0a9d1926319857f0c91479668f8d1706ee34728f1c7c90f220cf28f0cd3d1a9608446a8473b8dee09ca39cc73b0cca1ce28efc849124621028eec7b708e5476e3f091d990a2237449551d784d609bc0c786f902ff1bec311417582fe17440ba440387e602cc13844018806188420051d5829e06440de51d38d1a1b5a8e8c40f090d473e0ca81b6a39b0eb4217832b0701472e04b850aa39318ac2f486250c81471e0c481b6a38b47141dc83b11709471653c83ad14dd470e0a281aaa38318ac2b385f10c8946fe2f8863ca37b19c432e91bb808607826e8c11f067534de0df81d299d734dc01a802f19d534de6e8802b1a6d) (ReplayFast.packedGroup 6 0x12f2478c2b1255d239e376922691c7082c69c48e1803e497a46ec2132431228e0e1925a84bf070c12f41ad8c6206b20f3c1c103cd1916315864483d707040f541e9838207a2130c1c304c109760e1825c84c7070c13142658386099225cc4af097114e631685388b4f16542d345a38b2a168a321c62b0c851f8631787e0836318c40d841a98c6206a20d7c631035d1f8e31787e28fbf18bc3ef47e78c5e1f9a29fc62d0a7d14f6316853c8a6f18b429b453b8c5a14ea447c8a3111d21fe451887e91932374464481991ba2062004c90b0011209e48588269197244446548a79222229a42bc91110ad234648888f4907b241c41e45c7921a171a43dc90d10f5231648b88c490e7245c43948c79246231a443c923110d225644a88fe919f225447848b9912a22e2455c895115520de4688836905323444144659921e196240bc90f102d19664708658919b239c32c48cb91c61962307c8cd0c1d2326467860e918f232430748c59196183a2e3c8c50b8d206646385c68013206400453e98d4607b60e081ec8c7b18ac31e53e78d1a1e7a9f2c145035718c40d553e38be218fe315863ea7c3007419e45af8bee16ba9efc18927bb05240db47e58c5e1f929b6c63326d94ec62ff93b0a58f18e4963533b839a4cea962c59725894ab60e192aca543072c9505277839249da900c639240147e631c91f8a40f072c9035239839a48e29edc6b323ed47d60e591f4a3c707348f1473b83961cea265c4b109951e4e2cd87928807072c20141258b3a04920eec1c703b907f60e481fc84d7072c135464f8c66193a325c6330c9507ee0e481fa83f307240fc41f7839207da2dac5970b6916c62cb85b08a9718d42a546518c66194226cc4b309b109ce0e5827284db072c1364271839609c2137c1cb04dd153631a854c8a9318d42a4454f8c6a153a2a8c6350aa1200631b88008ff318dc3fc47fd8c6e1ff219ec1cd06790cee0e6833a866f073419b4339839a0ce26e8c1cd1ba106ee31c81ba836b18e40da51cf8c72473a0dbc639036d06e631c81b88ff718dc3fd47ff8c6e1ffa9aac7b126a94aae0e492aaa467072c91952478542491a324c5fb0c914f6601392f5028e05da2c5c6330bf6162c32553d78c66161c32753c18bf64f029eac0410a4d4f4e31292dea38f18e48e353d18256058a9e7c12703394f360d4860b0a714f2e00b813ca37f17c4315816726d246fa9e4c5130a51211e42388dea5e718dc23592f2a78f04ec0ce53c586be0d9c80d53c39112212a98ec63926394f06319857f0c954efe460891c81af034c06b8026a77b05249bf46418c5619029ddc631028206aa9dcd36702cd4b369668484a76f225c24448ad921a22b29dad36902bd22f69ce8166908b2114486889b090d214642888bd09054ece2dc9302a763052404981769243248c31789210fc14ebe3e1862f088e1eb43f052dba5b616ec2dc91da8323064428752bf8c7211ac95f45a58b2a16929d6d39f09194e463189390a75722bc41c481d8012234440e53a9887a2ca2982c631260948be0e5922ea74f05040b151c38c62114c8e152c18c6e4b029d2c2271a754e8e0ba8177029a0f22460c8dd118120fe451883e90774d9c41d53a180be0392457c923115d495e353873282d3072c92b415f82d216ec0af438388a20e0a9cfc163273b4d9c44d45af8b2e16ba961c59725854e6e46f88a1091924164838904a733225c24551e1a0aa089c8f0438383c60e0a8f3c57723cd4b4631892d0a72f10cc0a08487259e4baa9a3c63105da031c9a38488a72b4bb444c51db8c5e476a981c62f2605177e2f085df07454e0e2898622874318ac31387bf27050e7e1cf85e30741476e8ed81aaa72704dc0a685f902f14c2631c9308a583119c960539183564e3e967848aa71b150c073538b812647ba9c4d1f103390226044807d004d48f62cb923ca6930f8c4418889922e2222440c923110119360c48639029217f48e3864d09260682985c7b10f6a19da424c43910924d2297fc60d26152126424841325fd4d8e1a48f389143228c45048db91b6104c9b15387925222ce48388b2a70b01b40b353658c62114c9b253838fc24c54320538181f63e129bfc63908d2473a994c62f08aa4ca29bec35f02c14dee0c493208c7b17bc2b0863ca67b165c99e5379807a01f49bbd1f103414dd60368160a6e318e49b853658f7e4d948e153738bde158c31f537188b6473a998c897113e248c46e884911b64cc40d55305a60a050446f81ab10a7228c429536f9f2e3ecc1ae8f3aa6db161c325536b870222164868884a6d3235c9b3c90d10894d968ec930aa5a34b440d55363917a121a48ac917122a1f5a9b0c897113e248c46e884911b606ac3038640a60310ec9809310a59b4b34490535f8c6e118c3fd8621036d4d6e0a1844526b54c8e31581870c7e234c491814108924c8a9aec63708c6471a992d32510914d6e2f8862b030e4ce40d553598a861cda9abc7c70f8a19da9aac59b0f8a1e4a9a9c851117a12229a8c6370f9211a4400534f8f3647b22d9c5970b6516be25f85aea69b15cc2898526a6973e047ac82d51e954d260a292eaa68f227c96981aca68b1a2c38c53439f3212047bb53418b2e16ba99fc8dd11b54cf609b85b2a677047c19b5339a3be058a99bc14125d5028626985e4813f027c00580a0a66b)) (q (ReplayFast.packedGroup 6 0x1274a5e550d831e542e212819eaa133b541a48ecaaa0f04ac77052df8c524b7aa12c4cd28494ba697485a6aa0b03ac2bd80e0aa071f1c40054fda35644f41a8903ca98f09aca7b54b990b220c284ac3c529aa0efc84a8b8114de2e349adc5ed0c521e6ca1188bf12324c7a84ad4d5078a049c84a8ba5298e29ca84ac32b0f8252e43d083bf29aa4cec1e2812707564254a75841729fa2a145798187088a4d6c1f18bed1116201c9b38a8525e2179c0b154fd882e0eac314879b06da44cc43e848f118244e42d384450bda293284ad4b9078a5354231818926ba06e40a7813d008642541868429240f0ad490382bea12b049c1e283ab212a2984a7e8b44a12b0f14a5c846329de0efca6a933b024e0eac135909516e229a4a7ec5ed0f3653f2a80d4c106d942562218257212952e6a6a83c5077e52e2a7fc36d174d53f61b694c1284553dea7b94ff29fa420c14b8deaa9ff09dc146828b1be153f613f82811c0d53dea7b90031b920a147f654f7a9ee371c1488ff0a9f709dc147828b216153e613f828321e553de13d82791b9d53d608d8158a797002c9e554f3808653c634d9250a9df003400e813ca673050499c93baa7db13349f6542580da5092a76c6050c814c563f293150c7d53ae0a28143149953a635586a90bc9539e31285a6a9cb2a142f88bec942f0cac50b54c584fe0a2c84754c3a9765312490c9210c7d52eea5d834d29854f4e0a193d2a9c7050c0b154c59f6653147c954e1823e04f2a6fca6f29362e32a6ec7a11fc5536e7d484971f6953669df92c8a9af4cfc31f54d5884a534e0c781a0a9a31e346e851f5880a47d420054cf801a09baa66c06d1a5d532e45f89190fb1526e314879b29364b7ca64c1411589531e314949aa98b0d247a254c386c63cdaa5dcf8906a23ceaa5cc3ab26761e84a5d8a850f3652e2a5dc127297617b4314879b284622fc48c931f29362e02a60c8c110f952fe2c2864e86db105c1b654bda5e2123c2e881b6a6d72e949b58a84a97329cc20b94b8a9772e949b5cb8d17e64ebc223814306561eb49b58926a9732a345378447065644e42479132a96f0c1c434c86910ed52d66bf8cf901f63992a59c5670c8552c621c8145295f475c24352c5831e51da261c4c302764b12a56c81f0e1123ce38488f304c1248649088d2a937050c3cd949aa9571ab40fe54a9801a0262a53d2ed0fa95296178871f0ead528e0578026a9431164252549f8a86164a943c6f1250d5276a08853ca9370ec496f54998f86112c3f05497a386234aa4ac5710a99524e25a8622a9234cfc8e4548f896e149aa46d47b1655520622a9480a917189431f5489a64a4722a43c2f1018e040aa42c79b263d503e225940ea5674acc5945483889e520606381aea8ff1bec05a826ea8fb11240d6547b830e11343e192daa8f31b3c3698676a63f1f0498f5243801a490aa3bc7c9080950c606494310a7551d606481a8a853061ca14547383ba002c0fd51bf828246faa38c8ab10b9064e0c980dd036951be26c85e4a4eb051493a546d8f5a171c4935435a86a06a2a35d221035951a602f84d8a8cf1a348e994658cce1e7a447c3e3111e247aa31c5170a55518699f8640a8bf1e2c3cf52c38bf204dc961545d8f922002a2dc14d02f951662678548a8af020ca2ac14b02ed514e99f8642a8a31624294544f8b9e178c0bb544d8bc605e2a25c61f0a51512634c84ca81b303640135447a69a144ca22c4cb0d2a14a2a21c05d03f918b6266862ca88302440ba543f82924c7490092f48f270ccc3c9543d8f5a4fc2a1dc14923f150e67e38f51040e3cfaa1bc5e302f950d62e18538a86711140c393e4a7b3052c9ec54318c1606a2a17d313115e1f7e3df871d0fbe170429e542d80ae0932a15c46b036d50a622693baa84f16149145425828203240b088b1a6ce22c2275c4cd019222c445684eaa78b04ac9e294228dcb1b9440e54238c5204aca0c542182aa1edc23583a2a83f170c0b3541d8c3a14aaa0dc1f10f721ae2a0cc79b0b4d505e3db846b100149d60c39274a82b014c04c462d819218b2a09c7c90ff55046459884e8143016c050540f8e3e1f8a96ed2dd02bd503630487dea5ff18343f051c3a4424c4c97f91c2a817031c22a81af23b21f82a04c03d0131501e057922e91632134458862ca80b4abc3115403896e170c27454018dfe1d529ffc1430762059a9fec5170a4d232e36088cb11d54fee3498718a7f31454311522782ae489a9fbd2d3035d4fd698a86408b4b169436488d50c81242629e93870fc520864108908a7e7053c01353f18f7e1f829f7c5d123f14fb62e389270fcd1e9e28985488f431e9c32f87a0a4eb1f0c22291da861734dc93a830aa7d7182c29c53d18d0234da466c6f30e6d207640e88cca79b1edc3fd53c5a5ba0582930c1ef24c14dce2fb92c2a6c305049e85331a662059a8f9c04723e54cc69b388d70c894c8e91088d30c894b9e38f84510fc94b962908622a5671efc99452af8a2e009a004c00910614a9642d88330185497e01e80410b61496e02c85e4a44f0544013462d8c5a4f3290cc62725cd475e31593609a7318ac99841bd8c7206f2491c1cb23ad0e0e3d68382922f17c499149118c4a4b92421c6311085243e1449270921b0d949e2490b8c564dca0e9c68903a5241e0e592b291ff070495248f58d06) (ReplayFast.packedGroup 6 0x2372af9c65d03b957c69cd91c8abdf321c1408c36abdb322c14a8caeabd71ab40fc55e9830e4eea414c0751052216aac4c27b2b11579e31b8633101d5716ae28adcabcb11345be490f8d06243aaf1c6e704c12e7e31c95bb173e11542258ac8973f18dc31c8add08922e7aaf0c6b303f1576602e81f6ab7756ecaec55df88aa2e7aaeecb5d0192282aaedc6e30e11576631b86392bb22d6c2208ab2abb318dc31c8433086a2af2aebc03d0135575602b81faaba703bc05c407381de01340394a9195222a7c2278b0c952311542288a90a4eb1eb493a55d1888210ec21a8abeab9f216cae6c83301714b6e3df92daab97114c2238ac8ab9318dc31c8b57156a11345b155c7809e56aaae2c445173d570e32e8272ab8308c402b95bf8d6607eaadec6370c7211caaddc6370c7210fc21e843115a556e602781ecab6f03b407355b58c6a18dc39c55b38dd20982ad8c7492b5f1a84361405180a20b84ad555ad862a202aad5c6a503d556a63878676ab4f489492c92acab4b1a8c0f555a38c6a18dcacfc6f72b3d5686057873aa91717a4a45559f8d661cf2acec05301c5561e05482c5060b561c182559b8c6a18dc39f8738ab331acc93b55978bfa4bc2acac35706b640c2ac9d02322c60864873437f88961154552437d86fe17141be559182d653d205dc037097248ec05d558f805e34daac6c6f1054a4a8247bc6852b1623dc3845589814e56229acc6eb0d661d6c9ac558b806a34daac4c6e9058e0c24ac3c86904c1194e32986570e115616455882aab07029c16082609e17560c78583612021560e1a583491dd156062fe936ca64703242ae9323035955fe39187e2aafb17f40bc557b8bde2f5aabcc35b068a3ffaabbd57706b60d1480a5577a0420d3c89355759dc63d1c1ad8fa6aae701540b59564aae313fc3478041099555be08e80ad004d55b62f78644aad715f418b877ea81f1f0ca075569826e06727ecce0720060a6c8794fd39fb23e043a78fd2aa8704dc2d84d3d89b61b5a69ac2d1130534ce69a8219041a08946994d359a6a087c1038d3c9c7738ecab490f89a6b550c69a5569a01e0a5c70a4e3baad240cc1468e3aaad30a2c1488ddcaacf2e340f18b70aacb00f404e5563aac640a41408e32aac70a1413f8dd2aac342b46fb82971fe5557e6e282971e8d555eaaf95571be20a0c6e755578512555aaafce37205a0a04858555daaba0a1414b8ff6aabb37ec13f8dd6aab7006400d930aaab336b413f8da8aaaf0a6c7f8555581560f32aa9c32b166d554613d8e16a08743748748347068a0d0c88f8f0929e6403a7fdcffb208609f48064ddb9bb6410c14a900caa9f0d44798554da01e377414a9044aa970f6c7b7554986863d1aaa3d0bb21fa09ec72055458dee09b2aa1c2131fc955067cc83431e7954fe11c81d8a9935324562553d974e0cac5c7553b8d2e46eaa9cd5392a76405c1af8ee6aa770d741ad8f10aa7344a47858367202154de34b81daa8871acca2155358bea4bc2a99c53b0c0618fa06ec0df01ba009aa98c1c9038e093aa97c0430b6954b602180470b6154ae32e8736a92f525c3205529824e5432a93c6090a6d54963c695238d261e7aa90c3390f221e3c3fd551f8f3e1a642d8551d8d6a07f23c0c26f0dee1bc43c0551b9a36138c7bc42cb85963d52a8cc13b0349545e0c481a081af4dac06b551585ce095c84140d781ae143e9b581bb0372054c2875513a6161ffaa88c1890339543e0c6818b2a17022c03f8026aa131f043ea550785f63dfaa7fc583022d537e2f88640a937443407d8e50a913036c08948cf8d862176467885ca7a71f0c49052f9832a06e289cd48927c9425633687a2825b04b4a84834f06963cea096ced11f120d8479b40ab81560efc84a8b8d025a54345d28417065644e4216848f29b544e69b583371f1212747ca412d81560efc1e29095025a1e84a728b8d29362bcc43f8ba5084a44e42278b70a27344e422e8bf307431eb41d051399dae3ea41b28fba90ff105c97c4371a7860f8a055d0952a1a02aa1b6c79b122102aea4d86250bd242541e283bf07561e6c3d080ab0256508c46188bf10fe24641b693d317010db61d584170f820db479083710fb2126c2148f07051e2cba055c79b075629bc53980ab082e44e42478497231144e65398a6f065644e42218a68a9930cac568549b825a42541e283bf07562e3c54394c917da04aca4d54c997da17b409581890f36508c461887f2a1653faa5ed47109714ffe2c78116a273471c89c814f066d4fce0a79370a6d7053c8e3535f8312067a96fc28d05363c125b9c6c311df01d441488ee929b04ac96f494982865322464c15327e522363918e708f5f201c3d7488b97c21c845b947afa5e2173c2e8935e8f53118c3fd46e58656111420b912c825b537c84a94bd2a1a0f141df83ab025a2e945428af30dca19249788bd30bce1ea4519943300da21349b393fe8f5304b41d583c5212a54341df93d70dcb201c9b5412d878a425409694de8c6352740d8412d8f421e6c1d5950d297a541c05541298316067a055c59529d625344a48a73149a0cac0c384450c6218a43cd87c1082e0f8c445888d110e21ec44292d31192244c1b6836b06fa0e040d887d9025a04a43d487af0156014434286e4a9bf0efc5c683c514de04ac84a94bd0756537aa5ec189033e))) (q (q (ReplayFast.packedGroup 6 0x5b8e3db87f896c711245b156e182564ba2b6fc2772065483690689228daf1a2c36b485f91ba013c42f56dd890e4b4448ac8990c1a24523dac7b510015b6e30f81a296a710f421c8b52adb3135c35c538f85da4e3ab6bc73b016a063431156d5812a1432b69c6632da319d43cf56cf8cba1c4c13982b8ad9b01c40b354658cb65192b57d2272d5d3c2e785901b22420d3c78a488f911e4c7ab65c6610ce61e7ab12c6730cde12d4b1256c98cc619ac36b54e9a9d21b5ab04c669096619bc25a9608a03b074480e56c78cc619ac0e481c70dae0932b62c05301c15b0e1d3839f0f660cf29ffc09327fd5b0663e8c43069e32aab5fc0ab061a12b2b5ec0e71cc95aee3ad87f8ad73027c698460f8b8e183a41dc83b02055ade021927c8a07140c36f56b58cba197c3e756b3823e0cf23ddc7890f3e196c3dd406183ee07e403086b4ad6312547de40b5816a09cab57c4d3251d5ab69198622ad571bc413856a980fe07bc12556a7838e072c15a4ba98692408a5c8c1cd0662498a5bfcb7f089a11145c84b7f9752114c5bf51d384a6092c35691d2ad4b478c31156a3831e1f2420356a18de209cab4fc04302795a76404831509595a6e3e092e8ad33105c7d956978b9e17441d14a238cba19b43cf4539819214e23c5c78b0f9e1974a2f4a11944611342298a10a79b201c23093ccad2b3e8476e815d1a555a4e8a78361204505461cf83a702a20cf2b48c66703f559ae126966b04a55a3e0a09474aaef55dc78c8eed06863c3ab46c7b70ffd5a2e2e58622ad131e34b3756878d261a542da40d98d2e494206ac0d501b15a161338406ad07170c29f56818d3649f2b3fc6930f3959f685a908f05163ff2b3dc4d50aa1547ea8f85b2a85b50b4129567988520692af4c4492bd158ce2149632acef22d498f563788c258da386c70d0ced49162e79244a85b50b404c541388ba504a252c80508ba1292b3ad43f276159ce06d91f892431efc490567180ae026ab37c69b0f3d59b631b87c9241a101ab35c05703f959a63ca933d8bf24cf2b33c41504ae0f92b32d3a72cc74da4a6f56618c1a06b2b2fd25f02ed59760c784270341574621c843317052b1eae88ac715a5596e0c38413268d596624293950fa5595e9ca8488a71f031c21e938f035d59562079396aca7106c17b848caca31104968860d2605593e19e83a8ac9b04cc09d8026a2e3072c9c451378d9a1b449ab512f831a068285cd12f217244dc1ec9170a25f44bc85883d5212d44be1ed83d7225d54c625985990bc94f662cb94eea1ff198c33586d72a6142f62e893d8809308fc27b80489ff73fec85e828f04ee433a85ed11905064232842d085052a09ec85e5085a1fe0a24842564b8cba199436e4125828e0492a26c5cf28995926310819cac8f186c8f885e50cd613626cbcda31b2e0a3c6cd562d829a58b40be4ac788662b1a8c1d0c7227a0f648c1407b924a22241f1407980f2000403d499d933a266c97a495b829a02441e1817c92b325644ad8026a12b197484a56458f6e1ec419d45758bf615d432556438ba2192ab20c5cd0c95572e2bd864b0b9a17442a5861f03692b1e2178435158d23de14d88f6929b1e6c4a653c58bda4f1290cc79b24314d1e21e9346ab9310ecae54b9f973e5722ac1c27b2b05218e3468862a5cf1eb4973559586be5652a7cc27729f1520e0a2948287c31a641f053118f7e4c42ac8c0552b2154fe01f953ea85702bc135542382aa50aa0e9c5ed284506fe0df81d291eb00dc47a563f8f1e19b433387370f2220029b8c14926e158f62fa85b0ac770f040a6957caa4f1c74a9387e2ac734d4c0d65637900a12923fec7b50f624d5c99587fca51f165c94756358aaa133429b562980b213c426c5343832a06d28c0c4b10ce61984b14447da68611ec23e8f72a187430c8838279230158ce18982beac5b173c1d245058fb610a40d294d30a0958860758112933f1dd408b47db8cde1984b0f962f0e311416b1081270962550c210962d133e1414314879b0b4e22fc48c87db2c631bfcb0f562f896212d42c48526ac5b049c2589543138218a43e0850525d31e6c97453bfa77e169a282c5e90bd627344db858b0a09535ea6b891cac4325fc189842909624d34a8b9620a8ef10940c7845d28ed58762fa93408b1b12d433784b30cd215ecb0e4505896212cc33486610bf616342828507012a1b62b15c4b10ce619842fc96298f3e4d02b13c5870a4d58963e78622ac4717ac4e05621802619bc0108661003609cc07582b5021a024493e561f896212d4295519fa33e44143a291a0ac3b1cd42a4561b8b06149ab06d5391e360d0c77756098e6a1542ab1c23903b934ce2c7960c91c734ccb0488e31fd2085c6a05561aac65582b0cc44d2c2f1f84b0ac5c50355584e0e79557053255721fcc3f90c4558462ff84b109661b548e5560f8c6e166425996078f6e581aaa1c5f92a85583625884b3012617fc283560b9c0a389c13e8deeac1334cc6a89009040a4152b03c14d0bc9581676883511d95580e928830d24f90f862d684ca87bf0f8430683deac030becaff47d38fa618143ed55ff8e0a1d52afec6050c1a4c12511ca23088a286aafdc00b001a03aaafccb430e462d32a39c6ad04521a44a394aaf88922abaafbcbcb0e462ef2af9c26b04da0034af955f5839a072c20448dd8382) (ReplayFast.packedGroup 6 0x1ffe0649221115e4fac21687ff0e3650c2ae8c43d16b150462ae93eb11a65042addc6272e795556aaa83caa9cf0ee4b2a4ac7aba22b1a949c5e929cd1e4e3d98792973f56ec5cf48638ebe218a05ac6fb01690cfe1cb83f725260cfc1395231806e48c29bbd51926ed18b62ac862caeaf5d5c293580985f62cdac03c5c10fcd601628a86fcacef189cb3b946aa9031154a405619830e4c4c91087c32c315fd63cd8ba4acc303240638b6ca9034884b309480a82303242ae97f50c8a181c30185b7035a504429c41a98b7606a2b30c0c72cc1600e3038642835303240d4853ab0030334506571d8e5e5c72bffc439087a2d52b96d72d11bd5ff638a852aaff715749f557f98ac655b2bfbc12706d95fd62ae864327d6234abf9c7750ed214b2bf8c7150b0214a2b78c18f2de152c61d694b0ac7f58fc6e857ef8b3a04f2a53d2d1090e1834a538898a9db488498987e30fca1834b0a45bf8882225c44f91d726264cfca7685beafdb1efc20e97eb875a4c02bf4c2bb24fe0ad2be6c4212f995206989922108aa16fca404dcf852a373abf3c6270bd24ba2bf2c8d30c855f8ea4193250c855f86012801302795f7e0098676afbb1a448dd57dba6d205825c8c33317215f663df87d6afaf53bcbad537da6fa059a74bcd8d01f63a5abeac59d0b360ceabc5c41f2f15549e3f285c12a4d5f0606697c0afa74cfca3553f7a7ee55fabe7d3fd2c995e762f883b329614fde49580cd27ed59ee42093672442235cbe74383876a0e0a5ddc5132cf52ed6bce8bbb17695e762b0979cafa34cfc96997cfa9be181c9dd51db8be2050422987ad292e57f430391daaf9b1c143eb56658be25992a29d45312555f2e22a957ea7d722bc91080c9035e06b42e193eaaf9305040d757c78be251aab8ec6350a2615c4b8e87a6af8b049c91e5319a6321912be1c0ef1ae15f0621e81ae96fb11245be441188225f02a49c59929255f061728488a92b1cbca4a57bfa3e2188a5d8c55d17615ef63588736af7714ac29685130b255ee67fe904505123772b5dc76f2d755ede31392c8af6b1cbc40a57b38a26153245ac8b50fad5cce2199732ae7b1f04382973caf6316043bf54958a2652529c1c63527055ebe2ae80c9286b22bc910860d0c1250d25c1d4831705129618a84a4a663158c0369330af5b4dcc47d85aeaf5712e4bd4c8a711d55e9e0649430a803144c2b697a10a521c6ca005431a862170c29e57a58e2e0afc34e852aaf471124982547d830e51f2bd0c5130ada5162bcfc7b708c21ffaa99c84f244222cc4699532a8fb031ca3e56dbadb6149a5ddc56117755e762ad8bb0af37187c0ce5799a3b206c2bcbc13702e95e569aa932aa86f173ca1b5793824e16d23fec7fd0ff52eee2aa8bbaabeb063cafa578fa4065e3abc8c5f928ae16c42638026af0b5e147d3578f8b0e0684bc6c61f28890f8602283e080cb07bc032578b85f21222bc4c29b1efd5e1e69c8488af0b3e142408fb4af071a74265578187963e6299cd339274e181cb31577f912a2192bbed26b057d5deea30889eaef3010c0ec577787a23e62a23c573288d5dd66988f47040a3d5abb9c10d022e15e40755771828a10e40d7576f839a07241d4573388725ccaae8c4412ba15db610595c688f711ec23f8f74aed73f3c3f98fb6aed311f47d45767839a072c200576580865a02997c43d265d5d8e0938174aec3024408b53db8f6e119ca2e83a927b6102abafc6950d264d02baec80f1f4d1d5e2ab84cd019a1d5abadd3cb01d51d5e3908756835322dc42981a8ae87155c26680cd2e855d6636b868b2da15d5e34a8718aeab1edc233932b28b95d362229304ada3199438c548f83a2408a460c0912e99168e99f88c10c7e168c2a9948eac57550c99e962b01121314b6857538de2100aba8c42503415d3e0c7819cae9b0c7408b574b8c524ba29eac61f27aa47c2ba4c7150342187ca2857478c3e0682ba2c6710e315d0e22487210c615d06935852aae7f1bfcb058289052a4202b93c4212e4d5cf620c87d6adc318a4b7052a780be4a9a982c62726095cee3bb8814accb189cb3257398b12045aa22d4450a4d5cde2c4852cae6b48fc3845733887a2d3ab98c58902255cbe28985730a515cb64508488ae5716143255729883e0bdc244539da73a1232b93c7050fa55c9604a8116ae474d4c0d5572186963e52b8fc235075151569e59408811355a42fc81372a8606340c584c7004e0224a2a571d8ba6188a283c4bf0bee4a5c0408506ad5f12fc9b993fd2d5d5c6e314932cacaf104c3e096570fa95c662b796410f4d5c5e18180c92c715c562b7864aad5f130cb57964cae2710acb83c7150a5151ae313864094f74b04b838814904351ac44b47578eae208429e49e5900652fa4f1c9e30abe159453d49e393c6155c4f257118b0e48a2affc71b05f257fa991c18708664c8ab87c72f2e09579622995e4ae1b228420e848cae17109c7da5709902a3352b83c80f0ec65c163db846728b95c0e0a683c302f55c0623687faadff4e5424256fd87863e92b7dc31727fd51061e19440adf344ec792834f206d299e06380c914cd231628888c4adef206c41856f586061232b79c41d0fa55bc6213819eaddf0d947d2438987121792b76c7a11f495bae2fa85b2a52f12cc94b56e985f2106c24656e79072040ab72c24507a1)) (q (ReplayFast.packedGroup 6 0x3e0cc5198ab30c20d4c7b857bdab2e201cc568127033a063c0c48f772c521e847c198a32f7a626ac56d8ad2c5362042fe8137267a547ca3287890ade58a2c56cecf2b2e201c3d08f83314605bcc55cf73076e1e6c58f58a98c3618dcc518ecf02d605bc0cd847b0fe21792c53c0ad0312038ac52d8a51e693fb61448fecada3196cb6858a59eb20a046d758a38f362f0226cc4f300b21362b14c5fd2a864604a8f925f2c5219d48fe98a182964e22c4fc79b138162763cd8beeb1372d642198abaaf7b5ef421e843115a15ef656d844917392d465ab8ab5088a2d42b49c3db05a20dec5a755458bca1bccbde52af825e04d40b7809701065b1c95754fb8ef60c92a7cc6c903a540b62fe972aa0074b04c1395450ff113ee35484fb0dbd3c5678a94fb29f2420a78ad003205a09f47f8490d9e2a2434b49589986c64042c4bc34d1751406e80d834706ba404a80dd01b06a24482c4ac23b2491624e08f8dd108b20cf2b42c027032e5a12c48c4610f6e4b2c8f187fa8c6313342ac80c90c61623e2af9430b11b5ea4362588b831e0fd49064f61846e3d82818c2ad2a7d01868188060b1130fb419e58878d0a0a6cac5534382924d0abe9d7d312395e8e0c397a280f71f0c223832b00f64ebab33c7c12ccd6216bbd8488a8c316e4a30580b8c4e17062f8864111be2284c05453f8b8214fac10c4130862121a9fcd4ed112d4e869fc8676a58f17f40aa86330f6e11aca119821258e186c32585e50a824e82031c06303f54e1621b8483259e4e128e8c6270be25dec8e8488f8f82223ac41c7c10656105c44758818bfa192a97fc41d2a6516fe44b85bf1a724c4c2dc92feb0ff11949ef587d88de4f7ac3dc155238d02160a5808523dd4c061d99300a6330ee42f89319090d5da6a7793cb01c94f9622094ed276d1c461d6885127c911f6388867688f75da423e847b1f2d61e63f98738b0ef0b0416382c51e9a3e8cacc8e66addf5bbc76a8fb306be3e5ab77d6ef1da60d6477056ef86ae5bbac3ac68f09954ae61a783531e894a8e1ec8fa907aa0f6c7af503187264a8a7b0c2ad03b50f661ea83d91ec1405e05386e704c5398e38a852c85c31db495c42cb85c23e041658e7085c3398c16782e11e95398e73282cd1cc53c465d9855917710d961b2987530ee0d8c1a48f1086cb61e41b2903106a6404a1b2c34b06ca405ac3ccee71dd60d347775877b0ea3c341a88f20b0eb0d9c1b0834f226561ce0798daeaabb3e1473a80f11b89555eaab955d053a0a1c6e358718e86576a068c0a9255a034441b886e90cb2194438986f83d60014130556f9f6a3ef42488f84a3a30ecc8e854e38766538a9c2c0cd028a06ba283c5f32709020608b81130342069404680812add130e2c184c326e612fc9fe81330a0e5932b5cc0ed00da5ae2c36c4292a2d5a6e314969aaf1f161cbc781a1034a187c0228526af1f5c44bc7586b824e4a4ac34c8d32626503ac33c1272c756196769933b1f0d4b7609592dd03a54e66220948105da4e62c31c1372a19552e7de954b1f2961861c28336b0bf617c1ad834f2255617e78e83431e256176102821720b1287e771834f1f29285e50b8a1eb0b735b4271917cb0b3005c00e80e4b0af1d243a791b4b0ab024c18994feb05b49ac93e86910a153d06c168f4080f319fc27180792b0b561425c425d84ba49640f458538042007c00a9376b0a349fc15d81d8b09f3e647ae83db1f0d613648e933f2915612e0a4935cacbf597c88a87472219597e3a58749234504e62fc81392cbd61263c68338b08f061c0a284450361611628985712e0d47aea6a85970c7206249009517033a593421480d30a2e47acc138622b087013401580ef00e9610633d86a309ca1d34361583f8cfe607446e57dfa40e010c93f927d057619748a7c0af04e53f662ae93ea9b9f3f646e75129901252fa5d4cba9202e44cc1aa912897532ea48188343229d2ea61a08ba8af7f05d40be81350bae17740a597beac07071cbef9602b07b18e40c49492b07704d40d2453b915e4c4c29d53bb88821efc3f191d9277560e61dc894cb06f201ca9a583587824e4a96cd3df26be123c96c522fa45e00540fd5833807e077ac18c2192b15407e800901f041a3f9a7a0cf351e72088c7a04ee99dd20d4c811582f831206e27ecd82f1fb20a2c1468e369fb360bc70782971fb160be14c829b051e381a6e7d82f1b9e372414e8fd89b9f0a4c6e7582fa016375c148902cb05b60b410c82151f3d60b67be821d1ee551be35a946eb05712741e8582988f24712c13c6f904d96096798916b06b64122c11c5970b361e92ba8c1892ea150363db88008a7714f429d85c12819600e96087b704e61be43fc55cb81b6572a0d4c55d2862234cc0181a8a70f06bc0d685c30b8a182c306853f270e1f9ac10c1490375607e34694650db9604e1c69812b03b218445384b8b037003c00683ed054e09c4336833cb03300ac33d981789c612e2c0ac2a901b1604e11581f6b023016c02f85e502e20f2a0fec3370672005c33381fc9e373e9c7b9849f1f2d3c5678a8f1b06c63ba28e8c42f23a14e6e181939b2965603e97485b925c5603620e844130170ee424352a18de24a82bd3c807094d54ce1d6848297c34b0c5f05431915e4884bd345b7909e54cc45985b70a7906a632186450c0606a29f5c6270c85) (q (ReplayFast.packedGroup 6 0xfc43c8833cb02f3e0c1af8f72b023604414a82891eb160467b4827b1efd5ef66d78dbf04fa36b2b33c5ed2dc153b640692f0a6531104a7647df90a624b442788b301921f7a8ecd66723b24ca2a38d471037d5e46266860882cf16e40b35409a8120672a97c0472a5d5cce7bb849f1f515c0ea118621282d5b2646485e4ad8f0f043db83a6a76f1104b0c8413276d521ea408839290d05ee09b85f902f5242618c8091021920fe26685590a79182639189088a7f182429f448b907e228424581030756019c8f756bd85da122296cc1370bf24b62b52c56f0a4d599e06384550359591e01f8174ac530ba424152e98c5217ac97455d7ab2e01e44065531a63e244c48e9221267e4baca7cc5bb28d54f0e9e19666a8af061c982543fa9f223520b6c16d267942f685e817ca8270624a1f819ca7f35d1c2954a9fa7f211242258a9ea7f32a4c22a8b1289eb179427a817ca77f5914a0953b5839a07241cf53a38cfe605a9c4c1950f9211a420352258d4a1ba416a986e91ff49b443392250cae23fa75aceb71a0f341c2718eb48f6b07e4af087b4a58f1c7c9fc932ea54b461c85a82d520e147fe3c88622882310c42085145a76a190264ed2330de2224c1384c75824e5baa637c413083e2cda03ccc7518de565c40198810afe05b499e8079031e4ef4b2e819d15ce2bcc57b8aad024e17ac31493bf2e4d01e60b69881117e1074637958100f2565c40394fb23fe07fc64e4ca38686450264ec2751f66370c47882a3055a3f6c7b693891e8931d645f841d18de560403c9597100e17f4c408c750afe05b499e8ca31f6610ac64e81ff23fd328e20e8a21145e28cc21981870f8217ac314988325d22864093814d2289327613a8fb311e20a8c1568fdb1eda3d146e186e7310e029c42a886704c6596c1304c75917e1074637958100f2565c403988129f65bc421381370f423eca637d5810f2a4cf490d88bf00f20b8cacb8807100662042b78c6f1aaa32740c78c75081e5fd264ecc9d081a068264ec795267a486c17192a518eb5fd421981872c7203243cd8bde98df62042b7857f0bfa1e5499e989f2b02565c401989d00f2201c31b93bd03124f7c0a491f9258e06743f987f10fda53ec8ff933b026a4e8c0d088f1055a501463a805f18de179263ac795267a627c97a85170c4631be63a8c9d06a231ba63acca306a231c43a08c749947328c3a08c9ea80b006400f80e482db17f43d096cb026e05b433a951ea7475b24122824702fa5efc28b90bca713029c34280351a6e52e406052af8dce029c060924f04c14a96b2e8324a2e307340e5840aa28b47fc0bb824302f144062cd833c917f56049e088bea0af1114c4148bf8bfa565c403910100f2200cc40856f135e26cc5e38bb702da1e845e086290bd6415c09385a7117e2464b93931f167659745ce5057976e2f1c880905702ee05e412186df1632444e35f8fd4a0af0534ba7905682db17f40b651018f2a4cf4c515057970a2ef45158b9d0f82105c195905715b603242229847030e0dc282bcb85173a0cac5de818927be05248fc87f316c261643908337033a04dc3d098a32289401602b95d6898f05240da416daa8604dcb1484c7314205da03cd58102da01e4acb88071006177a3f4c1272e95177e5158bc705e22d820b6c0792b0205b42a0c2ef060628320b6c0792b2e200c0b5ca3705da2de203cc0792c521e8488080792c521e847c19597100605b403c8541255e04bc04b816f2d8e023c04191f102d617f48028c4d0c6e188c3f487ed23c6177a802c63709b25f54b5244d99ee60d1c7b8416d8bfa565c401854100f258a43d08097011e020c40398810c6e06740c68189031e444c9c4921722e219ac0e481c72d8e05b41e1856f09b2591c3f89057314662a455883672009415e86d908d20ae5a4c87d51138f4219cc90e989f1e0e436c1a290e7047a0d3c8065101b13e3e0a87fc3ad1431051e05880e480f31504acb8807100617f4c4086370afe43fc03c818927be05240da819d28461fc43f6817d026a04bca988c4d3022501203cd8810afe565c4018079028e519c99e4147828e1e847c14147b10215bcac09101243501e62a098810afe15bcac081ff02b6051c09a813700f2440655f96bc9aab1e6c57940798f42486c70991131aaa00ac03c91010a4a132c88c869d201a0a6c9529886828f565c4018541310215fc87f856f2b0217f40bb9457033a5c0c0a3818d031e629c19b8e65157e24e45108a192f220cac3d0921b21b52afe6d780ef1a352ac6b998f79157e10c45584f79885e10dc5594541af7a565c40385410bfa0f249d181370f423e0cc5598a28a83565c40385fd2f7a4e8c09a989b03b204bc0e38541305a4a5c051827524fe49ac0ef8f7d1b5e346c7bc8f7f005660642bdd23b01811506acb88070bfa5ef49d1813531361504897927d0cba0684c28818f04e51506acb88070bfa5ef49d18135313649f432d81370f4262040cd94230af63134b0385411f0551a627180ba8af75ef4c4085fd0af60434a3498acb13717f4c4d98ad989a581ac4dc5fd2b2e201cbde93a3026e1e84c4d819b28463e0cc4095810a83486c6d78d1b01de39942a080e6b137565c2fe97bd100e4e8c09b87a11f063dd41b18f34ac0f18dcb0358618d7e28babded8ad024e06740c5818f2b2e201cbde96290f42) (ReplayFast.packedGroup 6 0x18c427581030e922742208c9b31372008400d8411136e58bc9db961301c601e44a797fd2c46004c00d8079013212c449c89650ab201b40a080c90b0a341c27556139006008400d9612a76f19cc1e9866f0f9e60f4b47897f1272275c4b282f7276d584e97885d12c25104620889b6b1af032c4c64411939a26e42aa85ef13665a3c4bf864511be2284208898cb1ab09ec6e24e638b12398ac69c5f723016346b1e94f32c395d0e0c39742affb17d48c0568f896212d4bfe5539a6f62e4a1eccfa907b23e2a429c0c90f86157c4295023830e5a3a774d0232a720d1c1a88ee8ac3712c425a961ab1332ea4c689899203563465d483592035633e0cd8622a8a7514c9d7580786b63e1a429c853125a213c459871d089a601c29e58cd8f9e60f2c65c3ad2635632621a98c6909734e442584870b7651ac46988d5110e6322425c62708261f04219818725a24bac425888931934bb41f18347265951b60a1946d275d631e3e1871d0fc544e60c39138a2470cac2179122b09b18cc0c79492adc317b420e96e0b0671efc90c560d8c720654a495023aa7258341a2834f20455e0e1209832ac2703948fc5557ac26555abb4c45107412fa651c8af901922fa25d6cdcd1bde0a0c713486d88662eb2389c2ad24e51c36389870c84cb115c4368264807319f42718038a64f1b9cac14f4d8dd61c6432d8695269a1cda442c627309a521222fc46316f6117c5aa9769275e5da444289278c523d32442cb7108c62decbb4845f16aa1eb49d78927110a4c9c96c8a68a64f117c5aa842d264d5da622d8b58ad3b03c466e4e059c0a373413b8deeaaa75da40ce51f588525a727a6d2e129093c563cd9292910751ac2dc93f090475e0cb6784ca8707108478a41e383c62ca20fcd1f504de19b419d41e395fa0e0c1b9897d03f20ebc0f18f4d10460dcc1e6438395fa208c216846308b60e0c1d788828707296459c814307062d1e44289272879220e2318b4d085a2bf40f193af124e2214195837c90472bf459483af03c64dc459b955308860df44118883110a181c9768927275e2d1aa55c24b2956094ac62d3af124e221422387ad264d5246a48892ab1870ecc530538f82824e3ac5cc1413171630610190e0a7330ee49cc58bf8b2248a2993c14306564c9ac5ec3c128b562ee2fe880925e162e61dc938eb16b157cc5a5527a62622bc38e855f2a4d2d1e0a492d926e24d745a39485167162de9e08b3eb16b1104c59c71d0fbe03249c3549d899a1c74064949d28e94d861dc9360a6eb17cc9ba568d88d65a32458c0c90ab213340a088b10a0d54b6a9694f0a8df0eb49c25279a4f251ba0bfc17f0815416e8348fe706a2416ab73c6292dcd62c60a18382b15b11442238b26a6c73e1c9b18f96b14f199c3dc833d0745628622c84a6b1371ec419c53a380624e8ac46c7270df954063cd812b03a60ec4a8053ab80da1334065855902064eac29e583fa0c60864829581987724b72b73c5eb0b4d4d262c185289ec7186c0d04db9807a04f2411cb370f82554c20b934906f91ea60dd81b90bc618843d441f983f257640fb86690016143a36ec6670db92086411816489072084241483b819250c4b73481780da20ec28342d787ce0ce203bc8171ec60b5c03b82891b5a36e2bdec6a10d8623a493682d511b95a561af8f4485af205c16b8f63ad2a01da16bc2d700ee0a246de807705121bfc13a98952f790b5e7b18077051209f440b82d709c636a46d7903119b960462fc93409f831dec40a42d780ee0a2413e8daf1f823d8c03b9811051209d416b81d92062076c0058cdd0cb607ec7b38daa85af12dc14486ff04ea0b5c2968db709220c842c4832285af0b4416c82d71b563704acc8d7eb02301dc40b9695851236a27e0c0770512205c7e080311b525a54144823919b95a56144827d1b5d3f0640b807704fa0a247e08daf1b521a8c1148daa9f8307fc34198a69ecf138c018983e9ec71bfcc4144bb84ea076201cc039097536b613a91f280ef205c799827500ee47cc7b140778dfe205c7998fc12d2a3d9c11b8d19096e01dc7b69811311a36b27b3d695102e3ccc13a9819312a3d9ac0cc8171e6609d4bbc8fc11a32205c7998275246a3d8c7668dad3032229493681d9001e49cc0ed8f6d0cbe60441a98f5b06760dcc1c38f4903db013c351821303d96046c508eccad2b1bfcadc4fc18dfe3f04adcd8112f79561613a803f03b13f0640b8f3304ea54fa40bc283053636b203bc27524e653cca7881ff0052011c01f9585302262b4c4a8229046e62c47b48edd1f82626c7e896951ea6070c05384af0d46013c03b882524da205cadc811906e607847c858b185123b347b18f671eba3d24271981902ba013c455882b00ed56160ff82751b2a5ef46df8db919ba625411482370d0636f46d58db309c6013c0ae958500ed620ec418db51b5a0a1c6df58af848605bc1e858ad9a560a2468c5563807e558ac55d6b3243a0672c54d8a91e660a5c7af58a9850a0a0479d588d84ea46ec33c869704ea6254015804303b207fc114988d05123f447e0989b1ea61a8cc53d7ab0d8962367b48f671ec63d24c0c84e30d466232c50c35f1eb9626e7e884e31f81620ec418f69050a3ec2c41c29d05123d7ac37d86f1b5a09dc6d4586f851a09ec799585984f236b2363d7a90d8d60b626d809887e3))))) (q (q (q (ReplayFast.packedGroup 6 0x27aaf9c2cd2ed957962cb859d1b7305bc6dc47a38b36165c34687a2ab8f1e6c5a255958eba553e3758736a97b185c2cb9444a93b1d943f9880ca90b1724b454e3784f238da879c27504fa46ec6cc5083a1e6420c6f582871c0d420e14e8289210543ce707908b050a43ca9f4d73f2c1609ec85250e3ae7e438a7fbd3e9051a0a5413d8ff6a7d3328c6eb82771bf5328e13e828f1b8d31c6146829518e1233eac784e5119d23a61ae8ca2905f23a4475926d105e4fa400080c0a8a7107497d54258eca20429fbc69330454f8e32d865d0e694f6e2cb8622a787006c01080e0a76f2b9c0368a4ca70f2a34c5c8b7aa037050403693c49e430ee454445458c6a174c2a286229ddf11b4b718472921b243477795951dd60d747904ba9a70e406c5d453b5802e00740705387b12e6262777c90d2b2a0d541ac8eeea3bb4774236425f83ce496412f43fb8dd20b541fd50818dd20b5405383fbab8e496413043f987f60fe20fec39703f938167029081200209ec7f75081851a0a048405351b0de6292963c441258d4d3600984b126994d0e22f93de8b7f11042df40d185b603425a8cab116a14cc62f993309aa300ec6a84073805601ca99cc2a72be5245e2f98916a6671f1cc465325829a5b1a801c7b720053de621c8f78a6470a34c1844c3ac36130a82ac02120a912f634484bc9a8309f46a0528785524a1a16bc38505ad498e3c493e6a4875824009458d8b1a004a8f0c2ab2ea50b9e17682e71675168e2f485a2a2734ed493150e58dee5b5a870c7c927b501261248048a0cf17c499c5063833259b282ac01f2485414e3149484a03f17c49d350098c3e55a27f4c4412bc912f601d84bc9fcf061ca3e8fe588924f0a6adc3c109451f2e0c3862708265e1a3c9c7cb0f25354634494bd037d352e08f85a9008a04f26a0c2c50152578a1f7c3ef2972621a1f7c03501e602f2091c3ef024648e269fc28f052a36a2112c34f06a64122107d021052a3732104c209041e478411182211a81083e1048d3f20a6089483142098412083c105820d1ab5083e1048d4b04264382104c2090422083c6a84fd99fca3f6480f8209042240227f2cfe5307e085410e90549fcb3f9c7f282231fd13f66100820731813f4e31c86230bae06da6d2d54f1de1367e0e5800d004202bc2874d9d9b3e36941a38d9c9ed71a14ac74f559fa63d543a287491fa13d567bf87411ef93d261a798069ce30554b614d33854e53ca683cd071eaa0b1c7a44d07859a0b047b549d79fc23f3c3a18fdc93734dfc2f19350931b4dac19b8f8a92db11549fb49178ab2509245fc12726bd2236391843f0fc9214e09381a48fbf157cc5946698abe1f7a2dbc0771efd14ee29d97e488c74cfc7ec4411886e4cca17ec0cd0e4611542db9386804b4c949f54013804a004c4d4866f0cc258bcb0f965d0e3100960128013135261343e489d7127226e433780210cd2006c4c680e50e7a032c4464025927226e4c6b80210036039417e8965127200944a789cd1372157400989a90c4e4f8c46984110e3658343e4853b13ad104697c8e71131a11a439189d685fb26e400989a9139a24e40d482fd035b063c31b87c92925009649c8013135226e4258802512ca06b44e6855d2a862704a4588d328625fec2088999089e2632208c71b2e0a0bf64eb8723131906b649c802512ca006c01080e3131a26e4064866f0cd201e44eb873d1119009600989a90042006c072934280270bf44dc8013139a189c01281ad12ca4dec4cc962f1272118c2ae945313ad06b60128013139a26e40c381ad129e4c14224898c835b12c4aa1896d110a2702012c9b9002627344e882fd096212d40128965082214aa012c55b0c4e0f4c321947b11a6275c91094331332009448b894e80270bf423c83d3137219bc33985990c66004cc5d88bf310227444eb87cf2c4a161cc1e8181127225940648853089a06b2009c2fd1372004c010801b129e4f044db8d070f5e201c4b293d712720264071806d019233e2683c9b91a0e27449e089b70aae18cc1e9866f0ce6166433489d70e661f3cb12871d307a06044b281411f9652742c389389a0f44a417e4917922e26324b6c55d0aaa24e469989b688c7008400d880508c51ea638d979e88c7118c07287a8804b19cc01283c108c20cf496547f58782624229ed0e50582419a275d0ad210e0a2c7f9448b847e5ada208c66f0cc261b438c42fd936613ac4e689b90822634c4e091c911a64c4c17e89d70f8610d4abf898c85fb26cc27589cd1372104417e894f31a627048e488d324424cdc4b291d125e6266217ed8d31382273431285e90bfe14f44e896111a6625b449c82fd0aba18fc46f855d09164c8c4b2448b831205249ef81b5085a0314245453d939a12d42cc84b30ab6522c46993133192275cb0789990a7a25940c481490fea4f7a29ec42f227113ae9e084119366104427589d1137227344db855b2ada1f04209862711aa4bb4b1887d689d718cc1e9859909d614f40c496248a7b10444e884eb136626e44db89d712ca13342ab98c90e3a24a449588b325a614f4a1480c9129e560449c44eb936e10444d984eb109f12c425a96268c63411472d828121a113ae010801b09d660f407291f9305e17443f692f089d701e44dc97fd2c46253c4b28939266e213c41e8141030e10cc2ac806d0192) (ReplayFast.packedGroup 6 0x77260ec4b30a96004a60ccc19191e30741428c829833309464282911831309613d8279184937c68418df1202209ec71b50119be242c41488dfa9be30a4c14a827d1be115f633387b92c9d152e2be854aa0034354808828f224d3fde03b8fa085eb074417a90009ed301dc7b44d3f9fee34fc7a1828d1b7d3fde79a97891b5d32867fb8ca0a11b11245bd507f84f63c0478383471e053bf601f822d03b13be614a907e9def3bdc77c90a706a6424277bcef71dfa0d1484c4ef786be0d1c77b4f05868e37fe8468dff052a433a6d1c35f1c59366e6cd827b05123c126cdcd9b04fa368a929d1bb0cbe5aca8b9c26d04d6197492950e381b23fb2805d173303649427f6d3e921c53bc6a9693409bd709dc1468e00995f4c948074ca1a016328414d8fec994337241418dea9913029c94f988698e731cc6448c129917617cba68ef0991332241478ca1068632ba644cc8b06863222639d5ed26de3186639829518c14dbe1a1829b19410dc63e18187089a0dc4a145363a6c64dbc781834f21a94dbe1ad83431e014d8e80095791dc94c9684782811c294a8e88d829b1c29318e1a38c62a53b3774807827b1ff9083e1079000a5370a548104f1db04a3c741ae835f1de13c7678e8367204945ce32e865f27c209c2821d043215209ec7165027a93635da7c4c27b1b4d3d6e171954d051e0a3472d4f1f9dae0d147c54ed5879a128a589c6ad2baa2c4a738c461264900962b38024952f01b454b4b13829a47bc36f4b018c325032221c7c50f1220021a5c34b16022c4cb77800f25390f3622183cd0922534a580c34b3126534432f96b716010f362218491079a2c1e186834c953f54d4acb813c869b0d2c1a68b0111f62c1a1a6ca9f06970d2c1a68f891ce20d541ac8f372eca3e4a1a6c343068e0d041a28fb31e765d9476a434b9f2e3e1c9b1834b069a3b4cbb28fa49ce33e1c7c483571da12c4eb779681160d2c3648087549613100494d8406960f2c1c7cb8f3b06b63b52583cb071e720d847694b0786aa0d5c7654b01a6de2c041b183591e712c067d283551e89110eb2e8442951f187cba04443951e127c1868443055e49ac9fc4a9f8f6a5bbc91c800f2d011ed602196b30cbe49f21ecc3d925465e7c1eb8f5a88872a7c1e6830d160a2c44221844916161ed454e4aff8ace535a54fca8f093e0f3454f4a91a296409c548835d06b645cc47d8f1e953f3ea47cc83551e792a468a59027068644b2547c3cd0852129a3dad36b02aa06ec73898a724ed0f563cd8fe2879b2a4424a84a109360c4c18683cd07823ed41ea9371151e1f243da8f57160a0b4416e8f6f1cea0a849da8f47277e5ac21eac3d516122bfc5808447160d0f56a908f9507aa2c421e6c30d079a0c3454898ef1626126c2508495161a2a7c3db87fb0c420682586cb0d1646115454e4b13861a2c12586d2c107992c26584844b08862c32584cb0908a22c4ac77c30d26f60f32b58c3491f292a4625096b0951f2a445478afeb1db01b46915799901a193a3f3c7150b120aec05a85288a9315242a5871b018a5e643f35739863e5ce2c75c0d7278f06249e358e9829205da9eec45f27b9639e2b7864ea1171f24205500b9fee402c84582811c1d63962448897113e220e989933f1105448e1d69122b1c71d3c48758e1b0ca3ce41a88fa4b1bf0d0c1a39048ad5b09bca3f826d0332188a5bec3e90807100cb5643ef85360fba5a8cab116a22df4221844f15912df65be8ac0b187630c5974fef975a0a2414d8feeb1bb09b4831826eb1b36364c6e90db06864032c6ec35d068e3ffac6dce03068e384ac6cd0e720020d4486a58d7830e10cc69c8486ac530edcb1458d38f1a0b5aa0fc49d1f0913a62f988ad26ce507c27455db8e82576ac64c683006e12e2c59d8b31a4e630673680f51ef562cec5998b981f2040467c58b39a3603dc73258a59ef6349c07d8dbab13320043b287fab12f1a5c15795630a4a0abc925923504761432c48c681043e34dac46c6e905aa09821fdc0a7040a0a041fd485f8056217a37ac6f50a51613603b8dbf1ed20a047a1438f871e1792c1fc22f2b3160f634b82b3237560c613e80f5058a35044348308a9cb53942f485ed150d601e48696b317515f968ba90b505a241c2bcfd2a31f11544e8ba979f22694cae3e287c72656544abcfc3db21695e1e2218abaae9b40941a29018ad275a4c7ab47f58fea5e7a45ac8b50c7d454e2b38884a2631e6cb3b50d7a326454c24e91729acb061cba642cfa262435c16382cf1ac95db6347868d26811fd61e093250fea4b2c255811f2b8205d2ba9c00f01355cfe2fb951eadc72b442188abaadaf17d4a8f56c7948610c4520516f8bf2547a836c79b17193a8602181de9acb3a848a79092841b41b48758201041a082c813916f1aca00fcb0651018b3a4402b45c56f27915856b0a93f0a8c31e6c7d24aaf8f8610d4243930328c2227a1bfc37f155e2ce2b36c2ab120d2a3e5838453151d584616696108b4330fc66785a1198d58c630b8597249613dc29445998396166c2cc86f10d2e19dab17c7d119a9589e1268fd915f94a7e94f95e2ac4b1bac9fd56238a861d8cc3c56138cae560ab08c6a503d1225637495b30e921a8443888950e495736ae6886eab670b1cad9560f915620d4061560d847e077ab05c681040e1a8c361560989b6)) (q (ReplayFast.packedGroup 6 0x2fa432c6e7058252b4432590982de5592c83c22b2b31641601795cf2e81640e32d81fab2031ab41179276ab5f1d04ad755638d2e0abcab1457b806e15ec25c560f806e0a54b0798c8b1ff03f405d58fd84ea0362c7dcbc9056963e60b781a4b1ef030c91f9870a8d319eca3455d3814a574ac7ac79b25914d862f69360b1e700b49649395301963c62a191f6b1df1974b5b585b876e2c825f2d85b23092dde37c914e96d72ddc38f8b6a96ef2f943908b76952f01ac54b55ddb1de577406380cd144d63be4f88ad501962ad2458ca2b176e22c45de58dfa9ce2eaab27d4e7144146260c3964e97931bc405a889304e52b6695e8622959f1e6c8c4486d959e637c4368bc8959f2b6457c8435159d637e220844d17354a1605a9284b1a3493cad958c7a46614a2c53d8a72c395cce2269732b14f149491452b18cbe4ac2c4cc6f90f9d624e7b68f8304f6370ac0ec0771db9398e18b8e6327821c54992981d24960ae428a914eb12317d4b8a588b80ee3ec2c43c28d1e754f867d893e11e7561a613a8324b0bf5d7c93358118f7e599aa1ec20b1fd52dae38e8b6aa5370a3494d52e1a5c250f2a96c5f923e654b4c08584188a250f26ebcdd706a23862859cda91b8661341a883ed1b6140be8178e39050242cac12c3b117295bbe93e82bea9b7536c7cb55adab5a129a2d9c5f92dde16cac0ec3172e61606e21184590945604e158968aafc712f47cd57bd89423ed2a50c42329411ece3df87c1175d0e8e2fc814d22de16cc3d9878d0745437e24b849921bd43ae25090ea89070bb42414c1d8026036c60e9242af6335340778e92aeff1c54bd8472583d65dfc392579f84f636d2bc4c00d0f97145ca2245df88661f2a0b5c16b0bbd576e33d95daa83f126ca0f4c8985063222651c29519455dee250973a87df02941f7574d842661020cac7c903295d060179890ac4b1d64b12572d80ba604a991c6812645415600a90548e571cac393872f002619da9c6c10927195c1e015981c89eb17fc27a56b989b65ae22d1c6250b455c0e10997bcad3b109cc4552798c664f04b8a9278a96b52d455f80f52d395bbe3c6916ea9d35db4a7456df8e8a463ab58d1f331a159f6b3087299576032c5774483818e120a37ec2ed16f5154639482690df912ce25984b50aa123369c188ccac9f10ccb9153b986064ee2ad4c4f1013555e60ab81ef074953667b88f8306a23cd2a6bc3e72675531621f89eaa77f05041dc92d0a74321ec44d539f887e4efa379d2bd0de5118e231889ea3ab47549d04131a606121c2e285b9273d04960988124832717cc0c954b38f2a59da933d2670e31526e1dc8a4ca92b0bdc5305493887e110455d5471886a110456843e587ca0b1c3f15429887a0b94c4253e987d20fb41d153e1853636d2446c43f2d7914fe21f8723111a14fcabf53bf85da63925a7d497169d0e761d9839c961b157c38e952716191ad62b787a680c7179435a8062a7730bbc50753b18ade1ce241bc2bd0a5614a42bf924a819f20dc06753a7a9b2169a9cec72f23cd4dc6062949517454dbe38b95a88a830be41818a0682d715040b5532ba6560bb417b8b28a65728341728a06a5df0ecc9ce94e2a2971edc3e48467313144867c2847f1f790656234819508154186977946a908b199c422437ba24241841bd914aa6531f04974471188721c42422c66d0e6d064e1d9884529c5037e0c980df004d4c962c29706820701b42ac8102a57f226c2e293b8a4d34dfc2e8936c97e312f48ca4bdd88d605543db86370afe508cb8181bb0c36188493492bf0c8e179237ec5190df92dbe0a5817c8feb11843fa4b698e9e3f1a445c88b16de2f7438f8b689117222c5f84b6f8e461c745b7529f8cd619c439b4549830e1f0c22685488ffb4cac3fe51459f523ed424c8f74916b189c3e08417116944ae2b397e2a1f310d4873c413301542c62c4831721ce045c0b787150b120c5c73193b12161439e38a81490b12439c7314185830a52ca30ec61d0a4d439e18b938b216342c408b81132ae256843bf50b1a4960ae24e2c9c51386009a856c0fb1ee5429e21a980a8e171074c72447d8e1611f2047c08f049515462a88012a133027c6b1439d887617c4243839d26011eaec3491c0873b1814bbd418586065cb20c1c3b9091900b60a084410f7e60343cb87990772225c44c889b26064b44910932925da4d9c2dc87ab03060614be497d926fa4e9c371804d005a20721cdc39b073a49e2848c395072649e2834c455019a18222a2c44d318d051e02f85d30c4615140a344bda8e212f2814cfd9041200fc93f43658cc619d43cf81c7039a0d926aec2891ab935866b0821320d13c0e78190e706a64352810c3b9076e294a7f7c5f122892eb67f790a5175a0a04810454b81b659cc2f085130a95321600986352925320e88f9049042e35f2275c4eb190a09fc6414c85990a40a2474d0911b960a3c474509186860d1c6ed5089a11244ac80c835d229140561b390da9b97372c7ff829520291b7632f86dc9dc73f8c1b38ee2a113637c812835122d5420e72c83531c312dce02786a316e540462e685cf0d71307625a8c1ca00f4224706828521e138de13d8291215d323e647907305864142647c2c1059242ea642c4eb04f2401a641d0ad04ee43ba612d67d184a5b7c87c4c25a98a09e480741dda99e) (q (ReplayFast.packedGroup 6 0x1bf49148bc08dfb1efc20696668897112c55a402fa05a200c411802f0b162f6c37e87e114751bf6546806d0dfa346a411d02d005e1f8441a802f101226ec2c2882291f35b845e94823919e48a40c4858b0f7e00bc404840d12464c0441192290f4210ac47c930920d9248e91487bf124526ee4f385852452233c2c58189150a1e84411879b292a3e0a41ac02f284e1efc3f089f9123e20d4b708af2906b10343df84412dc24efcc0689bf137620d248fc40d149a2a1431498f50882244c48f9619114229ccb94842714c127e63df89e712475b8451948f99f9a3e0c0808d2e90531f04b334823884e5c4c38a80b10a5a067402288228fc3164408b453f8c524e9a1dec0fd1b0900be40188090ef600bcc40922917822f2c3df840d2cce29e2098c8f919c900be01787650ef61dc440188090c6662041de858b0312192c2e48131063a0c5cae580d3033a248cbbc83d10a7e40845d68afd16522cfcafc80711abd14fe5309021175904c62c59881026228ec5468bdb00da349cb8c88b882630ef40b3842d0312162cc40840d10521efc29f8311033a408409381308a7f059c414988113f2103406287bf085a0b8c242889711364c4c9b393110fc2171429f8507085611945c4453f912e4c4c4578a0d0a7e5c6451848298c96179c91481893102103454287bf105127e6215898b88ca60a2414c7e903390ef6c4080c505c610344c3831d2406192c2f383bd16f62a344148afa877b0314171840d2926262c3df8489112e226c910931326ce5f243f08a9d15ce17141de96cc9317524c2068a69149a262c810848493171efc44b93132f965cbc5404987ad16039a47ccd5d1a89153e63a815e82cf590c8e3402f8ef61dc43b28809005e0c741888167119e153caee8b3b0c9617243198e6f00ee5a74c6348cfa7de192a446d481112e22320b3c02f063a1dec17188033102059c2c5864b0ba247e446793b7270e15ae20694930912225c44c9221262652049768987131629a4b0a86070ad5233e2068a0d13ce24dc51d893313ea10fc0a084892e4620d644c860725da15ae01692c882cf1decc40802f063a1d9417188030a9e192c2e891f9081a349c67c81670e5220d20b3c40d0ad6059c5bd8a8d018e20a621e93532f91059e20694930912225ca40816714d115ae20689e71476059e1dc8166805f1dec404802f105215aa0b3c1410882122444d936702cd22e65ed8beb0ab228ea0b3c1672ca120a6c408828906b28c451d89f527ca14cc67c482987a2408468f454fac82153a2b5c77b1012200c3b2802f021e192c2e685d10a9e47e4aee856b1a191a8603b8d2a8ad757dc5b045698ad201ac0378a7c8ad328bc03889e6805f00bc3bd8809021e0c8216dd0cd1b2603f475c402f855a0a8c18b82750ef61ddc3b887650e7e18ec16d802f21923fe410f90c4805f15a405490cd005e40ec8d099051c9900be026856b1bb23954017821f09ca20a4ba0456b8056574c41a881f117215ac8d6903f0d0a1b9c38445699d7e3ae46c98e7f014e03f4c8242db8ef61ddc3b887650c7615a435092ad10d6216416d80f701de392c6e98e49043e3daa16dc2db14191a863bd87770ee21d94401873f0c761a8446788f91b02363c10f84e513f2280439189fa91f300ac05380b9106a207c45c856b1d7a39f434298708ad713942b548cf9b1a39ec75b80a732091a863bb87710e7e23e407e8d811b1e364410f867b0d42233a47cc77b1cd915a639f89fd11f2360c29985691b8e37e410f84e513f515a601595d3106a22e42b44d839fe64304ab98df691f33a347458e8911f2360a866c0f701de3932862d0cd1d1e37f486283ef1ff127f64fe8df701ee360a4fec0ef01fa3a224fdc9fb23ce27f26b3cd6722ed55ce0529904a97b18dc3fb96c8a2ff048419b5177a2fe35a42719176a95300fc93e50af802a52a2703d679034200f4b0544fb89fe010436d94bd2ae613ea635cc6b191a0a3461143a5874a353470380fd21dd40ae8158e35050242babd8d8a91b6939a67348d208db31ab436c522f8d6648ba137c27504dd1d863b098f0af535ea4bd85923897e487ac90c06d1a41647e26f8d508d8f138c36393a2b1e31a9cc784e699b6a03bc734558781ea561a932c74524c9496e02a925ab23b00fcb40591b800207aac8cc04f321d533e6908db501fa3eb20ecc1db03b21974a6755dba9a6576ac81d65d2bb744bc39d52a9ab624aa2920c00b320535ae92095da9acf35ac8bc84e51acd35ae26e84df1ad53bae7869013068a3baa786c34306b63c32c8bd021077629e2c8ad7790349644e05280ef28d11b0635186c0b21b517c9ed57b1af62381a1d2c3a5321909b613a826ca0ab4154b788272ad930fe487255b18c725b22392c8c923f113ce27985010bc90e9608080fb1c65030e91383a4817f1a943924003817e000c061527b81c656c493d59118baa18643fc590f805601d2c86cce7321703fc69357a9af52339c0788d02af5303d407d8d88ac17062c09e55f3ab2e192404f55b180b6038a912c86724494996af982cd24c912e6344803b09725ea4b0555ab859a56aa42ec85d2b6163de07680e0a52b0a0494a54b9a52a52e40df58d18dd61d7415289072d5a1f249f18718ab1f52e4ac754ada52a52e4ac55295806a4a52060c0a731a2030247cc67b2bb663dc47c80031066) (ReplayFast.packedGroup 6 0x246c48280e11bee39cc1e597050e36580407b80f319b920a65ce8829178128767278d7501f6442a505c40d0b86054c41a807914f24f0478d89f1143a28940a087c1158217d4b8a8a272e86282a78dd3c10b86054c41a807914f210ac78d981311622b6a739d8a30f4239ca78dd4b51e3617d4b8a80e69e37628c3d08d2f1b8603ec7c14325864a541a75cc8c9238d3ade3828b0c9d1b4ae47c983671e6d39ee30d92a69b6f3ddc6db80fb1a4519a633490229bef347c6d980ef1ccd363668f90ad1b652e1eb4e8bac89ef13dcae28b86889711342254d458b2e617a560ca332cce278241ac153106913de7f48ac082a700bc2498425093e12744038e7b02a613dca9c89ff97f22eacc628a8889ef00bc249849f093a201c0a984251f320bd65fc8bab089a2bda0a9c429084a3634bfe82f526f6471c0a984f7305e0624b69878b2a2259340588fd289ef5ac4b75812731c10bd621284291b1a13dcb5897111cf6103475b82f51bee28ea27bd6b1245217d42cb863309ee3a3412942f585ea37dc6a289ff203a281a17acaad05ea2a726a2cdf71a893ade5e68f989d1b5db4b0e879f14461e2ca3392b10806136c7f698b69b1b39ec7468d8d0b0e059a6c6ce7b0f4210942068d8d21ae2f343d9966715e62fcc2268ba4979b2f345264d8d9aaa1e6cbfa8d8d17e53a36214840d0f423e9490d879b1bee2a1273dc175026e1e842fe8425317a4f7ca308af3171a2fcc93a8ba49c9b628cb764df79e3623c468f4d8d889a3e626c2d40725f113de129824b09ee1ab490f4bd997b23e726aec9e705f629826a2c44d144123c617d88f097d32b9c03689f497b31d443a98fa12eb23e7a560d5c915812f36546844d14e52b8699792cf2f81245638282f92f165c8c3038914951724045264a3988622af2478c06d316d205eb88858711e24db22e1c479005e10342e18189102e2034aeb942330520f2c9b685872e22067493485e702ce233c08b87a1024e4cec215842d05c60c3c15684852bb2226482d86c9147218a4a0c4a39aace2c7a40bc5c30312205c23c802f101a575ca1198290796248c9e0819d15161e8451c9461150928e63d08a3914665b843e08a20947311e4215946114712a2e2e1818908f200bc40694232bae60a4491842b033a4cec7268013079618cc9148abf2c3a147c9ed87ed151629bc8918a729517170c23c802f101a575c0c494233052248c2158e4d00262afc2cf819d26764f041e5881714722a2a55fd229031206749e086332da60f8455f87170a42643255fc189033a04ec2fa85970c66518ca0e88c90e4a051c8e387f125512a2e9148189284618ccb0e851f27b61fb450c9123144128e6093827506063dcc68f82ad00d6638479c83e12fc5248e0c494230796109c3e489b926fe11a464291711fa64f044918153029e4be428b9443064a009c0ce804304961b7cb1345c388f200bcaeb8479005e170c40689e3a6da161cb88810f022e23c651c842b11e2604ca25928113c528e60c787c91caa278e0ce920b2eb52406539965b14d1180e5308a810abe180a274caf326e658f457384b700da1594274489d97424dcc5d2483dadd24e54b934539907a4dcc5a2853917bd20f651c8b3e8b8711e401788170b861ca42158a4d13ce0c0c2068a73030e10ccb1c9717157e604c540472993ce4f0423c880d084e395453089e3149a2a04301c5392dd260a4b82871b2c02623c48045c3805e205c20683b90b8635741dc93c10606123444c889b0d924d9c0e986030e5248a43d08d55299a2b82394c3b90606123444e883d278215bc5778ae70e52040a301c3b929ce05042838ba08b8711e4406840d084e39542e189f507720504503894d0c0628cc9589523314d170e1dc93c10c660c0c24688990d92074c5458af32452154c3e4818f15e62ab49ed85210b852a2e44d93670772050428398b7147314e45e7460387725ba42e188990aa61b2491481d31465170e23c87052dd23e8444e83cb120a57fcb8245398192157c44b88990a724884a1a92ed0b863634a3a45398192225c44c88af286a4bb43018538902f11e401795d71472205c23c802f101a2a2c2138b4a951711e40c4942307963c840c4942317262a2c1958baa951761947c38127309237dc7d24a39805e205c5a5842713f73514544481788f200bc13a842b102e27ec934880c93f7205c23c82750856063c01785872e22067472a89fa902f00bc40b8b93075a11e41e593c1146e2a245458d1e902f11e413a842b031e361401793091caa00bc23c8275085610349e088172e0a28dc790965311324bb45448a390dfe58943e998a7313928e6b29889b26ce225cb82871b147243841f686a1151701b45eb4a398ba204fc32585070aa62b94a188bcc902f11e451c8a8b15f25e645f48bd905ee0ee40a08553102d39560c78e4d8a2615bcb8a97192f321faca424df78f2a5bacc4e4d5f8882357a301c6032f99374e23c8d829b8f1c742af96009b1b181cbe64d8588f200bc6c1c7dd1019357ec798607277d3576510939713e93516c6f8af698eb09d42154a018ba61e9a4fdd7d7021d0e46a7780ea871f0e441c749bb864a3dca491c7c9031e49a423492f302ce60bc7e989b907961484a0383251fd920d6017880c8fc305048c4402f805e20243f08823a05a29e23f0c02f1012200c37ecbcb0b0a)))) (q (q (ReplayFast.packedGroup 6 0x19c206818902ce10b42e192f33052162c24344e982be041c017806730325c445f7415f8b8601e40af89e702be1ad44fa964f081a00bc033881702be109c2a08a0707726064246883d1466226c3ca93670a9d057e0af88170d6a170c03c81070e522a2a0afc8170d6a041c0a9802f00ce10341dc96f511364d9c0af8127025613a4a7381410a0e22742138e550a71205e0838a370b8601e40838a890b8601e408386b513f6041c0178067031e109c4918b4a8d6b170c03c802f0cd34f0400d45c382a6041c4064391adfe414a083d02d284e200c083802f17e6019cc0c8a8c86e3054c4064107820e054c6c14107820e0dc43ee8153081a1644c4092290cd211041c885c308e24714bc045c386e21644c409229081a041c0a987dd0cd2110435a802f24060e44215920500a6170c32546b5b13e253c42189c08b8711cc2e885cf2ede170c01e94e12aca5c7cb4b45c3833a543c8109776872310341b885913102054c914864b0b921efc0178633084e170c1c884270ee254fc18e902107a22e1a1c8c371020e1644c4092290c96173401786b5072119a648d8a4c8723063c089819d00a60e422b5c19d0c3e4f540089444820f0dc4017856b3102041ca1d456b8fba0dc40a9856b084e2034c5f8e628ad71f741b8802f02ce06240a9840d101a10ac2c898bf2612262c1f488cf079604140ce803d0cd22984c088b4486e31f740a9880d205a054c3ee880d102e15ac017840d06e2279ca13891e86e31efca38806706e11ad6b4587590d69205e017801b02a61f7440b456b8fba054c2b5880c86e30ee41b849238772594c2c5c89b26ce4f3c0af456b8b16509c3df8427081a27e42e182f7123e15ac48dd81115e5162e017801b0b16374a02ac05500b247f240bc58b101919a68718e0480370624334801b281119a60c49409215e002c00c80530e49157e98882e525990dc69d98487257e4c0a192d26915b50bd62af92d682a70c940a9842508521274249840d1012201c5fc8bab13c62a249bd981115ee0bd45f796b12a820dc22a2cb9330ce5d2a192c16d0f4220240a9989d09264f7c212880705ea3eea0a9c153085210944048807093a127c249802f0c6610343d98545151a599c5f997110bea5ac49e083248a8b4f7c57d816d0a8a560451d4545969a0bec5d78bf30f421e6c84690fa82a71514334815282cf60bc08381668cd3201c404858d2e22109424e849f092600bc206858726da044c2f380530cd22a145d289bd318a4f545c6819d2d2e00f4a7046698f7e5d2cc08812712964f540ce45c393fe29822a2d58102a7124c24f849d02a610a4212802f081a202440386332782170c2a286690bea5ac419246699012201c5428ba50cd263143798b8c8b8706248e38055281115162cf98111245054e2148425081a62042a993df0bfa5c540a9816d174a28cc5ef8b4515e60bec382844d1619054e2fe97150c52170c38281532fb228845688ba312260324a174153ae7a244c48d9313120a15140a989f48a8b503c2a28b6c8b871efcc5b892f30ce4ba2192d25f0b2e027c04c942d00aa53a20a9cdc715dd00be2e1832502a600bc2c3958111e25e64087881714174bcc8e2483b8c5e51b22e1d3c1064a054c2e1802f0c6610345e38a2b176e159441d84272bae20348e28a7925e61edc036882915b6349c2cb85f50ade2ef448b80c9024e33e40ce818d24f520ee19285c3005e2f1c51593c1176e15940a98b3b05f6282c72a95d7101a2ef48e28a7926125c140368adb0e3620ea505c42b064b127c478832493ff599c5a2492f955a23f659b9275165d23c62c38116906b17f4a2d432589260c94c3d802f02a6109424f8807085220d49e088f1146e2f5c17a98ec91e3124c0178153084a127c4038429106a4f044788a3b17b62d3403682fb1a3523c62068493084a201c214802f02a60eac24f8835064a61ec37988fd2452154c3d993c111e227d45178a31099a41a450648f182a600bc2498425093e201c2148835081a0eac192987b07761bcc47e96b1278223c45568be9125e2a72478c9ff00da23c4b998ba093ff348c68d844d301123f63d986692cce2fca334d81114662e945ef866915e50c9601781530926109424f8807085220d41d583252782609447e89e393fe2e4a47ec3ab081a23f41d883bb2d622e2450c8b2f161601b4497c2fb0e0a474cc538d5291fb0ec4c088b8c906b0eac19288350bea5c5447e987b1512279c5468a6115022f346ae8eb691fb2a244f38a8d14e629845378a811aba111c75b4835906a61ec49146f38c665c54b8c85c90b9e1744b4b83a70de623f2491c7a115122a145e68d5d0f3643ea41ac7a115122a345398a6f150a35743cd844721f50c969e086330bfa62049ef979702ea50dc0be9715033604d42eb8013064a48cc2908517217a49ec0e394b5194224ba192c6232d6a132c933852a82a70c94b88883500f2054c2e1892325e60f2c7264923864a20d403c8153005e278a3e9c1272a210c960a985c314560c942e18153106a01e497983cb005e248c2158e4d245217d48c081890c662afcb75961d1b1a4cec28f82a327b61fb4c278b9c864b054c2e1802f178e170c0a98a2b0b86054c5058427167600bc0c787050c661f4c2fa8d4506491f4e505818f033a170c0a98427167620d403c8705081a628ca7793cb0fa6) (ReplayFast.packedGroup 6 0x2bfe40b8afa94232bfc5084bdd9e6e0d1479c4bd9951a35945ca4bcfa2562d620a9c15313e92e1e14a90ee902f190446988172c32470c5c0481795a2205c5624b83965e525c5a64b73802e5d4a5a7cabb15f6262c5774b13862a58da586d47d16a92bfe32088d324422bfca408b8295ff2d3c5ad4ac78e464c5247cc8f922a127e61ae8eca8e1b3e9c1a38f948aa31c342a889f895830c045604191937613540c8446588ca5d9a3f2d4910fc9262e065898a95830bc45814abf8602507c48f4a8faa923e521bbcfa71f2a0ddc7ab4a8b9a0e4d2a513c74122112896bef810c93ff02d431149fb9a623e1407d8dc48f63173c3d8951e93f3075c33b49e384ce2c22131c6e7245a098a4ddc5972705262e2ae87230a7524be0ea94aa83f307e4584492396665e84598491faf7a3dd248dc9b91b0a4e22483c20b24c924060ff991689bf137cc7f40c184f6030244ac29511291f361aa8f0c82af19ecad7406582ae01922a8c7cd0aa123e624990de91d300bc40a48cf805e067a016c41d0059230e13a9042917b0b8c4744837805e20da45bc21316e505fe3e6817e91632c4caf547e7862e1f9a44ad0f3194517660ad96b8828f17640a3488383fe40a242fc21310bd213e1578a8e907b0b1c44a482986260c640f14823a81e2c92390c4410e41208603b8fb88b7f11042df4817a7ea4eba29ac5eb028a1eb42ca862f0a6a4fb2401c27526a25aac69f47ff893e4d423ecc2750e52241c3e5cf5b254655323d7c60f2fb11ea624f956e8e5332bc6f5929c8c1f244c441891c889710d422545c79c020a6c7fe4535828a16540c385eb099a171c307884d0a6a611a390c4890b7f225c2df92212626181c30296168dfb17a430146b5887a2c9a334c5e9081a170a0dec1cb294606f2301c62720c1170e31397d32a11162e23593de82cb05949b4863e8ad709d4995454f8f2a5f1227bc62715fe56ea274cf6f093e3d621b8c1871fca57a20dbc0771fb9059e43f8a7282a7288443f8a18820f1e6c54241038206520a02ac2071a8500be017959700a9040e967953280ab00bc9eb80552252040c4f3802f2a6a486c5198429084a10343148a371442281c0e987c102cd040e01780550c9e15bc2a99535085210948948649081a041c3d7810315122a1453e8a81149a29cc53086290f3603243e087050fb2244c91088af308e20fc3d48a6e82071ebc017953525e2173c214810302a5059e38294ca8207059c0a081b700da4f145ef8103168906de5e78bd30ffe22ec0e941678f4235545f48af31a5e04aca2a8ee082070bec08141538f5e54d45f78af717ce13a45eb410780aa44a401792f10ba254d4214842502a6041c01795350f4210347f18d552b8e0becab797f51fce11345bd4107881a06240db842d08be0bc4ab7405580aa28ac02a89e706e2041c02a81671442539c4fa416780aa00bc960856b02cd0dc601792f10bea193c0838bdd00aa059e3d0921b09ed041e02a840d0ad628ccc088a3a80ab041c53c8167020e0dc42a78055149a240421386028a9f00bc324864f25e206245ee856f0ba206dc8fc8a7d085a03145408303081a29a4390883f116e2284c14848486e3059c08383710a9e0154540454f949a62d4546437182ce041c017864f25e206242b785d1036e2a04206842d0606122421688972a4e2a320b3c107005e193c2c28a88820f0dc4083802f0c92059c03680550ad61e84c518d7d215e5674aee8ec882cf00bc0b34371805e4bc42fa8669020e0dc403687a1314635f21b8c02f020e059e3248bb6820f0dc42a78167081a01542c58aef020e2aea2c5c141077201b42f988bd2de915ae017953486e310340b3802f0c92153c1818371084e15ac5734371805e19240b3921506e20c0c39f842b25820f2c4dd456b8fc22e821b8c02f0c9254d41b88bda8a9f00bc97885d1031206d42fa864f0ade554a29ccec901e2447a27bc3cb305245aa081c0c90ab21ffc08144e98256245a1b8c7bf11f10c9656384f6820720e40814167805e193c2c292f10bea054ec4e94dc820f0bc439093aa80ab639c017c02f02a6041c02a807914f1026602c91fa80ab0dc4017810702a6208a017c09910060154901815b020e054c017806726da5c442c3884f0ba2179c2a08127007a066ca7094470f96059c0d38141176e2f04c5193cb2dce02742a788c3238a20820b3c0552e22041c0a9840d105201540a98107064a026602a810702a61034b88816680ab13a40ad810702a600bc40685390ad617d492f93c10132505402c805523f61edc8e288b08ad714e40a0810702a600bc03393c5178114e6017815b0cd2041c0a98ada89d3200c08381530df9059e5e598111781057e811922305e9041e0a981072bae13a40af8167101a00bc2b5920326da161c42797110a8217443d094ef007a066c9e59565242e511c2a783cb30522a1453e8a810f3614e20b3c153020e2034aeb802f02be13a4206818902ce11a40ce812724065c445398a85265229f22b5d5d71511153e870842b061e588229cc55722b913a60a98107101a14e4274815b02be480c017806726da161c42797110ba2179c2a08127007a066ca7094470a9e109c2b5814102c22104910933730322e922b5d81915e5153e0ad840d085643844a483cb30522f649d64541833a15ac30f800b288914e60ad815f005e)) (q (ReplayFast.packedGroup 6 0x108e0128b0709590c062f4913082cf00941e684ac82a761b40a981670846059c0a986272cba0c042f8881715f62f645d74301949a0c045394423946a2e3ca758bf70f7e1eb448f416782ce2e3c57a84230ae9059e0a9842302ce17c4a3588d32442213c50c88e31589213e0a9842302ce17c4a3588d726ce10a44a485f10762214c0b1416794de059c526445d876254a40b14453804a114a211c18f28ee108c22e884e923f2bd4a058b7491c72c345c0484fafaa1f24b7893832c7d210642786e48a0f35848b14153841a10a4012889d061a12b428381531016068438a968f2d4e47c49fc82bf010a492a283c4291c9d054ec2580250852227418684a3085a59740a98af517da54f45d381870c521e6c2834153b0960094214889d061a12b4402965d0f42054c42086271caa2b445e78baa913b0094214965d0699223e3cd8bec9083398c5c047df834244bcbf4861f04e61bc4bd296ee8eaf4a1413946e597524cec486460181062dba1cac39513d61144504444f943627dc2278a0e8aeb21fc5d345698be259da283c417111d129601294a084130824c8e8fd88847108c252421ba082459410d8d78894b009425244a9804a108cc504477805e5e9a229d5ad0945018e73880850bfe56fc5808062888b00bc25184ad100e11da175ca37141a28bc518986105d61d5a1e2c7c9032e101a1cac45314110086211845d0f920082106c42930750096c36802482cb28345a38a3a804b00940b284292e91059610683bf02c908360128315085259740b280ab078a0e54222820d07262bd2106c62715a208342f88afe888b0eac40284a9085a15d45684395872a059405583c5004a10a4b2e83ab0a0e0e4c5bf84448a0f0eac2838127033e0604180862714e617c450893048a0f141cb32820c8a0f5994539439582ca02acc1b8025100a0f1418a84292cba0eac09484a9085a0e54222d4db082e2e9a1cac57529b629ccb90966487272024a9a43018c4e51ec5ec420d8c4e2934a3d8a8c82cb009418a84290e2a5df49fc41078c4e17c40b24025b0da141c01283bf078210a4b2e83ab020e2c4454e8a530282105c4a68b1f306e381459141078a0e00941df83c1085259740838429225e0c4cb3c971124061b92083c3ab020e2eac57b85691f6a536c403844d17f1041e1e08107088a180420b953509420f047b183bf041a27d403583012782027c6a6420d957e54d42508497306e17d451d844d041a0e4c1ca92788c0348a42a9983714422b445d7806b290e2d62222c3ab088a105c9ad8abf146511165108dd31749041e5398a8913ce0c0420b8107306e54d45e6849721d5041e20b87a1150a041c2228ace8a0f00941df83c10756141c54e8b2114a6599409396788ad3105c5d54507804a0efc1e084292cba141c18996791ec61f7c30045078756141c420889d0ad228dc57b8d8317e915a61d58417123e0c0451a89f50be2189c42396770ad21e542d7489d95a2050444e484194e62a246ba89e68a0f210428388e317dd141e095935b0a0d238e5198bed15e601ac2b38627237d21065398a89150a279c8a98a868fbf5464c2981a12fd2185431087df077e570cb5b47df979258ca300c3c12cf24f2cbf0831308525a9c7b183bf0342381c040861523e2045c30086df008615cc84888e28dcb4f2cc84810d2a0a045a222c4a121ed0096214965d0756111475b80252cf25c44093933b0a0e1b945378ac52cca2e3a372c32b082e393424b86e52f0e44b2283ce73174d009675b8445085259741d5802514de2e0456289490a0e2e3cc1b8b95089a15d620b94da8a0f29bc50c83ab0be24cc4b328b89024e52cc91e40259d6e1114b2e80251e1a5974a7598370a0e15d4c628afa8aeb54d424b84292cba04a43724507875628845d58ad1175e114c8e187df10822e8c283857517413c36c1b854f94e6293493a8a8c804b1114a758eb72cba0eac0128f0d15ee2bd44fa8ad10be2189c2b3933127d62b9c46a88d725da4d9c0b1854f263d3c36b2e8445004a53ac75b83ab10fe22762cf8ba7144239cc0939331113900965398a4d1512279c543802528653ade22295548103160c0404e7394e65994568444588521114727c137034911161e284292cba111403c9597225e125c25081291c9e59e4c1d816f2fd2043413998ef240d393e3d08e4f1ce628645858b9320da0c0420b90f682534cec09483369c9f1e845108b1117022eacbfa8ad1175e0c0422990fa888b0f14214965d088a393c189967902de2892739c32b0f42105c3728d5522651116b2e8ba7171e54f457a8bed082e061c22286290f36223a727c7a10852393c72a8e63a0da5a6272ac87f15ee27d48a98af29c9f1e841e2965d14422c445d597f506023f8c2508f829c9b44d499d8f229c0b1134a6d4acf882e2b3a6bac4171ae937ae9b4946a811b023408681170af257ea4f1cdeb13c66174a1e4df7a1fa35c407d8e409bd7278c69d82011a85278e6ab985d201d06660cc801d13c5374e03592dc9b8f068cbf48043056932beb31901e9413282422a89ec968f62c42288b468043008400a800d003a32ba6c2c553022d360e313806b108d35d6180891e9abb067c09396649a47135c26a87369a0f4f0c9214063829a18dc3db80631ce133e619d8ba8995f5d9cb4248478be2050442394de97bf17c40a097db29bd) (q (ReplayFast.packedGroup 6 0x367c0fc4423805e5e3a186c2e3061a0c4a1f2c4f109fa1792108c2110d81051e0a380ad00be03821e6c13726bd0ed66bc820520f10e56b2f911d23621d4c8d44315862a4414887874322210c5618a874d0e8e445a18aca27220d0c4e8cf874b0ea246b2186c7490ea64692178d5ef18f90a661788299052e36fa178cda9053a3d0a167c9f91da50a2e28a8528841b63547b7416786a23ce20a9c38713c504be6d78db5051636a208ec35d1fc502863cd86fc813f47ccb9b408da3e63bc2042d8a92ab25ec2012cf471fba0a6c6e24021acba10a401287e7004101be2f8862717be211c1ab835f0c0500962149517023a59740108313004a128c21696792d4e12b4405863708c21fcc3f8808d00de02142cb9853026606840b3933b03024d34b26950b021a045c02d805f00ba154c2f292110bce16a433293f901421bfc04f88b515a1027e98288b514e502160108313004a128c256880b08c201bc31b87f12cba59e4097808480df0084b3c8313004a128c256880b08c2597499d81370a0a60ec04687f3085a049cb5387df034244bc9bc8909030247c485e8d85018a01742f392110cca028404f806e814354f45ba8ba7082e0b3a04fc6270c7e234c46a92210d9206c40a28f15171902360108313004a128c256880b0fe2118431b965d2cf261540468085279653bc04f408d80420c4c01284a3011a12b43f884610c6e5a9cb3c859730a60282042cf63279653d4042411d804a0084b3c83132d4e12b4403858d0342187c3108153023a5c4409e803d11e1054e2fe93792f7d0206b0d8080814304cc2fb929723024a3cb26959101420432097c0212cf24f2cbf083132d4e00940d08e07125e47c204fc0952ee50216bef8a25022613ccab2406b9e161f341ab83411dcd018e1ca844e804302140ad8063004a01ac010812f085247d49bd93c12cba054c18686e10dbe027c4fa8a971a51054e9e089f515762b4457d8af715ce0bc438f84170aca43d49d890ee810b018c035937b010a054c5264085885200840d2965d004a47d4035937b025e341c0428a4c825f118423b406380c60c3444e406380c601ac2148025004247d4c0d84a308c210b40a093c1034206940c08127025e06ac426936726ea1ecc5b28bdb23b22f5a097d3c1028228dc5068a21145e4d6cba18a33312228c2031c063061a04bc0358429004a00848fa937b278259740d08621279a054c04f8a73041a15bc37984990c9d083607384171cd1054e21480210342062cb2e93c1061a01ac012815280c704bc0358429004a00848fa937b3036128c2308d07225e4f040b396a7034a018c5348a7314fa2a2420b80c705e215948778e930ade039a097c12f061a0094010806b08524f04b2e81a10316279c0a9c20d029a565c41a967109325b0a097c429004201ac01291f526f6606c25184611a0e279cb1d8085a25e059cb5380638bfa180497a4021804201ac9bd806315e901be579888515a10086010862700d610a418a9845004a58dc031937b169e27d2010c06300d64dec57a8af713ea189c2b3806f149a470446c890500422bec4058abb05e21eaca52898b15a22bbc2529401061a1b82010c06b26f6018c57b89f515ea159c0378a4d23822354364802115a22bd44fa8af72382235c9b388ad0be2159c45a88852cee1bfc57987950b5e2b9c5f497bb28064df2010d37b03a60084579406fa6f62bd4214983515e6522c46a86c9306a4dec0d28d5530d5018e1da8063028202145ba965d174e1f040c3812f17ee25b48ec806f17c504be0428b75076a59745d3844900d610a40a98bf505e2105c8a2406fb08a2fd2031c3b5010a01ac2148a87306a2dd4063806317ee114c22a8459174e061c3df8bed0f421e6c20b9053159e244c24c888726260f9487b406380d610a401287b708c2054c73892cb034a356c2ba8bf5025e0c348f18063200a22c44008bd52b3201bc35f8d08876b021451a42eba87e537a0b3c1a1034a1f7c30d86150c42011402198fb27f1021604281671476189ca3d965d144102160b380850c4e10a4c2281a108a6060421692db28222faa0b3c06b08c210a401284a3061a534c1a64165899a156483440218b2e10a40a984610c6e00940c794770f920084b5196f12e0a06b4134813b119a196c5c84153804a2c4a042c80b00d612a4214842280d761b4042802502a647d40358b9314322b140b28b9527822e240368565290e2d520b2c429306e201c32496bf0bb22e22042c02502a647d40358b93085244bc4cc899714de08342fe816702ca04dc04286010f422e2458586df20da444a0b3d57d02960ed2035d86d00d5059697a83b480d7054c0b282eb0852069409381a1030259749e0806b100e059c9b298c515a1059e0a18afb175e2f6ca1991df26e901ae0ad802500d6059a1dac8cf06ca47c2175c15305d659742a7842902a6069409b87a108520684b2e8025088a0c3442042eb88520684310861f0c3659740129837100e11dc222864f25e215bc2e787f9297a20dc157959528ca1b920b2c153004a597417583b5088a05941e643b58852054c0d086210c3e4f0401291f5306e201c222864f25e2059cb5f95f30ade173c1da86df0ff25784aed88372b2a519490d850685d7054cb2e802523ea4f0422283cd13ce17f4b8a82eb13e915d60128ed480d707fc1da806b2131) (ReplayFast.packedGroup 6 0x2cda03ec0c90be22cbca3588d726ce050c06485f108b901be0fc80db00fa2d14064806f026e281c53085f1095251aa037c1f900fa2d14064862728f601bc99e952d0b661e54096840d25fa2cecc318b3680df07e4064862728f61efc0378179081a067c0c78b3680df1efc0fc80db00fa2d140648795247a01ba0bcc0c90c0617c453041618b7e11042434115943e3d1a037cb3f140e2984036806e81b7036c55680c9022a189ca3d8b36822b01f45a2811514c225f44bf8088822b0454a868b3b019216fcc064115824e03240bc81b903f2045420681e30be20504b3d91d702c2019c08682e309121ea459d41ab8b7e121a08ac07d168a04dc53081f9037225f40bc807d168a049c06485f10282419cafe97d12cf6058449580670fc61c6c2599377075603240a091db0be201f45a287dd07720eec59d8afd063204542a9864511a648840d5860705fa02342e6806517050bf6b548b2e83f3036c556417982f206e606d87dd03722a8421f837f29aa2cea0dcc455165105e603e8b45026604ec09b80c912fa06e40bc893f14aa035452e82fd0aaa130c52d417982f206e603e8b45027604cc06280db0192255455080d515521c8c2618aa7099a155430486050a7505e606485f1018a5f2491088d328d5036e03e8b45019205e490087bf03f217c4a3588d32626544406d9673263a471c009964d085a25c4abf897881b701f45a29511024e03240bc81f90be251ac46b9367031204fc0aa816102c6019c06d81b9085a0e844b989750772114c59d84910219036e0aa920101b6034c009964d076225ca0fcc189033a078e03e8b45026e29820bcc1f91676078c1a5839302f203244ed8a5514b2103c9cf4393869607e459d81e3019261fc4ed8a55087e0b9c385434b83c6062403e8b45069655a452b434b885207e60f1807d168a032496c937b13b6295cba887ad315a296452a9499065624ac4c6933f2ff2296c2fb84bf2f5a02347c68f951e6e124c24b84bd03fe0d2a0f1c18903c64dec1c9842503f10e4e0f1937b019217c41c98b272ed22caa1c9c1e326f6631459742eb940a0b9c59341e396760324503841d273e2ca20c9c953011227a20bcc07d168a4c2421583cc80fb01f459d9833019102062f486250c82235c9b3936080fb020403e8b3e8103020417583c1029a17fc0c98178812b4dec5564081a9aa02542288b2f00fa03242f486250b2a18ac3d681e30a5e004c040897b167a2cd49d7844712564f4c2308aab072659d452f408189e20c7c03e8977166202049ff840d302229620f1c07d019217a431281e30c7e234c98993af166a2cc418f858f0949078e03e80c90c4a1654315855309fa2cf459a8b41275e133c49281e3155620a4a4441e38f861eb40f144fd8aa601f418f84f1094b03245988b3329122a948ed93ff14b1114603e80c9165e1eb42528a0508a262b4491871b0fc911463d680c90bd218942ae8b2708a22b1a252c4f1165d11869698145030e06c4298881883c705140c388c50a91025606485e90c4a025459581e31406159c31f88d32626208a0f1c095165625d44b9807d165a078c551967526b6295a0f1c0c90c4a129204ac0c909e211845028095262e2a9204ac07d09e22cc441481e3012a53fa230c7ad019217a42b398ad08c101f6064862500fa18f4469931309fa032403e86250c7a234c989937b25662ab227ecb2f25ce2ca203ec07d05d7032431282eb14c11296a4680c880fb2d2c252850509b6167c4be807c894b12940648625140e242c254c8d329022ca2252c4a50952281ca1d80c527be10b49a184db0b3e1f74064854b183a1efc03e89790aaa5e42254c4db0b3e27a44a9895500fb1624b9c978900fa4bd42a044a5955a032431285e90ac618fc469931303124c849a19841165d0e4ea9c94d52a022cd20c9d7f701932d242528b3b03262d342548aad0a6e2984064963b2a1a23f2064cb49094a2cec29b8a6131762d2c2fe84a9155a0e4c5a2862903262d3428384fd316e049cae385a7117622bcb8a8b4301921c7441f4537969212a45568393168a13f480d98b689530e4c5a28b49094a2cec0c4864d26425d445308b2f2a022cda1c9cb49094a2cec0c98b4d02da29841c98aad03124c84ba88b2f318a2cda1c9c4fd1692129459d98b702da29840368393169648a42a9819309522d32283cb49316e17ac2f98b4502da298227ecb490846281a252cb49094a1efc27e8507140e16449149881168a5b84530450789fa2d2429b902d14c113f65a498b709fa11e45a495d714c22d2c0c984a52f32154c283856f1685141e22087bf0a0d14de25284fd27322ca2283c71d099a1f8c9dd89290c1622cc29b44fd883a13f45568b490846141a2a7c5e72e95141e5a498b709b6006c53098b7005e648450344fd883a12945a498b702da2d142f587bf005e2ab43f4935e894b064c5a6444f8bfa5cacaeb41939692129459d819300f229841dc807914c22ab4017965529a62cda0c9c079005e113c0c492f3316e067c0938b37165e31bc217819314c112965a49837100e1292279c7c3081e5faa278c927275d116e0c3905683f3116c9f981f8895b104c3f044a9a90e2ca2252c7a12b8e3f8a23bc6270826635a1f1c6070c0a0f8a230c62712411166bda880e88a748049bb444f805e1116234891a88535fb459d41f99612)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdd41bd863b102219c433596d30e6a4cf44c484950f3626f224ac1cb0392434c83e82d523711236216842f086210d423b93df12a111de1ed898088a3104c31385f107722abc0f189d507b61142230c37b038e07344b1845d88ee05e41a3835d1e6d11560e381cd08a73d1c7ca83511fc511462178431130110a64d583db132110560e581cd13a606544d0437b86f627221edc7b703920734235815507510e0e3e495f486f700bc33a81c70cc607343cf94c2844b08946d2406b838e07340358eea86ef072c0e396a708a50ade15b838300dd0dd6338837506ee1274331849f0042071c0e4837b0e321da4126888312d50dee1ba8377093e008403781cb038e32821bbc377004201bc0e581c70e510dde0098375004201bc33a8671038e008c008801f0cc60734248849b22720ddc1bd871917261c148a19169068641121bdc0130ce2008c2488011003e198c33a849b22720084037831b12d207444c0802100de072c0e384251322095c799437786ea126c0e481cd06ed0dd6010806f0396073422884210ce2071c331845506ea10a41ed951320260a0c92a90b886eb004c0e581cd080219d433881c70046004400f81c90cc610544c1845d09422a4489c899106ea0dea22ec1cb03925f9222ac1cb038e0084229d4f700dd1146010806f0cea072c0e381cd08a60e0c22884972a462ea2228c02108a201ba229c02100de1264228c421004201bc0e581c7039a40cc89a90b5184a0d0c13b849511f110560e581cd0802072489690931a6a41721edc429004201bc20a81cb039a10040e383db152212848ba4429804201bc20a81cb038e07348498ff106864274250951287c700bc9af43c18cb654aa1ddc897113e488499f94f9035d0ec600981cb29450e9ea9b82ba86970a5c7fa42eb884e01ba0e9d3af124a2224223802100de105419581d307be060412b93dc83a7105403d41ad804201bc1a5849f0049004e0d697fd139a189c8c085f7136e12c4aa1894f2d9616d409380131366074c4b28bdf00da4d3449c41d3835a46042e8866f0ce65d449ae98cc802706b425896cb0b6a049cbfe89cd0c4e46042fb89b70ba2550c4a78013077259947f7896500da59cc49c41ad85d6587c37f89cd035a12d4c4f89c11366168c48e96f2835b273401087db00420e9c03781ad101619bc33087190ce61e741dd83b0835b00841d3806f035a074a1ddc70513a1074e4e889c11272074c4d443b1b13e46da1d3c013096212d42b88526874314e472e439383120bf21bfc42d0ff61edc5a8434b804234fc037431991be0ee4b8642fd805e068215dcdf1057601ba175c013096212d4b5242bd88e220441928fbc83f33ffc80683531dc9074e2f484f683273d7cbcf8f7481930af4aab806e812b02545598b5b08822d5a04ac095087a577a04acad3087e2b2203ec433147101be04a807d0192064c59d806f029a0f04c1a8b450f42571c1b68fe31f4a049c249835b289a05d41d38efd1e8901be0c98b3b012a01bc0fc81d330962d320fcc07d03262cec2128b3683a70c64556419380fa074c5a280c906da049c23c819283a7025409b847900fa064eba7842a81b710e4a53409580fa025406d842a825310bc1958487112e227c443933f07c6190206dca61019217c4a3588d726ce036c0948b2f0632050c1d88aad0fa6058a094c095166d036e04a8b3726f603242f8946b11a648841758aac812b0254530807d081a109459d83b9019217c4a3588df11424cac246409580de025406d8b4d00fa03242f8946b11be2284206842516760ee4243842d11aa1b240c787c922e2074c5a28c8531d62ab206dc09500fa109459d840d00de0324531893f127a28fc979846914aa295c06b83ad086e4f1c0fc409580fa109406486271676103453094df11be22841dc93a9090d01f603e80db168a0254aa183cd096206a409481928353063c986412982522cec06d8b45012a4cf43ca807d019206a40bc8a048353036c5a2962b012904a606d8b45012a04dcc1a812905f905e6313953081b71e6c0648853122101f603e8189012a4c345a2879b019201f404a8189261a2d1445f891080fb05e406d807d2e0a1c6c96080c90c762ab41bf81a908b22d0a03ecb2f155a05e403e8a61031e03249868b452392234c910834a86ff01f4530818f0192618c5a2930f06d90d2ea418b2882f32ab40bc8b37063321fc59742fdaa5a04b20bcc095166e032417e856702f24faa17ec0db16960c6417e8b3a863320143fa42fd81da032499585de812b298403ec0db012a01f423397052d461bdc17e859731b90bf6064934f168905e6469922128fa2ca204ac09505fa2cda04ac1791676025403e42fd819217c4a3588d324420baeaf48b2882f32cdc0bc90e7019107e698d8b4483c7236ca35417982f210cc35a4179885a01f40bc843130f62a820bcc07d00de2ce49798aa480fb01f40bc8b2f03c62cec06485f128d6474446f82eb164e2284208417980fa2cec0ad80c902f225d44b981e3165607e45518453164a2d148e488df1142630cc1041f9a9ce2cea0f1c17901b601f459d80c9031e111455183b91ab906e60e081c506f905e603e8b3b019217c40bc94e3024e068c0c0818f031206e421c9304837301f459d80c923a22a920bccdeb019101f603e95171559036e0378b4c80fb01f459780c91aca) (ReplayFast.packedGroup 6 0x403c874834321b914ee29d8c6719620d4464c453b8a76318c63b453b86860d746524539996e31f41a18caa8a6f31f41ae8cd689ef40f41ae91aa896b403c874835d223d04767d3811d1e8d0bc6297802100de0bc43ff84b485e300849588425315614bc178806f307a59bc1b2d8931dee0d9427b4531805e223a297c4252cd912d621284b48a0f31f461b828d192d12d601084b505e21f6403744b585e24a1c010806f041b08347c244919892325413d8c3485e30084b6892b1093e1244178967f0a0e4a1ca9b8697307a08a4b0188e70dde109421d84f1073e12d47de96931f29141e01092b105e259fc24f90891e3a1094b5944fd80263ae2178c02125620bc4b4384fd0e3247cc37884e885e3127c01092b100de60f428382f10b561094b59908885e35d7c6a287190de20bc2283d83d23c213a624f82e3004201bc6e28f47050213a2282ce5720820a0486544fdaa4616d21b2c35f06a60d9227bd07f1b3913c68808ad8896b312431198cf243a3bda259cff9052e37f214cc29927c112c67d6829d1b7512a67f6849704fa0a24c6d44a586a63e92250c02122e5125624a8497068a225477a44979df237b224acd9b04fa0a241a28e02891b12547f644659fda12341a2846488bb117424b912706a6459a24bc45d06be0d148a04495891a0d1c88c8e5904f6433a246d0d91c3209ec84b44779e5e0d148a144659b363bea22ecf2d1e1e0d1c78c44559b9643641468e1888a34b7c6cb443fabda30821bdc37b05364464146837a887718540ce442bb19e3184609442998be31c46084427851a0a6c88c835121b10f6e1bd8dd706a20a3c701437b9cb20a3c7094375b1b222f4800929b1c560d446e640d9b07a591c06c4365aaa2435215bd04b052a377a0e6d0851be907268549169051238b20cac1b700dd01ae0099201263a593200fc375003e26ba011d2e12f6d007e035840d00460dec00f819503921efc0e6893b21f217c44ae8603084e1e5422a806e839b072c0e382b7088211420e4c37b003e0654035840d004619d433181c9056e109c037879f08a907263138967127610a42e041958392049c1bd836d07b5007e0e4812706f6189c035840d0396071c0e68365032a007c1d6842b084e01bc21d89510be261bc977443b8396071c21d9311124a24b497688a12fb2328c242442b86ca0724232806a803f07340e58365032a0724093806b081a0dec00f801908560f6cc3f85e90f3614fc4ce442b839a072c0ca806b081a008c1bd8427261201bc4a0899b0be21efc301879508a90d960d381c9024e01ac206837b06ca26943e097e707b610ac4a083b921f21254214899a8857189c0aa91c7085a17044a543db826e26f21b2c06b03920dd4215840d00460dec4d283ad06e610bc24a813706c907261ed81c913aa10fc4c441c987b60dec313806b081a071c0e685c1039216e423b85e908ba270a23bc7bf28a61234981445d87b619d48b789508393189c2068675038e07240e68641310a237c17188a1090e0eac1db8ee90f2a4f9c97d824d12dd0f6e22e837b00d6103433a842908ee1f0490c896307b6125c8b789bc892f12541dc894a892b121c0f188970b7616e42f88881239a250223bc45d12c6072c0e68195134910a63ee842d092a11dc4ae8429086e260a23bc42f086211dc4ab4495839607340c7908a88bb07340e3837b08ba5d3c4d2448d8f2a0eac7744465884e01bc01186750cc604dc3d284558396071cc2693510ee211521c1cf6f1e8e0a046e24365a87642c4c22940480d70d9433a81c70cc6073403581370f4a530a035c37b00d626944a5841d038e07342f894bb0b850ade0e381cd08ba2692035c37b00d65d9c21681cb038e107415b406babea1ef41c19767085a01ac4b3846513360eb40358967083a486424389c3113e0f3499f97c712a101ae20e849524320eac1dc806b138604dc4a8446185ca03341dd8488856f183c31397d931ca1bfc17182b688a3183c313840d084e5f64c728ca300dd06aeb2e806e804711444d2837506f6107431d802303561184408848d087a11044c7448d883a1054b85806e882b189c20a4461831e189c0e581cd0706422c213842d00de105648a82f90b7662120d5c37b0046063c20e8627039607344c2843d03560e0c845842708ce01bc5c983ad028a01dcb6e41ab930a10f41bd8375083a18ec40889d308c206aa011c37506f6114420e863b0ce2072c0e4866b039a008c4b08985032a1054408873508c210fc9528427261201bc2af8b9280470dd41bd81cb039a008c4ab8195131e5fb498489808047107431d867103960724335866305de008c4088735254a109c03787190e0a434483d82d52369008e0c7841d0c4e072c0118011003e073400c81950706422c213842d08ce01bcc4289590e0a17a42f883ad091a596224ac6270046004400f8019090e4c6c44c889f1a72271497697d10c1a1f54b348950891b24ecb34895e88c319d40e38663039a0eac1dc908919161e942d6954312951146230837b08a212541ed8497031212342098627172625040c28149126259cc4c9855b110a55a44ca44978c4e104c24687c1075a262424b894705de121444c889f25da4cfc82987d50c7a25143ca85af1285125e4e783ad0f82104c31382ef090a226497690530faa1e5499e89bc892b11841bd84511296)) (q (ReplayFast.packedGroup 6 0x48642a548bd90a61cf421c856b0de6225c9109771018a227c99f840d0e22183430385bf02065fec48588bd17a248645f048bda3d22d9a429c73d087215ac379889f267e103442981032f8e29a2429c73d081a5e744f3473d805e1cf4bf68bf68f0b1624460473d805e10e40a2840d122a2fd423c87df18ea063cb8e8be316ea0b94a37458f8b1e5c92376cdad0a551b1e63a87d284e3288c13846c38276165c31586b500be1b022a8c5970c4e0bac31c840d2f8e235497687d72d3a01da2a5d669146514163ca933d1aa90fae0a692cb07520f0c42943e588d21fb44ff43c78cf61a8c10986c282ff05fc4144315998230d41488c94862737fc88c82891c250c3618a830d0e9e0c4a18fc6910efd086e38e852c81af19fc27188b681a73c2486e8353223d02de0c49201003e18e42c4819d01ae154431580d30a2e02dc9ed83f52e25035e0c4819d003e16542c4854b0c7253bc10d8117007a035c09e866f0b3a0c7c29694512ae214543bf87850fe61cf432d86af07ca132a18fc189033a007c2ca85890436045c01e94ef08be63f40b493508437007c2ca8189033a53bc39f831f062e0c743fe88bd0dda05a43b68c7526120f1c1f5803d008a086a1f5c01f0b2a31d498483c7031206743fe94ef0c72035c09e86b507d6167408292830437141410d88bf0d8e33dc69d82811a9122fe85f8e47050240e2376c317063a1bb245ec317063a1dc4376d4510f9a06240ce87fd30990eee21e80c707765af20b6c7dd0dda2fd40b695d7150617d4a7646ed8dda2fba45dc59514651bb654498350dda4cf43ca87bf258655ec30146ed882e107421081ab173509d613a86ec874f09d41d348b384ea402a222c275088922c613a928a8b2309d42c845a784ea169a06cc27501b1227613a94c6813f09d404f408d84ea0232037d7f100dd2256903806e8027004c037488f9b8e01ba0ccc19900dd0086010806e910709d4b68485384ea48ba0ecc27503b12146c81806e909f09d4958484da0aa01ba423d77f00dd19d633a806e908309d4933416984ea05a20eec27503b920fe992806e907709d4bee483784ea494a41ac27522e520a613a96ac880709d4201482384ea2df240cc27531b9205e13a8c9c901709d49a2480784ea5892402c2752ead1ffe13a96aa85cf09d417347fd84ea5de23fac27524911fa613a92a08fcf09d4c4a47e584ea49ca3f0c27520051f7e13a93348fb709d4a7d47d984ea609a3e9d84500dd1f3613a947e8f7b09d4a7847b384ea4fea3d6d6f100dd1eaeb7d806e8f535b3c037478184ea48323a9c2752a751c9613a94728e4709d4a03471faad601ba38ec2752a6d1c6613a87808e2f09d4a79471584ea46ea387d20500dd1c2e13a92348c9b238403745f384ea48ca2f5c2752455078613a81e08b471c3c037454584ea46f2159c2b300dd0abe157806e83ab0754037453584ea4942158c2b100dd0ab6156806e85570aac03742a9855201ba153c2a700dd0a86150806e854b0a94037426984d201ba151c2a300dd076e13a81da864309d4190432384ea0c8a135c27504d50c5e18b806e86230c44037445f8e2a01ba138c27504e10afe15f806e85730ae403744198e2e01ba0ebc1d700dd0ad615a806e86e309d438c430f861e01ba133c26700dd05b65fa8423146e2fd40b6837115ee19345444371a7822f5c9e0806d06e215bc2f9815b08460084037802f15ee2fe45f397512a72006c2668bab0832300441d4371804201bc017864f0c96174457b9751238e47e45d5845f093250ac20c951482db0dc45fa816d0c9617ec5eb870b175614d4a868be7024e245a29ac0210b450dc65fa816d31022a220b6cbf5004201bc5fc837117565434093816d151215fc5eb89170ade2f9a0b6c7bf02da2fbc21092e90a890dc61b88a890a6a15162bf8bd68a6b05b45f7802100de10643df85eb0a8a18a42fe844d0f7e14d4b8a8be68e1700840378fe716f10dc6010806f06e22de2382c81525811bce20d95328ddb5cbc2b985130de61bb4bab46f3ae5e15cc9c18f4d1401040e21b81028ddf10cc42892ea8dcb145c01346e18c521e6c22087bf301d1b6eaeb881485930b247b346c99b5e0a4c6df466ba9ae6124167419580420652213d26d24490e9e0ec83a687b7109c1ed4551803e19aa009c0130aa10646009819081bb004c06e41bd802606f2061c01301851b0600995b08d6b004c39246778026475233ac01326dd037e00980de8ce7004cbca447d802611f2338c0130ff9035600980d48cdf004c464466b802647aa331c0132d5d198600997548c7b004c5c84631802644da315c0132c99183e009922681af004c06b450f8026143a304c01328f1181600992f48bbb004c98545d980264d5a2e3c01323e116ee0098676804f004c01345ad8026007c3d085ad2f9d16ce31897b90506171a2d3c1a52a7647cc9fc45a3ae324f8c945968a8b2b004ca094089802602222c8c6632e89163601099148aeb0084a9f43c580260f1210dc21b0aea087410f8d628aeb4e94812437b86f6376a2b3c02f10210ebe1d78b848abf136c36d4197802617742eb805b032e4824013455d88962d8c56e435b976a2ecc5dc855717850b3e167855d06b65a522aecfa506ce3ce22a4c5491e922f722a4ced11da60d0c76542cf859e3b822a0d021163114de29b8cb68a7f) (q (ReplayFast.packedGroup 6 0x1e840a982170432467486990491cba06fc053803b1aa2215442d84db10ce20ccad980bd237203b4a4f83a084336274c5182ef0f362dc210bd00f1c2a423ca5c910282a71e840ff83d10792085c807911f06ce0d4478490dd02de054a10bc7a1042e627417f98a2842f07fc8248c830432140c8d942018a4a0acc158859f098a172c64b8c7d09124d0410b820103fe519460595d5190113162cb80210a4a0acc15884c503fe0f442fc85b100c205bc4f144c58a4a0084262954307a113162928419056613142da925d0229131609985970b3e0084290852508320aac15982b1003e0bac09b98cf0796517c9a085cd0b9e174426285d903e215f43fb86b9049213dc25e8ffd1bba411c7f590811a75131620c945f05d6168c15984c50f9d13de6759103217e466c0608e46898b1e44229448998fa12f46644487814e4a54418882d10b2219c69b865504c112166558c7d06a2335a241c567090640f48af88fb068644f2241c4f722bd11863128cae87d70fac522441585e610540168b15110a2c3a20aca99110a2a4a1f5cac926b62b5a1d4ca9915264d6c51e435b8f6e0ea2112c22520320d6c8a443d5864a11c41ddd193206e0d4489d4391a32640dc1b38f2487033b8c7a3436d9e7e3e3c1a88fcc86b70d9c78942f99ef636ec0788e6c85e700bc54d802d162d0a6e017835b005a0a6c5fa8ae50aaa2bb214dc02f05e60a6c2ab8ae285e715842ad8ade853700bc575802d177109d66228c3b069e31420e8c02f13e600b45144185988e30f41a78c5282c30b447b34103a14645841448e2481b30eb456240cd988e313c1468c0e813f0d7cc0e402d813e00b40c38433081a1f04313884a813f00b401780cd013e00bc0168433003e103406c808917da0e44017801f02062e3c06c8089013e2dd41748b2103061e84b7e40d9813e00bc01681870866103451a848316e90336a738a86813f00bc1db8b2107722a1c0818b8f16ea00b40c3801f081a4d1c51a808912b651045f685e7024e0206206969a805b00bc06c80cd30b600b406c809f030603340c782eb02c200bc2068b2103a202045fb846702c62dd4194843d2c524e841b54081813e0bac06c802f019a2c84179802d0306103422087bf010212120c1c795267a14c20b1d7050f6e0fac84540cd82c2027c01683c302c611e401792c12e0a116438d82eb01b210345ba8be3087a0b940664163813e03640b0802d08f200bc206880f27261e84298816317ee2fb422086e123260d141f3914882c71e84298916a81b3058404f802d05d6058c17282f301b20f0c58240d9805a027c0b0816305c603643db802f08f2203c175975d22420fa410640d985d605349f4935101b256e20b1c40d0e42060c04f82eb02c200b423c802f030a058c40784672e0a1edc8a587590b6e0fb41f54163805a027c0b0840d0e42063c0b1418588f21b6c9608bf88307027c0c782eb02c200b423c840d0e7e0be439086db02c74b04ab487a107aa2fca066c0cd091258e444b860b244222bcb4197c082c3027c016818f2ad2040c0178b8f171a4f3c1b6409f830a00b423c801f18ea027c0448161174a5fd43d0836d1fc6049c36d9441062e2d6458882e91f0505860818b80813f28840c2840d07762d62040c8971132488498992ed260e5852016c381005a027c0b08275087a02045b84161950a020604f82eb081a17a43129429306602042308a6a813f14c40178a8716ea2fb421e8842805b0e04017809f005a10f45ba402d8702060c0b0809f005a00bc04f8a86805b007c017840d02820ee49df84870c0e183444c889b25da4d9cb6e87d51396271c3ca802d0f260a6c5fb86610bce1314bc9816285371bfc175808d2166613414d83e91e79060e04f8103005e2e3a0b0c09f020600bc2068bf502c229b40a082eb16a624520b0c02f013e2a1c175802f013e2fd423c840d02822054960891508822fda04fc183013e10341dc8275087a05845bd4183813e5f1c46988af077259940938275087a10b42cb86370f92060cbff97052e1e1c6c3938b6d05d6063c9ed88290a22102cb1a83332e7e2d920c1c09f081a5f1c46f88a10306040c20a8b9305f20baa20ac479005e1c1204fc479005e10341758461151a203c22085bf0ad65ca420a98e50dfe279c54482e3013e1f2a230c47905d6040c537802f081a5c14960845914d22a0421e84608ad7189c22087ae870300bc5d38a732ba209d620685f102820ee4a574103881a040c1758275070215ac321d79d14e515ae1c0840d04ea040c17583ad08724c6c5d28439028a4b44303933d0f2a036a1c0c3ad109109d643f810305d606160178ba6820711e463a83ad028a10e420692d10c0e103439e83ad0872121c44f933f0c86154c39e8439075a1034243889724425dc40628145296216e4440838125a206040c2810308f25cc4087819d063a5614c5795411f4e0fa43b8984c830b040c20683ad030a15ac5bc818f05ca4e1413a8be68ad710340a2843912290616206873d075a051421c818516f22eac17286ee830b0be4bce918925a24c6c53981812ad22e92081c40d0e7a10e42b586f30e22225c44f860724424cfcbb888bd10a60614081890b16f20314b30939d16c9214e429873d0ad610343888181075a10e498d9569146522f6429873d081a15ac388860d0c0e05141d688bd01b6) (ReplayFast.packedGroup 6 0x202441082d11ece3912404cdad00411ffe0c88021093e1f3cc4547e58f9e06447b480208fb308ec0108f690042622c01082871fa1064624f87d8828f06440a347d98f6663f4010458d893e16323e7c49f0f9e0082376c7cd0dc21bb2337d1cf1b3e19ba3e7c1a129a6063413547bd895639ba3d9c04303491ebe0d281a1007a171a1a5d02b06960a1413f8dd48f27171c0d047278f9a0fe4393473d84f23832393c7cd0fb2224c13546d791061b5a390c6210e23021440b829886970d2c6fc47078ea60692382c70505226162382cf59050a36ba377c4bb03b6003c94c46e182d20034c0a42818fea1c743be41538502054a35ac2812959058e23381628cc761442ac4661893252721dec0f70779035e01880d68b1f0c742c743ff8f220ffa30fc8b3054d16c665082b88b0b1ecc0354559a9ee0ad22a7c27d10c9110622094c4898f00bca6142bf9b9e0afa255d67d146260044fa428385060ad2249c41d1abd0f8eb2d8b6485ef007c0c484c729de1ad20b2c16505ee44a42118a2a85ef108c0b284ab0b0a124c20f87bf05ee0f8c914972b024e153c51942f789260594255841f126e24cc17b8d5f13e9124e4f2816514750bde2c298810846279c0b2c39302c90a0e3b880c882cb0594a5f858527921d64b8c41658b0a62042d894bf101203b407389e5005e59f40b284ab0926198436a82e70506107c5e58bbd14f22b6c30f8b6085071cfc7438eab1d261d943b88eaf1d5a1c1c1418e79047208a42ac97031d010b9e17b82e716c11566681828719fd05960b2841d09b659f407680e71d5222e42ac8b6d111a2bba0b2cbcb177a2b6c5b087bf02c919865db8b6517b62b9c20f888c8c3f1efc0a0896c8c17291c5338a408b97117c29645b1ae5617ec21185f52252161401784ab0642534cbc4821b113912ae0179747107d086e385821a87ff0ffcc4c44938f9a161429481692e5617ec2fa97888763370c17fcfcd01fe3e0a17cc05307610ace17c82b31afe03fc73242b381f261ca14bc2ff056504be14b812f0522621a14bc12f1eea0a5c79a448f8d9a506a232c7ff05510fce72582931c150c7e29a98fd063d06ee688827b19b503a61f98063075636b438b96890f4216c424781bb08ca182c24783ab092612ac0ce876f01d116c66d687170f4216c42e5869b28be288cb44982300c60eacb4b882309261256ba78c748927124c10643f387e602363de800d0119123eaa191c487e71bfc03187170d365a2424a43bf9c3a0d146d342c9852a30a460b8c2d059230c215bcbfb17fa188a138cdc51fba0a547c241bb8f7a00342128270811b288c137406380c61c5c0ce40638f7a00fc006800b1b5a1f9430f862102460adc8f0966f0f12213c29396bb0ede16242b8866107e612ac1df80ab011a03942e894b50376018caa343f3891e230a15bc7bd001a0fccadc41cd84fa0adc0e68df31bf20b246704661831e31d21f9c3f304d518b61a28f708c17288c3d9440f847a5612094c40f025106d60cd8155036a02d45bb98ce8a8324042a045e78f9a14a20bfc3f302fd17363f4811089f71a3c27d45bf8b7e0d741a18ca68b7f31e41a38c648b6f16fc2db8f450b7f0d741a18f928b6f0d1c79b45af99660d44634457d98ea0fd4c67456b9f5a36ec14b8f3e8133014c04c42f585ea20e491088af0c59159e6238c550686314a2aac2d11911148e5478fa68a431cecc0144f789ee1d2c3a891b489ef469c3a291a8898b0bacb5944c3973e316204ec4db013905be1e483cb02de093a25ec2eb08d912d642a958a891305bc08b44879f1a0d0c7cd44838b561e82225c0fb01710ef607c80f319c50bfe07b98c085673a5c08083bc80d7117c03542b1805e18dc40796c0853700bc407822483f302542ae844b086200b455e40d583f2035478083511e0d03561a7901480d70084159806b053601ac15980d5033a048c1c042ab973e331214dc8e902290806ae78d3681bf3a34b028ee081ab0084474406b804223a401082b100d61e847f182191f0902f68808ca918f60d4466a406b84020acc158801f005e008409b813b026620541e583d101be01ac26180bd0536035408b838500fe16b4a7e429b83fe0084017881504020aac15982b1003e130c05e80d5022e40f48868e51218e08d4647815280d7055403540df8402008409b83d103fe0f2c1b9802f102a04cc09d819b05560ac400f829b25e605548e391f901be0e3439c8f6f1b8a3e147ab8fe1014e584492c988c85370084017881518ba08041e881ff0b3e0bac15982b11e8e3e1414d82ff27b6148c25e8fc485ff1f148f1952308a50a6e2398fbd012a21b422593b90ab9085e5cf84731989035600f85530536035408941679f4a059c7c3421591f60472100c2eb056600bc0108815042a080410b82bd21121e24a9142bd8f1e5aca10ac021005e205417582ab05660ac43d08f1d211212d429b819b22025acc3c88219250645ac8699049233a397410a94b8840300bc40a8201023a00bc40a82170336165c00f869328be548c92e85ab137614e442293db25ca1fe428b84830d860a6a10bcf1d19165a1c92e4201a6e617dcbaf802f102a08043cf98ab211108060cd85f72ebe165c0178815003e199c2d797ad28be14e4c6788cd25ca145c3fc86630d860af20a9c035090d02f629282ab05660ac401780210402)))) (q (q (ReplayFast.packedGroup 6 0xbc408822485fb02bc2d842b7885210aa15ac0a103a1040e8c896df21f9008e011802d020505fe1f483ed02fd074e01781d30349096e216940d16a1096615a8bc9057d07ee1ff8622832f60ec3c9411b832e046c9bf41978f9211a49bf8197305d078673a80f31b89077629a8cf883b7076c1db83ad1615076e1d78b18839341047f582131a7507067888563176104c627884028047008c5164103804627da01ccbad02063fb401c81c1026240c40e48def050e387a0e4c289053a42720e0c03903ba3fb45d681c103920a24827822903b6196c93b99131d0907266f0822903b6490425d41c18072077401884af0cf62eb40e086a3009e3d9c0f081ed06e607246f782870dce0b4412c8e1f1c4217ac0fd8e16839300e40ee804f0426138c0188fed0512632416288ab2e9a20ac8508075039203b404287da83bb3fb45d6825b05120a7484f81dd2139096e7f68bad1c4637bc0ee82870931078615b886080733fb45d690a51c4e0a14053914d20620774098915709c600ac257867f0072459c389822920ca5c1c02786a3038607b446e837304b6078489381fb865a0cbc40e4039850a45340ee91570cfe1e5417e87fd03b612ec78c845d0cb6002c01c86ef114a0dcc93681ed03f6419217ec4e303fe08a483286a30d8a0b1647582b7914e4e8a12bc65f2a3d074e54f818b05f906c61428f6e830f129c04284a281432444519407b80f602844f3417d8c36034e92d85c681430314220945280f701ec05097ed13bd02863df8023079a4864519407b88f218ec01187dd101e01ec51084131f6901eec3f89e6804701ec0119309014227d2011c07b084a008c03d81a301a605f450989df30661efc2a88a3282fb28ac0d18023081a0e744f340d381a6008c0d1840d13e227b41ce89d881a7008c0d1802d13c2476c5094023804601ec0d1840d018a034cc3f844125f5034e0d1840d018a008c31392f71431008e050807b084a068c20689f130fe4f7c0628a13085a008a062c79501a5028603d8425005a28aa03dc1a3081a18bc0508a210f86074c226818700f6189ca2b89df02fa244c48e922126264cfc9f887e30b8a16e42de871b0362191446380c50a66154c288854d1429074e0508a1914421034c6293af00f6249430392ed03a627640bec40d02fa54220e9ca210656111c20693af124a22241ef82b704ae631405089dd0fba074cc3e42b781421f74010987d00422884c6284f313c1028651080a1056e10340d190a714550ade0d187c3081a0adc519921b0df90ade0d1862728f6279c4fa81e3831255a2050d37b014228ccc1a81a3144227d4226945713cd02863df81a3081a02820d1c02f146905f6829854a82c310c40f140d3a67a486a037c5d70b9201bc069817d0c36067407ac5970b3a5a7a069c57501a6058430d80f50345086611d832282c301bcc1e93f702c223a465a8c4106be33520b0c5970092492c30b87730a4d03d63a982ae81a7185c2cb8049249614aa037c2370b2e0124925806f1ec60ab438990310ffa1fd4069821901ea186c30c86170b3616742e985d50bae172461586a1056e30bcc4483e706760e1c6248c2702c2305210cc5970092492c2cd859d198e124460385a1199a0cec1c384e318fe084c58d40f59ec608dc15684bb001a3d8432e828904de3122069c7fd0b36167419e933909221a841448c4880df1c74157404981a6012411b80f4809301242e985c901a649ac11e80472c1a14342bf86171b5a01bc34e84b30b2e205416282191929034e02480d324d503d6024870b0042165c30b85d30b92625c07a42c58b36165c3ce970881a701242cb869d0b36174c2e482c501a6625c11d82390a1a16042bf81dd0f4a20547da962f19a107766d682ac81a7034c02481dd1b5a01ac18a41dd83ba034c0248315862a58c412843158c2e13e429441dd81a601240238597038e186c2cd859d03ba168c3048251012e04f40d141dd8ba617543e786cf250e07742cc42c5901201220eec6b90eb20c52069c049101201242e985c9045e08b42868581058a08a434e80d30b36165c3d281dc81a7165c02485d30b9208bc116850d0afe1604114869d0b36167439e8dad0f4a1eb419e881501a6086466a473d8b2e012402397ee8e0b19ec2a7c6a30a9d1b3e2e985970b920124c4b870b0f9e1b3c2cc42c58ba617242c196d481eb4d240378326819f0b146a080f5009a033c43746db84464a22350cc0d18660d4c60f4491987e333c1a98c9e83bb165c36d8c35192a335460480fb2435012638286a10afe160430b85d30b9214acc7e87530e3a00fc28587e700920774178849083bb1a5c39e8c490b321bc436781dc8f9f312439ec73d184609e460d473d850a09ec6464491a50e20542484705838e186c30b852b00d60aa42d182af0346010c30d81a30b36165c2ce85d30b92223c09e860923951a8630b8526838b07040e181c520990b8612282e08b6f37e439e8e348b1b31ec63e86228a6b243408f8ba88a1f370c6d483511b61059e2db8166896714d4010427fa05e12cc142827f1bb1064e3828192893f02149a8802083233a3c74587471d1102160108191093e1f3c04240dda6d603742874147af66051c3d34499a29a0a2470f419180421f3c2c6823903221a8424f84990f9e16340c887d9045200843f287ff050e3d4c0108285050e) (ReplayFast.packedGroup 6 0x5d605080d50f4200bc04788150eea0bac80497128143023c20681750756028415a933d05fe068c519832f14550ad6050800f011e05d415a83d085ff003c047802f102a1dd417f84b30a1e092cbc18a1d19ea040470942ff811e00bc407800f25e60f2415ac23f0a1d0286047802f02ea20543ba880f0496003c050832d06760ad417f84b301be4bcc11f83c8856b0284007808f056a05d219dc32d011e05d41d5840d0346486c51991ed1456279c197c02d263610b49ef89f4865b0284007808f02ea4cf415ac3d1047e037a050c08f041e05d406a802f101e20540079355033601ac125848b05720cb43ba94d9014203fc1b640a182ea083c245819b024e023c01780d5102a1dd440782b50142508c0e8432d8c6e007c99e83d10d9a18c42dd86fb27b5028690d80a0856b0f241e581ff04921b5499e813530ea486c2824175841e023c007801f005e0ad49aa881502ea0cb42dd86cd1d42059a196c08f005e035440a875f0c6e092c035800f0f8e0adc1539804863f1a0c384923f000505d6047802f102a003c15a935502ea083c00f832d063e16ea196c00f01aa3ba419782a71dee092c1d7806b08ba1d7c39f86ad0d9a077c935802906a6243c060853c863f03540078ee9054e023c017881500d60ad4bcd9332856f01ac29d82b90df6633a0bac2b502ea0354007808f0496059cbc1802f102a11e48e2877528421444c5242b5811e12420bac00f02ce5e0c0ba800f267a023c12581672f0600bc02181df045e58b440a828d0eea0ec483683ad31450a3687f8a2a841f003c348868d041e00bcbbd8166841f1a34348800f02ce083c0cd81270d1a023c017880f102a1dd436883c907a2508c99e848909660ec415a420f8d1a1a4400780de81ab003c06a833b0fce03a441d832f06ca0ebc14a845d0ed24a1a06ac08f01aa1da44744121831e19da06ac08f001e0a3409080d50d1a1e8ca2f8a23056220a206ac28d0242003c774820f07b60dec1ff80d4851b092c2d841218242092e047802f2e75083e3bb808f048a0c8a090c00f02420f6c214819b011e00bc63a880f0f920cb2090c19b011e1e8c346945f2bce1e02047c00f004212742128085081e023c2d8837518e60a342f9868d0f46517cc67408f881e021424e8021001e03a441d83b6801f4a440078021093a1094042840f011e187c2f9910106f60484b598791319e0adc1ae843e82431144107835f079a3b92047c00f081e0214adc802080d35e6c295400f805e1244034808f07da0f9cb9d88150eea1d7c3b4945d2c8a003c18f85b0811f31d4034c49125220bac034933d09e2023c25993df08d64cec29a866a811f023c01788150eea5cec94883b0811f13c4034849105d600bc40a875f02421dd4b9d806b011e092c9c5870f022e0ce6b259783229e0ae2125c08f09e201a424882eb005e20543af8121220218dc12583390f1e13d436e4339a20218dc19c833d0f6e13d45b9424ba3de05d436e96b2811f4a44034933d005e20543ba973b2ec2486c01788150ebe0bac248801f0c62110403481fd0daa13c4948933d0eea5cec125836f0c3e02d4047944486df4a44034933d146600bcb9d806b065250ec0e8854b024e0dbc0e785b08a9701a42789291059e14d6bc18174849700bc40a875f05d6124400f8631088207f49488069267a28cc278973b00d60ca429a81d10a96092c0e7976306df10341b794c12525152ebc182fd2d8914d6a0b933b2a2113c69488069267a00bc40a877505d613c41e483370daa003cc3a85ca8a0b3f0c7e68d2f323e3d12278c02f102a1d7c1758491070a11043e296b32c9112ce282802d314501a601788150ebe0bac248801f00d20f441e583850c621102034c49105d601ac017973b102a1dd43af84b32a224a4424882eb00d600bcb9d88150eea1d7c2598069022e5e0c16740698e7e0bac16797830c3e13c42888d8d1ee6347c7d18f5d1b6613cc4f3806901811446017854108f2126436a87d3038112ce39f802f26765acc0cd84b30cbe508c2d884a32f06122c0ff86d5022e13c4279847909321b1c0e044f39b1a3dcc7d18f5d2b1236ca278c117314a11e47ce44bb94ee00b452544b3a20218dc08f819b23c627fa1ccc02f17324d6c5df4121824245fc1cc91e32819129e7b98f9b2c1e36ca251c7b50b611266016949a88a30d9c22844978cda00741394491805e203a23cca2b0772279a22ad2bd04e5113613982b88897483c15c444788e607e46368cad06ba330a1ccc39922fd1106400940d31350d4e8ac8f1706a64492215c02b08950ede22e832f052a0ebe1db8f02839b03a47f681cd075d0a361469362865f0cbc6ce440f893a1da417843c78b7e16bc64d425f85a2097a147c67b0e9e00c427197ab078d0a361469577041e372c14a83451b2d0a36146828f1c4e0d0c22a440398ea0fb465043ff9b960d4c1e6cd97052a3bb21dbc3b706be0d1486d43b79e0e0d1c78043af86260d7c6cd8ef4873b3fb424698db04fa3c1424b432f865e386c1a28e2a865f0d7c1a98e16865b18dc3c041cd9b5a03a419681cd1b3609f48418e451cb20f9c1af8e3f1fda0b0c2078cf1065e379c7b38e53067708fc3fa432f870e08ac37741cd81d20cb46d68dfb1bfe36641a9835f1bda3fb41f3840f065e1fd4377838703990cbe11f822b03990cb613d8f68862b)) (q (ReplayFast.packedGroup 6 0x29d20dcd26b0946060c2a081a39f3e3e846d98f5d1f3661dcc71418389b23e0a05bc0a1007631d40c180b703b21c743fe81cc816f4d441f683c7016d060e01d80a118ea03a40c183ed0f9a34fc2a4856727ee15f20c1c0e926a1058e16785492a4a100a095c40d0256058c0c1802d14ea0c04538418387d657c4524412b805e10340b0812b0bda060c1f595f101022b320c1c12b005a11841cc4161805e05ec0b08399005a2bc20b0c5f103060fac0b08aca830700b4bd18b9682f72adc0168b5e82c700bc25d414985e604a401683a881235b1c522403b8076024402c88e906220f4208dcf6d06ce3b3201dc02f012200ec18888148077046c01d4129961e294458197a3152900ee04882ad054601ac007812900763e8c7d08db31f3e3d7479c80a7006a35aa094c8e901220a8c035800f0e7e1d946d98fa31f323e7c7d08f5d0dc619ec05382d911e5046e02c854081b300bc40787a10f62517205bc3f507da1f34774853b319d028602c83d0812323a43b88059012202841e588e918ea00bc8a5880e814331d40c7984d07ea0fb43e6854902ce159c9ed909529de09ba048c8e90ef61dc46d6852c807700bc3f994248037016400d83cb005e4bcc4074039820203ec6d0401b89220164505803911d21cfc00f800f25e6544409d811b18ea4cec035801b09fa028c6cf8fa11f3e3d74c27867b04c5006e00f80392a2204ec08d8c7500d64bcc99d81890b2e18e400787f307ca006c1568db302ce3e847cf8fa31eba3ce4053928d1ad600ec243401b8fe610b400f80392a2204ec08d8c7500d64bcc99d88e9016e0164007877f0aa6211c00d8d8d012100e6050846911d20164007930925f226e48e2875905d61c8c01c40a18f4201640c49423238a3e948e2802f29ca628c298906d02525fd2048c02f081a28ac4f383b92632285c7c3408f80d6003c01784590e3d016602c800f005e2054407808f27be05242c5937f0fe631d40f1809127be10b420680a11702632c5d240a18c4e01ac9ef842d081a028406c906d2cad03663e0873f075a0cac97f88971132220444392ed03720df41ef9053265a1f5cab386e7137e2dc43cc8797163e079416a88cb06224442050c2e30efe154c00f888516e20bb445d4091a7be10b400f802f0306024405082ed0b2a28d2050c02f16e902460178b8f174e2fb497f93952e35023e0178059005a2bd402c8139011e036400f80890f4203b401788150e7e003c7ea809100d61eac18b8fdb1b86058c92582a71f8602847b641639f06370c7a2932310b620cc0014091805e203c40a8c75031e29ecb82914b02c602443ac840281b3023c09c802f101e205401680d905d6063cb82914b2e1e058c3ac80e70666100cb3789f505ce12ac74f40d982720356016840d15a2170c2f485ef01aa4b0c573408f8c4e04e4017880f102a00b40bd80d9158a2d44568808f272a4cb206cc7c9031e0bac01680d92e3a27d457784632ca505ee01680d9005e20540d1818f2ad21e8409c878502f5068e313813918ea0c5c035802d01b210345a88ad129924cb44898919110e21ec1ef836b04aa073c15c417598ea01aa09cc795267a12ca02cc1c1005e203c40a801f02ea01643d098a302720bac0c7914b2e0a29ecb8781630eb20fb47fd80912bba039c7488e9f04fa3b12048c091022d04e600f802f101e05d402c98a3178204e40bbc02f178904e63348b9c80b305342cb81372a864e4c2fc80892c0e04e41e1817700b256a20bac1c1005e203c40a800f041e167c3cd87a1042a31d40ba81a30fe62d447dd421595b600bc5e282eb0f3608542c4878504362c640ed83c9291d08562f487c9031e18a43cd840d1456190430188d32f5e5c745de420f841e063cab48bc0841f00bc5e2862717824cf43ca8b9d15b6116c5c241c1805e203c40a800f27be4bcc9de87f318ea078c3d098a303462f040bac02f02ea2f120d1c06b0aa61dfc18881db02f70f247d24175910a2e720a5c48d095200e41ce8347052a0c4a048c0912b09051e7c384a51da504c61f6861e81ab2bcc0168bc0813f027c7ed40c187da17cc09840a18dce0c7a047c40d25a901c6038800f0a4501c603882eb001e0852038c00f1e3a4a44645800f805e003c04780d505d601ac1258071018220543ba811702265e0c15c80a11dd2288c8a740a1849603540358071011e00bc40a8775022e5e0c08982fd00a6203c06080a1041e003c00f862b0f42049436586cd2ac904969aa83c71dd2007c2ec82b70b75030605080710496023c01783d1102a09244cf40a181aa01c4125806b05d6023c01788150eea1eac46081170672044a038c0d5011e00bc40a877500d6512c05080d50f4201c40ba802f011e203c31b8a23041e517c3d1824b00d60bac0078623024a068caa1801f2f06011c0bd814b0dc901c6047802f01aa028440786371446083ca2f87a3049601ac17581a3011e00bc03880d50142083ca2f87a102ea20543af87750496007cbc182a7018211e42a08499314a1b540ea8147038103067b98db31a3e3e8c7ae802b018101c6007808f01aa02843d1802f101e18dc0ba93e7102a1d7c221824b00d60624a1083e5238a0ae4bc1873f033a36347d08d1f09e64a344f38071094d05d605080d5005e023c40786371446083ca2f87a3049601ac1758175305608fc0d1c44b0899) (q (ReplayFast.packedGroup 6 0x3e6433e874f1b663d74161927081bf3f547ed874f01bd036676d8ecf1dba3b5c6ca8ecd1da61d3c06c40df9f063f6c7b68fa51b863eec06cc2c3014e11fca5b95e28037023c02c80b10186019c153803b001e036406f835f1ee636cc7cf8f5d014e006c3ee87f3107a3e8a06fc08f00b202c40618067054e00ec0078edb1d9e365476680a700361f743f9883d1dbd006e1f3801b08e5036604780590162030c1f38067054e00ec00d800f1f063f547b68dc3014e11cc3ee87f3107a3f7a061c14701863b841a28f9281870d1c1af8ed081630bac03382a700b2023c01d801b024602c406c80c31eba3e64c2782c3156600b45ab40d9811e0284033812303aa016400d801f23ba11b4abc80d88187023c02c80a100ce048c06181d50036007c78f8b510f6e498406cc5c70339030e02c808f00360bac23981f91dae3e641a281231f1502c6767862d1ee501660478059092a01aa02cc067011e01646d6806880b300bc40a8067054e02c4050822b011e01640178491079629ecb2480d88163023ca25819c811f019c0e780a10076006c02c802f081a049cc1e808f0652047c09883f12b720bac99d8815101e02c41d5822b047a0e141b480d9088221f408b872f267e039ca5a81d12f8e279a058c08f00ce00ecc1e81312b72047c175933b07e200bc007880f102a02c4061924501b21fcc3bf40c380b2023c0588d4b00ce010c08f80a1007660f409895b905d64cec00f81ef28c6009a058c05900ce023c08f80f507e200bc050804329c200ecc1e81312b720bac99d88fb101e18dcc6788150e7e07fc00d801f018608b40f7802702c2146c0588117296a11e407587bc8187023c01d8067307a04c4adc8059023e0bac02180f507e200bc00780a1057a203c31b98cf003e094492d86e4811f00bc407806701861c5c175808f1a661a6cc1e802f102a517c946852d01b3154c01d801b00b21d8c545825b0255023e03380c30e2e1a6c021805901ea028401d801b003e08b404780ed296a017407393b501c218d409e80b10b560bacc6780df0bb207c406c40df88e607e46db408f805e203c047806701be110cb3740df81be0284033822d045634ccc1e81ff0076006c02c88e90ec61cbc08b80e708f23e84075cd1f1eba3dccc188e6681bf00bc39f8814811f019cc1e803b001e00bc047873f249a3d52047c0a100ce08b411587171a6607fc01d801b05d611cc04787f309e5023e033871701be016407a801b08e618dc0508059005e205423c87a1011e163c2d5839a81bf006c25e40c380ce016407a983d014200ec061822b0306037c0758125054d03ae0508067018608b4115805901ea60f40ff803b0036007c00795b903ae046c0cd814903e207bc09f84730c6e4d543f987ed0b763d5427986230a321474075810d296a11e209fc01b0292007c017813f03f24d542ec940d0e56205208dc067007660f40bd40c380ce016407a983d014200ec00780c3047a058c08d817bab720baa08dd83d054e1f341f48dad0afa313c08d8c5a82c7016401783cb101e019c63a82a70142075c01d801b00b2007c007802f102a19cc3bf8553151604ac216825b06b617642f0848e825704ac017840d14822ae498c8ab482c3147c9a040c380ce010c02c80f5307a00ec00d801f0306037c09284910c6e0bac0a487b7073e030c3f68517319d05265a8846d027f3e2c7dd83471f31049663a95b9052a0fd4607817e82370b245ff40df9f223f6c1a38fa081b307cc23684c329ea5472033c0df024e0364050803b00b2003c033811b238a049417598e0824b5194b35411b81be003c01d80a100ce094c01e824d005e203c31b881501b201ac02c81f1020e0bac05a819b023604f49ed91e302ce4a34295411b803a04cc08f87a90f420492083c06b0571019e06c82eb00b20f2c017880f0c6e037c06c806b014200ec00782b900ce0e343f680b5049e5794c67406781b201ac01d80df0572066c017880f00b20f2c3db83ab0c6e205409380a10036003c0a48133016a046c9ed80af0fd6478c3bf855300ce08d408694b503a2279c2f8864511ae237c9b388a1203e27c44f5982113dd019e1e583ab005e093c1ad82cb00ce04fc0958a41020e2ae20a4c7b729de046e139873b2a05037e06c8059005e0bac06f9101023604a421d9649101e0f2c1c290e52819046e06c806b00760ae206fc0d905d601ac01d80df030a09d4511811b057104ae0168b60823701acb24844b04e5036601d8059005e31d40c7812b02c603646238c45023600ec63a83ed26a103660958c75031e016401780d9030a09d408dc80f07961f7c2338781081503660a48277025631d401d83e707da100c06c811a829304ac63a803b1e6a3b3c1a783671ee23e0c1f3840301b3201c06c412b805e203c63a803b26a20fd469f86f1031e016431b878127b209ba094c549059e048e091819c816f44040fd40a1803601640958795016e02841798129005a28f42b48a92814304ac050803b001e082409580a10076003c7a0800bad0259bc0059690816f02dc175412b816e028401d801b00b2003c0bd82eb0a82068c0a4812b02c2564a0d1c59700d600ec15c80b5059e066c0b38c5523fe62aa0bdc06b054e49ac17581b90b6a0bac2a0926b054e01ac0d1812a82c3058401682e9156600b41748a4126b605ea0b0c79b02c2) (ReplayFast.packedGroup 6 0x1c4006808d0546003c0178bf5159a2ae4177843121f902de058802d00e2003c01780b715862b34217832b22765484c2480bc816f02c4038808d0042003c05b982907962ac48aa40bd811a0a9c010800f07224cec1ea40b7816202340108139011a008406a40b1811a00845ce80bd016e02c4006808d00d60a8c010800f01be0384046806b025602d4295412b811a008403580df136226b43e08627054e0a8c007840d096e12fc5db956d0bde235446b88b525da22b438187010faa1e543cb933d14f204ac3a786bb0d7e38548078659096904ae27684e700da133451585731779038688691a709ee1d3c8d1852d0d4e648a06fc5530ab64f245de40bd801a02340108bc6816f003404682a700d60a8c010800f0f42628c8db8bc7016741243428e5d223e1d3c3a28751236646e48d595a11d920e8405280e103fe140c64140b1811a00840bb407180e20234153800f0f4202f405880b30336037c29b80b72111037e04682a700e21e84058800f029102ce007813d1e3902c603887a1011a0a9c00781610162089419b849705ad02c604682a7001e4cec22940718b2e003404682a7004202d4ade80b108de11cc0c481b527b602dc03840b1811a0084ade80b50b2e167c00794bd01620624b46875727b602dc05180af0f8a50ec04682a700d60a8c010800f079647140b0853f1d4a45a4716879f0d3203c401b915a816302d42cb94bd011a0084ade806b001e3bbc31087c5016e02c405940c1827e46c48d78745222902ce04682a7018102c63cf86990a5501c63c58314801b0234153806b0546008400f800f0162165c038800d0c6e05fc22580b30fee1df431883d102364cf2059c00d016201c40bf80b3015e028c00f800f01be19c201bc03711ea48ec05c40df8cf202341538021001e067409b83d103fe037c6e28f4701c300d410040df811a0a8c007955c801b01c40588597011a0084007814701be0034070818b0336058a070c00f011a0a9c06f80210162165c0388147001a07e481b80b527b602dc3c5913b06a2464a006c18927be1d5c1e58015001a00740aa81bc81bf003c0468021028e01c40588597016a0a9c2378473070a06240da93db0f160a6a038c0b10b2e0234153806b0546008400780710efa037c87286390c6e176c22380e12b4604ac23a40df811a0a8c035800f054e01c43be873b016602c42cb8613016e023415380de82ff18dc05a808d00d60a8c010800f0e7609cc3be980332221be41e483cb319e1fe4124944e81631e840588183001e023415380bd02fe14dc05b4183816611520bfc00f011a0a9c05e80b5004205fc05b8613030502de05a80b70eae188c3e2864c82ff003c99d96b3070a1e440bf40b1801e023415387a1017a01ac1518021044a4224242819b0eae003400e80af29de0bdc6dc84b30162320c8db8e5d20923b241e183ef082905fe155862282d30234153800f070248e408a4163811a0a9c010800f08e607e41c892392df105360c4863929de1d5a08dc7a124c60f44c0f83c92a860534277928e81c318d42ed8637011a0a9c03582a3001e01c429b85390efa567c08d408d811a14bc070808d0de231d41f683f502c64fdc2c2877302fe05a437080150b5a0ac20c1c00f19ae16341b38c42811b060c0468162830b04dc3d0408d811a003c012418398ea060c136826b0166518c0c283e10339061625f90948307060c136826b0cda0074c44418381c2126c250816681c306140c1818701c24ad49fb83f502fd03860c280e901c1061e007818501d2141a0c2c18302c631d20c1c52f084a20d469f416382c61bb4153417b801e09c20b1c00f07da114a0b0c00f21123c741f6933a82a30bac010800f02a20f2c09b85f931d24cf43d8825728be5c020a8c2eb0042007c00783cb026e17e4c748089064a11c46fb80228297003c7d34149870a114a0a3c639042d04fec2b911b0e821d3c88e413d870a0892021c0432c1904c610c82ae8037006c227412b88e6046c1cf4125834a582c0d0411b8f1a0544c24401b805e3d8c00d80210c6606940d094d30e2a1c82050c6f106e1006e017801b0b4e008200dc0a10cbe00bc00d40a181421a4c26340a180ce046ca9a802f1ec61e8434f81650141046e26481d28143019ca9a8649004200bc31986df0156061c050955681eb0ab408e40eb801e3f72073c2071ead038600787ca81bf003c29140d99cb61d3c72b40c3a3321d3c8cb40c1801e114a058c00f08da2d441dd40a18e4e008204fc29119e1023e149829d19c50216843828721dd01de2db8e37200d019e0428021001e064c0078021010a016409781a129a60634232405980b23ec47bf82911b7d016602c829d0d9101667ba82951b6900ee9e0924a80731da43ac96d908f9006e90e81a0801f006c2128039003612740428021001e00ec074983d106e1514136814a807700ec01c801b093a021401081ad1006059c178876f002a16b201dc0390036021401096b322021e4424f80cd018100e600d849d010a008401d82f10ede1d6439f805901d21c74c7e80c303fe00fc098989309e60d7c7678d951d9a3b7c0dd80392b11016616795250a9100ee00d849d010a008469f80e9018604c403b803a8037023c24a801a8077027c7fb401b80b2023c03380a103fe00ec007806b054e02c400d80d9302e037c1af8f9f1f42))))) (q (q (q (ReplayFast.packedGroup 6 0x3c09f80f5190e046a004c00d038a003c8478f092206416486e80a7246e12bc02781190011037e06782ad001a003c0ff823f01be00cc0158107211e41640789236820f003400780fb01ea414483c9075014e51a207ac00d001e04fc85f828f219500ce017800d001e00ca06fc2ad005e003400780df006735246898d571a860b0401992ae81bf0ab400780df1f0903c6007800d211e01ac418882d1036219c094812b202e0cacc6990dc81bf08fc006800f01be41e409f90ca81bf03ec067800d001e19ec3a780df20a21b9cb9a813881bf00ac0ea82ad005e22dc26d80df2891036600580e101860ab4035802d005e00340078cf71c02396c70a8de9041603c411f80d90e0a395a078c0e101860ab40078e15005e33dc0058de900d6396c61b80b7005a033c935811b1c8e0a3c72b400b816e00b407080c3019e08ac00540cf855a01ac017800d001e434c6be8e5d223e46dc0538139105a219c6a093272b663b2483e99072371030e05b800f1fc6048c08a402d80de31d4016407384f6447a016c00f2aea01ac0a580b7001a003c15680c300e60efc0a38149020e00b406783452136029c09c882d10ce4c9cad9905f307e451a067c107055a01ac006800f1dfe640407a402d844201ac0a3800d001e033c1a28eff005a397a067c00d001e426c751802d8dce033c016958680e702dc0a580c302460ab4035802f001a003c79890d31afa447c72e91b702ba029c09c8221106220b4413886700e64c9cad98ec920fa60fc8dc40c3855a01ac037802f001a003c0788f3121a635f488f8e5d236646dc1a280a702721d3c8a4882d0186219c83e95e303fa0b0c8c940f1ad12003c1df80f1020f00bc00781071a2503c6078806b028e19ec09e4149801e3c241a290dc828f003c23b413d81e20ab4006800f028e0d1477f813d1e11051e07882ad001a003c84d90dd027b1b9c09e40f1801e03c479540b780de31d405b408d801e0474784827b01190476037800d001e42a41af835d068e3bfc7fe8837213502de006800f1ede00bc00780b71a6103d67848f2f027e3bca05bc11d0f2a003c05b80f500d6003c7ee8dc51f0a3d5c09fc6e70272493cac140b780d6003c05b82ad028e04fc6e24147823a01bc007916906be0d1c79791432676047c15e839707e261ec8c787fb03f102de08e8795016d04fe053800f027e578c437883302723e1209fc00f1f0a0474037800f058604fc0fe8fbc827f003c386411d805e003400780e100d604741568d311ede3f746e28f85014e04e441688672bc6350499382c31cea3d5cb968fbc827b04e43a797348273029c215412b9c2a446c87e80a705a2578a094c04f03ce07b41609114823b0384035879500de00bc006800f07023d1c7b784531fba4cec6e28387070a3d5cbba85551f7903860378c7481bf05441b980df000501be006800f05d60e0c08e80e105d6063c017800d001e36b43f381291dfe344c7938f2b0cfe369c621806f0512029c79784df0d2e3ca43b9884082530bac006800f307a06da08ec2eb01660474c1e817a823b0384175800d001e3bfc7c48f08820f00bc0078d63068a3562078c00f22ca0d1489f40e1824e5d3a06fd6f703d90356053802b2b9a405a067c0a9019d02aea9780aa81a70c6c17840c38cf6088c2a740c1801a003c0ca402f805e02f60078dc4816700340078729020d00be006802f0166008403582b9018262bc00680b300d600bc15c80c1048602f4010801f07a21e840b985972a3e497c0ce843b0f12034a060c02f001e148c05e878d016600bc2628128817b0034059806b005e0ae4010800f017a62bc1c040bd805e02de007811c8167003c017800d070500be059800f20625e0c01f80b100d600bc935927d0cf23e147ee8fd71f8a1b9c3a7926e816700340078f6e805f00340078f6f2062003c0178f84816363f40bd402fa06208f405881ff2f06003c13d806b016602dc06080bd005e1d3c03580ea805f1cfc160827b00d6029c007802f235e1b9c9938751060a219c8d180ed01e23b042a18593246213e406140bd858209ec03580a7001e0eb418180bd235e4c9c435886f103620cc0f38001017102f63a78fdc816f02cc160827b00d6029c818823d016207fcbc1800f016e46bc35180d504c2195405e40d590d6219c40d887503d20eb418340bd817a0c1c43c88ed042102f61d6882f042102de05982c104f640c411e80b103fe4c9c435887110ce206c40f8875060e0eb432981e8816708b40078f568163003400790e9215209ec03582b922d200fcbc191650e9e02c493e926b0cb6456c48782c12baa41aa058d1690cf61d3c0ff822d0a9e41aa046c00f1b46369a038c23d2951008e1af90e8801b02341758071001a4f7c00f91c70ba2175c2f1814f1b3e05a4361814c801b02c4016800d15ee008c05e8627016200b4006808d0042103405980b72dc6170205bc139149902ce04682a700d60a8c00780b3236d008e05b8071011a01ac00780230f6e1feca2f86992839008e00680b1016e02f43ca87a10b3e00b420680df004605b457c4023881a02c401680bd0f2a037c03880b70f42189c0468021003e035409b80890746008c1d5939a81bf17c42e186030f7e2b4a06ac627005a023403582a3001e10345218a4f265a10d4971891d21fa463c2dc933f0ea218fa05ec0b1005a) (ReplayFast.packedGroup 6 0x144ca2c800a81571d6405540798d7e01a635e86b48017002c5d082eb02c605945ea80690c4e104c5b284310b8229f2034c06915ce002c5d082ef03c601e45ea87c105d648645e9406982c60bac09a806907c628ba09ac00b174101a60058ba100d20bac219816517aa515c53e4069803e04d404482ec8017069c175817f00d22f540d582d928d6237c45081a915d22d9c172800b05e22e2cc3f8a7e83530bac0bf806917aa189c0d5841f05b20ba2034c17f17aa0bac31381ab083e01a457381a728522d920d3c17f17aa17c42f48a7d03522f4a0b1c16317ad05fe0b1816517ad058e0b1802915cd058e0b18b890042069c175843902c60804236841d02fd058e0b182ef85b22f6a0b1c16325e62b9a0b1c2eb05e601e453e816317420bbc256416385e601e453e814105d626d43db86370e7e1f24b82818f08ce058c1999213129a2f4c2cb85f52dae07e409d862b0c1e179426a954485e700845ea873f05d620549608ba10bbe0bbe1778b6485b3080401087dd05b2203403582eb08262e8216cc0210fba0bac0b2880f05b22e82178c3192f8d049e09387ac85db05cc2c4978c85d700845db4135826a030a174d42916cd0b9e010986885b3104c03542d780422054035413f883a04fa167c03f00dd0b2e01081f303ea0f3a0efc28303bd0b26bfb80c28587008419142bf80420f220edc02103b50aee20e806a85731074c0540e991de055a073c0e901ce00b215bc02108d90ad63108172856347dc06440098012359a156c0092db50216004808480b3002402c412580120492155c0090f9d09fe004827e854f0024bc24077801201da12cc00904b1077600481dc8547002460c429b80121e4a14cc00906950a5600487ae85270024388428f801215aa097c009025d0a2600498f8850700243d9427d80121c1a13cc0090505065e004819684ef00245f24275801244ba137c009074d09b600483c484d7002425841a9801206a2131c00906ed0986004974684bf0024c03425780125a8a12ac00911290666004819884a700241d2424d801231aa125c0092f5109260048850844b0024a674223801239a2110c0091099086e004988a8433002440c421780120d3210ac0090cc5084600484ea841f00241ec420b801262a2104c00927f1080600494d283fb002423d41fb80125d9a0fcc00920c507c6004918283df0024861412d801204b20f6c009258907960048de283a7002471a41d1801232fa0e6c009197907160048e2e8383002465d41bd801238c20ddc0091d4d06e6004916c836b00248be41b3801242aa0d6c00921d906960048faa834700248bc41a1801241ba0cfc0091971066e0048ea8832b00248bd4193801238e20c3c009230d032600480c8830b002479d417f80123ea20bdc009180505de0048c5682eb00246024173801206820b6c009033d05a6004840682c700242024161801243c20aec0091f6505560048e3282a30024673414f801236d20a6c0091ad1052e0048e80829300247ba41478012348209fc0091f2d04f60048d4c82730024755412b80123622094c0090811048e0048400823b00246a3411b8012340a08cc009230904560049070820f00248a840f5801235b2033c00922e900860338009004210847da40f1811e354a075c29d234d03a600480e9170e38ca074c29d07e5039e88382911c9503865b58bf481bf00247d640d98012558206ac0090ab1034e00494c281a300240c940cf8eca61e2061c009034903061eb837904bd02f635188591036646c9e840b7801238ea059c0091c76117a058c0b10166137488a8279219502ce8818279217d02c68868279218d02ae0358763011b0024a2581a08103002415d407380123d3a037c009057d01ae0048fb480d3002422240638fe60186033880c80034ab44378833014a14cc07980b90002034201bc81b2c2100ce05781b307f21d5a017c4db07c100b60048fb080530024a8b402380123eba007c009053100360049882801710dc3794009801a002400580090042003c1d5849b00c600a2007c009004236b4007871701d2008c034400f801e008c06080088047002401080d30e39003e05e800900420034007817b0ea6008c03990d2804702f40048021001e0474046827b004500a60bd80b101561c72005c4e9016500260078dc5001202dc007800b251a3f8a005c00f016e3f8c0078fc5001e0034005802d0b6600a4341802f0af6029c7b7402f801e0024006800b005a16cc0c2806f11f600bc01580b30052049c27184e100663ff484d90cb06865b948544033a46e20c441688a910ce23d40409016805f003c004800d001600b42d98029016e01bc0178d49181630246be8d3b014e23ec94686851ab235cc2bd83430d6a136c6b181ff303e120c6bc806101cd00b6017800f1a62003c07082ad2702038415680290012049c05b806f001a003c2068fe31ede3e1447d928d014e03547ca8fc52c1e00dc27083dd2e9500a6075800b80de05d2004c02f001a003c070806b01860ab400580d9001235ec868911b20f604e4160820b009e20c4416881b10ce584c0f5400981b2002c05b802d01c2030c06782ad001a003c06f926b2d0259bc01980290f1a002407d80f11902414483a811b014e51a483c40f181c2030c156800b01b202dc01680df24d600cc0679681005259bc3c68009001a)) (q (ReplayFast.packedGroup 6 0x3904be18eb2829b053467480f31a09053607b80fd1b15052e7588e3d01de35ba098c1311f01050e790827c827362cc088c11100f504c669680fb1b8104ae1c583888253346cc5280fd1b5d023e047800e823304b43e685268217468c271919481e346bc6bd84e32331027e20d800e811f03c4047809e8213042c11c8304820f390c6768e4901eb14240a14085810a07ba06bc25b00ed033e153960d0ef9033637082a880fb17fc0054067831e04a2006c31700ce1dc40068317063a076418b825500cf0c5c100802900fa0b9403b842100cd0256aaf806a80ef01dc196809480fb0c5c18e80cd0fc2108403e40cd83b60afc210810680fb003c0db9563070501dea38807d012901d631285a4809b071c141829a80635bdc001402d84c2149a007c04d005a003c0968031001201ac2c38074806300b400786f10062202a03ac6f1025a160c005817502f608640fc402d829e00b4105405181da0b9a007c02d001d01360668031805a01dc018804d0ef60092026c02d006201dc09680090eee0092018c12d009a01da016c12d00ee00b4018804d8ee61db40044031825a01dc06680310fce0022018c55300ee0b8c0e7802d0dfe033c14f88731206051c0aa81e5009e04b40de803101da0424095804d03a6035c271821300ea209493680510ea9033e03b8147005a033c098812d00ee002407a80cd0212085a07ac00b0b060b9a067c147025a03bc03d814d0012033c074c5830015033e096815a809b04c403b402d828e0554096819b00ee00b400480f500d6056c02681bd0342068c1738213009e00ac00580ed021215e442f80e903760b740ca80cf0371013600582e701da04242bc804d319222ac41581190272052c109991882336324455882b308607fc161404d806204ac0e981e5009a084c7b380e905ba064c06781c481eb04b40cd800900ee1d9c3bd802d02aa051c07a8269036a04640c382c502ad066e03b81fd029b053403b415580ee491c10d8077045204b416187250ee600220a6c23b058504f607b80fd025504760a6819b01ee03bc0aa40cd85ce01da048c50b001501de02c819f0a4a07040058091036601dc09e80cd09c604720e0c1c1033d06ce0cf81b30383160c12541b3833e1dac36b419f812203546d6809101aa1d4c156411d82a209ec08e40cd837a09ec0d94091849617340489287019905d60e881c109c605d20bdc17b033e138c0e640cd849602440358587049a0ba437880cd04310246137824b0122089408887230f050246137824b0ede0242137c6f104961fa4088876b1015092e03d8059049609963f480d0844b14943b5876f0449094e2c0800a844b160413b800a82c30c0c19c415b828e008c27181a4827b04f40ad8160822b04543bd858900f6051c1298148817f1b8c0278225017d094e07d814e844b1f740b640d7837a035c0e9409182221fa40484115822a045c08a825300f50456132822500f503d608c80f50426045210cc727043109a6096827684cb0c7418b80090e1609563b8800e842f04e427181ba83fb1ddc03541e783ce080410b41ed82260acc03d41e783ce0a2417541e7821a030c0f381ed04020954c77914e83f31dbc17441ed84de1fa403741e7842a0a0c06a410d821a52d403d41adaab60d0a0bcc0ed063e07f41cf8327064639aa0b5c5dd02d9056e27181ac828b037c0d284dd004500262848009001500ee914803a800b115c448881b03d2079c32b800504c9050e271800a810f021c005413f899e002a06dc13701850316096845e815717ec005407b8156288403d801b13ce059417f839313ea05ac25640ab815628ec06287b700f6006c4f38165126a0bfc984970508ce27d412b81ed028260e437b8331066628cc2cb96d703f204ec30780271a4647f2062c07b07260bfc20e8a1905fe01ec00d89e7141a059451b816b082222649768143076627d45708a31086e4e4430686070fae1bfcb4540ab80f602ac1c989f4815701ec00d89e705fe059451b8a0d07724b1a03dca3505fe04fc055807b147502ae09f89e7005227d41348a37146a0bfc313841d018a05e451080ab14320a340a280da827f0bfc1a38a190766056c0d8813e868f00a44fa82ff2c9e09a451b82ff068e28ec20e80aa868f00a44fa82ff126624dc24940aba58202acb8242698e7e0bbc15d82fe84cf09a4133863c868b108c1c989868687117c030433b8c3605ca048c77f0e460202010c021012104c60108130851b0084146433980422b0212dc02104b505be010816e865f00847e0432d80421572195c02106fd02560108094865300848e2432780425772192c0212f310c8e0108b5086430084777431f8042477218dc021315d0c66010973a82d700840b543158042628a189c02114f50c1601083208603008419342ff804228aa17ec02116b90bde0108ad485e700845dc42f180422e5a177c02110290bb60108b9c85d700841e842e98042204a172c02108e50b660108a648527008455a427d80422f1a0d8c021079506a6096845f0119069e0d88dc483171da405b416d8042203a024c5970092492a096c12d1b5a034c0c5859b0f2205b40b9418b9b5a034c90e817282db18540c78292825b36b4946816d025a062c0c7923882bb10743cd815c825f016413e812e8127024c005417f8a12002a04bc0970015058e9e0800a826b) (q (ReplayFast.packedGroup 6 0x1ea01ac2ef0003004c0008f85006a03fc6e24035800200ae131807b0226014c14a4001813600340008d31011a3714087802b2b1a3dbc0d380a703de0abc05c8f47106220b4c8288271fae1a2c9558f572eea109c027990f1fc21a9c2af4001813600340a18c5d00d6004c0828dc5018639d4052800113ae3f743a6829d1fae07bc35384fb1f8a1a0c05d80430abd00066e281051cea0294ab18f47012a00d415280b91ede20c441680011fc257047ab82d3017a23fc7eb82030d4e0b847d340a3848e07f204dc013005237140f0827501fa34c402998f681171cfc2b281c500af34f444181ee808701ac345868d0301004e7e780430026057401d8f3f01be0d841aa8ed906363e72021c01303fe026c01d8f3f0086037c69380a3040a3d4435692b700ad004e04d80131eca037c04580f5064a0ba2045c08b1ef63edc08f86611f95047e01d8f3f00863efc00980d9037e2154433809b1eca109c9568f511cda4aac051823103fa041207ac42d07ae030612b8098811700ec00982e301a9010e01d801301820354021803b01823cfc06f808b01ea21bc419803b1e7e004c7b292951b7503d601d8f3f1b76004c7b280a701821a3c06c80df0db23d44c468fcb06c63f344318fce81833f1c04d814301823f3c0b182ee818300ec79f86810d7e004c01d8f3f1eca1ad46dd409b802600ec06c82791f9d00ee0098f6501be00ec1428dba80871ddc7e7403b813600ec11c82af1f92037c0619765028100ee04d82af1f92004c7b280df1a4e010c7ce80f51f8e028c113803b1f9e49ac188822902863d443a0804f1f960304bb582e881eb026c054c23b03bd010e05480a30086030a054c09b046e49aa051cfc71a4e03d47df409b84963dec10d81e703aa05740e380131eca037c1168241047a3d447e38f9d05821a8c1ac835706823f3476c8f8f023e23eca6883d306e6097405180a9004e014c736408b848a095202bc3631f99004e00980571e7e037c1a48f8f030605ca02bc73f00ae0a841548f7b04963f240f382410449015e13592871f91004e6dd8143002639b40f6800d01de349c02b82a10472045a02bcdbb002639b40a181ed001a03bc693828f054a3f3c7e48143051e0c446dd8f3f01be1ddc3b28fc71f961b8c47b9439043a0d2402b81f71f3a0e1c7c74013828636ec06f80131ef656340068fc9053a0a841888f3f01163f2c3718fcf0eee026c47b41418fa23f3204dcfc71e7e02bca1c821f00ba576469398f7261205ea045c7651f9d004e057814301be0b8c0f3821b0496014c04d95a1011603943968fcf0eb201bc167823d00260be47ce833506823e3a045c2e30496086c0f380df0116050411e81d71f3a0d641a083571f9a3e3c76c81e529a10506171814300de1d647e7409b85c6092c0ae821b03ce050c6dd80df1f96050479f806f006a09347df81bf0d12215c43b809b06120c2c16684811ea208d47ce409b85c6079c10d824b0282072c7e580530135050615482410281026e171824b02ba086c037809b049a06ba0e5c2e3049600f4061409b9e7e037c04d80ed039602bc0f6824304ab0d547ce41cb9e7e037c0e583610c0a3b62126c24b0436084c39f87491f8e3f3cab8922905dd092ec52807a844b1d445b4421b80b209940f6420f882e02620d7cf3f1f9e3efc3b48759037e1a247e3885d1f95061e66e8d1b321601ea094c12900f5027692d809c83033f743e88fe282f74aec139415d83fe079a0a0c30d0efe050a091c20f024602660a082ed170202640c3414182822e9c04cc1650132050a0a0c15d03022b440a082ed0be205ec04c946b0286234c9108b59087a5f049b881ae83034bcc0bdc02905da2ebc4d1815d134e124c568409980522b4417680290e7e06040bd8303013106060ae8ba705de06040b9409982ba05044d2816300da159417a8ba30ade349c04c829483030604310807726090576539815d00362e9a10bc77703f905760ae8a728107020c0cb415d81b61e8410b815d174908660fe81e6842f036c16482f08427117c0a141e38842003a0c3c41d0426085c0f1818714e5085e56882170c862e9a10bc0db04270eb40148ba51ef24c6c5d34187830e2e9a105c1f92452192c29485270156106402281c8830f00a47bc82b8827f04fc0054143805209f40c3814304f903b6076982c813703b404d41cd81da0732071c0ed01c5039607680e4840f03b4b0441fd81da0c0208bc0ed060901ee08b807a821f043c03d4113822601ea074c0e900f5024e049807a83f7162403d41f98b0e01ea045c08b00f507be187807a80ff01fc03d4105820a01ea006c00d00f507961fb8266800b0b4400240c1850e030201cc019007105f630a817c83b73ad40bf41a7834e01aa0ecd2c10a4101d62f48074817b081c05e41d3839619ba0e8c1fb04d901de195807683070ff40c1409b89b6026a0e6c4db0b25072626d84ca838b136c36f400b8a1a002a0e0c56d001506f62bb800a837713e400541b9897e002a0dbc4c1001506ce369800a834713fc00541a18a02002a0cfc5f70015066e269800a832b13440054013838e004a0a1caf7032a006c5448143271e2de20cac07b0846061e17782ba82f7108c03d4089811201ea033c25700ce119c6e8410b821635da02ac1c9076a087c02a41758e7e0bba0add54f0561055e2bf800a82ab) (ReplayFast.packedGroup 6 0x182018c1270061019e01e817c8097349c08e804307ae27f201cc1c70b22032201bc27f05321d1c06c4031911601d407040158062005402782ee802b0234332865b06e2050c01885a90372194400a86ad0d661adc1ca87a7055e0a9405391a31ca240f403c90c6802b00c42d48651011a199432d8371028606e409b813b0266165c00a86ab0d521a9c0e287a7011607fc05390772352332c2f2803724b64a9c8138110806f443472880390052000c0ac883106e600da01cc0ed204d005601885a9037204dc09d8597003e0a6c3288143003e005426b80390d5e56d492d85e50c1e0ca40d891651ac613948af40398d721e9c3dc80a7065206c48af4031814a04dc09d8597011a199c332865b003e149cb0e93fd0c3a4d0430885130c56173c0cf803100964044056803906e20bbc0a18739015e6344157831b00ce097a057c7fb015e03345e481d907ee05bc0b340af842a019c03f80992d6615940f84039811a199c01c845f0eba1c6410640ada022173c9fe808d0cce0024056803908be1d7438c80b0815b050c17780a70215012e33381f3059607d493f81dc8063007c9fe862b009602949a0819f0b9e587429385130b3e0234332865b0d5a1a9c04580ad02860dc417781c5006207fcbc180a717e240f2056c6a70d5a199c01c845f01661b3414040318116050c1b882ef038a07fc053910d20ee39448d49027006256aa053c5610aae2f8a045c76d0632050c1b881c501160abc152824720ee35dc8638e5123520fec81e40a5811a199ca9140a3815617d40e4407d80fa17e40e4409b8e7e07f204ac64b002615940554093812603a403d40598286159404a8059013603e407980a70e861d1c0528e530146383a052c0a503fa36ba052c1ff015a38340d181b30482382406a80a51b9102b60ff805104620a941238de51bf21a94ad340a781e603e40c98e1103fa08e41218dd906aa38a204dc5530286025402c809b1b2603fc74e81fd00a208e40ff82471cfe3afc3a686811d861ad415281908137050c04a80590e961d0c3a3809b1d8e3af474d8247042d026e0a187470e96154c2b2809500b2026c0fe81ec813707fc04d8e99034609040d98e9501aa39dc052c0a11aa1026e0ff814300a208c411c82a5048e064473e8d8f01363a0a04ac1430aa604f407e80f7052e0b6c0fe80510e861d1c6c88d8f055e09146c083551b0d01660a1805f012a1d0c3a3805901e60ef46788cef03fa0144157824519be0d54672405982861d1c3a198b91a0233646858d0903fa014415282af046607fc02c8cfb19fa026e16a8152812b33cc0798d0c8123104c17e405f82a203cc08d405999c203cc67f404f8036030c91480450249010e0a6814a8067006c177802781ae0c840aa401d8392065400540078e7e0142002c02702ca013c021815d03ce00140038095003a04c401380591efe3d2c6268149189e043404080af0e7e026c4fd877504a23df405f82df1eee00cc0de80e50fa2017c9538f83071e1fc43dd4033989a313ca8d851f0ae200ccadb405982ba079c02c81d50e7e03ec6df8dab120e0b340678165017d013e01380a70085009e04881e7000a010c0a1809b003a04c404a8007021a098c013808100b23d5405781d703aa013c62686332e32055c69e86ab0d521b0495380e2809f03ec3a28dbe804f050c34b9287004e03ec181804f0a4a0294a328d3d02ad02966e1961d0629009e068815d004d026e021809b0122079c02180a5000e01640ea80ad13f602543ba8251022a05b405c8171018502e60d88313041d02b632395350bfa0492052c043014a029e3b789fa814b010c048809b8c8e27ea048c2ef13f5009e7ac8f4b210236ba00ec095000e079c021810d04c6029434b875b1162075415489fb2c4636dc05c8525003a02ac177401dac461d6c3758543003a56d405392570e661ac4048401d8246026400e817707ae312a00ec54300b6009c00e809a804f440419e80270f2202b4972405ba202005c02f805b066e04acb6140b9821a1d6c34b88b10dd6150c0e686330c8e013419d81ad254d029e3f587ef03a239ec0b440a5808604342a1800703ce020402c95a103aa56dc0e9962313f50256086805d009a001a027c0fb0e9236f2003c0071e6a01bc0a4836306923e0ca928f70800f079c037800501f6053c6d483630692370ca928db0800b025468d814719ba0a44021810d03aa013c1548d19014e001469480a51a2e4d6411581311b1a0b1c3a495b310d21b6a002ccdd1a36051c148804f0552346405381c30086057411f822f1b1a345c24082c113f6001409886a50dd26234435881b03d607a4003837323ca149469280b90f0e1e3447286871a5d02e60a38dd106ae343a002c76b021a150cb1186eb24ae36dc3ee83d706f20012027cd311a56020468d8043021a013c3b0877502621d140a1404f9a56020468d814719ba0a440ea804302ba34a433d874f02861d8c02781311a2e0b3437180b9060e21dc4688708817310740a340a59a52346c0a38cdd0522010c0ae82a91a3234c416080a70d460a4408682630ede050c3a481310a86588c6db83d70132228c12e886b06e6206c0cc95a50096009c04dd36b01c502560378d15028e0d8c1a48d2f2a4a3472027c10d015e051c131822b00ba363407298f70682037419f8d1c8087004c0c381290202)))) (q (q (ReplayFast.packedGroup 6 0x1c00285130a4e005cb45841904c619d42ec859b005e4e0a003c001000a04b42108145025e000c0038421022e00140968001001208e41188001030a008c03984b9034900460028012801f047409e805e801b00f41564001801a0014000400d801a003c00180050129003e0ba800d801a003c024800f0022003c0028067007e084c9fe805104190046002802a801f001400880a901920094294400d803e009c002800d003e009c0968031001e02dc01c8270803f009c0028011003e02a402981190b65014e0138047800a018c029403f80ba084a01cc7530339009e01380710072016c0018565000a14b40dc9571000e000c17d8005011e04e407e87231c1e1d0c7084039800600e403a868b007e011c03782ab0546019203ac0c9010208ec08b4071800a000c01382fb00de324c6488071042202140e38691007e011c0324071804e01bc00280e700b71a2c02d406f800e000a006c00d028501ae39f815a806b1cfc01a40498092050a01cc73f0071016639f8058802b1cfc00a4067818a050a032c1210131018e0d4814280c31cfc031405d8316050a010c3d30041016e39f80a080af1cfc1e04055ae9e0262029c5cb028501461e98464809b1cfc42240478e7e220a01fc73f109d00de39f832480635fcc0a1402783560262012c3d30169007e3bb814280331cfc39a40118eda050a007c18f013100160078027000600140ab801b004a004400c801f0b4614542954019801e009c20c82088023006400880ec803f000c00281570036009410381ff02ca050c018801f0472091c0268036803f009400f803f000a006c2fa8124807f001401892f0803f003c01e803f003d00c6012800502ca191c030817300ce030a014c60b00da104c014809102be0a4a014c0cb018e0bda012c025001e06aa012c005072615bc00195b700f9007e11080d4800b003c0138003004a007c0148209055e079c02380048053003c02680c90b46106401880c3003e009412981730052068401e817d00c23d1a014c003004a070401880292b6e345473080ef1b51011e04382948063003c0138209040209d4b5081cf01aa00c400182010132003c013802504a607f40ff8d51065e011a018c0030052080401281c104a607f401d82b70062066c0438064809b003c0138209040209d4b504047a31606d41eb90be8077000c01495b68063007c001829500f9009600180250076007c0188083043100ee01282ef0062000c061803d01da014caae8031000600940e68513001e081c0ff80270a56050c15782a5048e00de7eb8f471ede01a46e24031800600dc0388025006e0804007817304ea0ad4014802700060734289852b0a86001415782a500ee63dc02e8030806f0bbc012c00f004e117c104400f800604bc02887730ef60094001812f00a204b412987790ef61dcc084800f01e20a7472b8cf709c6391a001c003040207ec0fc820f05ad00ce224843305b100c60268030805f063c12c400d88be0032015c0810bce0036023852c800702340158003006600bc006805700560034161802b001a098401d852680070984001802b001a149c0f1803a8007000c015800d0286558c0b982610402063429396a1006e00ea019c695005900be0b1802b001a00d2001c02b001a000c0b18034800700ac00680030a264f2429386eb0d2a201401981ef054a05cc0618201005d000e015800d253e0f04422803300061a9caca86f50b7500ce015800d02e6030c130944b1162082a001c003005600341774003805a00ac00683c1253e000c0b980c304020a540c6944b0e7601fc375802e800700b4015800d0782050c03580331aee468c72886bd0d7e000c45880ea8007005c001958f207900ce016802b001a050c2ab856105e6027c01981ef002e1cdc58e86b300a901263b480492fe5013e0db817e809304b4023c01700dd00ee0138047006900be04c86150c360114014802f03924cf42d4801f0b8e00ec08780790139011e013804e8067168c14540319c8246446b89073206e0fec85d4027808e055c01380470371009e02381c1008e016c0148075037612dcadb81b7004e18dc30995b5024a00cc177803119a5009e03a805b008e14940148017009203240dd81730c42063c87282ef004d01260dd81c105de56dc0244075808e094a038cdc51a6203bc73a405b808e03a2026c621031e06241904049986a30240778c38808f1494023802f0185011e00b80c902e6060c0694017802e030a01dc05d01324a9c18f816b00b6552a00bc0170286013434e804700ea49ac02493cb0b5206e4100817300520ad413086150076149403881ef041601fc040810d04924a9c06b831f05de040a038c1730c2a0ad40148201038e01c400282a100f601f6107822280f702649c692a7068a601403cc2bd063e05acaa540718052071c11c822d00e2014c0be8081057a01e4b8a817880f307341248bba807701d40268173279606e400b814324d6512c15780790aca00ea03cc07f00f5005e026807501864f2c0dc869d008e07249358311009a005c03c845f01020be40b9944b000a07ea03cc5a924d60c443e9804d008e1a740e3820102e60434014817d00fe08b403882bd02f101d603a869d008e01f493581c701b607240cb80970c0208dc0024075a4d6011c34e81c7011207bc0e48092804f56dc01340618bba) (ReplayFast.packedGroup 3 0x1c152801b07260154025802900c23aea006c001000a000c0ed810701de349a005c00500160104006400b800a00b40048057000a002a009c0030012004a00cc00900ae001c00b806b00020014051801c80270e4cadb4009800e0014289968b0a4e106400480410017028c3254009800a002439880368013001cb4585a32b36006400482a50026002c0604013800a0184327400b8726006c001959b000e5a2c2d180190012026c0ff82a500261594002800b1a4e01b401980208027000400280ab027d002e00380050a26149c00b80010006010c00985470156002a009c001000a000c2b2918d1c7a42dc03490348013)) (q (ReplayFast.packedGroup 2 0x15940068019009a5b5a000c00f00160004002817f03720062007c00b00020014027800b0026002400380030aca003400b804500d6001c009800b00061594006801700021994359801b001e0b8c1278160801f000c2b2800b0026001400782971a9d006e00382210191003e001856500260014005800f0012) (q (ReplayFast.packedGroup 1 0xc00080110aca016409a803a8003000400280348003001c00280030012004c005800f000215940068017003201ac00a8009001e004c00580030002) (ReplayFast.packedGroup 0 0x38047000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31848 : (runProg 6 (evenMask 217) (s31848,get4 s31848 0) p31848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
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
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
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
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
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
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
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
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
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
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h60 h62 h64 h70 h78 h80 h87 h90 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31848 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3263,Z7424,(R u1 Z3 1)⟩,⟨Z990,Z4798,Z990,Z990⟩,⟨Z1513,Z5993,Z1513,Z1513⟩,⟨(R Z2294 u124 124),(R (R Z6970 u64 64) u70 70),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z174,Z3572,Z7568,Z174⟩,⟨Z1101,(R (R Z5039 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1636,(R Z6400 u64 64),Z1636,Z1636⟩,⟨(R u49 Z2526 49),Z7086,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z372,Z3826,Z7671,Z372⟩,⟨Z1220,(R Z5329 u87 87),Z1220,Z1220⟩,⟨Z1881,Z6736,Z1881,Z1881⟩,⟨(R u62 Z2736 62),Z7227,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z618,(R Z4374 u87 87),Z7783,Z618⟩,⟨Z1383,(R (R Z5660 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u102 Z2087 102),(R Z6886 u70 70),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2890,(R (R Z7340 u16 16) u80 80),Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3337,Z7449,(R u65 Z30 65)⟩,⟨Z1006,(R (R Z4856 u60 60) u124 124),Z1006,Z1006⟩,⟨(R u62 (R u26 Z1537 26) 62),(R Z6064 u70 70),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u109 Z2327 109),(R Z6993 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z193,Z3619,Z7591,Z193⟩,⟨Z1122,(R Z5208 u87 87),Z1122,Z1122⟩,⟨Z1669,Z6520,Z1669,Z1669⟩,⟨(R u49 Z2576 49),Z7119,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3880,Z7688,(R u65 Z446 65)⟩,⟨(R Z1248 u87 87),(R (R Z5409 u60 60) u124 124),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u102 Z1972 102),(R (R Z6770 u16 16) u80 80),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2797,Z7263,Z2797,Z2797⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),Z4538,Z7834,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨Z1408,(R (R Z5722 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2175,(R Z6911 u70 70),Z2175,Z2175⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z7358 u16 16) u80 80),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3432,(R Z7482 u64 64),(R u65 Z65 65)⟩,⟨Z1031,(R Z4923 u87 87),Z1031,Z1031⟩,⟨Z1582,(R Z6230 u64 64),Z1582,Z1582⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7015 u64 64) u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3713,Z7618,(R (R Z272 u14 14) u38 38)⟩,⟨Z1149,Z5248,Z1149,Z1149⟩,⟨(R u102 Z1770 102),(R Z6598 u64 64),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R Z2650 u60 60),(R Z7166 u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u43 Z519 43),Z4074,Z7728,(R u43 Z519 43)⟩,⟨(R u26 Z1308 26),Z5490,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2029,Z6801,Z2029,Z2029⟩,⟨Z2841,(R (R Z7302 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4684 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1445,(R (R Z5776 u60 60) u124 124),Z1445,Z1445⟩,⟨(R u43 Z2222 43),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7379 u16 16) u80 80),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3500,Z7522,(R u65 Z128 65)⟩,⟨Z1065,(R (R Z4963 u60 60) u124 124),Z1065,Z1065⟩,⟨Z1605,Z6304,Z1605,Z1605⟩,⟨(R u113 Z2509 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3765,Z7647,(R Z347 u87 87)⟩,⟨Z1167,Z5279,Z1167,Z1167⟩,⟨Z1852,(R Z6718 u70 70),Z1852,Z1852⟩,⟨(R Z2680 u124 124),(R (R Z7186 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4238,Z7759,(R Z587 u16 16)⟩,⟨(R u26 Z1324 26),(R (R (R Z5548 u60 60) u87 87) u124 124),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2066,Z6846,Z2066,Z2066⟩,⟨Z2872,(R (R Z7324 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R Z934 u90 90),Z4741,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1488,Z5842,Z1488,Z1488⟩,⟨(R u107 Z2239 107),(R Z6949 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3234 u64 64),(R (R (R Z7396 u16 16) u64 64) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3310,Z7429,(R u1 Z18 1)⟩,⟨Z994,(R Z4814 u87 87),Z994,Z994⟩,⟨Z1517,(R Z6026 u64 64),Z1517,Z1517⟩,⟨(R u45 Z2309 45),(R Z6975 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z178,Z3591,Z7573,Z178⟩,⟨Z1105,(R (R Z5051 u60 60) u124 124),Z1105,Z1105⟩,⟨(R (R Z1649 u16 16) u64 64),Z6452,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),Z7101,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z389,Z3831,Z7675,Z389⟩,⟨Z1224,Z5352,Z1224,Z1224⟩,⟨Z1886,Z6743,Z1886,Z1886⟩,⟨(R Z2757 u38 38),(R Z7237 u64 64),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R Z4410 u60 60) u87 87) u124 124),(R Z7796 u64 64),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1389,(R (R Z5677 u60 60) u124 124),Z1389,Z1389⟩,⟨(R u102 Z2091 102),(R Z6892 u70 70),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨(R u113 Z2921 113),(R (R Z7344 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z35,Z3357,Z7455,Z35⟩,⟨Z1016,Z4863,Z1016,Z1016⟩,⟨(R u78 Z1559 78),(R Z6072 u70 70),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6998 u70 70),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u1 Z206 1),Z3635,(R Z7596 u64 64),(R u1 Z206 1)⟩,⟨Z1128,Z5215,Z1128,Z1128⟩,⟨(R Z1675 u80 80),(R Z6530 u64 64),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2603 113),Z7139,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u26 Z469 26),Z3884,Z7695,(R u26 Z469 26)⟩,⟨Z1254,(R (R (R Z5428 u60 60) u87 87) u124 124),Z1254,Z1254⟩,⟨(R (R u102 (R Z1993 u70 70) 102) u110 110),(R (R Z6774 u16 16) u80 80),(R (R u102 (R Z1993 u70 70) 102) u110 110),(R (R u102 (R Z1993 u70 70) 102) u110 110)⟩,⟨Z2816,(R Z7282 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4544 u60 60) u124 124),(R Z7841 u64 64),(R Z746 u16 16)⟩,⟨Z1412,Z5746,Z1412,Z1412⟩,⟨Z2196,(R (R (R Z6917 u16 16) u70 70) u80 80),Z2196,Z2196⟩,⟨(R u43 Z3015 43),(R (R Z7362 u16 16) u80 80),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3460,(R Z7488 u64 64),(R Z87 u70 70)⟩,⟨Z1035,Z4931,Z1035,Z1035⟩,⟨Z1586,(R (R Z6242 u16 16) u80 80),Z1586,Z1586⟩,⟨(R Z2482 u110 110),(R Z7022 u70 70),(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨Z309,Z3733,Z7624,Z309⟩,⟨Z1153,Z5258,Z1153,Z1153⟩,⟨(R u102 Z1776 102),(R Z6652 u64 64),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R Z2654 u60 60),(R Z7172 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4109 u60 60) u124 124),(R Z7732 u64 64),(R u107 Z545 107)⟩,⟨(R u26 Z1312 26),(R (R Z5500 u60 60) u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2043,(R Z6817 u64 64),Z2043,Z2043⟩,⟨Z2847,(R (R Z7307 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4698 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5785,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2226 107),(R Z6934 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3147 109),(R (R Z7384 u16 16) u80 80),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z155,Z3519,Z7529,Z155⟩,⟨Z1077,(R (R (R Z4976 u60 60) u87 87) u124 124),Z1077,Z1077⟩,⟨Z1614,Z6312,Z1614,Z1614⟩,⟨(R u113 Z2513 113),(R (R Z7059 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3793,(R Z7651 u64 64),(R Z351 u87 87)⟩,⟨Z1206,Z5284,Z1206,Z1206⟩,⟨Z1859,(R Z6723 u70 70),Z1859,Z1859⟩,⟨(R u49 Z2694 49),Z7192,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z591 u16 16),Z4266,(R Z7765 u64 64),(R Z591 u16 16)⟩,⟨(R u26 Z1328 26),(R Z5566 u87 87),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R Z2073 u38 38),Z6850,(R Z2073 u38 38),(R Z2073 u38 38)⟩,⟨Z2877,(R (R Z7328 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z958,Z4769,Z958,Z958⟩,⟨Z1494,Z5849,Z1494,Z1494⟩,⟨(R u43 Z2243 43),(R (R Z6958 u64 64) u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3238,Z7406,Z3238,Z3238⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3314 u126 126),Z7434,(R u65 Z22 65)⟩,⟨Z998,Z4838,Z998,Z998⟩,⟨Z1521,(R Z6042 u70 70),Z1521,Z1521⟩,⟨(R u109 Z2319 109),(R Z6979 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z184,Z3609,Z7578,Z184⟩,⟨Z1109,Z5196,Z1109,Z1109⟩,⟨Z1653,Z6470,Z1653,Z1653⟩,⟨(R u113 Z2552 113),Z7105,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z402 u70 70),Z3868,Z7679,(R Z402 u70 70)⟩,⟨Z1240,(R (R Z5370 u60 60) u124 124),Z1240,Z1240⟩,⟨Z1890,Z6751,Z1890,Z1890⟩,⟨(R u102 Z2772 102),Z7246,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u109 Z657 109),Z4470,(R Z7816 u64 64),(R u109 Z657 109)⟩,⟨Z1393,Z5701,Z1393,Z1393⟩,⟨Z2095,(R Z6897 u70 70),Z2095,Z2095⟩,⟨(R u113 Z2937 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,Z7459,(R u1 Z39 1)⟩,⟨Z1021,(R (R Z4886 u60 60) u124 124),Z1021,Z1021⟩,⟨Z1574,(R Z6084 u70 70),Z1574,Z1574⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7002 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3683,Z7601,(R u65 Z233 65)⟩,⟨Z1136,(R Z5223 u87 87),Z1136,Z1136⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6562,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2613 113),Z7146,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z489,Z4002,Z7702,Z489⟩,⟨Z1292,Z5455,Z1292,Z1292⟩,⟨Z2003,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2003,Z2003⟩,⟨Z2830,(R Z7292 u64 64),Z2830,Z2830⟩⟩,⟨⟨Z750,(R (R Z4579 u60 60) u124 124),(R Z7847 u64 64),Z750⟩,⟨(R u26 Z1416 26),Z5754,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R Z2203 u110 110),(R (R (R Z6921 u16 16) u70 70) u80 80),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u107 Z3037 107),(R (R Z7366 u16 16) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,(R Z7500 u64 64),(R u1 Z100 1)⟩,⟨Z1040,Z4942,Z1040,Z1040⟩,⟨Z1590,(R (R Z6250 u16 16) u80 80),Z1590,Z1590⟩,⟨(R Z2486 u80 80),(R (R Z7026 u64 64) u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z323,Z3756,(R Z7629 u64 64),Z323⟩,⟨Z1159,(R (R Z5265 u60 60) u124 124),Z1159,Z1159⟩,⟨(R u107 Z1818 107),(R Z6698 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2667,(R (R Z7177 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u107 Z554 107),Z4118,(R Z7740 u64 64),(R u107 Z554 107)⟩,⟨(R u26 Z1316 26),(R Z5522 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2048,Z6824,Z2048,Z2048⟩,⟨Z2856,(R (R Z7314 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z4712 u60 60) u124 124),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5801,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2230 107),(R Z6939 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z3176 62),(R (R Z7388 u16 16) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨Z161,Z3525,(R Z7538 u64 64),Z161⟩,⟨Z1093,Z5002,Z1093,Z1093⟩,⟨Z1621,Z6334,Z1621,Z1621⟩,⟨(R u113 Z2517 113),(R (R Z7065 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z356,Z3800,Z7655,Z356⟩,⟨Z1211,Z5298,Z1211,Z1211⟩,⟨Z1867,(R Z6727 u70 70),Z1867,Z1867⟩,⟨(R u113 Z2714 113),(R Z7201 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z607,(R Z4314 u87 87),Z7772,Z607⟩,⟨(R u26 Z1333 26),(R (R (R Z5574 u60 60) u87 87) u124 124),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u102 Z2078 102),(R Z6862 u64 64),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2881,(R (R Z7332 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨Z971,Z4774,Z971,Z971⟩,⟨Z1499,Z5859,Z1499,Z1499⟩,⟨(R u43 Z2249 43),(R Z6962 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3244,Z7414,Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,(R Z7443 u64 64),(R u65 Z26 65)⟩,⟨Z1002,(R (R Z4846 u60 60) u124 124),Z1002,Z1002⟩,⟨(R u62 Z1528 62),(R Z6052 u70 70),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u109 Z2323 109),(R Z6988 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z189,Z3615,Z7586,Z189⟩,⟨Z1113,Z5202,Z1113,Z1113⟩,⟨Z1660,Z6494,Z1660,Z1660⟩,⟨(R u113 Z2556 113),Z7113,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3876,Z7683,(R u1 Z414 1)⟩,⟨Z1244,(R (R Z5379 u60 60) u124 124),Z1244,Z1244⟩,⟨(R u109 Z1930 109),(R (R Z6766 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2782 u126 126),Z7253,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4504 u60 60) u124 124),(R Z7829 u64 64),(R u109 Z664 109)⟩,⟨Z1398,Z5712,Z1398,Z1398⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6904 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u62 (R u26 Z2964 26) 62),(R (R Z7354 u16 16) u80 80),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3392,(R Z7473 u64 64),(R u1 Z44 1)⟩,⟨Z1027,Z4900,Z1027,Z1027⟩,⟨Z1578,(R Z6166 u64 64),Z1578,Z1578⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7006 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z268 u14 14),Z3696,Z7608,(R Z268 u14 14)⟩,⟨(R Z1144 u70 70),(R Z5230 u87 87),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R Z1754 u38 38),Z6574,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2626,Z7160,Z2626,Z2626⟩⟩,⟨⟨Z500,(R (R Z4040 u60 60) u124 124),Z7710,Z500⟩,⟨(R Z1302 u90 90),Z5463,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2018,Z6788,Z2018,Z2018⟩,⟨(R Z2837 u87 87),(R (R Z7297 u16 16) u80 80),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4664 u60 60) u124 124),(R Z7852 u64 64),(R Z774 u80 80)⟩,⟨(R u26 Z1425 26),Z5769,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2213 43),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3045 107),(R (R Z7373 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,(R Z7511 u64 64),(R u65 Z118 65)⟩,⟨Z1045,Z4955,Z1045,Z1045⟩,⟨Z1599,(R (R Z6264 u16 16) u80 80),Z1599,Z1599⟩,⟨(R u49 Z2505 49),(R Z7032 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z333,Z3761,Z7639,Z333⟩,⟨Z1163,Z5273,Z1163,Z1163⟩,⟨Z1833,(R Z6713 u70 70),Z1833,Z1833⟩,⟨(R Z2676 u124 124),(R (R Z7182 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z559,Z4206,Z7752,Z559⟩,⟨(R u26 Z1320 26),(R (R (R Z5539 u60 60) u87 87) u124 124),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2056,(R Z6838 u64 64),Z2056,Z2056⟩,⟨Z2868,(R (R Z7320 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R Z930 u90 90),Z4734,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1471,Z5813,Z1471,Z1471⟩,⟨(R u107 Z2235 107),(R Z6943 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 Z3183 62),(R (R Z7392 u16 16) u80 80),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨Z166,Z3547,(R Z7560 u64 64),Z166⟩,⟨Z1097,(R (R Z5018 u60 60) u124 124),Z1097,Z1097⟩,⟨Z1625,Z6344,Z1625,Z1625⟩,⟨Z2522,Z7073,Z2522,Z2522⟩⟩,⟨⟨Z363,Z3816,(R Z7659 u64 64),Z363⟩,⟨Z1216,Z5309,Z1216,Z1216⟩,⟨Z1876,(R (R Z6732 u16 16) u80 80),Z1876,Z1876⟩,⟨(R u113 Z2725 113),Z7217,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4342,Z7777,(R Z614 u80 80)⟩,⟨Z1365,(R (R (R Z5581 u60 60) u87 87) u124 124),Z1365,Z1365⟩,⟨Z2082,(R Z6877 u64 64),Z2082,Z2082⟩,⟨Z2885,(R (R Z7336 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R Z984 u87 87),(R Z4785 u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1506,(R (R Z5870 u60 60) u124 124),Z1506,Z1506⟩,⟨(R u107 Z2272 107),(R Z6966 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3258,Z7420,Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3298,Z7425,(R u1 Z4 1)⟩,⟨Z991,Z4801,Z991,Z991⟩,⟨Z1514,Z5994,Z1514,Z1514⟩,⟨(R u45 Z2299 45),(R Z6971 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z175,Z3574,Z7569,Z175⟩,⟨Z1102,Z5043,Z1102,Z1102⟩,⟨(R Z1646 u16 16),Z6404,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2528 49),Z7090,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3827,(R Z7672 u64 64),(R Z378 u16 16)⟩,⟨Z1221,(R Z5330 u87 87),Z1221,Z1221⟩,⟨Z1882,Z6739,Z1882,Z1882⟩,⟨(R u62 Z2745 62),Z7228,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4378 u87 87),(R Z7786 u64 64),(R u45 Z631 45)⟩,⟨Z1385,Z5662,Z1385,Z1385⟩,⟨(R u102 Z2088 102),(R Z6888 u70 70),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2891,(R (R Z7341 u16 16) u80 80),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3339,Z7451,(R u65 Z31 65)⟩,⟨Z1007,Z4858,Z1007,Z1007⟩,⟨Z1547,(R Z6066 u70 70),Z1547,Z1547⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6994 u70 70),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨Z194,Z3620,Z7592,Z194⟩,⟨Z1123,Z5210,Z1123,Z1123⟩,⟨(R Z1672 u80 80),Z6522,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u49 Z2579 49),(R Z7127 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3881,Z7689,(R u65 Z449 65)⟩,⟨(R Z1249 u87 87),(R (R Z5416 u60 60) u124 124),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u102 Z1975 102),(R (R Z6771 u16 16) u80 80),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2807,(R Z7264 u64 64),Z2807,Z2807⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R Z4541 u60 60) u124 124),(R Z7836 u64 64),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1409,(R (R Z5735 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2176,(R Z6913 u70 70),Z2176,Z2176⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7359 u16 16) u80 80),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3433,Z7484,(R u65 Z69 65)⟩,⟨Z1032,Z4926,Z1032,Z1032⟩,⟨Z1583,(R Z6232 u64 64),Z1583,Z1583⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7016 u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),Z3715,Z7619,(R (R Z273 u14 14) u38 38)⟩,⟨Z1150,Z5253,Z1150,Z1150⟩,⟨Z1772,Z6624,Z1772,Z1772⟩,⟨Z2651,Z7167,Z2651,Z2651⟩⟩,⟨⟨(R u43 Z522 43),Z4086,(R Z7729 u64 64),(R u43 Z522 43)⟩,⟨(R u26 Z1309 26),(R (R Z5491 u60 60) u124 124),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2032,(R Z6805 u64 64),Z2032,Z2032⟩,⟨Z2843,(R (R Z7303 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4690,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1447,Z5779,Z1447,Z1447⟩,⟨(R u43 Z2223 43),(R (R (R Z6930 u16 16) u70 70) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u45 Z3121 45),(R (R Z7381 u16 16) u80 80),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3501,Z7526,(R u65 Z130 65)⟩,⟨Z1067,Z4965,Z1067,Z1067⟩,⟨Z1608,Z6306,Z1608,Z1608⟩,⟨(R u113 Z2510 113),(R (R Z7054 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z348,Z3767,Z7648,Z348⟩,⟨Z1201,Z5280,Z1201,Z1201⟩,⟨Z1853,(R Z6719 u70 70),Z1853,Z1853⟩,⟨(R u49 Z2682 49),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4242 u60 60) u124 124),Z7761,(R Z588 u16 16)⟩,⟨(R u26 Z1325 26),(R Z5550 u87 87),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2067,(R Z6847 u64 64),Z2067,Z2067⟩,⟨Z2874,(R (R Z7325 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨Z941,Z4742,Z941,Z941⟩,⟨Z1489,(R (R Z5844 u60 60) u124 124),Z1489,Z1489⟩,⟨(R u107 Z2240 107),(R Z6950 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3235 u64 64),(R (R (R Z7397 u16 16) u64 64) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3311 u124 124) u126 126),Z7430,(R u65 Z19 65)⟩,⟨Z995,(R Z4816 u87 87),Z995,Z995⟩,⟨Z1518,(R Z6028 u64 64),Z1518,Z1518⟩,⟨(R u45 Z2310 45),(R Z6976 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z179,Z3593,Z7574,Z179⟩,⟨Z1106,Z5053,Z1106,Z1106⟩,⟨(R (R Z1650 u16 16) u64 64),Z6456,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),Z7102,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z398,Z3854,Z7676,Z398⟩,⟨Z1227,(R (R Z5360 u60 60) u124 124),Z1227,Z1227⟩,⟨Z1887,Z6744,Z1887,Z1887⟩,⟨(R u102 Z2763 102),Z7238,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z4411 u60 60) u87 87) u124 124),(R Z7802 u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1390,Z5679,Z1390,Z1390⟩,⟨Z2092,(R Z6893 u70 70),Z2092,Z2092⟩,⟨(R u113 Z2924 113),(R (R Z7345 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3359,Z7456,(R u1 Z36 1)⟩,⟨Z1017,(R (R Z4865 u60 60) u124 124),Z1017,Z1017⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z6074 u70 70),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6999 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3641,Z7598,(R u1 Z207 1)⟩,⟨Z1130,Z5218,Z1130,Z1130⟩,⟨(R Z1676 u80 80),(R Z6532 u64 64),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2604 113),Z7140,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u26 Z475 26),Z3885,(R Z7696 u64 64),(R u26 Z475 26)⟩,⟨(R u26 Z1255 26),Z5443,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R (R u102 (R Z1994 u70 70) 102) u110 110),(R (R Z6775 u16 16) u80 80),(R (R u102 (R Z1994 u70 70) 102) u110 110),(R (R u102 (R Z1994 u70 70) 102) u110 110)⟩,⟨Z2818,(R Z7286 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R Z747 u16 16),Z4550,(R Z7842 u64 64),(R Z747 u16 16)⟩,⟨Z1413,(R (R Z5747 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2197,(R (R (R Z6918 u16 16) u70 70) u80 80),Z2197,Z2197⟩,⟨(R u43 Z3016 43),(R (R Z7363 u16 16) u80 80),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨Z88,Z3462,Z7489,Z88⟩,⟨Z1036,Z4932,Z1036,Z1036⟩,⟨Z1587,(R (R Z6244 u16 16) u80 80),Z1587,Z1587⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z7023 u70 70),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z310,Z3735,(R Z7626 u64 64),Z310⟩,⟨Z1154,Z5262,Z1154,Z1154⟩,⟨Z1781,(R Z6672 u64 64),Z1781,Z1781⟩,⟨Z2660,(R (R Z7173 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4110 u60 60) u124 124),Z7733,(R u107 Z547 107)⟩,⟨(R u26 Z1313 26),(R (R Z5503 u60 60) u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2044,Z6819,Z2044,Z2044⟩,⟨Z2850,(R (R Z7308 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4699 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5787 u60 60) u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2227 107),(R Z6935 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3150 109),(R (R Z7385 u16 16) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z158,Z3521,(R Z7530 u64 64),Z158⟩,⟨(R Z1089 u87 87),(R Z4978 u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1617,Z6314,Z1617,Z1617⟩,⟨(R u113 Z2514 113),(R (R Z7060 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3794,Z7652,(R Z352 u87 87)⟩,⟨Z1208,Z5293,Z1208,Z1208⟩,⟨Z1862,(R Z6724 u70 70),Z1862,Z1862⟩,⟨(R u113 Z2708 113),Z7193,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z593,(R (R Z4302 u60 60) u124 124),(R Z7768 u64 64),Z593⟩,⟨(R u26 Z1329 26),(R Z5567 u87 87),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨(R Z2075 u38 38),Z6851,(R Z2075 u38 38),(R Z2075 u38 38)⟩,⟨Z2878,(R (R Z7329 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z959,(R Z4770 u87 87),Z959,Z959⟩,⟨Z1496,(R (R Z5851 u60 60) u124 124),Z1496,Z1496⟩,⟨(R u43 Z2244 43),(R Z6959 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3239,(R Z7410 u64 64),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3315 u124 124),Z7435,(R u65 Z23 65)⟩,⟨Z999,Z4839,Z999,Z999⟩,⟨(R u62 Z1523 62),(R Z6044 u70 70),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u109 Z2320 109),(R Z6980 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z185,Z3610,Z7579,Z185⟩,⟨Z1110,Z5197,Z1110,Z1110⟩,⟨Z1655,Z6472,Z1655,Z1655⟩,⟨(R u113 Z2553 113),Z7109,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3873,Z7680,(R (R Z403 u70 70) u80 80)⟩,⟨Z1241,Z5372,Z1241,Z1241⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z6763 u64 64),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2773,(R Z7247 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u109 Z659 109),Z4486,(R Z7817 u64 64),(R u109 Z659 109)⟩,⟨Z1394,(R (R Z5702 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2100,(R Z6898 u70 70),Z2100,Z2100⟩,⟨Z2942,(R (R Z7351 u16 16) u80 80),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3378,(R Z7460 u64 64),(R u1 Z40 1)⟩,⟨Z1022,(R (R Z4891 u60 60) u124 124),Z1022,Z1022⟩,⟨Z1575,(R Z6094 u70 70),Z1575,Z1575⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7003 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3684,Z7602,(R u65 Z237 65)⟩,⟨Z1139,(R Z5224 u87 87),Z1139,Z1139⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6564,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2614 113),(R Z7151 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4037 u60 60) u124 124),Z7703,(R u78 Z492 78)⟩,⟨Z1293,Z5457,Z1293,Z1293⟩,⟨Z2006,Z6779,Z2006,Z2006⟩,⟨Z2834,(R (R Z7294 u16 16) u80 80),Z2834,Z2834⟩⟩,⟨⟨Z764,(R (R Z4580 u60 60) u124 124),(R Z7848 u64 64),Z764⟩,⟨Z1419,Z5756,Z1419,Z1419⟩,⟨(R Z2204 u110 110),(R (R (R Z6922 u16 16) u70 70) u80 80),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u107 Z3041 107),(R (R Z7368 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,Z7502,(R u65 Z115 65)⟩,⟨Z1041,(R (R Z4949 u60 60) u124 124),Z1041,Z1041⟩,⟨Z1591,(R (R Z6252 u16 16) u80 80),Z1591,Z1591⟩,⟨(R u49 Z2490 49),(R Z7027 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z328,Z3758,(R Z7632 u64 64),Z328⟩,⟨Z1160,Z5267,Z1160,Z1160⟩,⟨(R u107 Z1819 107),(R Z6708 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2670,(R (R Z7178 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u107 Z556 107),Z4194,Z7746,(R u107 Z556 107)⟩,⟨(R u26 Z1317 26),(R Z5527 u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2049,Z6825,Z2049,Z2049⟩,⟨Z2859,(R (R Z7316 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z906,Z4718,Z906,Z906⟩,⟨Z1466,(R (R Z5804 u60 60) u124 124),Z1466,Z1466⟩,⟨(R u107 Z2232 107),(R Z6940 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u62 Z3180 62) u64 64),(R (R Z7389 u16 16) u80 80),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩⟩,⟨⟨⟨Z162,Z3528,(R Z7545 u64 64),Z162⟩,⟨(R Z1094 u87 87),(R (R Z5009 u60 60) u124 124),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1622 u87 87),Z6336,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2518 113),(R (R Z7066 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z357,Z3810,Z7656,Z357⟩,⟨Z1212,(R (R Z5300 u60 60) u124 124),Z1212,Z1212⟩,⟨Z1870,(R Z6728 u70 70),Z1870,Z1870⟩,⟨(R u113 Z2718 113),(R Z7214 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z611,Z4322,Z7774,Z611⟩,⟨Z1360,(R Z5576 u87 87),Z1360,Z1360⟩,⟨(R u102 Z2079 102),(R Z6868 u64 64),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2882,(R (R Z7333 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z972,Z4779,Z972,Z972⟩,⟨Z1500,(R (R Z5861 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u43 Z2251 43),(R Z6963 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3246,Z7417,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3322,Z7444,(R u65 Z27 65)⟩,⟨Z1003,Z4848,Z1003,Z1003⟩,⟨(R u26 Z1530 26),(R Z6054 u70 70),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2324 109),(R Z6990 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z190,Z3616,(R Z7587 u64 64),Z190⟩,⟨Z1114,Z5203,Z1114,Z1114⟩,⟨Z1662,Z6496,Z1662,Z1662⟩,⟨(R u113 Z2557 113),Z7114,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3877,(R Z7684 u64 64),(R u65 Z434 65)⟩,⟨Z1245,Z5384,Z1245,Z1245⟩,⟨(R u109 Z1931 109),(R (R Z6767 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2787,Z7255,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z703 78),Z4510,(R Z7831 u64 64),(R u78 Z703 78)⟩,⟨Z1403,Z5713,Z1403,Z1403⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6905 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R (R Z7355 u16 16) u80 80),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3394,Z7476,(R u1 Z45 1)⟩,⟨Z1028,(R (R Z4902 u60 60) u124 124),Z1028,Z1028⟩,⟨Z1579,(R (R Z6170 u16 16) u80 80),Z1579,Z1579⟩,⟨Z2435,(R (R Z7008 u64 64) u70 70),Z2435,Z2435⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3707,(R Z7611 u64 64),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z1145 u70 70),(R (R (R Z5232 u60 60) u87 87) u124 124),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1755,Z6576,Z1755,Z1755⟩,⟨Z2634,(R Z7162 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u78 Z503 78),Z4054,(R Z7711 u64 64),(R u78 Z503 78)⟩,⟨(R Z1304 u90 90),(R (R Z5470 u60 60) u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2020,(R Z6792 u64 64),Z2020,Z2020⟩,⟨(R Z2838 u87 87),(R (R Z7298 u16 16) u80 80),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4681 u60 60) u124 124),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u26 Z1427 26),Z5770,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2214 43),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3047 u124 124),(R (R Z7375 u16 16) u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3495,Z7512,(R u65 Z125 65)⟩,⟨Z1046,Z4957,Z1046,Z1046⟩,⟨Z1601,(R (R Z6280 u16 16) u80 80),Z1601,Z1601⟩,⟨(R u113 Z2506 113),(R (R Z7033 u64 64) u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z335,Z3762,Z7641,Z335⟩,⟨Z1164,(R (R Z5274 u60 60) u124 124),Z1164,Z1164⟩,⟨Z1837,(R Z6714 u70 70),Z1837,Z1837⟩,⟨Z2677,(R (R Z7183 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z565,Z4208,(R Z7753 u64 64),Z565⟩,⟨(R u26 Z1321 26),(R Z5541 u87 87),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2057,Z6843,Z2057,Z2057⟩,⟨Z2869,(R (R Z7321 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R Z931 u90 90),Z4736,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1477,(R (R Z5815 u60 60) u124 124),Z1477,Z1477⟩,⟨(R u107 Z2236 107),(R Z6944 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u62 Z3184 62) u64 64),(R (R Z7393 u16 16) u80 80),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩⟩,⟨⟨⟨Z167,Z3566,(R Z7563 u64 64),Z167⟩,⟨Z1098,Z5022,Z1098,Z1098⟩,⟨Z1626,(R Z6346 u64 64),Z1626,Z1626⟩,⟨(R u49 Z2523 49),Z7076,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z365,Z3817,Z7665,Z365⟩,⟨Z1217,(R (R Z5311 u60 60) u124 124),Z1217,Z1217⟩,⟨Z1877,Z6733,Z1877,Z1877⟩,⟨(R u113 Z2726 113),Z7223,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z615,Z4354,Z7779,Z615⟩,⟨Z1371,(R (R (R Z5585 u60 60) u87 87) u124 124),Z1371,Z1371⟩,⟨Z2084,(R Z6880 u64 64),Z2084,Z2084⟩,⟨Z2886,(R (R Z7337 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨(R Z985 u87 87),Z4790,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1507,(R Z5954 u70 70),Z1507,Z1507⟩,⟨(R u107 Z2273 107),(R Z6967 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3260,Z7421,Z3260,Z3260⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3299,Z7426,(R u1 Z8 1)⟩,⟨Z992,Z4802,Z992,Z992⟩,⟨Z1515,Z5996,Z1515,Z1515⟩,⟨(R u45 Z2300 45),(R Z6972 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z176,Z3575,Z7571,Z176⟩,⟨Z1103,(R (R Z5044 u60 60) u124 124),Z1103,Z1103⟩,⟨(R Z1647 u64 64),Z6416,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2529 49),Z7097,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z385,Z3829,Z7673,Z385⟩,⟨Z1222,(R (R (R Z5337 u60 60) u87 87) u124 124),Z1222,Z1222⟩,⟨Z1884,Z6740,Z1884,Z1884⟩,⟨(R u62 Z2749 62),Z7234,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4406 u87 87),(R Z7790 u64 64),(R u45 Z633 45)⟩,⟨Z1387,(R (R Z5669 u60 60) u124 124),Z1387,Z1387⟩,⟨(R u102 Z2089 102),(R Z6889 u70 70),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2892,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R Z7452 u64 64),(R u65 Z32 65)⟩,⟨Z1008,Z4859,Z1008,Z1008⟩,⟨(R u78 Z1548 78),(R Z6068 u70 70),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2330 45),(R Z6996 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3632,Z7593,(R u1 Z195 1)⟩,⟨Z1125,Z5211,Z1125,Z1125⟩,⟨Z1673,Z6526,Z1673,Z1673⟩,⟨(R u49 Z2588 49),(R Z7136 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z455,Z3882,Z7690,Z455⟩,⟨(R Z1251 u87 87),(R Z5419 u87 87),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u102 Z1981 102),(R (R Z6772 u16 16) u80 80),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2809,(R Z7271 u64 64),Z2809,Z2809⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R (R Z4542 u60 60) u124 124),Z7837,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨Z1410,(R (R Z5740 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2177,(R Z6915 u70 70),Z2177,Z2177⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7360 u16 16) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3434,(R Z7485 u64 64),(R u65 Z70 65)⟩,⟨Z1033,Z4927,Z1033,Z1033⟩,⟨Z1584,(R (R Z6234 u16 16) u80 80),Z1584,Z1584⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7018 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z300,Z3719,Z7620,Z300⟩,⟨Z1151,(R (R Z5255 u60 60) u124 124),Z1151,Z1151⟩,⟨(R u102 Z1774 102),(R Z6628 u64 64),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R Z2652 u60 60),Z7168,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u43 Z531 43),Z4098,Z7730,(R u43 Z531 43)⟩,⟨(R u26 Z1310 26),(R (R Z5496 u60 60) u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2035,Z6808,Z2035,Z2035⟩,⟨Z2844,(R (R Z7305 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4692,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1456,(R (R Z5780 u60 60) u124 124),Z1456,Z1456⟩,⟨(R u43 Z2224 43),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3143 109),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z139,Z3506,Z7527,Z139⟩,⟨Z1068,(R Z4969 u87 87),Z1068,Z1068⟩,⟨Z1610,Z6308,Z1610,Z1610⟩,⟨(R u113 Z2511 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3769,Z7649,(R Z349 u87 87)⟩,⟨Z1203,Z5281,Z1203,Z1203⟩,⟨Z1856,(R Z6721 u70 70),Z1856,Z1856⟩,⟨(R u49 Z2687 49),Z7190,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z589,(R (R Z4244 u60 60) u124 124),(R Z7762 u64 64),Z589⟩,⟨(R u26 Z1326 26),(R (R (R Z5556 u60 60) u87 87) u124 124),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2068,Z6848,Z2068,Z2068⟩,⟨Z2875,(R (R Z7326 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z954,Z4744,Z954,Z954⟩,⟨Z1490,Z5846,Z1490,Z1490⟩,⟨(R u107 Z2241 107),(R Z6954 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3236 u64 64),Z7399,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3312 u124 124) u126 126),Z7432,(R u65 Z20 65)⟩,⟨Z996,(R (R (R Z4823 u60 60) u87 87) u124 124),Z996,Z996⟩,⟨Z1519,(R Z6034 u70 70),Z1519,Z1519⟩,⟨(R u45 Z2311 45),(R Z6977 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z180,Z3595,Z7576,Z180⟩,⟨Z1107,(R (R Z5055 u60 60) u124 124),Z1107,Z1107⟩,⟨(R (R Z1651 u16 16) u64 64),Z6458,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),Z7103,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3861,(R Z7677 u64 64),(R (R Z400 u70 70) u80 80)⟩,⟨Z1238,Z5362,Z1238,Z1238⟩,⟨Z1888,Z6745,Z1888,Z1888⟩,⟨Z2764,Z7239,Z2764,Z2764⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z4412 u60 60) u87 87) u124 124),Z7803,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1391,(R (R Z5695 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2093,(R Z6895 u70 70),Z2093,Z2093⟩,⟨(R u113 Z2928 113),(R (R Z7346 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3372,Z7457,(R u1 Z37 1)⟩,⟨Z1018,Z4867,Z1018,Z1018⟩,⟨Z1572,(R Z6076 u70 70),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7000 u64 64) u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3654,Z7599,(R u65 Z231 65)⟩,⟨Z1132,(R (R Z5219 u60 60) u124 124),Z1132,Z1132⟩,⟨(R Z1677 u80 80),Z6540,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2605 113),Z7141,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u26 Z479 26),Z3886,Z7697,(R u26 Z479 26)⟩,⟨(R u26 Z1257 26),Z5445,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R (R u102 (R Z1995 u70 70) 102) u110 110),(R (R Z6776 u16 16) u80 80),(R (R u102 (R Z1995 u70 70) 102) u110 110),(R (R u102 (R Z1995 u70 70) 102) u110 110)⟩,⟨Z2819,Z7288,Z2819,Z2819⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4577 u60 60) u124 124),Z7843,(R Z748 u16 16)⟩,⟨(R u26 Z1414 26),Z5749,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2201,(R (R (R Z6919 u16 16) u70 70) u80 80),Z2201,Z2201⟩,⟨(R u43 Z3018 43),(R (R Z7364 u16 16) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3463,Z7490,(R u1 Z89 1)⟩,⟨Z1037,(R (R Z4934 u60 60) u124 124),Z1037,Z1037⟩,⟨Z1588,(R (R Z6246 u16 16) u80 80),Z1588,Z1588⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z7024 u70 70),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z320,Z3737,Z7627,Z320⟩,⟨Z1155,Z5263,Z1155,Z1155⟩,⟨(R u43 Z1789 43),Z6674,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2661,(R (R Z7175 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4111 u60 60) u124 124),Z7737,(R u107 Z548 107)⟩,⟨(R u26 Z1314 26),(R (R Z5507 u60 60) u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2046,Z6820,Z2046,Z2046⟩,⟨Z2852,(R (R Z7310 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4700 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5798,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2228 107),(R Z6936 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3151 109),(R (R Z7386 u16 16) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z159,Z3522,Z7531,Z159⟩,⟨(R Z1090 u87 87),Z4997,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1619 u87 87),Z6320,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2515 113),(R (R Z7062 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z353,Z3795,Z7653,Z353⟩,⟨Z1209,Z5294,Z1209,Z1209⟩,⟨Z1863,(R Z6725 u70 70),Z1863,Z1863⟩,⟨(R u113 Z2712 113),Z7198,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z599,(R (R Z4304 u60 60) u124 124),Z7769,Z599⟩,⟨(R u26 Z1330 26),(R (R (R Z5569 u60 60) u87 87) u124 124),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u102 Z2076 102),(R Z6855 u64 64),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2879,(R (R Z7330 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z960,Z4772,Z960,Z960⟩,⟨Z1497,(R (R Z5854 u60 60) u124 124),Z1497,Z1497⟩,⟨(R u43 Z2246 43),(R Z6960 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3241,Z7411,Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3316 u124 124) u126 126),Z7440,(R u65 Z24 65)⟩,⟨Z1000,Z4842,Z1000,Z1000⟩,⟨(R u26 Z1524 26),(R Z6046 u70 70),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2321 109),(R (R Z6981 u64 64) u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z186,Z3613,Z7580,Z186⟩,⟨Z1111,Z5198,Z1111,Z1111⟩,⟨Z1656,(R Z6490 u64 64),Z1656,Z1656⟩,⟨(R u113 Z2554 113),Z7111,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3874,(R Z7681 u64 64),(R Z404 u80 80)⟩,⟨Z1242,Z5376,Z1242,Z1242⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z6764 u16 16) u80 80),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u102 Z2776 102),Z7248,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u109 Z660 109),Z4490,(R Z7822 u64 64),(R u109 Z660 109)⟩,⟨Z1395,(R (R Z5706 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z6901 u16 16) u70 70) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2946,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3380,Z7462,(R u1 Z41 1)⟩,⟨Z1023,(R (R Z4895 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1576,(R (R Z6098 u64 64) u70 70),Z1576,Z1576⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7004 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3686,(R Z7604 u64 64),(R u65 Z239 65)⟩,⟨(R Z1142 u70 70),(R Z5225 u87 87),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6566 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2616 113),Z7152,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4038 u60 60) u124 124),(R Z7704 u64 64),(R u78 Z496 78)⟩,⟨Z1299,Z5460,Z1299,Z1299⟩,⟨Z2012,Z6781,Z2012,Z2012⟩,⟨(R Z2835 u87 87),(R (R Z7295 u16 16) u80 80),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4610 u60 60) u124 124),(R Z7850 u64 64),(R Z772 u80 80)⟩,⟨Z1421,Z5757,Z1421,Z1421⟩,⟨(R Z2206 u110 110),(R (R (R Z6923 u16 16) u70 70) u80 80),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u107 Z3042 107),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,Z7507,(R u65 Z116 65)⟩,⟨Z1042,(R Z4952 u87 87),Z1042,Z1042⟩,⟨Z1592,(R (R Z6256 u16 16) u80 80),Z1592,Z1592⟩,⟨(R u49 Z2491 49),(R Z7028 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z330,Z3759,Z7633,Z330⟩,⟨Z1161,Z5270,Z1161,Z1161⟩,⟨(R u107 Z1828 107),(R Z6710 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2673,(R (R Z7179 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u107 Z557 107),Z4196,(R Z7747 u64 64),(R u107 Z557 107)⟩,⟨(R u26 Z1318 26),(R (R (R Z5529 u60 60) u87 87) u124 124),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2054,Z6827,Z2054,Z2054⟩,⟨(R Z2864 u64 64),(R (R Z7317 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z921,(R (R Z4726 u60 60) u124 124),Z921,Z921⟩,⟨Z1467,(R (R Z5808 u60 60) u124 124),Z1467,Z1467⟩,⟨(R u107 Z2233 107),(R Z6941 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u62 Z3181 62) u64 64),(R (R Z7390 u16 16) u80 80),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩⟩,⟨⟨⟨Z164,Z3545,(R Z7551 u64 64),Z164⟩,⟨Z1095,Z5015,Z1095,Z1095⟩,⟨(R Z1623 u87 87),Z6338,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2519 113),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z359,Z3811,Z7657,Z359⟩,⟨Z1214,(R (R Z5304 u60 60) u124 124),Z1214,Z1214⟩,⟨Z1873,(R Z6729 u70 70),Z1873,Z1873⟩,⟨(R u113 Z2719 113),Z7215,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4324,(R Z7775 u64 64),(R Z612 u80 80)⟩,⟨Z1361,(R (R (R Z5578 u60 60) u87 87) u124 124),Z1361,Z1361⟩,⟨Z2080,Z6872,Z2080,Z2080⟩,⟨Z2883,(R (R Z7334 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z982,(R (R Z4781 u60 60) u124 124),Z982,Z982⟩,⟨Z1501,(R (R Z5863 u60 60) u124 124),Z1501,Z1501⟩,⟨(R u107 Z2269 107),(R Z6964 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3250,Z7418,Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3325,Z7445,(R u65 Z28 65)⟩,⟨Z1004,Z4849,Z1004,Z1004⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z6056 u70 70),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u109 Z2325 109),(R (R Z6991 u64 64) u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z191,Z3617,Z7588,Z191⟩,⟨Z1115,(R (R Z5205 u60 60) u124 124),Z1115,Z1115⟩,⟨Z1664,Z6514,Z1664,Z1664⟩,⟨(R u113 Z2558 113),Z7115,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3878,(R Z7686 u64 64),(R u65 Z437 65)⟩,⟨Z1246,Z5398,Z1246,Z1246⟩,⟨(R u109 Z1936 109),(R (R Z6768 u16 16) u80 80),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2795,(R Z7256 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),Z4512,(R Z7832 u64 64),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨Z1404,(R (R Z5714 u60 60) u124 124),Z1404,Z1404⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6906 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7356 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3395,(R Z7478 u64 64),(R u65 Z63 65)⟩,⟨Z1029,Z4921,Z1029,Z1029⟩,⟨Z1580,(R (R Z6172 u16 16) u80 80),Z1580,Z1580⟩,⟨(R Z2456 u64 64),(R Z7010 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z270 u38 38),Z3708,Z7614,(R Z270 u38 38)⟩,⟨(R Z1146 u70 70),(R Z5234 u87 87),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1756 u38 38),Z6582,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2640,Z7163,Z2640,Z2640⟩⟩,⟨⟨(R Z509 u90 90),Z4062,(R Z7722 u64 64),(R Z509 u90 90)⟩,⟨(R Z1305 u90 90),Z5477,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2021,Z6794,Z2021,Z2021⟩,⟨(R Z2839 u87 87),(R (R Z7299 u16 16) u80 80),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z776,(R (R Z4682 u60 60) u124 124),Z776,Z776⟩,⟨Z1430,(R (R Z5771 u60 60) u124 124),Z1430,Z1430⟩,⟨(R u43 Z2217 43),(R (R (R Z6927 u16 16) u70 70) u80 80),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3105,(R (R (R Z7376 u16 16) u64 64) u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,Z7513,(R u65 Z126 65)⟩,⟨Z1063,Z4959,Z1063,Z1063⟩,⟨Z1602,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1602,Z1602⟩,⟨(R u113 Z2507 113),(R (R Z7036 u64 64) u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z341,Z3763,(R Z7642 u64 64),Z341⟩,⟨Z1165,Z5276,Z1165,Z1165⟩,⟨Z1849,(R (R (R Z6715 u16 16) u70 70) u80 80),Z1849,Z1849⟩,⟨(R Z2678 u124 124),(R (R Z7184 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z579,Z4210,Z7757,Z579⟩,⟨(R u26 Z1322 26),(R Z5544 u87 87),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2058,Z6844,Z2058,Z2058⟩,⟨Z2870,(R (R Z7322 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z932,(R Z4737 u87 87),Z932,Z932⟩,⟨Z1484,Z5839,Z1484,Z1484⟩,⟨(R u107 Z2237 107),(R (R Z6945 u64 64) u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3211,(R (R (R Z7394 u16 16) u64 64) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z172,Z3569,(R Z7566 u64 64),Z172⟩,⟨Z1099,(R (R Z5026 u60 60) u124 124),Z1099,Z1099⟩,⟨Z1627,(R Z6348 u64 64),Z1627,Z1627⟩,⟨(R u49 Z2524 49),Z7077,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z366,Z3823,(R Z7666 u64 64),Z366⟩,⟨Z1218,(R (R Z5324 u60 60) u124 124),Z1218,Z1218⟩,⟨Z1878,Z6734,Z1878,Z1878⟩,⟨Z2731,Z7225,Z2731,Z2731⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4358 u60 60) u124 124),(R Z7781 u64 64),(R Z616 u80 80)⟩,⟨Z1381,Z5653,Z1381,Z1381⟩,⟨Z2085,(R Z6883 u64 64),Z2085,Z2085⟩,⟨Z2888,(R (R Z7338 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨(R Z988 u87 87),Z4792,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1509,(R Z5956 u70 70),Z1509,Z1509⟩,⟨(R u107 Z2275 107),(R Z6968 u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3261,(R Z7422 u64 64),Z3261,Z3261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3300,Z7428,(R u1 Z11 1)⟩,⟨Z993,(R (R Z4810 u60 60) u124 124),Z993,Z993⟩,⟨Z1516,Z6014,Z1516,Z1516⟩,⟨(R u45 Z2301 45),(R Z6973 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z177,Z3589,Z7572,Z177⟩,⟨Z1104,(R (R Z5048 u60 60) u124 124),Z1104,Z1104⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6448 u64 64),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),Z7098,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z386,Z3830,Z7674,Z386⟩,⟨Z1223,(R Z5339 u87 87),Z1223,Z1223⟩,⟨Z1885,Z6742,Z1885,Z1885⟩,⟨(R u62 Z2752 62),Z7236,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4409 u60 60) u87 87) u124 124),(R Z7795 u64 64),(R u45 Z634 45)⟩,⟨Z1388,Z5671,Z1388,Z1388⟩,⟨(R u102 Z2090 102),(R Z6891 u70 70),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2893,(R (R Z7343 u16 16) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3353,Z7453,(R u65 Z34 65)⟩,⟨Z1009,Z4861,Z1009,Z1009⟩,⟨(R u78 Z1553 78),(R Z6070 u70 70),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6997 u70 70),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u1 Z200 1),Z3633,Z7595,(R u1 Z200 1)⟩,⟨Z1126,Z5213,Z1126,Z1126⟩,⟨(R Z1674 u80 80),Z6528,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2602 113),Z7138,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z459,Z3883,Z7693,Z459⟩,⟨(R Z1252 u87 87),(R Z5420 u87 87),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R (R u102 (R Z1991 u70 70) 102) u110 110),(R (R Z6773 u16 16) u80 80),(R (R u102 (R Z1991 u70 70) 102) u110 110),(R (R u102 (R Z1991 u70 70) 102) u110 110)⟩,⟨Z2815,(R Z7277 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z724,(R (R Z4543 u60 60) u124 124),(R Z7839 u64 64),Z724⟩,⟨Z1411,(R (R Z5744 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2178,(R (R Z6916 u64 64) u70 70),Z2178,Z2178⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z7361 u16 16) u64 64) u80 80),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3439,(R Z7487 u64 64),(R u65 Z71 65)⟩,⟨Z1034,Z4930,Z1034,Z1034⟩,⟨Z1585,(R (R Z6236 u16 16) u80 80),Z1585,Z1585⟩,⟨Z2478,(R (R Z7021 u64 64) u70 70),Z2478,Z2478⟩⟩,⟨⟨Z308,Z3722,(R Z7622 u64 64),Z308⟩,⟨Z1152,Z5257,Z1152,Z1152⟩,⟨(R u102 Z1775 102),Z6638,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R Z2653 u60 60),(R Z7169 u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u107 Z542 107),Z4106,(R Z7731 u64 64),(R u107 Z542 107)⟩,⟨(R u26 Z1311 26),Z5498,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2041,Z6809,Z2041,Z2041⟩,⟨Z2846,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4697 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1460 u90 90),(R (R Z5783 u60 60) u124 124),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2225 43),(R Z6933 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3145 109),(R (R Z7383 u16 16) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z141,Z3517,Z7528,Z141⟩,⟨Z1076,(R Z4972 u87 87),Z1076,Z1076⟩,⟨Z1611,Z6310,Z1611,Z1611⟩,⟨(R u113 Z2512 113),(R (R Z7058 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3773,Z7650,(R Z350 u87 87)⟩,⟨Z1204,(R (R Z5282 u60 60) u124 124),Z1204,Z1204⟩,⟨Z1858,(R Z6722 u70 70),Z1858,Z1858⟩,⟨(R u49 Z2688 49),Z7191,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z590 u16 16),Z4250,Z7764,(R Z590 u16 16)⟩,⟨(R u26 Z1327 26),(R Z5558 u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2069,Z6849,Z2069,Z2069⟩,⟨Z2876,(R (R Z7327 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨Z957,(R (R Z4748 u60 60) u124 124),Z957,Z957⟩,⟨Z1493,(R (R Z5847 u60 60) u124 124),Z1493,Z1493⟩,⟨Z2242,(R Z6955 u70 70),Z2242,Z2242⟩,⟨Z3237,Z7401,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3313 u124 124) u126 126),(R Z7433 u64 64),(R u65 Z21 65)⟩,⟨Z997,(R Z4825 u87 87),Z997,Z997⟩,⟨(R u26 Z1520 26),(R (R (R Z6040 u16 16) u70 70) u80 80),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2312 45),(R Z6978 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z181,Z3596,(R Z7577 u64 64),Z181⟩,⟨Z1108,(R Z5194 u87 87),Z1108,Z1108⟩,⟨Z1652,Z6460,Z1652,Z1652⟩,⟨(R u113 Z2551 113),Z7104,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3866,Z7678,(R (R Z401 u70 70) u80 80)⟩,⟨Z1239,Z5363,Z1239,Z1239⟩,⟨Z1889,(R (R Z6748 u16 16) u80 80),Z1889,Z1889⟩,⟨(R u102 Z2770 102),Z7244,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4418 u87 87),(R Z7814 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1392,(R (R Z5699 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2094,(R Z6896 u70 70),Z2094,Z2094⟩,⟨(R u113 Z2934 113),(R (R Z7347 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3373,Z7458,(R u1 Z38 1)⟩,⟨Z1019,(R (R Z4873 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1573,(R Z6082 u70 70),Z1573,Z1573⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7001 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3680,Z7600,(R u65 Z232 65)⟩,⟨Z1134,Z5221,Z1134,Z1134⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6556,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2612 113),Z7142,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3990,Z7701,(R u78 Z486 78)⟩,⟨(R u26 Z1258 26),(R (R Z5451 u60 60) u124 124),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z1996,(R (R Z6777 u16 16) u80 80),Z1996,Z1996⟩,⟨Z2821,(R Z7289 u64 64),Z2821,Z2821⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4578 u60 60) u124 124),(R Z7845 u64 64),(R Z749 u16 16)⟩,⟨(R u26 Z1415 26),(R (R Z5751 u60 60) u124 124),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R Z2202 u110 110),(R (R (R Z6920 u16 16) u70 70) u80 80),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u43 Z3019 43),(R (R Z7365 u16 16) u80 80),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3464,Z7491,(R u1 Z91 1)⟩,⟨Z1038,Z4936,Z1038,Z1038⟩,⟨Z1589,(R (R Z6248 u16 16) u80 80),Z1589,Z1589⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z7025 u70 70),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z321,Z3739,Z7628,Z321⟩,⟨Z1158,Z5264,Z1158,Z1158⟩,⟨(R u107 Z1815 107),Z6694,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2664,(R (R Z7176 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4112 u60 60) u124 124),Z7739,(R u107 Z551 107)⟩,⟨(R u26 Z1315 26),(R Z5521 u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2047,Z6823,Z2047,Z2047⟩,⟨Z2853,(R (R Z7311 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z883,(R (R Z4710 u60 60) u124 124),Z883,Z883⟩,⟨(R Z1464 u124 124),(R (R Z5799 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2229 107),(R Z6937 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3153 u126 126),(R (R (R Z7387 u16 16) u64 64) u80 80),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z160,Z3524,Z7532,Z160⟩,⟨(R Z1091 u87 87),(R (R Z4999 u60 60) u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1620 u87 87),Z6330,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2516 113),(R (R Z7064 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z354,Z3799,Z7654,Z354⟩,⟨Z1210,(R (R Z5295 u60 60) u124 124),Z1210,Z1210⟩,⟨Z1866,(R Z6726 u70 70),Z1866,Z1866⟩,⟨(R u113 Z2713 113),Z7200,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z605,Z4310,Z7771,Z605⟩,⟨(R u26 Z1332 26),(R Z5573 u87 87),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨(R u102 Z2077 102),Z6857,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2880,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2880,Z2880⟩⟩,⟨⟨Z970,Z4773,Z970,Z970⟩,⟨Z1498,(R (R Z5857 u60 60) u124 124),Z1498,Z1498⟩,⟨(R u43 Z2247 43),(R Z6961 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3242,Z7413,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,Z7442,(R u65 Z25 65)⟩,⟨Z1001,Z4844,Z1001,Z1001⟩,⟨(R u62 (R u26 Z1526 26) 62),(R Z6048 u70 70),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u109 Z2322 109),(R Z6982 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z187,Z3614,Z7584,Z187⟩,⟨Z1112,Z5199,Z1112,Z1112⟩,⟨Z1658,(R Z6492 u64 64),Z1658,Z1658⟩,⟨(R u113 Z2555 113),Z7112,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3875,Z7682,(R (R Z405 u70 70) u80 80)⟩,⟨Z1243,Z5377,Z1243,Z1243⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R Z6765 u16 16) u80 80),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u102 Z2779 102),Z7250,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4502 u60 60) u124 124),(R Z7826 u64 64),(R u109 Z663 109)⟩,⟨Z1397,Z5711,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6902 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u62 (R u26 Z2953 26) 62),(R (R Z7353 u16 16) u80 80),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3388,(R Z7467 u64 64),(R u1 Z42 1)⟩,⟨Z1026,(R (R Z4898 u60 60) u124 124),Z1026,Z1026⟩,⟨Z1577,(R (R Z6100 u64 64) u70 70),Z1577,Z1577⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7005 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z244 u70 70),Z3688,Z7606,(R Z244 u70 70)⟩,⟨Z1143,(R Z5229 u87 87),Z1143,Z1143⟩,⟨Z1731,(R Z6568 u64 64),Z1731,Z1731⟩,⟨(R u113 Z2617 113),Z7158,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4039 u60 60) u124 124),Z7708,(R u78 Z498 78)⟩,⟨(R Z1301 u90 90),(R (R Z5461 u60 60) u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2017,Z6786,Z2017,Z2017⟩,⟨(R Z2836 u87 87),(R (R Z7296 u16 16) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4612 u60 60) u124 124),(R Z7851 u64 64),(R Z773 u80 80)⟩,⟨(R u26 Z1424 26),(R (R Z5758 u60 60) u124 124),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2212 43),(R (R (R Z6924 u16 16) u70 70) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3044 107),(R (R Z7371 u16 16) u80 80),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,Z7510,(R u65 Z117 65)⟩,⟨Z1044,Z4954,Z1044,Z1044⟩,⟨Z1594,(R (R Z6260 u16 16) u80 80),Z1594,Z1594⟩,⟨(R u49 Z2495 49),(R (R Z7030 u64 64) u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z331,Z3760,Z7634,Z331⟩,⟨Z1162,Z5271,Z1162,Z1162⟩,⟨(R u107 Z1830 107),(R Z6712 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2675 u124 124),(R (R Z7180 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4198 u87 87),Z7750,(R u107 Z558 107)⟩,⟨(R u26 Z1319 26),(R Z5532 u87 87),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2055,(R Z6828 u64 64),Z2055,Z2055⟩,⟨(R Z2865 u64 64),(R (R (R Z7319 u16 16) u64 64) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z922,(R (R Z4728 u60 60) u124 124),Z922,Z922⟩,⟨Z1468,(R (R Z5811 u60 60) u124 124),Z1468,Z1468⟩,⟨(R u107 Z2234 107),(R Z6942 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u62 Z3182 62) u64 64),(R (R (R Z7391 u16 16) u64 64) u80 80),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩⟩,⟨⟨⟨Z165,Z3546,(R Z7556 u64 64),Z165⟩,⟨Z1096,Z5016,Z1096,Z1096⟩,⟨(R Z1624 u87 87),Z6342,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2521 113),Z7070,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z360,Z3813,Z7658,Z360⟩,⟨Z1215,(R (R Z5307 u60 60) u124 124),Z1215,Z1215⟩,⟨Z1875,(R (R Z6730 u64 64) u70 70),Z1875,Z1875⟩,⟨(R u113 Z2720 113),Z7216,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4326,Z7776,(R Z613 u80 80)⟩,⟨Z1362,(R Z5580 u87 87),Z1362,Z1362⟩,⟨Z2081,(R Z6873 u64 64),Z2081,Z2081⟩,⟨Z2884,(R (R Z7335 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R Z983 u87 87),Z4783,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1503,(R (R Z5867 u60 60) u124 124),Z1503,Z1503⟩,⟨(R u107 Z2270 107),(R Z6965 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3252,Z7419,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3328,Z7448,(R u65 Z29 65)⟩,⟨Z1005,Z4854,Z1005,Z1005⟩,⟨(R u62 Z1534 62),(R Z6058 u70 70),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u109 Z2326 109),(R Z6992 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z192,Z3618,Z7590,Z192⟩,⟨Z1121,Z5207,Z1121,Z1121⟩,⟨Z1666,Z6518,Z1666,Z1666⟩,⟨Z2574,Z7116,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z440 65),Z3879,(R Z7687 u64 64),(R u65 Z440 65)⟩,⟨Z1247,(R (R Z5405 u60 60) u124 124),Z1247,Z1247⟩,⟨(R u102 Z1970 102),(R (R Z6769 u16 16) u80 80),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2796,Z7257,Z2796,Z2796⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z4532,Z7833,(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1407,Z5716,Z1407,Z1407⟩,⟨Z2155,(R Z6907 u70 70),Z2155,Z2155⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z7357 u16 16) u80 80),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3399,Z7480,(R u65 Z64 65)⟩,⟨Z1030,Z4922,Z1030,Z1030⟩,⟨Z1581,Z6218,Z1581,Z1581⟩,⟨(R Z2457 u16 16),(R Z7012 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3710,(R Z7617 u64 64),(R (R Z271 u14 14) u38 38)⟩,⟨(R Z1147 u70 70),Z5247,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u102 Z1768 102),Z6584,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2647,Z7164,Z2647,Z2647⟩⟩,⟨⟨Z512,Z4064,(R Z7726 u64 64),Z512⟩,⟨Z1306,(R (R Z5478 u60 60) u124 124),Z1306,Z1306⟩,⟨Z2022,Z6796,Z2022,Z2022⟩,⟨Z2840,(R (R Z7301 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4683 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1444,Z5774,Z1444,Z1444⟩,⟨(R u43 Z2221 43),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z7377 u16 16) u80 80),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3498,(R Z7521 u64 64),(R u65 Z127 65)⟩,⟨Z1064,Z4962,Z1064,Z1064⟩,⟨Z1604,Z6302,Z1604,Z1604⟩,⟨(R u113 Z2508 113),(R Z7052 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z344,Z3764,Z7643,Z344⟩,⟨Z1166,Z5278,Z1166,Z1166⟩,⟨Z1850,(R Z6716 u70 70),Z1850,Z1850⟩,⟨(R Z2679 u124 124),(R (R Z7185 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4230,(R Z7758 u64 64),(R Z586 u16 16)⟩,⟨(R u26 Z1323 26),(R Z5545 u87 87),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2059,Z6845,Z2059,Z2059⟩,⟨Z2871,(R (R Z7323 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R Z933 u90 90),Z4739,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1487,(R (R Z5840 u60 60) u124 124),Z1487,Z1487⟩,⟨(R u107 Z2238 107),(R Z6946 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3232 u64 64),(R (R Z7395 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z173,Z3570,Z7567,Z173⟩,⟨Z1100,Z5028,Z1100,Z1100⟩,⟨Z1630,Z6386,Z1630,Z1630⟩,⟨(R u49 Z2525 49),Z7079,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z369,Z3825,Z7669,Z369⟩,⟨Z1219,(R Z5328 u87 87),Z1219,Z1219⟩,⟨Z1879,Z6735,Z1879,Z1879⟩,⟨Z2734,(R Z7226 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4360 u60 60) u124 124),Z7782,(R Z617 u80 80)⟩,⟨Z1382,Z5658,Z1382,Z1382⟩,⟨(R u102 Z2086 102),(R (R (R Z6885 u16 16) u70 70) u80 80),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2889,(R (R Z7339 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨Z989,(R (R Z4796 u60 60) u124 124),Z989,Z989⟩,⟨Z1510,(R (R Z5968 u16 16) u80 80),Z1510,Z1510⟩,⟨(R u107 Z2277 107),(R Z6969 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3262,Z7423,Z3262,Z3262⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31848 ok31848)
