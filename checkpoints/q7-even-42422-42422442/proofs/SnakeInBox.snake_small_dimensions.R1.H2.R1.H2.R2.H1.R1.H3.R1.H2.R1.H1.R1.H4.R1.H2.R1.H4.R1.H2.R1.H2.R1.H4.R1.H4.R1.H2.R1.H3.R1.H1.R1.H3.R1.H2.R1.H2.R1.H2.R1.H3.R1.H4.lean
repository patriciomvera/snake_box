import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s27624 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 878304193461829676) (lf 90117) (lf 90117)) (node (lf 59926672416811) (lf 1008922871206674460) (lf 59926672416811) (lf 59926672416811)) (node (lf 9002984002601856041108) (lf 882808890453426188) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114816699)) (node (node (lf 9597722763) (lf 123153624596515) (lf 9597722763) (lf 9597722763)) (node (lf 134702859460757) (lf 8265042159511796252716) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510321693) (lf 9003074038853966594068) (lf 6510321693) (lf 6510321693)) (lf 3522847)) (node (node (lf 9731956877) (lf 7822320286348798918672) (lf 9731956877) (lf 9731956877)) (node (lf 8412634141899923931268) (lf 7822338331533634011208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 1153035865225297962) (lf 15638241445) (lf 15638241445)) (lf 3318163)) (node (node (lf 837756402512576650) (lf 900803496679899160) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8707854107422429315212) (lf 630578717843881992) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976937) (lf 1062957276816310340) (lf 7449976937) (lf 7449976937)) (lf 107212048400400))) (node (node (node (lf 1597587) (lf 837768491234181172) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 7379508364282998194206) (lf 130303739076749) (lf 130303739076749)) (node (lf 2023635) (lf 1153055654421626892) (lf 2023635) (lf 2023635)) (lf 1153061709118554334)) (node (node (lf 42334217805837) (lf 684626316519211024) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638576115739) (lf 9371954890327439704108) (lf 34638576115739) (lf 34638576115739)) (node (lf 1827023) (lf 90164114620452) (lf 1827023) (lf 1827023)) (lf 3162419)) (node (node (lf 29139004497941) (lf 711652306021744664) (lf 29139004497941) (lf 29139004497941)) (node (lf 99135754527527676485877768) (lf 954876379022393422) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 860263) (lf 17180327984) (lf 860263) (lf 860263)) (lf 3375473)) (node (node (lf 1253521) (lf 1143997876692549656) (lf 1253521) (lf 1253521)) (node (lf 53331750412361) (lf 1044909887320424456) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577896691) (lf 8707908152260916215888) (lf 16577896691) (lf 16577896691)) (lf 954852741401444376))) (node (node (node (lf 13221601413) (lf 918841538850160698) (lf 13221601413) (lf 13221601413)) (node (lf 11289920815357093109794) (lf 900806795214782494) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 5973286937) (lf 1153011674492731412) (lf 5973286937) (lf 5973286937)) (lf 3547567)) (node (node (lf 1171471) (lf 7379409277394614468624) (lf 1171471) (lf 1171471)) (node (lf 1126003273486385306) (lf 8265060178308352278580) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 876647) (lf 1044938478649671716) (lf 876647) (lf 876647)) (lf 3350935)) (node (node (lf 954862087250813060) (lf 7600770210677578252312) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 15772262603) (lf 140752454778892) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 1071984262045827120) (lf 16040943819) (lf 16040943819)) (lf 3391869)) (node (node (lf 12148121765) (lf 954857684640038940) (lf 12148121765) (lf 12148121765)) (node (lf 114912858317001) (lf 666609713886167052) (lf 114912858317001) (lf 114912858317001)) (lf 134706483601589) (lf 109962102112284))) (node (node (node (lf 9739988966106397196292) (lf 927853686511222860) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 64325255864371) (lf 6862999537914772619308) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608356753915930) (lf 936830091722686484) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3408153)) (node (node (lf 7600770206283894702214) (lf 7379508356586416799760) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 614467) (lf 900822188377571386) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 93462649503786) (lf 1925283) (lf 1925283)) (lf 3457359)) (node (node (lf 10330573028832560988180) (lf 7527082313574408159256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 100344827939109294114897932) (lf 17180549176) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1067481769849749676) (lf 114361826410552) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 89619861569552)) (node (node (lf 1900680) (lf 1008908577555300380) (lf 1900680) (lf 1900680)) (node (lf 680003) (lf 765688906628022284) (lf 680003) (lf 680003)) (lf 7986913337) (lf 878300893987373086)))) (node (node (node (node (lf 1106053) (lf 927848737165393964) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 1144037459110920220) (lf 26941055082509) (lf 26941055082509)) (node (lf 974937) (lf 1098981672567603212) (lf 974937) (lf 974937)) (lf 68727732084845)) (node (node (lf 10403045515) (lf 1144037463741677664) (lf 10403045515) (lf 10403045515)) (node (lf 1098981675319574676) (lf 7822338316140471222316) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8389369933) (lf 140748494520356) (lf 8389369933) (lf 8389369933)) (lf 3162407)) (node (node (lf 936828446616682632) (lf 8265060158517142978576) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 5302198343) (lf 954873080487510088) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 1153052357899960362) (lf 16443547845) (lf 16443547845)) (lf 3473761)) (node (node (lf 1279072873654468620) (lf 8265060162915189489688) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 100949364644900102929465358) (lf 7674485120582419595272) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449944113) (lf 1062977068025610344) (lf 7449944113) (lf 7449944113)) (lf 878288798956634136))) (node (node (node (lf 4630585349) (lf 927840484519862324) (lf 4630585349) (lf 4630585349)) (node (lf 1062944631225090188) (lf 8264952079822667284510) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 2023623) (lf 1062952875682791438) (lf 2023623) (lf 2023623)) (lf 17249059040)) (node (node (lf 81000834017453136398098436) (lf 810727101253779472) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11585104749883086422042) (lf 7600896326860307644468) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12986944728738600517712) (lf 801730897383931940) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309875)) (node (node (lf 29139004465157) (lf 900803493189877784) (lf 29139004465157) (lf 29139004465157)) (node (lf 128106595131529) (lf 9371954912317672259668) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 127555966140464) (lf 15638241481) (lf 15638241481)) (lf 3482023)) (node (node (lf 303139) (lf 900806791724777500) (lf 303139) (lf 303139)) (node (lf 53331750412305) (lf 936823494652968968) (lf 53331750412305) (lf 53331750412305)) (node (lf 9224480056519836713138) (lf 8781713142954398154832) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 83571205496856))) (node (node (node (lf 7231862348606289805445) (lf 954865381221621818) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148170899) (lf 918821193724297246) (lf 12148170899) (lf 12148170899)) (node (lf 14564368537) (lf 1153014973027663892) (lf 14564368537) (lf 14564368537)) (lf 3293449)) (node (node (lf 43432789794823) (lf 8264852992934283558928) (lf 43432789794823) (lf 43432789794823)) (node (lf 12685107373) (lf 8265069185507607035956) (lf 12685107373) (lf 12685107373)) (node (lf 106994141370981130044981282) (lf 1153029267752779812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293509)) (node (node (lf 10268893331) (lf 9371657641756916432920) (lf 10268893331) (lf 10268893331)) (node (lf 1679437) (lf 122608164306980) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 140753326932016) (lf 1941613) (lf 1941613)) (lf 3506557)) (node (node (lf 15369412773) (lf 837768490630152220) (lf 15369412773) (lf 15369412773)) (node (lf 114912858284177) (lf 6272631652368769122316) (lf 114912858284177) (lf 114912858284177)) (lf 134706416484532) (lf 113262784528412))) (node (node (node (lf 110511187370119) (lf 112163273277516) (lf 110511187370119) (lf 110511187370119)) (node (lf 64325255864357) (lf 8264952087519248678956) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810587) (lf 140747420925972) (lf 1810587) (lf 1810587)) (lf 3522841)) (node (node (lf 44531361898509) (lf 8264952072126085890064) (lf 44531361898509) (lf 44531361898509)) (node (lf 1613893) (lf 918836586887086138) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 846774597889441834) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391829)) (node (node (lf 972861642219094152) (lf 810731504132325400) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 130305886871693) (lf 129756533588076) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960527) (lf 17180377144) (lf 7449960527) (lf 7449960527)) (lf 774708755769425936)) (node (node (lf 10994736881380184383522) (lf 954873077803057180) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1728707) (lf 76969572433932) (lf 1728707) (lf 1728707)) (lf 1693418338862825528) (lf 878304192522305566)))) (node (node (node (node (lf 1597573) (lf 954870334929666092) (lf 1597573) (lf 1597573)) (node (lf 103915460059301) (lf 7379472335485979164702) (lf 103915460059301) (lf 103915460059301)) (node (lf 581655) (lf 8707745985290935238668) (lf 581655) (lf 581655)) (lf 1711436586065690716)) (node (node (lf 1155085) (lf 6346364587667236257808) (lf 1155085) (lf 1155085)) (node (lf 2015410) (lf 7822347323339725979692) (lf 2015410) (lf 2015410)) (node (lf 15101305037) (lf 846770199440212004) (lf 15101305037) (lf 15101305037)) (lf 3309863)) (node (node (lf 12013707411) (lf 927820696397660176) (lf 12013707411) (lf 12013707411)) (node (lf 13490512007) (lf 927853681746493516) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 1062947375842476080) (lf 7047274535) (lf 7047274535)) (lf 3162467)) (node (node (lf 10551960965571011592206) (lf 8265069170114444247064) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8191291231262545068174) (lf 1153011673687425032) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315529777) (lf 1099008064067895404) (lf 7315529777) (lf 7315529777)) (lf 810737553325326360))) (node (node (node (lf 4630683653) (lf 954870335466537012) (lf 4630683653) (lf 4630683653)) (node (lf 1392782) (lf 7527109338470707314718) (lf 1392782) (lf 1392782)) (node (lf 6510288981) (lf 9003083042754686468110) (lf 6510288981) (lf 6510288981)) (lf 3227907)) (node (node (lf 112709673787525) (lf 927820693310242832) (lf 112709673787525) (lf 112709673787525)) (node (lf 138001394393267) (lf 9371783757939645825076) (lf 138001394393267) (lf 138001394393267)) (node (lf 1585320401457315920) (lf 1153019372147982372) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359035)) (node (node (lf 117110136283283) (lf 1008889885857382424) (lf 117110136283283) (lf 117110136283283)) (node (lf 8560262138234951729288) (lf 936823494854443016) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960523) (lf 17181409328) (lf 7449960523) (lf 7449960523)) (lf 3408249)) (node (node (lf 1351843) (lf 1008893184392282140) (lf 1351843) (lf 1351843)) (node (lf 44535388905489) (lf 8781587002582412951560) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852679221) (lf 1153055658985029712) (lf 7852679221) (lf 7852679221)) (lf 1144003925751349272))) (node (node (node (lf 2617434119) (lf 102265521143866) (lf 2617434119) (lf 2617434119)) (node (lf 12550824083) (lf 927828392979054622) (lf 12550824083) (lf 12550824083)) (node (lf 761931) (lf 1062930883168043028) (lf 761931) (lf 761931)) (lf 3375377)) (node (node (lf 10671497359) (lf 6862963493724590800912) (lf 10671497359) (lf 10671497359)) (node (lf 69823216705567) (lf 954862085371232308) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876163) (lf 1153051257985663012) (lf 1876163) (lf 1876163)) (lf 3457353)) (node (node (lf 1302679) (lf 7527046284777389129752) (lf 1302679) (lf 1302679)) (node (lf 59928820162629) (lf 122608164356138) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389500973) (lf 1098976173398360114) (lf 8389500973) (lf 8389500973)) (lf 3408255)) (node (node (lf 161630826807302) (lf 954862082686615580) (lf 161630826807302) (lf 161630826807302)) (node (lf 123709085556881) (lf 738667308863750156) (lf 123709085556881) (lf 123709085556881)) (lf 2023543) (lf 123156241842204))) (node (node (node (lf 13490004101) (lf 113260637421646) (lf 13490004101) (lf 13490004101)) (node (lf 103915996995749) (lf 7527109346167288709164) (lf 103915996995749) (lf 103915996995749)) (node (lf 2056395) (lf 1098981673104474132) (lf 2056395) (lf 2056395)) (lf 3473693)) (node (node (lf 26939175837705) (lf 7527109330774125920272) (lf 26939175837705) (lf 26939175837705)) (node (lf 97926681115943859833552900) (lf 927843786141843514) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 140748897321002) (lf 7852630117) (lf 7852630117)) (lf 3539285)) (node (node (lf 1946378251) (lf 7600896311467144855576) (lf 1946378251) (lf 1946378251)) (node (lf 130306960629957) (lf 17181597884) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438324303) (lf 1062977062656868408) (lf 69826438324303) (lf 69826438324303)) (lf 900827137522073616)) (node (node (lf 102815948431499) (lf 954875276826345500) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327135043605) (lf 1062926485121531916) (lf 64327135043605) (lf 64327135043605)) (lf 2056315) (lf 1008913529518686238)))) (node (node (node (node (lf 1204363) (lf 94568939749420) (lf 1204363) (lf 1204363)) (node (lf 130304812884139) (lf 8264916051025648255006) (lf 130304812884139) (lf 130304812884139)) (node (lf 1827033) (lf 1153035863212032012) (lf 1827033) (lf 1827033)) (lf 14093884496544902529118)) (node (node (lf 24740957921293) (lf 7526956208386795044880) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825639449) (lf 8265096202707324796972) (lf 3825639449) (lf 3825639449)) (node (lf 778319) (lf 1153014974101405732) (lf 778319) (lf 778319)) (lf 3178801)) (node (node (lf 15944596496403) (lf 9371900831738748370960) (lf 15944596496403) (lf 15944596496403)) (node (lf 57729796874309) (lf 1008918475039309900) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 114354578456624) (lf 16040927463) (lf 16040927463)) (lf 3309923)) (node (node (lf 999886538786652302) (lf 954846692208443416) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 44535523156041) (lf 1098953083654111240) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657385142991847472) (lf 1153035866970128452) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 878304192119652376))) (node (node (node (lf 11074084997) (lf 1144021519816441908) (lf 11074084997) (lf 11074084997)) (node (lf 3288702993) (lf 837756400431480862) (lf 3288702993) (lf 3288702993)) (node (lf 6510288969) (lf 6567779561946705330196) (lf 6510288969) (lf 6510288969)) (lf 3318163)) (node (node (lf 7527046280383705464964) (lf 1143993478645252112) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 138001260109995) (lf 900818889842688052) (lf 138001260109995) (lf 138001260109995)) (node (lf 17248821457) (lf 140748494667812) (lf 17248821457) (lf 17248821457)) (lf 3211583)) (node (node (lf 810731505810817156) (lf 6641539518842936737816) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 5302231115) (lf 116011094343692) (lf 5302231115) (lf 5302231115)) (node (lf 16846266603) (lf 1062963868517138480) (lf 16846266603) (lf 16846266603)) (lf 3506553)) (node (node (lf 10773132750418740527108) (lf 837764092583575580) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6510223433) (lf 1153049057083326472) (lf 6510223433) (lf 6510223433)) (node (lf 7852564565) (lf 1153052362329145452) (lf 7852564565) (lf 7852564565)) (lf 107213926793244))) (node (node (node (lf 1122313) (lf 927851487487967304) (lf 1122313) (lf 1122313)) (node (lf 8929061900174174208146) (lf 9371900839435329765406) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 679963) (lf 8707664924895688933396) (lf 679963) (lf 679963)) (lf 3391763)) (node (node (lf 13892706443) (lf 8264916043329066860560) (lf 13892706443) (lf 13892706443)) (node (lf 2105533) (lf 1144013269855338548) (lf 2105533) (lf 2105533)) (node (lf 1892547) (lf 140753326932006) (lf 1892547) (lf 1892547)) (lf 3490125)) (node (node (lf 31337759301641) (lf 774702707113295896) (lf 31337759301641) (lf 31337759301641)) (node (lf 100344827939109294114947140) (lf 17181597744) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307833233612) (lf 9003074055346641010738) (lf 130307833233612) (lf 130307833233612)) (lf 3539327)) (node (node (lf 15637717129) (lf 900822184887795740) (lf 15637717129) (lf 15637717129)) (node (lf 1008921229322190992) (lf 1153011673955860492) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2023667) (lf 13087244316))) (node (node (node (lf 7379382255801213173892) (lf 1008922877850550356) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 134702322573477) (lf 837764097012875308) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810525) (lf 8560226080294565445652) (lf 1810525) (lf 1810525)) (lf 3408159)) (node (node (lf 10035389090457605750796) (lf 837748703850086416) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 125908377215173) (lf 1008908579434659898) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 1062952877561839658) (lf 6778560549) (lf 6778560549)) (lf 3539287)) (node (node (lf 10671579275) (lf 9371783742546483036184) (lf 10671579275) (lf 10671579275)) (node (lf 8707854109071898132676) (lf 140751447679056) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718439) (lf 140753863868472) (lf 17114718439) (lf 17114718439)) (lf 954870333050617872)) (node (node (lf 8633913990596238000266) (lf 954876376337989660) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134704470204565) (lf 1153019370537369612) (lf 134704470204565) (lf 134704470204565)) (lf 8255332411) (lf 810742495423397932))))) (node (node (node (node (node (lf 90119) (lf 918828887084204067) (lf 90119) (lf 90119)) (node (lf 24741897609229) (lf 116556554731548) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002017000365523092) (lf 936852085981970444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16846315707)) (node (node (lf 10403029131) (lf 123156242071648) (lf 10403029131) (lf 10403029131)) (node (lf 134702322458773) (lf 900814491796176940) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241820749) (lf 1153051256911921172) (lf 6241820749) (lf 6241820749)) (lf 3178789)) (node (node (lf 9731956873) (lf 900799098633388048) (lf 9731956873) (lf 9731956873)) (node (lf 8412670170696942895236) (lf 927851482723237960) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 1153049059365027882) (lf 16443613413) (lf 16443613413)) (lf 3375457)) (node (node (lf 1279038238836817932) (lf 9371846792941266337816) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8707854109071898083468) (lf 846753704886501384) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976913) (lf 1044949475376562256) (lf 7449976913) (lf 7449976913)) (lf 1144021517400522768))) (node (node (node (lf 7158066364012550996100) (lf 878304193998700596) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884109) (lf 7527082316872943042590) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728663) (lf 1153002877996924942) (lf 1728663) (lf 1728663)) (lf 1153061708850118878)) (node (node (lf 81000834017446539126980612) (lf 9371630615761105649680) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 67624193450035) (lf 1144008871808827436) (lf 67624193450035) (lf 67624193450035)) (node (lf 2089183) (lf 1062939679261065252) (lf 2089183) (lf 2089183)) (lf 3195187)) (node (node (lf 46731190542357) (lf 774702701744455704) (lf 46731190542357) (lf 46731190542357)) (node (lf 99135754527527676485861384) (lf 1008919574550937678) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 860261) (lf 12616974384) (lf 860261) (lf 860261)) (lf 3408241)) (node (node (lf 1843353) (lf 774706000279355420) (lf 1843353) (lf 1843353)) (node (lf 5436465225) (lf 936852085713534984) (lf 5436465225) (lf 5436465225)) (node (lf 16846332147) (lf 8781695128555888640080) (lf 16846332147) (lf 16846332147)) (lf 954870333587488792))) (node (node (node (lf 11074183301) (lf 927848738104918074) (lf 11074183301) (lf 11074183301)) (node (lf 11289920812058490978322) (lf 9371846796239801221150) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 729113) (lf 765693303735009300) (lf 729113) (lf 729113)) (lf 3383707)) (node (node (lf 17043571204103) (lf 7526983229984559317008) (lf 17043571204103) (lf 17043571204103)) (node (lf 9224218816401005428890) (lf 918833288352202804) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 942183) (lf 1062952877159186468) (lf 942183) (lf 942183)) (lf 3547567)) (node (node (lf 1237015) (lf 7822131139562495524888) (lf 1237015) (lf 1237015)) (node (lf 13758980235) (lf 116011094409236) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 140753058463792) (lf 16040943787) (lf 16040943787)) (lf 3416479)) (node (node (lf 11611185285) (lf 1008900880973791260) (lf 11611185285) (lf 11611185285)) (node (lf 123709085573325) (lf 846758103201513484) (lf 123709085573325) (lf 123709085573325)) (lf 134705544077493) (lf 109964249595932))) (node (node (node (lf 9740205138888510980100) (lf 954875284275494988) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 29140480991253) (lf 7379508371979579588652) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827037) (lf 1062930883168108564) (lf 1827037) (lf 1827037)) (lf 3424537)) (node (node (lf 1187857) (lf 7527082309176361648144) (lf 1187857) (lf 1187857)) (node (lf 1614019) (lf 9371846811632964010042) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1062942977795948586) (lf 1990851) (lf 1990851)) (lf 3490127)) (node (node (lf 10330573028832560988168) (lf 7600869289869380583448) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 130306155323595) (lf 17181696056) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307430383788) (lf 129754989428792) (lf 130307430383788) (lf 130307430383788)) (lf 107212047613968)) (node (node (lf 15570600072) (lf 102262903357468) (lf 15570600072) (lf 15570600072)) (node (lf 942163) (lf 8707628891700623392780) (lf 942163) (lf 942163)) (lf 7986815033) (lf 837756396002107422)))) (node (node (node (node (lf 1138821) (lf 954857684640038947) (lf 1138821) (lf 1138821)) (node (lf 59926672416805) (lf 139646433460252) (lf 59926672416805) (lf 59926672416805)) (node (lf 729111) (lf 140750105968652) (lf 729111) (lf 729111)) (lf 14020088513050675347548)) (node (node (lf 11476787339) (lf 139651063988348) (lf 11476787339) (lf 11476787339)) (node (lf 1098977826827436180) (lf 8265060173910305767468) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6241755165) (lf 765702099828031524) (lf 6241755165) (lf 6241755165)) (lf 3211559)) (node (node (lf 3422724115) (lf 918813497142902800) (lf 3422724115) (lf 3422724115)) (node (lf 6912860231) (lf 1008916276016054344) (lf 6912860231) (lf 6912860231)) (node (lf 16443547813) (lf 1153055656434892842) (lf 16443547813) (lf 16443547813)) (lf 3490145)) (node (node (lf 10478164980977407000588) (lf 918817895189413912) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 100949364644900102929432590) (lf 7674512142180183867400) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449747505) (lf 1099005865044639848) (lf 7449747505) (lf 7449747505)) (lf 774708756306296856))) (node (node (node (lf 1409392645) (lf 927848737702264884) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877763674252) (lf 810734802667208734) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1630359) (lf 1098981672701820942) (lf 1630359) (lf 1630359)) (lf 3162371)) (node (node (lf 95117487743115) (lf 837748699420655632) (lf 95117487743115) (lf 95117487743115)) (node (lf 94905178124557991190806554) (lf 7822257255745224917044) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12986944728738600517712) (lf 846774597486788644) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391797)) (node (node (lf 46732801187861) (lf 918817891967795224) (lf 46732801187861) (lf 46732801187861)) (node (lf 8560262142083443769540) (lf 1144030862041382996) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108541542600) (lf 129754989428784) (lf 128108541542600) (lf 128108541542600)) (lf 3506545)) (node (node (lf 319523) (lf 918821190502694940) (lf 319523) (lf 319523)) (node (lf 5436465169) (lf 7674728314962298044424) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 9003074071839315427408) (lf 2007157) (lf 2007157)) (lf 89620399226904))) (node (node (node (lf 1006706695) (lf 954870335869190202) (lf 1006706695) (lf 1006706695)) (node (lf 16308936883) (lf 9371864810638310735902) (lf 16308936883) (lf 16308936883)) (node (lf 15101272265) (lf 801722100888240148) (lf 15101272265) (lf 15101272265)) (lf 3178765)) (node (node (lf 9731956875) (lf 711647914283483152) (lf 9731956875) (lf 9731956875)) (node (lf 103916399665325) (lf 927840487606960180) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892581) (lf 1153035864822644772) (lf 1892581) (lf 1892581)) (lf 3342661)) (node (node (lf 1253527) (lf 6641602569237720039448) (lf 1253527) (lf 1253527)) (node (lf 59928551710789) (lf 140751649669156) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389501035) (lf 140753863868464) (lf 8389501035) (lf 8389501035)) (lf 3539325)) (node (node (lf 99517413499013) (lf 900818886352863260) (lf 99517413499013) (lf 99517413499013)) (node (lf 123709085573265) (lf 738667307924226060) (lf 123709085573265) (lf 123709085573265)) (lf 1103514964915290292) (lf 116559171977244))) (node (node (node (lf 13490004103) (lf 1144026468625399884) (lf 13490004103) (lf 13490004103)) (node (lf 64325255864341) (lf 810742499248603180) (lf 64325255864341) (lf 64325255864341)) (node (lf 1826971) (lf 103364025630740) (lf 1826971) (lf 1826971)) (lf 3375389)) (node (node (lf 26939175854089) (lf 810727106085814288) (lf 26939175854089) (lf 26939175854089)) (node (lf 46734412161093) (lf 9371864826031473524794) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 8707664936990316838954) (lf 1876069) (lf 1876069)) (lf 3424597)) (node (node (lf 1269787) (lf 9371756720948718764056) (lf 1269787) (lf 1269787)) (node (lf 130306155323589) (lf 129757338894444) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735143) (lf 1044949469739221048) (lf 8523735143) (lf 8523735143)) (lf 878300893047848976)) (node (node (lf 10994736873683535806474) (lf 1008916274136809500) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1990867) (lf 103363488645132) (lf 1990867) (lf 1990867)) (lf 1693418338862694456) (lf 900827138461597726)))) (node (node (node (node (lf 1138823) (lf 1008900885470511148) (lf 1138823) (lf 1138823)) (node (lf 95119232770189) (lf 7527046288075924013086) (lf 95119232770189) (lf 95119232770189)) (node (lf 974871) (lf 1153029266142167052) (lf 974871) (lf 974871)) (lf 14020088513050675347548)) (node (node (lf 15944059559947) (lf 6641512492847125954576) (lf 15944059559947) (lf 15944059559947)) (node (lf 16510238870) (lf 8265069181109560524844) (lf 16510238870) (lf 16510238870)) (node (lf 14832804045) (lf 765702100767555620) (lf 14832804045) (lf 14832804045)) (lf 3162411)) (node (node (lf 12013756563) (lf 9371873810140984098832) (lf 12013756563) (lf 12013756563)) (node (lf 13893165191) (lf 8265096220299510841420) (lf 13893165191) (lf 13893165191)) (node (lf 7449927719) (lf 140749434142768) (lf 7449927719) (lf 7449927719)) (lf 3195235)) (node (node (lf 10551960982613777399830) (lf 927825094444171288) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8781650092566125297806) (lf 936823494652772360) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7047094321) (lf 140753327587436) (lf 7047094321) (lf 7047094321)) (lf 810731500307120152))) (node (node (node (lf 4630814725) (lf 1008913530995081268) (lf 4630814725) (lf 4630814725)) (node (lf 1949866) (lf 7600896314765679738910) (lf 1949866) (lf 1949866)) (node (lf 5973385289) (lf 1153055654555844622) (lf 5973385289) (lf 5973385289)) (lf 3252619)) (node (node (lf 112711552868493) (lf 954842291477118992) (lf 112711552868493) (lf 112711552868493)) (node (lf 103916399583387) (lf 7600959377255090946100) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305041) (lf 103365099323428) (lf 15101305041) (lf 15101305041)) (lf 3391803)) (node (node (lf 117108257235077) (lf 83571205439512) (lf 117108257235077) (lf 117108257235077)) (node (lf 8560262142083443769480) (lf 950373879711924232) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8255266859) (lf 17180377136) (lf 8255266859) (lf 8255266859)) (lf 3424633)) (node (node (lf 1400995) (lf 86869740339228) (lf 1400995) (lf 1400995)) (node (lf 6510223437) (lf 9002947931467330224136) (lf 6510223437) (lf 6510223437)) (node (lf 8389566565) (lf 8781713156148537688168) (lf 8389566565) (lf 8389566565)) (lf 1144021517937393688))) (node (node (node (lf 9597689991) (lf 107214866972730) (lf 9597689991) (lf 9597689991)) (node (lf 16308986035) (lf 9371873817837565493278) (lf 16308986035) (lf 16308986035)) (node (lf 1007709) (lf 140747420860436) (lf 1007709) (lf 1007709)) (lf 3408145)) (node (node (lf 113810124972175) (lf 7379472327789397770256) (lf 113810124972175) (lf 113810124972175)) (node (lf 174826577149982) (lf 9371900851529957670964) (lf 174826577149982) (lf 174826577149982)) (node (lf 1876131) (lf 1153055656032239652) (lf 1876131) (lf 1876131)) (lf 3490121)) (node (node (lf 1237127) (lf 7600833261072361553944) (lf 1237127) (lf 1237127)) (node (lf 44535388872717) (lf 140752455024682) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 140749434191922) (lf 7315497005) (lf 7315497005)) (lf 3441023)) (node (node (lf 161635054706722) (lf 1008905279020367900) (lf 161635054706722) (lf 161635054706722)) (node (lf 123709085524113) (lf 7674584201973245181964) (lf 123709085524113) (lf 123709085524113)) (lf 1040503) (lf 123151745310748))) (node (node (node (lf 110511187435657) (lf 113262784905294) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915996995733) (lf 7600896322462261133356) (lf 103915996995733) (lf 103915996995733)) (node (lf 1663131) (lf 140750106034196) (lf 1663131) (lf 1663131)) (lf 3490077)) (node (node (lf 44533509398541) (lf 7600896307069098344464) (lf 44533509398541) (lf 44533509398541)) (node (lf 117111747322053) (lf 8265096210403906191418) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 882808892466692138) (lf 7315693605) (lf 7315693605)) (lf 3359063)) (node (node (lf 3959660571) (lf 7822257240352062128152) (lf 3959660571) (lf 3959660571)) (node (lf 121509793800333) (lf 17181696188) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291535) (lf 1099005860212703288) (lf 69826438291535) (lf 69826438291535)) (lf 918841536031588368)) (node (node (lf 129205167038635) (lf 1008918473160097820) (lf 129205167038635) (lf 129205167038635)) (node (lf 102762974726248130400632900) (lf 140746883989516) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523849851) (lf 89620801880094)))) (node (node (node (node (lf 1335435) (lf 94566322036780) (lf 1335435) (lf 1335435)) (node (lf 130303739125901) (lf 774706005648179230) (lf 130303739125901) (lf 130303739125901)) (node (lf 1777863) (lf 1153049057351761932) (lf 1777863) (lf 1777863)) (lf 14093884496544902398014)) (node (node (lf 42333143965709) (lf 7600743184681767469072) (lf 42333143965709) (lf 42333143965709)) (node (lf 171527639564312) (lf 954857687324721196) (lf 171527639564312) (lf 171527639564312)) (node (lf 1040479) (lf 801730896981262372) (lf 1040479) (lf 1040479)) (lf 3211569)) (node (node (lf 46730922074131) (lf 1008885489690476560) (lf 46730922074131) (lf 46730922074131)) (node (lf 57729259970569) (lf 9371954907919625748556) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 127550328602672) (lf 16577798375) (lf 16577798375)) (lf 3342691)) (node (node (lf 1302681) (lf 9371900836136794882072) (lf 1302681) (lf 1302681)) (node (lf 53331750412365) (lf 140746615554056) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657384043480219696) (lf 1153049061109858372) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 900827138058944536))) (node (node (node (lf 13221568645) (lf 900822184887795747) (lf 13221568645) (lf 13221568645)) (node (lf 167129056116752) (lf 9371783745845017919518) (lf 167129056116752) (lf 167129056116752)) (node (lf 794713) (lf 846766899831537684) (lf 794713) (lf 794713)) (lf 3326211)) (node (node (lf 918828891648401546) (lf 6346391609265000529936) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 846779546229620890) (lf 9371846808334429126708) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9445746397716005191888) (lf 103365099372580) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3244351)) (node (node (lf 954846693886673028) (lf 6862900447727854010392) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7181279307) (lf 122608164110348) (lf 7181279307) (lf 7181279307)) (node (lf 15906726091) (lf 1071971067906097200) (lf 15906726091) (lf 15906726091)) (lf 3187075)) (node (node (lf 10773348927599370608674) (lf 900814488306286620) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 53331750363153) (lf 1153051256106614792) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852564533) (lf 1153055660864077932) (lf 7852564533) (lf 7852564533)) (lf 107214463729692))) (node (node (node (lf 13745036271623) (lf 954873085252239432) (lf 13745036271623) (lf 13745036271623)) (node (lf 1482805) (lf 1008893186271871006) (lf 1482805) (lf 1482805)) (node (lf 1007691) (lf 9002812830075578630164) (lf 1007691) (lf 1007691)) (lf 3424531)) (node (node (lf 10671480967) (lf 774698309066784784) (lf 10671480967) (lf 10671480967)) (node (lf 2097340) (lf 7600959380553625829434) (lf 2097340) (lf 2097340)) (node (lf 1892515) (lf 801734195516145706) (lf 1892515) (lf 1892515)) (lf 3359055)) (node (node (lf 31337759285257) (lf 9371720692151699734552) (lf 31337759285257) (lf 31337759285257)) (node (lf 100344237589254090412032012) (lf 17181696048) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307833233580) (lf 1153051258925187122) (lf 130307833233580) (lf 130307833233580)) (lf 107214866432035)) (node (node (lf 1343624) (lf 918836583665713180) (lf 1343624) (lf 1343624)) (node (lf 1008921229322158224) (lf 765688905688498188) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17114783975) (lf 139651063988252))) (node (node (node (lf 1006739467) (lf 116559172304980) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573461) (lf 9371783753541599313964) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321749) (lf 8781587009179482718228) (lf 6510321749) (lf 6510321749)) (lf 3440927)) (node (node (lf 10035389090457605750792) (lf 9371783738148436525072) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 117111478853765) (lf 9371954898024021098554) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 1098981674580869162) (lf 15906709733) (lf 15906709733)) (lf 3359067)) (node (node (lf 12550660251) (lf 7600959361861928157208) (lf 12550660251) (lf 12550660251)) (node (lf 8117504253868195217548) (lf 1071984262045827155) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911055) (lf 114361826410558) (lf 16040911055) (lf 16040911055)) (lf 1008895936393117712)) (node (node (lf 1417261) (lf 1008919572671741980) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406084) (lf 103363488710668) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8255266875) (lf 837764092583575587))))) (node (node (node (node (node (lf 155655) (lf 918841537910636588) (lf 155655) (lf 155655)) (node (lf 59926403964965) (lf 1144030862041055260) (lf 59926403964965) (lf 59926403964965)) (node (lf 729171) (lf 1044938477039058956) (lf 729171) (lf 729171)) (lf 16846250171)) (node (node (lf 11476770955) (lf 123153624596547) (lf 11476770955) (lf 11476770955)) (node (lf 846776247694688404) (lf 9371846803936382615596) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8389369941) (lf 1153052356423565332) (lf 8389369941) (lf 8389369941)) (lf 3195173)) (node (node (lf 9731940489) (lf 7600977371862391160848) (lf 9731940489) (lf 9731940489)) (node (lf 8412670172895966150788) (lf 9371873840927309676616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 9003074050948594499626) (lf 15906676933) (lf 15906676933)) (lf 3408225)) (node (node (lf 10478164980977407000588) (lf 7600977376260437671960) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 100949364644900102929465414) (lf 7674476113383164837896) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976881) (lf 1062963873886077008) (lf 7449976881) (lf 7449976881)) (lf 89620398440472))) (node (node (node (lf 1089541) (lf 918841538447507508) (lf 1089541) (lf 1089541)) (node (lf 846771849111306380) (lf 7600869293167915466782) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 2023647) (lf 103363622862862) (lf 2023647) (lf 2023647)) (lf 1148555360443678942)) (node (node (lf 81000834017453136398098442) (lf 711647907975233552) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11585104751532957909018) (lf 7379535397975390371892) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826975) (lf 1098968476816900132) (lf 1826975) (lf 1826975)) (lf 3227955)) (node (node (lf 46730922074117) (lf 810731499300290584) (lf 46730922074117) (lf 46730922074117)) (node (lf 128107132035269) (lf 1144027563506499662) (lf 128107132035269) (lf 128107132035269)) (node (lf 860233) (lf 107764756545584) (lf 860233) (lf 860233)) (lf 3441009)) (node (node (lf 1843345) (lf 810734797835190300) (lf 1843345) (lf 1843345)) (node (lf 44535523123217) (lf 1062952875280138248) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662515) (lf 9003056057440805912656) (lf 16443662515) (lf 16443662515)) (lf 1008895936929988632))) (node (node (node (lf 13221666949) (lf 954865381221548067) (lf 13221666949) (lf 13221666949)) (node (lf 11289920815357025861650) (lf 7822338308443889827870) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 15101272277) (lf 846770198366470164) (lf 15101272277) (lf 15101272277)) (lf 3178761)) (node (node (lf 43432789811215) (lf 7600770206279531741200) (lf 43432789811215) (lf 43432789811215)) (node (lf 1126002723126591642) (lf 9371864822732938641460) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 843843) (lf 1098981674178215972) (lf 843843) (lf 843843)) (lf 3178821)) (node (node (lf 2080579607) (lf 8264852997332330070040) (lf 2080579607) (lf 2080579607)) (node (lf 13893197963) (lf 140751649538068) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 1071986461069115440) (lf 16846250155) (lf 16846250155)) (lf 3441021)) (node (node (lf 15369347237) (lf 94566321848348) (lf 15369347237) (lf 15369347237)) (node (lf 114912858316945) (lf 8707529812508821061644) (lf 114912858316945) (lf 114912858316945)) (lf 134706416615636) (lf 112163272884252))) (node (node (node (lf 9731907719) (lf 1008918479804039244) (lf 9731907719) (lf 9731907719)) (node (lf 64324987412517) (lf 7527082324569524437036) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810635) (lf 1071938082557067284) (lf 1810635) (lf 1810635)) (lf 3473689)) (node (node (lf 9346855575561) (lf 7600869285471334072336) (lf 9346855575561) (lf 9346855575561)) (node (lf 1630403) (lf 7822338323837052616762) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 1098971775351783466) (lf 1990819) (lf 1990819)) (lf 3539279)) (node (node (lf 10330573028832560971784) (lf 7822230218754297856024) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 130305886871749) (lf 116011631607876) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 134153036005432) (lf 1957999) (lf 1957999)) (lf 734173610343907344)) (node (node (lf 1400875) (lf 1144016568389681180) (lf 1400875) (lf 1400875)) (node (lf 679955) (lf 1153014972490792972) (lf 679955) (lf 679955)) (lf 7852597305) (lf 837759151492251678)))) (node (node (node (node (lf 1204357) (lf 954857689941966892) (lf 1204357) (lf 1204357)) (node (lf 59926672416781) (lf 6641602572536254922782) (lf 59926672416781) (lf 59926672416781)) (node (lf 680007) (lf 1062926485121646604) (lf 680007) (lf 680007)) (lf 1711436586065756268)) (node (node (lf 11476885643) (lf 684626310076760080) (lf 11476885643) (lf 11476885643)) (node (lf 1098981675319459988) (lf 918828890305691692) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8389369885) (lf 6567806592340562624548) (lf 8389369885) (lf 8389369885)) (lf 3227943)) (node (node (lf 82814444134824463330082835) (lf 9371864802941729341456) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 13893181639) (lf 1144024264971616328) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 97860293378096) (lf 15369543845) (lf 15369543845)) (lf 3514795)) (node (node (lf 1279072873654419468) (lf 9371864807339775852568) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 131405666967695) (lf 9002677715489687502856) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315726417) (lf 140753059151976) (lf 7315726417) (lf 7315726417)) (lf 878296495538143256))) (node (node (node (lf 4630618117) (lf 954862082686615587) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763625100) (lf 9371756724247253647390) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 2023575) (lf 8707800029585975410702) (lf 2023575) (lf 2023575)) (lf 3187075)) (node (node (lf 112709673787531) (lf 900799095143366672) (lf 112709673787531) (lf 112709673787531)) (node (lf 103916399648939) (lf 8264979113515059462196) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585320401457348696) (lf 8707664933691781955620) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522869)) (node (node (lf 83418980840614172431630340) (lf 927825091356753944) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7969930299079227113608) (lf 1144037459111149664) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925227) (lf 130854501072944) (lf 1925227) (lf 1925227)) (lf 3252619)) (node (node (lf 352291) (lf 927828389891653660) (lf 352291) (lf 352291)) (node (lf 53331750395977) (lf 8560226073697495678984) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389566579) (lf 1153051260938453072) (lf 8389566579) (lf 8389566579)) (lf 83571205759000))) (node (node (node (lf 2617319431) (lf 1008908582051905594) (lf 2617319431) (lf 2617319431)) (node (lf 102816485367955) (lf 7822347315643144585246) (lf 102816485367955) (lf 102816485367955)) (node (lf 14564270233) (lf 81367618945044) (lf 14564270233) (lf 14564270233)) (lf 3244301)) (node (node (lf 113809185431691) (lf 9371657637358869921808) (lf 113809185431691) (lf 113809185431691)) (node (lf 12685058221) (lf 9371873829932193398836) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 1153049058962374692) (lf 1925349) (lf 1925349)) (lf 3408201)) (node (node (lf 10671546515) (lf 6862963498122637312024) (lf 10671546515) (lf 10671546515)) (node (lf 42336231399437) (lf 140752454975524) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501029) (lf 103366038847538) (lf 8389501029) (lf 8389501029)) (lf 3359103)) (node (node (lf 125905692565637) (lf 918833285130780700) (lf 125905692565637) (lf 125905692565637)) (node (lf 123709085556937) (lf 6567779557548658819084) (lf 123709085556937) (lf 123709085556937)) (lf 1103514964915290292) (lf 116561319460892))) (node (node (node (lf 9731907717) (lf 954876383787122766) (lf 9731907717) (lf 9731907717)) (node (lf 64324987297813) (lf 9371756731943835041836) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728715) (lf 936852086518841364) (lf 1728715) (lf 1728715)) (lf 3391773)) (node (node (lf 44531361898505) (lf 9371756716550672252944) (lf 44531361898505) (lf 44531361898505)) (node (lf 97926681079912863791333380) (lf 7822347331036307374138) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 103365501976618) (lf 7047258181) (lf 7047258181)) (lf 3473749)) (node (node (lf 2080612379) (lf 7379535382582227583000) (lf 2080612379) (lf 2080612379)) (node (lf 114912724033677) (lf 134153036005459) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927759) (lf 1062963868517138488) (lf 7449927759) (lf 7449927759)) (lf 878304191582781456)) (node (node (lf 12550774955) (lf 109959484866588) (lf 12550774955) (lf 12550774955)) (node (lf 1728659) (lf 76969975087116) (lf 1728659) (lf 1728659)) (lf 1693418338057388088) (lf 918841536971112478)))) (node (node (node (node (lf 1204359) (lf 1008913530458210348) (lf 1204359) (lf 1204359)) (node (lf 130303739125925) (lf 7600833264370896437278) (lf 130303739125925) (lf 130303739125925)) (node (lf 103367511432038938879508502) (lf 8707800028486463782924) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1711436585663037532)) (node (node (lf 42333143932939) (lf 6862873421732043227152) (lf 42333143932939) (lf 42333143932939)) (node (lf 2015382) (lf 927836089560449068) (lf 2015382) (lf 2015382)) (node (lf 123160135106764) (lf 8707628904894762926116) (lf 123160135106764) (lf 123160135106764)) (lf 3195179)) (node (node (lf 7748434236364146507923) (lf 8265096187314162008080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1646665) (lf 954875279510765644) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 12616925232) (lf 7986798631) (lf 7986798631)) (lf 3228003)) (node (node (lf 10551960982613777399822) (lf 9371873814539030609944) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8781650092016033906830) (lf 7674611221371986198536) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657385143260479568) (lf 140753864458356) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 878300893584719896))) (node (node (node (lf 9463472261) (lf 98966986260532) (lf 9463472261) (lf 9463472261)) (node (lf 15973302414) (lf 7822257243650597011486) (lf 15973302414) (lf 15973302414)) (node (lf 729173) (lf 6272631656766815633428) (lf 729173) (lf 729173)) (lf 3285391)) (node (node (lf 774698310208405636) (lf 1008885487810871312) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 138001394393259) (lf 7822320306140008218676) (lf 138001394393259) (lf 138001394393259)) (node (lf 17248821469) (lf 1062939679261130788) (lf 17248821469) (lf 17248821469)) (lf 3506491)) (node (node (lf 117110136316053) (lf 1143997876691763224) (lf 117110136316053) (lf 117110136316053)) (node (lf 8560262142083443753096) (lf 936823495659749384) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7181262891) (lf 140750642249776) (lf 7181262891) (lf 7181262891)) (lf 3449251)) (node (node (lf 1466531) (lf 1144001175226662940) (lf 1466531) (lf 1466531)) (node (lf 53331750395921) (lf 1153035862943596552) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566549) (lf 1153051262549065832) (lf 8389566549) (lf 8389566549)) (lf 107212987154460))) (node (node (node (lf 10134560903) (lf 1144021520219095098) (lf 10134560903) (lf 10134560903)) (node (lf 16308920467) (lf 8265096195010743402526) (lf 16308920467) (lf 16308920467)) (node (lf 761883) (lf 801722101290909716) (lf 761883) (lf 761883)) (lf 3457297)) (node (node (lf 13892722831) (lf 7527046280379342618640) (lf 13892722831) (lf 13892722831)) (node (lf 174830805049402) (lf 1008905280899776564) (lf 174830805049402) (lf 174830805049402)) (node (lf 1925351) (lf 12616925222) (lf 1925351) (lf 1925351)) (lf 3391821)) (node (node (lf 1253401) (lf 7822194189957278826520) (lf 1253401) (lf 1253401)) (node (lf 59928820162573) (lf 14161510448) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 1098981675117740082) (lf 68726792233005) (lf 68726792233005)) (lf 3473791)) (node (node (lf 1324114368157466630) (lf 98964368424988) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1008921229322191048) (lf 8707601870102859120652) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 974951) (lf 123158389325852))) (node (node (node (lf 13490069641) (lf 1144027568137027662) (lf 13490069641) (lf 13490069641)) (node (lf 134702859460787) (lf 7822257251347178405932) (lf 134702859460787) (lf 134702859460787)) (node (lf 2056347) (lf 140747420975124) (lf 2056347) (lf 2056347)) (lf 3522845)) (node (node (lf 44533509398537) (lf 7822257235954015617040) (lf 44533509398537) (lf 44533509398537)) (node (lf 125907840344261) (lf 954865383906115642) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 936852087995236394) (lf 7852564549) (lf 7852564549)) (lf 3424599)) (node (node (lf 3959676955) (lf 8264979098121896673304) (lf 3959676955) (lf 3959676955)) (node (lf 130305886822541) (lf 1062957271447396420) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718443) (lf 1099008059235991608) (lf 17114718443) (lf 17114718443)) (lf 927831143100301328)) (node (node (lf 12550758539) (lf 112158508154908) (lf 12550758539) (lf 12550758539)) (node (lf 102762089264516544363790356) (lf 846774595876175884) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8389615675) (lf 107212987924510)))) (node (node (node (node (lf 1597579) (lf 107213927448620) (lf 1597579) (lf 1597579)) (node (lf 103915460010125) (lf 9371720695450234617886) (lf 103915460010125) (lf 103915460010125)) (node (lf 2023641) (lf 1153051256375050252) (lf 2023641) (lf 2023641)) (lf 141304358985967)) (node (node (lf 42334217707533) (lf 7822104113566684741648) (lf 42334217707533) (lf 42334217707533)) (node (lf 1531963) (lf 9371900847131911159852) (lf 1531963) (lf 1531963)) (node (lf 778271) (lf 90163711967268) (lf 778271) (lf 778271)) (lf 3244337)) (node (node (lf 29139004465171) (lf 9371954874934276915216) (lf 29139004465171) (lf 29139004465171)) (node (lf 99135754527527676485877828) (lf 1144026463994871884) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 129749620293680) (lf 15638257863) (lf 15638257863)) (lf 3309933)) (node (node (lf 1302673) (lf 1008889887736987672) (lf 1302673) (lf 1302673)) (node (lf 5436465229) (lf 7674647250169005228040) (lf 5436465229) (lf 5436465229)) (node (lf 1990771) (lf 1153051260133146692) (lf 1990771) (lf 1990771)) (lf 918841536568459288))) (node (node (node (lf 10000375941) (lf 900822184887869498) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 7600959365160463040542) (lf 1466419) (lf 1466419)) (node (lf 6510288921) (lf 8707601874500905631764) (lf 6510288921) (lf 6510288921)) (lf 3350935)) (node (node (lf 918828891447050372) (lf 6641539514444890226704) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1126003273486450858) (lf 7600977391653600460852) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 843877) (lf 882808892064038948) (lf 843877) (lf 843877)) (lf 3277119)) (node (node (lf 954862087250813074) (lf 7379409281792660979736) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 5302214667) (lf 140746884276236) (lf 5302214667) (lf 5302214667)) (node (lf 15906726059) (lf 140751447654448) (lf 15906726059) (lf 15906726059)) (lf 3219847)) (node (node (lf 10773348923200854310916) (lf 918828887084204060) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436416017) (lf 846754804666581004) (lf 5436416017) (lf 5436416017)) (node (lf 7852433461) (lf 1153055660998295662) (lf 7852433461) (lf 7852433461)) (lf 102265520603164))) (node (node (node (lf 13745036271621) (lf 1008916280780783688) (lf 13745036271621) (lf 13745036271621)) (node (lf 31339638579237) (lf 9371954882630858309662) (lf 31339638579237) (lf 31339638579237)) (node (lf 614427) (lf 1153019371074240532) (lf 614427) (lf 614427)) (lf 3293461)) (node (node (lf 13892706439) (lf 9371720687753653223440) (lf 13892706439) (lf 13892706439)) (node (lf 1597507) (lf 7822320309438543102010) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 93462246850602) (lf 1990891) (lf 1990891)) (lf 3408207)) (node (node (lf 10330428896601853558792) (lf 6862999526919656341528) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 100344827939109294114947084) (lf 140752455090226) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1067481769849749676) (lf 1153055656971763762) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 734170311808974864)) (node (node (lf 1900708) (lf 927843783054671900) (lf 1900708) (lf 1900708)) (node (lf 1008921229187940496) (lf 765688906225369100) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2089207) (lf 774708756708950046))) (node (node (node (lf 2885787659) (lf 116561319788628) (lf 2885787659) (lf 2885787659)) (node (lf 103915996881045) (lf 7527172396562072010796) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510321741) (lf 1153035863748902932) (lf 6510321741) (lf 6510321741)) (lf 3473695)) (node (node (lf 10035389090457605734408) (lf 7527172381168909221904) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 125908377247941) (lf 1144016568390221882) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 140750106214442) (lf 16443580645) (lf 16443580645)) (lf 3391835)) (node (node (lf 12550627475) (lf 7822320290746845429784) (lf 12550627475) (lf 12550627475)) (node (lf 8707800064226900869260) (lf 140753326932051) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718415) (lf 129754989428798) (lf 17114718415) (lf 17114718415)) (lf 1008913528579162128)) (node (node (lf 26941055131685) (lf 113258019799068) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117540287063797563540) (lf 1062926485121597452) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17114816755) (lf 837764099630121004))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 927836092177694764) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 123153624596508) (lf 59926403964941) (lf 59926403964941)) (node (lf 729159) (lf 1062952875548573708) (lf 729159) (lf 729159)) (lf 1144052310303654074)) (node (node (lf 13624254603) (lf 123158389555296) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675319574692) (lf 7600977387255553949740) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6241820701) (lf 1153055654958497812) (lf 6241820701) (lf 6241820701)) (lf 3326245)) (node (node (lf 14026940557) (lf 7822338300747308433424) (lf 14026940557) (lf 14026940557)) (node (lf 1630279) (lf 8265096218100487585864) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1153051258388316202) (lf 15906676901) (lf 15906676901)) (lf 3440993)) (node (node (lf 1279072873654468628) (lf 7822338305145354944536) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 100948774286038799349235726) (lf 1152998479547695112) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449944145) (lf 1098992670905106512) (lf 7449944145) (lf 7449944145)) (lf 107212584484888))) (node (node (node (lf 872488965) (lf 927840484519739427) (lf 872488965) (lf 872488965)) (node (lf 1062952877763674276) (lf 7822230222052832739358) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1826967) (lf 936852086116188174) (lf 1826967) (lf 1826967)) (lf 17249067233)) (node (node (lf 81000834017453136196747268) (lf 774698303697944592) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11585104751532957843482) (lf 7527109350565335220276) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843297) (lf 140748494602276) (lf 1843297) (lf 1843297)) (lf 3277107)) (node (node (lf 46732801155093) (lf 837753097467166744) (lf 46732801155093) (lf 46732801155093)) (node (lf 114912455598217) (lf 1008922873085821012) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257865) (lf 114361826410544) (lf 15638257865) (lf 15638257865)) (lf 3457393)) (node (node (lf 123155906756752) (lf 837756396002066460) (lf 123155906756752) (lf 123155906756752)) (node (lf 6510223439) (lf 140750105935880) (lf 6510223439) (lf 6510223439)) (node (lf 16577880243) (lf 1153049061915164752) (lf 16577880243) (lf 16577880243)) (lf 1008913529116033048))) (node (node (node (lf 13221798021) (lf 954865386523361338) (lf 13221798021) (lf 13221798021)) (node (lf 12550840499) (lf 8265060166213724373022) (lf 12550840499) (lf 12550840499)) (node (lf 14564368585) (lf 8707628896098669903892) (lf 14564368585) (lf 14564368585)) (lf 3227913)) (node (node (lf 43432789794827) (lf 7822131135164449013776) (lf 43432789794827) (lf 43432789794827)) (node (lf 12685107381) (lf 7822347327737772490804) (lf 12685107381) (lf 12685107381)) (node (lf 942187) (lf 140750106165284) (lf 942187) (lf 942187)) (lf 3195205)) (node (node (lf 1677910023) (lf 711652312329994264) (lf 1677910023) (lf 1677910023)) (node (lf 8634004080183119200394) (lf 116011094540324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 1099008059235991600) (lf 15772246187) (lf 15772246187)) (lf 3473789)) (node (node (lf 12148056197) (lf 1144008871808172060) (lf 12148056197) (lf 12148056197)) (node (lf 123709085573321) (lf 1153002877862707212) (lf 123709085573321) (lf 123709085573321)) (lf 134706416615604) (lf 113260637044764))) (node (node (node (lf 110510650499207) (lf 112161125793868) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339638464533) (lf 7822230229749414133804) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056413) (lf 1098959680723943444) (lf 2056413) (lf 2056413)) (lf 3490073)) (node (node (lf 26939175854093) (lf 7822230214356251344912) (lf 26939175854093) (lf 26939175854093)) (node (lf 1663171) (lf 8265060181606887161914) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 140748897255466) (lf 1597603) (lf 1597603)) (lf 3375445)) (node (node (lf 10268876937) (lf 8264952076524132401176) (lf 10268876937) (lf 10268876937)) (node (lf 112713566560397) (lf 129754989428819) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735147) (lf 17181409336) (lf 8523735147) (lf 8523735147)) (lf 878288798419763216)) (node (node (lf 10994520700901422022666) (lf 927851479636181020) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1745107) (lf 801717702841729036) (lf 1745107) (lf 1745107)) (lf 1693418338862825560) (lf 837756396606275614)))) (node (node (node (node (lf 1335429) (lf 954857684640227372) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 6862963501421172195358) (lf 59926403915789) (lf 59926403915789)) (node (lf 974919) (lf 140746884104204) (lf 974919) (lf 974919)) (lf 1711436586065756252)) (node (node (lf 13624500363) (lf 5829855753602429288464) (lf 13624500363) (lf 13624500363)) (node (lf 1458326) (lf 9371864818334892130348) (lf 1458326) (lf 1458326)) (node (lf 15101305045) (lf 765702100364902436) (lf 15101305045) (lf 15101305045)) (lf 3260711)) (node (node (lf 10403094675) (lf 7822347307946563190800) (lf 10403094675) (lf 10403094675)) (node (lf 15503794375) (lf 7822347340931912024140) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 103366038798384) (lf 1892455) (lf 1892455)) (lf 3539297)) (node (node (lf 1302559) (lf 7822347312344609701912) (lf 1302559) (lf 1302559)) (node (lf 8781650092566125297862) (lf 7674584199774221926408) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315726385) (lf 1071986466303623276) (lf 7315726385) (lf 7315726385)) (lf 810731499300347928))) (node (node (node (lf 2483200005) (lf 954862082686738484) (lf 2483200005) (lf 2483200005)) (node (lf 16040419471) (lf 7379535385880762466334) (lf 16040419471) (lf 16040419471)) (node (lf 9076798002143725928598) (lf 1153051256509267982) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3219847)) (node (node (lf 95117487743109) (lf 918813493921284112) (lf 95117487743109) (lf 95117487743109)) (node (lf 103916399648923) (lf 837768495059386420) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585320401457348688) (lf 9002812838871671652388) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178809)) (node (node (lf 117108257235091) (lf 954846689523630104) (lf 117108257235091) (lf 117108257235091)) (node (lf 8560226109437932765320) (lf 639585919447449608) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 134153036005424) (lf 7315742763) (lf 7315742763)) (lf 3375481)) (node (node (lf 417827) (lf 954849988058529820) (lf 417827) (lf 417827)) (node (lf 5436448841) (lf 8707800026287440527368) (lf 5436448841) (lf 5436448841)) (node (lf 7852679253) (lf 1153052360450097232) (lf 7852679253) (lf 7852679253)) (lf 107212585271320))) (node (node (node (lf 2617368583) (lf 1008913531397734458) (lf 2617368583) (lf 2617368583)) (node (lf 133603213615283) (lf 8265069173412979130398) (lf 133603213615283) (lf 133603213615283)) (node (lf 761939) (lf 103364025516052) (lf 761939) (lf 761939)) (lf 3293453)) (node (node (lf 9731956871) (lf 6641602564839673528336) (lf 9731956871) (lf 9731956871)) (node (lf 103916332548268) (lf 8265096207105371308084) (lf 103916332548268) (lf 103916332548268)) (node (lf 1990885) (lf 9003074047650059616292) (lf 1990885) (lf 1990885)) (lf 3424585)) (node (node (lf 1237139) (lf 7379472332187444281368) (lf 1237139) (lf 1237139)) (node (lf 59928551710733) (lf 93464058789930) (lf 59928551710733) (lf 59928551710733)) (node (lf 8389501005) (lf 1062947375842525234) (lf 8389501005) (lf 8389501005)) (lf 3383707)) (node (node (lf 8412526040113556504708) (lf 927840484519739420) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724066449) (lf 846766899294666764) (lf 114912724066449) (lf 114912724066449)) (lf 134705476960436) (lf 123151745048604))) (node (node (node (lf 10268778629) (lf 1008919579315667022) (lf 10268778629) (lf 10268778629)) (node (lf 11363716797751741415444) (lf 7379535393577343860780) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1728667) (lf 1062952876085444628) (lf 1728667) (lf 1728667)) (lf 3440925)) (node (node (lf 44533509398543) (lf 7379535378184181071888) (lf 44533509398543) (lf 44533509398543)) (node (lf 97926681115941660810297348) (lf 8265069188806141919290) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 1062942977796014122) (lf 7047258149) (lf 7047258149)) (lf 3490133)) (node (node (lf 1946378259) (lf 7527109335172172431384) (lf 1946378259) (lf 1946378259)) (node (lf 130306155323533) (lf 134154580099188) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735119) (lf 140751447654456) (lf 8523735119) (lf 8523735119)) (lf 900809545336029200)) (node (node (lf 11611234443) (lf 1144024264971190300) (lf 11611234443) (lf 11611234443)) (node (lf 1744981) (lf 936825693676109836) (lf 1744981) (lf 1744981)) (lf 1693417238545760312) (lf 954870333990141982)))) (node (node (node (node (lf 1597575) (lf 94566321848355) (lf 1597575) (lf 1597575)) (node (lf 103915460059277) (lf 7822194193255813709854) (lf 103915460059277) (lf 103915460059277)) (node (lf 1777875) (lf 8781587004781436207116) (lf 1777875) (lf 1777875)) (lf 2089087)) (node (node (lf 15944059559941) (lf 7379382255796850196496) (lf 15944059559941) (lf 15944059559941)) (node (lf 16510238870) (lf 9371873825534146887724) (lf 16510238870) (lf 16510238870)) (node (lf 794719) (lf 9002776810074652622884) (lf 794719) (lf 794719)) (lf 3244331)) (node (node (lf 1220629) (lf 954842294161932304) (lf 1220629) (lf 1220629)) (node (lf 40136939708425) (lf 9371900864724097204300) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 107756703383600) (lf 6912794663) (lf 6912794663)) (lf 3260771)) (node (node (lf 10551960982613777367054) (lf 8265096191712208519192) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1712209) (lf 936823494652854280) (lf 1712209) (lf 1712209)) (node (lf 1657385143260282928) (lf 140753326932030) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 837759151089598488))) (node (node (node (lf 10000343173) (lf 107214464319540) (lf 10000343173) (lf 10000343173)) (node (lf 1949838) (lf 8264979101420431556638) (lf 1949838) (lf 1949838)) (node (lf 5973385241) (lf 738671705970737172) (lf 5973385241) (lf 5973385241)) (lf 3293443)) (node (node (lf 918813498284261508) (lf 79173158928400) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 102816351084699) (lf 8265042163909842763828) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272273) (lf 1098968476816965668) (lf 15101272273) (lf 15101272273)) (lf 3162431)) (node (node (lf 117110136283269) (lf 6346391613663047041048) (lf 117110136283269) (lf 117110136283269)) (node (lf 1663051) (lf 1004417075240370184) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1044949469739221040) (lf 16040960235) (lf 16040960235)) (lf 3473785)) (node (node (lf 1351717) (lf 810742494416699420) (lf 1351717) (lf 1351717)) (node (lf 5436448785) (lf 9003056017858387312648) (lf 5436448785) (lf 5436448785)) (node (lf 8389566517) (lf 1153055660595642472) (lf 8389566517) (lf 8389566517)) (lf 94568939094044))) (node (node (node (lf 13355786375) (lf 918844288233209928) (lf 13355786375) (lf 13355786375)) (node (lf 133603213598867) (lf 954849990743326750) (lf 133603213598867) (lf 133603213598867)) (node (lf 680011) (lf 846774596413046804) (lf 680011) (lf 680011)) (lf 3522833)) (node (node (lf 10671480971) (lf 7822194185559232315408) (lf 10671480971) (lf 10671480971)) (node (lf 174830805049374) (lf 9371954894725486215220) (lf 174830805049374) (lf 174830805049374)) (node (lf 1990887) (lf 129754989428774) (lf 1990887) (lf 1990887)) (lf 3457357)) (node (node (lf 31337759301653) (lf 8264916047727113371672) (lf 31337759301653) (lf 31337759301653)) (node (lf 59928551661581) (lf 14966816816) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824868412175078228012) (lf 140750106279986) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3506559)) (node (node (lf 1324114368157466630) (lf 1144013269854748700) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 941365585509941392) (lf 9002749775282748817420) (lf 941365585509941392) (lf 941365585509941392)) (lf 17114783987) (lf 10939760668))) (node (node (node (lf 13490135177) (lf 1008922875703066708) (lf 13490135177) (lf 13490135177)) (node (lf 99517816152213) (lf 8264979109117012951084) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956932425629850) (lf 9002893894868871446548) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3359007)) (node (node (lf 10035389073414974177288) (lf 8264979093723850162192) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 112713432342661) (lf 9371900854828492554298) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 1044938479052324906) (lf 7852564517) (lf 7852564517)) (lf 3490135)) (node (node (lf 10671579283) (lf 837753101896597528) (lf 10671579283) (lf 10671579283)) (node (lf 130306960629901) (lf 140751649931332) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943823) (lf 140753326932024) (lf 16040943823) (lf 16040943823)) (lf 954852740864573456)) (node (node (lf 15772115115) (lf 1144026463994478620) (lf 15772115115) (lf 15772115115)) (node (lf 102762974726248130400632852) (lf 8707664920497642422284) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523833403) (lf 1144021518340046878)))) (node (node (node (node (lf 1335443) (lf 837768490630152227) (lf 1335443) (lf 1335443)) (node (lf 130304812884133) (lf 6862999530218191224862) (lf 130304812884133) (lf 130304812884133)) (node (lf 1777815) (lf 1153052355886694412) (lf 1777815) (lf 1777815)) (lf 1153061709118619870)) (node (node (lf 42333143932933) (lf 8264825971336519286800) (lf 42333143932933) (lf 42333143932933)) (node (lf 34638576115755) (lf 1008900882853265452) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843423) (lf 103365099257892) (lf 1843423) (lf 1843423)) (lf 3309873)) (node (node (lf 15944596496389) (lf 1143993478646038544) (lf 15944596496389) (lf 15944596496389)) (node (lf 99135164195684672269221896) (lf 8265096221399022469198) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 134148203675696) (lf 1908841) (lf 1908841)) (lf 3285391)) (node (node (lf 1843359) (lf 9371954879332323426328) (lf 1843359) (lf 1843359)) (node (lf 44535523155985) (lf 936823494652919816) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679219) (lf 1153052359644790852) (lf 7852679219) (lf 7852679219)) (lf 927848735823216664))) (node (node (node (lf 11074117765) (lf 900827140340645946) (lf 11074117765) (lf 11074117765)) (node (lf 11289668610479358230546) (lf 7822320294045380313118) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 729161) (lf 9002749779680795328532) (lf 729161) (lf 729161)) (lf 3514795)) (node (node (lf 918828891648401540) (lf 6862900443329807499280) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1126003273486450842) (lf 7822338320538517733428) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 876645) (lf 936852087592583204) (lf 876645) (lf 876645)) (lf 3326271)) (node (node (lf 954862087049461892) (lf 7526983234382605828120) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 13893214411) (lf 140751649472524) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 1062977062656868400) (lf 16846282987) (lf 16846282987)) (lf 3375485)) (node (node (lf 10773348927598900822020) (lf 927836086473162780) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6510223377) (lf 6272559594774731063308) (lf 6510223377) (lf 6510223377)) (lf 68727329169461) (lf 107214866432028))) (node (node (node (lf 40133852274697) (lf 109964250021960) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339638579221) (lf 1144001175227432990) (lf 31339638579221) (lf 31339638579221)) (node (lf 1007643) (lf 103364025581588) (lf 1007643) (lf 1007643)) (lf 3375385)) (node (node (lf 13892837519) (lf 6862999522521609830416) (lf 13892837519) (lf 13892837519)) (node (lf 565315) (lf 8265042167208377647162) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 103365501911082) (lf 1925315) (lf 1925315)) (lf 3440975)) (node (node (lf 10330573011789929414664) (lf 7379508360984463310872) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 100344827939107644646129676) (lf 12617146424) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307833036972) (lf 12616974392) (lf 130307833036972) (lf 130307833036972)) (lf 878285499884830736)) (node (node (lf 15570600072) (lf 954865381221548060) (lf 15570600072) (lf 15570600072)) (node (lf 696403) (lf 846770197829599244) (lf 696403) (lf 696403)) (lf 2023655) (lf 878296495940796446))) (node (node (node (lf 2885804043) (lf 1144030866671910996) (lf 2885804043) (lf 2885804043)) (node (lf 134702859460773) (lf 7822320301741961707564) (lf 134702859460773) (lf 134702859460773)) (node (lf 8389402717) (lf 1153049057888632852) (lf 8389402717) (lf 8389402717)) (lf 3490079)) (node (node (lf 79724190736521) (lf 7600959357463881646096) (lf 79724190736521) (lf 79724190736521)) (node (lf 117111747289221) (lf 7600977402648716738632) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 1153029268155433002) (lf 15638241477) (lf 15638241477)) (lf 3490139)) (node (node (lf 12550627467) (lf 8265042148516679974936) (lf 12550627467) (lf 12550627467)) (node (lf 8707854109071898132620) (lf 140753864646772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983758) (lf 17181409342) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 89619862355984)) (node (node (lf 26941055131661) (lf 1144027563506122780) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834406036) (lf 140746884055052) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114816747) (lf 837764093187670060))))))
set_option maxRecDepth 524288 in
private def p27624 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x87c5c28baf00fa14bc0f544bd9c2a2e4c0028b9706ce2e540d6805103a61a2431680310d1618bc34a86c503c214040d887f9039e08cc012803f008e010c28c8b8517562e2c6fe807d03ce0c540f5829d097e2ea417783f11765000e00181ea80a312f41b38b9500a2029e03e80a680a32e4c1b38b95035a00c426081eb0d2a18bc34581d100a2013c349862d0d5e1a6425e85130a2a145c0f0851f173e00145cb8b35166208ec14d8443082a1bcc32186510e4203dc0488bb50b2a152416c822a898b15dc27444bd8a1e131426084bd03c214041b38b95035a00c42b18025007e011c0218b8517562e2c03e862b03d62e74349862d0d8a37f418a82ef07de0fc447f8bb28ac7130c0f0850106ce2e4c5ca81ad000a06c40e78ba304e21c6c5ce8b8b0c56042c00185628c570d9c5c98b95035a00c400284c1098607ac34a86970c5e18cc34586a51c1607422d3c367172a06b401881eb0a5e169a2b1c2431c1e0742288c62b000d0d9e1b3862d0d1209145c943738356144c0e943678d320d9c0188b97010a022c5c28b8901ce08ea1b3c3730d320d9c0e38e2300622e5c11d8dc301c608bc05a8b8901ce2e121b9c3670392388c35343679c4606c40f08501039e00fc1b3822f0d4e370a1b3cb85006200145cb8b890212039c46742f182fa0afa15ec5070ab500c60028b97036207ec01884cd0a02141c2858bad175e2ecc1068201170a2e5404281f9053a38c45ce81af0b3e2e4c2888e10806300c45d142458356074c0e88513009e2ec41178b88806307ec5cb871b17160914012802b00622e145d582f1175e080415e8b9485e30dd42b142bd83622ccc59b8085017a0dd415e424583f61c6c5c58b9703621a845d7820d04022e145ca803f010a073c05e8271173a09fc5d98349010a00140d88b33166e09141788bab057b0dcc1b382bd0a86370a350c1fb0e362e2c00281b10d422e1401f81cf04fe09c45d98b9d0ac60d241ba8bab048a0bc2182c2e306ea0c12178c2df09ea0fc4178471b8362010c13e81ce8d4307ec5cb81ff0d4e2e52334c37106ca11da320c73b0d410a7e0b186410cd10916085859f035e1b1431686a1048500161228005053a096c0d8829f173e38145ce8ba9176609ac38d4ba98362381a38dcb8b008604440e784cf04b10a7e14f8b9e8b4f38745d7429f853e2e741228005053a096c38d8bb304d6169c5c5471b853e2e740e2825b1c350a7e1228e23000a2e5414f8ba88b3b1cec3444245835a2e5471181af173a06b47108b94814f2e1410e8ba2800b096c0538b9d173e09847158e0517662e540e28e1f0d2a1a5c31786330d161a942e38b930b3a091400281d08d1b18cc346463d899218f438d4e33807e073a702c25b0362097c1308b8b1c0a2eca715c25b0362097c1308ba317162ecc1088e058086142c0e740a784b62e5c0d880a71716010c71581cf0a02141c7028bac9c630804704ce09172938be29781e89c5b156429dc5390a7611da715ce2b05922e8a70fc1fb1c3e2e5a715c0a71716096c2d3c111036209642d38043027238a60a582949c4f13a401185df1c4b054c14a40a7814e2e547108e2384222e8a710c25b0362388426684cf17460ab412c801903f1388612d81b1039e002c0068e0904b213740fc4639855a18e270ec21f1745029e0538e1d173d387e0f381e9170a14bc1108bae9c3b071412d826b1766386e2d285c6814f2e7c13580a71765079e03e81ff03cd029e12d8b970362142c2d281cf0022009401f8047170a2eac03e81ff03ce1a4c34a862d0c5e1a2c5c982df03a612f42878513014e13a45d883570a6e2eba70cc73d0d2908fe085823e8d4f14f42ad46358c6a1a9a70bce130c95197617180470a1a0c0231cc53d03f104b609686390cb938561388ba29c271cec349455d8a7a1572708c1d30482383e345873d0d45383624983789c1700141214383883e0a521bec38308ca0df2327c7010c9d151e2d2825883af06ac0eb408f8a8e023c0fc4e09855a2e8a703c50b0b4a096400681ce9c0b163c5d740a78c961b14053812b05e11c5631987150991380e111855f8abe13342b14e018e9e19da6ffc4ff0a5523fe2d282790b9523f647f83bd075e23f247fcdff11fa0e7447f4dff876e0eac57f49059bfe36da47ec905074623f20eac04d03a937fe6dd85811b7937f60f081db1bf714042954df98b4a13f42e246d18e521b426fbc525144135c624f83e7088a10ba68dc49f07860cfc1c846058c0a164c2c88d708c0b346c2c68d1c8a7f14fc2bf43358c0a180c2744179829a06640bc802283ab14440ea432f866a106c1974df585c60fe428483048a7f150429f84769be711340b44df18e0a37be3a186e89bdb061437587350cdd37ae2408185095637a63368de78e861c126f2c33906b51b8e0d881de8c7f18fc3714de3826a05a26f0c4a1061a0cfc1e083909bbf0c3424f83c70721377630086209bb7123c52b4dd9893e0f3424884ba9baf128c2ee86010c4a08bc1604dd582c6374e33b874f0cbd374624e81750bee06546e7c61b0cfe1c343ab4dcd8a8e11da15ec2bb03f20ad423b42bb856602340fc4177857a11d415d414d829a05dc0cc4dcb838a14a40ee4dc989fa14aa6e3c497086211ec2564dc588fa0ed41ad4dc397622ebc2c28b969b83125c1df843d096136fe041808708ed) (q (ReplayFast.packedGroup 6 0x37ca763c48d1be93aee2df8eba9d8b1d2436cc70d0db12cde1ef848d166d3b0e37787489d8305b40c34ebf8be612343074683892e1a0a59bc60f02562cda75ecb3306392e2624b8b889ca3110c2468e509d77123434244ad892e12b23a0c43b0e813ae62fa8e469d030514740421b82c6086c2f64eb7867e3ad62488eb387860de2758c5d30be612342db87418bd61cc43a187410c1d3abe39885e69d5b12740a281929d57121c0918df49d530e8474c4ea787721662752c3c506f11b3e39a86ce9c37386c0ae4ea38e1e37d433ac6c30ce91d362f6872f0e9e126c3a6861a8d4b1cb43524dcf890217dc344c17305a21a2420584091b9d3a860838378848b128c1224e9f887617dc168868887eb0f7c1fa4e9d8242121c2de86949d37121c73f4e9986120c82733c48b1ccd1a1609586849d2f031c06486a90c6f001c38086369c3f12040b6849d1c3d3a560a281609d271744149436789460d9a336c7050e8619b40c44e91829610ba747c6390ca53a3636886648ddf1c3437746578d86195a36dc74f0db5059601a80b482bb0594205815c9d172e3c3904e8988be114c0c34e8787be10d409585bd090e0fda1fdc3e707f53a1604d839f01f113de1f384f69d07010405a42f585ea0df2393c7290e4d3a062fa85d31ced39fe091818687ff0f9c1ff429185221d0273ec48d0242388c5da81609cf705ec6eb8e729cf317dc73bc2d11b9f126c6e74e6188863982724ce490bd539d62f98e709ca30f7c0918e50826304dc09880229ce712940a8817b033139c62db8e469cdf017c736c525064139ae0b98e229cd310ac21482929ccf026c0c24e65867e11da319c43b1b8e16f43194e37892e11fc2f98e369cc712143744e6182c2086c2f54e5f8cd6062272ec12b090e16f4342442d893e189c1b342918e861cc2147c28f085a0a4272dc6730e1a1d22374c5f30ba60f7c21a85b50dd139662fa85b70c1d395e71585e69b9f373c0c94e5588ce11a415f4e5387be39462da83f69c9f123422185b51755379e22184870246379a726c117030d1ba61fb86e90dde1d0c38687310ea21d242f386191c9716043054e499bde1cc2351c5d30d45391e24b843b08fe1a0a359c7430d65391639885ea9c8715d471f4e41971e1cba379c74f0de6105271fc5d70bb613a271ec7550dc31ca43704dc59b8a11740c44e3b80be058a71cc43b090212b271bc61b172612b21ffc13507fd38d621f8e338a4a17b2718c247051112a621c83b90951034e0698de09c5f0fac23b4e2b881e0c82711c121030d2e262408b889c4308f4149451587ce145270fcb89028a1c3c0c986818d861a0270ec481087a2e240b08e1b8e0e198e39a86629c2b153c6dd4b9d8e861d043084677973a19da708c5ff0bfa13a2707c03d0272006405e4e0b87ce124c1ff4e0987ce0ffa1fdc2f307f5381e27d855a9c0b0f9c1fd470b8e1a1c2a6fac173030d379e0b08dc3830e2ed631c8660976705b40a2852d03252ec62b28598975f15d42bc84e8975b17c43074bab82461a161ef86849753091c0bb4b9f8bea183a344c49b0d112e763a787028d1312b4381874f0cee1d343444b978e922e563868673030d1a5621b83df0d292e4e3818b8f8e9e1d325c5c0e503091fe609587f8971310f42564333861a0cca5c2c7430e812cde3a286eb07ed2cd6377870d0e92183a599c6e90e861b32598c67f1b8d1bae39a86ea8ff3121c364c3df08620fdc6f88dc68d47126c2f985a70c361a863a087430ea11a561fb81610d271ba43a186608d13064c209861a8d0b0fdc37587350cde061a341c60f095a19fe6f387408cd316ac30746678e1a19fa321cde9030d18e63a1866c8c6717ac317c70b0e1a1ce2316c14b0c57177414945a78be6183a296c1870cee1d3c33541bd806606f227bc49305e60ff2260c3451bbd12f6344873b0c890d9e30082458bba187a111c03d0179086e39c81e98e1a199a0e9c085016906ee0fd855a8373140c2ad4003972606ec2d381e903721a0c39d86930d1200145c781a9048a074c0e88b950982000a0f4cb97097a2e8a0f3c53d010a086c0fc41bb9c122e8c5cb8005171e07f414e81a916662cdc15882af037606e434186850e761cf4349869b03ce38bc11d8b85175e038c2878223017506ee5cb8005171e07f45cf81a916662cdc12d826704d22e2c5d98367037606f4341873b0d26079c71781e9170a2ebc296850f044613ce2818560837700145c78b33166e06ea0dccba30c5606e205fc08d08ed02ee05d800b017d06ee27c84f317562ebc02286691be906e60028b8f035206ec0dc84f706ce2eca315c005171e06a413a827317662e2c27b802f037d169e5cf8005171e099c1348b8b1766145e0da85168ac714242e34517822209ec2a34515891e0ffa289c7010d91143e1b4837708ed131e08884bf807a04e2188c311004512f60da8005171e07ec10481fd04162e145ca8baf010a18e21b3c005171e0094019802f17562e2c1fc8111027d0876223842e814f01141fc813e80a314dc2ad403182fe05f4011400586ce2e4c5ca81ad03c21404028821d173a074c345862f0d2a1a8c5d180a706ce2e540d68031000a06c438d8b8b0216090c263859f03d62ecc03e827f1c662e12053c367172a029c2d3421d80a20d9c5c98b95035a00c40e9868b0c5e1a5425e8ba3043a) (ReplayFast.packedGroup 6 0x3eb6453819d13453eae7d58955087a2a627d5c4370862255a343c6c10d0d3ea669a83f118a53e9e39f860a8ddb0fcc37683609bcb120c6f286ed07e53e9636c87569f4717d43654fa18b7e04ac6384f9f8cb21ce27cec66b1c021b6c7cdcf7303210c4e18980dd1a353a16742858506b93e6627e8dc909af135c2e34f979bd212b27cac5a30b8d3e4e04080b49f231804312438f861a0e3a6f9c0771be53e3e3828ef58c722e1477a4e818926382c1fe85ab05d23a027c6c45b06b93e2e37b86cf1d013e263a4870b095d3e1e19c86ca9f0b11cc1bf4f83861238727c0c337070d3bde77b83f69eff0c0c282837e81b7066406bc0d701b6008a33bc67709553df62a4838087d7094c1f54f7b883610ac0b44bb1818203ac5d883949e071b3c37b8f029ef315943114f77850a37e41464f758dc21c227b9c411070d3dc61cd8e1c9edf15bc1c5838908223db622e81909ed70c341ec4f6988520e521adc09b06b53c3e02f8f0e9ecf0a642f54f65818a1bfa724ce4907ed3d8e2b286189ec30b447564f5f80820c027aecec30c153d6e79087549eb30e1471e86189eaf0514062815f0cc61ca27aac309018a3d5439446938d260fda7aac6cf06413c4e24281270b7e0fda315c1510c550c7e22085ab08060ba41918f13063d3d4e23883809ea300ec03c4f4f81220e027a6c35d1e971b5c3384f4980a601e27a3c5f31e6b174c79a4f4581763cfe2a78f3e9e8701e400ac01502713d06300861e9e7f026c60e4f3d8dc219f234ac1270d293cee2f986189e730a640b08f37882617aa79ac56f0c313cce01d803506f93cc61bc804106053a0e1bc80811d050d6e24586390daa061422e835a9e5f00f405a4f2d8bb2092c1f54f2b88b61862794c1f505813c9e03882fb06593c9614c85bd024e398239ac4450e693ac62218eb09e4717cc24685b5166a3942758c2991d613c8637083889e3f17cc78ec5d30c313c6e00c81389e3300d41bd4f1789fa372426b85c496670c8c59983f28e5319ec36f87289e2b163c3054f13882217940b14f11802601e2787c43d0a4a0c8c1908411081e057c1f885e69e1b17dc785c5d30c353c2618683909e0f0d0c1bd4e378ba638da782c309070d3c0e2da8e578a4a395a780c41f03311cb60a9872c9df33be43734ded891a048c6f68e509dff05140b681909dfb11ec2da8dc71be20fca77dc481095a05b43818ef99c02064277bcdef0e0a12b21acc2eb07ea0d64376c6d70dd93af638284aa8e57120c1758ebd07e918fe1c285950c7e1caa736c3091cd93bd6744860e9de7153c2cb4ef18e8a183a777c05902bd3bb628483009dd70cfc1c745cf86120e2a2e4c5cf099e1722722c4370b6a12141fb86951bde104c7224ee988ba0e1a773c47b0b6a12ac6f883f69dcb2ccc18f4ee38c6e1bea002c003000a0a1a770c4ff06013b7e2c083849dbb12345cf4edb8886048c72886938d26057a76cc565046d3b5e734832c9d033a042f34ed18a3e0782711c6f71c4638e417485ab08051a7e34f823a9d9f150c0fc450d808e14340e74e9f8c5e0bb2740c40f063938e629285ee9c471b3c37b8525063a103c2f64e1d86720e126f5c6390e01378e2408ed09ba3091c1474bb386b2116c3084bab808a0c023a7c74f014503460688e728e9f18c4326432b861a0caa3a1c1171c151cf601b803b07f91cee08b84008e6b123c25d473380861002396c14f00451ca624c8ece8d0b121c342471f892e387238cc49d17651c5e2438baa82f312940bc4713892e37aa388c1751d011c360ba8e9e8d9311ec3644701891a388a37fc2d11ba106f627c81bc8d87125c71c423f835e08fa258c4491bc5065624e819483a306ac0e842ed892e12c2121c1af048509060d7824083d706b40f542df85be0bb2177c2df05dd0e1e24c838687ef0f7c1fb43f387be0fca257c497095d186e24d861a832312740c84197893a065a30cc49b0c310e2e24c838a870b12641c2438989320e220dfc1a9037d1ab636186ac88c31c3423046598e1a1962339c70d0ce51b4e38686d28c631cb431846478e5a191a37cc73d0df11b1e39e86c68daf1ca436b46558e52195232dc7350cb5043639a810c8def1cd439946f58e861bd231dc7430c751b563a186d48d571d0c35546cb8e9e1bda358c74f0d611b0636086ca8c931c0432446bd8e3e1af237ec73b0df9144639d85108d6f1cec35b44c98e2e132237ec71109911bee38c84c88df31c4c26444618dfe118237bc6fb08c11bd637e8460882b1be420a465b8dea105232cc6f70829043632d810c8c77196408640078c76001a318c631000d3b562e98e778bee05d473b44a9892e12a2769c4fd0b8d064e24e81929da310f4255c4970955377600c825887f7111c24983fa91ff142c47f4547836a151a2d4c4a31bb9073e0d881ce86070b8c18143eb87d616a215dc1b3057504561f681148977127c25d440387ce100a1fec3e707f910061f38400868f0b9c1a3430185c60c021c8c4a1072107e60d981f8872712841c9438f89420e3a1cac4a10729189625186248c43128c3104259836a096230fc4a30c3d188e251862283cf06cc0f3408f8366023a6ecc44b1bb10536252814c833312940cc4ecf832211741c34ecd867e0dfa14fc29f0e1d1d0623f85f30ba61d02765c6b30cf13b260a88292966f16fc59b4df38296))) (q (q (ReplayFast.packedGroup 6 0x142c0e7451d887614727abc05f1ead2e4e5c984aa8a3b10d422189968a37147428d842e9ec3142c2e54f458daa0d7279fcd951aae099466342218a0e08840e74f0f8b7a120c7244ef99d86169a771c5bd11d53b6e2f58ec18c5e12aa759c4430dee198c2f6841302c139e61758de49c3307b41604e1383da08926f8c1f309d12e2e2de85b713311a6e70c869a929f05cc2468188901f0efc257480d88763e5a405c4811d811c7e2408fc10d851c76147827703b51ba62f982d11dba1a8430d46c59ca217cc2da8b348d8337c474341418532319a09ec141001a04f2349c4871f82371a2e7c5b50c1d155e0608ed8861f371c6f88e5080b70c3c02d855712aa067c50b8a9b0b9e2a743888eb11f9a29d2332cb850cf1173e4aa819f142e05140b681a511ae189c21682db059e177431185650c3e17f42ff880d102215f42bc8a911ec20eac06281c90322077433e85270dc2173c53f45b9801601e22abc30f00b6121c1ef819f034a155c4ac8937093a05b4332895b0be610d42e985b51d76252c34985b9092237644a785250bce1cbc3988b8f0d9637bc5c28f47066e0fcc305895305d2152475946938ba6067c49b81a5112212e416c8dd1129a0b4437f8d7b01de348a332c89112b2121c313842d0bba25343118565086a16d476e85b90e921d143a38dd90ce61c9c4a78189077a149478180f10b31155e187805b033e06940918557093619947318a1a8ccb126c091848702da051437485d31e4a39e45358dd114f1192e0a2816d086e048c243869307ee1b9c3788e010cea2e2c0c845578aae286c50e842d141e17560b98e4e8aaf17540a2816d093a10dc09184870c96155c55185dd0c3e188c23385f10aca1b0454183bd00be14940af865f0cc2199470086390e4e06440c280e70b311b0624383df0896376425d8a8d078e026c54a818506721a96365866a8c97393c46d45d58c4e2a8c2ab88dc8b7322444ac855f1e8a25422abc14502da37b47288edb01ca3be2298cf3f1425144e09082990e3d13d66e88a7685af0b7c003c6c1000d0aae01f80b4812f037c11b409389ea3b8a02dcfab061e192c04b89551016203c54d8a99142e1234256819d0e061c1438388d7171e18e45c286f70cc605441558a671ba229d40b98eb91d8e17d40c486110b5a16cc08f81190136024c2a58a8900b60a5421485dd153a3d1c30c8a910aca0cfc06f839480b7104c2f085d502c618f402d8006855704842db8f38812f025c4ab8a9f02461a942da8e510e62198479c86f114d2374433a8ec714ed025e24383df092e371c38187050e0e1c245c786391bde1bdc36786630e4e3f2c4ac88171036286c0918e87033a05441fb83f514d6236c2d785b9077e3c3c6e88a7902e61c4c04b809b01260b7c36285131c261adc1558fc70ba617dc30c86cb0a6215ac37d42ab8e3a185c2ee8293047a0aac2f885fb0c4a1bec2ab85650a421652155c6b10d960b5c155853503d53f2e5c28def090e1a9449b85b51d0e3db476e894b12b625341638e7a8d4b37bc728464d8dfa1b12325cfab061e063c0b681a701c63f2c4aa8a9b153205142468b890e061c1470086b10c722e140c887011f9e29d475c8ec70bea062430885ad023e046403d854f0a96028c326864b0d4a384c12181eb05513f3e54d816d15322e2438286390e023f366e88a669f9705b47e5895712b23aec2da8eb9129637444a64fcb82da3f0c7278a9e857b14f415e4fc98246121c3214fc795463b1c53d4fc59bd22e227e1c123090e2e247e0c7050c723b02321c643171118ce14c863294fb0ed41dd8a7c9ecf0b9c23b4df98b6e3d9a599c50b0b8912de1f982e906f503ee387865701f50c3e187892313820f7c0cf89a3034a229c4e284850b6a3f0c4e386270bba3f044dd83bd0a4a2ccc20f84b7052636c46fc8da69f87051424e8ed51cc626e40938fb89f83112c24e8627085a17746ec89b90c3e26f42fa817508ce153c25d860b078e1cfc7c389be966710dc0a283bd00be2ccc17589bd092212ec1e18f55137d0c3e18789c29dcf15f4311430f861e3eac49189c1138a26ec6e383b90e0e1bdc2da8ee71e06056c71c4f0f877e3c3a7dfce25051e0944011430f861e3ef620f8fbb883a0a527dccdd1136d3ede01f81ce9f6b174c2f5406b83c201ac03880228a4f149c29484e8861f270418789c49f6715f411b430f861e270a7d8c601057d3eb611e828e861f0c3c07184851f56371c38187050e0e2e3c5c286f70b6a3db478a89c69edb17cc2e9860b0bce160430c4f158bba069c789c15105293bf62a184e89d2703147b68388976f11741ae4bad818a03da5ccc0c503210c3e7d589c31b8e1c146f78923061e3c4c4db430f9386371c3828b851bde121418785b51dfa0fdc74982e902b6271c2ee8bad090a37bc2da83f7022e2e145cc8f15176e37e41474f1580ea229a5dbc1e3066223fc7344b9985b21774144828d036a092c12381c9114e2e643dc85271c2213a42ba8624973301d44dc8b99176e17d478a4bad975a187a749c5f31d253d86708861e9d272e14242860e8dc705d47b0430f9f5a270c6e387070cc61bdc0a2816300b216d477e85ef0bd60ba428f85d1066210ac172830f0dc635e428f81e311fe3a4a371c51f0dc618a40f18293039209e412584e91c22347c312858f0a6e35d27d7c54f1379) (ReplayFast.packedGroup 6 0x76a0fac44302c617b402c8ed080d706cc0fb81f50a4e01aa831c1c9051940a623e8ff29e7b051473b4d7b897235ea1c3c339018a064479e83869f1b1844229c4531f1936162db8d258a9e1832682cd930972361210dc44304353396148860a992f1cb40f78230885f07040ed40af85ca0fa421740ab815602bc0114149992e052410581fd1a0905266a3820519c904560a481148c6b349469783f1189d17be3e587cd0045132631a84c88bd317a420485ee9f4705d47d14f5d886a3d72787c5dd1c513c2606a83c91e110ebe2a78525075e0ce4184863e9a33110c0938f0e8c0b181468c4ebd9d7a40a27fec5d31ff93f8e2448fe29faf022c7eb4e39887238e2811c2cd05b53f2e0fe8fca9e4f111c793410d87ca043231dc3e50c7525f62489022837b110c4be41a9835206f2731c49b1cc5410622290409f830a0c7e05061847a0aa40f2822b04e208a282fc435166d1a4e0958692a0930a9435a86b30cce1d44824505d89520ee438487270b3508761f3821c870b0e8418483848963052c03b84b0966f3aec22f8b36a0b7415c40e855310d1416682c88310b6a20da82cc5bd0b6e21f259ac5bf16693f662188fd8a0af153c2a888049f4b0e747d24eb585c60b9c75a43cb888a123c702439185ce0b941e580d50721415617182e709220f441bc43d385c60b9422583d31fdd410e1e79042a0a70b8c27184d108920ff470281350b8d4146761860ca09f181c23b4f5d8b6a3d726d1cda11a6e16146d1504d9872319c12e8c3ea09714943cd504982ea064e168861b0826064a677d04719de082c66e504783fa081468e504589460fa41728e918bba3a42821c2e305ca01cc226832c97bb2fa45fe820117b91cae6f18de91cd518ce09381210f990d162e98632819b03341a2839086b30c24245844105d6048c1fa872b0dce1b6c1ac4f5d890a3d741fb4ef3876e3bca820c48f07f91c5e04c809b1425185621b87168b2f08e42cb460d8c1a114c30a45978aa2165a5a4c51f03b90c165ab8b4916a107560208505060906ae0d581d4969307f45a4503f96d62d5c1058b489d5b2cec5a4820916ad184e0ba8eac83d714bc0f5421b828a086a29ac425084e0a52299c5330a6a1184309468988fe1c320ebc48d0bea1a220e8c04d03ad013e02781d0a07b05b424081848d37174c37f466d8cda12ba03fc07f0d3608ea81dc3270cb91a6e34d81ea81ff037c7394081806a03fc040503984ce097c64d4d4f9a9e099c12f8cac9a9f32d41318d4e95ff0ecc1d383b915fd40de29b8558865331f466582671add0c0e19484ff00760c0a5d6c39f17591bb621986eca06b10e41764f8b887e14947c55033874e15bc81986190812103c2558f75070940ce3aa87570dc21c2c1c28407095535b65f58c9f041e34aa6b5c03b09fe0ca41804d199ada34642c78d6aa06314943e14e418ba6390267bcd31198e08246054cc199ee33040fe8d28a05f330460282091a513b067608cc6a05b002c00c813aa057007400880bca05323444dc809b14e1409e292885c9977348c65d820b1af9409681283b90766215a812c85d074621ba811c3c309753b06605820319f93af675e80a1013223c2356c5bd0d593af6455809d13b519de33b81909aa336fc7974d139a263484130825f04ba352c6298fc1194d333e33086390305329631c8ebc8d5b3a1c09586f10d5a09ba64bcc97199e08046524bd797ae333c1068ca499d7329c5ec820d19a1336e0478543057611da657cec10bd932a67e28e6a991b344c658820b1ab5316e62d8c8d1a2207f46564c8d8402081464d4c5b99d6336c1058c8c98ab36fc7fa80b49873315462d8caf04d630e262dc26904ce316a62acd5118aa09b46545021807a04fa0c6ca77013223da0c1c18308aa063280fc5b712ed407621d84aca0370e2422884aa8bb7188431185db1c21406623e84aaa02f11f41d984aaa02b0104040c081016d371638286d50c7212046e250138176302a808c0430805403e021804707f94036269800f09ca04e42e38e089d3f2a94719c43b07723a7c719500ba01615442a78a64a0172b0c2a98a6a9e8b3d14382467b8cfa1b8433d849d018a0c2432d8457070d05862218160a013116c1c24fa5867215bc1ae8fa50c31401e28185c6a00338148008e08a00b171c28483fca007382470281112003011409c4fff88ce11a41604ffd8be639062f58e410c313fee1ed84f707b13fe6239819889ef111c27b4ff789aa14aa7fac03d00820ff271fce3f0c45032e06580cf0045390e03680650045088601f82208c9b38441b0c61f1c86188219dc35d06c20cec32682ee9fe710f42564ff188e20de27f7c07506593b2e76582a49fdb16fc3644ef788f63bda343c68705bd0e361c683d89fd716ac7304e5d886a39727f4c1ed02ed3b7e238862086b30ebc19c8edf06b125f621a843f12f93e7e7cf85ec9fcf126c24c89129fcb0b2470c4fe38a9e3f7a7f0c09b091606227efc5f50c213f762a786108ddb120c17586ec9fb716dc75c446188c21d227abc3091ead3f6624285b5166b2cd41fb4fd783f208bc7eac5ff0c493f4e6108d4b0412334a7e8c5550c211d062db87409f9f16dc2da8ace9f8f3f1c7e88fcf19bd3f460fe820917bd3f3e1018bea9f8f327c7e38c909f9b07f41058cf89f9708146954fc783fe2f3a7e0c0431f57)) (q (ReplayFast.packedGroup 6 0xea425787030c4a380436d85651d2540d61dd9034979f08345e7518d81d212ba8c5c043039d444e7d59113039d46262a481ed0455461e17382e30701389e1298e26a30b17cc3084ee98afa45d217ac3cf05e9065e2b29164832b1b6c70080c5032e06542088ee8819b0f240665161887645828c1c47f1cb146062db8f6c9ecf0fa47b34b3396660a128bfcdf315c545f61df82eca2f714942ca51799b2233ec1008d2e8b97134427185caa2ef11fc2d3411584a204528bac0d5078a0e4e19f8392a2e719fc30851718bea39962a886108e830a643a041f58dee198c0fa4b4996920a3a250c4a11cc945ae1d480c51f371b6c700845f08b63e6a17fc2ff07f92d262d582791691443e0628f6e9fd713dc1fd81171fd5388e21d8525229a0ee4383910f1c453bbe777871c9d2745ac1d48e92a2df03148b64e5780be395a8b6ce9322d710441c5459b8aa208e42cd4e4b9c96179a8b4c5b50bcd459e2be9165867e0f041c751639fae08ca8b0c2991d2938be27483351c5d457e19c915d818a3e6a80dc67d1c021b84381901aa27f120489f84aaa0bb149482e5151a2a21d427cbc4811f2e40f2360c6c11b8d3ca60188f290045456e2f685e704d6061a8acc12307ed3a760a282991d39149e03a85270de9455e7048403088e19728aac2ff0805454e23d81270b7a3daa8a8c6b3054d453e0888043027d45361dc82eca29702cc3e24ea78a4a3a9a8a4c1171be9436e1d690daa20b113409991049c9b3934704514782da06228a2c6391d110b2e12382caa28716ac28a45278aea0a3c0f0824b0a4d45064eb812714091bf62be89f88d5f06d40d9817685371bf4357829aa27f1c1489ec639101544ee28285031c0944e608b880aa26f00f409d46e58dca1a040c85135976a3a527a5c5050ab5114e89991191e96114a899c48d0aaa4464898ce5b0c2144be87f842f00da325a896c5ab080144ae7e2894e89ab13542ad512987720e9c56d51278dee179a15dc53d057544962a88d90a2471d2438590faa243159478f44e189c2156a5eec54917ba081c1068cdc9bab05146ea8190a23f16d475c511d883e43fa866c48521993cb61e782f306f517062e08f2ca237149449444c98992090a7bfcf7f06f5446624580a10311445e11e82a4847f05d4824412d847e042c09651158b86444e17e8402a22308f4145437f867e0f141bf510f822e3aca86bc43b21e615442da90d70e090b0e0f882c2825b04b4354510d8b6a25ca885c099031144262a8860c85970b2c7f451079fea02da882c2fb0e7a3fd48078048a207153c246809b076e06247c6c6710cea1b5c3a58f8c9f070e647c15101975e1bd287fc5dd052943f63968296a1f710ec8794e53890a394a25bc6ef066e12da033c2f3088e0c44033832ca1f315f4565471f822e1c7a806c01f201943de17e83caa1eb172423884671f2a0bf42818378a1e711fc25650f188fe3b6e21d8edaa1df07b41184e45824e3912876d0ed07560ef44bd50ed912e0e8c44d4f3788163cda2b1c3fd0ac638225d9c489176543ae72d8188a1d31c9c3a350e7a1ce1c127cec0c506723e740c450e7970a3612872c7270ce11a1621a85bd0d09437604d8f4d1fc11a160b686849f9f43747e78ad4a1c7174414a4f918bba3e42870c14b02d1437e2448fd0a1bb096c7e785bd164d436e21f848305d60fcc2f2831c8e9b174c0ba82d10bee1d3478587510ea61acc37b85e704c20a9286cc44b078e12ea7adc56f1eb50d7e762835ea19f433c1af4515888a1452188c2e50621435e5c2860ca17316dc85c50d5888a3fd419350d3813a307237ac5dd0c490e1e24e8386881b103437a50d18a9e182a1c3c339018a0e7c1c38191081a1bd433c4e8d9d1a057a867c2e90b560f2a866c1271669432e0fe8cc6a19301d4863c4fb0a5541de2449076a18b15f44c850c383ca0892860c3390db61b2c2068e1c89af132c26b50bf996635341318c5ea17b134427185c6a09f138c26f82e7209d42ee26884d90a55146e28d852aa17316d456944db89a6136c0d8852b03b9392621a8e48a16f0a5414785d904b11d362e985f705a21d3285ac0590a3e086a859c043210d3bb60e0828c9aeb133426786069ae7044412c4327888a1454776904086030c9c39e83009a3f35d468f858f1ae542c62a990af847202745f850ad8a7a07e2713c1b504a2389a855c233051e42a60f2823d05513b860e0822c864b0c9477050a782220afa729c4351ca5429629e8558a147107420f82929cc3051473050a1899a13742e3509fa11a401a84ec6270489426e26684dd0b8942661478295029e096284bc1451731316612e8c589f4f17743114fa38bea3e8c7d34419883211da84ac4a3011e021423b85ff03f1424e0608230a1231694836508f8a061414201508d899e13742ac4fa3893a3e8a845c5b71ed542261cd9018a10f141c0e750858a9208aa5a4cb490bcd420e2e98f3ca1031284186821c9a330a6468c507f83da08ca045c08b046d41f61d683b5112d41ee58686e315c141e633f8b9ea0ef17d47e8507585a23c32839c1c103b941c602c81e0a0df155404e835c9ed710ec25687070dee198c79c432f86623dac19740cd861a0332836c50b0b8d41ae2be862508e241a61c98395061a0f727ead0371faa1562833c5550c1941967ca85c704a60afa0fbc071038e) (ReplayFast.packedGroup 6 0x6aa085c10b03a140462498f0a8b9b13742e64fd19fa20274050888c9fa3226404c892a9f9b22a42db88b69f9742842b04f9d83f6157a7b4c1fb01753cb613f8faa8eb317447144311a34e0c42340c0d702f119f632780a28cdb12040b980990cd90e2634087590cfa1b84062856f07113c2e023901081ef017c1d280f687170c241d2838a9e0b0ce48374ef3820208d2778c48d1fa10fd609183f48097012c0a3815e9dc716d477b4ec59d8a184276fc6710cea1b5c3a586110c1a116c8674ec3a232117c86f4ccf812246225d6c48d0242422a389c48722b113c6375845f1de10d6e667815c85df15f476f8f68830b026c8828651175905c608b818282df121c0918184800f1b5431c84810e260d6c73384f105de05bc0b880069d230e94782431f863e045c0ae815f0bca056273cce5b1d7d399687585a69c9310fc2da8e789c3705b404d839f1f391506882866a868f15f431042f78a820d1a033c2f708e611a41e784f71e5a01cc0878e85015a019c09842f788e611a41e782f701620dea701c1b5051d35660bd860105812ede13a827104e6100c27f81dc8e27026c5db87129a9b386c2564cc38b7a0a6472440bf811e14f405f81f887b30f641fd83da993f020c05b4c9184ba356248ccc8b12312cd608b8b34923324645154c8b8b6e16f452b49198b6a289a48bc4a31d2124561038c8a89ab132c26a490fa13606e2473c8e70c25241e1b78e0291cf16d477144158cea105246bc8d71f9a3f2c66f48d7993e330c1008c90918f16d476e8ec31ca522ce459826104d232aa459ccb304ca35320efc5290392077a44ec3ab2035178e21f83a50d9e198c74c85e3062113b62b784ed1e8d1de62b783ab0be63bcc39086db171e387420786188c5b174c31746138c261de448c862d06cd1de647a88e7122e22cc2f985b71d621234307889d0e921c2c8dc4777891a3992316c62d113a23d447388b3024204f414c82d918bd18b645988f511ce245c8de848d0c26066c463816d0b6e1de43bb843b1ce212b42f98705123218e45c285dd0c5a06243068251012215242a888d7059208b40e1822b1c4a07c401148f59ba2184e47a8643123217dc8af8915033e068c463889d05a2184c34087591e15240604890c28c87457c48a86270c86408c46b915f122a067c0d188b3118e227448b915f122a051447a8ed51232189c0b985f5091a44cc4838dd9120217747d38ee70aca243c2a89171074646943a3515f91ea245c23f915f11ae46ee8919170a2bf245c87d8643059a1c145c286390e061ac448b847f11ea17d432188b302e63ae44a78ec70c2216ac08b82890a92024432188f5047a41848af82a8a03310e41d690770cff19fc80c50498bee05d416890488c87190c46388f511ce46ec48a91bd113a05148df8ed5123146fe473889d0532189c48b85c90b6e35e28dec1a31229190e321819f1229190e47a88e7116605cc240819b113a048432151bb9fb6245a8dcc1a321f6245271bc43b1c6d3c4e2ee8f12a2bf081c46b439387860e4a80ac63922313d7e1cd90191f0e1c0a71dc6af0c0217741608e250061167e84784031c120dd42238f5e89df167c12141bf89de06fa040d01501020cb2188c4411c7501a62268311004601a419651058db638040b6915e80e701cc226849305e613dc1e79105065a04bc18880ad1e0d317662e826704c6354a62ecc6904ba31726abccc718e6098c6ab51b7803a004405c51b58b12163c6dc51b3821e06028d8c56f233946be23d847d090227c28d6c48b091a2c62657c43b195d46ae240903d0c721c14257513f8912167233bc16d0876120433b50f18b6e43c27a2c43b227d19a621d8efa8b3b0ce41cd854f1e8a12ba261c6690a2907462ce864103a2130c1214ca59bd23b1a317c43b0a4a12a431785e687db0fb41f3813e8d8f350c2f28d4a8d171a2c6a185871a791a2e2c585891b4d13b671e838a85bf122404d8ca5129d0396025802701ca018a0d5c4ed03560b7c363868aa35304c428a4d6d9d0e04ac378867503052f3e6b68bcea34f102c20883208117022c0fc4159888210440ac832087ff11241ff51a58e4e45ea8d1c6750e96169a8d0c1a300b5467e3a5860e9acb15140fc4d559aaa331412e8d64a33b1b6c5c78388a33719ac39f8ec71dba450e08b9142a00b112424990051c15466603d80a29adb46646b68209180d4666107820b17d52f3e6618bcf1ad9457636d8e0122b90cae1e0832aa31f11f41da84ae9f0f126423e8f869e57321c6bc826719a53a16087813887130e2c1c4840f1e5511561d4901b0e0611548c746e586720e7c062848b013605b40c886e50cf219f436a86551d090846006800b055a08440fc84dd04b1465e0a2851296672ccc1445195890212b28c9c11722df056c18f471982461c62708ce112201406e36d8e0122dd101e33e901b0dc2101c1c5518f895e0bb4228918ea2db11fc2574623818a380436d86230aca45b2740c705170a2ec623f9170822b05f408a43eb8bb20faa299c43f1d0103b60768bb08a5f14bc2994c5587ce3152781c4331e053ce62218f389a27096c689467b874a19ea1acc39d06b13d2e7a5837a9ed33da4311507988fe41e48794f63860e103c7b18394a32311fc8b9419382ea2e3c70085f70325463e20586e488ab115425746e5818a1b941c44e93818a)))) (q (q (ReplayFast.packedGroup 6 0x19cc4a78ec70122045c7fd837a976f1f5424685f50c1e2edc2d583d897bb221c17182e709be13445ee837906f63556059855a97bb12341cb83cf2176409c42e810708860b8c17383810a9218443a486d320e23a62192c48d05c60b9c31c8b8503120c943084b4f8faa05cc26f84d110ca122c44385590a9e11845be82d916cd215e08b812309ee21f2412cb850c7205cc0c381231fbe21f2402c4810e0a18e47358b850e0610ec14e849905c6137c00e8869104a17d475c911f129e3b1c2d5861110c6024408b84010a92111c42b8309118e07e4402820d17ba081c5a785e102ae1bca6a6c481087612ac3828b850c720b8c17385f505be253c3ce86110122124c7be46238bba188a0c2c7cd0c26216c02f818499c321fc2da888a998716d442f4cb78b6a21ca650cfc51d55324e2468ec70cea1d2c5cf4c7fa02e3dd47c14c639b6e12e46d24c3985c6412c3d18db718fe0fc46cd44618bea126419c8460977301e402f8bb8976f12342fa82e305ce3b7430885b50a92383443c4b358926414a48bc3e905ca112448b4a6b889a245a459c281079521d68208fc1079521ce3078b851d5d21be08b85ab14d521b63d7805f10bd21ae0ba909690c32edc6508c9303fe2f42421c8b31aa910160ba81730f690e1e1d3886b1116210c3ed81731f0e3f8c202867e814705141c3407d8bea12344a78ec70c2200ac03e80a31c2e07aa421c5f70bea222a415c491070120260b68dc31d291f262da85a68f3f10dc86641b790e606dc27184d10f922cd43828def0f3e21b42e288611d0e20ac1638e308f3f2cd43828b850f92210c437847f07d20b94404882b0b6e2eb43cf85a70892245c43a4b358f92210c361886e96670b1c1238b3290c3210c437843b022e3b8a42cc43b1dc5210e3e480110042068c3cf8c63101220ac85e81390b6e0502404cdd1036d1ab62479052836f21cc356886f0f9212040db882b10860b8c2fa90fb1d72447c38285ab10da18e45c28ec7129e184408b80910a92100420184470926216443090191012231e1668ee08d5b068c3cf88430f92172c436887318c6231a2e5c2e30796410428bc517051d06de42184e309a2096c0db886d0b8e0b8c1e5886f1fb621ca0dbc4350042138c12d8259108621cc24285f5166a096c1f785cb0b7a30e40db87c902561ab47ec829910de068c3cf4c399872413412f8263196d02be2528151015d318e1718117024641044364be188723aa25dbcbb70412080c6704bb797da07f45f04aa38b6a234a395c4810e551a5614c869483a3110c14c81d0953f44d40c14a7d828a29f254dc2c90abd2a5608380ba951b40543824a838a76381a53ccb8902423e3a535c2cd051119b61df866c943719ac7f04433886614948b449c58e1645b24accd4f18c5236e3858b888e6f0c241d1856f20123c72368c6db1f010c4602f8525077a38d439b87390da207a4188481d8242121c661481b8ea20a3c3599116902f17dc11f4069800e2a7c0348959102e2a8c2e9881b14f23cf40cf8a1a9037001c54f88171546174c0348959033e286c0a28dd114d60a647928a9b088a123c730806912b2374453581211389205e4e2806912b2001c54f881714d60a642ee84430242067c3138a1b1f4e3b9c74a8565152a197c44e81a511b5205e0038a9f102e189c7d3481988e60de240bc007153e01a440e8819051e092c5d7828f0c4e427416d8467176e016a003c06912b2207440c843d138a12045c487050e0e18e436780071436051477d80c1102e29e43868e6b154629ac7d9828f046e2a5412583a7175e07240ee81db0a3e14a402c8e991505205e0348959000e3e9450d41478242202a003cf0714f201a44ac89c517121c1c37b8705090210f440d88171ba2067402d8a6b11b60fbc28981210532051c79b8d4d0b56017c02e8a8307f62a341da80069e0f27140348959171205cc3818b8f0d623c4c55185d30bee18643acc565215501a6034875888f717641298292864b15247a7406983462a7c034832514f211ec3868f20864b01a40d18a9f138a37443498a6a80d3068c54f81a111b601a4546918f0e0a18e41928fe113890c960cd8a1b02da2712034ca9b138a01a47838a7880d3066c50d8a9b064a2a0c4e281a3153e120427b812f0266045c24982f30342236c40e881920de12bc8d587030122380436d806907822a5422a80c51ede15947c88aa2a0df068446d81a3077e2a7a81ad06f231d3c1e0d18a9f09020c9454184f7022e3a8c81a40699e0e01a281ac1a30d862a7a6f4c09b231e37a40c143258342236c0d18a9f206a0c943acc19b14350c964e28703064a29e40c98f20864b05b40d18a9f09021c1c37b87050c7210e46e88a6b0eb214948ad4045808a0c92730ce610b56400c1474fa5828a27142898dd114d53c867878aa2830b0e7c0c2440d8be6174c1ce83391e8e15bc2068f5888c311847f1440d881a1d423bccf47067215bc7d287790eaa039c7904ee5828a1b9233dc48708823b941fa44598cf6196c22c8b988a8315047334f55a01e3eaa53ec44111ab017c7aa48d382da18521d6ca7d11aa0eb4469506f9bd23f826e6cdcd05892ed65da815e9e8700dc7a14f6783221c0c20584aa9cfb007401081811ecd386e06082ee8e33121c38c431b8916386a0e8c16d028a39f20d5c4491c0900a618d80290aa6) (q (ReplayFast.packedGroup 6 0x44143b681a10f32051c411884109be134442985590a9e446440082cd1b250ebe00387bf000e0b8c820884b09c6134442985c50b6a321c09180d183461e62057c00701a20ebc057819f109d03463f080af0faa0f443d3801109c60084268888701a221e42e2813b0b6a048c6e88141106503461d780d10fc202bc44387d507a21e9c0088021002e1df46e88833217a04e43dc81210b6e217403c805f17191f860cf83ae8cf71ebc3c087d910fa21a442f886d073e0c24175867a8dbf0044010813b036e1ebc3c087d910fa0eac0918bdc892b36f424a8d9e87a3066c1d743a18dbe1d4c39b40af875e066c0db80af000e0f443cc883f07421efc6f187070d9e004400b819d0eda01e40f0879d80be147c5f043d19ba21f8482c83d10f3a20c43e68bad10f91f860a88dd11f761ed2141ce0505060ff2356c27704f2100a057c6ad015e41643dcc4470f6902be6e880ae8d5b02bc35684471ba21ed61718011004204e485e84008d5b02bc356879d0f9a12046e8883102423daa3cec43b0ece454c3c4cdd10f751ab605783d18f5e1e1c3d1843b166e37443ca40af8876001c3cc86ad015e0f44425476782463bda057c853088e1efc5c48705170a02bc2ee917710a90f461e88ef68d5b001c3568007109616d442946ad8b560b8c22383fb08021efc4208117033a37a43b646438b6a3afa24ac3f1190911f6661885a875f11f40db83af0fe20e9c21d80070fd20d9c3fb87f508fe2e4c7a3447d8f6a0ebc3f880070fd21fd423e8789175a37443f0447d875e103e7878628875f1fd4171847d0fde0f2c27184d10b8e001c3f482c70f6a12340db84df09b2172c3fb857f0ade125420787ed075e1faa2e5c62705b51256356878908860b8c1e585ab091e0b9c2e985f31e8e1d443a98b850dee182c2f385490a4a0de41e687ea88fb1ed43fa80070fd210b43fb8f2303461e22207c7ed0f6a004400e83d3073a1d9c05b809b183e12e460b437ba0aa35541bd440d985a12e46174407813a30521cdc39b08fa102420784ab1eea3872202c16d0e010fa621c8c7e87a3048c3df437b85c60b9c1e8849106f50f6e6f58704870f0fc46374157890205b41d480c5080e406c7b34007836e00442718021003a134400b8157094e10ec00383a70fb211fc2558703171e0d643ed84a30bba0e1c48b90450bde171422685b5217640c46d281a107b50e1e3ec843b08fe12ac3828b8523061eec8b887b9059a0044271802109a20e1c2e2813b1dd90e1e3ec843b08fe12ac3828b8523061eec8b887b9059a17d425383e903820a342d583870c1615242a7914b1dc10fa621d87d908fe12ac3838705170a45c43dc91830f76198c08b8787094e07041c3819d0f6a0514777438785ca069c0a8821d21760772192c4811cfd001e1c38157090206dc21d83a709561c145c28639000e0c942fa917123063b742da8611102220c42a482cd129e02447704325890205cc3d78e7f10f9001e0db8157070e120421d83a709561c145c28325000e3f8c402879c800f134426f83250ab2120421d83a709561c1431c81730f5e21a473588370312446404888c7000d0c96240843b074e12ac382863902e60c943d781870926120421d83a709561c1c367885710be14945f0815b1c450c962498481087612ac3828b8502e617d48b883251a9a18443c6875f0a9202cc8c34387836e055c240843b074e12ac3818b8f06b21c145c283e911160e1c76e8b3519c10fa61f482e514d606dc0ab83a7081a10140d08b35094e42ec1ed8d830a4a217c88f885a880b06840ab8481036e10ec1d384ab0e0a2e1431c8404881b06840ab81b7074e129c1f482e5081a29ac1ed440d890210ec2558705170a18e40b98405166a138c26885c505c6137c0c4809106fa156c166905905b236c2202c173080a414c2068fe110d2447c431440d8f023f8c3b94405894e245c24a43598bee3cd2192cb89064a1c120abc889053a06dc0088021003a005c0ab81a306b210342f787d90bea172c0cf8627080a1ed45dc81a50f8a1d8c24480a28b97123c24f83e900420074827819f030110360ab840d10fa0a742e5440d836e055c0d1835905c60b9c246840d172e190c33c8639170a20944a78fe30a92024441588628c87067c3f7829d036e21ac0d28642881b17d40b982e3081a2e5e82083cb169f045c2d58c92881b123424c887f1e8e10343a8886309220c921acc2e30f461e1c82083cb02e6045c2d587af1dba12345cb4157836e0044271802109a20f7c1f781a302762d3c1ac85f50b6a17140ab878702e63b74230873f0f3a2e3c79a87b30c4e376485d8c3882af0fbc27184d106b217142da85f5002200840d1813b086a06dc2ea8c2318f2189c3ed856f1c82055c76a819f0f6931e626f84d117721f142ac8e14984716d47318c870c4e1f6a1acc01107de00840d1813b036e1f643d7812318460f4c85d885f0a4a0e8c1ac8c7907a221a2611c1b7003a005c3c083ab17ba067c31387f501c203146114bdd836e137c26c857f111615bc64284b918f52ee63c38011002e376485d87c320620e8c6d383d117721d8a5a7c487090a1f62444c1b70faa05cc5a788870bea12345ee8f0f11112f7644384991e8e10343a88865170a2cd43078bb78b6a21e25a7c1b7169e1e9c3ea82e305ce221c2fa85d510f2124c5ee8bb70e92) (ReplayFast.packedGroup 6 0x2400a485592ce447c4b2483f9972097c658467f876619fc7f140939762024a41cc4311d7520c60058f1a9057045c3df4825891a3f842a7809b1f19208e7ed8930902318042ee85fd2131201614c81270b7a319a27fc4ff09fa38123fbc57d13251fc60ce891a8fdf0a640b047ed890232a23f5c19d14711f862ee8ee68fb7459c56547bf888a158a3ddc4490ac51ee67a5855e8f4f0f0c19f8f311d991e6e1068b688f13193c35447878a32140427447838a6e06e2085c25f02151dc601e83ec8edb00dc3ad476b88421d9e21182948ebf07ec4874419882e1062226cd2b17d6081c66f435786ae082410681ff19290d5e1ab8bd503fa2f8a1abc20104162f221aac26919210cce226807706650d4e1a88c131b320d546ce435186a236b41a98c1c86a30d441ab8c188eb7044409d474fa3220bb2389c17b1f610ed623f843b17263c7a07cc23901f10b7e1da82de835300cc0d443f588621d9a0dec48903790af621b83f4842b085415e46e18a6e381a36fc4370e25084613882108cf716847694677890246b21c8c391000d0aee10c82ba8cb73ad4003464b887e395a319c3ab221d181624c90c08bdf124c88945cd888637e22cec43922990a5e2ef82968adb123c86a456984fa010c09c438b8c3238f41c545418916150422e845b22623f822a0c48b01360d7486e86d708be1d1c308452b82da442a276c0351f2513664b5812313ad0fae30183ea835313e434381a885ff124c17f447d9f52352a206c53d09e50f8e26685cc82af3f440ab437ba0fa227c1d8897e80e3076c0ee80710a5506f61cf8f04836f34f460c820d1b59055e5f78bd304163052068cda70bca35ba057c151216d024e7f1807c802f01ec064874e800f001c0d081bd217a0f8c0688093015e063c0db801d002e03840ab88870efa20cc06285b706f630ca0abc6c30e0610340ab87811cea1daa0abc56f02ad103644588390f0645ac73843e39e1e001a1bdc25b0b6e42f416c8c2a800f03440578093000e0044271802106f604ec59983e287cb2edc44343e38a3a41641f183e510f221f4418848114f10f963b38e9d10650f8e3d387a30d821e521e9c1c11eed0e2608c863086f706f4003837b0c02034417180110042134485e81390f6a100c20e844708d2124c7ea90bb07aa40947f2905b1b5636842f2860486f7034426f82e30022008426c84d10c5215fc1bd90bd02721ed42018447092642ec1ea90250ab2369c6d685811b5d0dee0688629000e0b1c16d40d189c6134406885c7037b37440034185818a13b41c484111731034617183cb000e03441e98185085a068c36f4185836e02bc003809301a206142da8017031e00741e980e109be136421681a30afe06f43c1864b0f6506f62da81bd1e461d7a0dec0c50ade30c20c2c3d305c60f2c0b68613075610b40d1887f0f460e2484b40d1815e024c00381b703460b8c1e580d10f3611f442d864b034a1dc2068c2e3079603440c29059037a14941d183e310c61e8c0a2837b11aa23d21bdc4df09a20dea1f1c5b50f5e048c1f281a50f01061685d852507c5034617183cb037a03440c2887d0f4607446e88830830b0e6400882e30796008409d82eb1bca31dc04d81a502461d7a068c34901a216d40d2867a81a31e8c0d28184812703443ea81a501261f140db840d0f860e6418480af01a21f540d18787028a110c0c784990022007400b80e10ec601e4062805f0e52178c597865a881b03443ea80930f8a1f64057818f036e137c00e84d1002e15641e9839d0a9e03843b180c5081903460db8093000e1f1421d87d921121c145c2854f0c1a16dc3c4409381261f5405780d1000e1f6487d87070cc61e1c6e88fbd0f761ed4319916081a3024c59a81a10fb2005c00e8021002217bc2da87d5015e06dc3b190fb018a0ea43818f9b1c8d024e0d187d9015e06dc26f84d90f0e2ee422181450c4e1f6c2bf85f31e6a024c3aa875707a61b843338763075603421f2c3a51ead0f8e1d18c6287a33dcc33b42dd951a422207cc09901f103468878762812742ec24c90310fb61f0c2b785d306120e845bd865a800f02bc0688007031e137c27186070c52127c25a8e7c800f001c0db80af01a2189c42783a70876214c23f84ab0e0e1bdc3828b850e0638043df816d012606843b68455220a45ac5cc884108262cd472585b51095024e313884f0f7e05b41d3843b10a611fc25587051bde18e4251818f09be13443cc814503a2394433b88231096030406480c7012617c473e84931082156488c859d100202444634093874e10ec429847f09561c146f787bf1ca2212c5c2870309461d6c24c82e305ba137c26883af1cfa124c42085591ebe153c2ce90c107c60f945ba860b013e15b42b48092875f187411b40d1815e001c0db83af022e0f4441f843f074615040d2876d1eae03422a0c00707a220fc0db83a3075e045c057884f1e8a1efa1e8c0070f7e0ebc08b80af000e06dc0b683d11bb20f4c420876d073e15021e8c0af075e045c00381b7109e0e9c7a243af800e02bc0c781b7075e213c21d83a70f7e46543818e010db60f443dc87e120861db40ab910f0aca3e9c42a47e189ee212c3df8799034e048c1e78c7c8f73001c1d7884f08761efc8ca87070d9e06dc41f90bb0a4a41c45f043d188761efc8ca87050c721c0c0b683a71082))) (q (q (ReplayFast.packedGroup 6 0x2448424413938a1d2206bc0d702c6277a202c56508aa1bf20b1c92f087a280c20290f30e0a1c1c5c286f70cc61e74502862b048e27440b184130b991e762e985cd03e11016501892f087a26bc87981450e0a1c1c5c286f70cc610145028dd102c7280c3e685c913a216dc14c91090bd2058c4e0851f00b20b240f18d1f0386085471d4405925e280c3a081f19ba2274206bc1f1080a21140a8884901ae43fc57b40d797121c1431c81510902129c30b819d0c26035c0cc816b221629d40fbc2cd14f1035e0ce861317121c1c367884b108e037c576828f0492035c0fb81c715ba1e740ee4abf874e4672424c4050e5121162028af503e210f425382cb146a05145c48e1f1df61c1431c8ae515ee0b5435d81a7109221141658ee9157e2bb2572cb890e06129c0d38b8f1e3e15948ba8f4715d910160f884051ba2054409e8ae521fe2c065698bad16552b9630b80ff17121c0c5c78ae51d623d1c5634ae5894e18a4544cad102422f52202cdd103e22e2438286390e063804522882f105a289c70f8eff1512101416a8f910d7615f45638abf8192031c4058389823e0e22544cb89148a2b443828b85094e185c2f98a7905921ddc5334a798c520b6a522cb890902291409087070cc64582522ca57191629e2202cb2b14b2101456947a182420a6462f41f192e626640f8817b1ce61e844cd83670f470b646eb47a19ba217cc738896483e307c46e8896483e3250c0b68481094e39c42f885f3133617747c8851d232a1c1431c8b850f461e842db81892212183404889550a920b24115822d1c4a150c0f881c3038a00c471382be93e3442c22f8776930f02640c1472995ea277c4b98bad1555178e2d58549071b0b342f142cb951229140cd898713e20b2c5898b890e062e3c1c68ae502a206743948b170bee174c30c856506b22c3c06f8ff920d12a261658b130e522c5c1c68ae51b9e27c21c6c2cb162627c41c68613033a06845228987028a144c6e88abe871b0b2c58991af077e12bc38380e313e2374455f8a89130e069c09e8121053239cc7598c61071a31942c48c4c95131ca458b85d305962c4c21d91af077e12bc38386f70e0a18e44f8819b148a05b48ad851f0a4a078403b8b008e533c4c5228f0f130e2c543948a891ba22b92544cb150bea0b2c589847f1e2629140ba90fb1fb61c0c3828abf0d6218e45c2917115120b344f8818703123ae43088117012216ac2a485e3a0c20a22165c2cb033e2912165c2cb0346261a165cc6313e22c542f1814518f2408c3138b171daa0b2c5724c7981c62c54544855f0176154411c809917e11ca64f885e383a22afa22cc0c5028a1274220805f074a0c2439485e308b131de2a7854098eb05cc2fa913298cf05b43a486731fc2318e0d2861298b308b462c822498bb0ab41474c59a276429247ac48f088a3e6427f88f497af111484f913b11e92f3624884a086db41041b68734978333146978209181129ae62c8cbe86ab2f04535820b06a92f0612e826117ad09961328d53196209a46ae4a6b979a326c1068cac84cb29ac65c82651af12e065e08b8102b62fa262cccf503fa349a628ccfd219634c261ecd1517f608346b14c31810a30c261cc08503f12f7e34686ba86af0d5c5554b579a5e30240ff8cfa96a33454627825f1a1d2cee5ab8b5103fe2cea226c44d17be30e40ff8c06987333e45efc20d04022f7a61bcc39186d2f2e64c8bcb194d2f8e61e8be31939312e8518e0a986300d405e4357944e2b4c3868ace840b0d5c102438b8ade0e2a5e2cbc503fe081c6284bc5978208045e24bdb9eaa381238cc2d10e3113b60ed84ed020a00d40e94bcb83fa08046684b3383fa08245f249159862329a102cb33040a083c48a4205979608145ed4c47994e339c1028bb889db076c118810509d930f66778c3c9887308c0ed4c3d991e080465a4c3997c2080461e49598416353c62c8958907f317441f8c4097ef082c5fb825d17f930d62fb817505a23b2c371480d81322032131cc35187231341318d0c9873099c12e8c4a986b327481c8c369867006400680b49863339c1018bf2985f35245f6c20f17e52f465e88bec901b20340c44c2d810a088a615cbd9194e07fc64c4c2382ce00dc09c4c1f9e5609b6136826904d63102136cc6904da32e260bc4cd099e37740fc471b8a021c6a606c50b1f6d2fbe1028c5097c7411c66e4be1988e310c1058c3497bb17dc1688c75047e097c6b44bd5853231a254fc2990242110c54f4bd1981a082c5e84bd399d6082c1048c1c979301a411c88ea97730b646a44bb78566143a07dc3bf01f637025d5d1311d8d13f63a4867303050cc627e8330972704ac1fb4b8d88fe3f8c1d98f8896f70edc2a7835c96eb0cfc7524b379e763a2c2ca46679e3e05140b687570cce0642599c3571946338c1018bf0965f12341db809b0a9e0d747f04a8d89023a8c6e34a6b84ba0984669475b827a1d6c14341df80ea077a06dc15101b5245e2468ef491eb0f2c5d5851491c3124c250464d800e19342bf421f8a0e087c38d435d88ba117c762835c91b705cc88148d58b863822445c3cb21ee0be41eb48898242321a43fc1730c2a3b7456788db0e9117fe2fe85ff175e38fa436c9670baa2b3a431c11711c20ee48b78e2290bb0ee48c98e2290b705cc24690eb1db9215e2229000802b) (ReplayFast.packedGroup 6 0x295217acf0f02830d2406b803702822a644cb8a0102e621dc16c8b270bea15443bb874d0e7e1d243a386131c0219cc393819d129e295404886e3165217747d38ee90aea15e430f8565163e193423384710d122c1c1e787b905e91a261d1917a8283265c166813d14020b3456781210b923f3c0a040378d12068c01b423f8e8e1c9c2cd40fd9d1e03f201bc23f0d1200dc02d81a50c26211c16d81730c4e21143a68b2a908f069430982391a4605cc2fb82d10e9a067c52b47a18f42281211fc689034a067c309823f140a189c6ec89e90a4a0ef43f086a88d1300dc1a480d71532280434481730342184c593882f8bea1d3624687771cb6442a344c99714022a6459385f5091a1ddc39f87491c021ac433981731092184c0ce8a551dfe03041c6c28f215208c201bc03703460d2406b8037071a3c3c594438d8342184c0cd8a550ba63b540c986ff08161cbc06080c5163e378458385250e9a0e345674037806e172c1a480d714022c9c416882f034e02cc24685f50382231c3448549022e2eaa417cf13006d20b650089970f9704f42e48fcf159e048463840378692035c3e58036901f152446347cb834a06744cb8b292106295211fc7a1125d00de11f87cb140a2cac42281c10d12045c64985ab0eb600dc2174689851a1a2414247cb94f2067c309823f0f963764407894305a235fa407d0830c2628fc02f8525174e363478b83d3038200dc3ad47cb833e1f2c4a182d10ba635ec69180ef0dfd1f2e84187a1108a295c0e087cb022e324c2d5875b006e1c723e5c28d14ae1a240e082848f43420c4d7479d94ae2c2453e8b208d5324bc4d789e914fa27e2344c23d091a05cc2d588ff1dba1cfc3a486b10ce60aa448081888cfb41d45024633935e250c52c8eb114ad08fe319813d0692035c33e8845047e28144cd81d1165508fe168823f18d6097c6af467d8cae1e844cb819f1285195e500819f135d18ce1a480d7159e2b4c4b29083033e289a257c14502ea37043818e0110d606443198b2081af0b2c06b8333095e184c0d084af0c2619f44d781750cae280c23f87cb0f9a24bc0a28ff30e061c147008b85032245c406089c11fb644bc4e844af8cae12bc787892e895f19f44d78657140611fc1df84af0e0638040ba814510d6064431989f88cfb054487f86578cae19f40cd892e8cfb195c502843d0cfa184c1df8dc10e061c1c5c786cf0bee0d644fc833f01be37847b18e6f13d119f60ce8657940a195c4d7440983261c0c8be840b081239da32bc689140513be76a8a0486af1204407433386663c3c06b83330336129c16583570342184c3368a9d108a18a459582db1c8e0b3485c438d8296438c32b435782e612042fb8dcf0876174c36187030e0a1c1c5c786390dee21bc78e8f350c261594526866d22ca285c51f852522b6289c16686568667035c25382cb06660d5c1c684ef1e2918ce0608fb289df380c5c48705170a1c0c36d86b11c0205cc24082cb033a3ba400384ef22e2295c5908eff018208c4147823703ca08f41258565175e0aa40ef845b070a2c22277c4810fda2e243818e010d621c1431c8b8501c606741658e0302e61e742fa8ec7129e183c0498633023e04641548eff09de01ec33e86a88f3b3ba40038a5700d23bfc060912e871b0b2c24080d702e60ccc1ab8b890e0a18e42ee8b850e061ac470087ed094e2044568887f0dea061c8b8857d023e0464563838d0c263a4c7898a26871b17d4416882f02e6038c0ce807d144e0aa477f8e9709dd0d5e1998481094e26642fa85dd0a3a211c4b283570c2619b487d89550e061c1416686b1034e1e740a88e2086af211c4b289990bea05cc240819d1dd2250c4c784ad1c8e0e9c38187050b561d3c7a286b10c7215242a88117129e2554048838c86671204253884b17121c1431c83570c2621244e2833303ee2a724e2c48110962e24382863906ae184c4248703171e1fb425385f7034e29fc4e2805a94ff3c7479a8565012e2b1a1abcb890e0a2e143818b8f0fda120414e84a7033a0d5c43789c5153a45c459549c5894e07da437c5f71b9e3c7479a856522ea29323cec1730f3a0aa2319cb890e0a2e1431c87030d621fb40b98481144e295c8b880931d8e183c50b86330551212e4cd85f71b9e250c3618703171e3c7479a8565012e263a424c1732215211e7ed8998908b17dc2fa8b2a8f3b079422a4633847a21ba199cad30fda266a076cb011335035e06b80ed0596277c0a581a10c2610ec8be87030e0e380436d86f7066643fc5024333833626bc2e9863313f20ccc2f38a030b6e07c2199c51f0a4a0ccc4f440ed81ae03b43ce8f0f15ed1e763ce819b14691e7624081a10c260efc25787070dee1c145c286390e062e3c30b84a708762bd43148f6d0b6e14ac555902314e91c3e0e486fd89da2f3a32bcb49038210bc0b3828c80df01bc0ed40ed81ae0b2c0768dd10336289c52b8e711e1e17cc52c40ed9ba20684309814b0c560b2487f80ec8c57052c25390ff14f10e561ca800681db05b424086c30e0a18e4076910b153903b636187090e4e1c3c32b87070dee1c1431c87030db6380421d84810c56299c1df8633013208e407c8ac71f2e03f4060833f022e01646f08f7b156a1494076462b8ba605b48ad851f221618cc2928a9114fe0cce1e0833288ab18e45c281890c22)) (q (ReplayFast.packedGroup 6 0x277c50180ed00060b2c0f8844b0436189c50285f30af627e418683c70b520b240f680371bbe0e3c040822b1b9640da2d4c2cb076e280c2a789c10abe08e469c457b876e0ce40628f5b1e69086e0b180030f9618ca0f8c163135e1e7430984ef13be24bc07689e900be15ec2d48a050a4a174c10d829903e118ce3098a030596270404e87008af7058c4f4800305960edc32b44ef82c6280c3ce861309de058c49780ed0c4e1e82277c163135e058c0ba85f500060b2c244892f014627e438887e1140913167008efe82c7058c0cf80ec82c703b40b18943034a2664309800305960edc0b6882482c713bc3ce861300060b2c04d816301da15ec43e887b14ae2c241db81450dca2c841e38633059207b40bb8253098918ce00182cb0abe02ec02d8553182916a631385a88af71e74309800302820b2a262d07f1b9615ec26245a98afa16a2277c4ef0f3a184c0b186331656174c18882991ba22b42319c79d0c26000c16583b118ed13be0b1842d01d907de0c98a1a82c703b40cf81f7128625cc4cc800305963f8c39f8b8f20ea058a239c16d02e628d20fbc0030596058c23985f30c661e7430981f711b628d40b6874d09de29d20fbc0030596184c04d84730c660b640fb479d834a03b2319c6170c661c443ce447395ea420c52b416381da000c16581630c4e12bc0d28613013607dc23947018596157c05d854f183911ce811901283ef184c00182cb059a157c05d8c1d0a9e11ca0b1caf7165629646338fe281db07dc0768163140111ce034855f0176154c11c8bf08283153c1db854081db05040fb8003059606743098dd101da25944cb8999231e1c1431c8fe108be39c2076c00303ee05046e882cb033a184c23980ed15a204846f440ed833a184c739918f0e062e3c382817b0e52016c1648fe51bae17c40768eb114fd11ce0fb814101fe000c6e8819d0c260b2c5938b1f073e15042aa8a99059220b20a0c701133205040fb8dd112ca000c165851d21ce4652238c47108e60afa3e5c2c905b51ca65c286391d851c060a081f7148a2e243828639087a000c1658dd1144e05b40a28efb223203048778a668283265c52a814103ed12be408824483ef1c0457a87290e0207dc50189990fda2b420fbc70114061c044cc87290e0212bc00182cb17121c1431c874f03ed07be118828f085e07bc1248e4283ef07dc03444af80060b2c5c487050c721d3c03484af14ae067478a44af90f621f40a28669095e030489786128e9f05cc88c4729964e1c0638087cd13bd1c063e5851d00060b2c39487cd00060b2c3e5851d0e9e000c165897317121c1431c91190e011f363e580030596147433f47298cfe1ca23a7c45f0766153c3a747cb95e61f2c500817300060b2c3148fe30e9219cc7f086130f9a000c1658997140205cc7f187490ce63f84309873f1c0217d443c887703a23bfc8998acf018244bc54c47cb9402000c0b9899705963f8c3a486731fc2184c3e587cd833a29523e5c5f502e607448998acf20462a62333c251051d0bd624685b710e5035e2f9874c80d7123429585b7234500de23884731fc9000e06b81a50c26068c01b842d00061f344978a051406110c2f985d31ba20a3c4e8825104a60a642db83111c8227a42b2806b0465000e06b8037085a0694309819f0346374409e85c90c66000c595899915a2174c0a2812105321fbc188865f161238041e68eff18c203bc6264003834610b417a85d30be612340b681a50c2606143a6805b059207b40bb8003131e25941e185b708aa34bc6c387510b163cea001c61302da06140e88ac70786000c55a8de122ca03042b28666800707b42e98613062a149402f83bd000641fc11885651e922cdc2a48f3285eb21144cd41858756061201bc0d7034600dc4b980d7033e28d44ef8af505ea1e760e88aaa85eb00dc06b8af513be067c51a816d034a184c17a8af70be61d34380ca75059a13be217828f20e61db41e942f5833e28d40b681a50c26189c84e90230be21d3453a40d78692035c01b8af314020bd4380819b14aa05b40d08613159e2c9c2778fcf0b92103c6ca44ef85920b6454c85510e9a026411c8d490be22fcc6898b5916b60abc28742f58692035c01b8af305ea2ca4277834901ae28044cb87cb0e030d2406b80371ba22bca277c99714020b1c16482d9164e04f45678a990be604843bb8c530e9208e433986130e0206740b68a5485eb0d2406b803715e60bd473d899714020b1c16c813d159e17247e7888885eb0d2406b803715e6265c5008a5502832c9c0e88dd1159d00de0a081a30f3a0bd40a0803700b60b640cf82cd027a18cc4258145108e13ba425c99b17ba2592423c847151118ce3198a26908f1c44422c1d115a51e760a081a305ea00dc02d86e3859a1aa6408909c8caf149435442f58282068c1a480d705ea1b8c4978a050ba63cf432b46e3828200dc17a817305b206940cf88450c2608e43a68d3314ae0b4459542f58282067c3138dd905ea27a42928dd913d206943098239077a34f41e186a88c9b1ddc874859685eb05043138dd9213a17c42ee81730c4e067c0d286130e9a26645848525077a3b9c3ce41418692035c500803705ea2a64593848d059a2b3c0a08e590e7e2e3c787864d16510bd60a0834901ae280417a8b290bee19343a88b850eee2c9a326d0750336) (ReplayFast.packedGroup 6 0x359a02ec75902c2017451480b714f1086e07f8ac883d30cd410d40b794d20b2456b819d155a055456a886d02e605442f9849b091a23a4057828f003200340888255029a0a5416c80df083a2b242b18493158202dc04d8fe106721a920d4cfff02ee094443d813880bb1d640b0805d14b63ac452e405d80ba1fc402e8eb102bb067448e405d824218a452b8881110a2cb422182990ba6207418881a90cee2c6404d83b7030619bc33886f70cc63acc36b8fb502ba148429185b100ba0cec2c78d2083532c2c40e80030532110c090834907f60bcc2d58fb50e621ce431c86ab03d2060c137815d035203c468b435b800604f40918c7282c3067c0b08a2b145a123419586c500050cae2e985f3091a110c22281a5117a0d6c4228a2307f60bcc27b85ab022e245c43987510a3e3d1c1958a2486b7069445e84450ba617cc246844302aa288402f8df710e621140b183bd0b56288c5128515078625f408b82d914f905860cf812114ae297c14c85d3103a376c0d288cb14fe058407ac2d901e905866ec90d91492058452840f5897234546b080f501e60d6a53fc1a511960c44520481d8ba6207253ecc6d1e862e8a52cc5d904a63b2252bc5b70242245c39886611e710e2e72e80028643053405742c18a4a10fc1de85d307160e8418482c10d9e03ac190497387ce127c18a83bd0a4a25cc43c46a5967a1a923acc75914ae255c0cd8a1894af1d640d18779833e24da3acca5914ae1d644a28a2914b628dc0b98a030e9219cc3778e8700061de453a81a1092623247f08a468ef328a451b8a5b0b6e1de253ac44902961eec70485d90b4a0a4a3acc19b133e25d44ce89670be605cc501873f0d622e3c3ac8f1e94af296453a8a5d14b6295c5144a7594b2066c4cf896714ae267252cca59033e068c49d8939128e280c3a486ef1d0e000c24786731d8e299e08b85150f7e16941474a59833e068c4a389491272295e2e985f30b6e3afc39f8b8f0c32159483f42f5887e149417a4a558b6e1a8e24686a2949b26844518141131929166e88a0e947f2fec68a82091965177e2ef8294808301041bc4a358e5a4202513cf0f1459286e1d491b0942f16d442d4573813215ca502c0bb092631521ffc49307fd280e2468e5893f3382c32e47378be61dda390c56f157d04de09b849322a91b76243848b0595195e1d182c18a4a0b022ccc4350b6a0c0a208c5510cae14aa160c56f0b321c8436d8b8f0e6d086e6f882c082c3174c19c856f073a086c0b084111c3a3d648a286dc8adb1494521440d888a123c7fa80b7106215b2080c1011f25085e10b8c2c8433086420649e984f2424215ec48705791c8e2248722863f10fc18f49df89123b7a4e8c6af1e51192e1de864a938b140c7e54399873239224e0c3a514f914ae246852a935f123c222822d044e0214883499b891a211449f49998b4a1eea42bc4f705020fea14bc48f088a127c1f3900310ae0fac87b817d029e0a5a1a1c48f093e410428a899905fa135c850817f82fe0d0c7174999891e111428a87bf05fe17642d290fc932f16dc48b498f8a4a0ef4299487990f236324b9c4ff0a351fd63f987f501d92596286887492ab09cc13a85149287170c87b492f826e0bfa484cff506da30cc09c412f90f63efa08ac12f0229240631c8b85030e450c30644c39c02466a0b8c48d0c722e140b884c291130bfc01845ff86d6364a1b0c5ff06c121fe1478fbd200521ee39e900f03b50a5e14b83351b9a13a243cc4b91b050c4e1898031179921de74990f88e8716ac3a1435f8aaa02848998ef108ba0d7a391c13305fd18fe2ca863f0e46116c5ce486f8dea380c372484b891a21145624847a31e37a481a88470e0a045c22f82e9170a44b43074847813637148c7484581362dec881482d88d205ac726482587ce44ec71647338a1a1cca39dc2e90e750be617c84008f9b13dc5a783fa8f4f06cc11847a18a76156a3cfc5f30f3d1e7600380ca8ef3045c649463d855a0a4a2b9c0a1121115c62b885730c7903f607e88488e0312443d346df87863baa278c48709e1185604c84fd0eed13c630a84f10dbd0fde0bd8e188587054c396803105850c0e77c83f682770c0c23e401f89220f0c766400f836a003c00f81b102760a2a372c57d000e2eba33ec173012617d415446579cb61832319c12b1fd916a68948adf22520e8c577457b855201f6103807c880b2274397421b8cbe19845c786391d123cd20b1c3bd07421b3c081c44300be39b2076c42f020644ba001c16301da000c0cd89ae800715ec10d80030c2603b420282db034618a2202c163085a3e442028a008007184c0b18a0300060b2c2a782c91536270405d90ae8af7058c4ef8a0300060b2c2fa81630a9e122407686110e7e2e3c787867c88e71764149416382c603b40cd80030596122c10d86130136463c3828639228e2cbc52b41f78aa601a20b1c1f701da058c00182cb0346068459386290c26026c3e5870083ef3c3c076416382c6066c076416380060b2c10d861308e6058c1db882515e9058e00182cb0436184c0b188db14ad058e10d816308e6000c16581f70c2513be350907482c703b40d180ed0006086c0b18613059611cc46d8af30766209210dc1a101d9058e7878b2a81db03b40cf816283e3174c1db854f0be612243bc416382c626bc3ce861309de))))) (q (q (q (ReplayFast.packedGroup 6 0x5c40de80e102da02641ae8003090e062433a874b0c8635b456a435d806e06f40fd849314ea059c0ed82f5889214347aa81aa81c3066c4648a5b091a03844228a4681c307ec0cd88c90132066c52d848d145216dc6b68ebf10b6000c3a48a370e46124c3398189030605ac08b80e10f7617bc30182bf05b220fa0dec17105ea26244b3805d006e267444f85f31de21d2436c81bd13221bbc39f8b8f01323c7c743856500063bc43a486730aaa122c1af913303060ba41ae8117072e0dec1c7844708ca0ff217ac171113e267402e8037013205c44b385b71d7e1d243778e87000616dc75f87490ce617cc2e98183022e13dc17a897e82e301740b8803687171114484417182e2068c1c546618aa630722d8c5f30eee1cfc3a48b8f0ce614ac79a88e487170e2c4b485f302da06943a6889287170e2c3308003027a17242d84661871607ec0d280bb1fa219842af855705b2301a330c1fb12ca2f645ff8bf304d22f4c4e28c20871705b41c58445034a19746ec873512fa0e5c330834300d6264a330c8a1112e174c2f982f48cbb11140fd8965034a124424f82d90972194c80188428ca707ec85090f5037228145e74171834605c2189c1a1017505c60b88313000516c60fd855f02562e2c64085578aa2154c4c544c58be6174c2da84350a4a21ca189c19f1272417c4a34171834a05c4189445584ba2f9a189c19f128e266c447417182e2067c49c4171834a05c40cf888e82e3067c04c84450f6a123c80683e7128e17cc0b886150b6e1d4408b885b1e6a1efc17f893b1282180c18944519cf214aa193cbcf1f8e020689d855c80bb00dc02e8327133e2b5c01b8b2d010210360d0891c864f068c19343938aaa30721adc5550dd90d0e0b680c501f21944329915d0c721144885432792d626842db81a50822228a07ac55513bd02062db841080bb017452e819b133d01760d1819f129100de02e8037010203d4193816d14d201a42f9848d02aa110c2e98e4f0006123c222887f0b563d540ee851f10e50c9e758806881eb29b40e8806881030c9c02e803701ea020456a805d006e03d4193808121062ab4164816d091a17cc0f684550cf21d441ad4081872602048418aae810305540b682c906860204001813d02c2121c0c381a5097223ac627866b18da03bc2624081859202021c9c16d091a10341c9852d830e19ac215ce01171e3bfc2ab8f1e872705140b681170246000c0d2826f0a2a237c2d58ebf0e7e1d247008b8f0ce63bfc5cc8f1f1fc20304554856507262a9a206c16d091a0d0c0c3866b1c022e3c1adceff018207b4890823486870b2408b81230006123c28a87bf0b4a3fa2193c05d006e03d409081450ba61fbc32f86611c022e3c31c8eff1d12030476c8618854f14b477f4081888a123c0aa808081eb017401b80f515ae2b640a2815502da393c001848f088a069447682a701022ac48cd8e011dfe2e640608acd088a123c42587cd1a362aec2158972854f0694476844502da0b24558919b1c022e6456682d912fa212a07ac05d006e03d452b8b2c81eb07440d28121123e0a6415380f51a410a9e0b68443153e039c0788dd4806f00dc02e82a71542255c0d08a6902da236472e800314d201a42db8ebf06761d2424986731fc22a2a153c03700ba0d0c001832702da1a141534343806e0174193834302da0d6c153cad7155a174c2fb82d120ea1d4435982a703ca424c37f435b86b606840b6840d0a430b447d68816881b23dc57c848d0be616dc307833b0e92124c3398fe115cd0d6e57d8b2d0b6e280c3a48673165a05b46498117034224747f08b1b092629d21a1c99f12ea0b444b38a5513390c9e01b81a881c3112407041a9859229e2070c9991c1100de02e80e1034600dc4b4894b091a17cc2e981a9000617242e784350b6a1cfc43986e9171e257478f82c90b1234ba0d4c96902da123c22281a504de25740f682c902ee1484129900313d2401c4d7403782da00dc034878b0f1a12342f98a550b6e183c1688749129a19cc3778e87000606944488fe1030e0d0c4a84037806e06a400185c9027a04ac1938b8b1d0e31c437382c9171e41d44bb43278256121c2cc41a9891e11140d288a114aa0b4444a82c9010307b40bb8253200627a48038226806f05b420685d3006e25dc1688193102e3d9437f866b047a264c0608fe1131639a468d4037881a05b472e8003088a038c16481a913160c6c04d8993076e00dc1938ddf078e0c340408c0283530b242478445201a1ed414b835b09ee07b40d4435b93023e641de835a881b05b472e8003091e1234137840d203e3afc3a4867314ce061a206c16d1cba000c164816d091a123c2db8ebf0e9207b43398177030e094c4154327888a123c2068c59088a123c807865d064e07141e58e8520c91486246848f088a40343da82970b563afc3a48673030e0d0e08b834281c303840d1896a81c301740d1895b01c2069445140e1934216dc071905f0006111452680e112f2280c3e68c930e921d144c181170da61bdc4c7449b8a4a14ca070c48f07ce1ec43d982c9052e03841e190f50942126c27b830d1e4e3a1224dc983077a126a070c0e3031e265406283ab093613dc1e68831002a0384613449b93063e641adc52510f10cee24685b71d7e29d43a48117172909be0c9919a82c305541ad40b78532) (q (ReplayFast.packedGroup 6 0x268a1d0c40508860b646ec87bb0b2e22c47f388b90a4a0c241d185d30ade0e842f98f471eb21bdc367875708ae38d40ac86588b2f067c2cb89ad13fe1c442e989dd06220b1c36f45978a4a058c4e089b4880b110c00382d91bb227b445689e70b2e27bc0cf89a90cca000c3aa88111396187c31082990b6e17442b284050bd51d5616c8dd90f821a564a183608ccb051424285b50d2a272c16382cd13b219944dd45978ba63d1c3a987550dee1c9c2e6859713960b344dd47bb941627b449988b702c627f23d9cf511e31015e02b8d1a80ab015402b8d70886f10dc0918bb503051a862da86a08f63154424689008f1b10dc74d8123176903f604c80fc8eb3275c49a813d10091d2e4ad85d514f51ce6520908315c115b6295856d0b351b4624f83e7088a250c497807900aa146c0ee827f04fa14522dcc8f92106232a25bc5f507be12142da85b91f4612dc3a444e58da2264a160c5f30581003e26984e50b8a003a33ac66b0cea3e6c8cf472393d20a3a37fc52b21ca166a378c955051d1bb64e4871113491b9e11c8bb88dbf0a644e746d993ae0a6449a46d7a236149414c89ca8dab282c4d986d3a106278a332c86b0cca45c2368c5f705811b162668ff68d6717dc8a8432787ce0c9a355c97705a2251a353c5650c7d1a964ea8805126503360668a348d434144728468582da17cc13788950e9a2532333c14502da379a330c273051d197617486538daa2e145d945978ade0eac2cb42978a9e0a5a328c3ab2361101e1db8553080d190e13e81da8c07048c03545ff8d4216e624285ce89e316d427840f398660602077c1dd03b6146486440e999e631141f88cfa81cf03bc07380e881df03bc5de40e9984a03a469340ef97d603bc6014013802616e2073c0f301ce309a2d8cb4716aa082459c45a3978630041f88c088b432f0c12f8bf48ae7083c60545418b4241b2004c009002602d2296c03f186604e42f74213810a084c15544fd83f602d2236c469103111960268026873f119c7a942e788d23e12172c4e305ce1b9417240a9815232ac12f8c3a815309741338c56814b1b7c20d897c80c700fc02383808003029400080a8804f009c031439596de2d941f88b4285cb0b941ca438f8a3237ea1c5c52513510d7e29288c0865705d423043038b6a000a14bc489230906f60de8b1c8437086c034855313e9086e2a88fae83ef086c0fb8b18843715442a78a8a840724fc83a896e837b2ba41688a4883172ba44c59083149105c604c80a11215058613f827d22ad03de26784dd0ab503d62a2860681d7174c2f98cb681c330dc5f081fd17dd02de7f8837d06f211b46a8406b890e394c37886eb0cea1d140c5845f0b9d01762468e64806f04e474290a6806b02dc02e80e101ae058401b8035034a2b5c0ce8a29210603dc556403582aa07ec07588e90132302c05d803500d613da01ac8e902aa2adc02f8ba7006a3c4405a40eb83f61cd44b28cc701ea20c47978c0b041e080c0758d9319fa0f2c29e81b881eb07ec4b28cc70e6a41040758c0b06da02ea075c0990142083c2ff88e2816f017406b80b701c300dc02e80d70c520694075815501c204f40018437090e048c0b880f481c305540fd848f088a25940de88311e5e03840fd8155037a20c479781fb12ca111424f84b90ca62f3c7e390f70d4d06f60fd8965088a123c24f85150ac642842d181b918aa2f3a075c155024203ac09e85c918e205c40d288e682e308e462740eb81d607ec4b2855f034a02ec5e740eb82aa197206bc1bd00ba035c001848702460b640b8819f0006048c243843702aa04f42e48c87123205b40a281870cd619bc0d28e010cc6239c6298eff01d6057a0b8cad70b322b5207ac8e711da0c0c47540d785b200dc0fd82cf037a017406b8ad715aa17cc07a80f795aa17cc514816d22660d7c56040f595aa07ec167819d01ea23a456085550a820e7c10d40f583f60b3c52c819d11d205ec56a83e7092603d425082b10c2a428c08b856281eb07ec167819d11d2026473980c102f6129456a83e702aa2b2407a844721462adc1588309074a03dc23b86d10ca103d652c81fb0ac6045c4188f2f17e605c443f8f5517b1035e0d28445033e0554195816d028a03d406b88eb0be644cc471897d0b61035e0fd81a50e6a026406b8297152a2f245f94297888a1ed40fd82cf1c0625940d2848f052e0e2c85081b917a62fca06bc16d01ad03d60b6844515b223b404c852b0cd603d47008ac5173225f4566437b89263fd2195ca2b065628b21afc16d15aa12341af81170a590d7e2498fbd051e094c2b141bd80ba06f416c812102aa04f45ea41bd806e01740aa812103f60b3c1f382d9037a0a6402e41bd98d234840de8cb90cce15a219dc2ad1a250c9e89d87a0837b2d8c0fd820b041207f46bb8bff19e2383c15a8bb682e31234105820909fa1842035c8311e5d01760b8805d12ce068403540e183f60c9a02ec06b034205c402e899d00d606744a2816d0be600dc0709133131103862db8ebf0e7e2e3c78f856522ea3d1c4c8406b82e20cec33b803700ba06f4070816d0ae6062433a874b03f602ec03588e9123616dc75f406b82e2017401b81fb00d62c64314835d8abe1982035c16d0be644cc0358ac0867700dc02e8171037a03840b6835d11d2246c72e800309260cea1aec03700ba) (ReplayFast.packedGroup 6 0x49c03443a1814a038c07584a7006a0b3405d818b0136000c1d080a501c6129c01a82cd01760b1c034812705b2067c3558c0e824f029407182cd01760b640918bc7050209f46108bd917fe2fcc2f281fd17a6306c5f284fb0ab903ae00180eb03160b6409385c9141616d409e89352282321a093c0e3014a0b3450580bb138e16d41af40eb8006174c0c582d9086a120c09383ab0b920e942f985b50c1e03ac39f8b8f1e3e16246a543ab81c6029416382cd01760b042da835f12461c444dc42c18da624ca093c18b0906174c16083a50b32067c490812713490e964ea8d1912650b0607180a505b20b3405d82c1074316d402d835f814a0b6404e835e8583038c16042cb8abe086c60e418b87420294165818b163a13c44c6418b8742029416583a5031e174c05284a7006a0b1c0c585b509e21ba44b743a5814a0e8416580a5094e00d4163819f127e28c42ea8a48874302944fb83a1014a0b2c49589f50f3e420c4e682c713b50e86052819f13550d7e2aa8c21183a426c279423f843608fa160c21b017601a411fc55f21a502960d181a50149040e55c8459159503e62208e8d1d31029616c80f912fa107477380f905b20f0c39a8003014a15946ec84a702060b0406b8933047e24d2160c5c9027a000c0cf880506be121c09183a507420b0402f8404874b28ac2cc8a2c86bf27544eb823f8be606562ff8f1e82070b644be841b1a3612441e1819f082e1cd419f80a51bb20b1c1668103001600340c08577179a181c6ba80f70e01040e0808f7e81f308fc08180f9032a1aa408180f9047e06543ae800705b21a5408180f911420b1c44a85f5059a224411f848d032a226c16c8dd9112e0c2421f80030b6a43b4292855110e618fc2e88f78832b129c45188a1032a00d400182c7059a067c342888e832b121c45182d91bb2131444b410381f208fc16c8dd9032a0d7c35482d90e6a001c1668943074a0b64081878b06c10e9600387ab06c10d7e25380d7058e0b341af82d9033e1cd4081895b0d0a24da0cac1950d5206540cf823f0006121c07c82d91bb20b1c166838b0b6a016c04c885b082224ea1c5c9811326251c4bb8069074a2124311866a832b08fc25380d7047e000c24380f905b2376416382cd033e06542da838b12822654228895287170b646ec8487032a16d4876805b01320e2c06286750a550e2e42d893a832b26844bb8981132601a44a386ab02e60e9404c81951cbd0d7e4d0897709ca260207ec1c903b503e61c5823f01fa03e41d586a905b2001c4a1835f0eea0d821afc2d9033e1cd41668943091a0e5c6ec835f02da10543d8876906c110564a182d90e6a0e5c22284431bb21cc436684150612149418e853305d222ca20ac76f06c10d7e460835f0eca22ec18485db0aa21a9a1d5c2d90886067c0038dd91222240c4658499061205141d5881111d6187c09082990fde1744404865f089e1bca1d5c2d90efe1a5207cc0fd071608fc07c83ab0d520b6439a8007059a250c081880706c10eae07c80fd071608fc00386a905b21cd40cf8dd9058e0b344a18103075605b40a284591732130c53743ab8fba0d82081c099047215445f98907177103e616c80fd088a0e2c00384911bb203e4581887100be14941b084cf128613fc3df8acb1e860a645d040f981fa0e2c0cf823f0d520b646ec82cd0da203e4034811701320db411c8b8081fb08fc1c580fd0006067c16c8dd909e20f7c22189111206232c24c830902da234c33381451d36178420a40fd8206000c16c8dd90d52121c16382cd09e22c0c1de80fc8207000c091819f05b2376427886e301f301a404c81830cde19c436786550756040c07c80c5148110160b681450f190e2e11f838b080a244c4888eb111ca0b1c4799083033e2312202c23f0716129c20280d705b2067c39a83971bb20b1c16686d1086e115c5828a530ada2a5a22bc45700be2e6c2cb8711047228522cbca3314e615b629286fe88af2b6c3888a3c886f2c94578908314a1101616c8dd9080903f60348b0315e208e402f80fc880b000c253819f0582017c202809900b60b3406b44058246060c21b866f028a1bac7288a508717129c1c586f100690e2e1c583a18006129c0cf84570742101222bc91f15462332202c123090e1664465871911f10e2e16c8dd9094e0e2c22c83a5033e058c0818a5f0d9a1b3c31c8725006a15b41668a1c87170b646ec84a70716035c16c819f0e6a0e5c16382cd080a115c5218ae3150a05b441744579e8e15bc2f98b8f0c9a466c53744058e722c321c5c2d91bb2129c001838b07430b1c06b438b87163a6c0b98ae31e462b821c5c66b0cde2e3c3758e51161a0d6457042c1894e067c00180d702460b1c166805b0132060c335866f1c021bac728907b148108fe16c8dd9071624a4446892d058224d429283a50f0a001c4998361047e000c4a186a8847f16d424286a9058e0b344938923047e2e7a160c2d91bb224a416089328717110c00382d9080a0e840cf838b116e22c4452852509320c241d1814508ae000c2cb88111152187c14c85d116c23e7a2cbc2d90ec21a5222bc2d9090a3e9c84e8565102218fc1668551114d0e2e16c8dd900be0e2c4fe87c7077a14947d3909d0bfa204416689bf0b361c943728f031286000a1c5c19f074a11644d9838b02061b3c392859b0dc6))) (q (q (ReplayFast.packedGroup 6 0x1c1c33186cf0e0a1ca45c28639146215443bb885709261834744885d145d091687d8705170a18e4246816d1016062416586110be20912165c0910a9208341078ceb04fe0b2a145d0fb0e0a2e1431c87030d6212340b98eb90bea253c76385ab0c22081c08b820d055208f414582cb85b23484363815b03b22e6a0dec2cd05960d2405085550abe06f416682c7005e0b64426884f183a0d840e484ec8597123402282c7005e06f457385510d42000c01782c710ae2b7c2928551059a3ba42d48aef061218fc2b282a38bba458c11b41bd808a0a8c0de42c18a6e1bd2151c2d902e6393c00188570bea1ddc3a486731d8e045c10c84db05450a9e0ff8d0685473ba400383608543124c2ee8e0306c2187c17e908f073d06f62fa8173059a00bc2af81f70eee2ee439f87490d6219cc0de894e852300bc1488b890e0a2e140a08fe311a10a4646c88db14ed08fe22382f884371c1431c8187064a045c001821989264452053c3bd00be1bdc3678663014d07c61ab87050c722e144f841bd83fe3eb4154418b858e00bc48d88f9090210f45c481730e0a1c1c31c86cf0cc60c940c3800310ae124c48183b90a4a388c0b0c85d02b638ac3174157a1f63ae41dd805f0e0e1b3c331831e814f0c7c32540a59d022e22051d1231761011678a802f834a068c01780a505b2127c0228735088a123c05188110c3e188421485d70f7e0d1c41883e707ae0bdc23b810f2002308c05383310b8d028e3788045805e1aa40518003005e029416c82cd02ae01140c581bd02c1062e16c80a5014602ec2af818b03e106f636e81231c3606f2022c157014a0b3405d855f033e0b640228161128e223c093893682c3028c0cf800302ae029416680bb0abe016c85880a10c06232a022c157014a0b342af82c70146000c017819f05b2058410c804503e1086605283d7014605b405d800305b23a6c33786eb06a20af20b0c0a302ae029416680bb0abe0b640b0855f00b6062e050818a82c3112c051816d014a0b3405d8003005e0b6409184051d360164335866f0dd60af417482190c3e18842108429065a12cc16682c70146127c66d805b040a028413e81608433028c0b6849d00060f7c05286dd05b217c4365834b069a30720abc2cd058e028c00180a50dba00bc0cf82d90432086c09181bd01820bbc0ab421b931625bc4a88fd1142d055e017909d08ce0294051819f0006086416680bb0abe0b6411f83d711fa12ec02d90a3043609c40ab423f889612ec02d8397043622641a18984843705b474d866f0dd6086c728890a843705b41a180991bda2c4210cc93f09e229220f8c3ef00b505865e28bbe808b028424581fb02c216d40f8889b12f60ec402241f187320c6c44b416187162282051c0a30d5200ba051c1a5014600bc16c87e08147086405282cd03e2122410d855f0176068c163823f05b20a44247816112aa356c5dc82cb1b2e2f4c75e82a30542229c4df80a312450a46244800300b60f7c85888b1065622aa0f8c1f1116d0a062da8fd2847f069410c80a505b20a0445282cd017608fc4d142819e2600ba10cc1a5014a0b3445789bd0abe086c37341f18176157c8588068837b05b4153412d8bea04b20c5c557183904b60b986ca824f02741c940eb8be617dc4f1404581420d6a017c1a5094e03ac01a8045014a0b1c166802f123e23ec46e8c75121900be05280eb094e00d416680bb058e0114093812d0c26068c0cf818b005e028475e826f1175062e2dc88a0825b03ac0528045094e00d4163812709160b3409685f31cc6173c09187490ce6068c44a874f112104b616c80a5008a03ac2538035058e049c16680bb00d205c41ae4127921623c40938613033e09bc461412791e2068c2ea889881d703ac02280a5034a068c45788b911523f3445b888d0912174c2d382910b9903ae02280a5033e0b1c16680eb034a22bc45288b9114e22ac277907681d7069445b40458316129c02280d681032b144c681d1149501160c582d901d6067c0d180e3014a0b1c16680bb0102049c04d802f92aa123c052816104b60b64222873507de2fe45ff8bd9008a216c61082810b8641045e38301005e04b40ad8b86824f038c05d812717fe011442d8aeb14621144538412781c6026438b8ebd12a2420c5474081814a038c07582cd0176123c0b082c70316067c2228069013202040de8069014a038c05d82d917fe2f645f9804503fa2f4c093821917c90206430808117a1062e16c80eb033e068c052835f0582062c1d082c9091e1cd40f88bd711ea153c6da86d71aed07c61e383a5082207c41d5892c8823122436c89e513fe2d8419543ab8e2207c44ee43a5935a07c44da43a1814a0b640c5835f0346038c05d821b0abe0b2c6bb809d12460a644db418b81d60d7c16082d9033e068c07180a5125627340c582991a4216dc1648d79017625944de89c517a50b060cf81a3126626cc50589d505320b0405289f501c60b2405d8069013a08e45f4435f85b2067c0d180e3014a0b1c16680bb03160d7c1d082ca808b1cd42d585e5079614540228c1a8743038c04e8ebd1246271c38889a286bf1b54499418b925627dc4fa89ab0e22276a075c1a301d5049e07180bb00d2027461040eb831603ac04d800301c602942538035058e0b3405d83a1024e16d41af874a824f129c01a82cd1342) (ReplayFast.packedGroup 6 0xc940c1821b013223e206dc9330cda228201dc03b01b503ee09182d681a709d406980fb0be611fc16382cd04fa391c2a8854f014629c207dc5f308fe03ec16382cd04fa407472385510a9e1c1438385b5137225345078a710c721b3c33180031016215c249885d14dd03ee2f9847f058e0b3413e901d1c8e15442a787070b6a2534538800310ae124c53780a7033a2342069c27501a60b342f9847f0e1a066c21d827d1c8e028c33f85511425034e13a82cd01f617cc23f870d01a609fc49b40d381a6046c16e40d381a6248a08dc1510be611fc21d827d1c8e19fc16b85510b56254408b8fbb1c1503ee01780170c5209d421e9079060611fc21e90f30e0a2e148c28bb10e0e198c36790790e1a0b3407d89a3037a0b5a07dc47f087a43cc3828b85230a152c2a68bb10e062e3c38386f70c7241e416685f304b605442e985ad1e3a15ac2c285810bbe17b407d811b033a229a07dc43d20f216ac23f82d7035e045c0ad80fb01820664234882d1a86100c2238dfe835f1ac421e847f092e04b40b982d701260aa408c81af099109d600b8275059a0b8416389e514f604dc0d088fa85df05b414542e1859a11fc16389e512f229ec5c485510e0a1c1c278827d0c722e1439486cf0cc6000c744860d15d6215c249885d15c509d62fa847f002e09d4166843b0cfe09fc54780a31d7109d62fa847f059a09d413f895a84eb10f433f907921e61c143838639170a1b3c3318bb1138e2a3c16b827510ae124c42e8a8485af3294879428b8aa20a2c3068b3106650a8623f86828517154405083b308a509d6199827382e60c92122c3230e76057a11fc05f063d04b617083e1025907c609a8218814716ac2da80a2827705b4240880d11f104de24681f081470ffc00140458bea05cc0cd874d1191005e78782cd002e01140518068824b16ac2da81370005046e166802f13860b1c4dc843d0cfe26f42fa8dc11c8e1c1c2da800310ae124c05389ba81470b3416389b90bea00bc4e187b71c8e16d40928002808b005c05180451e2626ca022c0a3002e0114017893112420b1c49380d3887611fc5d8867f0e9224ac38584ab09520efc1d38929111a034c49640458146005c16380451e26269a022c5f50146005c022802f136200bc07c819d116903e62a882cd04722ee42af80f9005e215c24989eb0a4a0ef405387250b3503e6001890f0b6a0b646a540a3802e0b1c01780f9126224cc051892681f3005c07c811b005e281c814859d1b8e27d44f688570005046e16389e302ea05143818e010d62064406082d90bba187c2f8838c81f3005c07c82c7005e278487d8705170a154430685b500060b1c3de812481f303e400b85f5008a046a092c28f21fe1984122827504e2107c0ed81dd1ad6100208dc55105b200bc3ea87d102ea0b34177836113f613ac08d8a01051600bc2af89f316fa047e2448460823700bc3e987cf088617d40ba814507be16d424285cf1eba11847d1873f0e921d1c092811b067a380437787271f4e06441f9856501921a2416b40f9831e00bc0d3404588fe09fa00bc2cd008a03e40348017059a038c08f819d126d047e166802f12ae10ec163894d0cfe25442fa8173232a447c75c87030e0a000c2d586b10c722e14139880b0126045c88882a8802f011407c82cd00d2005c166802f023e0b34163813b033a283a09dc4f100062e243828639091a17d4763827d022e04ea0dec54f1426215c249885d142104ee16682d9033a1f7c3ee854f06c20864509411f833a286200bc0f9008a05140b682cd00d21234017813b087a2e2477d87030e0a030431c87a710160c940c48117023e046400182d9093a01a407182ef000e0d842e18219047e157c1ea8aff1b622de46d686090d960b841a78803002e2a1a09dc2cd00d213c400182cd005e20541638a77102605b4034848d05b20bbc1b08a93051600bc034855f03ee2a2c5be846081f303e40de8045027606744a3413b837a03e41638977005e267421d919502e6120438286390312024488c898b1016045c02282d91f4e1ebc3d583610542000c14781c904ea076c0ee80ef17a604ea16ed11f000506f616c848d01f20114163802f033a06f44a291bb127509fe2a8827c837b05b407c8045058e0bbc00381bd04fe1e5c4b88551087643ec1b082dd074e1c144b78f45170a045c3068219060509fe02280f9037a0bbc00385f504fe447c0018e0305160d8213fc48d0aae09f68b990fa837b0bbc003816d058e00bc4ba87a5132217d42a883610eee44cc3a48747131219cc393894f012217747d3828b0c3e1594001851d08ce1a2425b83cf12fd03e602281bd01f109ce13f827d04e2312a07cc2d901f1086e0b987ea81f30bbc00380f9087a1204163819d04e628e43f98a5102e60d8416e8b8904362922139c2ef01f23f0c00180070bba380c1b0861f08ce43fc147841f04e6235207cc2d901f1091616682c705160a3c15180fd84961b9207cc02f05de2c8c1638af9059a09140178883110e0d841638af902e6067452d814501fa03e400142458cee07dc58c80a10e9e0e7419c8f4c81f300bc441888706c20bbc591885704322c2c08b8525074603e402c864281fb05143c6805901f906f6022824503790bbe06a82ee8517170c249821905fa09cc8518e04848b0b6414584f100060b1c122819d21f6)) (q (ReplayFast.packedGroup 6 0x10742b184930ca20cb201dc0f1033a0bf45d68b890e0e198c3678705170a10f446f82d71dba3f8c01d88e300061f342498862847f124c33186cf0b560fec11f8aba85f323e43f688ea82f70f9c47040f181e205ec17c83670f4639ca17cc2f901e205ec0ce8e7301820cc445189a10c661b0c73885b700061c0c382845f08b617c448b83e70db640d408b898d092613dc25089831d222652198c0f11ce603040ce833111421b0c38180ff1436264a198ce7505f30bf44b4896b0d861c0c5c78f1f0e0a2e1471b87930f1e03c414e818f05a603fc35f896305f23afa0ccc413052d05ae1748f8a81e33c4c199833112f203c40ce8151112a120419e816b08ba117c0cc903301be25c219ec6c30e0a18e42409035030e25bc08b833d09ee25b219ec5d30c5a09ac719433386620ccc0788173206a054417e84811fb6262c36184930e0a18e46fa8117015e0a3c12a8295083a158a199c0f1033a3f6c450433181e21b04001432382562a32078c19d05fa2574449833100060ccc40889691d7243ec21d85ab0e0a1c1c38482d705be18e43678727022e25844a78e0b09261f3420e840312be189417483bb0aca3a9c29280f106450cce17e896b12ba120480e8703171e174c2fb86190aca0d6404b896286630bf44ae911f12d101260e18048865b2b2c554867f15790b1e24084a7000614741638b92865738dc16986bb1e3e3db42b585670b6616b438a4325849611ca18dcc1b17fe179461042f98b6616b42b842f7847a0a220c1c1c10902060c04888c70a92184430682f71d11060e24081890306117c08b82f91c8d0c5e4a785f50c2202444074301890205cc4a78ec71dba17d43088091022e178a17ecf13059d0be62d5828685ef16ac170c117050d0b3e25381ae84fb11fc13e42cd9f220a8a165c2991c8903ce04180f2858f0fbc5c542a5805e3412002c0170009035e00b80d68523005c831428d802e2ea2144c01705110a1e00b828c850b005c143427f802e0a1213ac017059d05fe00b87708037006c0bf4271802e0f4a10dc48f0f7d056644583d881f32e2438386630d9e1bdc3828def0e0610f424b83b90a4a38d40ac80f8835f005c53c411b81821c8408d4179846e3b3c118415d877e0ee4477413b802e0b6a07dc33f078237847418ecc81f30f7c09182bd0de60c5c0af40f581ea11da06dcf9302f1034e6758bd317da2ee204ccbd3185e33aa022c915166630aa01dc43101f5005e01780d30076005c1638af8802f00bc069803b008a26745038173002e2cb42fb819b14b60b4440d9074808b00bc069803b140e0b3403488871106005c59686292106296c0ce891b02a208e404c8bf3001230cc34081c709d900ee0698017005e00ec02282c715f5011606d85f5002e00bc069803b059a2a8450487770e9219cc022852b0819036e01d802f002e034c4cf85f5053a0b345508a090aa205cc06d8a5d0eee44cc350873f1636000c70083e709263bfc0608535051e08c411b824b01ea336a06dc03b002e00bc0698a09091a0b345509171002e00bc0698a09059a2a843a486731092057201dc2cd058e00ec069802f01f2036c4f08a77146e1cdc3a486730a56068447b40db859a00bc06d89b11386154483a8751170a0a5c30680a313e5036e166802f0276286416890750d461d440518b8501b504ee0b985f30e6e1cfc3588b8f02760b4430d82a50ba208f40a58292827700bc022c1a1008903e616682c7007617cc069802f01f2278453b8a370e6e05b4899874d0e7e2b9c47b8b8f1e3e3d1c2b2917515dd03e601782cd0076034c09d80f912621c444d8413b92ae1c4450c40f98e6e1cfc0c987370e9219cc39f8b8f091a3c7c7a388490aca293c46480d5046d036e14b8a8a8077066c16682c7094a17cc069802f007625d44f08a77091a15440ce88f704721854422874d1772045c0918ae702d6000c24983e7211e1e8201dc2cd058e034c017803b12ae270c7918003033a23641488a8b10ae124c54080a702c61d4c5498f1f0aca025a01dc02f01a6067401d893101f222d201dc5f3005e1cdc24681730e921d143a686730dee227c3bd877d1d36174c221803a81a7034c00b82c7059a01a406d813b14162bf433681a1123d04ee0d780db01a60b3403482c70436278c51c81a10275086e1668069043626cc20481a1116d086e6e7866d037b068446541af8336036a08dc0df1221036e06982cd00d20b1c00b802f0c52036c08d8a0b13422bf452f848102e610ec3618fc3028a1c0c382870900063bec70086390e4e03043a7880b03122c74165885720f60ee42928ed90b29046e06980db002e00bc31482cd00d20b1c08d89e3147225dc240843b0d8604ec0a2816d0e0a3bec31c80c1051e202c0c4823704e2024416580ef17a62ee208dc0d301b6005c1668069058e046c0c5c933210626ca08dc5f71b9e19b4465894717121c0c3828b8f0c720d6478e874f086e15948ba8a4881b7005c06982cd00d20b1c06d8a0b15fa19b40ce891e81b7063c1668069058e036c4f1885110a625dc24085d308761b0c38287070c721bdc08d803b8006054414a828f0cc22d2420e824904e220b4200803b03b5036e2fb80db1266067445b8dc10e062e3c78e8f350aca025c4fe40db859a01a433680db17121c1431c874f033a062c48540db80d2067406d411b8246) (ReplayFast.packedGroup 6 0x198c00782ef02df111c27b82f307f60f3c08b816e85df10ec8ca87031c023bfc38386630d9e1c1431c800f0926120417782f782c2202a177c00f1dd22c0c1d38e0301823d1408b821901fb0a3c07e823685cb01f421d91950e0e1b3c37b87050c72093c00784811bea045c27b89810a4a0ee488e853285bf13dc16ec3fb04f60a3a163c5330432107c15ec32504e7177c708407d887646543818705170a18e435881730692003c2fa894f024609f403e82a9047a428a120c03b0482251c07288cb001e124c139828b888e13dc17983fb079e09ec7348fee84e71b0c38386630d9e1c1431c803b02e6003c2408a41030e05861dc85251c4610ec0b042418876003c249803b04e61b0c7ed87cd04823ae2139c43b06923ae416b85ab022e0bdc0b984810d861c1431c8189170a1c0c35885f50af609f2127c03b0902129c314824f0d861c0c3828707171e2e1437b8273051625dc0a2851302762aba145c24f094e18a414588fb1cea04ec46f428b894e18a409d86c30e062e3c1458bad1562174c2f986191e6a15948ba8aa8851725e473a895c84e710ec51d8a390fce1f8c195424f894e18a421d824f1b9e4654383827313421fb409d8ad884e7198c367843b001e124c2fa8fdb1c8e1f3416b82cf12d6217455d424f894e18a4127813b01c9093e2fa843b001e124c01d82cf0d863f6c72387cd04830b5c383893914421b3c331885c82df057c13d80591dad048e83c874305ad03e6552896d15c203c61ed8b88801f000c01d800f04b604ac34989190d91003e0b78f0f01e203e4091800f007628ac0b680030862120425687050c72129c31487cb221601a2091c16f1e1e000c2188481001e03c407c84ad0e0a18e4120852b094e18a40018431090212b438287cb0245090607c816f0076289c0018431090212b438386f70e0a2e143818b8f01f200ec48c8f6c81f33744078c00f0076120412080f1155e28ac6e78ad91022177443b86f481e30b740788241001e120407c8811049b177437a8e930afa2aa207cc24105ba03c407c800281e309040018431090212b43828b85007603c448c8edc848305bc11fc0170c55080e7878a7882df003c253803b0097038c0d3400f801e05bc00188e70ff2000c0b7800f11d643ec382820300963c3c4764203807607ce25381a68247012c536400f8342000c10186930006080c6e38705227a08fc0b7800f0b920fac00182031b8e1c145c2863902da120409184d912d21e443ca8f910b6a0bbc4a582c90312183469780910a92163c115822d1b1607cc3c3423f82de003c00182031b8e1c1489e8dc70e0a2e1431c816d0902048c4b4873712960b240c48ccf2309080e0d0816f027a003c001803b0b9224641fa8939128e0b1c7d086eb05921d148848936838f1344172416f9ba2003a032c01705120a44143824f049a071c4e880cb00ca078411b82310a323bf207ccdc70e0a05b40b788391562012e5c284810f91003e001800f009603e4101816d02de20e40d088de840700ec0d088be81f303c40b680f902df1b0455740f990720c3c4ae40f18076287c3198a38809703c4787804a81e303c4007816d0006371c3828b850c7212047e4818912ee4434048860d05161524463894c81e3000c007803b1276048c42c8a38801f000c00780f90646068407840f9801e000c19184a7194221544b440e58076251c3f68a2a801f012c7878003001e328488f88a0801f000c650804b01ca000c88f87af001e03b40018dc70e0a18e42408173031202444058117223e1ebc00b82db001e01a4166828f0c3a092c88082910392243c5e740e5800600ec88f823e8097000c1018273059e012c3608ab080971b042e9881f1042237c02581a112b9012e36080f91b8e1c1c33187051bde18e43818e0102da10c409183f5028a3bfc0b782bd0b5e057c025807b01ca00b432286410a22090431d4273840600ec51d88bf0006068401d893b1e4628e2101c003040609cc0d08dcf223e247a139c203034200ec001911f1195080e101827300050b4e39685de84e7373c650911f1341080e0b980030076080c7e48948840705cc001803b04063f24447420382e612042fb849700060f7c6e387030d960cdc38386cf0dee1c146f78639171e00ec13985f70ba60d6478e89410aca3c248ba80d5127a080c7b190db1c6908fe65089468237120442340ff8b0234ea078c8df223e23aa01dc19b1e2600ea04bcafd077e1caa01dc0f1171203fc090809700761c1431c8703033a046c4c38069059204de2538a788237247c08d8e7281ff025c01d80f1033a0bf44758ad917121c0c73980ff01821944565409781e22eb401d8097053a03c417e818f094e39cc07f80c10c5208fc09b87cb14d908fe5c487070dee1c145c28703087a120471b82d30d722e3c78f87211eda159c2b58827105216b42d986f8812f03c45d680f117121c0c0ce82fd11da39cc07f80c10e42239201dc0f105fa00ec2538097024202bc314828f02222f5204bcb890e062e3c5578ad90bee3c7479a8565012e2b2a01dc0f1175a00ec0788b890e0a2e14383843d05fa0c8455882df1dba0efc562823f21710c8601d80f117121c1c37b8705170a1c0c5c7843d05fa063c240832105ae208440f832a86430bf4078830f00062e24381843d022e0c840a880c101be02bc147829504aa)))) (q (q (ReplayFast.packedGroup 6 0x2abc8cb897700962ba40b681a1206a23e2015c23f0076009c4bb84a7034e00ec0138a390d861c24393804b15d20ecc0a28669094e00ac570813b0c5201ec034855322f61594166407b8182214442981ee805700ec0138a39028a19a406084a710a2214c09d8629075e149a013c07b005617d4013804b00763f6c13e854f144501ee015802700962e342fa827d21f61c1431c894f02e61c0c3588eb90b5610ec16b8117051208f41548207170a00ec2408317142500ae013804b007628c4015803b143e439c87d402b802e129c10184a70076069c01d8027009628c487d87050e5200ac507803b0fd21f94076402b894e18a405140278056009c03d804b03ae05b47ed81a11e1e2b1481a88ec8057009c0eb807b02da012c01d84a7087643ec75c8fdb05ae1c0c38285ad1c021ac431c8b8501262584040802b1dfe17740719097018241ac55e4093971a009a015c94f0056258405281191dfe19f48cc87890485009e0138f0f009601ec013809321f61c1c37b8705170a18e43818b8f0876003c224816d0902068404b85f31cea174c78f88df1c960ecc2a780f11ccd025e08d88fa81272a9c73a8f0f15d5009e025807b02da025c3618705170a36144ae8e1f1042207c39484810126185c40885dd05aa1bd435d86b70afa1a645548e93004d024e14b8ab080f708fc04f8b8d0096027c03d85f521f609f438187050aae1ac431c8b850602254203dc5f502da120424b843d225605145c482d720f23bec3818705022e16ac03d86b1025a18e45c282890c2208f415481ad040e07ac34b83890186024a04fc109059e00ec36187050e52027c4a687991c06129c07681a6813f1b0c08487050e521c0c7008707059e027c77f40c787920c3479380cc804f191c2a787031c023bfc0a2843d0e0e198c240913f018e03241c4823b02be4174013409f8076129c0d386171c3e0b5435d80c102461ffc3fd809f1f6629ca04fc14502da44fc06380c9013e18c41c4828f047a0432091ce030182071c0f74109859e012c01d84a7034e43ec3828b850c722104701800f021229c42a887770c1a3a242f885ab022e170414891008213210407cce0301d903c62d581170cba1002062c3b30331025e55380f112dd01f681a891e8097025c07c80c5012e055c0b6804b00fa0424078804b018a204404b815700fa003c24984810bba3a4c31281230e3e29d2091c57d12e10426408848104990316062809701f3055c361804b155e1c1431c800f0926051c0ae8976818b055c0b6809700fa0314078800f1cea25e436185b7077e11243828707122e1bdc3678117093645fa062c09702ae05b4025807d09022ac440f88210ba617cc1df818506ae10ec1da8aa90e0a1c1c2b2856b0ace2e1437b916501f2392c74f85b30b5a0a6a02ec16d090217cc8bb805d05421cfc3a4840b1c021c2c8c68190812f025c787804b012e04240ab807d1022003c24080c50fda177437a8e930fed03162498969028a05843348ab9018a1f6a04bc10902ae012c03e800f0926373c56c8097077e268409a8f448213003c0848fdb0096003c249807d02ae075c3e6816b001e20443e684810bba3a4c37a816f08724474091416f8afa2aca0b5cfdb157605844b541578096003c249803b02ae28e450f86c3175a16dc382893b026a245a0abc04b02ae003c249848101ca1b0c38286390305055e0ab8109001d055e025807d001e124c01d87cd1fb628840ab893882c30d5c0538706809708fc253803b009601f2051d023141d01f603e81610146068447c40a3887605bc8ca87070e0a18e40b0807d001e124c0d080a302bb202c09ac11714e9028e2248493014604d427b83fd11de05740b5416f82c201f401d88bf147200ec00787e500e628bc2248481095214941dc87050e0e1bdc3678533022e04d44cb8a1e82c3003c03e8449087612040b08dcf232a048c38286390342124c48f877f02de060e8a48a7482df052c59a81f10579058603e803b037a003c03e8109889210ec09140f98d8610ac381407d80fa060c07c88f912ee05142898aaf0d861c0c7008eff01821c1c33186cf0e0a18e421d800f092612040b78ae10a4a0ee40b0903d02be024402c8109078a2bc4184831d051e076c17486ac81f3060c03e800f0482093c0b686c30e0e198c36787050c72124c240828b05ee03e2145c4f70a2e0fea127c183048201f436187070cc61b3c3828639049e003c249848105160b1c17b88ee858f0b7c007428b828a1b0c38386630876003c163816f05150b1e36187070cc61b3c38286391016003c249848102c103f670180fc85171b0c3818e011c3e1c1431c8481101605b40c4883d10763bfc30b807b05aa3ba435d8adb01920e22120c18302da01f43618705170a18e438186db049e003c2498481112a0904408895d203e39c40c381890c1a116c08b80910a921bd427b837f0aca03e41c289708483003c12082df12d9090636187070d9e1bdc3828639001e0ee489c85250f2e1e641634183807601f449d88bf147200ec5d68a1f001e0a2c01d8bad143e1b0c38386630d9e003c2498481145e05843618705170a18e401d8e8903061ddc507407d8876003c12091950e0a1c1c31c86cf0cc601f417287ed05de0bf455c913909ed0bf6249848105ed0bbe12082e500fa093c01d84a7034e051421d91950e0e) (q (ReplayFast.packedGroup 6 0x27943a08926813f068400a409781ae281a049c001002e0b64257407f892606aa000c015033a000203ac0d50f39000600a81a5000229e2038c5fd0b81000600a8e03005603b416d8001034a0052000c0150c52380c01586290002024c00a81a110221bd42ee8071004e033456a817310da15f484c828f21fe2b242d2841f2006124c560908d0a9e2d9c08f407190221bd470185dd13aa26944e98925139243ec0a281750e0638040c880c10af2426487f84cf192e070c03840018c52024c00a81a101c607ec0008027019a01fc4ce8a5b053201d468a823b0d3a1a340278cd480ff05cc00a81a10bba038c0fd848d0b6e17d45018a570e7e251470086b1093a426414790ff047a16940a182a91a5e2db40c8852f00fd000604980150342204437a80e303f603e404b89e1140e24c40ba829916be34542be89fb023e27cc0598bfb0002193c34f409790221bd42b280150342380c2ee843b012e24cc8a98299028a000c84c828f0afa43fc2d289fd083e400c1d3849305da27d4383839b03e9025e21d8fdb08fe16dc87d89271ed61c1c1658299022e1bdc0018e390bd6276406384f713ba0e6c4ed40939022380c00a8fe51fd205f4129886f012643ba03dc249051d005604b80150146025c00a81c100f5025e00a813b012e3c543144097802a005c1014015812e027c057801513c6068c0cf89b3126600bc2e590831415005600a8097815e00bc2e580a480eb04842218299012d005604f80af033e26cc4ea802f0b96282c45b87d90fae174c0d18933053205147928311000627b403a8feb1062005408440af813e043409680af0192281a057c09f021a009c45b811d1266278c4ea812d1416048c2e9834505320544001828f015e0a540888255029a107406f856313fa11e424983a9195e3b6c28f85ab03c21004314826d207635ba096cf15023b043404f8f0f023a009c4f1819b0247282c45b84091365043608681a8823b00d450340ab93aa003c56a409f8246070404f811d00f702ac03d8943038211141f3849f034604a416e81dd0a36054c03c842e82530f9c27b81db03ba01e40a9851a8247027c08e848f088a0a3c0d1900313d216940ee84ff0b8d042603d81c503860b4c0844075805e1abc222821b0a2a133c2ec807520ca3894444807a823b027c08e80a383820a3c0ee81db0346028a08ec09f005e0b6c08e8003013e129c31385c90346067c147823d006a04f43ac8123100a1bb2091c9272092248208ecdd1013e068c21684a703da08cc2b280350b92000c3ac85f3032a000a03ecc3b197a0fc4662407b891e1114017807b001601f203dc48f005e127c4d7807b18b1046e5bf8b7707e22d12084c3350062008c15f825703d1027e04f801702120b6c08ccf130c51042604f811b035d028e3b68270813f027c05180c90352028e04f810d1e26009c40885dd0c4a028c51488e9155a05045608f0f12ce21b43e68ab708b215f456440a3804e20442ee86251e1e028c0848565091a295c72c89450e7e2274862410d90220b241fb811a819b03345564109821a227a065c9e51fb6275a04fc119023a063c0918629027604240cd80af01ca110c0a680df013e28244e989fb053216dc2b78ffc813f027c0678703171e3f6c06541239e2604760d38119023618a40aa82db051e005c11e8109023a282482489e0823b11fc21d90fb0e061c143838b8f170a1bdc08e8fdb2092275a08ec9e52302272208dcf0f034d046616487cb03da04646ac862882331f2c20781a6821b23a452b891a81cb22dc07288b8821303e40cd8925124e208c49940f9936226cc4d28fdb134d03c606c80dd0261039645a888d0e8222a2067c3bf22d9030e06189c8819b2be451b81d112e9032e4eb8359139d03260138034812b24c44d8809503261cba061c9d70e1a2692051c0a315f102ae0e5800b005e1114247892f00f902962538034814725d452b8aac813f249c4f287411391025e74a8dd31dfd02562e985cc8127033c06580ab039a384a040d00305e2400203ed10718b101ee64f882480eb1abc0e281c313d215047ca82c30525012e21e8145053e3fca024c27713f21002015c00701aa071a013c02b02e6009c025803b0092292403a80e5206a06f203ac4a7002e080c01d84a7034e129c01d8017004e012421d804b1492405c01587050c721d3c0348a7900761fd2024c0270056120438680490342012c787817300fa2c72024c02b02e6009c025807b0102012403a9035114101d636187031c02120438684a7028a144c17c8eff15b23b9406085dd20d62b2a024c07b0056120438680270096003c0408049134225a43d687a910221bd42b287f709021b0c382863902e6062404a8df5023a04a41d987070dee1c0c36d843b06720f4406486051ee20e6c31b85f90bf60c2c37d85bb0a46179a024c6c30e0a18e43a780690e061b6c70084810e1a05cc0a285131dfe20d441b8ad901820ecc25185dd10221bd42b2857d15960fa47b88ab9060e3d140c4821d022e024464b807505f60122040cac30fda262a03dc03b094e069c03d8027002e1b0c382863900561d3c034813701021ebc07c4081804e00ac36187050c721d3c03487031c02048c77f407b8d861c0c70080170056120438680270096219c4c58869163a3bfc06081ef01fa157c38780688057009c01d8a390056) (ReplayFast.packedGroup 6 0x1f7c3ee8237051e036406e809f235102560cf8a1c8027038c222848f0026189c84e84af09763e9c70185fd00ef1f8437285c302b1004e0d1801300d201dc4ad81d114da00bc6e88a7b2336380477f80c105b6006c11884b9010a039a009c07700d209bc009894d1ba20292009c06904de074404a8a6100d209bc3fe880102da038c147818514e6027c28a80f10e3a006c2608012813f1114247849f0b8609ec4f4904103b607746b5873d02510256222848f1ba201740ee828f09fe094c2e3900280ef01a44e385d30346248c38889b9124611146e88fb900ba07740ed82992169016602c80771a6e34fc2c18d4080ef01dc2c685871a8901de07f8d3880b301646d1858b0b2236ca02cc58f0b12164c6d4401b800205e200ac01502a243fc02c8076802b027c00d8059004e278c3eb800104ea01a4253818b1416069c14780150146092c04a4015800209d43eb8069002a01c404ac2a3012a072407786fc802b000400a8068813f066c787801b00b2009c4f181a102450166000801b00d2374402c84a7013e374402c801b0342028a04fc1a101990176067805c80b3129c02c809f1e29028e0078003027a1724352409f9e1e01666e88137013e006c45b800100d208e44ea805912660b6414c8d2080b3027c00d88b7000201a411c814b05b234847148fbd00b2150436381d90e3605a204fc03b094e069c253862905b6006c0008069029611ec0078449013e1434065906d08c6119c2498401140a05c438d831a813f02cc057401b813e006c00080a30336016a051c01b0002027c02d801b001e000404f89a301463c3c4e340a38036000c6e38705170a003c23f80010e1a26e46e889b70b7e45da04fc01b21ae000a039c52d0175017628680cb08ce034202cc4ed18ba0112024cbcf03a6235a00dc01b1e260b3c00d803b000201244db8151033a066c4538923077e0a6487190f08093006c0a8804921fe01da024c01b009212bc16c8e7a80933ef400d803b094e06740cd80e50c5201cc3828b851c06129400080c90092032c2338493140a0efc04f81b7018e0f72024ce73033a000404c80bb06f6040200dc00100ba028c00d80170092374401381370f6e268c4918071087643ec0a287070d9e198c87f82cd0afa025420f8579137e077c2e18dfd074e26ec02c85250489012600d80170002374409b85dd00e2380c1c180490abe012c0e480958dca0b32024c493002e0254025828305e60124147409589460c9c89d84750582156a024c2790091012e46b8bcf010a07e46b285750de9006e02e847f0002006c04a89b71346248c87d85b70532012c38380590dee3b442f4406d9c0643fc14781db029e0ab403680750461025602e80d500ee005688e88110dea000413a85dd002a124c2af86fd000214342ee90ff21320a3c0a784cf0a8e462c2004015819600543c186fc80ef000413a813680373ef4000805d01be1b0c3828639004e025403b86c30e0a2e1400d8d250b6e031453640958002124c0658095022e13dc7058f9903b902564058e891ce2283200dc01b00ee1b0c3828639170a025408b8d250b56100417485b720160ecc329409588fe3a247ee401b8f6a17742518e030926005426b90a1012a158c17f84cf08f6006c396409589261ed42ee809481bf009c06ac05d094e03367de8e030002032406682db0c52204437e850d0196034672a89e908021ccc01b40cd80020b6406680cf8a1a1c8c200856902220a3a066c0011c0603242768098819714345ed40c98abe124c3da80f709aa401c89d9003200213a419a817d0a7a0b12051c05d03e50256418812e80ef284c53281d112a101760d08f0f014611fc000805d1ba2009c4dc809513450176051800100ba26dc73a89c680bb0174224814b0002129c013847b01920bd4286906d0e66073c280849300ee0cba064c05d00ee076a02ec4a70c52028c0a580010196009c02e847b0191032e23f89b7138e26ec2db862c8193112425382f520da1ccc0e7850109260eb41ee8d6f1b4e17946d8405d8146129c31480010296177c08a847b019201746218449094e401420083ad07ba37fc068405d9c060454253862900ba310c60f405d94da017450640c9894e401c2e3850903b6059c80280bb075a0f74194835314c9028e0d08f0f014612c42538629014611240008df300ee04cc16d827501660bd428681cf0a02124c19740b3829611ec03b800103c602cc29480bb0b8e0fea063c5ab1f9a0fec2af80bb024e16dc4e640a39e1e129c314813b094e18a400080a304ea0b6a051c14b0bbe11ec2538629089200040518dfd0a1a41b40b384008187154411c905c81670b6c224814b000202640228a9b0c7a0acc2498425064d02be0a585df014700040ee84ed218e026204bcd930ae6331a039c47f012d01762f980c500ba0a8453288cf087201cc531409f88fe027c833917713ed027e4e389bd0be6434204bc0cf1fe6223204ac70d138d024e01a89d2802b4004801814f05250006000802f0126028c04b80a30126000400b802f002a035c4e940158146024c00080d7013e028c00a809300020b240178a09012a2782051c0150126000416480270146282c4d9852113c5028e00080930592009c00a801708fe028c0614015833a0052051c001005e005c1648093013e028c23f802701961c3407c40a3804e))) (q (q (ReplayFast.packedGroup 6 0x1084212850e80570b640154033902218a2015c00101ee005c8038021000200cc01c801d008a0dbc026802b0dc2381c29e8ce71a02162c684404d84ca307c15782b1055a05fc5a9850e80570084022837506de007401c80330692000426a868b005614f4026855a8057326467f8d010056340a026c02106ea0da41bb82bb056a106489d8003009a046c24a84770942128c2bf4045803a00cc01080010026005c01780450a7a0aec15a82ad1c0e156c132850500b6124c00182810155016e02d834900c201ac5ac8d351a8611dc01583631a7901ae1048b3f183611dc2c98363183101865a58ca7199a11dc2c983631995016e5a68b4104122d6a01cc0210066000400981e5008a0dd41bb8039007a0404118404d8002005c810813d034230ca01cc00100260794022859f000611f40fe8cd319920fc46204033800203dc0108013002e143410a8221043e0094001847d006607fc6108c1307e22f1a019cd0b18920fc467f402b89f200cc18c8687037d009624990070805008601280210022000416c802b177235dc13a803919063f0438d806a8073005c000801304d6097c6dd8d5b181a0ab41538c1c80570004017802a805b00040098207041a0cec673402580e2000400b801320160084008802d1e5a009401c805b04720b6460e8d7703fe341c02681e080b7000400b900b177100b6008802100e20b6400080170026402c2868d491b3a30746dd8239005a07fc6838d7700b6013600b850103b21c6c0e78bbb19b2320c108804d02b6356c030810b0c8901c600b80110002402c0108c0d1f6e140416c8d7700d736ec02dc5e51b69008600880690022008402d8001002e402c16c80010026005c0178cd11a9207f46838217190602ec61881a11776056c00a896680b700840088001002e402c16c8d76805700540fb402180420004189802a80430074008802105b2005c00080130132383c41f82ad00ab2f2c13380e080430074008800100262f8c01082d91971008615680208057004403440218042085c0158055041e11545f440559a22097468e402b84122fda010c95904c500760008274802300042af400f844e235c0094007800e005400080130022137c26885612056003c44387d510ca15540508c07002e09d40388bf117fa42f441981cf055a0d52007c00f05c600bc43a8054800f0004007800705c6004426f801d09a2124c01080b50ab62dd2010c00f09be1344249805a801f003c00382e309be1344010887d0002004c015856110d2416c1c88781236e02742038c11078e0bac42f402b801e137c268855b0cb500861818021001e138c26885c509be0e4401585590ee60004009823920ae351a015c00f09be134432d80010ab500861a4800f005e138c26885c509be156400090571b21003e00787d50002004c010855100ee000426f84d10ab6139c035802b0c5101de00084df09a2156c010800f0026004400e8077016a11fc00382e306fa0f043b180c30f8501de000801d002202e426f84d10ab6003c03b801280d7138c26885c51b76416400b8d9280431f64007c0010026003c44383e50006138c26885c5002200840488017027e20cc0e78e8702561bac61f806b0e8a083c30640918002004c007888707ca138c26885c509be156c8924069800201a400940718002137c268902b0ac201c203bc76321621f12038c00100260044268803b040a005c0e7406985b2034a02dc55b230d01565e78012807711341158013802600ec00a80350076204484e801500aa01a4009803b14d20744787895680ab005401d8013006a005401d88111e26427450c403b807646841f78054807700ec02d8230807703046e8801514ee00ec50c80710d363c3c55040718026005450c8813102a255c8418eff154219e431c8def170a01a47638e511dba3f8c08b80030b562a2c0388e0b0432107c139405b80ee00ee0ce819b0076016a03bcdd10026005450c81e514ee05cc034809115423c3c2ee8fd700ee069a048c2d10d663c3203bca770bea12340f281731026068411b828f00b6255c11e824b186a0aa455086b50dca19cc0e485c305c2061a009c013034a01da009c8a700ee068c009805a807700ec03bc015138500ee01d819b12ae01dc5348a5700d101de01d88d900ee374453b809501222a2a04ac7cd00d1024646d806880ef00ec409881500d201dc04a8091001205446e88a7710b6049406d409580ee00ec04a8dd1031a01a4249803b1502066c4ab88d9014e19bc3a28ec71dba045c2d58fbd1c11025603b80690076066c4ab88d9150213d4249805f002e216c4a78b83024a19bc7a486cf0cc6039c1cb831e80ef01a401d88d915022a2c05d809b0762153c1ee855f182901560cf8003002601540d288ba80ab000c0098445091e01a40d281a30ed2224445381d1119e0154468826f11ba189c03884bb00ee3e9a02ac013034a01a445381d11ba2233a009c1a300aa004c0348445091e067c49b8a111346025425c80a31426153c04f40a380d2295c50687cd1489027e4d180e30abe284c05d8717076e305204ac9a300d212ec6ec855f152a14c202ac013012a067c02a842d141d01560098095033e24dc03489a30c4e017c18a80e3005e2e5c5d38f510bba015204ac0130ef2004c0718069091e029c3a980950ba6058c79d83110aca0a640cf8a15141a) (ReplayFast.packedGroup 6 0x14c009800105b200cc04a819d01ba01f2029c0130022000416c805306ee025429e805581b603a2029c01300aa000416c80530b623ab406680d280a7004c02a801106d2014c0f380850572106402d850f084e016202dc42300b3068400080ff01de05a202ac001008a014e0cd8032808b11d4235846f08d20adc05f40378026067c08780010a7a036c0ee4035a05a091c067402b8c020312009c2d900260002002c005005600b6313811e800b00ac01a8491034a127c4f28001006e278c01683e7000a276427b83fb05e60f3405380b7033e00cc07b8127017d00162e988ab000208e421f86570a4a0ef44ee859b000a449c3924037806a06944558001047227946ec89d90cae27741e18735006d00d60d28034800b068c2d588ab124e278c2db89c9006a0f0c1fd89d900a60ef402f8004806b22ac01a8000806f06944558001005a00d600889db1ed242c2016c003000227942e989e301d612142da855100b6182c4ec873f171e3cd479d819713b900ae00a89e0805300fc28080a08043068409e401d827a02140518493007a3a141f68811006e02d200bc055005a00ac01a82d900ba005c5f18c5b04ba2f2a00bc02b005a0164039805505b201a4042801d056a0acc0108035002e05fc07781a1020e041409e8045191a0fe4249817b00c23d0433d8029041609746bb406180da135c29f405580e600b401582d900c2005c5f18055034212bc00a823901ad015604c8035002e131c02a407380e600b401582d9003a0ab46234073806a0b640594061855a007202cc02d006a007416c80ad05b200b4015803502922f8c1348bca805b00ac02c806100e60b64391801d006a04bc0168dba80e701640308017019200ac010839f05b21c8c01a8493025a0e04201841d067e0d0407880e10c3e132c00e857f005a2ee48da8db480b30b64010801701921c8c01580c7003a132c2668501025204bc03f8493025a01cc5ba841d020e3d042bf8058825f00d42de8002825b124c0654129802e031c16c87230a0200ac09681291b7504b6109812b820a0782094c7231a9608046854061805604a416c806117e504a616c8723006a00741568c2117fe09845fc41278a72181a092c4bf06d9048e68a82611a1d01260d881b3001d010604d804900823da2014cccd199232245c8802919a1048629e8ec081eb023c07a40d7805e035a08fc02f05b502a605490be8237150c29b800e81af035c45a410b96721e6c5aa410184d62f0a074c2d901a700045e0902f0bca28fa056c2ad04c9011e04a80011e16011c021806780e2000a026c0bb021500ce08f80330a060004090876b012a0c140268f9d0202039c07480ad1b92019c3af40ad8242025408f803300023e741b78a6b01a602b2074c0010242025408f80331f3a0dbc53580bd0a72040409180d30ed60c14071875f09ee3724056c127198100ce00081210ed60254182811f015a048c087812501d2046c27e84fb1b7e00cc143816703c503a60008095024600f40744125815a043c0d340e78246039a087c11f024202b4000809502463e740d183750796037489b80e880fb44dc03e40ad821e0a1c0d08121012a00f43ad8001020e29ac0d2811f024a3e743b58095060a02b41fd91b3022e18a42878cc10c3a049e2c385931a590496146810f834a0684090811f0002043c000811f02420254074812386ee3e72087c76b012a0c1405284bf021e00cc28740e9812a167c03ec0950002000c0ea863501d207f403e41218056047e16c800e823b031423b411b9ed213f41bb808301cd045e08090c681270054049410392d223ac0818a2a80af06cc02b4099840a026204acfc70129026e5e7809a80eb01d411b4053867e1244029411584ee02e203ccb4716d2082c5aa406197ca080460e40578a320182029c0530f6601e2029c05300ad01b6036858b0b2236e2036cdad0b0a36ba02ec83f006b005400b802f00022b542a889d3022e259c00e80350d422b3c08a88e900da3ef402e4117805e005c00a81a111d22b5408ac001047215440158bb88223150c04e410d8a0e06ea028c50700a1042e0648378821307ec61c405183f60142026c1fb0099012e0fd804a80bb07ec02e40cb83f6032a024c1fb0091004e0fd86fc8003000400940fb83f603ea080c1fb09a903fe0fd816480e707ec039400983f60022079c1fb01e503e60fd81f681ef07ec07b40b783f602da078c1fb231503be0fd8f2e81db07ec4b240e783f61e82072c1fb182d038e0fd8d5081c307ec38d40df83f60aaa06ec1fb186502fe0fd80be81b707ec70340d983f613b206ac1fb0201034e0fd878281a307ec3dc40cf83f642b2066c1fb150503260fd850c818f07ec7db40c583f63592045c1fb0115030e0fd85ee818307ec7d540bd83f606e205dc1fb210d02e60fd90b2816b07ec84a40b383f6344a057c1fb1f25029e0fd8fc0814b07ec70740a383f6088a047c1fb011d02860fd81ce813f07ec05e409d83f607e204dc22d002502661148012812b089400940918c6a03a410083871b0101de6b185e51b1101c65ab86350b4607fc62283f119e5019631a85a3041a31bc6c083f11b2101862a18060800f001c0324067800e019a035c0070e5900c6003803080c3001c2744023800e008a02dc5f30ba616d46728432809b134c270404596c62d3412e8b5c8073)) (q (ReplayFast.packedGroup 6 0x3602f8007002600140008021007214f402c8054801701140068026800f017c0008007007e03540294007800e00b400740078002006c007849f004612d400f8007042a002c147824b049203d40468180800f001c01d401f801e3744011401b833e003e0078dd10009003e007801f0035005e00b804c803b005c00e4041802e0102028c01701a5012e00b80808093005c2384043802e210a01dc017007500f600b87128073005c04d4037802e02a2017c0171ca9009e00b8cc6804b005c15f4021802e05da00fc0170006000406488ff229e01c410a80648037000400f800f0006006c00080090b92010a00fc00f0006000405585510012006e00b80c90172085408683e300e1003e00b801b000203240028c3d003e002400a8251003227a407c800f202200ba007c01700a209ac007820d189d007e00b8001000a395485180ca803700040648011017203dc012400f802e0404028400d84160022005c0170215001602f8119000a0004006800b0222017c06286f50c51001600b8039000a00340078001187a0024024872300a2179400d850103b20284147871d1f7a01ec12590e100ae01d40d3401b802e30141068d28801f000401f80d5010a006a006c0050072000400b803b007e005c00f803a800b00e402f800f0012004c0068001000a009c010400f802e003c000809b0212151426e8085207e01e401e80ef014606840ce91b300b600dc249875a804309fc00cc55115a9001600b80390012017c007809b010a004c0068001000a03bc13f855113a9001600b8039000232ec0ce804b002a0012006c01700720b6c00b825b00020034007809b00f240fc00980a91086021408480a301de008406284dd006e041c1fc846c801b005c004825b0002032400680a10182133c02e8d7304b2039400c803b22f2027c04880c30005017600b825b001a028426680c1008604248bc8123040233b41308ce88087005c61e8051024609841068bf4801b005c12d800b001a00fc021803b187a027426e825916a208342d0404f802e02a40348842808b005c698403980be001e003828e806b005c5b9402b802e00aa018c045006900ae79f80691aad002600b80010012185c018802b180e00ec04d80171afa34ac6c782390072076466b8ba506e61a3c34886bd0c920b54232829d062a1b14045402b80620004015805d005600c4779402b80620024000808500561bd2018c0170012185c6be800119ae01840188085045e0444614829d009e2f7c16a4031802e01840008031001d018600b8d7d19ae002430b80010076026c1178c29009e1a3c35e82d5053a0444005828f13d2364403b850101fa028202ec017001e018411a4053842608c2018c03f003f03541184009801218a40394009802e01cc695800116d22dac25a81a5033e12e4152858b00a6363c6c4851900fa007c0048eb701f637fa004c0170012012429f857f01e600c402e811a803f007c173853e80fb005c15280531b1234ac2c58d8f000208e40d28f69180e00ec04d822f071e07646148cd7062a2e9402784bd08c901ce00b8d9280a3005c0288d9080d3005c053806900b20252036c01719ed01ae00b8c5080d3005c05380591f3a02f4182876b06ee14e40718c5100cf06740194063802e2dc2030c03f015d017e00b82da805f04e403f813e802f005c0004021804203ba011c001004603b4247805f005e011c03380630046017c247800101da011c03080678046068c0d2800101ba04947b44047833e0694000802f0972011a031c1210375008e08f81a3027a000c0cf805f034a000401784b9096a172401180478066004c02680410a7a06ea011c0010142031c0118215008d017e0d28001005e017c07685070a16018c25c84b50346000c09e802280c7000402f80ed00c6068c09e4063805a017c28585070a02000406480ed099a132c0d2819f0346000c03380631ed1019e000805f01da000c017850b0a0e032403240639d6e37642bf89050b7a16d40814061805e025a02fc02f05b6004c147405d8682018a02dc08f02390146697820d18110136238808e807334ac6c485891b1d008e0648065007e037c7b480870099001e02d81130026014401f81b50106008c0008475002200e408a822100120674003818080b701440008013002200e408a83770b3e0dd428382d90a6a000c1ca80e680a3004402d837100020b640098215167604343b5853b00c2014402e8249048e18a40cf805f03010186000810d00a214e437a405f811208d202dc0130022017402f8277000200e402d405f89261ab202ec0110026000401c80bb202202e4064805b85b208540334039814e169413c8f6101920092009c00105b2004c01c80950136016629e80bc80a716342c98d2a800b26c400282d1141100de1a08036807303640004037899a11dc24985c4806b079c15c850e8027004c008800105b200d41f38493007212940ce8037012a0dd42cf803d01c6381405784751e0100de0098011006a124c0298036807300d400980330072014e000853d0022124c1ba836506d6034201cc0350026004424980379f7a381201ac053006e004c00080590072016c01a828680b70b640008bc1002a3f3a01cc001008a00440f38085057200e402d81a7016206d4035829480b70044000804503ce0ae401c836906ee12943b3847680b3) (ReplayFast.packedGroup 3 0x8009001e000a000c0010256001a000c009000a000c0008dd10051000e0018009834a001a001c0051ba2001400381a100020034300800b002a274c4b38ad500320024350801101ee000c249900700960fec20e81170c3e0144033801d0b3d002e0058004801b0014049800b8016001c0d08001002600bc024804f008600dc01c813d07f23a84052400b800201ac0058063006a01b401580310021001e000800700be004c0068023096a12e4023819f050a140c019801700810036000800700be004c00286290042180401e8025034e0234006806f09f9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27624 : (runProg 6 (evenMask 217) (s27624,get4 s27624 0) p27624).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h56 h60 h64 h78 h80 h84 h87 h91 h96 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u88 := (R u96 (R u87 (R u84 Z1232 84) 87) 96)
  have u27 := (R u91 Z1360 91)
  have u92 := (R u96 (R u91 (R u84 Z1444 84) 91) 96)
  have u95 := (R u96 (R u91 (R u87 Z1603 87) 91) 96)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27624 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4328,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1099,(R Z5178 u78 78),Z1099,Z1099⟩,⟨Z2205,(R Z7002 u30 30),Z2205,Z2205⟩,(R u109 Z3147 109)⟩,⟨⟨(R u65 Z221 65),(R Z4701 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1352,Z5476,Z1352,Z1352⟩,⟨(R u45 Z2333 45),Z7288,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3467⟩,⟨⟨(R u80 Z381 80),Z4870,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1780,Z5790,Z1780,Z1780⟩,⟨(R u113 Z2552 113),(R Z7622 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3756⟩,⟨⟨(R Z665 u78 78),(R Z5027 u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1994,(R Z6719 u88 88),Z1994,Z1994⟩,⟨(R u56 Z2841 56),(R Z7778 u30 30),(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R Z4044 u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4427,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1140,Z5238,Z1140,Z1140⟩,⟨(R u107 Z2233 107),(R Z7036 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3261 u95 95)⟩,⟨⟨Z267,(R Z4749 u126 126),Z267,Z267⟩,⟨Z1478,Z5502,Z1478,Z1478⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7426 u88 88) u95 95),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3553⟩,⟨⟨Z471,(R Z4904 u78 78),Z471,Z471⟩,⟨Z1862,(R Z5841 u126 126),Z1862,Z1862⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R (R Z7651 u64 64) u88 88) u92 92),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩,Z3826⟩,⟨⟨(R u96 (R u80 Z820 80) 96),(R Z5056 u126 126),(R u96 (R u80 Z820 80) 96),(R u96 (R u80 Z820 80) 96)⟩,⟨Z2054,(R Z6843 u92 92),Z2054,Z2054⟩,⟨(R u113 Z2921 113),Z7833,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4524,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1276 u27 27),(R Z5283 u126 126),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u43 Z2251 43),(R Z7201 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3339⟩,⟨⟨Z300,Z4775,Z300,Z300⟩,⟨(R Z1516 u95 95),Z5627,(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u49 Z2495 49),(R Z7456 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3613⟩,⟨⟨(R Z511 u78 78),Z4930,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u109 Z1924 109),(R Z6100 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),(R Z7679 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3874⟩,⟨⟨(R u84 Z920 84),(R Z5096 u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z2076,(R Z6905 u88 88),Z2076,Z2076⟩,Z2982,(R Z4154 u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4624,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1311,Z5432,Z1311,Z1311⟩,⟨(R u45 Z2312 45),(R Z7251 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3433⟩,⟨⟨Z348,Z4829,Z348,Z348⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5723 u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z7570 u88 88) u95 95),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3684⟩,⟨⟨(R Z588 u16 16),Z4983,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1969,(R (R Z6565 u64 64) u92 92),Z1969,Z1969⟩,⟨(R Z2785 u126 126),(R (R Z7735 u30 30) u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R Z3978 u78 78)⟩,⟨⟨(R (R (R u84 (R Z1040 u83 83) 84) u88 88) u92 92),(R Z5143 u78 78),(R (R (R u84 (R Z1040 u83 83) 84) u88 88) u92 92),(R (R (R u84 (R Z1040 u83 83) 84) u88 88) u92 92)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6963 u95 95),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u60 Z3056 60),Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4344,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1107,(R Z5186 u78 78),Z1107,Z1107⟩,⟨(R u43 Z2213 43),(R Z7007 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3163⟩,⟨⟨(R u65 Z231 65),Z4708,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1356 u92 92),Z5482,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2337 45),(R (R Z7410 u64 64) u83 83),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3498⟩,⟨⟨(R Z402 u88 88),Z4878,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u43 Z1789 43),(R Z5805 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),(R Z7631 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3761⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5031,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z2020,Z6742,Z2020,Z2020⟩,⟨(R u56 Z2847 56),(R Z7787 u30 30),(R u56 Z2847 56),(R u56 Z2847 56)⟩,Z4056⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4443,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1144 u88 88),Z5242,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u107 Z2238 107),(R Z7141 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨Z273,(R Z4755 u78 78),Z273,Z273⟩,⟨(R Z1491 u30 30),Z5601,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R Z2456 u64 64),(R Z7434 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3560⟩,⟨⟨Z476,(R Z4912 u78 78),Z476,Z476⟩,⟨Z1879,Z5856,Z1879,Z1879⟩,⟨(R u84 Z2670 84),(R (R Z7655 u30 30) u88 88),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5064 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2058,(R Z6857 u95 95),Z2058,Z2058⟩,⟨Z2942,Z7837,Z2942,Z2942⟩,(R Z4113 u126 126)⟩⟩,⟨⟨⟨Z87,Z4531,Z87,Z87⟩,⟨(R u91 Z1283 91),(R Z5290 u126 126),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u107 Z2272 107),(R Z7226 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3357⟩,⟨⟨Z318,Z4779,Z318,Z318⟩,⟨(R u96 Z1547 96),Z5633,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u49 Z2505 49),(R Z7473 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3639⟩,⟨⟨(R u107 Z542 107),Z4936,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1943,(R Z6316 u30 30),Z1943,Z1943⟩,⟨Z2734,(R (R Z7684 u64 64) u88 88),Z2734,Z2734⟩,Z3878⟩,⟨⟨(R u84 Z924 84),(R Z5116 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z2082,Z6933,Z2082,Z2082⟩,(R (R Z2995 u124 124) u126 126),(R Z4164 u78 78)⟩⟩,⟨⟨⟨Z176,(R Z4644 u126 126),Z176,Z176⟩,⟨Z1322,Z5438,Z1322,Z1322⟩,⟨(R u109 Z2317 109),(R (R Z7256 u64 64) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3439⟩,⟨⟨Z357,Z4833,Z357,Z357⟩,⟨Z1731,(R Z5730 u126 126),Z1731,Z1731⟩,⟨(R u113 Z2521 113),(R Z7579 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3708⟩,⟨⟨(R Z615 u92 92),(R Z4989 u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1979,(R Z6586 u30 30),Z1979,Z1979⟩,⟨(R u56 Z2790 56),(R (R (R Z7747 u64 64) u92 92) u95 95),(R u56 Z2790 56),(R u56 Z2790 56)⟩,Z3990⟩,⟨⟨(R Z1064 u23 23),(R Z5159 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6972 u88 88) u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R u60 Z3074 60) u64 64),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4348,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1126,Z5213,Z1126,Z1126⟩,⟨(R u43 Z2223 43),Z7018,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z247,Z4736,Z247,Z247⟩,⟨(R (R (R u91 (R Z1408 u83 83) 91) u92 92) u95 95),Z5488,(R (R (R u91 (R Z1408 u83 83) 91) u92 92) u95 95),(R (R (R u91 (R Z1408 u83 83) 91) u92 92) u95 95)⟩,⟨(R u109 Z2357 109),(R Z7414 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3505⟩,⟨⟨(R u65 Z440 65),(R Z4887 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u107 Z1819 107),(R Z5821 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),(R Z7639 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3765⟩,⟨⟨(R Z746 u16 16),Z5037,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2044,(R Z6792 u64 64),Z2044,Z2044⟩,⟨(R u56 Z2856 56),(R Z7792 u30 30),(R u56 Z2856 56),(R u56 Z2856 56)⟩,Z4070⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4448,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u87 (R Z1195 u83 83) 87) u88 88) u95 95),Z5260,(R (R (R u87 (R Z1195 u83 83) 87) u88 88) u95 95),(R (R (R u87 (R Z1195 u83 83) 87) u88 88) u95 95)⟩,⟨(R u43 Z2243 43),Z7170,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3321⟩,⟨⟨Z286,(R Z4761 u78 78),Z286,Z286⟩,⟨Z1499,Z5607,Z1499,Z1499⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7443 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3589⟩,⟨⟨Z495,(R Z4916 u78 78),Z495,Z495⟩,⟨Z1887,Z6005,Z1887,Z1887⟩,⟨(R u49 Z2693 49),(R (R (R Z7659 u30 30) u64 64) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3859⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5068 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2062,Z6871,Z2062,Z2062⟩,⟨(R u60 Z2950 60),(R Z7842 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩,Z4118⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4546 u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u91 Z1292 91),(R Z5296 u126 126),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u45 Z2299 45),(R Z7234 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3392⟩,⟨⟨(R u87 Z334 87),Z4802,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1588,(R Z5641 u126 126),Z1588,Z1588⟩,⟨(R u113 Z2509 113),(R Z7485 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3656⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4958,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1955,(R Z6416 u30 30),Z1955,Z1955⟩,⟨(R u56 Z2749 56),(R Z7695 u92 92),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3882⟩,⟨⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R Z5121 u78 78),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨Z2090,(R Z6938 u95 95),Z2090,Z2090⟩,Z2999,(R Z4170 u78 78)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4666 u126 126),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1338,Z5456,Z1338,Z1338⟩,⟨(R u109 Z2325 109),(R Z7263 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3455⟩,⟨⟨Z365,Z4851,Z365,Z365⟩,⟨Z1756,(R Z5736 u126 126),Z1756,Z1756⟩,⟨(R u49 Z2527 49),(R (R Z7596 u64 64) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3715⟩,⟨⟨(R u45 Z627 45),Z5005,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1986,(R (R Z6598 u30 30) u64 64),Z1986,Z1986⟩,⟨Z2801,(R Z7759 u92 92),Z2801,Z2801⟩,Z4016⟩,⟨⟨Z1076,(R Z5166 u78 78),Z1076,Z1076⟩,⟨Z2175,(R Z6978 u88 88),Z2175,Z2175⟩,Z3105,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4362 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1130,Z5217,Z1130,Z1130⟩,⟨(R u107 Z2227 107),(R Z7026 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3232 u64 64)⟩,⟨⟨Z261,Z4743,Z261,Z261⟩,⟨(R u60 Z1429 60),Z5494,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7422 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3545⟩,⟨⟨Z460,Z4893,Z460,Z460⟩,⟨Z1849,(R Z5830 u126 126),Z1849,Z1849⟩,⟨(R u113 Z2602 113),(R (R Z7646 u88 88) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3773⟩,⟨⟨(R Z776 u95 95),(R Z5045 u126 126),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z2050,(R Z6827 u88 88),Z2050,Z2050⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7822 u64 64),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4468,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u56 Z1217 56),(R Z5266 u126 126),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u43 Z2247 43),Z7191,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3326⟩,⟨⟨Z296,(R Z4767 u78 78),Z296,Z296⟩,⟨Z1510,(R Z5623 u126 126),Z1510,Z1510⟩,⟨(R u80 Z2481 80),(R (R Z7452 u64 64) u92 92),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3608⟩,⟨⟨(R Z506 u78 78),Z4924,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u45 Z1892 45),(R Z6066 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2712 113),(R Z7674 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3863⟩,⟨⟨(R Z904 u20 20),(R Z5091 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u56 Z2066 56),(R Z6877 u64 64),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u60 Z2960 60),(R Z7850 u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩,(R Z4132 u78 78)⟩⟩,⟨⟨⟨Z141,Z4596,Z141,Z141⟩,⟨Z1305,Z5302,Z1305,Z1305⟩,⟨(R u45 Z2308 45),Z7244,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3403⟩,⟨⟨(R u87 Z342 87),Z4808,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u96 (R u80 Z1667 80) 96),(R Z5652 u126 126),(R u96 (R u80 Z1667 80) 96),(R u96 (R u80 Z1667 80) 96)⟩,⟨(R u113 Z2513 113),(R (R Z7563 u64 64) u83 83),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3677⟩,⟨⟨Z573,(R Z4964 u126 126),Z573,Z573⟩,⟨Z1964,(R (R Z6490 u64 64) u88 88),Z1964,Z1964⟩,⟨(R (R Z2781 u120 120) u126 126),Z7728,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,Z3886⟩,⟨⟨(R u84 Z1031 84),(R Z5139 u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z2099 u120 120),(R Z6945 u64 64),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u107 (R u91 Z3041 91) 107),(R (R Z4184 u78 78) u126 126)⟩⟩,⟨⟨⟨Z189,Z4676,Z189,Z189⟩,⟨Z1342,(R Z5462 u126 126),Z1342,Z1342⟩,⟨Z2329,Z7278,Z2329,Z2329⟩,Z3462⟩,⟨⟨(R Z377 u16 16),(R Z4857 u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1771,(R Z5745 u126 126),Z1771,Z1771⟩,⟨(R u49 Z2532 49),(R Z7601 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3724⟩,⟨⟨(R u109 Z659 109),Z5011,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1990,(R Z6669 u64 64),Z1990,Z1990⟩,⟨(R u87 Z2831 87),(R (R Z7768 u64 64) u92 92),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z4028⟩,⟨⟨Z1093,(R Z5172 u78 78),Z1093,Z1093⟩,⟨Z2201,(R Z6991 u64 64),Z2201,Z2201⟩,(R u45 Z3124 45),Z4319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4337,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1101,(R (R Z5181 u78 78) u126 126),Z1101,Z1101⟩,⟨Z2206,(R Z7003 u30 30),Z2206,Z2206⟩,(R u109 Z3150 109)⟩,⟨⟨(R u65 Z225 65),(R Z4702 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1353,(R Z5479 u126 126),Z1353,Z1353⟩,⟨(R u45 Z2334 45),(R Z7289 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3488⟩,⟨⟨(R u80 Z384 80),(R Z4874 u126 126),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1781,(R Z5800 u126 126),Z1781,Z1781⟩,⟨(R u113 Z2553 113),(R Z7626 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3758⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5028,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1995,(R Z6722 u30 30),Z1995,Z1995⟩,⟨(R u56 Z2843 56),(R Z7782 u30 30),(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4428,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1141,Z5239,Z1141,Z1141⟩,⟨(R u107 Z2234 107),(R Z7052 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3262 u95 95)⟩,⟨⟨Z270,Z4750,Z270,Z270⟩,⟨Z1479,(R Z5508 u126 126),Z1479,Z1479⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7430 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3555⟩,⟨⟨Z472,(R Z4906 u78 78),Z472,Z472⟩,⟨Z1863,(R Z5845 u126 126),Z1863,Z1863⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R (R Z7652 u30 30) u88 88) u95 95),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩,Z3827⟩,⟨⟨(R u96 (R u80 Z822 80) 96),(R Z5058 u78 78),(R u96 (R u80 Z822 80) 96),(R u96 (R u80 Z822 80) 96)⟩,⟨(R u56 Z2055 56),(R Z6850 u30 30),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u113 Z2924 113),Z7834,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4528,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1278 u27 27),Z5284,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7215 u88 88),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3341⟩,⟨⟨Z305,Z4776,Z305,Z305⟩,⟨Z1517,(R Z5630 u126 126),Z1517,Z1517⟩,⟨(R u49 Z2496 49),(R Z7457 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3620⟩,⟨⟨Z512,Z4931,Z512,Z512⟩,⟨(R u109 Z1925 109),(R Z6198 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2720 113),(R (R Z7681 u64 64) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3875⟩,⟨⟨(R u84 Z921 84),(R Z5097 u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z2077,(R Z6908 u30 30),Z2077,Z2077⟩,Z2992,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4628,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1315,Z5434,Z1315,Z1315⟩,⟨(R u109 Z2313 109),(R Z7253 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3434⟩,⟨⟨Z353,Z4830,Z353,Z353⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5724,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),(R Z7574 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3686⟩,⟨⟨(R Z590 u16 16),Z4984,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1972,(R (R Z6568 u64 64) u92 92),Z1972,Z1972⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7737 u30 30) u92 92),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩,(R Z3980 u78 78)⟩,⟨⟨(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R Z5146 u78 78) u126 126),(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6967,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u60 Z3061 60),Z4209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4345,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,(R (R Z5192 u78 78) u126 126),Z1108,Z1108⟩,⟨(R u43 Z2214 43),(R (R Z7008 u30 30) u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u65 Z232 65),(R Z4732 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1357 u92 92),Z5483,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2338 45),(R Z7411 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3500⟩,⟨⟨(R u1 Z414 1),(R Z4881 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u43 Z1801 43),(R Z5809 u126 126),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2557 113),(R Z7632 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3762⟩,⟨⟨(R Z696 u30 30),(R Z5034 u126 126),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2021,Z6758,Z2021,Z2021⟩,⟨(R u56 Z2850 56),(R Z7789 u30 30),(R u56 Z2850 56),(R u56 Z2850 56)⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4444,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1145 u88 88),(R Z5245 u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u107 Z2239 107),(R Z7143 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3317⟩,⟨⟨Z276,(R Z4757 u78 78),Z276,Z276⟩,⟨Z1492,Z5602,Z1492,Z1492⟩,⟨(R Z2457 u16 16),(R Z7435 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3564⟩,⟨⟨Z478,(R Z4913 u78 78),Z478,Z478⟩,⟨Z1884,(R Z5862 u126 126),Z1884,Z1884⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7656 u30 30) u88 88),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3831⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5065 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u56 Z2059 56),Z6863,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2946,Z7838,Z2946,Z2946⟩,(R Z4114 u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4532,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1284 91),Z5291,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u107 Z2273 107),(R Z7227 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3372⟩,⟨⟨(R u87 Z329 87),(R Z4782 u126 126),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1550,(R Z5636 u126 126),Z1550,Z1550⟩,⟨(R u113 Z2506 113),(R Z7478 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3641⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4953,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1949,(R Z6346 u64 64),Z1949,Z1949⟩,⟨(R u56 Z2736 56),(R (R Z7687 u64 64) u88 88),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3879⟩,⟨⟨Z926,(R Z5118 u78 78),Z926,Z926⟩,⟨Z2084,(R Z6934 u88 88),Z2084,Z2084⟩,(R Z2996 u124 124),(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4648,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1323,(R Z5441 u126 126),Z1323,Z1323⟩,⟨(R u109 Z2321 109),(R (R Z7257 u30 30) u95 95),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3451⟩,⟨⟨Z359,(R Z4836 u126 126),Z359,Z359⟩,⟨Z1742,Z5731,Z1742,Z1742⟩,⟨Z2522,Z7584,Z2522,Z2522⟩,Z3710⟩,⟨⟨Z618,Z4990,Z618,Z618⟩,⟨Z1981,(R Z6588 u30 30),Z1981,Z1981⟩,⟨(R u56 Z2792 56),(R Z7754 u92 92),(R u56 Z2792 56),(R u56 Z2792 56)⟩,Z4000⟩,⟨⟨(R Z1065 u23 23),(R Z5160 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6973 u30 30) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R u60 Z3075 60) u64 64),Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4350,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1127,Z5214,Z1127,Z1127⟩,⟨(R u43 Z2224 43),(R Z7021 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3183 u30 30)⟩,⟨⟨Z249,Z4738,Z249,Z249⟩,⟨(R (R (R u91 Z1409 91) u92 92) u95 95),Z5489,(R (R (R u91 Z1409 91) u92 92) u95 95),(R (R (R u91 Z1409 91) u92 92) u95 95)⟩,⟨(R u109 Z2360 109),(R Z7415 u95 95),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3517⟩,⟨⟨(R u65 Z449 65),Z4888,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u107 Z1828 107),Z5823,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2588 49),(R (R Z7642 u64 64) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3767⟩,⟨⟨(R Z747 u16 16),(R Z5040 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2046,(R Z6800 u83 83),Z2046,Z2046⟩,⟨(R u56 Z2859 56),(R (R Z7793 u30 30) u64 64),(R u56 Z2859 56),(R u56 Z2859 56)⟩,Z4071⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4452,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u87 (R Z1196 u83 83) 87) u88 88) u95 95),Z5261,(R (R (R u87 (R Z1196 u83 83) 87) u88 88) u95 95),(R (R (R u87 (R Z1196 u83 83) 87) u88 88) u95 95)⟩,⟨(R u43 Z2244 43),(R Z7172 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3322⟩,⟨⟨Z289,(R Z4762 u78 78),Z289,Z289⟩,⟨Z1500,Z5618,Z1500,Z1500⟩,⟨(R u80 Z2476 80),(R (R Z7444 u30 30) u92 92),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3591⟩,⟨⟨Z500,(R (R Z4919 u78 78) u126 126),Z500,Z500⟩,⟨Z1888,Z6006,Z1888,Z1888⟩,⟨(R u49 Z2699 49),(R (R (R Z7666 u64 64) u88 88) u95 95),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5071 u78 78) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u56 Z2063 56),Z6872,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u60 Z2957 60),Z7843,(R u60 Z2957 60),(R u60 Z2957 60)⟩,Z4120⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4548 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1293 91),Z5297,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u45 Z2300 45),(R (R Z7237 u64 64) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3393⟩,⟨⟨Z335,Z4804,Z335,Z335⟩,⟨(R (R (R Z1593 u23 23) u27 27) u32 32),Z5642,(R (R (R Z1593 u23 23) u27 27) u32 32),(R (R (R Z1593 u23 23) u27 27) u32 32)⟩,⟨(R u113 Z2510 113),(R Z7488 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3658⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4959,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1956,(R Z6448 u64 64),Z1956,Z1956⟩,⟨(R u56 Z2750 56),(R (R Z7696 u64 64) u92 92),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3883⟩,⟨⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R Z5122 u78 78),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨Z2093,Z6940,Z2093,Z2093⟩,(R u60 (R u43 Z3005 43) 60),(R Z4171 u78 78)⟩⟩,⟨⟨⟨Z185,(R Z4668 u126 126),Z185,Z185⟩,⟨Z1339,Z5457,Z1339,Z1339⟩,⟨(R u109 Z2326 109),(R (R Z7264 u30 30) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3456⟩,⟨⟨Z369,Z4852,Z369,Z369⟩,⟨Z1768,Z5738,Z1768,Z1768⟩,⟨(R u49 Z2529 49),(R Z7598 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3716⟩,⟨⟨(R u45 Z628 45),Z5006,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1987,(R (R Z6600 u30 30) u64 64),Z1987,Z1987⟩,⟨Z2804,(R Z7761 u92 92),Z2804,Z2804⟩,Z4020⟩,⟨⟨Z1077,(R Z5167 u78 78),Z1077,Z1077⟩,⟨Z2176,(R (R Z6981 u64 64) u88 88),Z2176,Z2176⟩,(R u45 Z3108 45),(R Z4246 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4363 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1131,(R Z5220 u126 126),Z1131,Z1131⟩,⟨(R u107 Z2228 107),(R Z7030 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3234 u64 64)⟩,⟨⟨Z262,Z4744,Z262,Z262⟩,⟨(R (R (R Z1434 u20 20) u27 27) u32 32),(R Z5497 u126 126),(R (R (R Z1434 u20 20) u27 27) u32 32),(R (R (R Z1434 u20 20) u27 27) u32 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7423 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3546⟩,⟨⟨Z463,(R Z4896 u126 126),Z463,Z463⟩,⟨Z1853,Z5831,Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R (R Z7647 u88 88) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3774⟩,⟨⟨(R u96 (R u80 Z809 80) 96),Z5046,(R u96 (R u80 Z809 80) 96),(R u96 (R u80 Z809 80) 96)⟩,⟨Z2051,(R (R Z6828 u64 64) u88 88),Z2051,Z2051⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7826 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩,Z4088⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4517,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1222 u20 20) u23 23) u32 32),Z5267,(R (R (R Z1222 u20 20) u23 23) u32 32),(R (R (R Z1222 u20 20) u23 23) u32 32)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7193 u30 30),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3327⟩,⟨⟨(R Z297 u78 78),Z4769,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1513 u95 95),Z5624,(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨Z2482,(R (R Z7453 u30 30) u95 95),Z2482,Z2482⟩,Z3609⟩,⟨⟨(R Z507 u78 78),Z4926,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u45 Z1898 45),(R Z6068 u30 30),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2713 113),(R Z7675 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3866⟩,⟨⟨(R Z905 u20 20),(R Z5093 u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z2067,(R Z6880 u64 64),Z2067,Z2067⟩,⟨(R u60 Z2961 60),(R Z7851 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨Z146,Z4600,Z146,Z146⟩,⟨Z1307,(R Z5305 u126 126),Z1307,Z1307⟩,⟨(R u45 Z2309 45),Z7246,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3405⟩,⟨⟨(R u87 Z343 87),(R Z4811 u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u96 (R (R (R Z1673 u88 88) u92 92) u95 95) 96),Z5718,(R u96 (R (R (R Z1673 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1673 u88 88) u92 92) u95 95) 96)⟩,⟨(R u113 Z2514 113),(R Z7567 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3680⟩,⟨⟨Z579,Z4965,Z579,Z579⟩,⟨Z1965,(R (R Z6492 u64 64) u88 88),Z1965,Z1965⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7729 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,Z3930⟩,⟨⟨(R (R (R u84 (R Z1036 u83 83) 84) u88 88) u92 92),(R Z5140 u78 78),(R (R (R u84 (R Z1036 u83 83) 84) u88 88) u92 92),(R (R (R u84 (R Z1036 u83 83) 84) u88 88) u92 92)⟩,⟨(R Z2100 u120 120),(R Z6959 u88 88),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u107 Z3042 107),(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4686 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1343,Z5463,Z1343,Z1343⟩,⟨(R u45 Z2330 45),Z7280,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3463⟩,⟨⟨(R Z378 u16 16),Z4858,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1772,Z5746,Z1772,Z1772⟩,⟨(R u113 Z2549 113),(R Z7603 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3733⟩,⟨⟨(R u109 Z660 109),Z5022,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1991,Z6677,Z1991,Z1991⟩,⟨(R u87 Z2832 87),(R (R Z7770 u30 30) u95 95),(R u87 Z2832 87),(R u87 Z2832 87)⟩,Z4030⟩,⟨⟨Z1095,(R Z5173 u78 78),Z1095,Z1095⟩,⟨Z2202,(R (R Z6992 u30 30) u92 92),Z2202,Z2202⟩,(R u45 Z3125 45),Z4325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4340,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1102,(R Z5182 u78 78),Z1102,Z1102⟩,⟨(R u43 Z2210 43),(R Z7004 u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u65 Z226 65),(R Z4703 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1354 u92 92),Z5480,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2335 45),(R Z7291 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3489⟩,⟨⟨(R u80 Z390 80),Z4876,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1782,Z5801,Z1782,Z1782⟩,⟨(R u113 Z2554 113),Z7628,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3759⟩,⟨⟨(R Z693 u16 16),Z5029,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2017,Z6725,Z2017,Z2017⟩,⟨(R u56 Z2844 56),(R Z7783 u30 30),(R u56 Z2844 56),(R u56 Z2844 56)⟩,(R Z4050 u78 78)⟩⟩,⟨⟨⟨Z35,Z4440,Z35,Z35⟩,⟨(R Z1142 u88 88),Z5240,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u107 Z2236 107),(R (R Z7109 u30 30) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3263 u95 95)⟩,⟨⟨Z271,(R Z4751 u78 78),Z271,Z271⟩,⟨(R Z1489 u30 30),Z5599,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7432 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3557⟩,⟨⟨Z474,(R Z4908 u78 78),Z474,Z474⟩,⟨Z1875,(R Z5852 u126 126),Z1875,Z1875⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7653 u30 30) u88 88),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩,Z3828⟩,⟨⟨(R u96 (R u80 Z823 80) 96),(R Z5060 u78 78),(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,⟨Z2056,(R Z6852 u30 30),Z2056,Z2056⟩,⟨(R u113 Z2928 113),Z7835,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4529,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1280 u27 27),Z5286,(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨(R u107 Z2269 107),(R Z7218 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3351⟩,⟨⟨Z309,Z4777,Z309,Z309⟩,⟨(R Z1518 u95 95),Z5631,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u49 Z2497 49),(R Z7459 u30 30),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3632⟩,⟨⟨(R u43 Z519 43),Z4932,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u109 Z1931 109),(R Z6230 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),(R Z7682 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3876⟩,⟨⟨(R u84 Z922 84),(R (R Z5100 u78 78) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z2079,Z6913,Z2079,Z2079⟩,(R (R Z2993 u124 124) u126 126),(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4632,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1316,Z5435,Z1316,Z1316⟩,⟨(R u109 Z2315 109),(R Z7254 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3436⟩,⟨⟨Z354,Z4831,Z354,Z354⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5726,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),(R Z7576 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3688⟩,⟨⟨(R Z591 u16 16),Z4985,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1975,(R Z6574 u30 30),Z1975,Z1975⟩,⟨Z2787,(R (R Z7739 u30 30) u92 92),Z2787,Z2787⟩,Z3982⟩,⟨⟨Z1042,(R Z5147 u78 78),Z1042,Z1042⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6970 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u60 Z3067 60),Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4346,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1111,Z5209,Z1111,Z1111⟩,⟨(R u43 Z2216 43),(R Z7012 u95 95),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u65 Z237 65),(R Z4733 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1359 u92 92),(R Z5486 u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2339 45),Z7412,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3501⟩,⟨⟨Z429,Z4882,Z429,Z429⟩,⟨(R u107 Z1815 107),(R Z5816 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),(R (R Z7633 u88 88) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3763⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5035,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z2032,Z6762,Z2032,Z2032⟩,⟨(R u56 Z2852 56),(R (R Z7790 u30 30) u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4445,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1147 u88 88),Z5246,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u107 Z2240 107),Z7159,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3318⟩,⟨⟨Z277,(R Z4759 u78 78),Z277,Z277⟩,⟨Z1497,Z5603,Z1497,Z1497⟩,⟨(R (R Z2458 u16 16) u64 64),Z7440,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3570⟩,⟨⟨Z483,(R Z4914 u78 78),Z483,Z483⟩,⟨Z1885,(R Z5868 u126 126),Z1885,Z1885⟩,⟨Z2681,(R (R Z7657 u30 30) u88 88),Z2681,Z2681⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5066 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2060,Z6869,Z2060,Z2060⟩,⟨(R u60 Z2947 60),(R Z7839 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩,(R Z4115 u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4534,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1286,Z5292,Z1286,Z1286⟩,⟨(R u107 Z2277 107),(R (R Z7228 u88 88) u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3375⟩,⟨⟨Z330,Z4783,Z330,Z330⟩,⟨(R u96 Z1556 96),Z5637,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u113 Z2507 113),(R Z7482 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3653⟩,⟨⟨(R u107 Z551 107),Z4955,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1950,(R Z6348 u64 64),Z1950,Z1950⟩,⟨(R u56 Z2745 56),(R (R Z7688 u30 30) u92 92),(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3880⟩,⟨⟨Z928,(R Z5119 u78 78),Z928,Z928⟩,⟨Z2086,Z6935,Z2086,Z2086⟩,(R Z2997 u126 126),(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4652,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1327,Z5442,Z1327,Z1327⟩,⟨(R u109 Z2322 109),(R Z7259 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3452⟩,⟨⟨Z360,Z4837,Z360,Z360⟩,⟨Z1754,Z5732,Z1754,Z1754⟩,⟨(R u49 Z2525 49),(R (R Z7588 u30 30) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3712⟩,⟨⟨(R u45 Z622 45),Z5003,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1982,(R Z6593 u30 30),Z1982,Z1982⟩,⟨(R u56 Z2793 56),(R Z7755 u92 92),(R u56 Z2793 56),(R u56 Z2793 56)⟩,Z4008⟩,⟨⟨(R u87 Z1070 87),(R (R Z5163 u78 78) u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6974 u88 88) u95 95),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R u60 Z3077 60) u64 64),Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4352,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1128,Z5215,Z1128,Z1128⟩,⟨(R u43 Z2225 43),Z7023,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z256,Z4740,Z256,Z256⟩,⟨(R (R (R u91 (R Z1411 u83 83) 91) u92 92) u95 95),(R Z5492 u126 126),(R (R (R u91 (R Z1411 u83 83) 91) u92 92) u95 95),(R (R (R u91 (R Z1411 u83 83) 91) u92 92) u95 95)⟩,⟨(R (R Z2381 u78 78) u126 126),Z7419,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3519⟩,⟨⟨Z455,Z4889,Z455,Z455⟩,⟨Z1837,(R Z5826 u126 126),Z1837,Z1837⟩,⟨(R u49 Z2590 49),(R (R (R Z7643 u30 30) u88 88) u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3769⟩,⟨⟨(R Z748 u16 16),Z5041,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2048,Z6812,Z2048,Z2048⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7796 u30 30) u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4462 u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u87 Z1198 87) u88 88) u95 95),Z5262,(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (R u87 Z1198 87) u88 88) u95 95)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7189,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3324⟩,⟨⟨(R Z294 u78 78),(R Z4763 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1501,Z5619,Z1501,Z1501⟩,⟨(R u80 Z2477 80),(R Z7449 u92 92),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3595⟩,⟨⟨Z501,(R Z4920 u78 78),Z501,Z501⟩,⟨Z1889,Z6007,Z1889,Z1889⟩,⟨(R u49 Z2700 49),(R (R Z7672 u64 64) u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5072 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2064,(R Z6873 u64 64),Z2064,Z2064⟩,⟨(R u60 Z2958 60),(R Z7845 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4552,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1296 91),Z5298,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u45 Z2301 45),(R Z7238 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3395⟩,⟨⟨(R u87 Z336 87),Z4805,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R (R Z1594 u23 23) u27 27) u32 32),(R Z5645 u126 126),(R (R (R Z1594 u23 23) u27 27) u32 32),(R (R (R Z1594 u23 23) u27 27) u32 32)⟩,⟨(R u113 Z2511 113),(R (R (R Z7522 u30 30) u83 83) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3672⟩,⟨⟨Z565,Z4960,Z565,Z565⟩,⟨Z1959,(R (R Z6458 u30 30) u88 88),Z1959,Z1959⟩,⟨Z2754,(R Z7703 u30 30),Z2754,Z2754⟩,Z3884⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R Z5125 u78 78) u126 126),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R Z2096 u120 120),Z6942,(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u60 (R u43 Z3007 43) 60),(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4672,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1340,Z5458,Z1340,Z1340⟩,⟨(R u109 Z2327 109),(R (R Z7271 u64 64) u95 95),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3458⟩,⟨⟨Z372,Z4853,Z372,Z372⟩,⟨Z1769,(R Z5741 u126 126),Z1769,Z1769⟩,⟨(R u49 Z2530 49),(R Z7599 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3719⟩,⟨⟨(R u45 Z634 45),Z5007,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1988,Z6637,Z1988,Z1988⟩,⟨(R u87 Z2828 87),(R Z7764 u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z4022⟩,⟨⟨(R u87 Z1082 87),(R (R Z5170 u78 78) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2177,(R Z6983 u30 30),Z2177,Z2177⟩,(R u45 Z3115 45),(R Z4248 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4364 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1138,Z5221,Z1138,Z1138⟩,⟨(R u107 Z2229 107),(R Z7033 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3239⟩,⟨⟨Z263,Z4745,Z263,Z263⟩,⟨Z1466,Z5498,Z1466,Z1466⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7424 u88 88) u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3547⟩,⟨⟨Z465,Z4897,Z465,Z465⟩,⟨Z1858,(R Z5837 u126 126),Z1858,Z1858⟩,⟨(R u113 Z2604 113),(R (R Z7648 u88 88) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3816⟩,⟨⟨(R u96 (R u80 Z811 80) 96),(R Z5049 u126 126),(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,⟨(R u56 Z2052 56),Z6833,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2893,(R Z7829 u64 64),Z2893,Z2893⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4519,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1254,Z5278,Z1254,Z1254⟩,⟨(R u43 Z2249 43),Z7198,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3328⟩,⟨⟨(R Z298 u78 78),Z4771,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1514 u95 95),Z5625,(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u49 Z2490 49),(R Z7454 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3610⟩,⟨⟨(R Z508 u78 78),Z4928,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u45 Z1905 45),(R Z6097 u64 64),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2714 113),(R (R Z7677 u64 64) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3868⟩,⟨⟨(R Z906 u20 20),(R Z5094 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u56 Z2068 56),(R Z6892 u30 30),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u60 Z2962 60),(R Z7852 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R Z4146 u78 78)⟩⟩,⟨⟨⟨Z152,Z4604,Z152,Z152⟩,⟨Z1309,Z5306,Z1309,Z1309⟩,⟨(R u45 Z2310 45),(R Z7247 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3418⟩,⟨⟨(R u87 Z345 87),Z4812,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1678,Z5719,Z1678,Z1678⟩,⟨(R u113 Z2515 113),(R (R Z7568 u88 88) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3682⟩,⟨⟨(R Z586 u16 16),Z4980,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1967,(R Z6532 u64 64),Z1967,Z1967⟩,⟨(R Z2783 u120 120),(R Z7732 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3974⟩,⟨⟨(R (R (R u84 (R Z1037 u83 83) 84) u88 88) u92 92),(R Z5141 u78 78),(R (R (R u84 (R Z1037 u83 83) 84) u88 88) u92 92),(R (R (R u84 (R Z1037 u83 83) 84) u88 88) u92 92)⟩,⟨(R Z2101 u120 120),(R Z6961 u92 92),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u107 (R u91 Z3044 91) 107),Z4194⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4688 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1350,Z5473,Z1350,Z1350⟩,⟨(R u45 Z2331 45),(R Z7282 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3464⟩,⟨⟨(R Z379 u16 16),Z4868,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1774,(R Z5752 u126 126),Z1774,Z1774⟩,⟨(R u113 Z2550 113),(R (R Z7604 u30 30) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3735⟩,⟨⟨(R u109 Z663 109),Z5023,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1992,(R Z6697 u64 64),Z1992,Z1992⟩,⟨(R u87 Z2833 87),(R (R Z7772 u30 30) u95 95),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z4032⟩,⟨⟨Z1096,(R (R Z5176 u78 78) u126 126),Z1096,Z1096⟩,⟨Z2203,(R Z6997 u92 92),Z2203,Z2203⟩,(R u109 Z3143 109),Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4342,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,(R (R Z5185 u78 78) u126 126),Z1105,Z1105⟩,⟨(R u43 Z2212 43),(R Z7005 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u65 Z227 65),(R Z4704 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1355 u92 92),Z5481,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2336 45),(R Z7292 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3496⟩,⟨⟨(R u80 Z394 80),Z4877,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1784,Z5802,Z1784,Z1784⟩,⟨(R u113 Z2555 113),(R Z7629 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3760⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5030,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z2018,(R Z6730 u64 64),Z2018,Z2018⟩,⟨(R u56 Z2846 56),(R Z7785 u30 30),(R u56 Z2846 56),(R u56 Z2846 56)⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4441,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1143 u88 88),Z5241,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u107 Z2237 107),(R Z7139 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u96 Z3300 96)⟩,⟨⟨Z272,(R Z4753 u78 78),Z272,Z272⟩,⟨(R Z1490 u30 30),Z5600,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2435,(R (R Z7433 u64 64) u88 88),Z2435,Z2435⟩,Z3559⟩,⟨⟨Z475,(R Z4910 u78 78),Z475,Z475⟩,⟨Z1876,(R Z5855 u126 126),Z1876,Z1876⟩,⟨(R u84 Z2664 84),(R (R Z7654 u30 30) u88 88),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3829⟩,⟨⟨(R u80 (R Z825 u78 78) 80),(R Z5062 u78 78),(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨(R u56 Z2057 56),(R (R Z6855 u30 30) u64 64),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u113 Z2934 113),(R Z7836 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4530,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1281 91),Z5287,(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u107 Z2270 107),Z7223,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3353⟩,⟨⟨Z315,Z4778,Z315,Z315⟩,⟨(R u96 Z1546 96),Z5632,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u49 Z2499 49),(R (R Z7460 u30 30) u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3633⟩,⟨⟨(R u43 Z521 43),(R Z4935 u126 126),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1939,(R Z6314 u30 30),Z1939,Z1939⟩,⟨(R u113 Z2726 113),(R Z7683 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3877⟩,⟨⟨(R u84 Z923 84),(R Z5101 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z2080,(R Z6916 u64 64),Z2080,Z2080⟩,(R (R Z2994 u124 124) u126 126),(R Z4162 u78 78)⟩⟩,⟨⟨⟨Z174,(R Z4642 u126 126),Z174,Z174⟩,⟨Z1321,Z5437,Z1321,Z1321⟩,⟨(R u109 Z2316 109),(R Z7255 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3437⟩,⟨⟨Z356,Z4832,Z356,Z356⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5727,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2520 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3707⟩,⟨⟨(R u80 Z602 80),Z4986,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1976,(R Z6585 u30 30),Z1976,Z1976⟩,⟨(R u56 Z2789 56),(R (R (R Z7740 u30 30) u64 64) u92 92),(R u56 Z2789 56),(R u56 Z2789 56)⟩,Z3984⟩,⟨⟨(R Z1063 u23 23),(R Z5158 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6971 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R u60 Z3073 60) u64 64),Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4347,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,Z5211,Z1114,Z1114⟩,⟨(R u43 Z2222 43),(R (R Z7015 u64 64) u95 95),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u65 Z239 65),Z4734,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R u91 (R Z1407 u83 83) 91) u92 92) u95 95),Z5487,(R (R (R u91 (R Z1407 u83 83) 91) u92 92) u95 95),(R (R (R u91 (R Z1407 u83 83) 91) u92 92) u95 95)⟩,⟨(R u109 Z2356 109),(R Z7413 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3503⟩,⟨⟨(R u65 Z437 65),Z4883,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u107 Z1818 107),Z5817,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,(R (R Z7634 u30 30) u88 88),Z2575,Z2575⟩,Z3764⟩,⟨⟨Z724,Z5036,Z724,Z724⟩,⟨Z2043,Z6787,Z2043,Z2043⟩,⟨(R u56 Z2853 56),(R Z7791 u30 30),(R u56 Z2853 56),(R u56 Z2853 56)⟩,Z4069⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4447,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1190 87),Z5259,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2241 107),(R Z7169 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3320⟩,⟨⟨Z285,(R Z4760 u78 78),Z285,Z285⟩,⟨Z1498,(R Z5606 u126 126),Z1498,Z1498⟩,⟨(R (R Z2459 u16 16) u64 64),Z7442,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3581⟩,⟨⟨Z489,(R Z4915 u78 78),Z489,Z489⟩,⟨Z1886,Z5957,Z1886,Z1886⟩,⟨(R u49 Z2688 49),(R (R Z7658 u30 30) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3858⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5067 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u56 Z2061 56),Z6870,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u60 Z2949 60),(R Z7841 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩,(R Z4116 u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4536,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1287,Z5293,Z1287,Z1287⟩,⟨(R u45 Z2298 45),(R (R Z7229 u30 30) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3378⟩,⟨⟨(R u87 Z332 87),Z4800,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R Z1570 u78 78) u126 126),Z5638,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u113 Z2508 113),Z7484,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3654⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4957,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1953,(R Z6401 u88 88),Z1953,Z1953⟩,⟨(R u56 Z2748 56),(R Z7693 u92 92),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3881⟩,⟨⟨Z934,(R Z5120 u78 78),Z934,Z934⟩,⟨Z2088,(R Z6937 u30 30),Z2088,Z2088⟩,(R (R Z2998 u124 124) u126 126),(R Z4169 u78 78)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4656,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1333 u30 30),Z5455,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u109 Z2324 109),(R Z7261 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3454⟩,⟨⟨Z363,Z4850,Z363,Z363⟩,⟨Z1755,Z5733,Z1755,Z1755⟩,⟨(R u49 Z2526 49),(R Z7593 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3713⟩,⟨⟨(R u45 Z625 45),Z5004,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1985,(R Z6594 u30 30),Z1985,Z1985⟩,⟨(R u56 Z2795 56),(R (R Z7758 u64 64) u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩,Z4014⟩,⟨⟨(R u87 Z1071 87),(R Z5164 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2155,(R Z6976 u88 88),Z2155,Z2155⟩,(R (R u60 Z3078 60) u64 64),Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4361 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1129,Z5216,Z1129,Z1129⟩,⟨(R u107 Z2226 107),Z7024,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3211⟩,⟨⟨Z258,Z4742,Z258,Z258⟩,⟨(R (R u91 (R Z1412 u83 83) 91) u95 95),Z5493,(R (R u91 (R Z1412 u83 83) 91) u95 95),(R (R u91 (R Z1412 u83 83) 91) u95 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7421,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3521⟩,⟨⟨Z459,(R Z4892 u126 126),Z459,Z459⟩,⟨Z1841,Z5827,Z1841,Z1841⟩,⟨(R u49 Z2591 49),(R (R Z7645 u88 88) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3771⟩,⟨⟨(R Z749 u16 16),Z5042,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2049,(R Z6823 u88 88),Z2049,Z2049⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7814 u64 64) u95 95),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩,Z4078⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4464 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u87 (R Z1199 u83 83) 87) u88 88) u95 95),Z5263,(R (R (R u87 (R Z1199 u83 83) 87) u88 88) u95 95),(R (R (R u87 (R Z1199 u83 83) 87) u88 88) u95 95)⟩,⟨(R u43 Z2246 43),(R Z7190 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3325⟩,⟨⟨(R Z295 u78 78),(R (R Z4766 u78 78) u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1509,Z5620,Z1509,Z1509⟩,⟨(R u80 Z2479 80),(R Z7451 u92 92),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3606⟩,⟨⟨Z505,Z4922,Z505,Z505⟩,⟨Z1890,Z6008,Z1890,Z1890⟩,⟨(R u113 Z2708 113),(R Z7673 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3862⟩,⟨⟨Z883,(R Z5089 u78 78),Z883,Z883⟩,⟨(R u56 Z2065 56),Z6876,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u60 Z2959 60),(R Z7848 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4592,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1299,(R Z5301 u126 126),Z1299,Z1299⟩,⟨(R u45 Z2306 45),(R Z7239 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3399⟩,⟨⟨(R u87 Z340 87),Z4807,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R (R Z1597 u23 23) u27 27) u32 32),Z5646,(R (R (R Z1597 u23 23) u27 27) u32 32),(R (R (R Z1597 u23 23) u27 27) u32 32)⟩,⟨(R u113 Z2512 113),(R (R Z7535 u30 30) u83 83),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3675⟩,⟨⟨Z568,Z4961,Z568,Z568⟩,⟨Z1962,(R (R Z6460 u30 30) u88 88),Z1962,Z1962⟩,⟨Z2759,(R (R Z7704 u30 30) u64 64),Z2759,Z2759⟩,Z3885⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R Z5126 u78 78),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R Z2098 u120 120),Z6944,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u107 Z3037 107),(R (R Z4182 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4674,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1341,Z5459,Z1341,Z1341⟩,⟨(R u109 Z2328 109),Z7276,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3460⟩,⟨⟨(R Z375 u16 16),Z4854,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1770,Z5742,Z1770,Z1770⟩,⟨(R u49 Z2531 49),(R Z7600 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3722⟩,⟨⟨(R u109 Z657 109),(R Z5010 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1989,(R Z6650 u64 64),Z1989,Z1989⟩,⟨(R u87 Z2829 87),(R (R Z7765 u64 64) u92 92),(R u87 Z2829 87),(R u87 Z2829 87)⟩,Z4026⟩,⟨⟨(R u87 Z1083 87),(R Z5171 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2178,Z6988,Z2178,Z2178⟩,(R u45 Z3121 45),Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4425,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1139,Z5236,Z1139,Z1139⟩,⟨(R u107 Z2230 107),(R Z7035 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3260 u95 95)⟩,⟨⟨Z265,Z4746,Z265,Z265⟩,⟨Z1477,(R Z5501 u126 126),Z1477,Z1477⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7425 u30 30) u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3550⟩,⟨⟨Z470,(R Z4903 u126 126),Z470,Z470⟩,⟨Z1859,Z5838,Z1859,Z1859⟩,⟨Z2628,(R (R Z7650 u88 88) u92 92),Z2628,Z2628⟩,Z3823⟩,⟨⟨(R u96 (R u80 Z813 80) 96),Z5050,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨Z2053,(R Z6842 u92 92),Z2053,Z2053⟩,⟨(R u49 Z2902 49),(R Z7831 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4520,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1275 u27 27),Z5279,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7200,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3337⟩,⟨⟨(R Z299 u78 78),Z4773,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1515 u95 95),Z5626,(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u49 Z2491 49),(R Z7455 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3612⟩,⟨⟨(R Z510 u78 78),Z4929,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u109 Z1918 109),(R Z6098 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),(R Z7678 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3873⟩,⟨⟨(R Z907 u20 20),(R Z5095 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u56 Z2069 56),Z6904,(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z2965,(R Z4148 u78 78)⟩⟩,⟨⟨⟨Z159,(R Z4616 u126 126),Z159,Z159⟩,⟨Z1310,(R Z5312 u126 126),Z1310,Z1310⟩,⟨(R u45 Z2311 45),(R (R Z7248 u30 30) u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3432⟩,⟨⟨(R u87 Z346 87),Z4827,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5720,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z7569 u30 30) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3683⟩,⟨⟨(R Z587 u16 16),Z4982,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1968,(R (R Z6533 u30 30) u92 92),Z1968,Z1968⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R (R Z7733 u30 30) u92 92) u95 95),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩,Z3976⟩,⟨⟨(R (R u84 (R Z1039 u83 83) 84) u92 92),(R Z5142 u78 78),(R (R u84 (R Z1039 u83 83) 84) u92 92),(R (R u84 (R Z1039 u83 83) 84) u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6962 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 (R u91 Z3045 91) 107),Z4196⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4692,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1351,Z5475,Z1351,Z1351⟩,⟨(R u45 Z2332 45),(R Z7286 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3465⟩,⟨⟨Z380,Z4869,Z380,Z380⟩,⟨Z1775,Z5789,Z1775,Z1775⟩,⟨(R u113 Z2551 113),(R Z7617 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3739⟩,⟨⟨(R u109 Z664 109),Z5024,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1993,(R Z6710 u64 64),Z1993,Z1993⟩,⟨(R Z2834 u120 120),(R (R (R Z7775 u30 30) u64 64) u95 95),(R Z2834 u120 120),(R Z2834 u120 120)⟩,(R Z4042 u126 126)⟩,⟨⟨Z1098,(R Z5177 u78 78),Z1098,Z1098⟩,⟨Z2204,(R (R Z7000 u64 64) u92 92),Z2204,Z2204⟩,(R u109 Z3145 109),Z4327⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27624 ok27624)
