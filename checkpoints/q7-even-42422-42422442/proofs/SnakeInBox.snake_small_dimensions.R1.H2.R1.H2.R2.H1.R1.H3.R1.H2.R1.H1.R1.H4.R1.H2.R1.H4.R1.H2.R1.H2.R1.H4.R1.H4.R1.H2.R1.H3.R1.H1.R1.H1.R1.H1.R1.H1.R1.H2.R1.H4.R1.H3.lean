import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s36991 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 1044949473497514064) (lf 57349)) (node (lf 57727112241189) (lf 1080971125838446656) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 105563719991326) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803241) (lf 7600959383852160712768) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 92919001325703) (lf 3162467) (lf 103366038847538) (lf 92919001325703)) (node (lf 133602945163411) (lf 7526983234382605828120) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101206733) (lf 112161460944936) (lf 15101206733) (lf 15101206733)) (node (lf 9372026984762366017742) (lf 14966423564) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14027071625) (lf 1008913529116033048) (lf 14027071625) (lf 14027071625)) (node (lf 66524279119913) (lf 9371864807339775852568) (lf 66524279119913) (lf 66524279119913)) (node (lf 679963) (lf 8855256905078282829868) (lf 679963) (lf 679963)) (node (lf 17114800375) (lf 114358336749576) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671579275) (lf 1008913530458210348) (lf 10671579275) (lf 10671579275)) (node (lf 97926681079912863791333380) (lf 1080962874132037660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 138555109113976) (lf 1925283) (lf 1925283)) (node (lf 1148555359906676926) (lf 9002812830075578630164) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1597587) (lf 3359035) (lf 93469494558756) (lf 1597587)) (node (lf 128104447385737) (lf 1144024267454660680) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898132676) (lf 9297969747952281223198) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 9371873836529263165504) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 3244399) (lf 130854501072952) (lf 11476770955)) (node (lf 64324987297813) (lf 6715389545532692463640) (lf 64324987297813) (lf 64324987297813)) (node (lf 120960776175764) (lf 8264961092519480180776) (lf 120960776175764) (lf 120960776175764)) (node (lf 16175194349) (lf 114354779979832) (lf 16175194349) (lf 16175194349))) (node (node (lf 10182836929063844724740) (lf 107214597963804) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 139101174472877) (lf 10603446300) (lf 139101174472877) (lf 139101174472877)) (node (lf 1810525) (lf 100067638165556) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933528) (lf 846766899294666764) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8191210140627843104918) (lf 15033172003) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490512007) (lf 1144019866924613660) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 8855301945472603127860) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 1044925284241702948) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 1098981674178215972) (lf 10000375941)) (node (lf 11611234445) (lf 1135030264486920288) (lf 11611234445) (lf 11611234445)) (node (lf 131405666967695) (lf 9150449838557864919070) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016824881924623630630956) (lf 8855365006862502707272) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13758472331) (lf 3449251) (lf 13154877508) (lf 13758472331)) (node (lf 1098981675319459988) (lf 138548666662936) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827033) (lf 9371864816135868874792) (lf 1827033) (lf 1827033)) (node (lf 68727597867123) (lf 15973736558) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10671562903) (lf 819741997224189982) (lf 10671562903) (lf 10671562903)) (node (lf 8523341855) (lf 927833887449874460) (lf 8523341855) (lf 8523341855)) (node (lf 778271) (lf 139650191573046) (lf 778271) (lf 778271)) (node (lf 17114816755) (lf 129751768203276) (lf 17114816755) (lf 17114816755))) (node (node (lf 319523) (lf 900827139937992756) (lf 319523) (lf 319523)) (node (lf 114912455614661) (lf 1117015860944044060) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 9150593965840568942644) (lf 15638257863) (lf 15638257863)) (node (lf 3227925) (lf 882798996190953514) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 104464745218086) (lf 13355786375)) (node (lf 16174653609) (lf 810731499300290584) (lf 16174653609) (lf 16174653609)) (node (lf 62127843418185) (lf 9150593953745941037086) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855504637150434525356) (lf 8855446074954330406990) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 113810124955787) (lf 3441023) (lf 127557308317776) (lf 113810124955787)) (node (lf 1107989974220062870) (lf 9371765728147973521432) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973286937) (lf 123156845821996) (lf 5973286937) (lf 5973286937)) (node (lf 139104933028021) (lf 10738532360) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88520954929301) (lf 878301994170105896) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926223028280) (lf 12214255644) (lf 175926223028280) (lf 175926223028280)) (node (lf 843877) (lf 131955086458956) (lf 843877) (lf 843877)) (node (lf 1139548161054572732) (lf 801728704534691860) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8412526037914533249156) (lf 1116992774085738550) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8560262142083443753096) (lf 8264898036627138740254) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487820840) (lf 9371810780636921724982) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408159) (lf 129753110380600) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3227955) (lf 1062977066146562152) (lf 1138821)) (node (lf 31338833158153) (lf 1144019866924613667) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114947084) (lf 131951999451166) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579048063144) (lf 9298059838636526469184) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 92919001325701) (lf 3309923) (lf 855787295239290930) (lf 92919001325701)) (node (lf 1089970077883973778) (lf 9371657641756916432920) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 16174948553) (lf 136350717116456) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788341966) (lf 127554087092307) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1204243) (lf 1135014318682636312) (lf 1204243) (lf 1204243)) (node (lf 66524816023577) (lf 9371873814539030609944) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608356753915930) (lf 8855337969871575646252) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577880247) (lf 738678309214519308) (lf 16577880247) (lf 16577880247))) (node (node (lf 1279072873654468628) (lf 1135014320024813612) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 112713432342661) (lf 900819985864507420) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 7379517383576880857140) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 1098959680723943444) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 9002812838871671652388) (lf 1409359877)) (node (lf 94569476931722) (lf 1080976073842098252) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854107422429315212) (lf 7527091324072197799966) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846250155) (lf 9371954901322555981888) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476885643) (lf 3457393) (lf 13153894456) (lf 11476885643)) (node (lf 134702859460787) (lf 8855211858086892765208) (lf 134702859460787) (lf 134702859460787)) (node (lf 729171) (lf 7379562412976084877352) (lf 729171) (lf 729171)) (node (lf 16175177961) (lf 127555966140499) (lf 16175177961) (lf 16175177961))) (node (node (lf 99516071190661) (lf 112161125400604) (lf 99516071190661) (lf 99516071190661)) (node (lf 138551351550124) (lf 900806791724777500) (lf 138551351550124) (lf 138551351550124)) (node (lf 8389369933) (lf 131953475846196) (lf 8389369933) (lf 8389369933)) (node (lf 136905708339416) (lf 93467883945996) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10805829785) (lf 16107724912) (lf 10805829785) (lf 10805829785)) (node (lf 8486430125394151096454) (lf 1117002666804314140) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 9150485879449511854132) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 765703206855852070) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3490121) (lf 114360215797796) (lf 13221666949)) (node (lf 12684992677) (lf 1117024662070427760) (lf 12684992677) (lf 12684992677)) (node (lf 8191291231262545068174) (lf 7600959365160463040542) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873101) (lf 9298276015816687157320) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918828891447050372) (lf 3187075) (lf 13960183888) (lf 918828891447050372)) (node (lf 34638307680295) (lf 7379508360984463310872) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827015) (lf 9371954888128416448552) (lf 1827015) (lf 1827015)) (node (lf 66528306044981) (lf 720654014831771656) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12282159251) (lf 878307491057238046) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117023) (lf 1134999473395925020) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826975) (lf 123158187999296) (lf 1826975) (lf 1826975)) (node (lf 1711436586065756268) (lf 87970460139534) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1368227) (lf 1080971125033140276) (lf 1368227) (lf 1368227)) (node (lf 114912455614601) (lf 1135039055815114780) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 9298239976024551850036) (lf 16577781927) (lf 16577781927)) (node (lf 3408153) (lf 1098971778305130538) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 846774597889441834) (lf 13356032135)) (node (lf 1581225) (lf 918817891967795224) (lf 1581225) (lf 1581225)) (node (lf 114912858317001) (lf 9298239963929923944478) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856929871) (lf 9298276029010826690656) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1171593) (lf 89620398440472) (lf 130857453863016) (lf 1171593)) (node (lf 31339772813337) (lf 8265006119719660945432) (lf 31339772813337) (lf 31339772813337)) (node (lf 2040025) (lf 139649520484396) (lf 2040025) (lf 2040025)) (node (lf 16980549861) (lf 90169080578056) (lf 16980549861) (lf 16980549861))) (node (node (lf 119307817394313) (lf 1008898686447255592) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953575585) (lf 13825064988) (lf 12953575585) (lf 12953575585)) (node (lf 106994141370981130044981282) (lf 123159127523406) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2089087) (lf 1044923084413141012) (lf 2089087) (lf 2089087))) (node (node (lf 88859811120682653817520134) (lf 1144014371850010678) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7181295691) (lf 9371702681051725103134) (lf 7181295691) (lf 7181295691)) (node (lf 108807751488355205353373736) (lf 8265060179407863906358) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3178789) (lf 107764757299268) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 15839002732) (lf 1138823)) (node (lf 11342766245) (lf 918844288233209928) (lf 11342766245) (lf 11342766245)) (node (lf 130305886871693) (lf 6715425577628246376478) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150666052578913616040) (lf 8855355995265201438784) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 110512261243017) (lf 3309929) (lf 127555295051826) (lf 110512261243017)) (node (lf 31339638579221) (lf 7084306412609045069848) (lf 31339638579221) (lf 31339638579221)) (node (lf 942163) (lf 7084360464600666636328) (lf 942163) (lf 942163)) (node (lf 62129856913489) (lf 122606552809508) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 89620801110044) (lf 12013707411) (lf 12013707411)) (node (lf 4228276267) (lf 9150666008041444212760) (lf 4228276267) (lf 4228276267)) (node (lf 1810587) (lf 9371864818334892130348) (lf 1810587) (lf 1810587)) (node (lf 2039929) (lf 87970325921804) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 12215148598) (lf 1302559) (lf 1302559)) (node (lf 13758931077) (lf 1116992771199516700) (lf 13758931077) (lf 13758931077)) (node (lf 7047258181) (lf 8855256909476329340980) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 12617678868) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 1044925280483213348) (lf 2483134469)) (node (lf 128654337392778) (lf 1144026468625399884) (lf 128654337392778) (lf 128654337392778)) (node (lf 61028331806735) (lf 9150404802561591132190) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930667) (lf 9298276011418640646208) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 42333143932939) (lf 3195253) (lf 16375513144) (lf 42333143932939)) (node (lf 103915996881045) (lf 100065759117336) (lf 103915996881045) (lf 103915996881045)) (node (lf 680007) (lf 8855301938875533361192) (lf 680007) (lf 680007)) (node (lf 7852679219) (lf 1044957721847988286) (lf 7852679219) (lf 7852679219))) (node (node (lf 810731505810817156) (lf 131954482479132) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362592311) (lf 1116979577059786780) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 105565330604086) (lf 15101305037) (lf 15101305037)) (node (lf 8389615723) (lf 9395699724) (lf 8389615723) (lf 8389615723))) (node (node (lf 15100813471) (lf 16913031292) (lf 15100813471) (lf 15100813471)) (node (lf 44535120437257) (lf 1080976068271767580) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 8855355988668131672116) (lf 16443547813) (lf 16443547813)) (node (lf 3326221) (lf 936839992696242214) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006706695) (lf 3457357) (lf 134151425392676) (lf 1006706695)) (node (lf 15906349229) (lf 1135043456478969976) (lf 15906349229) (lf 15906349229)) (node (lf 1712209) (lf 9371846796239801221150) (lf 1712209) (lf 1712209)) (node (lf 139104396091597) (lf 8855365009061525962828) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1215988393071165446) (lf 3416479) (lf 1071986466303623276) (lf 1215988393071165446)) (node (lf 105015642841239) (lf 9297969744653746339864) (lf 105015642841239) (lf 105015642841239)) (node (lf 1630359) (lf 9372062974519473537064) (lf 1630359) (lf 1630359)) (node (lf 13724936103172250566708) (lf 765699906710355976) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 6715326495144419672198) (lf 1080971123556745246) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1144019871287656606) (lf 819749693805658140) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1585320401457348696) (lf 139650862661696) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139105067245805) (lf 93468018163726) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 29140078370853) (lf 864791188308672547) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595131529) (lf 1144052852273938460) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642343) (lf 9372080995515052818484) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522841) (lf 936846589766008882) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740061028098481635332) (lf 3318163) (lf 936852087995236394) (lf 9740061028098481635332)) (node (lf 131954281644200) (lf 1134990677302804504) (lf 131954281644200) (lf 131954281644200)) (node (lf 123709085573321) (lf 9372080983420424912926) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503521126143666995278) (lf 9372063014101892137072) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1712271) (lf 878296495538143256) (lf 1712271) (lf 1712271)) (node (lf 66524816023607) (lf 9371810764144247308312) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101272217) (lf 7527082324569524437036) (lf 15101272217) (lf 15101272217)) (node (lf 9298276040563618513076) (lf 103363220275208) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 972861642219094152) (lf 11544059948) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 565315) (lf 16912449564) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 139651802185806) (lf 1876163) (lf 1876163)) (node (lf 14093884494345342271550) (lf 6567779561946705330196) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 819747502366670982) (lf 918839888039215168) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13758980235) (lf 7379472335485979164702) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915945) (lf 9150593966940080570422) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326245) (lf 134153036365940) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204363) (lf 3506487) (lf 7674593222366639472676) (lf 1204363)) (node (lf 15637749927) (lf 1117002669690388552) (lf 15637749927) (lf 15637749927)) (node (lf 130306960629957) (lf 7600869293167915466782) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960491) (lf 8265069192104676802624) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885787659) (lf 3244397) (lf 107764756545592) (lf 2885787659)) (node (lf 64324987412501) (lf 9297915701458217795608) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832672917) (lf 9150395800859894513704) (lf 14832672917) (lf 14832672917)) (node (lf 1657386792662138960) (lf 14966669354) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 15944596496403) (lf 1597468) (lf 15944596496403) (lf 15944596496403)) (node (lf 1414197356559417370) (lf 9372062965723380514840) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 2056395) (lf 9371954890327439704108) (lf 2056395) (lf 2056395)) (node (lf 13872496543863466164280) (lf 1044923083876270092) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10551960982613777367054) (lf 13423370312) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 6912811079) (lf 927847081589604380) (lf 6912811079) (lf 6912811079)) (node (lf 7315693605) (lf 7379562419573154644020) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 765702107344224292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 936852087592583204) (lf 9463472261)) (node (lf 59926403964941) (lf 1080987068958376032) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465358) (lf 7527136360068471586846) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930605) (lf 8265060189303468556360) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887797121270128132100) (lf 3252619) (lf 1098982775300456510) (lf 9887797121270128132100)) (node (lf 846776247694688404) (lf 113259898847256) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 974919) (lf 8265042157312772997160) (lf 974919) (lf 974919)) (node (lf 16577880243) (lf 13959323728) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080563219) (lf 139651063988252) (lf 2080563219) (lf 2080563219)) (node (lf 69823350956087) (lf 810740295393411100) (lf 69823350956087) (lf 69823350956087)) (node (lf 16980353229) (lf 123157516910646) (lf 16980353229) (lf 16980353229)) (node (lf 1040507) (lf 1062952875548573708) (lf 1040507) (lf 1040507))) (node (node (lf 123708011454617) (lf 864790095440904244) (lf 123708011454617) (lf 123708011454617)) (node (lf 99135164195684672269221896) (lf 1080977167783411740) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 8855364995867386429492) (lf 7449927719) (lf 7449927719)) (node (lf 3293455) (lf 11141382182) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4764852231) (lf 3457359) (lf 11140530214) (lf 4764852231)) (node (lf 130303739076749) (lf 711652306021744664) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 9298077834343338311710) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590573) (lf 9150666036628746534988) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13892706443) (lf 3539325) (lf 127556100358206) (lf 13892706443)) (node (lf 855784546461073558) (lf 8264961083723387158552) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288969) (lf 105564659515436) (lf 6510288969) (lf 6510288969)) (node (lf 16980549875) (lf 936836692550746120) (lf 16980549875) (lf 16980549875))) (node (node (lf 10330573011789929414664) (lf 1144003926154002462) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1581121) (lf 1080958476085461020) (lf 1581121) (lf 1581121)) (node (lf 8302034753247350751392) (lf 138551887888456) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 139104664395965) (lf 129751902421006) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 125906229469349) (lf 900827140072210486) (lf 125906229469349) (lf 125906229469349)) (node (lf 7969930299079227113608) (lf 7084306415907579953182) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642281) (lf 8265006136212335362102) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473693) (lf 12617777208) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740205152083657170950) (lf 3473761) (lf 104465013653546) (lf 9740205152083657170950)) (node (lf 7717969971) (lf 6641539518842936737816) (lf 7717969971) (lf 7717969971)) (node (lf 16174948559) (lf 98967321215016) (lf 16174948559) (lf 16174948559)) (node (lf 132507192058063) (lf 1004392885984198664) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1319053) (lf 878301993096364056) (lf 1319053) (lf 1319053)) (node (lf 35737953542185) (lf 7600977376260437671960) (lf 35737953542185) (lf 35737953542185)) (node (lf 1007709) (lf 9371756731943835041836) (lf 1007709) (lf 1007709)) (node (lf 8523800691) (lf 936852085713534984) (lf 8523800691) (lf 8523800691))) (node (node (lf 2080612379) (lf 819749693805658147) (lf 2080612379) (lf 2080612379)) (node (lf 1663171) (lf 900818886352863260) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 139653010145376) (lf 1892547) (lf 1892547)) (node (lf 140204578824383) (lf 9002749779680795328532) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1035927981061849222) (lf 927847081589628992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 9150359766565317345310) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 9298276005921082507318) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309863) (lf 1071961175657136190) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3309867) (lf 1062963872007028816) (lf 90117)) (node (lf 31338833174537) (lf 1116998271643877440) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162573) (lf 109961766567966) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789159081) (lf 8265042170506912530496) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110512261111943) (lf 3195235) (lf 936846584397103154) (lf 110512261111943)) (node (lf 819754100241744018) (lf 8264852997332330070040) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16174948557) (lf 113260972589096) (lf 16174948557) (lf 16174948557)) (node (lf 1144046262788374758) (lf 10738098232) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1712265) (lf 1080971123154092056) (lf 1712265) (lf 1712265)) (node (lf 66524279119897) (lf 8855364980474223640600) (lf 66524279119897) (lf 66524279119897)) (node (lf 1007691) (lf 9150404810258172526636) (lf 1007691) (lf 1007691)) (node (lf 16712130791) (lf 127552476479496) (lf 16712130791) (lf 16712130791))) (node (node (lf 86871821664394) (lf 1080971124496269356) (lf 86871821664394) (lf 86871821664394)) (node (lf 11953940559313576148996) (lf 1116991671687872540) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990851) (lf 139654620758136) (lf 1990851) (lf 1990851)) (node (lf 1148553160883421374) (lf 97866467393556) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 801730897383931940) (lf 7158066364012550996100)) (node (lf 15637749897) (lf 1144024269602144328) (lf 15637749897) (lf 15637749897)) (node (lf 8117504253868195217548) (lf 9371756724247253647390) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846282987) (lf 8855446067257749012544) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624254603) (lf 3285391) (lf 134153036005432) (lf 13624254603)) (node (lf 11363716797751741530132) (lf 7379472332187444281368) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 134155184308372) (lf 9150404808059149271080) (lf 134155184308372) (lf 134155184308372)) (node (lf 132507192074449) (lf 127550328823864) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 99516071190675) (lf 105564055535644) (lf 99516071190675) (lf 99516071190675)) (node (lf 139100905971885) (lf 810734797835190300) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510321741) (lf 105565196386356) (lf 6510321741) (lf 6510321741)) (node (lf 136905708437736) (lf 90169349013516) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 8191210140627843104910) (lf 15033720928) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15503843527) (lf 918844280247222300) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 9150449850652492824628) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 1062939682751217700) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 12617809956) (lf 11074117765)) (node (lf 15906218155) (lf 1144037461594194016) (lf 15906218155) (lf 15906218155)) (node (lf 131405532717199) (lf 9298023791147809767454) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016382146554406048989228) (lf 8855446071655795523656) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552835723) (lf 3473785) (lf 1044949475376562256) (lf 112711552835723)) (node (lf 1499191) (lf 139648178307096) (lf 1499191) (lf 1499191)) (node (lf 1777863) (lf 8855446054063609479208) (lf 1777863) (lf 1777863)) (node (lf 66528306159669) (lf 16376389748) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10268893319) (lf 819744752982736926) (lf 10268893319) (lf 10268893319)) (node (lf 69823216672799) (lf 1008898681950502940) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843423) (lf 109964048269376) (lf 1843423) (lf 1843423)) (node (lf 17114816747) (lf 134149814779916) (lf 17114816747) (lf 17114816747))) (node (node (lf 352291) (lf 1008905283517022260) (lf 352291) (lf 352291)) (node (lf 128106595147973) (lf 1135030259721961500) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 9298167918430513791028) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 936842191719497770) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 8560226090190170095654) (lf 11208351879)) (node (lf 1581229) (lf 819738698689249304) (lf 1581229) (lf 1581229)) (node (lf 62128917192781) (lf 9298167906335885885470) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368015970476) (lf 9150666047623862812768) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 927828394254614662) (lf 3473791) (lf 129756331606096) (lf 927828394254614662)) (node (lf 9076653868811560468630) (lf 7379562404179991855128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901657) (lf 131952938975276) (lf 8120901657) (lf 8120901657)) (node (lf 16712114405) (lf 6125057697579801018376) (lf 16712114405) (lf 16712114405))) (node (node (lf 84122774184073) (lf 864783498371137576) (lf 84122774184073) (lf 84122774184073)) (node (lf 21475369016) (lf 12885426204) (lf 21475369016) (lf 21475369016)) (node (lf 876647) (lf 136353133035596) (lf 876647) (lf 876647)) (node (lf 1139548160517701820) (lf 87970862792724) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8412526040113556504708) (lf 1116999922186387510) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 8855193846986918133790) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 9150485880549023481910) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440927) (lf 134151156957240) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 1071984265401319528) (lf 1204357)) (node (lf 57728185999397) (lf 1144019869408149568) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939107644646129676) (lf 136350046027806) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8855486620552901755048) (lf 9371846814931498893376) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11342651529) (lf 3457383) (lf 1071960077353467954) (lf 11342651529)) (node (lf 1089971177395601554) (lf 92369177608216) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16175079633) (lf 138549740404776) (lf 16175079633) (lf 16175079633)) (node (lf 1974385) (lf 130852622024787) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 1143997876691820568) (lf 3422724115) (lf 3422724115)) (node (lf 66524279021593) (lf 8855446045267516456984) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827037) (lf 9150485875051465343020) (lf 1827037) (lf 1827037)) (node (lf 17114783975) (lf 747685508469276684) (lf 17114783975) (lf 17114783975))) (node (node (lf 1279072873654468620) (lf 1144021519279570988) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 15369576645) (lf 918834384642424860) (lf 15369576645) (lf 15369576645)) (node (lf 1876069) (lf 7527091336166825705524) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 9932570644) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 97867541135396) (lf 2483101701)) (node (lf 128654404575394) (lf 1117004870861127756) (lf 128654404575394) (lf 128654404575394)) (node (lf 8707854109071898083468) (lf 7600878300367170224158) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15772246187) (lf 9150666030031676768320) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 3482023) (lf 1044949469739221048) (lf 13624500363)) (node (lf 99517816152213) (lf 9150359763266782461976) (lf 99517816152213) (lf 99517816152213)) (node (lf 729159) (lf 7527136365566029725736) (lf 729159) (lf 729159)) (node (lf 16175177937) (lf 130856850522222) (lf 16175177937) (lf 16175177937))) (node (node (lf 10268876933) (lf 112163272884252) (lf 10268876933) (lf 10268876933)) (node (lf 138551150149804) (lf 918821190502694940) (lf 138551150149804) (lf 138551150149804)) (node (lf 6241755165) (lf 136351522422836) (lf 6241755165) (lf 6241755165)) (node (lf 136905574121688) (lf 846774595876175884) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 106113677910169) (lf 16644333688) (lf 106113677910169) (lf 106113677910169)) (node (lf 1646665) (lf 1144024264971190300) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 9298059832039456702516) (lf 15906676933) (lf 15906676933)) (node (lf 3195149) (lf 801732003874881574) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3244363) (lf 127554355527716) (lf 13221798021)) (node (lf 11611185293) (lf 1135039060579942512) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092566125297806) (lf 8855337962174994251806) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127639757) (lf 9372062992111659581512) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 3219847) (lf 1062977068025610344) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 8264952076524132401176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023647) (lf 9298239969427482083368) (lf 2023647) (lf 2023647)) (node (lf 112434676557187077582389300) (lf 720657313366704136) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10671546503) (lf 900827138461597726) (lf 10671546503) (lf 10671546503)) (node (lf 140200551833759) (lf 1144006672784883740) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 131954281152576) (lf 1843297) (lf 1843297)) (node (lf 1711436586065756252) (lf 1098966279539032078) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1400995) (lf 1116991674574110772) (lf 1400995) (lf 1400995)) (node (lf 128107132035269) (lf 1144046255204073500) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 9372026952319524274228) (lf 15503777959) (lf 15503777959)) (node (lf 3424537) (lf 11409817642) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7305658333200028598407) (lf 3473755) (lf 97867943788586) (lf 7305658333200028598407)) (node (lf 16174817449) (lf 927825091356753944) (lf 16174817449) (lf 16174817449)) (node (lf 123709085573325) (lf 9372026940224896368670) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826572574823) (lf 9372063005305799114848) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14026924169) (lf 107212584484888) (lf 130857722298476) (lf 14026924169)) (node (lf 66524279136309) (lf 8855301930079440338968) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777817) (lf 6715425585324827770924) (lf 1777817) (lf 1777817)) (node (lf 139104664461493) (lf 747672308692598792) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 720660063086346376) (lf 1008898681950724136) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953559201) (lf 15033171996) (lf 12953559201) (lf 12953559201)) (node (lf 1892581) (lf 131955220676686) (lf 1892581) (lf 1892581)) (node (lf 14093884496544902529118) (lf 1062937482922655764) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 100616656707719) (lf 1144021519950659638) (lf 100616656707719) (lf 100616656707719)) (node (lf 99740291179273090748661770) (lf 94568603549726) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803303) (lf 9150503894947532996662) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195173) (lf 114361827065936) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 15973220462) (lf 1204359)) (node (lf 92919941079177) (lf 927851487487967304) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323589) (lf 7084360459103108497438) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 9150503900445091135552) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379454317793297612932) (lf 3342697) (lf 129754318340146) (lf 7379454317793297612932)) (node (lf 64325255864371) (lf 7379454317788934766616) (lf 64325255864371) (lf 64325255864371)) (node (lf 679955) (lf 7379508369780556333096) (lf 679955) (lf 679955)) (node (lf 62129722695761) (lf 1004407181514620964) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013723795) (lf 107212987154460) (lf 12013723795) (lf 12013723795)) (node (lf 8254906419) (lf 9298239960631389061144) (lf 8254906419) (lf 8254906419)) (node (lf 1827019) (lf 9150512896649229615148) (lf 1827019) (lf 1827019)) (node (lf 66528440393785) (lf 103364831576076) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10551960965571011592206) (lf 13087719478) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412634141899923931268) (lf 1144014369366392860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 9150404814656219037748) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 104463537258516) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 1098968476816965668) (lf 4630618117)) (node (lf 1417261) (lf 1008919579315667022) (lf 1417261) (lf 1417261)) (node (lf 61028197556295) (lf 9297978755151535980574) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930661) (lf 9372062987713613070400) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 42334217805837) (lf 3277173) (lf 1044939579771912254) (lf 42334217805837)) (node (lf 134702859460773) (lf 105563317338136) (lf 134702859460773) (lf 134702859460773)) (node (lf 974931) (lf 9150449844055423057960) (lf 974931) (lf 974931)) (node (lf 7986896947) (lf 1062972120357503038) (lf 7986896947) (lf 7986896947))) (node (node (lf 1237015) (lf 136350381572124) (lf 1237015) (lf 1237015)) (node (lf 4362592287) (lf 1134993975837704220) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 109963377180726) (lf 16980386013) (lf 16980386013)) (node (lf 1024123) (lf 882808890453426188) (lf 1024123) (lf 1024123))) (node (node (lf 123708011454623) (lf 17046986878) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729259970569) (lf 1117004865827602460) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 9150503893848021368884) (lf 15369543845) (lf 15369543845)) (node (lf 3162383) (lf 1044926383753330726) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 846770199574429734) (lf 2617319431)) (node (lf 15906218125) (lf 1135043458626453624) (lf 15906218125) (lf 15906218125)) (node (lf 44535523156041) (lf 7600977379558972555294) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091565) (lf 8855446073854818779212) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1216014781350232070) (lf 3441021) (lf 15839232108) (lf 1216014781350232070)) (node (lf 135802505322675) (lf 9371756720948718764056) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023575) (lf 9372080988917983051816) (lf 2023575) (lf 2023575)) (node (lf 139104933028083) (lf 801728703729385480) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1253401) (lf 1116982328389730334) (lf 1253401) (lf 1253401)) (node (lf 139650863194270) (lf 900814488306286620) (lf 139650863194270) (lf 139650863194270)) (node (lf 1585320401457348688) (lf 112163608428616) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139105067245757) (lf 936852086116188174) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 88255274378863047984037892) (lf 864791194952532022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668971721) (lf 92369580261406) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129454243881) (lf 7379562420672666271798) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375389) (lf 1044932980823097394) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205143286557491204) (lf 3375457) (lf 1044938479052324906) (lf 9740205143286557491204)) (node (lf 1466419) (lf 1143997876691763224) (lf 1466419) (lf 1466419)) (node (lf 132505178595529) (lf 94569274638376) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735787) (lf 9372081028500401651824) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10805682313) (lf 10939990040) (lf 10805682313) (lf 10805682313)) (node (lf 31339772715033) (lf 9150485864056349065240) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711885001) (lf 8264952087519248678956) (lf 16711885001) (lf 16711885001)) (node (lf 2023543) (lf 1044909887320424456) (lf 2023543) (lf 2023543))) (node (node (lf 972865490711134344) (lf 13087637548) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 614467) (lf 17046683676) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 131956428636256) (lf 1876131) (lf 1876131)) (node (lf 115457101795695841518534718) (lf 738671706507608084) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1035927981128999074) (lf 918841539252813888) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 13893197963) (lf 7527046288075924013086) (lf 13893197963) (lf 13893197963)) (node (lf 128108608430249) (lf 9298167919530025418806) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162407) (lf 1540256) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335435) (lf 3522871) (lf 8560036937906308562980) (lf 1335435)) (node (lf 128104447402121) (lf 1117002671837872200) (lf 128104447402121) (lf 128104447402121)) (node (lf 121509793800333) (lf 8264952079822667284510) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960235) (lf 8855365002464456196160) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033271307) (lf 3309933) (lf 114361826410552) (lf 5033271307)) (node (lf 31339638464533) (lf 9371702677753190219800) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443482261) (lf 9297969753449839362088) (lf 16443482261) (lf 16443482261)) (node (lf 1657386792527921232) (lf 14966734898) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 15944596496389) (lf 98966985670684) (lf 15944596496389) (lf 15944596496389)) (node (lf 11585104751532353863706) (lf 9372080980121890029592) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1663131) (lf 9150666019036560490540) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466033208) (lf 1062937482385784844) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 105014166282395) (lf 13691543628) (lf 105014166282395) (lf 105014166282395)) (node (lf 4899528711) (lf 1008911876090232860) (lf 4899528711) (lf 4899528711)) (node (lf 7852564549) (lf 7527136372163099492404) (lf 7852564549) (lf 7852564549)) (node (lf 3514795) (lf 90170691354660) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 1044938478649671716) (lf 10000343173)) (node (lf 59926403915789) (lf 1117015865977405536) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929432590) (lf 7600923336363444011038) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722466349) (lf 8855355999663247949896) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9887797121271134789642) (lf 3375481) (lf 12752224318) (lf 9887797121271134789642)) (node (lf 1098981675319574692) (lf 123155503644696) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 581655) (lf 9298059825442386935848) (lf 581655) (lf 581655)) (node (lf 16846315699) (lf 1071984269629177960) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080563207) (lf 10940039198) (lf 2080563207) (lf 2080563207)) (node (lf 69823350956063) (lf 819747494782369820) (lf 69823350956063) (lf 69823350956063)) (node (lf 794719) (lf 131953610063926) (lf 794719) (lf 794719)) (node (lf 17114833147) (lf 12617613324) (lf 17114833147) (lf 17114833147))) (node (node (lf 15101075617) (lf 878307492533633076) (lf 15101075617) (lf 15101075617)) (node (lf 99135754527523827993837576) (lf 1117005965339246620) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108203214782563847118569510) (lf 9150512901047276126260) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3326223) (lf 801734202898137130) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9597689991) (lf 3490127) (lf 882808892198256678) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 756688302966538264) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434569) (lf 9371864810638310735902) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127393965) (lf 9372026965513663807564) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671480967) (lf 3359103) (lf 130854635290686) (lf 10671480967)) (node (lf 1107989974220161190) (lf 8855256894083166552088) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120967257) (lf 109962706092076) (lf 8120967257) (lf 8120967257)) (node (lf 139104664576181) (lf 1044923083607834632) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10330573028832560988180) (lf 1144021518340046878) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 175926223028280) (lf 1116987273641295900) (lf 175926223028280) (lf 175926223028280)) (node (lf 1013431976714764448) (lf 139651399532616) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139104127525053) (lf 738678309751390228) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6641602578041397330052) (lf 918841538581725238) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8560226109437932765320) (lf 7379454321087469649950) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129453998121) (lf 8855301946572114755638) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490077) (lf 104464342564920) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205152083657170948) (lf 3490145) (lf 114360618450986) (lf 9740205152083657170948)) (node (lf 92487031301390908245950482) (lf 6715326495137909162008) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085556937) (lf 100066832859176) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735759) (lf 122604673761288) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14027071629) (lf 864780748853870616) (lf 14027071629) (lf 14027071629)) (node (lf 35737953542169) (lf 8855355973274968883224) (lf 35737953542169) (lf 35737953542169)) (node (lf 761883) (lf 7379517379178834346028) (lf 761883) (lf 761883)) (node (lf 8523800679) (lf 1044938476770623496) (lf 8523800679) (lf 8523800679))) (node (node (lf 237595) (lf 918841537910636588) (lf 237595) (lf 237595)) (node (lf 1613893) (lf 918833285130780700) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 136355548954736) (lf 1892515) (lf 1892515)) (node (lf 140204310388927) (lf 90169885884436) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1384489) (lf 1008911880586788928) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 9371720695450234617886) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835899561) (lf 9372062982216054931510) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326247) (lf 12751994942) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 1098992669026058320) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 1135012670153392192) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551661581) (lf 112160789856286) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835670185) (lf 8855337980866691924032) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10268778629) (lf 3228003) (lf 1098976173398360114) (lf 10268778629)) (node (lf 1089971177462849698) (lf 8855148807692109463576) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 132506252353737) (lf 123156577386536) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080995317913796814) (lf 104464342736958) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1712289) (lf 1116999920173121560) (lf 1712289) (lf 1712289)) (node (lf 35737953443865) (lf 9150512885654113337368) (lf 35737953443865) (lf 35737953443865)) (node (lf 614427) (lf 9371765739143089799212) (lf 614427) (lf 614427)) (node (lf 16712130743) (lf 720657313635139596) (lf 16712130743) (lf 16712130743))) (node (node (lf 1279038238836817932) (lf 1116987276527599660) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11953940561512599404548) (lf 1144013269854748700) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990819) (lf 139654889193596) (lf 1990819) (lf 1990819)) (node (lf 9408965512754617893054) (lf 103364025581588) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1089541) (lf 3506491) (lf 846774597486788644) (lf 1089541)) (node (lf 1400875) (lf 927853686511222860) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 7084369466302363254814) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943819) (lf 9150593972437638709312) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403045515) (lf 3342703) (lf 1540152) (lf 10403045515)) (node (lf 103915996995749) (lf 7527046284777389129752) (lf 103915996995749) (lf 103915996995749)) (node (lf 134154915709076) (lf 9297978760649094119464) (lf 134154915709076) (lf 134154915709076)) (node (lf 16175194345) (lf 127558314950712) (lf 16175194345) (lf 16175194345))) (node (node (lf 10268876947) (lf 107215269134364) (lf 10268876947) (lf 10268876947)) (node (lf 105565801316524) (lf 819741997224149020) (lf 105565801316524) (lf 105565801316524)) (node (lf 8389402717) (lf 112162266251316) (lf 8389402717) (lf 8389402717)) (node (lf 136905708437720) (lf 91268860657676) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 8191210140627843072142) (lf 15033172035) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893165191) (lf 927851479636181020) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 9298023803242437673012) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 1098968479770247204) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3424585) (lf 104464611000356) (lf 13221601413)) (node (lf 95119232770189) (lf 1144037463741677664) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532684431) (lf 9371810767442782191646) (lf 131405532684431) (lf 131405532684431)) (node (lf 110016824868412175078228012) (lf 9298167929425630068808) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13758472325) (lf 3506553) (lf 1062963873886077008) (lf 13758472325)) (node (lf 34638441930803) (lf 6715425574329711493144) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023641) (lf 9150593959243499175976) (lf 2023641) (lf 2023641)) (node (lf 68727597867109) (lf 720652915320127496) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12282175639) (lf 819741998096760862) (lf 12282175639) (lf 12282175639)) (node (lf 106115691372703) (lf 1080956277062172700) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827023) (lf 112163071557696) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 720657313769357326) (lf 2072701) (lf 2072701))) (node (node (lf 417827) (lf 1008913530995081268) (lf 417827) (lf 417827)) (node (lf 110514274869385) (lf 1144037459110920220) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 9371954894725486215220) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 1044928582776586282) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3490135) (lf 127554489745446) (lf 13355835527)) (node (lf 16174817453) (lf 864774695634042904) (lf 16174817453) (lf 16174817453)) (node (lf 62128917192777) (lf 9371954882630858309662) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007367613317292) (lf 9298240000213807661152) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9597722761) (lf 3506559) (lf 130855843250256) (lf 9597722761)) (node (lf 35737953558581) (lf 7527136356769936703512) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843417) (lf 136350985551916) (lf 1843417) (lf 1843417)) (node (lf 136905641205941) (lf 738665109437841416) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88520954929289) (lf 878307491728326696) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953575613) (lf 13422362652) (lf 12953575613) (lf 12953575613)) (node (lf 942183) (lf 138552156323916) (lf 942183) (lf 942183)) (node (lf 9335178535360133824700) (lf 103364831641620) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10847144912192706764834) (lf 1135007172595253302) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 5302231115) (lf 9150341752166807830558) (lf 5302231115) (lf 5302231115)) (node (lf 108807751456828358694338600) (lf 9298059833138968330294) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490079) (lf 1310776) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3309875) (lf 1099005863165591656) (lf 1335429)) (node (lf 57727112224777) (lf 1144019866924638272) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871749) (lf 138549069316126) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150634525732254580904) (lf 7600977398250670227520) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13490135177) (lf 3178857) (lf 12617924658) (lf 13490135177)) (node (lf 1482805) (lf 6641584554839210524696) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906966728) (lf 139649252048936) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856946281) (lf 1310803) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659219) (lf 1143997876692082712) (lf 10134659219) (lf 10134659219)) (node (lf 94300641405253634983526424) (lf 9298167903037351002136) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1810635) (lf 9371846803936382615596) (lf 1810635) (lf 1810635)) (node (lf 17114783927) (lf 765699906978791436) (lf 17114783927) (lf 17114783927))) (node (node (lf 10478164980977407000588) (lf 12080930868) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13490495621) (lf 927841584031383580) (lf 13490495621) (lf 13490495621)) (node (lf 7315726437) (lf 7600878312461798129716) (lf 7315726437) (lf 7315726437)) (node (lf 3252619) (lf 855787293226024980) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 103365099323428) (lf 4630585349)) (node (lf 1053936882281627786) (lf 1135019267223158860) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1695823) (lf 8264961087021922041886) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 9298239982621621616704) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7453250302387237781643) (lf 3506545) (lf 15570108472) (lf 7453250302387237781643)) (node (lf 134702322573477) (lf 9371720692151699734552) (lf 134702322573477) (lf 134702322573477)) (node (lf 974937) (lf 7600923341861002149928) (lf 974937) (lf 974937)) (node (lf 16175145169) (lf 1540179) (lf 16175145169) (lf 16175145169))) (node (node (lf 12147957909) (lf 123158389325852) (lf 12147957909) (lf 12147957909)) (node (lf 1135012671898681516) (lf 1008893184392282140) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8389369885) (lf 138550545711156) (lf 8389369885) (lf 8389369885)) (node (lf 2056315) (lf 97865930522636) (lf 2056315) (lf 2056315))) (node (node (lf 123705863954585) (lf 16644595832) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259986953) (lf 927853678659469340) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 9371846808334429126708) (lf 15906676901) (lf 15906676901)) (node (lf 3244301) (lf 91270202982438) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7231862348606289805445) (lf 3375437) (lf 129753378816036) (lf 7231862348606289805445)) (node (lf 15906218149) (lf 1144046257687216240) (lf 15906218149) (lf 15906218149)) (node (lf 8781650092566125265038) (lf 9150485867354883948574) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127639725) (lf 9372081006510169096264) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43432789794827) (lf 3375485) (lf 1071984267280367720) (lf 43432789794827)) (node (lf 93696104703966975552176150) (lf 8855247886883911794712) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1826967) (lf 9372026945722454507560) (lf 1826967) (lf 1826967)) (node (lf 13724918087124272316468) (lf 738678308946083848) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12282224791) (lf 1008895937332641822) (lf 12282224791) (lf 12282224791)) (node (lf 105565935550622) (lf 11543085084) (lf 105565935550622) (lf 105565935550622)) (node (lf 12986944728738600517712) (lf 136352327729216) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1711436586065690716) (lf 90169483231246) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1466531) (lf 1116999922052169780) (lf 1466531) (lf 1466531)) (node (lf 114912455598217) (lf 1135043453861691420) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 9298276004821570879540) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473689) (lf 97867272749106) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1122313) (lf 3490139) (lf 103365501976618) (lf 1122313)) (node (lf 1974441) (lf 1080947480969052184) (lf 1974441) (lf 1974441)) (node (lf 132505178595533) (lf 9298275992726942973982) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856897103) (lf 9372081019704308629600) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1319055) (lf 734173610880778264) (lf 1319055) (lf 1319055)) (node (lf 35737953558569) (lf 9150449835259330035736) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272265) (lf 7084360466799689891884) (lf 15101272265) (lf 15101272265)) (node (lf 16980549813) (lf 8560036922513145774088) (lf 16980549813) (lf 16980549813))) (node (node (lf 7969714099905612644488) (lf 1008913530189774888) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115624304800) (lf 16107044892) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925349) (lf 136353267253326) (lf 1925349) (lf 1925349)) (node (lf 14093884496544902398014) (lf 1098966279941685268) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 127005875314855) (lf 900825489529700416) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893214411) (lf 6641602572536254922782) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404873) (lf 9371864823832450269238) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227941) (lf 127555966599272) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 16375873652) (lf 1335431)) (node (lf 128104447402149) (lf 1008916280780783688) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724033677) (lf 7379508364282998194206) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742795) (lf 9298077853035035983936) (lf 7315742795) (lf 7315742795))) (node (node (lf 1138699) (lf 3178861) (lf 134152364916786) (lf 1138699)) (node (lf 29140480991253) (lf 8264898033328603856920) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443449541) (lf 8264952085320225423400) (lf 16443449541) (lf 16443449541)) (node (lf 13577312605488510992464) (lf 1044957720103157796) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 801725406134829203) (lf 107213658325020) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1414197357364789274) (lf 9372026936926361485336) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 2056415) (lf 8855446056262632734764) (lf 2056415) (lf 2056415)) (node (lf 66528306077753) (lf 882793497290637324) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960982613777399830) (lf 12886237248) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630279) (lf 900825483422728220) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 9297978767246163886132) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 134150351650836) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 11006312484) (lf 4630683653)) (node (lf 24741897609229) (lf 1135020366734786638) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 9371765731446508404766) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722662989) (lf 9372081002112122585152) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9887652997285959254020) (lf 3309941) (lf 1062953978281427006) (lf 9887652997285959254020)) (node (lf 134702859460757) (lf 109961363914776) (lf 134702859460757) (lf 134702859460757)) (node (lf 679959) (lf 9298023796645367906344) (lf 679959) (lf 679959)) (node (lf 16846332147) (lf 14966833214) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080579607) (lf 136352529055772) (lf 2080579607) (lf 2080579607)) (node (lf 8523358271) (lf 1144001175226662940) (lf 8523358271) (lf 8523358271)) (node (lf 1810637) (lf 112162400469046) (lf 1810637) (lf 1810637)) (node (lf 8523833459) (lf 936852085981970444) (lf 8523833459) (lf 8523833459))) (node (node (lf 12953329817) (lf 17047249022) (lf 12953329817) (lf 12953329817)) (node (lf 57729796874249) (lf 1135019264605519900) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 9298077846437966217268) (lf 7449944167) (lf 7449944167)) (node (lf 3211535) (lf 1062940782262845478) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764803079) (lf 3408207) (lf 93469628776486) (lf 4764803079)) (node (lf 103915460010125) (lf 1144050657881211000) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412365) (lf 8855355976573503766558) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057627309) (lf 9298167931624653324364) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1216014782356905990) (lf 3473789) (lf 15973449838) (lf 1216014782356905990)) (node (lf 105015642742935) (lf 7084369463003828371480) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568620961942) (lf 98967589650476) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 16712114419) (lf 87970057486344) (lf 16712114419) (lf 16712114419))) (node (node (lf 31337759285257) (lf 1134996726899245086) (lf 31337759285257) (lf 31337759285257)) (node (lf 1144019871287656606) (lf 918828887084204060) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1585320401457315920) (lf 123158724870216) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 139105067180221) (lf 1044938477173276686) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88255274414891845003001860) (lf 864791188510081078) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035209) (lf 6641584558137745408030) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129454227529) (lf 7527136373262611120182) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391773) (lf 1062947379332612146) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205152082650513412) (lf 3408225) (lf 1062952877561839658) (lf 9740205152082650513412)) (node (lf 3691421747) (lf 6198817661073102192664) (lf 3691421747) (lf 3691421747)) (node (lf 14027448521) (lf 6641602578033813061672) (lf 14027448521) (lf 14027448521)) (node (lf 132507192090831) (lf 9372081032898448162936) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1155209) (lf 13087473688) (lf 1155209) (lf 1155209)) (node (lf 66524279136297) (lf 9298059816646293913624) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564270233) (lf 8855247897879028072492) (lf 14564270233) (lf 14564270233)) (node (lf 8523817079) (lf 9127264264) (lf 8523817079) (lf 8523817079))) (node (node (lf 972865490711117960) (lf 810742501865848876) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1614019) (lf 819754091852234780) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 136354475212896) (lf 1925351) (lf 1925351)) (node (lf 140204578889967) (lf 846766899831537684) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1035920284480454790) (lf 927847081589604387) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15772246155) (lf 8264916051025648255006) (lf 15772246155) (lf 15772246155)) (node (lf 136905372803301) (lf 9371954895824997842998) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211559) (lf 936853186835775550) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597579) (lf 3178809) (lf 91270471270436) (lf 1597579)) (node (lf 11342749833) (lf 1135017068199903304) (lf 11342749833) (lf 11342749833)) (node (lf 130305886822541) (lf 8855247890182446678046) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846266603) (lf 9150512907644345892928) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885804043) (lf 3342701) (lf 127555966140472) (lf 2885804043)) (node (lf 64325255864357) (lf 94568200896536) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443285653) (lf 9371756729744811786280) (lf 16443285653) (lf 16443285653)) (node (lf 132507192107241) (lf 14966816824) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 29139004497941) (lf 107214463729692) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115557138605) (lf 756691601501437980) (lf 106115557138605) (lf 106115557138605)) (node (lf 2056347) (lf 9372026947921477763116) (lf 2056347) (lf 2056347)) (node (lf 13872496543862660726840) (lf 1098966279404814348) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 105014166282391) (lf 13691805772) (lf 105014166282391) (lf 105014166282391)) (node (lf 13893181639) (lf 1080969471201902620) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 7600923348458071916596) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 103365100175396) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 1062952877159186468) (lf 11074084997)) (node (lf 11611234469) (lf 1135030259721961507) (lf 11611234469) (lf 11611234469)) (node (lf 131405666967751) (lf 8265006123018195828766) (lf 131405666967751) (lf 131405666967751)) (node (lf 68726792233005) (lf 9371864833728054919240) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81000834017453136196747268) (lf 3408249) (lf 936856487249707076) (lf 81000834017453136196747268)) (node (lf 1098981675319574676) (lf 131951596797976) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 974871) (lf 8855355982071061905448) (lf 974871) (lf 974871)) (node (lf 1126035163149394098) (lf 15571083368) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 3691241495) (lf 13087522846) (lf 3691241495) (lf 3691241495)) (node (lf 4228309023) (lf 864783491727163420) (lf 4228309023) (lf 4228309023)) (node (lf 778319) (lf 136351656640566) (lf 778319) (lf 778319)) (node (lf 16980599027) (lf 107761535320076) (lf 16980599027) (lf 16980599027))) (node (node (lf 1008911880453079192) (lf 900818886352863267) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135754527527676485877768) (lf 1144027563506122780) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 9298086853637220974644) (lf 16040927463) (lf 16040927463)) (node (lf 3178773) (lf 93469226237994) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134560903) (lf 3539279) (lf 936852087726800934) (lf 10134560903)) (node (lf 12953428137) (lf 774702701744455704) (lf 12953428137) (lf 12953428137)) (node (lf 62128917192783) (lf 8855364983772758523934) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167116) (lf 9372062994310682837068) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13892706439) (lf 3383707) (lf 114362363281476) (lf 13892706439)) (node (lf 1107989974220161174) (lf 9150404799263056248856) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288921) (lf 112161729380396) (lf 6510288921) (lf 6510288921)) (node (lf 139104933028069) (lf 1062937482117349384) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330573028832560988168) (lf 11275624488) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 175926223028280) (lf 1144008871808172060) (lf 175926223028280) (lf 175926223028280)) (node (lf 1013431976714698912) (lf 113263388508236) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1139548161054703836) (lf 747685509006147604) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8412526040113757855906) (lf 1008906383028650038) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8560262138234951729288) (lf 7527028273677414498334) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500509225) (lf 9150449851752004452406) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522845) (lf 114359947362360) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10268778631) (lf 3514795) (lf 129753781469226) (lf 10268778631)) (node (lf 100617462112403) (lf 7084261376612771282968) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027432137) (lf 105564391079976) (lf 14027432137) (lf 14027432137)) (node (lf 140203773485263) (lf 1044957718224109576) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1712269) (lf 878307490654584856) (lf 1712269) (lf 1712269)) (node (lf 66524816023605) (lf 9150503878454858579992) (lf 66524816023605) (lf 66524816023605)) (node (lf 680011) (lf 7527091331768779194412) (lf 680011) (lf 680011)) (node (lf 8523800631) (lf 12617580552) (lf 8523800631) (lf 8523800631))) (node (node (lf 253979) (lf 927848737165393964) (lf 253979) (lf 253979)) (node (lf 55530505183301) (lf 927840484519739420) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990891) (lf 138554572243056) (lf 1990891) (lf 1990891)) (node (lf 1148555360443678942) (lf 801722101290909716) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 31338833174565) (lf 1008913531800387648) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710733) (lf 98966650126366) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108474212521) (lf 9372080996614564446262) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162411) (lf 1062957274937262148) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 1106053) (lf 3162419) (lf 13959954512) (lf 1106053)) (node (lf 57727112241161) (lf 1135014321366990912) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947140) (lf 123155906297886) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052579048063176) (lf 9150485886046581620800) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13490004101) (lf 3260771) (lf 11945836594) (lf 13490004101)) (node (lf 8929043885775664726162) (lf 9297870665461944008728) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206729) (lf 131952670539816) (lf 15101206729) (lf 15101206729)) (node (lf 1144046262788374734) (lf 114359947386960) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 936836692953890952) (lf 1134996726496591896) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 66524816023593) (lf 9298086838244058185752) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007643) (lf 8265042159511796252716) (lf 1007643) (lf 1007643)) (node (lf 17114783987) (lf 81373255860236) (lf 17114783987) (lf 17114783987))) (node (node (lf 10478164980977407000588) (lf 1116999921515298860) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13758963909) (lf 864791188308672540) (lf 13758963909) (lf 13758963909)) (node (lf 1597603) (lf 7084369478396991160372) (lf 1597603) (lf 1597603)) (node (lf 3162371) (lf 936830091722686484) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3522875) (lf 7674647265562168016932) (lf 872488965)) (node (lf 10994736873683535806474) (lf 1008918479804039244) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707854109071898132620) (lf 7379517371482252951582) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943787) (lf 9298167925027583557696) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 3375473) (lf 12751192120) (lf 11476787339)) (node (lf 103915996995733) (lf 8264916047727113371672) (lf 103915996995733) (lf 103915996995733)) (node (lf 134155184144532) (lf 9371765736944066543656) (lf 134155184144532) (lf 134155184144532)) (node (lf 16175194321) (lf 1826872) (lf 16175194321) (lf 16175194321))) (node (node (lf 12147925139) (lf 109964249595932) (lf 12147925139) (lf 12147925139)) (node (lf 138551351550132) (lf 864777994168942620) (lf 138551351550132) (lf 138551351550132)) (node (lf 6510321693) (lf 123157382692916) (lf 6510321693) (lf 6510321693)) (node (lf 1121531563521933528) (lf 846770197829599244) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8191210140077751713934) (lf 15033983072) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503777927) (lf 1080973869248479260) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 9371810779537410097204) (lf 15638241445) (lf 15638241445)) (node (lf 3326217) (lf 11007164452) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 8560226089090658467876) (lf 11074183301)) (node (lf 130303739125901) (lf 1117024659922944112) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297862) (lf 7527172388865490616350) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091627) (lf 9372026963314640552008) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13758734477) (lf 3539321) (lf 1071971073140834384) (lf 13758734477)) (node (lf 31339772796967) (lf 7084360455804573614104) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777815) (lf 9298167911833444024360) (lf 1777815) (lf 1777815)) (node (lf 68727597867061) (lf 846753704886501384) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10671546515) (lf 878301993499017246) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117047) (lf 1116985074618007580) (lf 140200686117047) (lf 140200686117047)) (node (lf 2089183) (lf 113262583201856) (lf 2089183) (lf 2089183)) (node (lf 14020088513050675347548) (lf 747685508603494414) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1351843) (lf 1080962877555081268) (lf 1351843) (lf 1351843)) (node (lf 128107132035271) (lf 1117024657037197340) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 9150666023434607001652) (lf 16040911015) (lf 16040911015)) (node (lf 3375385) (lf 1062942981286101034) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 129753513033766) (lf 11208417415)) (node (lf 1974445) (lf 900803493189877784) (lf 1974445) (lf 1974445)) (node (lf 12396716465226540220488) (lf 9150666011339979096094) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1957999) (lf 9372026976508780085344) (lf 1957999) (lf 1957999))) (node (node (lf 1171597) (lf 3539327) (lf 129757942218856) (lf 1171597)) (node (lf 31339772813353) (lf 7600923333064909127704) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777865) (lf 138550008840236) (lf 1777865) (lf 1777865)) (node (lf 16712114357) (lf 8560027915313891016712) (lf 16712114357) (lf 16712114357))) (node (node (lf 88520954912905) (lf 1008898681950502947) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691421857) (lf 13690830876) (lf 106115691421857) (lf 106115691421857)) (node (lf 942187) (lf 139651667968076) (lf 942187) (lf 942187)) (node (lf 1139544861982818492) (lf 936836693356052500) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10847144904496058220550) (lf 1135014320695902262) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5167996939) (lf 9297915704756752678942) (lf 5167996939) (lf 5167996939)) (node (lf 108807751488355205487591464) (lf 9371846809433940754486) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522847) (lf 104466222415934) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 15570567272) (lf 1597573)) (node (lf 57728185999369) (lf 1144021520621748288) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713566560397) (lf 139648580960286) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579047833768) (lf 8265060184905422045248) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13490266249) (lf 3211625) (lf 104465550524466) (lf 13490266249)) (node (lf 31339638579237) (lf 6715371531134182948888) (lf 31339638579237) (lf 31339638579237)) (node (lf 680003) (lf 6715425583125804515368) (lf 680003) (lf 680003)) (node (lf 62129856946257) (lf 1826976) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10403094675) (lf 1144021517937393688) (lf 10403094675) (lf 10403094675)) (node (lf 94300641436780481642561560) (lf 9371954879332323426328) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 2056413) (lf 9150503889449974857772) (lf 2056413) (lf 2056413)) (node (lf 16577781943) (lf 801728703997820940) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279072873654419468) (lf 13087703092) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 15369609413) (lf 1008906378532012060) (lf 15369609413) (lf 15369609413)) (node (lf 7852597349) (lf 8264961099116549947444) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 1098981673104474132) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 936838887815708708) (lf 1409392645)) (node (lf 1053936882281627786) (lf 1135019269370642508) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535523139599) (lf 8855256897381701435422) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941613) (lf 9372026958916594040896) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 3178869) (lf 15838576696) (lf 1155085)) (node (lf 134702322573461) (lf 98966247473176) (lf 134702322573461) (lf 134702322573461)) (node (lf 729111) (lf 8265006128515753967656) (lf 729111) (lf 729111)) (node (lf 1085498367919587536) (lf 1827004) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12147925125) (lf 131952334995484) (lf 12147925125) (lf 12147925125)) (node (lf 1564735) (lf 1080950779503951900) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 139650057355316) (lf 1843421) (lf 1843421)) (node (lf 8523849851) (lf 103363488710668) (lf 8523849851) (lf 8523849851))) (node (node (lf 12953329823) (lf 16912769148) (lf 12953329823) (lf 12953329823)) (node (lf 57729796874309) (lf 1008918473160097820) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 7600977391653600460852) (lf 16443547845) (lf 16443547845)) (node (lf 3293453) (lf 103365234393126) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3391821) (lf 130852890460196) (lf 1105927)) (node (lf 12684992653) (lf 1144046259834699888) (lf 12684992653) (lf 12684992653)) (node (lf 8781650092016033906830) (lf 9298059819944828796958) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091621) (lf 8265069198701746569292) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 43432789794823) (lf 3391869) (lf 15570796648) (lf 43432789794823)) (node (lf 93696104730989123407757334) (lf 9150395792063801491480) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023623) (lf 9298275998224501112872) (lf 2023623) (lf 2023623)) (node (lf 13724936101522781798452) (lf 747685508200841224) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12282159239) (lf 1008913529518686238) (lf 12282159239) (lf 12282159239)) (node (lf 139650863194294) (lf 810742494416699420) (lf 139650863194294) (lf 139650863194294)) (node (lf 12986944728738600517712) (lf 138551351017536) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1711436585663037532) (lf 846767998940528654) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1351717) (lf 1144021519816441908) (lf 1351717) (lf 1351717)) (node (lf 128107668906181) (lf 1144050653250650140) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 9372062981116543303732) (lf 1908841) (lf 1908841)) (node (lf 3490073) (lf 103366039699506) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134926082057) (lf 3539291) (lf 11408965674) (lf 40134926082057)) (node (lf 1974465) (lf 1116976278524887064) (lf 1974465) (lf 1974465)) (node (lf 14027448525) (lf 9372062969021915398174) (lf 14027448525) (lf 14027448525)) (node (lf 69826572574799) (lf 9298276037806919712880) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14027071631) (lf 878288798956634136) (lf 14027071631) (lf 14027071631)) (node (lf 35737953558553) (lf 9298023787849274884120) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711950553) (lf 7379508371979579588652) (lf 16711950553) (lf 16711950553)) (node (lf 16443547829) (lf 91268592222216) (lf 16443547829) (lf 16443547829))) (node (node (lf 972865490711134356) (lf 1144021519011135528) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1597507) (lf 16643981340) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 138552290541646) (lf 1990885) (lf 1990885)) (node (lf 14093884496544365527102) (lf 10738630676) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127005875298439) (lf 900827140743299136) (lf 127005875298439) (lf 127005875298439)) (node (lf 15772262603) (lf 6715389548831227346974) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915977) (lf 9371873831031705026614) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309861) (lf 129754989854828) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 747687701855387684) (lf 1597575)) (node (lf 11342766217) (lf 1080973874818842696) (lf 11342766217) (lf 11342766217)) (node (lf 130306155323533) (lf 7527082316872943042590) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742763) (lf 9371864829330008408128) (lf 7315742763) (lf 7315742763))) (node (node (lf 1006739467) (lf 3195245) (lf 104466221613112) (lf 1006739467)) (node (lf 64324987412517) (lf 9150341748868272947224) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443449493) (lf 8855247895680004816936) (lf 16443449493) (lf 16443449493)) (node (lf 1657386792662171752) (lf 14966620196) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1220629) (lf 1335324) (lf 1220629) (lf 1220629)) (node (lf 1414197357364723738) (lf 9298275989428408090648) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 1826971) (lf 9150593961442522431532) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466164312) (lf 936836692819181580) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960982613777399822) (lf 13087801408) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302198343) (lf 918839882200645660) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 9371765743541136310324) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 747687708834709540) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 855787294299766820) (lf 4630814725)) (node (lf 59926403964965) (lf 1080987066810892384) (lf 59926403964965) (lf 59926403964965)) (node (lf 100948774286038799349235726) (lf 7379562407478526738462) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930637) (lf 7600977402648716738632) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887797112474035109892) (lf 3342709) (lf 1071961177536184382) (lf 9887797112474035109892)) (node (lf 134702322458773) (lf 112160387203096) (lf 134702322458773) (lf 134702322458773)) (node (lf 778263) (lf 9371810772940340330536) (lf 778263) (lf 778263)) (node (lf 16443662515) (lf 14966882372) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691192343) (lf 138551552344092) (lf 3691192343) (lf 3691192343)) (node (lf 35738356211743) (lf 11274616860) (lf 35738356211743) (lf 35738356211743)) (node (lf 2072797) (lf 113261912113206) (lf 2072797) (lf 2072797)) (node (lf 8523833451) (lf 1044938477039058956) (lf 8523833451) (lf 8523833451))) (node (node (lf 15100813465) (lf 878301994975412276) (lf 15100813465) (lf 15100813465)) (node (lf 99135754527527676485877828) (lf 1144026463994478620) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 9371864822732938641460) (lf 7047274535) (lf 7047274535)) (node (lf 3244303) (lf 1098969579281874982) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617368583) (lf 3440975) (lf 1044926379994841126) (lf 2617368583)) (node (lf 130304812884133) (lf 1144052856904466556) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843434573) (lf 9150503881753393463326) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127590605) (lf 9371954907919625748556) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671480971) (lf 3506557) (lf 16376103028) (lf 10671480971)) (node (lf 135802505322663) (lf 7379517368183718068248) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 100067101294636) (lf 1777753) (lf 1777753)) (node (lf 136905641320629) (lf 103364831543304) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10330428896601853558792) (lf 1135014319085289502) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139650796011678) (lf 1008900880973791260) (lf 139650796011678) (lf 139650796011678)) (node (lf 1013431976714764496) (lf 136352864600136) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 139104664527037) (lf 12617629710) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 99517413531813) (lf 878307492667850806) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769540) (lf 6715371534432717832222) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642313) (lf 7600923349557583544374) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440925) (lf 11946688562) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79791760605869319544422404) (lf 3440993) (lf 12617859114) (lf 79791760605869319544422404)) (node (lf 3691405331) (lf 86871619387416) (lf 3691405331) (lf 3691405331)) (node (lf 15101206735) (lf 9150359772062875484200) (lf 15101206735) (lf 15101206735)) (node (lf 140203907735783) (lf 14966587475) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14026907785) (lf 878300893584719896) (lf 14026907785) (lf 14026907785)) (node (lf 66524279136281) (lf 9371846792941266337816) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711884953) (lf 9150395803058917769260) (lf 16711884953) (lf 16711884953)) (node (lf 8121147447) (lf 882808890184990728) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 878300894926897196) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 864790088797028380) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 138553498501216) (lf 1990887) (lf 1990887)) (node (lf 140204578889919) (lf 7674584206371291693076) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8486322021408760414342) (lf 927847087293972544) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8634004080183119200394) (lf 8855211861385427648542) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789388489) (lf 9298239977124063477814) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227943) (lf 1062953976402378814) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335443) (lf 3326265) (lf 846770199440212004) (lf 1335443)) (node (lf 15637749925) (lf 1135017070347386952) (lf 15637749925) (lf 15637749925)) (node (lf 130306960629901) (lf 9150395795362336374814) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726091) (lf 9298086860234290741312) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403029131) (lf 3162479) (lf 129754989428792) (lf 10403029131)) (node (lf 64325255864341) (lf 6641602569237720039448) (lf 64325255864341) (lf 64325255864341)) (node (lf 134155184308420) (lf 7084369471799921393704) (lf 134155184308420) (lf 134155184308420)) (node (lf 132507192107217) (lf 122608297689144) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 29139004465157) (lf 100066497314844) (lf 29139004465157) (lf 29139004465157)) (node (lf 139101174472885) (lf 774706000279355420) (lf 139101174472885) (lf 139101174472885)) (node (lf 1126021967398912154) (lf 9372062976718496792620) (lf 1126021967398912154) (lf 1126021967398912154)) (node (lf 13872496542763149099064) (lf 10738565132) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8191075032088930599054) (lf 13826023502) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15503794375) (lf 1116998268757737500) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 8265006135112823734324) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 936838893184614436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 1071960076413943844) (lf 13221568645)) (node (lf 12684992683) (lf 1135030259721961539) (lf 12684992683) (lf 12684992683)) (node (lf 114912858267791) (lf 8855301933377975222302) (lf 114912858267791) (lf 114912858267791)) (node (lf 110016824881924623630630988) (lf 8265069196502723313736) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11610988683) (lf 3424633) (lf 1044942878306795588) (lf 11610988683)) (node (lf 1098977826827436180) (lf 136349643374616) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038938879508502) (lf 9150503887250951602216) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007157) (lf 15839518828) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 878300893987373086) (lf 10268893331) (lf 10268893331)) (node (lf 8523341879) (lf 900812289282998300) (lf 8523341879) (lf 8523341879)) (node (lf 1040479) (lf 138550679928886) (lf 1040479) (lf 1040479)) (node (lf 16980599019) (lf 114358605185036) (lf 16980599019) (lf 16980599019))) (node (node (lf 303139) (lf 900818886352986164) (lf 303139) (lf 303139)) (node (lf 99135754527527676485861384) (lf 1080987063388209180) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 8855446060660679245876) (lf 16577798375) (lf 16577798375)) (node (lf 3195157) (lf 103365502828586) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208302727) (lf 3244369) (lf 12617826342) (lf 11208302727)) (node (lf 1417385) (lf 10200776728) (lf 1417385) (lf 1417385)) (node (lf 53331750395977) (lf 8855446048566051340318) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167084) (lf 9372081008709192351820) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13892837519) (lf 3408255) (lf 129755526299716) (lf 13892837519)) (node (lf 1107986125593821334) (lf 9297978751853001097240) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901705) (lf 113261241024556) (lf 8120901705) (lf 8120901705)) (node (lf 16980582645) (lf 1098966279136378888) (lf 16980582645) (lf 16980582645))) (node (node (lf 10330573028832560971784) (lf 819747502097350696) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 21475369022) (lf 12080021532) (lf 21475369022) (lf 21475369022)) (node (lf 1013431976446263456) (lf 123158993305676) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1139548161054703804) (lf 765699907515662356) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8412490009117514285188) (lf 1008913531129298998) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262142083443769480) (lf 7600815249972386922526) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205487820872) (lf 9298023804341949300790) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359007) (lf 127554087092280) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13490004103) (lf 3539297) (lf 130853293113386) (lf 13490004103)) (node (lf 133602945179827) (lf 7379409281792660979736) (lf 133602945179827) (lf 133602945179827)) (node (lf 132506252353741) (lf 109962437656616) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773452495) (lf 1004407179904008204) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1319049) (lf 900827138058944536) (lf 1319049) (lf 1319049)) (node (lf 31339638497305) (lf 9298077831044803428376) (lf 31339638497305) (lf 31339638497305)) (node (lf 1007699) (lf 8264961094718503436332) (lf 1007699) (lf 1007699)) (node (lf 16712130803) (lf 8560226073697495678984) (lf 16712130803) (lf 16712130803))) (node (node (lf 10671579283) (lf 1008900885470511148) (lf 10671579283) (lf 10671579283)) (node (lf 42336097181701) (lf 1008905279020367900) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925315) (lf 139654083887216) (lf 1925315) (lf 1925315)) (node (lf 1148555360443547838) (lf 7674647256766074994708) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 22542605918217) (lf 1080969474624847936) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162629) (lf 100066161770526) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803273) (lf 7527172407557188288576) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195179) (lf 13154648132) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p36991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d48ec8194a4a7443c0ad5251826a4832927c5330ec147ee2fa91fa8f3316f42d08798a49b199c34c524b895e1542924d08d20860a3c852524784ea4232922c6d70dca1622921c7330e95490613a9088a47f19cc33b8588a47b13dc0b752038a7e480a91dc8dd10e548e62a48345246f05340d052038aa221cc46e87df11b6480a8fcc4f723f1485e29f9216a40b14b4902521f8a86487a91ac18101ae067a40dc837103548ce1ae923190f648be43e8832a45b13cc2ff8728a45721cc914c8dd11b5489e29c86510ec5489629f86fd06721db2911c53f0dfa0d0c3b6520586764812905d20b0fb5488626e8550a43f13a4297855aa43b1db490dc8db11ba4866415835ca42f14948ee9209119e12b446888750aa148560be87330a8204f413a833d062a208c46887e10329484e37e8339241148062a19200a423216c3a5520f91a2233a906c541066605f40ca520b90fa235c3a552098a7e1cbc8ee876d240f233c46888dea40b14fc39791dd119e23443f088df2407065425e876ca40313bc8f651ff8b7a1df28fec74b0aa2216e42d88cea3f71c042a385eb0b121d0c339877ca3f305140b751f78dc6447c2c451f58da61b742c451f390fa1f928f8d119031147be46887d4a3db14cc2ad51eb90f621f446251e9866e43f48f3c35d23cb1f7c8f1c8dd105547860a2870d05b9477e19b82f11fb54776397874aa3b705e487e91d98312475e3ef91d591ba1f4a332c5430cc9474e38091d18dce473e2748724a39b06040d041d3806e074a8e5c535070e12828e4c30909c605723f9c0750fe623243cf45c98b96172426a51c78c4e1a0a8e2c70d0efd470e2c0857500be07d28e0c041019146fe462887d0f9d46f626883d8a377168430451b98b461822123c5a10cc108be31080a1048e08ba8dbc5c70d0533b6054851e99d713cc26a4c7599da33ac1768c748857171c313842b03f146d6310822aa3670ccc5f551a9839a46a28d8c5af0de146be30c91a6a35b170c10c9170a35716f434151a982220abc8a251a7813a089a8d2c52f0945468e38291a189e61814393519f814e08b28cec5370ec11fde1b887f6908321c4420519ba2da1fa2208c411083e147a8ccc111008204c28cbc6170c8946562df8588a327090411751918742008a8c7c09901790e0e1b88382a31b0ccc1988c10a317025c05a518989ce135245bc5a30c151e6634e860a8e571e6445b47238e46131439551878c36197a3d5c8cb0f55461629c8760a30720043c6913e8f0f1e1c002478b8f1600128c0c6290a3d45fe45c8898916322c4465888ea2fb0dc42cd8384a2f7071c02382b103c5106627384a2881b1064206851ea2f31ef4403c8c9100d1f460ae879d8f3a1f4245ac519084d1e563ca88b48ecf202445c88008ebf1d7c2878766a2ef01a426a51758b7a182a8b9c5bd0c1122ce41f8791914622ca3c4c10b0d62071441c883f0f121e4440387c3116609ec36682f7024109560e3804304aa076a8a6c617038645328b8c06303e9453604c84052299450e0e39142a2df15a43fa88cb1105453632188950f12453244ec799113945b646487f2a2d7071c02585b303c11fde20283848f1b1e343fb406586ee019422285c5075145a632e861f8c3a187c28f51678b12008c0f7858900461c3c0a782e0a2cb071c2d886b703c6002c14351638d6e1bc28b0c7f50fff232c3ff51578422071c8b081df0ad615b48ab5161800e00240fa85750459457e310822c90171e44405481d900e232440e515d8ffa1ea28adc375009616cc1c9515989d212923e2c1210f2b1e543e247fd91921ff28abc1f508570044116442588561434212515587e2109a8a9c645017a226c3d7c8710f5d45463d6914f917220f28a6c7fd044d452e0e3804b0b66077a8a4c8990fdb22e43f651478c5602ac11751458d6e0a228a1c5b10d6e0a2400581e2910b1e344428568a283189c11646658a5e13942ac46638cc615b433247558eaa094432f513f8386015c0f3513d91ba1f7a89dc5ab0eb944e618382f106122a3a89bc2f506162b5289ac0530b6e079a63bcc770bb6342a899ce0715e60bec6d45131917e230441746118c222f6c62685d9189544be461912d9156211a5f1c54309da121c2ac46118c222f942eb8be28c23176c2ee8c668c1f18442b5860ea257150c27284d4a253150c277855aa227151488943cf879e0f0c26a51278c4e1a1273fce7f09a94496314822ca247447c3405121a202069c1f0c18100450f6e1f084c307b5447e31286230a3d447627a81708bd313d40b945e78bd215842f3511b830202b288cc7d510b7234443a479b8f36216a88bc12d02e112de25e84b70ed944562a2839d07da11a42245113873a113223dc54308f614c42ab51118d760a22344c62704611a1e34485750d0d443e3ef88dd0f8d44363868352a21713dc0b951098eda441e3f2887d11c94416387858882eb05ec18a416b82ea131c0b551038b6a18643385101828e05fc0d350ff8b46181a32bc2fd06b9192e32586570b1143f62a0817921e9193632686590b1143ee172833121f309d416542a384ea0a8a4e5c9cd1396162287bc4e305ee1c6a87ac337014543ce348868f219543c687990f11bba0ba46d150f395da2b741728acea1e30bec1778d92814704f40ca409f813e028c28f50ef82220a1a876c1bf03a5) (ReplayFast.packedGroup 6 0x33948d9c53b060e4ae443d887d106646cc1ae539ba65a338466c8d0327361cec8e28c73272633929cec141035202340b653938a764ae443d887d10664e4c1988cd6a73731cc9cd92c78a664b1a9cdd39f060e4e6c9ce83070a76136c95c887b10fa20cc359835d06662fea9cfcd171a3e1ce419a86b3095a487417c931119ed4e6e183939b273b4b8c68c539b8a764ae443a88d10faa149c0a081a9011a05b49cbc11724b1340e9cb85471a0606dc8f64d0398e633646818ce0a7331b6c375923ea72f31cc66c8d03272e342c686830725c714fc971539798e633649ca93698a8614cc9b452e38e724b8a9cacd171a32177426f83070dea1ce419a93458e3a22ec46dc8dd0a7e236c3b64d138a8647b2681d3450fbf1cec66d80a38a7613649ca86f301460c1c95c85dd2721028e0bd93950e1a14ec6818331272e2fe405187df11ba21cc9bd8d12a72f4e4c419887d10f64dc468953958a8e1dfc3be832f0cf6344c43d887d10664e4a689c4d90a4e14ec95c854f08b2344a9c9cce5060e0d729a2d3451a16343426d86b2a68b13643b3cce90d6705ec293853b0e720cd42a8887310ea21ec46e88d110fa208446d87d510660c5418b92250eda1dbc92c818b268a071408586b30c320264113876704f5202645c8808a72347ac38e538f8e0a4e363708724a7171ce429f833f0dfa1db29c4c5270e724e1e0bd83412407480c9c2c4af270712b488453818e0a1ca29bfc739067e4aba9bec6e10e454ace2a181b125654dee2a3867b0efa1e04386834ca6f3136c39c8341240549b62a4839d08ea49b29bbc2f526eb1bdc38e537389d64c428e2c549069647129b8c5490cf6037c3be84cf25454dbe0628022a6db127c934838b0cc14dae2a193698916155a9b3c307060a2aaa9b2c54106c220ac41788dd11821f7c45f819526c712f438e536186c606249afd1ef105934262ec85dd1a114d761cb83bca6b706dc5f15359822e4d5e2749292a6ab0bb41b0535389ee1c929a8c1c705754d3e39485c109a94d363808724a66f0aec99b82bca6970a640c453498d7e4b2a3c9c00510e21e4a9a3c52702f24a3e2a0928ea6231bb4988534585f20d728a0c1cb22814d0e09a815aa59714dc9655341a2960f6a99fc3071fc94cf608b8188a67715041a180a2a673083c7745337808e077a99ac4d102d94c8638e866f2642230a999c60f201d4cc62a184f1036e156a997c30505f22a7a429c8dd10a54cb6299915f8a8606b4278855a82bf072c8af415782be12bc0ab532b8a0e13e40c45329822e4a4a993c15b264b4a1441753238a764ae49188656a6431a64454c8ab11514c7e26384d30e494c7629c86510eb94c6e38185eb0e414c6609b9286a62f14e43ae53158716127a989c5470e021dfa20cc5370dda1062949c6df25254c4629b92ac824705042a481a9033e05cc0b780d702454c3e29c87628247048c96d530da5724c2e43d887d10660d8a239c47322254c2639986f525fd49fe2a0927e919f1c6c16dc2db119d4796199813506ba479490653078cae4bbc982d20f10594c0e296811d25364c0692a815aa5ff0d04884c53f22114bce27192f2a43b14fc90e4127825e049c01152fd8d8e47f297dc17b25354be626884cf05b94bde29b8764a5eb1b642c452b58a76149439792b4a5e7056c8df871a85b7234445e42d985b2134c16d52f18fb621f446b52ef8e664bb6363874aa5d74a8438b5109a2120652974c70d257d4b9e0a292e589d605ba95fc547257d4b8e37a83352439478e8f1835ea5c313ac93552378a22142c91b52df811a17a296ec54325654b6e042807d00454b6637a9208a3fb14ec26d852523f94b5e16592d5862a205640a92d391a2208a409c8dd10254b461cb886191ba218425f52cf8e0e1c2c2c45265866e479e8f39264a59b141c91152cb89d6128a964c6bf0e354b1e2a1848509da155a962c5d71fbd20d641b8834a587238c42cc8ab10b14b063288483084d4afe39d877ea33b1bb48ce52bd8d7e0af2940c54106864a0295dc6ed252543e637b82eb21f14ae626d85270aa14ade29d86f70e720cfc95ac76d24561542959c48b0ab94ac6198835ca55f09d40ba52ad825a128a955c4df2553175c38e454d89b211942a652a78b86182a952c09f00454a8e23c844ca54312e41de529f8e0a1c9294ec5f52532162294dc11d03114a66323873f0eb94a5e2d381dca3ab06248ea88daa52b15241a2929500b6069294ac549068a48e48e6817f00454a06397928101454a4e29b84a2a523149c910524b905620cc46e887d0fbe21ec9258194a51f488409a887f032a1f9e41b87e6a51b3f647f8829d1f394a2e29884810ab14a2628e8760902f230440b52878a4e1374910815b10ee4a1646087caa5071c0c37f8588a503441c911527fa3ce065293ec8d1119e1d3293dc72f243549e6415883311ba21f43ef887b032a13ec2a8521b8672486c91251e3a3c6236a92dc53f0a4e496a93bc5470692068428e877ea47748ec3ef527588821a12939c7430e821622938c04102620064064526f8e821af2917c53b08be153a3f2c7e5245e0d7a936c0df089149ae29a84a2a4d30e1c24f526788de0fb42115265827a4832931c0af0315498643e887aa4bf186c34e8246a4bb0444141525b89ba48cc2a8525982f6062292bc18924ab47bc3e451d982f2)) (q (ReplayFast.packedGroup 6 0x1dbe29f876e8ed714fc3b547738a7e1dca21dc53d087510d629e8434887314f421c41d5837e0752413c837104d219643e88648f2f21f43cb47db90fa1f6a424c87d10911f0645c87c08f4722e43d14869919621a23c5c8cb0f1520ee465883a8f7f232c3df47eb91961faa441c8cb112d16ee45585ba90a322ac42844bf918212fa440c8c1117d2046460881090972344425484f91a2213a407c8d1101d218e46e886290432374410482990522292438c8291125210e41488428f7321c43dc47a590e21e923e1c8a30f8521b6464886c8f0f23243c3486f9192227a3d9c8c90f6516ee44585ba8ad3221c2b4486d910215a2435c8890ad121a644185688a1321bc284486790d61422432c86d0a11218e4338508909721a428444bf90c612fa3cbc865097d0fae42583ea800b1e5c002478f8f1e00129e8c6f525ff1ce40be92fe83d307040f4454d8a7615329e7c13d032b15040ca53cd89ba153e29d854ea4d3139c29a9268a79705040d047718a7e1dc287bc6f721ed43d62a090f4a62b14dc98a51ff8a8e47fa945c54325154e0627b9380a73b13d49ce51cd8a92473292ec1cd24b947b62a391eca2fb00d48be51af838646ba8cfc1cb233d45c60e49170a28b07348a25143855a450a8b2c2ad22c944960e59124a2230734888468983961a220f1c1c703c507860e381e083bb071c0ee41df838e077a0edc1c703b507de0e481f683f307240fc4229839608a22aec5430ab9156e2a1855a8ab3150c2ac45578a86155a0fac1c903e907ce0e481f283e307240f843f786f20fda1c9c375072511262a284488abf150c2af43a986ee0ea2118c1cb046108ae0e5822a845b072c116444b8a8a112a223c545088d11362a2844c889f151422747858a8e1e123bec5470ef91e062a3878085130734144428b839a0a2a143c1cd050d0a0e0e68282850b073414250ef839a43ba9e4c145221506962a481a4833f15240cf41a18a9206820d1c54903451dfe2a3877e8f07151c3c153138e764c4a9e3c34725d149be383926e845f072c11751ad839246b28a3c1cb228d455e11e915688f713b423d51018a9244029e2c13f02d94a76392872326361bfc94e52458e861d0433b91fb248a1c8a0d3c549034d4f0e81a90ad040241629e0c39f09a94efe231863721c54ef61ce847507bd4eee1f684268fa31f4443f53b989e64ede2ff8720a76b48d401153b3826e0b3a98ac6e9262947fe38591fea7631ba436c923ea75f1cec8e247cd8bba1f32323c647259d4eb62a2839d09a94eae14f82a120594e6e0b78173024a4b6a91ac54924694e4e0a682dca633173c1eb517f8a760bcc98c483da2fe20f2948c52d24b148860bc928090f7169c3054847828a05c236bc7010e4a1ca436b91fa8f9714ec910887b10ee21f446088c50f964e6a3e7c53b25211f3603784e306164e4c25e84b902ba1f343e788ab10fa211c46283bb0e3e4ea61bd86bf093d4e9e31b90d2a74b035c06d8022a737138c185806f0bba4e6a9d1c3db07b2168c2e086088aa314ec2a853a1891202340b684d107bd4e5639991fca61304d4984539389c60c2c2ee93690e3a12ec46188c5115621f442387cf0776055c1bd811709414da6271830b00de17740ae91bf0e394d9e37a872f0a5a1b1c467874aa65322f438b5311825a4b9a3efc7010fbd4c362a0813503294a5e22c935ca527119434c525b860e0d6a92ac1c7252d028e05182709a3314cc9984c758bb24d924bac6bf02b6211608b84a29047045c0b747678e7e1cf42c4435b8a764c32051c0a309d20d6a359c8c110890d6e66c80a306b631cc359873b0e02151c3be82f90e4a1b8436986dd12ea25dc91f46b381460d6c380938d064a42921adc0a319b231cc359835b2742496c3b38ce886b71acc96380a30bfe3364639937d270231d492a8d1919e633fc19a937f10462344416835a98eb31cc17c8c74a4ab17fc29393810ece341499491db17f605040d4808d2215340e17c90a48d67028c66c8c730d66496c681925519b2028c639936925251f5646881170faa4962949c33524b6341c553806f2526045c0ab92bb8f962304417835ca4b70bb4182932f271e2a82681c5270ece3434556806f2526045c6814767866a1d9a92ad3691a311ace6398cd901461acc9b48ce08d67495417682f924b61acc682938f19f1496e26c931119dd495692a876719d1495619a83311a0a345e38287df8dbe1c923b3c7390d6612b490e40a399b231cc05187670fbe345c9d051b3a6be0d6a3efcc7319b2028c3b387df09ca33823b3c4e70ecd342e43f92590fbb20dc3ee47678ece496c27293949a07055c92a92588ecf135c27887672729028e66c8c731a06028c9d08d0b1a2f339439d91b3238a4e4a685d2c726ce342c68c92e31a2d342e9b38d0b1556347c26e86b29a17149c29d92b925c621d455688d10faa496497d8117257633e2051cc7319b2340c9b393a3274a028c9b48d0717ea2a9c270806f026a0574887920c81471cec8d980a31a154e9692d936927294e8e6398cd927461cec8e293a5273e33829d2c0a32726342a9d1cc7319b2340c92d9395273f14cc9595395a72a341a92dd367273e2aac68f833524b54e7e29d84db25721acc43d8877155a343443e88c100de177446287cb27374d8c0ae4d0399b231cc681939b273e4e869638ce0a73f) (q (ReplayFast.packedGroup 6 0x1352a87c5a32a1d556686b9557a11a0a5c82155558dfa5496a92854eaaa716b412c81e2aaa315242a38356aa9f04dc0ad554da4c2153aaa5c71b2a9347ac2a755478dea1bdc6fa554589c62204942871d097a056aaa1c0090459550627d84f92211206e40d88e6aa7f04dc979553d867e43e2a9dc3b31ffd233e46792eeaa7304dc40ac275067e1bf49bf8815059554de0bd852d0315526e293949aaa6b0cdc09e912106b95476293951d113d54ce0a285e8aa63130c2ab552f85d24c0aa96c11d226954ae3fe8226a9fb0474a7e55298cf64fd2a93c7052459549646d8872aa471f6c41255218a721944210550582f65412a8fc4f30bfe0f5a922c7010efe49143c1551d90ea47bca4d551ba7ce546690787e0aa2f235c3ed88b8aa2b13bc94f46d38a6613bc36955138d7e4d32a88c11d060644d2002c8430009221644283eaaa1f16843af550d8b421c8aa85c8752a1347bc9485507a3e21f3aa82d1ef0311540e9489501a2321f3aa7fd463227a21cc3e754fd85d2056aa7dc6bf110243daa7cd42d10e511b6236844aa9d30de428f51078cf6111a36ed1070ee11b4e39d870126261df41b3934d0e521d8c36e86d30b7a53a2a7bc17d261953d62de9272a9e71dfc3c1934d0e521d0c3a085bd0b461622966c8e1259953c60be834129df1ce490154ed8086078aa75c6f50e3517f62f985fd0b1153a630d8588a9cf1d0c34254e58c0a1ca2a71c34724e61dfaa2cc17d28b1538631b8b54a9bf077c00381f4a9bb210c3f8467f8cfe19f42c454db8946127c3ae812b29b316ac1c954d7830203840cf54d58bae137c37a853f07ca0e5c337843510ae2164a6588e309fe1daa99dc1792675534e0bc8194a9a30ea426a53f3827a4fcaa67c8cd0e8d53363998862a9971acc25f83bd026652aaa64c7971189531e25f88e0a98b433ca61c5a321fe53062bb86f0a97f0c5441388d8a97b0fc421448c78fce231aa5dd49b297344642a854b7918a52d693085508d6b1ad437854b38ca2193c1c954b185d61c6aa57c8810e3552b626783dea95701b40b954a9828a05caa53c39d088d529691a9192a947192ca50c7670eb9527e43a93fba3de483c9fd53df8a6a49ac25086bf06f64f7a204c5030811527644086b327bd526e0bc8188a933235ca4bd2610aa5525633d877c8c8f193c323549387ca218aa48c4d302dd523e28d8426a91b18049be548b872e4f5aa44c4f7290f180439454858c021c8aa41c5dd26ed185630a8862a90322342f0547fa476153aa3ec08b02d551ee39d94798e021df2a3bc08b02e551d626184d102e151ce37e93fca8e317ec2c4546f8266064aa36c4f702e151ae2698172a8d3216443c5467828205caa32c45527ad518e19e817d279d5186197877ea8bf186c330545d86960682a2dd3b10d5d51661a0930ca8af01141c954558a7e04dc37e879711ca1daaa29c43525861daa3cec79d11b1514626981a087731acc1dc544f829a1c341a582dc8977138435f84a706f60efc25d83b8a89b1464214544b815e10a2a24c70d06961e12a23d2c90945511642887d8a88718142fd8392a7e705f49f954418e5e50de37a9436a87f004c098543d8ece147aa1dc30302b650e625e871aa86f19bc3b554358c960fbc21046bd8e1209fc35e5433886a50c6281876aa85f141c3b6542da27a48a4966d2cd267547de27291f6a857138c1819366a8531cbca13c6f50ed5509600c8130822b052408a5423814e450225dc4bb0e2a0572a10c739283f1bd43b648458d7e21129bac2f726e950761ce8448a8370fc42115419826e0bdc0ae54178dea4ad2a0ac5a90cbd504e1f7851ea82313bc2af51b5829e46d2a07c4ef0aad503609a81790325502e293855102f25026439913d032550160479404a80f48ac2a8540589e618149de479b8f3622b2a01c10f033d50060a38022a7ff1bd49fec72f0ed94fee995874aa7f31bb4253411584fa04529fbc5af07254fd61f68446a7e71ce419e9108a7e30f9421b53ef894e456c160486b8e761e023c9c79310d54fb6386877ea7d70eb443053e98b4a0e4a9f3c52d24854f8697c83d8a7bf4f8438b53dd91024f749ef837b0d7e129a9f2c04b0b66078a9f1d1eb0aa94f8625c83b6a7bf175c38f53dd8d6622042eb83b709721c729edc73b0ef94f669d8877ca7af0f9421a53d5a3de22e29e9c52727994e864298434a737127c251812f07254dee0248392a6f30fb422452b9870e4ae2984c66f08694ae630283daa56f1c1439352a3822e49aa94dc03b007e128294ac06109a94a1e1c7849ea4f31afc925c117094947de2978556a3b3011c25251b58292008a8d3c6d523ed464e275939a8daf13dc36b514da6e24dea89bc14d252944d629d9286a24314ec93c51178a82476246ec53b24951e26149878891a3152489048cb89ea4e82464c17d261123060be9378917f136c95b48b98a5a4a6a455c23922990a8e17282a2914b151495141d38b3e074a451c52d23b9227e29d92b8912f07248da4893839646d2445c1cb232522260e091a68fef165c3fb442b839610aa3aac61d0ea9221e183913690fb081c89a483789d6445a0cbc541032d155629d855484f7071413d41e78382079a0f2c1c103c9089e0e1822687030dc41c0438586e20e1221bc53d086d154e29d85528edb14fc3b641938a82064a0ccc5410331) (ReplayFast.packedGroup 6 0x3caab13c5e32c4b21c43fd56238b8e45c2b10c4f10ab5587e27b8728a0830a6c8204d019a020bd468d515180660e048a880b6aa7300ac876528b80d2018c22452758c42090c8cf51498b32420c8a486428d3f186c2e3869f24e9420e01890ec879b0f348ad502f80ea210c3d3502785d254e27c3c11d05fe44d27bfc4f1036e4a2a7bbc39708b210da728c4f1037205ba143c6b7050d39067bb8f87205e0a548414e3b9c8238ec22c8e509eef3ddc7bf829b204d3dde14782911eed38de2318e369c73115c22d8e389c6f11742328e369c83115422f8e40ac3b186c32e40939ede3e9c14d8fe480bb01740b18092ac3713a429b86df093d50f629c943c9e5713dc096926b1e561292b0cc4d908b2153a052c10f014a008aae9c4d92ba5585e26c8554ac2b018caea4d37a71634dab09c14d068a06bc0d2549d89be175ca4e561188ba19bcae4876b095a12e42a794690869572647188e510b2498421a84ab0a9d54962758085025605b295fc52720af48cc2a8501b89b21194a924f2b8e0a0514793c72702e200fe01f85a507a20e4a65cc5d90bae32e2779c24500860322776c9310bae249a4afc2e91be1006e95f87072b92006c793802112be4f1c145908c9dcf3bb4818901b04063b9a776cef303fa08247764ef39de607fc82b4411915221e200dc26312e209bc0e595c9039a16040e3801f003615cc4af92bf0e16134c39d87810a8e3cacb0887630cc203e42085611801a006c29c80c8ac1f16ac2d7875eac1b2e9c2ec8b3ea0d32d142eb8b3e992f325c2eb8c929a133b6c7d981ff1f4131de6398d0918ee346a049c03b01253c9e793873b257e131489d502588921a12795d02520d208d479555ffabfe410ab05d039046a3cd2afbc2c120eb04441454f39820a3fca793d5c9257e1cec3c092cf0c3614dc3b14f219e7240f479382371e4140f611c95f69e733ce481e823520e9582679a90710472431283cc0e701fa11224afc95f0e761e04b0495c9210a581a839c69d2375414e51d85d71429407e2d681de92bf572439d85370ec6090c9e392bf0e0e1c2cae4873b0a6e1d8c12e960b2626194c8dd824d2c1a414c3b1907320f20b2480f820112be2584326560dab920c4485d560b839207dc00b864c946728ccb058a1708c62842b05c46508be28a2519ca39142a116c5195609ab9242eab03c31120ed41ce859831120e558160d581a0ac070bd4814560184864212affcf3b046a41daafec5d7219d57ee0dc8d12abf316c40ee55f78476407aafac04303b557ce13a9086abe30cf45fe55c986d6572289dc5370dd244ec24f530189b60c0c09a9300ab935724190873b0f0242147fd95ef86223f2aaf6c3031fc957ae1478fa6aa9341bc1479020a723552438e50858c4e08aa040c0890102008a814c4db0bb2408e9c885509f03540497d4f7d843a076a7b8cf7d1f0240a414f8f709f030a7414d8f809efb42147be82a1204557269e3831f2b923f5a208c61b0822060c0d280df0d09063e2d681dc830b061427d818eabd3136c2a855e78a6e193c374875cabc313440a3814b2bc21122af2c5230a9d578e1a483e0a45f148c91755e181c2008aaefc6bf24d1577602384a6abb7011c02584a0abb315e42bf8684abaf15cc006858502621bc425155d583f21c2c2e38784aad70e1cab55541827a1bdc26d83432a8253e6a7c85508c8f1d8c3238760aa7f0cbc9a3497591024a144ba53e389b611949f192a8a397139c93491cb0d7e045ca9f42cd8382071416655d38a4a153aae8c4e302b543de272852f0ab525d6271897521ed50ce33783972865573e2818434ab9b48a43b5553f8dee54faae5c5a90de1511e24f94470945572614286bb0d721dfaae3c4a3093e0444a23c0490261494e37b84e328c605f43f192531102045ca2346dd86861b7499d55c58912180c1ef43a5a202570c0d388d10a360e9422455c389a2052c22483f300451136226844b09a2146c0d355c189ce472aadfd4dd03a956f628881a0a74b010402284a087c356a41f046478e76191c9ec43e1a74a56a40d281a302960f82aa9c0432aa556ee26e8550ab731174a9255b78a321082adac4c709a20f72ad9c47d07b556c687b91eb0f9d03761d280dd089156be04783d8ab5b305c22a8c18aad7023cab5553d827a206e9c5881b2a7956ae37e92b4ab5305fc0a381a0ab4f21dc2a855a5a9ba0e02ad1c17d0e664b52ad0c71b05b61d3aacfc0190459567609a952cab3714e4accc65b0ec5565e2f180752b2b1e94448559390ea1f3aac8c1372a594c0608e85272601563e0bf851ea6034c0497d558d826e44d2ac5c3e50871206687c881928c550060a59400a61311841f28397261155f6298957cab134dfc96988df27154b5613a833d25aa43e2968c13d25a15146a28855b098a131c93b54c9a9921c72a28c5110a1e0d24a28958786921dfaac2c4c50efd560e27684870abd560623b8684aaff05e4986557d89021572abdc6372af31ccc3a650f9827a43e2abbc57d0cc120668f98818aaeb1b1c9ca50f9867a43e2ab9c525119d55c643288d6a4a704f492993ceaadf1fb43d6556d8c7a1d32ab5c60309120f6a467c6c7119d55a629288beaacf04340a85565808e558e2d881e2aac30cfc1a08bfeaabf04d4929930caabb13e42a843d3a456153a1e3c3d3078e1352aadc5c10b7e)))) (q (q (ReplayFast.packedGroup 6 0x53362a094ccae6f1154af257358b5a078ab99c5b103c15cc61a08d78a59b1f8c966572f8dea5c62b96c545073a4622b95c6f526d15ca642d9242ae4f074482157258e6655b2b91c34128415c8626d855110ee2204942943aae3f037c0d154b18dee52c29f7c5b10de14db625184e727dd3646273936c95b72b6c17b83031b212b6e56682eb15b55c7694d816cae370b6c38c5719826a4bfa976c35d24fe20b4283920f25d955ee294957b260a0d7a90cc33b24325c4689e92292e21102627c8408ae2f0a24171521986124862b8ac6f506760d8493f882b0a0e236ab89c6370e915c4619d941f0a0e4c32887c333026a53dc88791c8ae1f44f491481970a0e507ab80c3e5072e5c02b86c6f70dea3782b06c37709a941a6b0685dd20d15c2e291854ca78b13ac09293c4ade746ec2d09674ad9f42a485784051e6152462629490ab17063c0ee85b10eb94e860e681c905bd26260a2898902e54cd6261933480d70e8403543dd811a5b3c1ee532186665bca453c8df25a60c52405c921123e008a2b4c66f0ad21a6425593a1114d18d6ac5879b0d3115a637a932080f704b4a3e4079901615a2000c079000201ea1bec4610c6a0df420347198e3212b438f54cd82fa5332b84c14528ed5c1e4a1894700455c164aa895700455c0e23a941cae031bd439c866f28a55bfe31b863d17ed5bf619a833117255bee25196950d7e0dec38f912f076d5be629f922910c213fca0f56f788ee156426184c708925bd628d819eade70cc419a8c34ac970724b25514984764522b78c52729f1580e37b9602addf14a4abd52d582fa4b52a7ec13729f94aa626c92a8a11718848455655acaa321a71dce371c7538e622e8e38a0830a7c820537589c64dd2a0cc4e328310fae1b983eaa40b05e490256d58a8e5b52b76c31f2da15bae3979224a0e716f4839560582825812779c0a11de53df601e8f7c814f029c114545d89de4d320e9c14d28b906fe0df81d2912f090c44b56e98486224a3fbc0330fed5a562729694abf713c4afd545183665142ab2c2b72ac9503e299940ea62b139c98a56e78e720cd4a0f443fa25647dc21f80650b8a12143424e51828a3942b72c2f123d11b4e3699200adc719bcae7876ead6f0c5441292d323e6237cb5b56e18fca065ab6fc54d08ca21e4454869aadbb06e487b47078e161c1c939923f0f015b6e89e85410e6648340be84b510c55b6603083c507515b5e0d4814102e648d496d4f7787ca3ddab6ac37709ee1c0426a56118e725842b69c3311325262e1ba83770af215c4273898aada31b843af4989898a0b7a4c1c983131228bc31d8a4aad9f15e42b8860d2d761822b66c08b0c155536aa688d69453037c2274983945218dc31e8982945328a431c897aad971394297849ead930dd41bb85790ae213b4243898b87ae0f64047860892fb25f44c5866f13055b1e380961ead8b11f4b554f8986ea160c2b884eb0942127c09686f09ef33dc47c4828f1ef15b0e341844ead8308740ef56bf8a3a1d8ab5ec9050bae23fa829d05314715aee24496aa87bb0dd41bb84f507b9582eada85e8a0e3582c83856b9abb251e2b5bc17d2d6b0d04b59c76d097a0652b58c00f003a0324b57c4832a415ab62a383772d3b1c34b4e4a2588a2547ca908a13944a115422f8a12944b289422c8a10aa430dd41bc9520ad570dd41bb808d09ea0f62b54c4792d495a9e1ba83790a72194421456a586f20ddc883551f86ea0ddca8f56a3843e59f2b50c4e909415a7e27b83770e0a5a760a284d4ad37050491e5699a7a6446497d50a1829a0b82845c2430cc141b627b934ca07f422c850828f207d3cbe11b823b20da3cbc445c0a111155a5e18495d087e7075c15d40d981b20fcc224461dac3a197430e877cad2b14bc2505567aace04340038130a8e317c4a3856938b7a188c2c4474f89de1c04a7947498e9213e43a7569189e247b2929c33d05ee494ab47c7cf24564e2ab46c5532476065ab45c4f90a0e4a3ab44c9af13621622a6fc5c30422169ca6f5687843e077ab42c26d18f95a06114822b00125a0243ec1c110f95a0e07c8e8eac5b0d642a3854906a658b475a501f8086407ab40c56d03bd59fe0508228acfb169c759c04303bd39fe74984c9099613342608eb31cfd59ee2e181f2acf300441164ea58f822002748c5a7044239ee01e81de9cf339e47488e7b041a3a92b3bc7a50fdd59d62ba8660ace71ecc0694eb384763acab38c5470a92283c1a08948acdf0cf462248ab8b2e22aab36c617044d59ae606938916e135be3378d6eacd3171c0f956678cde2da2b32c06303e15926b169648acc7184c32156618676597e1a18d30ac5b151c2a48333066a303a881c5470a9258b4607833d1a813a5621891029cfb2c84a788b729cf339e410782091d2939e673e820b1cf1592e2e1964aacbb017c0fa565b80be07c2b2cc05f2caf170c0fa56558a8a151c64696538cde320a9f9c6fd27e559468cd9632ac9f55bc05a564d8a4e1364a7c564b83ea005c2c456498a8e1524b23cc0106823542b22c3330e721494901564386a60b729c3c52d0e664e1ab20c0532c5d58fe10b805f2c7b171c0fa563b813a089ab1cc05303d158de30c8226ac6b16d42f1563380ae58bab18cc8d06822f4ab17c5b903cd58b62a49560ac5705e42938186ac53148ca784f2b8dce) (ReplayFast.packedGroup 6 0x2cf4b018b869197149426d88cb25de2dda465c07b262204b459e8b8726ee520c2e788cb1729016687b8058a6f316ac32f437f86fe1e4a1f1c3e310c5102697897f7288a1022978c52d25e1180e26784c50c065dea02cd7e100b23522978c63d2fee4bc43a65263afc22e6a02cc059306d2756237937893a3607c6a14059afc2609c0bc85270f9e21d48f7983324c604d4439913d0326483c27185412d0a3a3478f8097300e3f9417b89d113aa376c9ca92910e661afc38986c50d82046408d874d24d221843188dd300b20e643c95807afc2609cc19968502f2149c3e7887523de498c9a38fe5300e4e246a858078f9e21d443b92850d6647bc197870d0efe143c28c8d4b272a4a44c07811702aa350c23284baad0b1f3c09a8877250a138c241980700da05741859684b00f05e409a87cf10e644f40c980cb10ea47bc2938153305a041c13680af300e605ac1bd7e11a9d60d617b8d30b0675f846a298272f9f136cbe98e8d2f9d60c624483deb05f5f84559582d8912498c083582b86f660a635f84a4af9f21d48f781790a821cccbe79536b04f5f845b158258dea369ac11c0b33043097c66c581f8e22183c807981d8bae1774658581b8dee34c2bc7c0cb020e1aac133978f19b1606619e928eb02f2e545719815aa0254dac09c2eb06023282c08c5750cbd5f7618097dcaf3718e4bcd854cb01f11f41c38422b01b235cc05d2610a994a3e292928eb01304d49e88e16b00f1494c02c7cb18f90b6e16d9242a907137ca4158038bae299a03cc07904f560061aa8fdaa2df45bcb1757ff826a04f456f57fd80560752bfdd55d283d5f86bfd97e11fca0bc469f57fbaf464c447f283092fc22b02bfcc86d115d5fde29580b303155fd61398314afe70ccc95f57f190e644f492857ed82fa5adabf5c48308495beeb7d835cafc343dcbf697e12fe25b9469c57e1afc25faabf8d7ed2fe11f1608587c4afe343dc5b557eb8e8e5faabf7c6ef071e129abf5d7eb2fdb136cbe997e390fe20d4bf157eba1ee2aeabf4c3ed08de109abf3c1172a895e6ebcd8874afcb405480787151fc95f3e4398875241e5f3abf1c33306bd5f8698897a2af1f18f40598f1a8f8b1f14406529ba64a0d8a3a3c3091fc9101e203978f0e8d01361c6929b274a576c02647e58fca0652a45c453291545e6090917904f55f7e26d97d2afbb177438c55b3870e0234ad9407f870e139c8c8807f07b15f6ead18b8eafb349a41c3808d08fa4e8abebc1172a390ee61dc8876afab5e2445d88c5227a498487a84fb0aa11ad628c850f24d20e1c35a85a908415f4e2928550afa3136caa5479b8d321e6c21d52ed8d8e0bf41ae882f110250e497684fb24fd50e62579438adf75bec93f57cf8a52218cbe6c3fd0e9946c625091b109455e8e1ac9791864e3fcab8ac5290e9a140c20353a9a5e2062a97fc4df0a5e13949d492feadf720bc25797a2a5ff5bec3eb933c90bb1f7442e46c982f2139417e865724fe20b441784bd23de220438d979103111b0e2eb84df11024ea425c92aa823f045c0b640b18a5605e417e86f506764bfcb8a8657243a1b0c3648139027620ac416882f0e6e48a48f788810ee206240c5871d0b6a047c05857cb8916157a058c0b10f255f263639014af8f18dc5df57c5867634babe1c2f105fa0c2456257c18666195a9f8c45527e15e9e18097a68ad30f942b457bf9b4e0bac6f057bd9b320c0465457bb8bb2175c65457b99ba60bd465453c18e1e4f02bdbd29b02e10f162a381450e1a46241e2911caf6b1cecbd9c34d0efd5ec60a28d8eaf5f0eec036816aaadb14a4ab657ad8a52490a7c9d08f1f260a5482257ab85fa05f419997a9095e49fabd4c33302fa0bf432b927f2f4620baa57c78d0f594bfe37a96e725fe238425794aeaf4f176438c57a586762b0abd1c881287155ee199957aaf430dec1db579faa32518a205d78f08155e762eb9374a34b13948d2519186ee4642bcdd20f0e915e661d684beaf2f1eac3d053a991021acc38f93a9076d5e5691f877caf271c343be5791822e1afc8d2578f86f65e3635f96caaf174f446d357898dee0bc438d57878b42181abc2c2f1027a49fab92c5292e495e0e19d83371be91fce43e80530fe55e0619d8d78aeff0cdc69c577da7a238a2bbdc08f07bd219e42c8866aef30f94429886309624f5abbbc333068238a2bbac5732ee71614378577186663522a60c56b29815dbe2ee8fdeaedb0c248f254bfa97e490abb5c5710b061bc2bb4c5c903ed5d9e2b885790c115d962b885790c0d5b0e2bc83770afe0de4b615763acba05cabb0c2e105b21c24144575f8bb2403abadc5dd2eb55d7618182f71b295d6e37a873906824d12bacc04703c15d5e1ea860e8637070c0e2831aaeab011cb9a575383ae0b02afbd5f705755d460888288ae9f1c3c384864c8b0315cc2c08660ae9b183c7ef574b83e207cc03385c8ae9307d403382dc815702ac11855778ade55daba3c341067a37d29b6c6ed26d94fa61e593e8ae8b0bdc6cb574386162a7a975c4df0bae118497553698dea04d49b45739898a131c16e52f3826a4bcaae5d7392b955cfe1a393ec9fc35cfc7f04eb38b62092c759574186163f92b9fcf6b02aa3b72b9ec24d0cc50b4e16c82e102920a22168c2d305a21352b9dc70d0f05533e39994cd299d5ce62b7857d0cb9)) (q (ReplayFast.packedGroup 6 0x16496e933f190a52dcbf1889eae1f137cbf954b7a67e2cda9b1c87310ee44f4440936303294d86a5a8832a68b1bd48ef871d09f252da8efc6f5268941a602381da98ff1cec8ff860d0c9e168c3ae4a8b861204d426f85410dea5c4419d910911761f1c98684ff0e3a4724bcc87e28c973f941838309151515a635e864b0ec90dfe17e830706122a320b6c05906fe05b427896910a662f8c2b4808b2e1206441a8817323be04cc9e88de68ad305b402c853317c60dfc9b98c7f06fe01640b6853309e21564081837f00b205b47bf969125ba14cc5f184f10ab2114423b856902f205ac08b9069067605cc099927ea0d338f429593608ad32eac59f8ba720d22e8c5d283070ad13ee6b728df49dc33b847d381ff1f7151be26d946e809b13d4095804cad0b4cf4251546f905620cc649d22924c25fea63fc2fd060e324a336c1cd03920b8a0b6c37f18fe19b40468059288a5a140b6937328dd05b6b72833302fa13d493f835d026620b4417816d23de220408b9259287214ac35f92691bd15a16199817d2f0a2e3aaefc653064954a641691ef265519b663f837f00b205f4199952926e6577c33697ab2f824c8c35f88dd0a4649a45c555df89b65a14293852316ea2decaef97d4ad0b0ccc0be95a191ba0d7aa94d44506fd532646e835ca98748ec44f546f85e20bf4bd892de98ff3f946aa837f060e2d94a8e811728fa31fa208c4110d310dfe02c837f0a662f8c3a38ab4a5bb14cc96e46c989f21b229b6c6ed23494bde35f91a486ff0dfc931c747157519a60bc811d2abd124e89e970f032e05e4539437f8e8e0dfc334849305fa2aba249c33302fa136cbf98a6124c65ea446e86bf0a46124a931d7c1155d19b617e84db2a6919a602c97e30cd101ae0f5806a8cd3136c44f85510a461bb4249d26914d1124637692f6886f14dc9b6437faeda2ad2067c73b26390336a4584370922124c1be83b70cda19a406680cf06fd016602c983693a3149c0bc808d267a05b2264cf7f1a91016602c97a085b7045c948405980b23dfcbf087110a8214d416d84c924c614b44e8946f09be54a4a618d9f1bb2388c36382eb027a1bdca5885d72b4222f43178639241e33643a580c709fe53241cb97e91c31530e26f97e10e225f4c43b88812d0a4054a61900f0bae3684a588ddaad0b1b1c6915529afc201ecc0f546f9ba6380c95484db00f65f4c6cc88770d8e4d9e44094b093a31c4402c84c905b613acbf0970913a14aa6388860f1c0a5d7c65452638e22016426482db09d63dfcbf09263173a136c292936710ee2204359946f170e1bdc5ca85d708ca4aa49ef82eb025a2dda264c47d099151be27593112e122ddc59e86c72f4d4d9e2a7854d08a213245ca42db80b23dfcbf087110a82120c16d84c9304e14b46a184df2d0a51bc6cf8dd90d8e0bac9b3813d0dee52c471488bb117a483c3a584ff10c20e541cb95291c3151beb4282db28de609ab42d7e100b23dfc38884830992350c29a84eb00f604b425184a106f6352435f84df2fc25f4c43b86b50bba31f235ac6b31102137c38b84b92f5d1326ae0812b025a132216dc0591efe5f846a4871100b2120c98881452a4a132435a84df05b65f4c43a91ef2f1d572e43a91ef2935132693495b30992168cbb946b585b613acb84931100b23dfcbf08e032f7a136cae5977a85b70514a9284eb2e124c4402c84830e223dfcbf0926312462ddc59e85250d8e13245ca82db2fb9132627585352b820e1c04686b5024a0f642649191013e0fc4c074059a1ee0162a99c39507b15116046953283274f140114059af2201640c994452fc23f94559807b025a05ac046981f2f71232e2d585a9093d064e46597e12d0a064cc12946f1bb20bac6cf546f80b25f8426d97d310e621d443b913d23de2204c03826d28dd60960c9968500b25f84c128ae91b3e13ac1809709195d6096465805909b65f4c43a91ef305e5e3e973871f822e526a0c9d68511965f8438f8d4900b25f8426d97d310e621d443b913d23de2204c03946f0116348c29681790d8e062ca1c94b1015e064cbc78dd4a8df14b40bc9825011a4b7ca37982cb04b605c36394b1193e5f746e958179b323244a418d86b00f2b5456386c729611c7e46581792fc21c7c707873325e25f261338cd88e3f5a1446597e109b65f4c43b88812f4213acb8495cb0e3e173cbe485dd2ef612240468ee107b608348b58fa6af9332dc9b38c908e3f1c7c38e86c730495dee70593671b31572e2759709028a5f842a3870d09aa0e5427584db2fa621dc359888110ea483c8f7852d2936045cae5816d2ef601b4be485dd25de3242be4c71f30560eeabbdd2ef1b315a1646580592fc25a14a22977b2f915f3e23c80d8af932ba46ec807b05ea32babd0c059305d5dee26d97d310e644f4bf094632f9e3752b42d7e11a920164465944502f25f8426d97d310e621d443b913d23de2204b42813d0dee064c38e80cb2ef6350c2ee8ab300f631f2bbdc52d305a0234559568589b65f4c43b86b311020164bf08ad51baa13ac03d812d193e572c6e9845f0bba1c7c38e86bf09725e8425255cb90ea47bc439913d0a5a05e4046982d02da51be065946ea88b5f849888ab291970164bf0871124c629945cb84db0a4a5f4c43a8877241e22044658b9d0c6e4044a228b772b965f22a22c07b2622) (q (ReplayFast.packedGroup 6 0x4bce2a791eb2f4d49be0c3816b022e148c26d811f29762d8a913c3011fc946fe27594a89d1b49bc91f4cad8e72477a4c5c4c528d52436a418b3c918f17649bb4713823e3522325d4b7030d17f638e8717053e0622249c73b244d0ede39d80cf27321df20c3c3b7092655f40c344938bfa0d6c09a8059030e047c249864b27da367c714972b0dea46fc1368e228c9704d43258e031b3e38a49348303023a1bd4486464baa2236644dc89bb2b8217cc08b864b2269124e2fe8135030e047c02c86ed24d24bccbbe811f06b617f4293965f026a1f3c43984e3030e150413684931d1a40547f284650e26401c430846f072e32b22fec5fd023e0d6c9f68d488bfb047c1ad85fd13164d94a1a8dd904da0bdc37b9463118e388aa1ad365023e01641ad98352ee54d9608f805906b617f46a4870d0e761f3c9a38879065e22a43c2866726ca4a4e2eb9292a6cb0a349b28d4a9317138c09a8179286a32bc185806f02ba1f1c89e9771261917f60c3811f00b21c442fe8d4308fa5704934898b0dda4da42f99616a6d3003400f81308bfb016439d818706b6047c9b495e72ad617f2975c4612e0146fe2718303023a46fc9a14187a1ee061a656d3d11c4112fe65b8cb1195a1bd425f514d823e350a6c6c3232ea50ede08f8ab287371cec8a64187823e2acc1ad839b030e047c6a480590f9e21dc43a91ef076e047cc04949b25d609b4249d3891c5d0ede09a811f2efa04d408f9511076e348a1dfc09f01910ede09a87cf10ea47bc08f805909264bca0c3c39b06b63634271811f2ebe383c1db8d9f060604740c39342876f016408f975f1c1e14acba086ed051a14dc2718179022e128c25384c506f65dc498687e311021accbc28e230bae11841db84b9077e055438e578583224d94bda52eb88be4a1435988810a6e045cb87815509764baabbdc73b2bce1c1abafc1350f9e21d48f7951100b2047ca4d8d23268e0cbc37685370e765d7abb9c6ed268e0cbc29b873b026a44d4bafc1172b0a128a6c6cd8d06b5061e29581790f9247bcc118186a7db04d4a888d229b1b047c9f680591b1a383c7018d9f0a56106408b9741aee2445a6c6c11f27da01643e7887523de350c69184938a4e05e499e8418873704d41ad811f0736124c1d58d8d0a565d04b95ccaf2e5638a2ba0c11f30095c461d5981eacbf1f2c9c48cb689270e6c1ad811f09260162b0bc90b1fc957b635f94ea8927138c09a849327da4bccbc595ed022e1062af6c13502f244d4bbb955e87370d6c08f805907365d0465754358a4e60121cdc73b07364d1a9f6c4e3026a0c0c08e952d2686383c3e4852b23de4bea1cdc32f27da0e6a9b4c05906b6047c1cd95ed26c90e6e1cd8fe4a6cb1cecaf3870d0efe1df4197934713fa27ec6cf93b10d7a48fa2fece0313de27b49a3832f0e0d17ce29c847d011e49a41c386d907b617cca1a85fc897f1184984866f07ca0e5c42b945309fe12fa97fc4a3094e139c8ad47078e0e1dfa979d3d11c1545be1c884a69f7311942318dfe9b1b385c6ff8cab26d22b925bad65f067a3782486c6bf25e5242e3258a9106022b1a325c30306163242249c13506164f4465b43ad846e3efa1cdc88715220bdc64f435b823e2d8a0b6c11f00b24b745ce411f82da24342eb83ad07362dd40bc864b09be0164b72835b0926047c2998f7f09e21564228847712160cec9b282fd1b1653546c6490badca05e46cb8ded1bde0bf4295839725fd0d6e5ba96e502da24342eb83ad0c960e6c0bc84df00b21cecb489617121645bcbbf9364823f5b94045817912160d6c93f835d026612f44199261113e3ee4275811f24c50d6e1ad9782a4c74874545d52906b924365ba96e50c96124c1368d3a92170bf4a3e97d71b1d124e1cd96170c950eb6a5b839b89260e6c1d683092f4a1e3e1af882b0d9348a4b73449387360eb41848ac2875b0164249839b16ea05e40b684df06660eb42eb9364875b0ccc96e84df0f1e0eb45668b150dea1b2490e43ad82f2137c1d6955f023a372a3c7c33325ba2af40bc84df2abe045c9b6449395160c2455d8b7507362a2c18497a502f2227c439913d032a04e409d8309092621d48f7852705fa4e2492c890b121a062c01780970f1e1f0c0904a8b87362dd41ad9781157605e409a927e873705b41d580590e221cec545868b0bae0e6c299900f249b47fcbc390ff0eb945be9f186f30bae05e426f889f08ca21e49b188a9065e49343c24a8b80b20e6c96e976d15790e6e931839b16ea227c439913d21fa3f941848ab087371c345ba889f10fe20d402c873b0efe0cbc1af437d87360e641be916e875b04d426f85410dea0cecb888a8b11761f1c2808507075a1c72b87c46509be14dc9ee4ccd88ca3332a63c6f725554cfe2328554a37f46fc9554b758c963f9499f82fd05e2531c5ba961789d65c22a63d33f296f4dcc02c533f9fca47261848a5e992722ec64988c4875b4724a0f83ad298d33364399616992f20a43fd48c7918e4aaa325c16d2ebe52dc99f864b00b25c3c666977305fa0eac9b98c96aee70eac3889332999b5dccb48833302f2137c9b285d725c63332bb9c17909be330c2eb833326c95c3ea5b933f0c96016444f8873227a43f4b8782fd2ee64dcc6475773a96e192c293889f10ea47bc9cb92e6ae1f52dcb87816ca7ef12849fb84a2aebf) (ReplayFast.packedGroup 6 0x5d3235acf7f195e0c047bf8caf0bba14e4275926b09421afc1bd88c3072e38641f6890d2e2113260458f7f195e0c042ee89fb13fa01b406080f701ca4b6c275812524d6128435f837b081e230c1ca8397099112fe0c3835b0116192c1be84df00b2033429c811f0a82274425f86b5022e058c4fa8735170e04f43cb46b5823e061c06680590a720df426f864b06b6274404584bf09d602142a0816f24d61284099813f0d7e5ccc143837506f627e4c0e86b50f2d27e6241890d07da0fc44fc44bf93fe045c0b184be93ff021404580c703b6039407b80c109d605bc93584a109a204fc1438375081e11244fcd2db137227dc22c8e4093a3061c1ad808b0c960df426f8059019a047c0a289d1022e12fcb8889f587561c442418651121a548421283ed07e2464c1c7857b1372258c4fb860d0bba0c0422c90aa897f02bc06084bf124a248c8c949d1a5ce061a486c53925811ad635a85272b4d0ee622c83b92c31230e26f8719225e0eea40dc5272b96153a3cbc711303a0eac30784df170e24345ce8b770dee0bac462846521563a8c3cb846f072e2e6239bceff208e07fc83144c9889238621adc187019a047c264835b030e05ac08b837d0e6b137c389c527297517f62eb96de897f149ca5c962a86fb061c0668f7f023e0164388937309d60df425f914d011a5b1423e9269070e4e8c35f83d90be60e744fd89b913fe274c4fb892309b61bdc175845d0a4e552a25fc37d030e13ac06687112e125f641be818709d65c2408f92a886fb061c27580cd090617f43888059023e061c066837d097e3dfc7018e0b1ba6136c9f644bf84da033c24195210ca213ac29c84bf0bfb02341c391bd25bd12fe4f68c7f28b50df60c384eb00b24dcc08f81452e120df496f97bc86fb047c0c380cd00b214e42418651028a54941be84bf0dea13ac7bf85fd0b9e56cc70184db172a149c2a8887510ee47bc44092c9286917f608f8187019a016429c84830ca20514a9284eb1efe17f40469269070e4f1435f83d908421c641f888bd232247bc4fd89d1124517f608f8187019a016429c84830ca20514a92837d097e1bd47bf8e0309b6408c5ca44bf89d6282c705808d070e4f141ec842107e246421bec4832a421cec386877d019e4ec44f686a52b6505b60a192a4819b17f40c3811f00b214dc2759363273249bc0668e0f1baa5a4496e866505d6385c708845108ee0d0c3618e0d10ae23841cb96e2819b49bc26f939900b2047c0c385fd26c613ac40d87132d221994b86845108ee05b429584bf03f64aac45d88bd118622044099229109e44b40668a0929aa27d46eb89f9027a0bac1a192232df20b3c3b885030e6e1cd41be4a09a59a376a066c8532e1a137c5068a091c5e388487c85d7072e0f9406652ab8cca1144b48970d09d64dcc96893d9255653541758dd6a7b354f46ed52d1ae1a5efc9558e2e897f047c1d587110c1e12fc180976ea1f315046f092d11c4112fe26f8541193e04f425f47138bfa1c4a40dc5fd2732016408f818726c64b746ec813d21f2206c71450f9823e17f402c92dd2732376493784df0756061c9b184eb0a6e1ceca6d86bf296222ec40990f8a733016408f81870bfa4d8c27585372e1249bc9cc8e0f19565a4496e86650602385c708845108ee1bd43618e0d10ae2384a19539980b2061c275926f2e12047c2fe936327324f8c9ec866508a211dc6a88d4b29aa351a0b6c187023e05b45d094d517314f6626f93d8a8d70e8c26a53e3a732061c02c84eb24de137cb84811f0bfa4d8c96e93d9995e38a4180975aa73301640c3811f0bfa5a446a4526f80b2047c29b926f17c6350a9b1c4eb0a6e4dcc6cf8d9b2d224b745f186651b4e36846cc845108ee53546ce471f8bba0c0438e45fd8a9649bc32584db030e047c02c85370e3e17f46cd8dd50dee0bac5cb85270aa24f8c9b1826d1c2117f638f818700b214dc2a5926f0c96136c08f845f0a46153c439887510ee44f48f7888126c64e642fe93d900b2047c0bc8187011613ac26d94350d7e52c46f08173026659840ca53d989b62e84a7c8b868bfb136c291854b24de117c2a79399030e047c02c871f10ee220443a91ef27b205e4a358d4b0bae606c2fe546b80b2047c0c3854b0c9649bc38f84db0a46117c2a7853704da4d8a9ecc73b110213ac29b83ab09b62e1ca5886bf29b54e6608f864b1a454d8e43b888110ea47bc27583ab09b6605c9b186bf0946045ca4d890d921a2e1a9b1d7dd2962327a38fc18709d601642a5926f0c96136c08f970926c61c7c70b8d9b19562e5c37a85dd0602408e29390228e3f148c26d811f030e152c9378059028a13acb84864b26c64f64a3586f508be153c43a91ef27320c040b7871f16794e6626d854f10ee220443a91ef0a6e1c74be885dd0d7e4e6459e546b89b6148c22f854f10ee220443a91ef174232dc0bc85dd0bfa12e4a5553d9830e047c4dc89bb19221774a559711072a0e5c8c997cf1b394d8e275814509b6151c38696ad09aa0e549ec94ab13e2366c6558b97060205e4293855126c621dc197946b2ef6119470854ab89b6117c291854f28d621da9ecc73b09d614dc1d585d70bba258c65893d929b551ae35984eb29560ef2a1ac53727314fb6b788b94a7331c7c2515365822e52ea937c713023e061c937808d1a8549be937811f1a89))))) (q (q (q (ReplayFast.packedGroup 6 0x481cb775859869206ac0a09605034a49dc262805aabcb216caf240a5814a0692b5bc73902fa0d04b5b585789ee051438285432a2a06e4728981f2c3e4f248d483c70b46556c16f821b0c15540e08e9502b0ab0474a8358538e720cfc453c275114e4e2a830d74b20c161463998174b09f0d94853584d85ca0d72b0bc6532c2d505e26d9416b0974d841af54b5895a52d2bfcc2fb2ff21b32c24d3e7022e09cc35f82beb08f1cbcc1a58458dfa0ce493158438e7260d2c20c06903e960fe29692fab07b217497d583ba3f61d04a3c58398a4a13749b097beaa231bdca88583785f20d8aa5fc733297d50be3998275297d501e26d94072dcd4486415912111ba48a4256942e82b704dc17b815ab06b0bbc90d58338dea0c2490e582fa1a6410c11b9076a70b4e1496488729927324c1ae582da59e4f6ac15c30925c50ee626c839707715436372950cb04f1154af295d710e5460e8c188888c5b1c043c143f587ea18b428e80acb04b3d947f8829f1fb11b462cd86d0ac77185cb1d582387fe0ec41c0581f89e2157a459c41d21151b461c188b30da1606e1c188b30d99119e347843108cd605e35683c70c1d602632a8424af7b1aa48dd565187a25ef20ead65103a9601e78287951e1d60163479662aff7042c09057e78d6209eabeec59303a95f661638806afab3fcc1b28ffaaf9f0534a18851d034d5efe17792b0aa9f0bbcaa755838362560abdec5a50c195ee624397b189da155abd7c349003558860bf819ea4fb15dc14448558c6e14b4397930924fa2152ad3c1b92c41506e23b95a6a323050c0d480db033d013604684f50a6a0e1cae0847d009a0f6409291910182506aaf7cffb2bde3f5a8cbc237232d1e5608586b102421e5436747c382421f0c1c24f839f060a6c14a90869f073e2c1478f82af533dbc14a8fd6af4b410c7c8829521195e8677e83b321815e6615790eea81305e4a048552af1f14ac2968e54a723136c9c8481b89b6206abc2c4db28155a360bc968caefb06d4046816a97c706c45f14807a2da201cb1c856504f55dce7ed8fbd06223f328f5c4db0bae15348f58716aee306ac0a0870124ed029627b805b82e605bc02d803b01495dbe01e975f8b4e0782b8ec4eb02565c72badc6b705094bd629b95e725ea1d72bacc2b72eb15d4e028974d804e01d2ba4c58d0b6e0ed434985e2ae83164443e9615870220ec3fa55d5abaa58540a581a6a55b13ac956572b836643da905c72f0a5a482c45c54f999c2335c67294f917d55c46364970c91b71cbc19d81790fca0d7c25e88daae1b136c2aa443990a648a421c471b89c60c2438d57018a5a47bc907929125ee490ab7cc7d3119a4a449f392f7822e4bdab7bc34506d953ce1a3870d09d253cab78d6a10de15b8e04b80b8adbf0bfc1808aaa9ee73dcc14c9032ada31724a68524f8e76493ab5ac3592f8643c2b45c6fd059d18a6314822aacbf047488b562b828206ac2f4561786465b42aebc53d0a46524aae5c5370e761d727cacf9521620a6c82855c3821e04c2258c35900b110ce2588433109550c63868784887310ec21c84b9286156ce3e7887f106a0cd41af55a781be18ac0d8850d0a221124ab9c4d1033d1b263648872aad7009c2c684052abb0ecc1c0554b8672478cb75553d866e04f40bc87e4aa6b122ca084123824605fcb6b552f8e025222a88c4db2ae553e640c954119d2335491d8ce7063e1cec8ce54e3836a5c2291dd46324765f7a02fc17300be085c0fa54db8a4e1542a6ad1110efd12ee08b81550975532e16c85770e125d22a5dc17d0666065a0ccc33b033152de4e994b1828a1c149d045f9869a4c4a2f7c5f90bde49ca9c2c17d0e724e142aa4199a45244f40cc54ab8a4a154aa53c875241e525e29289d0a50f1b8c2749286a8b70bec8f2462b83625bda301c4890c0502ae31580aaa877137ca6553df89be4f7a4bac2f712e950d622b94d4a7bb137c9ee5433803e575a9f6c4e328754f8e29b94daa3970bdc8e553d9828e570a9e2c1372a5d4e8e38694e2a6f34de4211539987de18b29b1c5252e525f4a968c6df24d1345e2748d16a59b14944fc52c982fa48a489e87392d69418e09e9062a5830cdc69e44b78bea1c9a0ccc1970332141c25b52ab8bde0e7c1eb52a988ba154a46dc8db1055448619d882b1066448491492612aba12da952c72f05ca486a937c5db2dbd48c63818728a44748ec2a951bd86f20dd4214514d8e5e1d32897c6bf23b944b626e82ef2a69441e1d18448a1f3447c34150ab89ba04d41a186fd29f25a2c27d9108a0c71bf4884504789d249aa811d49711c93bfe26e97d2992748c42aa45f789b6324a2f6c5f70bd93a8e9778d9a9c83149497745ed8bda1622710c3f10159383e2e286849bef135400a83a88d2b175c34a4ddba042413411c8f2298ff0514b214b998a4a4772506c46f14130fb422549ff8cb61d924fdc7330a4a5f4c4fcc85b0e9927d619992ec8f871f0c41f49d18e66230e31c874c8f2f18e4869473584da452a236c3ed08d91ad61c884a08c97136c2eb933f08ca21dcbf393dc899320ec44744bf861640a21adc3ed08d2529a0b1c70d068e1e0a08fc479220d033665285d91bed01663888059023e061c0668f7f0a720df41d5864b06b601b404584bf13fa27ec6cf8caf0bba0c0426486b502c6022c8c983f1121a) (ReplayFast.packedGroup 6 0x21f431d9626870700d42cb83830da2606c42086390aca22442ef46cb8e2a165c016820f0f220e0431e863b0d9622c42f34791907e21043c888910d9618e42f347899f7a2b247e085970fee0eac7b58f990c5e08cc7868edd1f923efc3c481db03ba011c01e85a71ebe3b44b058fc5053e083c0aa8a8c9dbb08cc76e85b10f12077c02198c29e1b3efc0fd8ac91f82165c3fb83ab1ed63e6431782330f123b7492a986504223f247e28ed11f521c542db8f0c870700d41c147898f120ac401a8f5e95933dac7cc82330b662b24b608ed095933ef47b58f990466452c56482111f512b267b58f99009608cc2d981e3051a452c0fd87f70756014c5648f5f0052055403b879f1f863eec1528fbe9f87042cbec4ac99ed63e6411985b322c91fde7b58f990c5e08cc3fb8ed1159207ec10f82111f8a3ea47de92a71f8216cc7e19165a2f63efa7e1c04b046616cc0f1956b1f921c548ad8535255a3d7c823815515e60ed47e1841531860a947dd810b22c955ae146849d055a3d7c7dd87bd8052055408597fb2fb21ef2953cf6b1f322b2410f8fc504223ea42db87f70b1a07ec3178fbf1da20ecc0168fbd0f123b747e487151e1b1794447883b254d1e261588f5f0f120e0a564c7f71da23dac7cc862f0466452c7e08597005a2b247e285a724aa59f40ef98c31e1a011c15984051ebe3f243c4917c95933dac7cc82331592011c0ed82b11f7d2b263fb8ed11ed63e64119914b1f820ecc01685970c5e3d7cc6298c31e1a55ac3c495f91f923d7c7688fbd02d6055414f8ac88f130acc3c48fc8b18b452c7e0859700863acc0ed8fc907063efc3c4c2a51f761e247de52a7805a0ecc1c147f79ed63e641198e911f8a16343178f7d2d8216c42d98fc91f8203d4c618f0d054a0ac43fb5165858e0c327dac219254d3dae11b8fca9e2b3e6c11b8fbc9dbb08ccafc95650b62558ca7681fb004a012c01e8f151dba495410898cd1f8e3dac7fe98c520123f847da81c301320dc42db805300ee1e7c8b687872c72042c16191651fa9633611c8f5f1f823f147de8fa9076655ac0aa805310861e9c03b4f1583f608cc7828f1b1e2a3b1492a82110b2e3c647858f11076616dc029815500ee1e843d398cb907621c41c0863b0bc5630ec618f12875b0eb47f742478d52091a2f0c5b70bc11fde7af8fbb1f7a00cc3c487f69dbb3b7411c8ed0ad8300f4b6058c99f7e08d47ce58c7ac4a1792c62d00907663ff2c61cfef04723efac60c2b32ac5442e045910ab17f06dc02c552d85f654b2c5ec1790a4e5682c5dc7af017162e68a584a492eb04dc4ba54e589e61c14a7258b78b3e0e0ca6ed4dd037d62d68d68722abbb012caee58b383a61474a2458b18e0a13dc9c088b70e4962be38682e0b15b05f43f258ab85e24ac2c54c1790fca0d7c25e882b105a48a48f7932b0ed9629e39e86bcb14b06d4a3e4187837a061aa80c33b268d2146a8092588fb306ec8944503826a05e419d910888171f643ee885111b21d343a485030815628e07781a6aadb09cc0eb82be8a0f5fdc283956cb143045cc4e5697861250e4b4b415786c64c940ab589f8dce128ac4ec6e7208d626e3029758b1331c048d058978366344ab22c1792c89528627885330aae1b7cb0d935702564d4c391870327d2169420994a0b12b44f4a6958938fa647bc91488750eda12b42a85891836e4802c47c4f7024502260448170b11b13dc046808b0e521c942d1955b0c15622e0458170b01f0d3c7f3410f82fa4a3a03fc3890a36144423e95c1301e013408795c3018201fc09343898a36144423e8389018a108abacc4f307bd55762d89758a03307340e482d88e6f1644aae4563a2da1ff489f85631111073e0e79019040e1cda0e7c1cf041a1cda2f0c1e72c4a1782c44c3070bba1bd49c858878b421972186c29306196216b6a8a0ea46748cc3e75883823a1b1c9f658818c2e026405e987fa2ba089a617cc1d04ea30bac08c33306622ffab4ec5472d394a560a19294affb15acc084061879201841d4459d8b3a5ff2707cc01067a34c2670c4d5223e383a0b6c13f02d9121e6708487153a61f60db90f6b0ef0cec0bc872f243a43d625e927e890f33845a6987919b261dc67284ef21ee06c45f5988130fe3354243987d19ad121ec3c8cd921ee06c45f5987719ca13bcc40987f19aa05e487a87e3250a47dc29786e7090e128c66d811709c2553ac40c5210a56155c2408cdcb0ff0cccb2f587d8e0a1b9c392587b8e0a4742c3cc1bb21ed61de87b81bb19b261dcc3c8ce930f6335c21fc14d0e1a47141a5851d0e865cec21f81a6b0f70c2409b92b1105e14bc2728974b0f360ac66c587799b20c248f28beaa1e718a4842877ca19b16fcaad83cf09d2183a675c60b0c121c1467550c5a19a43cc861868d2189433686390cd0d264342c3ac0f901ce067ac39c0df2c2561c6852904303fa417aa01c14102e65b5c0749402b0df435c38a90cea7570d941b48ff29f0b3e149d590a2a4ab087c92a586d86d23f62a6ac3470e1a53548f0586bac3e168c836586985ca47a2c33c4f729c9207629391da861b0c3440e97e6b0cb09247be58638b3208ec84153d790a648a49eb84b90ed5618637a91eab0bf1c1416e585d89ba4ad2a8ac14505b9230e29688c2a3e3045c8f8512fa25e5452c2dc2192cad477e27191dea40f)) (q (ReplayFast.packedGroup 6 0x475e381988c9ed713dc18f938d26fa1c0c7b54cad98e64dcc19f91d72482136c17a924d0bb232b2926c8a719e949064538cf6a44b05048854a9f84de2a7a8ebccf3114f05ec39c88a6953f121c5a68ce7014633a466c852723ae489454f940719c92a7e66c8ce701463f9417794850dc22a7a912c3390dfa4c8c17292632466045c9ab8aaaa3af05040458cd90a4e51f408b817309ae15444398875245247bc9959224a37f0d449908ffaa07f1cec9264157823a055a4bec39708b619bcae7942692ef15fc340897712fa40fa8cdc6db314d402e2eb900aa30b1bd417e9262a2cb0c7cb7b4fc38e0a3f0a891c705290d43ee28d8420a0eb00240f1500d8786456a802c1370dee4dd49f59418a00318bca254fe9825a12927e9cee118e53f26096989c9f8b1544257920c9f8713bca434fc1899e626a7dfc6e723493ef60bc927e9f771afc9564fb7aae25bba3c7c3350f1d3ece8cd95389f6306c4a9a4fab86965cea3bec4c50ef920fe23b883e9f53576cab14f9f8a96121a7ccd1772da111fe8fb91a52d96169402493e9079611fc3054f6baa1e182a7b4c1792936475c0ca4f6785be086e10d96589ec305148d482de9ebf1adcbcc4f5d9f66082c7cb4f4b828a5d8a7a4c7030bd61ca2159c2b32bf13d1e40990fa8f1314dcb0d86df26ae1c8c8e783750b4a01249b484cb0e061bfcae185890ece1e227a2d07505160b0400596869e3b1cf48c295769e3315dc3878f1785120b7278ac06f1de13c4629b84e90dbe4a7239bc02d0e6d3c3e0da94769e1b1bb4ae54f0b868e5cec33b93a29e13005c01081512c193c161a382e09dbf13a43944edd8e0213cc2f787289db71c0431694f50efd3b66380983b2c3d3b4e8d387209da306dca9a4ecf89ba53f2766c52d2cbd3b2e0f996690e164f6a764d1f328c53b160d281a309a61474ac34ac9803a00840c194e89527063cafc875e916357e4aee81da907f06dcc0f480788fe47da3fdc33124811fde0bc813526051f0e0bc955e8917122c8fb46478a6e1cec32347bf895a4b5a3dec48523ed1e5636a923e8f13187c3ae45e78b421a7432f40d180ae44fc06887b90ff10c3630d86a128290a9630d86a10cc107a628f873b224507962d2945682431a4c38a83b5041e179a002cf6b1f4e00147ff81e90f123dac02582330b66078c152914b03f663048bd82392d82087c1088121061a03f47628f111e323c747828f0f03ca3c2a186d0011fba3f448028f011ece3ec40f2c2c70e2a0554085830c824308cc8a58211043e16ccb60804b03c60a9414681fb22f604847b48fd31db63f7c3de8fb2824308cc8a582110b665b0402581e3054a0a340fd98c122f608e434981e515923b247ae8fab1f5a0ed42f381550052042c44787bf02410796349858d03f616dc3ca8ed51dbe3b4c38a81e529011e563ca974883d30014317823331863fa47ec85b322965b04a7681fb043e084476b8fed1f5e16dc02980fd1fd60ed4ba4888d112245b43d281e9058e3f3c1558f6500ef05540148076821316dc08447bb8b6a178c3cac88d0f0f45b443e46cb8b6e081c084c5e32c4a44fa012c68f0b7210c4069867110521eea002cf6b1f4e1b2c01680051fe6165c3c4823904661e1c78c8fdf00866304806802522f60ac42b7825503f608447d997511fa60a4c163879524e204c41fc8109070a201c41c47959f663f7c7e982c7201a0a4c036837b2c1626246c483b101fa4002012c233008663048068fdf005a01b41bd8f6902d6055414f87951fa60a94bf280248f2b165c3ca47878d9600b47f985970f1208e411985a722f61f0c7888f0524aa055414682b3054a3c74787980702161e1a3e1c2332d451e5608587950f0f18f43e146cb800a1e2411c82330ff61b2c76296a31db51b2e1198e9101ea3c621c1c4eb093d07968b681fb159216dc16381e4804b45645674005800a0ebc1d987890472009476281031e2d009607a80fd1db100160128ff30f121fec11c8233000a0e0c0ed986503ba001c762856b03ea15947854383851a0ac41598f051e3a1e1c78840058b9e165c1bd837103860954759828d05620a9407a80e701fa05ac3fb83db0706027476a8fdd1ec63f3401680513046042c002438387063db476f86b182aa083c54943838e2a0e0c7658f610d621b2a3fbcf4b1e8a3d243c3c7150705177e1038fac8acb081c2ef40259fe61e2411c8f6b0aca009401687871e1203d47664787959216dc0fd8597047208cc10e98c11daa1fdc76f913f0e2a631a2f2c4eb02e515962f285b70aca3fcc3c482391ed608cc4588ac90f0e08447d68f0b008663047db86cb051a0a7c14994ed1eba3eac2b7811121de46fc09847879ed61e2411c8ff30bca20fc2db8ac900a202742b281fb0b2e070c7848f150f0e608c07e8f9e8f0f0dc441c88430f0e1e9c084807702a605547ad804102620a3415a86cb1f4920fe7d385b71d9d17962f2883f0f1208e43fd8ecf84223c2c0738f468ff73dac7d345e583f61fec7f9878904723dac89f85e511221e94564805100e917960fd8597046617947d38ec984223eb47858715008663047db4ac991623b3c1088ecc9163085c10e8f968ff7165c3fa98cb0ff520fe0fd85df0f1208e47b587f7043a03d478447f79d8a039c7644791a2da22443d396390bca0bdc03b45df8b6e0ecc01685972e82) (q (ReplayFast.packedGroup 6 0x21cc89e94cd28c639dcb4f89d6a40355ac0db921e927f586c5034915adba55aa0f4c375122a07a4900961b1211205638097b283d324fc2778543102a07a40be89152402489447c8f090e024a0448753558a6212042ab5225866651dc09998aca407517435f93e6a40361f449f50db8e6614b4a9b92910e9a00bc04c80b9144f4574b36493f922a480c480881503d21f94c0d89de8fcb05f4199813d0fc920569018915133e480449f90db0352589c9128a450e721524b4f89df1472050429e892d02f64d5451383e50a5649044e2937f05ca209440a84b510c94d564969589138a48f408b935514825baca8488dea6ab585cb5896a6a44b06b487b52138e721ccc52b5201866a0cc4b0587012c4e2404a8788f8927f480c48a893f21b755ac480493f8d161524901899f0afe15e4b13969f0d0224fc52289df2716239c41a935512da3fe60d49224927f06b490081412c4e24fc52b8939247a045c9488ed1a3de2546416835e927f06b42a4969f2c4e0d64337834f1ff107a6901891506b2267c0078379004200742bc8017129e23bc2a1969f2e0e0cc47688951127e14cc0c18ac903d21cec86d895a927f480c48a893f11dd436e1a8866f21b524fe00b801d001e0084b82894f0a865a7cb83833106ea5a54b658913025a1afc0bd852d285e24fa901c99f24265e6490183752b9e267c9099799240613dc1ac8377270a5d8c38096d52d3a04cc906913d10e65afcbda976ea70b0ccc4cf92132f32480c9c2845d1497289452552038e661494c039687066605f490197d9027a606c4f55687b00e003c010801d002e5a1c4ad887324524e2cb83981bac5a5a7ac03d6d502661c0429297d92d0e21d490792430d7e4d4ab43c5252c32154cb43894aafb30cccc565799922a23d2909c9152426589c47a557188aa575c43994aaa42724544cf979911ea1494399854909ee0504b06921310e621d491491ef241e55c43a5938b0d7e0dd425293971271484e27b854902825834b4f85250e660dd4bec87d30fba208491488d92ae21d2c198938b0d7e3de490992af139d5f662a4969f09ee484c29296190a920504b0686f306ea49642a9811708a25f6419a982924115f66b558a22a42714941ba800f0042007400b89391016484c35f8f79254a2472bccc549122a424452b89092d3e279c9c588e524c25dbcb5fc5272d7d5dbe4cf9619143e154cb43c4512d55589e0a096d4944b267c22c8451144a547c50f4a4b86ea586c52549578a6613bc9b5491592ae24544cf56258912547aa9dd53b201d456639c866f0edd24560a99159066624549a396272ad65b4248ad15924a21f9c4738333001e008400e801712721ce49f9876f101619bc49896bf23ca58941828fc31229456648c91592ec65a1cad996d0aec70dd4b0d8a56ada30dd4b68560b948a27ac0a69476abbb0dd4ae7c00f0042007400b961b2e0945660a991592c16244a8acc5492d0e45640a6950ca2b3003c010801d002e573c1ba852d2ec657744ef89eb022e0cd48ac9216aec7611cc1c8a44aae31bcc38289eb066a1db24abc1532ae25d8c489909112ae582eb0588750f9e55ac4a7560b86ea47bc907960aaec70dd419996272d0e5afc9a396d1ac362902b5fc3752c3624dab43c1532ad5589e0a9956b2c4b05f4199928f24a21f8490791ef06ea24b4b05d29127ce045c8acc6bf22b154ae366952b115d57a61828362abbb003c010801d002e277c428880aab9f24b4c1c880aaae31c0427485472c1a0dd4b0d815306b2003c01091d302620c9c250850f1fe606743bf556b86ea003c01096952d9654d63738130a64b138cc5593252a9d495e92b9342a8ef1c14a3b550f89de5052a86c4e90e0a5832a7ac4e9283d53a627486e70949527e19c95aaa90f1b9c7bc548189d61282819c52f1f113fa639d8ac89ef313ac7f442959ee23de41488295206551de2a184ef2c19512e110976e875b0eb47ce541f8e0a50562a4814d2c194fae28a84d4a52f136494b53e98a225afa9d1c5272d311fde27183030fed4df6aed975ea6a3092415953378a6e4a6424f83750b114c0e29b849e905314cc2ab480590522012972c23f04e100963098024a26b011c15881da8b3b0a742ce50298a4e40a425e9134a54f1f3c08e949ea20b1adcbad914505a600848824973847a5b02442c15312e50e661cb839911094a7631b8b66a49b1bcc8e85241825a4b92915c739283e48acaf449739a7225cc6bc51d7823a34aa848c3752c35409eb478ac09ed709d47eb4f45afa612b49fe4ce9a71633a254fc31f153d3c761b28cac99df1374ad54cad835e3fca54fc6e12dda098c137950d0e463c741348f4526a24cda4bbc6bf2fa125ce55d8d27204e2daa453c8a718e606bc54e82f31fc9229e13788a7028206bc639897325be31dc671848719ca336c29284650dee0bd49c84973835e050491a89730af215ec8c94973828206bc27b92df247a25cc920860a92e705040d784f702e60214453897303b625da4b9c4f712e225cc0914977828206bc91e8745058649740d7814109ee05ccbb892352c3e133c195810301d2067c28d844912ee25c48c948a7828206bc63982c30a92339c7cf97af169a33a454f833f195a13dc91e92df02e6596c7b5924d24ba475c920860b20ca176c4538ceea0cb424485682c720c949062b885732805) (ReplayFast.packedGroup 6 0xa8a493c997086607dc15b89a7133e07a422c84db08ba15544cf81e908b2117443a91ef11ee045c49388ff11d5249e29b83090c96249c47fc52724b123de43b853706ea129c35f86ed11ee0c249ee8877250a220429b96971292249a47bc53706ea129c37688ff11ee0bf4b874949823a252222cc53706ea285c5248a3909be11644e089030aaa21d48f789310a4e5a6492c89c913b7045c9fc49c186ea13ac49884a102f6227c29391f08d0315fc2bc8a39133e2914340866f21d10ade0fb8433132e26a40f4899f056e28ec50d8a5308ba574c399852510ea483cb77874d13a228ac31789870a6a252e06391bc856f07a4bb28375056e270429a87731296276c8298901061242b24edc52d113e4e5443a86bf23de4e5c253494b929624224e0c17b03d25d944cf848d14663ae487090530bae287c50887332ae10ade0f49765056e14d44968eed1426123487042b7856e07a47c488ea856f07a4bb282b692970c24520864b143d252618489c50c96270215bc309133e24b44938eed08b243843258535091907de0f484332eca265c4cf8375001e00844a4894b03ee26b44b796952d9604c415b82b5051a276c77688eb061242724edc9db13d70c2485249db82f60dd4b5e89092076427485f8ea90a5a00dc2cf830712c256fc1c249bb8bae42b24b7c375001e0084b4a96cb12db1bb409849618e6614f41f28fb6929729244a581f783ee40ca4a5c90306120dd400780212d2a5b2c09882b52149252621989a903d226b42bf84330af21a040f49765132e267c49f89490cde252cc1596bd21d1252e0db98bf2016252a4a4c95b2eda62fc487493f836243da47cd04d1e8208d483e48e3935a016449e4859920a24242968375121e242419a86f52f1a4822219c48b1332265c0f4899f134e136442c891902f6238c4da84d92e6e21fc41a887310a63ddc065948b0cce26b4c55893f08665b4c26c92bf26460c1c18489b712c223e40d4807a927f24f426c97e32e6d238eb9b887324521ce419a876d0966609a42cc99f134e116442c899d0afe160c2bc85712d5e5a2242cc7330a4a574c43a91ef241e1d34317891906ea54dc05797eb1339207e24180c730111dce29a8f888e570ddc275969c8d9b06c4abe465d8a9606f2219c34b2f9d0c3e3a5920f265107de2a385330e764cb456441e983ee48044cf8433061e07a44878a45127205ec32e93d32d3221d44e791ef03120dd408b94e88cbb116422e8a232c4a293a0f4c1e903ee174e00780210ba6474c09845d38e02151c1ba84e90942143c3bf9587068e3c2214ac2951ee20a4c14b8f7283d310cc0f48a0f03ee07a447e920113fa267c492830f0ba627bc27996250f9e21d48f7920f0cba281caec947a8cbb0dd4948927927cd174e1ba845927a65a64b0d84e910ea26ec50391ef0dce1b32219c1f7240207a41ba843313fa23f426e865d129253d44eb833f2b5624fa21dc8732e6d10ce219865d127a53d44c944338cba174c21d89192402267c39c84dd0dfa0cfc18795b90e5604dc29e817b2b5628949e6887310ea48a43b9843310c257740d78f1d1d091caeb4789308d9b0b6c252465d8ba648044d3834102fa1374947930d227a1f9c43988e7133e456452585548ba707dc47a45bba0464e2a255d47f29a50dbe27b94e306de34ea0fbc1f7133e07a490089f304de26a221dd201134d0fa627b870523f23d2c7b0929e86df13dca4484d31e1d0c3e4b7892d0a5a5b420fbc30f12de07da187c30f2402197452241f783ee21cc954899e861f07dc4668873240215fc2bc868b133e07a44f981b509ee1da4337868112da25bc2a69611061e0f941b78145283e4b7c4a59389124d0dbe4ec96c513b50c3e9c588e310b2117433785870a9e1534ae484af095614141f283e908760c3c495804d124d0c3e0a9871106de4e2418785bb011a5b14b15909118b116ee1ba961b143d0c3eac4938b11be4b4c19f87390636238440b88e30dfa4f9c4e898510e9a0c5c13c86330d9a22bc39587fd10da207c444968b0b76174c187496d925a25b44ef9589138a2a7c520852d13a2098c4c0496d8d1606d427b85790ae20514b4f94e325be25b43058a150bb63aea0fbd20109ee267c91481f70cba29149c5915913be0d04a0f894e8cbb267c0f4920113e624b40bd868b09ee0ddc83697712d3a5ae452b86bf129e277c39d96c5067a2904bc7942f23a627120fbc99f0cba07da4b7c5252d7d197691484f7271645641a08993283e24f20fbd13d24021a2c4cf81e913e61974b628a570d1613dc2bc81f729c662c20fbca230d16160c01085790ae2005c14589eb28c6256c7fc81f712de182c2ed906494af15e42b896c704d2182a32ed2010d16267c0f489f3212228048e985710afe1974131832b1306434a518c17d02f6244a500c45d1462295c909893902f6575cb7784a92bc927ce1ba893f13fa28044f996c513de136422c8925243e25242928e7728fe489290fc5250e6613dc90f52258a4a153ca31887513ae47bc16d91f89cef14940d4854f129221cc89e946313ae05149c39884940327f429283e5124a05ec5008e7703525cdc4a48873227a5334a3184b513ae534cb38969e94031ccc4fe84a909b2575c4f788cd2d765bbc5004e7788aa149439984f71cee252490fd41f0282275cc42833f2aa939de1f285252e6e)))) (q (q (ReplayFast.packedGroup 6 0xb4ba04a458a4e50221dbd6af076d270601b89c082b7138c0ad4a418a5a453232ec1910cb928ee1a48ec4947300dcc5b4a33828a62ba517c70d21e528ae2cb9822944b1c04c354a2385d6544250fc599232d0e162cf83848b3b08242ce45e78c36179a50bc5272f1d01ae0a7806a942b1d14bf04a13ad86005a315c0df0c55284612596a284b3096480f4a0f8a6a4a1a500d6a5002d27f6b5480168ad314e42b449f3a032459a4f7c53d2ef118d622b863493c713ac9f1471f89be1c7a1e2c12d0789242e26c933e86ff023cae2408386fe242a035c08300d50ac6158804702610e1601b838493b7546ca3141f9aaa207e4033917693b31c0c2e1961e939f1c0c2f88ede8957149c25549cd82fa1494ad049cb828254941f049c9863e34ba4e2c13d1ed10ace15998b89383167cad281be936f0d3c78e8356933f25f4ab7986292fb00c420180b892f740c410390168d6b14d435a49779dea07fc81a496d8a720caa4a7c0a7129d256e2cc9538929f068c4a5c1810451252679f90e30476412249ccc951672323c546968f193924de0a69760925b3fdc7ea83111f8d24ae80990070d1e4042493c5272d192476045946c921f13dc0d594669213008c0a191928f7f09d419e817d027a0ba4b2f87c309f21efa482c14509d63c3a480c3750d7e1b1c7bc891c91e35cdc88c97f690af215c470897c90c31bdc09b886091df0dd4007802102625dac25248eb823a5c820cbc179032d2306177929b2a9d203e29881b12251202e47a89a92d7626623b9c08d223910ee26c948b10a610ea1eec5db26b90f5e1ba800f004213a429a849f2a6a07de29a96a083d34f5443a401783d226b448c899f002e07dc26d817b0a4e230422e854f10e621d491491ef11d60f5c1ee88f525f6149c1ba8189022e14dc3de84a70dda273a1eec99f03ee005c46083d70a4e136c22e854f10ea483c1ee877313a25bbc131897a8ee70f7429384db08ba153c43a91ef02f628bcbfb876d84c6339a2c3c30b20510f7629384db08ba153c43a91ef02f60f7448481890a6a149c26d845d0a9e21dc359880b143e175c94b81550c950f7629a852709b6153c43a920f02f61ccc4e8880f0e9a23c4317894a87af267c0fb88c10a4e136c22e854f10e648a447581e907ba0f5c3b98a0087af0f740fb8527133e005c26d88c108ba153c43a91ef02f6062408b872b09d65df4293817b06ea062408b84a50b0e1afc37b939523d6287a048c4f506ea0ddc1eb83d901225d9a1eec01703d21db413483dc8edb23bc00b876d03ee152c246853912021ef62a387bc920307dc4cf852709b6230422e854f10e648a447589b491df005c4cf81f7118211740da900691d71ce4a1b48c18eda26a2407c7cf101e21d242cc11710231afc22c480f8a5a0dd41bc91ef241e062c800874c9017045cae047bdaf5e3fa23b6c26f002d07de0fb89a686fb23044da42a3869258120fbd879002f0a8c0fb899703d2267c407837d09ce1db400b817b113e149c43a887f23de20d40c498ab022e161e1ba84a1094a14dc35f939513cd005e00785830042161c00e85790ae2005c40586f705e25aec4759839239624dc49593370a4611544bb476d86fa1db43de96bb12011db627383750f7a1db44ef437dad762044273854b07562164475830911de1c34a0a81bd06fa244a477c4db06ea0ddc49c8335268a122498c485986ea05ec44f852710e621d443b9407227a47bc4408189022e216418491e5127a505437998290e35216648785470e1a5834a0a8133241a23ba408c8110f7a2164386890109ce0c24a0a91e5129d216642c8a453056240242cc48906ea0ddc27692c707b22164036982b221e560c4ad4811925a23ac276830923ca244c0d897ca901f0a8c0fb8997133e003c0108377003a005c407881112621174482880b124e23ac27a969d2e2224e2493c00f0042267c4cb81f70546203c408801d002e24c422e89051016136c1bb85552e2221cc49c913d0a8e1c349288913029a4622482c4db05e20cc464948118a4e05ec44f887523de062408b837509ce128425285370d7e4e544d8480f83d207dcb6489a68edb4c94c558117105e53ec252468183520ade0a092de854707dc4cb81e9133e0dd41518a3b2d2a5b2c08b86bf056e294c49a84598a5a4a44219c7dd11b2490a15bc96f0a5e4d6a151c4e7056e0a8c529877314561154a558875241e5aecb778a4885470dd449a85270afe160c2bc85710a6e4dcc250849f1396045c35f92590fa61f5c8f79229102221d415189e30e5629542a88739066a12b43b642b7920a139c1ba800f00420adc08b84330a6e25b424f443389ba294c29297d31a1624d215bc4e706ea128425289350a4214dc35f87cf2e52294a0fbc1e9133e0dd421981f7056e14dc22c86811476286c22e84d9101e241499f887523de24d4293969924b2276c4e6480f89b20dd427589350942149c08b8d0b267d1a064cf81e9132e10cc0fb82b708b214dc1ba892709d64dcc250849f022e1afc34084db08ba203cbc489490bae2764395971114452526bc487190e2e0bf437a89cf0e5626da407c00f0042007400b88bb117a2314914880f24c25b9c44f8939123a1cac151880a8d030adc29b8375124e13ac24f86bf0942045c9b981e9132e10cc0fb976520a6271434082fd0e561c644ef88bd101e) (q (ReplayFast.packedGroup 6 0xcbc3a085a9039a4444ba880210226342c07691009a171c3419783590e821d0c0de91a52d2a44ac2d785890b8a5cea2d4c4470ff60cbc39d8359064e342c0de85a92d2a45acbd24d0b8a3a053468581a68b530d6422381bd0ff61c34197873b0e821d0c287936909ca16a4ab5874e8b530d6419382dd029204c4a23803b0d7e16a417c82fd05f62a5a769c3271f21342e3868d0a888f1fec386832f0e761d042878991128e1d0419787fb0e1a26440a2866d0e760d6419387430a8e13dcb4f82d302e217242c486e30e4e512c2234ec58e821c344c881450a8e13dc16981710b92022cb2e4991828a5d4416e494789d646c23fdc32f0eee1cec1ac83270e821474396850f050a0ccc3fd894713223b149e58b2518621b1c8fe8459185a045c27891b09d8b5ad47ec4991928e1cec1ac83270eee1d04142832f0ff62644762873b06b20c9c3bb8741050a1fec3a1850f09d646c40b38d3d05fa1b1c2d4cef12146127437893ef0b4616a484c902d213a427c1d9820d1e5e28e24c8c9470e760d6419387770e820a1419787fb0a1e13948d88117132211645b049918d8e34f24a3c7010e760d641938741050a0cbc3fd87430a1e13a44a3849f06ea264439395591d9351c48b549478e760d6419387770e820a14199832f0ff6251c35f8b61156205eca8b93e69d8b2d8455895031a713aa6010800f06ea04c4b50494793223aa4b1389469d531b8c2748701065e49ccc08814127d617143164d03828206b40d048458a5a1cb428791ef241e0624422874a98b345ac2d896f0936b011cbaf47779a0631644da873b06b20c9c60683331d521cec60683330eee425c172973b1a7d1dde39d8c0d066605e407789af06b21d043a18777069a3aec6c089b128e22b0439482fb023a135caaf4ebb85fa429275cc7292c3e13bc0de4ea98ef242ea681c73b06b20c9c39d8d031915316628e8a4b18b23a160a68e778696383e07681a69a170b8cb11973a904f209c43f4ccda6f2198a64bd6072119316639d8c5905ca1d041428359064e269a62cc73b1a7d2b2627487010a3a143c2a385c51da5292e39d97a2948b20844154a2b9d9220924dac73b16e126c63a087430a8e051427b93811dba3b64a38955b316126b6b7f8bf293533e6417049a784ea42024cec739066a26661ae921d296a20ca4cbcc8d06862f4a4c9c3391afd24f60ef800902bd249e2e381f500221a2248cc2132cb923de26485e291eb164c10085b70bc5238e1d98a4a90bf1a8430d86848e2b1c5464c428b87fe0a2a338c5b92c66325c338480b860a3262384c56b0ada1a0a2bfc3af219115560bc96e088eb11d479e90dd0806437a23ac47521c610047a0447587fe101479f4467869a5e4c1a944479f0a41047ba829d1f1d0f4e886834c86fb18641be43558e0a1c041aa437dac824584113402580ae0092145ca2b0762453c42f8466804b025c01241998e12465208fd2cd0aa903be048801708f2024450089b5002e0ddc1bc84470cce03bc4d3811f033226c4292828b135a136c1e994288517024450089b5033226c439780ef134e047c00b837906ee112406f893d088e199c065951f1332574c43992290ed612f4522891883330dd40cc961b1359066607789a7012254844ce8523002e0de41bb844901be24f4500837c823f005c1bc83770892037c49e8091019603bc4d3868b0afe160c2bc8571023e5a24a90899d08be2664405951f026a26b4bc28918823f005c1bc83770892037c49e8091140226d42238667019603bc4d3872f023e26b4a8f899909b22464a6d940b10e612f4ae6411f81de269c0488a01136a005c1bc8377088e199c26d942911ca4984a6d891881230244077c01708ee47da048c9a9002e0de42bf83770af2269c08f899701221a0c50989b5088e032c06f8475127a26640cc8ccc8123269c00b88f50196037c49e8c59002e23d406f89a7023e0a2c4d4837906ee246484889ad11c6227c0778879088e024445486672526266247ac919124e23d44d4811f132e269c14588f7127a0de400b97031332242c439913d21fa2b22493c9a9023e265c4d3828b11ee24f400b83792e062664bf8890a91ef269c00b83792e062664485887f106a0ddc224846f133a148c2288919124e269c4cc890b10ea47bc1ba9259022e586c47b89ac924f06a4b138141135a0694c55834b13250a2e4d889a9134e005c1bc8377051624f406f926d08922664228846f2ba6342c4ce428b823e265c4d489a7002e0de41bb828b13321194707899d08de112448c80cb0666249a707c9a9134e26c4145899908ca574c685c8751927483cb77428b802e0de4649411f934e005c1bc811f127a0a2c649c4752e065aac0658c5991ea137409a940b12310a2e08f893d0af215fc4d3801706f20ddc1458683136a111c237962913390a2e4d389991352119408f893d002e0de41bb828b08de112448c80cb148a04d409e88f515931cac4c9428b933226a44d3899d2e1621cc89e8c591352269c4ce970b10ea483c4d886371591047e00b83790afe160c0108377003a15c406f81af2c263c74227844914260a2c23797af046226c4b0e811f12593166bd793c7127a518c4c9411f802e0de41bb811f08de26a431b899c9593269c2929578953f36fc0e88cc28da30cec8904035806a1b4252bd8111c1d29560d795e29497) (ReplayFast.packedGroup 6 0x2e54a388b3d02020bfc78a491585d2269a3a7c74f16be279c0cb8b6b28a228123a7c9e7085e2dac1a39019122a1d3a502cb21242a2d824f3c19709ba10bc9b186bf0e02473a4f2d0cd0c1510be40d842f16d5206ec3c8775801e2d8a217c42f16bd17be0be9818885f065c5b786c70e5a47f21c5c7410c5a5b1c5129692832f1cec5b8851d0eea065c1518f0e832f1cec0cb800f0eea353c39d850f2b4e35da0cbc73b032e303216dc5a50b46127a0cbc77507160b6c3a0873b0a1e065c217862d0bde1c3422345ef885e18b439d85ef0fa647bc89e887529b612bc26d94d3067a37e22f7c62d0e821cec287881a885f1d043a1873b0a1e151c1978347085e206cb6384f7144a28144f289e70bde3b642c48de51a76556c26c8465026612aa502c72d1455206ea4d8117128d10be0bc87d3227a4f3c69f419782f2149c29d877507160b6c00787410e761464396850f140a281c5158ddf15de0cbc4d88e31128e045ca4d881b1ed21f4c22884b5227a218c0cb842f0196112c70f4aef8e76003c39682db1456377c3ba87410a1e3b1471897d7128d1dd65778ec90ee92bbe39d8f0f30f235da515c33d14564aba3bac73b15811bc628e850f09d2473c39485bd234d0e2e378873b07162b02378c7750de105861ba96d502c25a823bad6c70b7a28943a087430e765a222f7c73b13ca279c2f746f18ef21dd428e96050de20b6c3a0873b0e5a143c0da89af15de149c7548c331bf2136c9b289469d530b6c3bc8775036a26bc3a082851ed52bbe6318e6925aa37ca4d7ca3329aa478408888efac7e05aa3bac38b0ef2003c39d851d15de1dd462188cb83524f2a3bac2db001e1cec1c58aef064e1de43a088cb1d8a1cec3a0877911961dd428784468de30e2c3ba877905b6003c3a0873b0a1e1bc41938aef22be310c4658ec5088d232e1428ddf04ea0cf484446f18a1e1cec1c595a715810e2e1c5873b1d9235da1c5c00f0e760e2c8fb987908ee387a1c5c50f09ca054c4d7873b0e8216a437888cb0ad643dc76f87750cce0b6c007872d0a8e10b41c5849d11de3aa40dd8e149d53139428c850f08f610a49d2813100260434a6848ef82f614ac4f787d325f50e2e2b5850f288e127c009810d07165342378c50f0e7650cc47787750e821bc493994470b8a04349f549af82a60b6c78794510a1e3aa439d811d135e3034a7987bf1a7d3c3e007873b1a9d3b7e764873b1dbe35da784c3032ba13b7e22891f69d930b6c75cc5271f013a160da94448e9713741778331257d0b6e39d8d2c801f1cec00782db1a591416282818885b71cec1ac832705b61d2c685c1a91fe52b26a38961e85b7003c16d918d06b20d3439d8359064e42ea530c2f109b64afa3a5c2db001e3484007874b05de2aba3a5c00f0e960cc45648a61159605ec95f92b109ae21144164ac9801e1d2cc1c8d2694970bbc919474b85b61cec1ac83270e965f0c852474b94961d2a4c8c4ef1321292e277850f13233c24894474b85b61cec1ac832721e24292223c991128d0b6e28e82db1d0a074a16dc2db001e2d7a16dc2db001e34ac29684470586003c3968a4b23de4b4c90798510e962b240a992592a6e1f16085802f0f8a5f9a564cac914f20c24919970118352b261ac8a152e0206f2525c00f14962ff4bb68aae949721d444f835917fa62fc6934447801e111a3bbc1bd1fe50b6e16d800f088e0b6c28e81d3029a0cbc707444786662ff216dc73b06b20c9c85d8a4b001e1c341ac87410e86143c3bc834b1a1606f4277855708ee005c75c8aaf131a0b6ca38830518f10b6e55791e517f9003e39d8359064e111c52582db0eee1c043a087430a8e003c0e682852222008408990bb069606f475c8edf09de556c2c4400f8e760d64193844714960b6c3bb87011592003c76f834b2725003e0078ac90e760d64193844714960b6c3bb87010e821d0c28785471d924da427485890e52556c0a681bd1e1304142ab4ef1b0e231ca007c73b06b20c9c2238a4b05b61ddc010800f02623b22564c73b06b20c9c2238a4b05b61ddc5648ec89ddb1c04277945d0b461ca276fc701037a3ae42d1945c9d9342348528ebb85223e42564c7010e821d0c287854726d213a475491cf0dc61624394955b1db60674ab347778e021d042a384f70eee1de46858285159205849a9961f2daa556c2d19273038e4922564c7410ef2342c14287010e861cec287906d2c3e168cb7883752f4a071c76447778eee3e3456490b9053e425a564c7410e86151c27b909705360a4481b9089038e16c414291052d3e05142e485888eef13dc38087410e865d440b089912112425cb6a93eb05ca0a4c14790b9206e071caae956528e254bc8598d3b159242dc346824d21690b6e3bb84471d760b6c76f835d105a47bc5b7983f157d3b7e16d8ebb05f62afa16dcebb088e1ddc39d8359064e2dbc852872d0a5a3b7c3a588d70fb61d0439d850f05b6251a76fc29f05264a44a9198509d771cec1ac83271d75342e2a394b12d3e26c24e7c6c708b11fee1998a76888f0d64223873b2f21111e3fd8447029a0cbc28e8e0e8b5313948d8444786b2111c0de84e506b2111c0de850f065e1fecb9d85a9139e1c3439d85470aae4dac23b8d0b2982171426a8149288d342e19794e72e75273e3a1850f1f8613bcb9d8557139e56022d4c4470ff6))) (q (ReplayFast.packedGroup 6 0x182c2d084251dc232024a4c5e7129131662d3821f0c15252621286351ac2354c66e846512910b464db8353029a0b4416f4b9b88ea3372591c5a7043e18222aad3ab0abe03b4065832f01be43dc6a48555180d2bbe29c84228aab15545b5463587f211d430d98868abf1a942de85cf0cce03b4065868510be15b4276855f1ae635a431a8d5f0f37039c212455f8b7a1a94342856d10be199c2af879b04e2039c10f842508ea35846ae8cdd08ba25223cdc5cf019603a413480e70c12182c212847509e654cc3cd498389e60f622afc5bd0d4a217c076855f084a11d46b08d5d11e71174803455f81da093c7f944eda822157c27686068f3735846ae845d0f35095e2d6825722f510ce1a481af2e3d058637784a2801f003c4c68433001e4da40b088f3023a071c0e68f831ef5248e1818d748e8314b497d89231ae912ee23284bb0c95065eaf88d20801f003c3a0873b032e0cac1b58365047e09744c182852bdd0c4618895489463613c822828f211d065e0078197065e0da4bea800e93071d0438682d302c6171c0fa8013029e3c5a4a3c17b0a5a4ea49f34197801e098c51889470866003c0cb87430e761464287822b1fe6041407c8ccd084e260c5778cf1274e33d24c1c74304561d0439d850f15de31cc8698a05214a260c14294f32dbd2bbe4588f2095931394a234a3184d2003a503c1af06d9281664b90ba93cf12bcc4a49b1800e50fa4a3c26f001d244eb8d93e6922340d4148902a91fb378c0268dea8b53118caf296ee8867003c0da84330e82003c22382850e7657bc7f9823f065510ce00781b5065e5f52217c60f219d003e47e8433085e13dc380873b064e065c00787410e86143c48894b70b5237644eb87750b12251c9f58ac9193e4c7c4ec891330e1251e38085c1073e1c846e986bf124b13649b14913aaba316247ec913085d1de690a8d3a8b53151cb4f85a88e9f525c316d6ef21b516a63a789b10ef24782217c00f085e10cc380873b064e065c287862d09de155c3ba85a91b4212044928d9a8b53143c9b5442f88661cec193800f085e251c47e88fb1fe616a40de4947801e10bc4a38d48935f07b41704947832e540c0b0442f886605840cb817b085e22e43ee88d9240510be21984ef0a1e155c380873b064e065c007842f09162bac2408ae5124b18749d3462d8c5a05840cb800f1a92540c55949118c5a1d0416182850e760c9c92346f1908a564a2d4c7410e86143c2748701085e16242a386f10b524d3a316c00f1a4516a60ce862c8ab70024a124471a3224ed2219c73b064e05840cb817b0a5a003c28e85190e5a143c23884331222131c26b84e70ab624946d18ac71b3e16a46cc853b10e621d443b8ff31d5a47bc907884b11024a140de818b0e9a401405783fd0c5e361c6cd84270696628a492c11d15d24bf4576455b801e065c0b08471086605ec296855a922310cc39d800f032e0584238817b0a5a1d0428791b1022e156e0c491ef10ea16a42ad8e252a062bb22adc161032e14b40bd81890fae4a14007851d0d8e4e545748f090fee056c0998c3d1bb239dc0e944338e761d04287894709d65d44287872d0e761d04007819702c20c9c23889112d5a0514386817b0a5a151c4a38117031247bc43a85a9124a280c21986bf0ab6127a4d3c2931fc910ce0cb81610e7614b40bd850f0e82251c08b843303112496296817b0a1e1cec3a08947022e06248f788750b52248e3ee88d925dd156e2ad85c92ab216cc9394911850a05ec2968947022e06248f788750b52491c6ec92fd1bb916a66d197df1b3d11c6287933108e1156e0a2891088e3122c39d8161032e05ec296800f0e82143c2388da123ee16a408b81890fba2364b7784811b3511c6245873b064e05840cb817b001e143c27285570ab611c449289a71a99156e287873b001e065c0b084e50aae156c24583270e5a120449149a791721f5c9428881310524965768ae315d61b1c2eb94c521ad248e29681b1124629f45728aed15ce2bac36383e50c6e3ab4a67492382f614b445c87d30fba236449289231c3a1fdc61d49259d46384a491c53d02f60f9475688629227143c9984911928e206eba882de8eeb13a4217c2db0dc61c820b0c81b0eea065c28e8b5f085e248c15181611226249448b89109227248490a891292235b1c3a091fb16d9058628e877512460a8c2178b5f1036065c0b0892520da18b435f832f16d6149492188d724c21534488942f123e248476e8b88922305f451889111dba2ca2492c92517825f6c596492596c2288c5b741618ef21dd43a0842f050a058439d836d065608fcaf7442f885e297c3ba834702c2111e4d78162871727e42a7416196be2494491881b0eea065c90a8161088e0d1c1c54447972255d45c7438b8e1a248c39d8197124a48540b0850f0e82111a0b0c50f02c2269c1c594b1123d269e28787750e825b1c0b084f70e860d1c1b3891f28e22cec9be967b30e1249628e877512460a8c40d81970e821d0c2878b23165a24444899575166241b4b6384f728e2168c1c58b1d2c960d9c9be9870924710bc52f474f8e021d042a382850de226c2217c00f0e9e10bc5af873b064e065c4d38b9b09ba2494491870102a61d043a1850f26c61afc2748727093e571ca38916b2aad269e49289230e021d043a1850f225213bc76e85570e52) (q (ReplayFast.packedGroup 6 0x263e78e898e9dbf08a405380a9033d263e18f898f131a0dac4e540a59e3a029276ec31f0f113b6629b93e51f524c0a764c537094d3b1611582290ada41d2754d3e50a6e13ac7d4849e8d3b186c34e91aa9d470cfc6904e77aea2387e35d85370eb924467c189111ef537ae09a8f869b37059c01d81309ac33e546b0829d053e3dea6b0cf8b054240d26aec5b129d9354e01e81da99e333343984ccb850a0a0c2be959e8a17142c28a875c998740247fe83af200517a62e1965d0bd128ce1a38a32997f4eac1b64ca5994a3d747d64ca5994a3f7c0fe8fa0994b08041028f9a8efb1df4ba54c9b826a137425545e9828a4f242f4860e96731c340a682e13166588c0d24a8d825a05aa522c5c92cb90ab666585d719750a4614882ad251a46a452242ad855a0a467ec8fcf051e0a4c1488ff11f3a55747b24a5b8a3a1444acc4a459fb23e7414d8f6493ff14e44ff42ad948a60948a2800b0559291602397510ade07824e6d097206e273414e829b217246a47c649cda12e40dc1479088932f56a40a681a5126e3c648b84967801e5cfa473c701001e1dfa45dc99718f5205e0da808502d51f9e29a84e9093d1f96903938a814b06ac0a080a5279509d613a8bd28f8f1494b77846329310ace19892af148a613213acc7b0e8a06443f287e71686331413a96e5195e14b419e87c7222e2a5409689db0d7e518c15987e104e61f8e96998508f8f25ac4b396e5195e1bdc296833d02fa1ccc09e811713b61afc36086c511ce22ec3e387d3119a1d34a3187e10fc64b4c40b9851062e09cc13b861705662a5417b941926ea046ca9b82cf013224e602987938b6e1e4a473d13d104253dcc288a9504e60ace27582b28fcf31ec3f2923b0a4a0cf40be813d168e3da4a3181170fc244f48f7920f10e6062cbef85250e664f9c2a894ab0e9a1afc26b840324d632fa3f2cc7b03221f9c3a287e511ce24e44e6873302f228ac54649cd82f227344fad2811991273619e813d1ed2045ca4386e7313a1c8c98f803f28d924e683686bf13b5239e473833d0e6604f44e6946314563da43f08939022e4b4cc28827309d21b9c159c2bd057e0c7415949cd952a332437e971891cf1ccc51591d318f11f9e5a1817d0fce14942f78a5b067a05f483686bf285e1b9c59c47e7a5022d2a3f2c9f5139a04f464d83290466329429687e5195e476c87e81170fce239cb758cc90e022cec66197b30a1e1dd427486e7313a48b49cd4b3b8e6605e419e90fd0fc24b4c18b920f23de18b23f2c179250204f419e8f69022e1f9465b87012f66143c59d49cd9942327c19989cc993727d409e8c9b194b2cf419e98ac9937326c6578a8f867a43f43f092d330a209cc907852d23b6045c5474c9b82f214b409e8733067a518c7b487e1022e4b4c907831504e62a3a59dc4e9313d2a3e95e924293eb27d464a852529e2205464e49f5a42a0a3459d8ca10a5a53c46538815801e205213ac71104ea326c678427584ea27d459c4a8da50232724fac4e50a5e323c5ea96e51922569c9298a8c84eb329413a8b3b17ae1fdc547852f2b4e27d464f4275ab462c74ad182eb0d8e09d4297817b0a5a1bdc46794bf09c60cc453a95a717b133c66a98c94993733c464d9575194b2f9c40c8ca499372f5464d923b191d354e6508cc72b462f8267ac535297933c65f28c99194648546674cdf89ea4ef266dcd3f26263502398c2852eb61ae49a94081810205aa30ac7310c2a1d32666c70526a5325e27492b699070ce4aaa483d86be20ac419922924c23d12322c5970ace20f43224b9b9e5a40ac11a906a95df4b041988c3094c30a3c1499050933f0d9400d49498476267a479c33114c120260be8333299113ce2798701276d1ffe29693fa8fe75b2c9bd91a48f6f06b4b4d42ad855a5cca3dac68d2cc5159e2cb80330701089e3db87b510121ffc13d8567044d1dee3bd8a9122722a5a3bdc77b193e0bdc659477b85de44e465144ed8b26083487644b180a607fc03a44438ad659d21e1c20705a10df604c81ff046a0df21aac539084d0b4601387f2801b03c407393ab0d4a03b4006827105a209247f942d18886169435285bd001a03a48d680ed05a213b43bd83551dc2321a1aacee1200e117464142d181da1a948d684430b4a4eac074800d0b7a182430580df09620d541e184f3065e50443bd872505a23b8463e8bd3139a322a168c54501de0b4433e91f48ef73b8464244b19dc22572006d3ab0886169435285bd01da087c12f9423001a186c42f82a50bce1a0c06f957d0ef603bc47989a31a92301c2588d7523ea473a479d0071f4e3c7c7e5823519c62524232860519b500360068aef090e338c4798cde95df508c2af400da846037c006855f129333645f584b119c9157e0028f1b1f8e08d47d1400d81be0d5400685a501de473c36a867f06a500360068995127612c42af89aa8c6b13a426a455fa886155629a93ba88871a942de855f088611142aa854b01d241e406f863506ca09a413194231292260c62c860b0b4210947908b9a92930d9435285bd164618248dd856d1e421a0c1a394f88c6b03b42af8445088641e406f85bd0c6a25242128aef2f7a097c2f349498b7a252423a85a12f7a097c15249499ac635142588c048c6b03b48d6855f088a1554074844320f2260cb0d85bd0d4a316431a894904be) (ReplayFast.packedGroup 6 0x1d82094c2ed23d102260948088967743f43f0920f13a22cea436c86d0f3d11ae298846b2775074e386834b029a1dfc28e8e0f03a53e561988d3c9f1f1c341a590a097af0be41728bd6952b004c09f94d08cf72b2c1728ad88beb2a5456c45eb8e4617ac2fa91fb24e61af227fc701029a0d2c3368fab09fe19ec00b4f8da4225f4a7c5c82130a12a561768a94992b0bb41728c949f1317248b84ca58a22067a4b4c1030849072627b8ff90352589c09186810ae615ec0e481c712d2182c6524f8782f61d3c39983188c5b0ccc399817b06be20ac416882123de483c18b89d10c593e1613a8cc69f0709d45f34a0d8cb64c5a282c0df141910d6282843493ab037c4ea4f8184e63df618c8f7b8472436a1c2c45b07093dde56c986915953dd63a783169da30ccc0bc8ed103113dce17792bb2a9d1e763ce874c9ecf1afcb894eed9dda1872752d85130924a42334c2fb0cd11b3e0bd818a8b1f0264b368ea52ff509e613c858f0d9d22be1b1935f2fed1b3e3678787115d1e4e296817b0e660cc47b392b1056620ac416882123de483cc2883172a6e4f9c3a682790c2e0264319952a82371bdc09b852d061205ec39992b106624c9496b882b105a20bc08d811904f2204c41091ef241e220494282cf062e54dc9f3874d26ea506402980990d8a185c3c94f71919a45321e9d2d307a53d9e29689d1260a0d8a782c0ef07c13a2e09488168fc71f8c46f48ef89b616a2223c1450e1a0d1c78291e12e76111c477836c90cf3a2c4334507a41e47bc2834f658a1a14643b04f6182f65fda37cc34520321be27aec36921750e2e292873307153d260a284f727921c148fc961f0e4a46a47b34f47871210ca775c1a903a614748e244939056124c4164d6f869e3fea683c7d323de44f443a8fc491df0a9c477494ba986518a383c08d2d990fa69c0860109ee3d241f444bf8dea12fa375d7f505791b6e4398875092720848f783d3a41e19d21dbc4930646033c36d86eb0e76151cb5786510a720edc383923f259e0f4c1f793991296147a66ac00f28f12a9e0d493cb0a3a1dfa54bc2fd06c510e622e8438914b21d4a6d484d81824dba41ec2ef067213741ae983509f24d8227fd24511cd113627f844c8f8b0b9419892bf256212bc2568f4710551bee39982b28df306b427894a9226e00ec728467582f6614429693e7252254dc9a587c489fb042c8bc44cf8e5e60cc29284dd242e5f4c95a887310ea21fc37c86fb2452483c41a876f229a0d742ca86132ff111d60bd873325e10ab61568cce88e7432c81d823b1e6d11b61008eea85af0d141f042d585aa0b5c7cc444d89fa514a203c66f0e5e14a431b83e527ae2134466840687bb0d048ac438589c201bc1ee43619ade36120d1d4dd0709055e136815703463dcc7b281af01be11e4a0d80f904ce1a84354818f08da112c23988a5228e130c267836119b241c4394867521490d8639485832149055e0d181af1ee63d9406f8479283611d413680f904ce1a9492a846d089a112c239832f0a32451c9b88f2119b231cc9978cd506c220cc9308a970146339c41e8aa71a0e01bc0ab483d907a48cc5564a9794ba2d5c5aa8b5309ba48ba23ac1a31eca11e407c86af01fe099c136914108ea3c8463986799dfa410c10690ce88eb4f94212847519ba0fde79d90d3047241da0d1cf731eca037c23c8f610cf2068c003826d04de099c35086a5228207d41fb8f7d0086041a1fbc3f700720eb47e94675810644cc709845f1c49160e54b880a87ef041c01e8f2119b231cc99793c28347037c7ae84d10b06146428d814d1ec2068c1f6850d0cea15241fb4f5d88f2037c67c8f5d1ec219ec0cf851b0b06133c0d2826f1ee13dce06f8cf908f206a40a08f61033e0694a928f5d1e3a146c2c184cf0cf63dc69d0834e9ed75e944c646c98d92227a54bc08305f60be454b4f6584de099c1924f6181be11e422588a50a3655ca7aec0df00464f64b7a80dc936f3c740d243f78a3e0fdc33d89b69017020c567880b1b453d2e746982c877f13ac9d283be94c32984843902b053a425275dcebb211929865309035052e42c2327c64f0ca2586c9418049277253627a0ca0f0ecd3cfeb9a95630ebd3cf6003801101913cbe02985b72b2d33e61bc8cf89e37550c0ef4f1793fa191a78ac5370e7a1b643b04cf986ee160c00b4cf3ae62301a5a7c01900160322140d3690501272614f8fa4931f15dc38797168f7f33cc67c8b4f27122fb22c1c47908910b4e08e87be85031d9c97a414f863e27240a78ea306ca0dac7fd414f84d20d944c7836b063e40640a78579155e051478c80192325053e80c814f0b06532c1408aaf028a5d840fa8007002224220a7c2d32cba07d4009814f05120b744c58aae85a70b64169975129222aba2bec2290456004400c85750afa07d414482d89e1f0c7c5af49c9933e2722784d76105c20444a484ee183b644d440b4eddae7249aa4c7c31f02a61e2418f8d2b063e263c5fe972f133e34ba4c7cf1d131e0c7c557831f06420dac76e95a92f5e3c240d181a5030205341148ee11ff53c264c78edd0642029c18f836b2b525ebc0028ffb1dc23c3c91c814d2ec2570c1588041235a3c242af4f0f8642029c1b595a92f5e0c7c770814d132e5d848d682171fc23c263ab97e51a553b8614197731d465d146e74edd9dba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f34a9b474b8dce13a42a48e5716021f3c26e874b10ea21dc6f691ef0d661c140a6925909aa1c9c9dc8117072a173c3008e3d094a33041bd806f077515c63e7887310a64fc46b844ff8026285c04884e909fe35e42b88993101e1e4c6e595031ce5264e6db8eb916010676231819d0aa513fe0488013142e13a4091987b0876359c27f8ae11bfa34ec3e78463033b21d48f7884f241e067227fc1230dce13a427f880f94422c5227fc7cf10ea483c42791ef09ba0bbc9198993023e361221dcd7901231f7c04841c9943a10ec51a409186b2024427f89fd23a6003c19397a328f206a4274934d0daa1b8cbad923f038e4da47b540918026285c274809103923bac407899b1d9e1e4c5668eb91b912b36a818d288f271f3c43a920f109e47bc26e87931d7234b24cdcab71aca540c692480f9abe2aec6b98d7702f65bbc46b87db1172349a0e4c01301220d6419384e9142e07244078acd192615c44cd4c9389d2118c51081a91fd6040ca334acd9a6a1f14692480f95763fe481d8363105a357c6b98c931aed07260e48ed30f9e13744078875216247bc427920f0f25266e56687c51a751e4e7b3811e83931e4c3a58eb91b15024627487010a921b9c048814d0696543433684d51f1e0b7439385cb00d23fa413f98990bf649cc1d4867f2861024609184e9142e3f9c0e48ecf0121048e0a081a9025a48f2048c091156e266c09141c983922aea7f3c6e709d23f9c84f90a321631d2c69f50a38f9e21d4907884f23de137408f874b1a75427e3a58d349fcf1e4c769cd731aee34e417796ef260a4ac23c9cde91caa1e4c7294ecf957a2886231855310ea47bc427920f15820676b8986bf0c6e06743a6480f8f9e21dc9428d3b1d9e34a23eac449002d0f5e9f291d8823f118c31b811f033b5c54995837b2495061617783051941004e4078013033a5abc3ef86df26ae4b442748a0f263a4c6c08b85190ece24345218a21015e149c26c94b9030906761ac819d09d20f5c19387d5028206a491a8df70e0a5054722d4b1232537de1ac834f20823f9a3eacd790a4e1f543e7812716362c26ae0885924d11f5643a920f0faa411c35f95052162047456143d789066274373812f1f92045c93483d730f60d641a78d791366214458480df07491bee37d8e451bee04748594e4595c21f145694df787123ae46cb46fb9cda37d437d8dc49613149c5848af724b24464b0c438985de56320cec389141e13a44fe87010a92474c007934d2f46239ca3c93710daa067433b923f1da637da009c01309ee05040d483890e8a1f7cbb193572a4a04946df94b12dad36fe1ac834f13660f821c4c1a91f925e8a009c0131b7e4d5c96887df022e0e245874dbfa6ae045c3ef88511af11f7e27487de824f149c3e7855109b22bda009c1271586049c8518d790a4e1f3c43a920f30f6004c35f8721aa0a04749218dd0802761ec27487050a92053426a853524d2511c390801302fe556c84f83a8824f15240938abb1c8a003c8e284e91b7e1afc36a8ed3216a2b7c492c92515ad42d63e28aae9da714d450783d709d257041c390b526d2162403f94129b7f14d46df84a29c8b62743738dbf822e49a41c4c52724b247bc43a855109b22ad20f5c1170d7e411a093c3d7024e07ac00784e9238a1f3c43a920f23de149c1c486bf2a0a04743a593e71b290e262938535272e128a0f5c3d7024e003c0f591c506b20c9c1c48dbf1f210e2608b95c31a720e2472241eb87ae049c00791c507ae049c0f58ed31b7f04746c78dbf0f26370a769c3591da507ae2a4853507ae049c007851f07de283c274811726d234e40f586d5093a162472290b588fa4aaa0f5d2691c89049e2748701313a1b9c08b9269216a05dc0c08127216e149ca8341278a9205341a5866d1f1e049c0f58fe8a16b045c38090b5216e21462938850a16f045c7228d38a16b15240a6834b1f1e069c06f8f989c8b23042708e430f263912851d0a30a4e1f3c43a91ef24b2045c08e989d21671d2c6cb50b1a7ce3742851ce6d1cce37d43c9c2ef0f2542869cb989ca13f152406f846f13aa28242e290f8a133187c32f50958116519a29ec53d2925423eb108156a11314449444c7f8e0a13dc3008c7f0e4e1adcba890869d4b02342449758951f43f43f0920f25a647bc1ac9265151e3a94176832903ae09d2843c08b108d4206439913d21fa350283ccc63308e30b283acadf02522a6253ac2ed14e941c6b22950115bd414e19d8c06a0a30ce419d8c2ca0930be465350418662350281dcc9519420be46c7503784763c4a818c1410a92535c94a8022a02f4b4c9079016a05303bc0114fd58e5e3f52811d1b324b1407ec5d889aa02f1bac75281d70651402e17d9590a0130bbc1768a9a8dd705ec39c83350dd64962802c7052a291b7637e86dca0033fa416f4ffd8a72528a375c1170dd53f3e39c8fce82e7050c03e817287e70c8c1f94ff18a72499a7f4c4d50b9261027f0d2830e4d3f665f382ed18653f56176921a9fa756246e14fcfafda09cc63f4fc7a7e637ca2b8c4f7035205047f997a3247a0ad4a3393530e461c0c38385710ae6623a7bac72f02f60cd47ba4fc58b4a182a45bc725116e1ca27e1d6eb17fd3f068d0808f1f813ede2d08fb49f4b3044c238a789f470b94c224fa195062a24543949f14f5383e29c8a0d064a) (ReplayFast.packedGroup 6 0x53c46fe41298252334cb268cba8beb05e4b2285f51bce37b426c845f2fa621cc43a91ef109e483c0c5971507fa5b6a2fac12904e90f262b883c918e230cc7ec8c4f0672136482b43c982a60f243c98c348ae302342ff94751d490f2660796eb0dfa3f5419c88e5256a2f7493084d90aa62f6c22a808d0bfe337c5ef42ef833a055c1e482ee8a071b9c4cd43c987923f1c73643c99bd205e409489f482af04b4274815731150bbe6168c6318ca41447ea857117c1049e009811f033a0f2417781270a0617d464990748beb59142fa8a3515c117d680491e88a07180c8e84127824e324c58d8adf2c9a2bd2093d6452102049a177c19d05de31c4267cc33107a2a1a177c815033a140c2fa82ef186a29ec4a28941099d0bbe1778a74902b06748e88603102a1f3c43f89d9106a5efc61949d9833a4744301881509ba1bcc28185f505de4ad461a481594fe13647d045f5a46629ec93d8a888a07067499043c98026047c0ce862d249a0f220c2c1850be90f261e48179102a27646fa8ad90e5e140a4ecc2ef25022c3a40ad87723d237d2316ca8320f231920cec9fd23a6067454c94b1199a4e0436a91fa833b0d648e98814823f004c08f8d250c5a2b2c0ce48318a4e3b4234ccd3f30d234b20cecdf718120d6462989d92702173ca5881450e0a13a441888b70d32067460649d9a702051438284e913b2556c2de82e10a2a119a418cccd0d7e022c42394e5022e30343ff883098a7149c62d8bfd18a62f5c1b1882b106648a493085531216118c6068fc31da6383c4ac804c98a7022c6294c5b983a31ac63492a51a75314e6068bfd0a4e13a40ce8e0f18a6154c485845125723b4a629c87324523f0c6074699809a5cb462d8c1717ba314cc1b866f0d313b4e62892a5184d3b3e6118c111faa2f52722c351264242ea0cec5270339383e62d8c29254a305a6fbcdf7181a0514380854709d2383c7f482e105be0cbc139835f1f1620aa707c4e90116211c08b8811199937de1ac88148d6b04ac35a483190ea242c6014699906220cc45492610d32242c22e8c49009a314a6f4c8db1be937266c792211b8936fe6e198691be535c66b88ac12a0204d4a968dd09ae359145618135268e54b4be24d258026047c54c4cc1983a3ae45424c9d9d72305a64ac32f2cbd047e373899b023d1426399817b0a4e14ec284835c992754049a383371bf92b36c50949a823f004c316811f15970cccc5e411f981a1b9c08f8a850f8e2a04934989d14fe045ca85890a823f30243e78875241e213c8f784dd09d21b9c08f852721423012316cacb1aee35cc296862c87932c341e48df285c72aecbbf8179026a0b8c93f499ba63e266a565c013180d2a661ac81bd2f452a2e08b8a41a9363da48f784af114928de26c94da946b5fc43e747b788c6488a1e4c2ef23d101860d681410a5e5c7433287b709de15243829477296247e49e4912b024a40c41e48f9900c249f416f4a218dce0c9a3dbc12d0f6d28769ab8117101d0ace19882b32a5261324d4c7df1af1266e373812d290e3f24a36803f0e45214658d8eb91ba11bae27486e7025a1baca434721807e1c9a375cfc91e4d048e1c684a4802724fc00940918dce4e6c16d92b68027004c048812326ae045c40786eb2c360dd43b4854906b22aec0a081a9246a1bec4ee88508dd74d5c08b83390dd61c82428c34f13951c86390935706721bf408b88511ff2325493149939c1e278a428d58915951c869ab811726e61c8433d8ad9101f0cd4375c5270e72624c92c467b8672478c9c54123824619ec2a48141035248d437d8359064e06a43b48359066a603a33dcac102462aec3c982c30cf6552c3e28ad08247048c3758abb15821e4e3978527066a1b6cc498f4507a6237a375c7930a4e1bacaa58a9905da2672375c7930a4e0ce4373835902f61ce49c5989311be496496981170dd60c54ab683288f270ce41618b0d24f615c42fa467b961a19ec93d8ad88123024400946cf865e0b82048d5b3012110ee28881772d090246048843b26ae045c19a86cf097910ee390843a8e974d5cb0d80490dbe14dc8e8948d0e461c0c37f8a370b4a528ca21472189d24e3a21dd357022e0cd425e82e385de34e2048c0910876370c39c833505c510ee19a843b0d7e228c46c883506ba1b3e17d8d26887710ec259c705239d10ee19a843b1b1e1ce41714091b0f60244c218df281230cd429f852d0e5e611c0bd8571030a0d74048921d105620b408b84b310c647bc907989d0d9e29041fe8de88ae314b4373835923a21bcc9fe88df23de405a27fc70509d2468c4d4415789a6474206cc0d902ad12f6545809088771bf419c82ef308e498c08b811d26ae370a171c11d05f6024690e835d097a12b49934013927e024400987452ec635e49ab961b00920b8c0a081a9246a39146df42e3a6ae045c4288ac280270244009854906b213fc21d832705c605040d492350ae21beea58969f232515c60d48df685c713a450b86fb0e0a35e44c9874b15861c8435f82e305f60c1464e42e3829a15247f484d5072a48cc19782e32b8e14440d380cb01be15c23a5c7050c021c9c35f8ac30e431f3c43a920f0e4110ee048801309fe10ecc3d8a1702461d2c1368793208248cc8048d408f2714ec58d8ae102f61ccc19890092562142695f882d106a12a48f7920f0a12)) (q (ReplayFast.packedGroup 6 0x1af436a82ed1bf21b6c2a884af241a0f4c3f046d584ea333a35ec5270026142421a812d15de13ac19686bd311604cc906913d10e6154426c8de3151e3922284c01315de10d44a98c3118da1f1460f874b17a60bb495f850909b21b5462b474b8026149c21a832d0d7a313426c984a8a7b120c8aa44b5a27a14f425a920c8e431514387946a8dab013462646bd811a04b4275947506fd1a6626c97d2886b004c21a8abe899f3ae46e74435886a0bbcad98490897b1c349ed86770ce61cecaf38647276248fc97a86bd2bbd10d621a81d305de12f40098f94897b004c55f8a4b1a7912b64d5977a865b004c6bd84bd065a0bbc24880130a4e0cd41af86d118150cb625e832d099e0bbc293849109d60d640d483352e120d7cc258ff304e220ac41984ad04a248a493090110ee21a3c2a9467f802631bc6fd98691b9d18b639d97930e1a0514275913b26e64eb433f86d9132512f60098d7b00260cb425e8eeb02f60bbc29385f92b420f222fcc333181517d600791c4897b0cb426785f526e612f42fc44cf865a18b49b984cf05dd193e0a081a902dd133e00984cf0f8a34f2316c32d0c5a06a4bd1462d865a180e0a081a9248117e60098c611cd237c42968b3a8beb004c2678d3d002661a460544cf802634aa25ec01307924b04c5e432d865a10d617784350f9e21cc89e92510793004c605432d85de0cb421a80131d7234aa196c2ef00260cb41e48abe865b004c19682ef086a1f3c4398875104247bc90784bd2b6639c225ec01309223dd46c044918026360a21ac013157d0f2637685370a4e1f3c43a91ef24b2045c20c8ec909460dec26185270f9e21d48f79259022e21fc41a80132bd2355c6448d8d19ca3d841b18d6302aa27541dc8d6c87130c8c3268490865b0cb40098d3d029a3eac1a591c50a3a1d0c0d380df0d0a171c7c7432d85de004c1618f9514962afa159c11d05650bbe0098d7485c73c64b2e42818e020f2437386d50e02003cbca4013802614bc4c841858a56495a08fc52f23ee5ee43ba84810fe5043629791a51592571c08682de809320ac416885323de10d2009c013023e0b8c27485370dbe4d5cb0d929926360dd402481850e0a4e3c66683c9277252cc1404185a6ae045c0c282ef0fbe133c40e89e906710bbe9ab81170dbe0bbc9b994850fbe0cb45eb833912b261144a14339ac360dd4788432d8fbe4d5c08b8c2318222f5419c86fd05da498a177c359037a0d642fc91be830b4d5c08b86df030a4dcca4287df20760bbcbc183892c360dd49ab811709d21b7c98d8537253237d452191db0c9e14ac97a8f411cad0616177878906b206f4b0d83750d161d2c2fc81852e8e6002177d61b06ea253478842e3823e004c17782e3097a0cb49ab4571879e279225ed3570fbe045c4078c0e85c70b8c4d48c07097a0d643ef97770e0a3f3a25ed35726d2586c1ba80490ab646d436f853709d2571c3ef870506b2590a196c11710610bbe009811f05c60bbc1969357022e12f4267c33b148112f629387df26ae045c25e8d3b1b2e526c8f7882d10ea60dc2a9890b194e11746f394051bdd12f62939357022e476a196c7df26ae045c4078c230f8a30d2177c7df26ae045c177832d09674fcc69c438982f243d493142ef985a306c7d18c6485c761ec17191d326e60bbc9ab811707124d1c9c4852723b62b821c4c745065e0cdc19d8cda85df4d5c08b9373143a30d41c48a8885c761ec603937305c5055e3808cd502ae13ca0cec6bf2545055e1e48794824f13dc373812d1f92521c0b594910e41047e0098359023e0674093815705de12cc25e84cf18fe149c368964506760d7469682f91915133e46d8d76897b055c0ce8359097a31fc293814502f213a426788dd06ba34bc17c8c8c899f1c1419797c505c232347f482f91d4d12f60ce8d7889670bbc009811f024e055c0ce8571096618b4269891d022e133a259c4b309a612f42fa891c8ae3047c17781270ae2180c316c62d2c8a1a62316d03b30ee35da301c4e90c021c9c35f92050d3112ce6bc8d2f0966180c17c88ba8ae3004c08f819d024e0bbc0ab832d0c06350429390fd05ca476c89e811710e615c42a884d91b59180e8f48d408beb37d473681170a5a476a267c33b14821bcc19d81791b7e14b48ea93fc897b134c2938603123a045c8ed949b1bce47bc26c88a48967149c0bc88dd06ba34bc1729048865b37d4c348dc485df004c08f812705de055c60384b30e0a05141618153033a13a41ac832706a631fc25e909706b20cbc1708bd317fa3fa417c8e9d04ce0cb225ec79318420be45f344b7802e1514a8644b3833a303a1e4c4e90dc612da177c013024e047c0ce82ef002609b46079321181a149c767872f17ae2662177cc1b185a318c9528c6482af06740ab82ef09661afc6b881790792481419d8b0d1b8604d417d927e87935e041e442ef833a055c25986bf05de12f46068b9911ae498409444bd8a4e2a2461192a718e10bbe60d8a8318ca047417d90530979055e0ab82ef099e5914a80907130d22b42267c4cf15a661a457044cf826a44b4a968d96879337145878ecd1cd90bbebc18dbf1eee3b346e441578c5a055c2678fa5254a2ffa0abca891846402c61a4127b0f6049a094c7cf14ed049e009811f033a049c0968fc9290e285c1bd815705de15c41e485f50252) (q (ReplayFast.packedGroup 6 0x74c53b43c987920f4e0098aba8793060c44f887f106a17e21c4c6bf025e0dfe29a916e865b40fcafe42b7887a1a120c2c34d217504e61838c74802761f415b8491002501263b383888027060c19682b7061204e40098049030a0dfc6b3817b23ca19844578be904be3e7a1bfc139002601240c28183065a0adc184936d022e1bb4934840b087d01260c182b70612004c09c936d025e045c376848b12de139429780490d9a359c2958be303624e6c2b983e1065e408a196c2b7092204e4009848b030a35fa15bc773002604e45618185865a0dfa024c32d0791004e009852f2f71004e15b801300920f4c0c14049856e1244009813909ca06c48f68d2e80270adc2488183030a199415b83090276122c09c84e50a5e004c21a873b207e155c89d881d08a211dc3f986bf0fae14ac407873b023a060c27183092f264ba4333832f0cd21c6c1ae8c4909720122407c359069a604485347d7aeda311a21ac183030a199415b811d061210d4205c4e3250a102c9a185d718a110d609d8d670a5604743eb84350311061633282b7023a060c09d848b102a203c0c248158cca0adc0c184e30276122c09c84e50a5e155c23b873b056634ecbc992e90cce0cbc3348c5518963174295983d291506160c184e3061231ac6b381790309199609c84e50362344a15bcaaf0cca205415b8a76902b19940c1813b091604e4272852f00262054561873b207e44ec3f986bf103a5eac53f481d83060bf44dd4665955e122c0c182fd103a2af455a81b10cca1144a0d84e50a5e1b0c42b8ab8903b04e427281b123da2b0a40ac48b1579203e90c8c088ff71274854471b86ba44c438d47c58352272a29ec0c10a791eee0d490948b070d642c147b58b1a1ed23cac34b16710a2e016828a8f27025c4a4467f847619fa3c7c6911d291dd692d81828ee71e3c0c14771840e5d221cdc26f07351d2e479818289db00ac2764567880a159a38cd32303051ad627586b48dab227c0c140138e22004a1ccc37307311af675a9060899b081c3dd416d899a05b234cc4e310c119fe04b897c8ce362ac0c140d1813a03420e7c06d039d0ab62ec82ac827304e487b462ba5c6060a284c2f11a8112d6ae082b524d11246c158182886b05e460740e18046038446843e7886219c209cc48b02710ade19d818305fa461432b8fbd022e20bc25791a5110257b209cc1b70271089e17882fd182104ee27293548273060c21a813b056e2c4c57d852d036205ec39996f9150a12d4978913d10425b6cb728333044e483409c94ba856f06c4315813b8362124409d8ac0844f060cbe097ab105a1afc8f79397234904ee24884350a120a340c19701105a62acb7c8821227a1ccc0bd852d14ee2adc19984b52db64834a5d8637056e04e6c28831707ce04e409d822701a514260c1852d0ff64c1c55744918362060c248818306125c04284466186121764af4840b105d10d621a8abd086a06c4315c1832eda302221ac1b1086a2b040c18491aeda303221ac491086917e6c558ab0886b10d453b44adb0220d72248c5f9092212b22fcc1830612570493481170d7e1ffc284c82d06c512b60c1976d180512460c183090bae102c21fc82f06c5102e440954525ee1c621e9d76d17f90f2637690f70a5e13942a1873b1e1a493c89d83230cc2517c30f819b0f010cb68fb86ed1e1a104cb654183865a0f240c180132a7a34f215bc52d0166102cbfb4183856e0f4c36680130306302a21ac3332e0225420c1c183056e0f4c0098d811efe2afcb8087e124a10f4e15b801307a6360c21a843f181510d60098d63056e122c00981831b0255ec6bd43d38306004c1968d8111b6302a196c93f056d060e15b84e526aa060c15b8013065a360c1bfc6ed2d964db409785331e1a5ee4a6c432d865a0dfc0c18013157e302c6c18d631a564ba42958c9486ff060c00993af1b05060e19682b700260f4c0c1837e87a70adc36682b7065a004c1e98335157e302c6b18179261a14ac3f091ef030606221e9c3d30ed214fc15b8533002635ec6b181b10c562f8c29586871ada355c337930907ca05ec39c886687a74e7c15b4183822e4db48eb8abe80230ea4008818286ff004c19a98a918150cb668c82b685df56246f842b7856e0bba176c4d91bc505860b08588856f0cb41ac801309223e5421a82ed035235bc4fe84eb0a4e193c08b812524b247bc43a855109b25b5c15b8a1885db10d4275849106fe14241e982ec86ff0d64248834d002610d4196937306fe27f4256437f802605ec2488f950a4e19fca77837e892310d40a2832d092206a4a9285f913fa1c341a5866d07c117e621a8491035213ac0a288230026203c6c144918026302c00985f9086a12440a282c302a61af409687731b02355c36d86988d7b004c2fc843509d6124435e870d0a8e05ec0a28527101220c408b9087200209cc695829f05f252fc66746bd802610d4161852702a61af4a788d828923004c1968359092227f44d584bc892310d49b984eb028a149c36a94f109211b562938013183e31bc407899d022e0be40b8808b17c91af60098c6d0f2631ba1bfc01318621f1460f42ed8026149c404837f0daa0bb417c8d9286ff20c408b8527086a0cb4009808b02e251d4099837f241a44f4439855109b2378c3e28da887a714240098aef0a4e10d40a988091a0e) (ReplayFast.packedGroup 6 0x10fe02f8061087e0b3a08fc7050dbe047a22bcd4b0cde351a21fc013127e311429981530026122c61f97b923ee1e2461b848108ee310461c92eb187510e617490a4821b054c18190f080c30184c3c810d1a4d101e1398edc872f0d140d7899685e3045c823410d80c261e46bb810d00be0184c3c888509d20474408929e821b017c03098790219046eaa388ce821b1d046bb406180be0184167811b037204340c1c0131a9d0436297818317c61c142778013021a506c6a3410d829a04742a18153085a3e6422c86bf0219060e0d9852f1f621b341e48be30026060c6ff941b1c02115c2034183a8361384397852d0026060c6eb8e0d29fa18dc3ce418389c21cbc009866f10aa0e5c6ea94550a024f12030c05f037201840098da71c6a38cc363811d0ffe22f43e493ec80c3004c6a6942b1a9d017e0308183087210fc60381ab028213ac17883452b523c6402f893685df39ac1778dc0889b562469c443f80c2060c167443980c22aec0c1cf9f0872060a21ac6f50cde10d41cb844c887357ec009932d180110d637a853f0bae215c1cb943a8793004c6a5418394ee02c4190818280c30184243422793ba290cac489c2835b004c4e9958913710186113806115760b3c60381ab068a09744cb4061879201840dc81ad17f906e60098d2280c301840d68c0d0372302c7288117139d06e60dc83e930ad06b60a286f928ee40ca030c0131802004c6a78061036606b4166c0131a9906b60d682cd065e48dc8af43c981625cac53b4227844e0bc669c8d792b12349a167c0131a91089e11396dd05672b0c1598ab0859b1b1c0e942b3ab122aba113c013044e0acc6128c452b12304a159c34f0026340c0bb8d511a62614c691422780262b1c56a958915e1074e29692d88367004c6a8418383663fca08dc013180102c655980138306004c058815306b2046c0de87468237089c08d41958e1e26ba08dc2cd00260acc0ca811b03a634e208dc01313422694058818309c60c2437b83310ce23dcc08d871b105a20bc08b8d770d7e47bc44084191ec235546af979d019e35ca0cac195090d0b361ac8195064a0b32024d31509ce4f0402442cd830627ac05842cb9d7234ba0cac22705660654058818300265db40e98c06856702c4248843484f31afc9ca4195832a089e0c180b106124c2c36a41958026065469c87450162060c27183090dee0acc09b867106621c6c415882f1026220494282cb059e04cc13c9418832b004c69c80b10306138c18486f7026e19c4198882b105e204c4409285059e0b340999419040e097c0588013030625ac08d8cc682eb561421d41338dee0bc438e40b1879204cc9b9817501621b5443a91ef0a4e0f2492c8117027202c436a8873227a065487e8875241e47bc41084b91a7e604433a4175879204cc9b980b10daa21cc89e819521fa21d490791ef1042060c113830702ea322a113c0b1032a060c26d97f2832b02c436a887523de149c92c81170792065409c83c9032a0514113832f01621b54439922903065b9c25c8c0f0e1a0b84b1684eb1fd1089e1e4819501621b5443a91ef0a4e496408b818309b612e495f830702722f4a0cac0b10e9612e45ff4175866619d2099c0b10daa21d40ba813323de149c1e49397027105d605881830daa21fc41a8a970eea31e209cc4eb210d04ce05886d510ea47bc439913d0a4e12e41e4835902ea43f41138195231a4e2492c920d027215cc08b8133011605c426297b4844f02c436a8873227a05d487e8875241e47bc41084b9032a463433a8d94832b02c425c98110e3105d605886d510fe20d40c184b9044e12b209cc6d510fe20d40c1871906ba0c1c64740b1879205d404580b10272155c0ca82d5828a20da0cac013096502c60c180b105fa10e2058c3c9027202c42ab4175830605d41838013190905d63158138816302c419d817903061bd493196fb022e4d22058c33b11b605e40c18013147a28fc6e18fbd230a5bec25781170d7e13ac058926b1ca904e61e48493087e155c21a8139028a1c349d0872b09d6421c19981170a8e05e41ac835f105620b441091ef03124cac295862d00260ccc9d0817504e60b7416f82d50be6357a09cc4bd002605e40c1833306be20ac89e8195095e321409c8d72897b004c4fe8359134612f2303c4610d85124e3038013087e155c6bb83c9028a124c04588368927060c009833305863214183849306b910fe21f85568c0f181c21a4609811a60c2303c6070aae004c6bb870d001e004c0c18d2728c24bb2303c5570306004cbbf953d1b1e4bb46f9443faa7a10fa2abc013180e12e625c85570d92060a2fccfd31be5155e25c8769079205040d492350a12004c4d191928a13005c06f8cf91425064ea92819289730f2425c85091dd61b5443a91ef0a4e0f2492c811703061d2c43b888109b606a49ce8d3328fa31ec18385dd257e1c7419786f3154d142625c83c90a1217e42ab832f01de26cc3e245f983524c422b9c74b1b2d142682086d510fe20d40c1850906b9155e38c8d2e85b70b6c30444b9879212e4775843482c31d0c287872b09d604b40b044b9802634e41e4818305e206a47f2443f802634e221cc0131a4d10d60098d7888171cbc46143d38cde10e21e4c18307921b241e943c7878e181a1e4c3c900260d640c881bd00b2060a1e4c3c91586)))) (q (q (ReplayFast.packedGroup 6 0x63429987d8831b06340c28b2114be2dcc09a93d116dd06eeb1f905e831b061408e93c716d6493c29987bd031a1b4c37081cd123e23a448a891a831b4f1c8528b6f14be0bdc5b0418583760614590835321760ccc5b141858376047439d8b6b09e214cc4148763030a5e4cb4e85c50319061652b818483770474afd8b6a823b0474c3e8b6a831b186c15b411d9fe6047422681bb16590476226811d16d62dc45b68b670c6e434c248818d04663abcb7788cd227a518c5b784af0a1e14743a19169310e16b42d590cf208643042ec85d7147112beb9f8b60831b198c0c690d2889b2c847f98b63023a06f45b38a5f095e2f24bb69251178e1f84226945c895f2dc4b77951924a112463808eec88b330e431b8c42889b483c35f97ac887f086482f44399ace0d0419a8c38872f06ec7f9411d823a10e421f8bb1165e2f241cb8bca887f2d9c5b88a5f16422dcca2c95192ddd10e621c8a6d17622cbc5e48bcb0a524fcc96488c91a7623348978bc688734a745b8418d831a2d645d8863d179106360c68f9f0c762ed20c6c63929c104760c6862f08722f0c5d78b2d023a2f1221cce671ca6317c73283978a524b247b8418d831a434a055c0ab23010c86852904330e20824b1f8efc831b2f0cbe38bae82930014496411d895e5bba030d38b067e1f8a010c02100bf0bbc6934021804206b40a4815300be04747c8855b00c203e47f9406184663cec0c6823321a61d7c11d8060831b5d5482182350641046e7f790371f390086010811b30f2349a08dc02100260bbc6cf4021835a05240a9805f023a3e44177818d087200842ad8eaf046609a41cb81312b86076c08890432ab2074454f86e30936331c31c909921a500860c6805f0292054c0d6811d1f220bbc2ad823304d20e5c09881db02220084821843f211900860a99369035e142401082d702350e5e1198041008e0e5c79d443984de06321cbd043047608d4869832182be41da0c6c05f029206b408e8f9105de3abc11980131c4e38a4296942b0e5e38941908e230c72230c86988d72eaa198c3ed90430a6a283c32f90990c4205dc83b823503190c86009832109d2448c21c8dd8864332bc17f90a485df47dc08290f6823717e4736402182a64da409880210a5a0b5c24882ef09c6046a116c22d000906b602f8321035a053c0dc4321864206b41b5839721ee345c0a489231fc910fe14b81d1198e2f84664817924150e5e02f814906420e5c0a981ad0f1212441b58fe487af19bc6b441ad835a017a1cbc4e5035a0dac68943218642017a113c233029e0caa0a4c43f1a4e12f421f805f046613840da839709ee052422693c929c6354cb938c84829312f4134843f09c20e5c25e81b500be08cc7a482270e6213dc0a48ee10a7e24440e8903505ce277c1b2940319e641121cbc4bd04d212f427083d71d0a10fc0a4839719e611646ba45439aa6076c023816a88b31bd4a1088e11aaa116464243d78a86138425e843f0292017c17782690466604c275853f03a240b4afc83d703b5150e25e84e10a86241425e84e10a863a1402f823304de10fc1cb8ee10c1e0d94679904521b2074454f8cb91989150e21f82ef00be12f4270814904d208cc7709813206a074429fd589194114ae7af8f908a033d747f9444d887e11340a444ef89d64f947d4838289c310fc55d44bd859e10fec3c843e897312e4589863d15f512e631c863b15fd12be96488cc8927124c31c863b1c29124e716863d1c2110fec3e80b0864308cc1924149829235e20d9c4f70dbe3b646788a60828703048c9813f028621320d6c23306550526c3c81b2821b016c0d24061aaca410a02fc487021a017c0308149035a349c21f84af0642064424984b39a2e34b2190c3211a5912beb978d2a89273a8c1ab90ba835b06b4030810d30f2054c24987891aed124e02f8061021a0524c3c811d032233cc4918492835b017c030810d029261e40bc8ecd11721fdc3ee88d911461afc6ba84e9253e5d1a0a4c10d30f235e2086c05f00c206cc08682cf0026348c0d68013023e05246a74493826a05e488b87c309f24e0a0a4c153035a14bc27781791d9a22e419787dd11b2052445141ad8026348c08e8341026a05e4009911709f2442437a8d4c82931afc56495c70292617a086c05f00c2004c0d9810d1b3e376408e81ac821b004c0868493095e045c08e93571b4912be0bc8013035a377c299940f12ae5ee423b8d3b1ba612046eb8dd50a564c2442e8188892705e400992811b0e5984766410d826a004c086978b1b450436009811d021a06b46ee84e32cc21f0a030c48704c601821eed7611e3207d20d6c179035a50b43e9932a80c30b3c02f849330f201820d6c34320c50186030811f036602c429980131efe62fc70981b725ba4d6c41f84af1c0e387498492c307b901860d98061096606b484894a08967503c009895715aa2bac36e84770cde2b9a030c01300c2361c6d1813d2f1512bec5f8e2a80c306cc009958900c112b61438eba8927017c24984ad2dba10fc56044ad80be124cb6e8ac2892706cc21f818288b3220438f443fa5925be2030cad5317e377202fc05f00c210fc22c8d2700be018421f8459090e221468b8321214a0bfc181825d19891246181895e88b31164272989717f911660a987891f3e116427298971815116619083032149) (ReplayFast.packedGroup 6 0x2d41fc81c120ee18640f2821b20be07fc77e80bb81ea3cec24580ba8437015c2d086a921aa02d41fc91ad1f6a3d5c1d591af1002200c8a787af097a3cec20e90c1006e167c1c041e5a0ee4354639822304323bf482f837d2c823cec3fa841d0fd606fc86041c1a08603940e0821b04463bc20e0c0572086039493a8f5721aa3bf401584c91e76462c3d6878d038207fc44b905e838331ccb19843e81cb015c86a80b507f208cc12982431e7641dc2458619017761fc25e4057a1aa02d486980bb01ca015c83b823903c9015e11990d307f20f9c10e8e912d82455c8a590cf0ada162c2d8905f2182467c86b83711eae015c33a81c10d1a16d4309962f0bc21fd444188690d8218fa1f3d0d3208608ec0f2c0f51e75039605d823321aa434c05a83f91dfa03941f3907704723cec50890cf0b1a1a341ff867103c90ffe50890cf2296105410890c920be0ed426643e79dfa434c30980b507f2455c82f86b7219e1634346820703ca0f9c79d8027014e0ffa35bd15720be02d41fc8a11043e3cec8a58027084a03c47ab8097016e1eb43c685f92c650f9e20a80e721920f9c7ab45f383aa0a34852829d051e0a6c86b908d1f2216e635b975081cb434c05d9043046e41dc11d823301c9079677e81e521810396b3f8f3a8177435486980b507f202ec86787b5112a1ff407285f31dfa1b2482f86cb20ee46bcb1b8f57013216e2365c21d047a19d463946c9a2ae41dc8d7862d81d23d5a2f9c0e521aa02d41fc87b511361ebc44c914f112a45b439b90c10be621f482f45f3816a0fe41089157229641dc1258f3b0132009c05e40e5a1aa02d41fc87b511361ebc44a87fd2086039483b91af1eae12f42dcc0e71e7512f6018918e81cb02d41fc87b511321fb482184ed1dfa22548b6868d0c2612f482f820130c658cc0728f3a897b410c2768efd016a0fe410b91c311163cec27091488177434c86a80b507f212f450885a71e7616e477e897320ee026405d96368b73284479d80b507f2009c2dc821f22ae08f482f85f918e516e6c4090768b37289c05e44bda08602d486984bd1dfa03d479d803107f2086c0748f57012e02f43d687ed30e2618a25ed0430b3243542dc8f3b0b36417c821802b235a3d5c8c587ad0fda12f4c3145b98b324354264907709c6417c2cdc05303fe16e47d981e689c746b47ab91af10021fb425e895a899309045a640bb8176200a1ffcf57012e58cc1ead4af016d02ee3d780ba85170f541ff4247804e025cba99797016d0796bd08737099212c205ac53f05163bf405a824d023a3cec79c90c909c60eac2cd90c12296087c10890cf0786417a01ac745043e316492a8b2303be452c1d5828d0e221b8402390c121ae00d47c8411d8b5a093415290d51de6096450880fd20ee039c0fd8211219e432430c8f5720be1a441f340b59dfa0a2c8218f392192047479d848b048e433c0f283ab016a43042cf862c848f3bf479c90c9023a3cec145848b20860ed42f986c7218216ac12341e58d5216847da908b20be41dc1be90d524be097c3cc411d9e72432477e904300560a2c12980e71eae01440f283ab023a433c33c83db00ea01142d5879f01920a9443780a121aa1e3c83b411d9eae4324145811d0d52497c86a911308622eb42318bb883cb0a2c79c90c91dfa04740f28ba308c62e9c354826d0cf22cfa363c02b2c9e13b2271d15b218210041d88ba285170a2c8698f3b1e72138a361c0ed1fe51a8e82f8675840a4292338c20f214917e610190a489c7138c86443ff8d4617e2145d0d301fa039c07a90c91eae3bf41458ef30496284483b90cf0b1a1a4c1da86cb20be08448a590c107b60ffc5d1428b9dfa410c0908233046e41dc050914101924354022828b218103960728f5680e71e8c03946698d264322258c68d2c6904868218efd0962430425e8efd0056256c3f787f10f4a21c433485a50b5e433c86b8121214919a677e9457075601d4028862181ce3d5a258d0431dfa0ec41ff84bd138102d679d8efd0b560eac05a8247a0863bf41198235054a41dc86a862124ea422c1238f570d16433c33c85930b6a5d4caca85e2816b3cec2459043004e02d43d687ed0f4613b486786691eae46b4258905e8cd3410c79d84bd2ea519962d6824d2d81198604b85f28c7708f4a11459b849a122c1bd83ab21920f6c31686a9043e49542cd973d2de61b8486b462d88024542315c3af070117e62de822110f517ce1d784010ae716448a8448b8132025c24590768aaf3ce486441e5876a0ec486781e5218114fe07f8ff289c7100c5b344e18416429225ec209214912be1be905e8923087410f832c891749d47ab444d83fe31ca08ec11d16d606c47f943d7adfa2e8419f8b8686632d8c1988b6086a32d8c199c33516e50cb6bd090ce856f599c5b9418d9c7238fc2308e4e830b0f5c6bc411d823a122c5b5411faeda297a08ec11d030a06343bb85332f720adc1998e45023e0cb41a881352fb10d465378a6d14d229cc53392eb08c229ac23b90c8865b296459a8b31065a0cd439c830923bd0cce15b85332f72493c36f8533207e433c196833314da5db45e3433386665db45b74333b00629ba196cb2f1662175c59442b78a665ee45328b27065a2e8415b972f023e2e7a196c533249e1b7c5ca8b9d065a2e7a15bc35116ea42ea0c6c11d16d6)) (q (ReplayFast.packedGroup 6 0x5961d783b11df5057e041858305fe2bb2072c7a3114102f60f981f10ad6001c0ef40b78c521e0205ac16902ca135204bd67d03b6077c3728722812b08cc11540738b4e45ca02bca2f0855013e13a8b48806f0f2c8fb40038006034a01ac3ab0725007602b80730d42186c00e8665049a16b477e865f006a433c01b81fb040e077c82f80072c7900de02b80730d42007412685ad0c36197c01a90cf0cca3bf405a83f9006e3cec2458027009e417c0298095082643241da80b72f2e01d204ac0b507f2015c039801d049a199477e86a10b5a186c32f8035219e013c145905e806b16f401a40378cca3bf41fc841d1422096486090cf042212442c8802d0e6e417c85288391082210c02985b70f21007602b8321208601cc02b80b507f2007477e809520ee03d479d8031046a12f43d687ed21da06fc2c990c1219e088c1e88798803b410c03980b507f201b401b905f012e432400e907701ca3cec11a84bd0f52158c05e40e580a600ac1fc841d2182167c1d8902f070102f63618f56803b01cc02b80b51d5e072c1219275045e057c8a38f571e760074054843f0b4216f4a1e85e6812f410c03980b507f2104c20b90c11e76167c04a9077046a12f4ab79538812b5ba40394037a08600ac036805700e602d42e3885f07da025494581f50432433c852889720ee086c11a8f3b006e21043f797dd0b3a0a6c14790d71f2246a4846409580e6015c2e3885f0d4202d420b869f08d23cec7ab8fb7087d01ce02b8073219e025c155809703f6025405a805721a601cc86780e51e760fe4013820720be588c8ab8f5720ee08e41ff915d2c75025e04a80b500ae434c03990cf01ca025c77e963f043a417c2db8103084a16cc8a58973046641dc30b91830c59025e03990cf017a417c05a805721a6039479d802707f2091c7ab8097037602da123c057016a434c03990cf01ca3cec013809507f218ec83b83ff03771eb43c6887c817b02d402b90d300e6433c0728f3b012a0fe410896231eae091c1da8556812b01cc86780572086025433c82010375025605a805721a601cc86780e51e7600c411d83f930c61fbc3d784bd017a41dc04a868881cb039433882ab9dfa58fc35140e583ca0394821824b07f2013c82f82ab219201dc85242ab87f21054145c8e3218101de02985b70ee20ed4446888f112245b441d87a52c721cdc03b82c721823e4484682ab27c9013e03685c7042207d48a5804f21825e8439b802d205d039605d90770c2e08dc0728efd2c7e417c100963f20be16dc05d9077046e185c8c1862081cb16341fc84ed0fde1fc4420889d0e6e190c8608693082a4322039d0d300ae02d435285bd00e6417c0728f3b06e20f5462c828b00ae07ec2d384c920ee08e404c80b507f2009c2cd43d586e20c8402b4371816a015c039905f01ca3cec2de86a521a60dc482185a7043e3164264907707aa0a2e77e828b07a210921eac0b507f2014c01383d50f5a0ffa264c23d0c4e3c6a1ffc099047202f21eac3ab0f465d321b8c0b500ae01cc82f80e51e7616f435290d307f208ec01898630fde1ebc25e80bd20ee025c8938f5708821552072d0d314220c845089043017641dc11b85bd0d4a039c7ab85630fd2256c0df8efd2182088c1e88fc48177189c445407380ae16f435280b51d5e0864b3481f500d2019c675856d0d0a0fb4237928a80af02d41fc90d500ae02ec3328efd00e6433c072905f040e0dc479d848b004e0f54b2043718b6a3bf41fc8417083a432486097a10d22164447b873681cb01cc86780570176199412680b507f2084412c914b1e764304bd0848b0ae501ce02b80bb0cca3bf42d6824d21aa02d41fc8a11043e3cec0ef914b0916009c02390c11f22039483b807320be014c0e1c10b0fea17e4b20410b83860dc441d878b22fa042c86b9143211901ce05d8057049a16b410f81df008e3e443328efd14223cec013848b0d5202d41fc91ad1f6a3d5c1d58051214a02dc0aa80730f59039605d8057049a16b410f893c8177015c86a80b5208602ec1ff90cf01ca417c2648f5724ea41dc11a8f3b082e107401b90c92182210434883af112223d2264d04307fe433c072905f0402015c86a80b507f258cc3fa87ab107600dc79d848b006202da01bc59307f2105c20e90c9218200dc31540e5a1aa0ffc86790430b2602ec02b80b507f2039483b82351e76105c20e90c9218200dc1d78381107221bc3c7862081cb0ffc867904301ca015c86a92751eae08bc8a38f3b087e085cb2e85cb089e040c864843109c22d0221fd0cf016a0fe477e8679048e0ed4bd0841321910ffe05d904300ae435405a83f907fe417c21f9077046a3cec20b841d219243040f2859f006e07fc02983b12c2a58ba21fc0b500ae410c05d83ff20be43541fc92751eae10fc79d848b006202dc3d6878d30e258ca21fc22f00ad0ffe2d086a921aa0fe48d68fb51eae0eac44b9077046a027479d8417083a43248608431006e167c1c088390f6607040f2c0f51df9070602880d28177410c0e090cf03ca02ec83b43e7897a55bc84140bb80ae086c77e90d50c3202d41fc80ba843702d41fc84ed0fde1ebc42084bd0e6e086a0f2d043038203940f280568437430420e8f3a83cb410c8678593016a0fe4117815f1e76025401880bd0f5a1fb427090ec8383410c072805721aa) (q (ReplayFast.packedGroup 6 0x41dc00690d501e243240738f3b0916009c1be9043049a077c8a5804721823e4420081c2801b010c2d08efd20e607cc34e85f9088206341ba800d12ba3b6a120c0430b4209a482f8efd1eae090486a8f39219217e42188053008659043fc87a50f72038c06983b1013a122c860907711663cea120c0430b4209a43cc81f3222a098c15241f38b7a217a0f3c0430f3e1e848b6883b03ce15841c083f9054a422c119856320ed038e021974d00ea3cec0158259208502f61fc83b500a6010c43e88e30ff243043d2841d2e9a3cea031c21122e215d42d6824d00c609bc32f4063842209340c780bd22e216b40ef8047001209648a5806301c6194421b40e3888603b47f8916501c504860b2812083c7186c8db4163a3ea3d92084c54704c6058c0f1810903e6143c28e856b2131042608493da837f171c30d86832cd2217c13193c7037e11bc331421b9c56004c5e342159c76390c72984531cc1063630d85bd0f321a1422289828243430c77c83b3217903de71b818c8177051cb10409786ee0de43ea405d87a2182c02e90cc80e76324789404380e6010c8ab9043008601cc04b80f70b8e02ec12e826b00ae471a05dd0d3008603dc05d8f3b0476048207bc26900e6086486790d300860074009826d085e4354346801d002609048a380e701fa3d5c864844b0862386a04bc0730086249c86990d501ee025c10a90cf0d1a09bc643421580e6010c757967b04de086c131842a83cb08ec79d40f7803a004c04b8c7c80cf08541ff404380ce010c34590d31d5e01cc10883ff08d2433a033c0f704d2019a090c01d0026608207bd07721a6410c11b8067012e098c6394097a08607940394067a0ee434c821823700860074009807319b2096c03390d52c7e031c07e81212191019e11b868d0d1e433c86480f709c63bf2021c04304d2019a021c07300ce09941378043190e098c04b43ff8b4e0f2610d967a812f4294a6f90cf041e3bf4b6083ff0b6261bc68d4043a1a641dc137823304723cec50880431d66025c852986f1af5099603390772086434c11b807304ca0794643426584ca31cc0f2d0a50412082c0f2406780e6019c108806721a641dc00e8013208608dcc1041e5a19e596477e406783ca01cc22685c72c7e07d40f9806900ce429477e801d00263abc2498cb107921242249cefd003a004c35286a7219e432410783b51952099c9a0444d83ca41dc00e8013089a352a248c20f219d1136869801d0026113479d82392f91113650880fd0d5d079600e801320ee434c821823719b2096c852801d0026099c658820903c900b601680271e65086e2e1965700d2086a215c56b0ada59e40fa43c98b4e33aa084c70d1d9501de402878e80e701dc134807280ef434c00e801300e6042479d8077043a10aa03bc1091e76417c1e490cf21a601cc2268077219e434c234c6930aad01de8528efd003a004c0fd846920ee08f466c80b300ee155a234c01d002608e466c8261051511360848f3b003a004c8698073085710ac82141098792434c03980f5219e163482f81fb01ce3d5c23481090d261132084c5b70212178c83b888d017645b4b1990d488d33bf41da844d81fa43221e4c01d0026434c039821f20860f24217cf3b085708ecc1043c9a0be01cc073821f2086088c77e802b21a616640fd8f57079241dc05d85f321a90f2611b83c8882f1cecacd44158f661e7a1e4c5630fd2256a145c3c916d9091e01e973283ff144487d407383fe434c82f8f3b082e01cc1458415208610ac1318c732296091c2178639191510be79d801d04c631cc0598cbd1e72109220ac01d002608ec018986318e61fbc13187a5196232bc20a8efd01d2040c7ab879321911056029807508ca155a039c417003a004c0ff8f3b20be434c1458415089a32c42178efd00e6040c33490ce889b3cec869826318e608e4b409076885f009c00e8013196232bc659842f087e1e7c3d087ab1076159c860914b046608f483b80990ac602e47ab846301e2432220ac28b082e007400981ff1e76417c86990430476618c63987ef0f4a098c659842f082a10fe029974c885f007400983ab303a10ba145c417003a004c0ff8f3b21a60a2c821826704de33648a580b32fd632aa215c01d002631f2145c23b0515105e82f85f9082b14fc77e40738b4e5d5c039860f12e6432486a83d120ee1a3c45590c087ff5b0474885b10e450f561908762875f1bb48b543718a1e22d2190c50f28990aae288948e848f1d7c3708a9283ff091c0ff80bb0482434c86a80e701fa3d5c864914708621a3c2258d6a83ff091c07380fd01ea434c82f90771eae432477e81ff04c60aac8218a112296433c2c682070d265e8408442ab846e11320ffd05f003a004c07a8efd21a607fc821824b1d660aac66c875f092507fe0ff8c7c858f32c40098b4485570fe482f8a112296433c86088e303c9091e12380bb0482007486a801301ce03f41378f572192451c218844b1a8d091e1238a11003a433c00980f504de3bf43388c7c8517099c6394247848e09948699077208608dc7784247803a434c83b9043002608dcbe4422f9a9208ae0098b6a8437019c67541e382c61df20dfc5c72c4659a40fa83470e1a01a43bf85190c4640920ddc5bd0d0e1a0c3848625283a45d20b4c5b30096078413081e282cb059485f83b51ded) (ReplayFast.packedGroup 6 0x10de02a81b51d160bbc21b83490282069406f801713460f8221bc055061a0bbc62f82a7086d0c36137830c88870bd4856430d80aa06d42968733061a48ec2008639262234ea21bc055036a14b4177863913a223541b28269115209d42ec86970cce1e0c2699240861b015417782a71ae614b44e888cd227a518c69c42a7836a111a091c5351f750426bcf88c280ab0c3402a831d169901561868b71061a297c137805480eb139c091405580aa0c341778075126624d45e38b311782525c26e852511ae16a49308bb30a9e153422e8ba914aa3d1c5dd40758e6601541868075080d02de0848b2a80eb14948fe84010d7e18f431c8bb1125e24c45978535086e295202ac30d14be0c3405b8b708053580c9ba979d2832056c34c85d1005201544368074816f0c342218b6f13fa1ccc18e84070a4a02dc20085ef06ce18f45b0891716ce0a9c785444385de110c5e38bc1292e149442d95ba888b14a44b040b78a4a1ccc0be8401251e001419780b688871ccc2038525080218e45b6440785de2daa186c31d061a101c54e4437825e45ba203c26f063a0c346738407086e13743e7887523de483c2218987130a346c5fc8a550b524a449f38d0f06ff045c35f837e88870c7467387cf10ee4a14359887523de13742968733272a4a4420086bf022e110c671897101de16a452a837f19b910de186843688872fdcb7f8bf3096a14d425d8bf0880f0c741868ce719ca10dc3e7887523de483c4398821268e526c08b832f02f20644296831d05de1ccc9f3840119c653e43a786bf0c6e0c642038cdc886f0c74243430d886e0c34560443784de10da220c0df13aa13440d24437861a0bbc55d8abf0e6614b42008639157910c631c840193f25f7a186c40104de3604218836b061a0d24606443186d60ffc6c0953f061b0c7405b8269085e5ff48dd97e50dde0c343aa8780885f0014808442da8c634fa20acc6918665e7462742a78a6a0a9a200c40104de1052215d4631a79105615f83c91af50afebef8875241e47bc43988210a5a0c740bd93950e6654dc94886bf0e9a08e408b831904e60afc1b582692d023f2a200c26f08ea0f8c20084b506d60d9418e80b7000a57bc80882a92ffa5e1cbf242a7871e1bbc24f84a7054e5ce2209c5352fdd10061778d5e82ab12ec0aa92a123d50ffe1778d7687c70bbc6ba43c9a94e1f3a1d8d2151bc50e06119832886fb119c43540b7a10a02da1bcc73302f6218a1bbccb505e6377a16ec6df19990b460098d44854b0c7c5e64265979a004c718425d87c6109a129c2fd2df5090e9ff94731bb9090670b938b1ba9075601881d483e718e431e8c5483cf1ce418b41e380262d7a0e1c9f1002624a20e0d75d15a20bac56f41bf909a10920ddc153110e0bcc6ee405994fa0164576418dae5e2cca0b1c4571aa1042e085966f1bc1047e1a08c0082175984085411d95ca12d4571410b867e309204bc11f012d042625a8b2881cf1bdc9d940e5854e0b72071c01314be60d45b040d59b5236ec1c28c9881a70dec427920f2e2902f690a8dec813b004c5b3409780262c82038c01316e5018e0098b6e80af3b542ef8fde80a3004c5b8404380262d82016c01314bd009e0098b36803b004c5b240038d86000c00682711dfa3ce4864801d219e0ed47ab80510006010c119824d208619e4276967701c5007600e90d51dfa000c00682710086094c0138f3a803b3ce4001800d0b7a010c3cc90730c36168404b801d002606ec34287012e06445430e899502c5009e02185a11d5e090c1269077079212bc82140038d86003477e801d00263d5c001905f0432433c01390d51e72432434883b5086238148898e1a804f000c82f8219219e08448218efd00563d5c02881fb0086186c2e381e30d0a10b40169077013a009c86483b500ea59cc3cf402d8486015a013c01d01fa3cec006802c80073bf47ab805103f6018c867802721aa58cc79c87f921921e943dc83b50862000c03a40279eae3bf40218027219201c4b00907680e30ed42db8051008644fc16880bd0ff23cec08e87a5208600ac03a4027804e3d5a031cefd1eae01440fd800d043e410c01580d32192018c86a84312c661fe43d287b900e203540a98ff3032206f2031cf570086018c06990c91dfa087c821802b0086168402881fb001a00740168f3b04a60a9420e90c10762079c03a40d3843e410c021800d003a03f479d802d00c75ba483b402d802608d4c10400d84de003402182692dd241dc01691ad00c6410c33c80e704c63cec11a8c72805b010cb749077005a3bf40698671219d034e134800d1d5e010c2d083c8805b3bf400682691eae034c86a802d219e014408490c9076a1e3c07280e2821309a41318c73001a034c86a801d008603f479d80b3021232346438c8108de594a016c051008616847da83ab112e41dc04e802d219210c40718415038100b604e83ab0086168402880fd07963cec860802d2ea61e7c3d087fd003a46bc11982350166410c08581df008e3e42069c269001a06fc021405387561832006c26f20be09a400690cf1dfa014c07890c9040e02f46438c8508c63202029cefd040e014c7ab802721920ed407187870f3d009e02180fd1e76122c77e820700a6010c43e82d10ff20eacbd087b90826034c216848c801b09a477e905f00a6010c2d0824124ea))))) (q (q (q (ReplayFast.packedGroup 6 0xc7426d824304ff2e4c68280651869090e3998525086248ec5fd411d979e347c7388c6f07920c3c58c410b80a20154085811d048623948f994171bba2e7c99d8c40823b38cc6f0923b1889015602a8051023a34ec13f831d06121ccc69e86f509b616a418b949705462334914876b1a6e34d43338504862f0c742928aa119fa1a04091986119f50c262928ae11a0a37ec34086390bfa379a13fc60315a9047602a80510a4a047418e826904fe0c2445f8d7a86132c54153c1410356490213fc27f2716237c9079497114d09fe13f84db114e525c4698881118e323213fc52519a2347c58c86390d0249bc725411d8a4a0144153827f00aa1ccc028852506120cfc37e938b2036237c90796ef0c060472184c5251c66580c65b427f8a4a014413f82a7843622fc717427f80aa014413f833f2b56135c26d87bb15d909fe7198af104ef136c2d48e1709b61ccc091817480b738bcb478b9c80ab014402a805b1a760f245b0405b89ba5f4c43988752452483c9c594971afd015602a8d31063a335a02ac05100aa1374be98873245233a202ac31d09ba5f4c439922927163542028c05100ae0152028c0510a06016a0c3c4dd14bd016e02a801300b62dc4016801309ba5f4c439913d24a22c8203dc01314da60e469d405b80a2061c02a8359065201540098b7100a2016c0a68f8f0e02151c12f80e680b70154009802d30722d82028c055002601445b7405580f6016c281805484571b6ca6d418782821c04375405580aa01ea0bac5251f19058638685eb263e4e82073c4e91fd102ce31c80b308c6102203dd1d300f501d62d28375022e151c3c285bd22ea0f3c1e580752802578489380d7223502263738c9680f701446a64055a3a60152032d4db10e621d489e920f28c6525c69d405785de08aa028c05705de0144115405785de1c4402d8d4900a3019402b805080cb1c4402d8d4f00af019402b85250e22016cbef887f106a01ecc55801316c22c84404812d060e04e459b407b80260a9c590406580ae004c29297df10ea21fc907883500f662ac92186bf1202010c7c7834b20321c340a0854709d63de47f483c503da0d2c8f0827f0e1a05042a384eb02c25a747cc80892892019421e83a480f75f7c43f883500ae1c4402d98ab065201647c7870d029a004c2a3825f1fd2139c52f80130a4a2cdc3e58b6480b3004c531833106120d7202bc71100b62d8c02b871100b6061c66c97df00b2054c03d86db065e295c38683e30efd01ee292873324764e54200812308b2099c61f405999b2149439984012fbe21d48f795370e224e5435f82ef037a21cc29d807b00b2097c5ec87cb186e49a422c8c39187e100c1fe84891d0e0de202bc71100b62d8c388818700ae054c29297df10e621d48f7929102f6062c0178821272a1afc3998401051a039c19798510b1e0c5a073c52523de13ac21d88ca80af1c4402d805701ce0d2c69840e780ae1c4429297df10ea47bc9ca86bf00b6061c66c80e7029a3e3c12f827702ea069a13bd6231f55039e388805b15aa5f7c43a91ef2522045c292817b0316483c43987330802061c66c853b04be327c44387cb1ba657046ea96ef08060ff469d837909123a8202bc53b0a4a5f7c43982d110ea47bc948817b031600bc43b92851102208440993950d8a1b0439984010e22016c1618057065e0c6cc28831704ee185c04c8ab326ea506417b893901cd0b461b9848f06f1015e388805b156605ecbef887523de21dc9428881272a1afc388805b030e33649ba941905ee173c036825f05a25994076805718f90b462928175034e131c26986f10efd05d628e8174854f197450a42a38a4a525c22e954c830f016c1c040818a0e0b4203dc191030d016e18e805500f6339c5a6831d054e016c4c3898530b22fe202dc26f054e0c74177805b063a1ccc296939508023eec2888535054626b202dc97f13022fd40968349054606ac0a091cd2b5206941ff851100b6020467f8fbb09ea31cc17a8c7712250e6618e8ce4854f0c74672826f02f21504296831d036a0a9c22184db025a227cbbe947d02d621cc43a887718e6183c63b806d23de483c44086b31d123f7c0c5861526ee34044bc8cfb0b524e54a668465077a1b04362809b0731110e0da831d05de33fc096977d28fa31cc3078c7708850f8e287872d1f7647f203dc05500f60f8c5288a53088e6164636444780f60f8c2238df9179a0bbc734805528c604f419e913d1ed221cc08b977d146e39221f1c3e300f62dc21ffc145068e06ac8e6808107fd0f8e02a807b07c606d41b28c0d0282069493b80e913150f8e22383e300f6136ca6d8873085b44f421643ff83561e521f1c3ff00f701ec5b7826f00f601541f18e8b054e0c3c2268a4714922954633444d836a3a2c296949711ae49842a68c0b0692050491a81a52b521a0406d8a191436008a187c73302f64bc42268d3b1cb204f419e89db061e3da2226c17b0e664bc42969497119a235c89e926128c615344f088fc87c70f8c03dc05500f6101c09685250e6647f420086bf0c7a13ac9358b66886f15345c4430f8d7e045c970407b84de01540da807b061b0504920407b886e136c3998055036a0c3429682ef088e04b4275807b2efa3e0c308844d0dee4ddc18788bd0d7e483c93581f30e99113669d8c270c7217f2223c2a700a9) (ReplayFast.packedGroup 6 0x14417780551af1018602a80a500c20154177831d014e317c68a8bbf06820424585817d1cc65c8c0e988df0246483c03c417d85de029c02a80610212140c585410985de2efc2968c5f02fa0d0418e8d152afe445c46487e1022e398c8f7989d2fee394a053c31d00c201541778b6b0a5a121c4e888cd2592301a052c2ef045d01e6b928e5280c3015420382ef00aa0b3c02a82ef1ae60c7402a848705de018402a807916d5018618e8055090e015417781af00c22daa03cc40b119a48a49c58d751a725104c398d6880c30bbc20588cd1e3a48a49c58d39029a1c14170985f05520182038c35f10561b4489e922909f613e4b59405580aa01c40c18b7080e301540288071014a01e473a8e73025a029a03cc07900aa59aa053c1b5314a5df41569332814b140c0384079854e01c602a8d7d00aa01446c2805500e201e405282a5031a29c2052d389181901c6028807900aa0c74673854900e22f4473a8b1b0a4e05ec44f887510ee06bc8f788810d663d840c48e5f022e12d42098e4d0f965e7423285d719a637f49ef9007201e05341a28195098a0f1a038cb710e72014456087cf10e648a40388d81284e61cc1b0407980aa0c74673805100f22f4458d85270dce1374a5c817b1ec206241788e5e80f30154c3d80719a7e409c5b84061b16a069202ac0710516029c038806100aa0c7403c807b0e5e1494a78831718ce10048fe812303e501e60528078814f01c4145831d00e2018402a852529e261ec0538c67062e0afc59740a780e20c746718055068a05340308071063a61ec397852502121374be98875241e45340d781a5014e0012084c345203214944818b11080247f425c8389035e0b5a05bd2350a124b6a052c367199a0aa48024079a3f20ad4666407180aa61ec030852500e2004ca038b6e80e3015403880a500f101ee0d5931080f301c4030872f00aa149402894f100f2310426d941723fa16a4091843880f31cbc6a6941723fa0cbc7dd81a9246d01c60308071063a01e43978525157e100431c8a9c80f3018402a852509ba5f4c43a920f229a18c4319949710e648a48f79363063a1cbc161828d07321b04a13866b00f22d32038cab30652018402a852509ba5f4c43a920f229a18c4319862f10e648a443b86b323de4d8c39782c3051a01c436094270cd62d8c03cc82109ba149429d82d102f604743a783190232071403c407189ba16a470984b50a6a031c70397e904be38741c28cb280c3018402a8051179601c403d8f2b162901ee0288061179601c40098e2f063a0c3c68e407180a201840098e2f063a347415f8e7080c30144038807b00c102ce5ae810b155901eec3d805480c30154028806100f60ca4052c1b5262101ee030831d04ee38ca030c7330a4a018418e807b155a10c458c407b89ba16a49b197d310ea21dc90786b3250a525c68f8b5d1a22047425a853509763432030cba11c662bc426d87cf272a16a408e88771c2e1acc94284b50a6a12ec705405580a20154038806106b201ec052850304350296292940680c301540288071066a0294030852529e2004c33d8b25123e2484c478a62814b149426e984a80c3018419a852529e21ccc0098b2516621bf426d901b0b5202da030c3350e66004c33d8b913066180c531405bab7621d48f78acc80ab0154292805b014a02cc0308d3b0a060424a788b2e82134e24b478a8480c302cc18e828d0a0614940308309292e235c930810929e22c92084d3890f9e29ea030d38b11be483ca4b93f300c22c7a059c0b31a76140c19f810919de29b2084c5252716237c907914d25a647bc19f831d02f65a3c0f38aa9047254da059c503063a1494059810914c62d4426e94970b520a8c46b8b8b171a498406f9115086d042618e80b302120f245584109863a2a8426e86e7023a16a41788cfc81671ccc29286fd27160cfc80d88df241e4774a4b96ef0d7e02ccc2e8a5c81675a3c5528aa308fa3f0445340a580a202940598c6b1a7617bc2818b1481670c7428180b3166a2e4c2f78a7281671ccc0858a89155a042457040a5863a01440598bcb1a3a2934527830f014a2c52187c17b0e6613749789363023a07ac72d40b3816606ac0934243822e0476a8597d281670c74292805101662d74539949709ba235c2d482a324c22edc5de854d07da49b45d540b3863a01440bd85490e6614940858aad118618e405988d7160206bc3ed86e709d210ec507853521324042085c17b0a4a13741e487cf0b524d8c43a8d110d7e47bc178818880b7014402a810b1a76016c2818aea82170474399852502160f5c5c394730dfa237c80d920f172a5bbc25a8b968217090c085850315a9042e0bd852509ba1f3c2d4887502163752121c28d00c314949c588df241e453419f817b25a6079c30b91ef0fca0184b4787330a7656ac2dd818b031212a422e8099005e5fec42587c107d504765d0811d0a062bc208ec17b1c5e149426e87cf0b5221d470b810ba3de4cf4c4e405580aa0144292810b063a0474121830f117e34ea18bcb5927122fda187c4db063a1ccc29285a92ad20c241519497119a235c91492612e46509c2a68c291856199c1ad8c2686132d449c48bee8487090c184938b11be239490791f3292e2f1c99d8c66861330c49c48b9084872fe49c48b5a823b0c7408e84db04fe090c91d8c6a8487)) (q (ReplayFast.packedGroup 6 0x5ebc2938137037608965888a23162506ee0ae804901020d2447397af0a4e06ec2a688771102089458b82eb298d08960ae804901020d244738a23157d06ee5798a2315e9058e5838a23160904de69d8adf15ba2b5cc0692ee81c701242fa808081232bf40488afe8137026c23180e281372bec22e8af8812f13743e78877250a04da040c0971d72020402481b8812f004c5598081812e3ae402480970102026c69740d988f2058c268814701b1058e06f9235211d05760248aae826f53f4698409bad1e348204bc09700920aca04bc0490101024626d954d25dd02060d7834500eb09a44cb404980ea025c02482d10102014412f81ba809302449d7804904ce0202024c0750122004c04b80810162265429b850900a21bb43af865b0cb218bc3e7887911523d948cd814d0a92004c326974f00924e6c261809b1c5e38cc7058fb90d2a199c51481628137149c0098d4d060a48ac0f686ce8123014404b808105a205ec3e78875241e21cc26e82330a4e14ec0c6868b03061cccc0a811d27ce00bc3a68ead0b2a0aec30a83fd0136407c32140758102025c03a809105a21b84028801326ae586c27482cf022e04bc1ba8137141637848bf8cb703ae0fcc17882150d7227fc2b791a1072504de009968f1a61024603a80812c2e15240a687052c360224048810d8b4a15c203ac2d100ea61ec04080970f9e21dc94284dd00261b9c130810d1bbe0ddc65a968f026e057471a806f09e63822086c7cf10ea483c43984dd00a2149c0098733302a04743a68117313a351429d82c280eb025c168810d030605ec3e78875241e21cc41084dd0102025c02885270e6660549f3811d0e9a02bc35f81170c5e13a4422989d0946129428682410e020b340e6827330a20c64197822504b6075c03a8726859b137408e81170f9e21d490793e70d7e0a42120d2290a76004c12082c39d5a0ff415d410d812e004c6a7814d05a2152438287cf10ea483c26e93e7023a1afc08b84e9011218d42528277313a4032040c10d059e025c0098cd906120b443e7887505ae014416691ef0026020416142cd8a6a120c0c182cd228e59fc4498426859b004c66c85350f9e21d48f784dd059a04749ca95370e66045c35f82b9094e1cd481e4309a3a60432121c4d90485043608682d105ae004c04b8cd904da1f3c43a91ef0a4e004c0bd8f610312045c18495c11a890c262938013060b31f46a187cb1a99043616887cf10ea47bc08682d105ae004c04b8cd9060a18040448308860b025c0098cd905a20c14184c7cf10ea47bc43992290a4e004c0bd8f61031262841204305812e0b443e78873104215240a6870509d2039c80082e104e60cbc00998511a9d0bc6370873d0e7e0854a3881d91fc10b5e028818d8a9614fc00140918dc2468c38293a10a6e586c25b808901220e3c2f8876703190b4604b80b0859f1cec15142c39ec238520ddd0a503761dea160d86f21490afe1a28a06857b09cc14842bb8a5a0de215cc5250801058e345816282bf07ec0af421580a257da0ddc305037503de07b8214844f014411341ad80a206b215ac58d096100de01b915a855b13d430442a9a6e63aa2152c05112d90a8e028919c8523014415e427780a20b0212ac051057508e602882b88437014419541f380a20c920f3c051064d074e0289864838b014412a41c380a23aba0cac90902610636028856882fb051437d4123840e3cba08fc5e92cf502462748090822b101432240e5851a0a42071c455160501268cd8048819f014408b86e70581025e0288cac80b35bdc028c2ef00b2014418f822e80b301449b98051063e045400980e501c6025c198811f00c6136c39d8059105620cc41092612e1a154437685372bce114427d84f90a46033c94c8a01062a070c1398f4a80b362ac02c411fa3a6038a04bc0e500a2038c08a8013275e27f4091809681c701449b980e281cb047c0724071867601c2072c051063e045400980e50662038c1af91d300c6136cc2585230a6e20bc0be84b509ce297c4ba8b8a81cb039408a801330f6025e04b806281cb038c3868051063e04540a6834b26260394031841902fb004c0be883324c20a2c4858b6482fb004c8e4836281c7014408a801302fa2dbc9ab811730f6038c0098a731726137446040e38e72038a0bec01306660d7ca378b72822b014408a831f16c505860028ff68247014418f86e10e020584bda4115822a047e9b98050821b05ec293810c822b048c293817b022a047c3e7887523de062408b80510a6e1bb425184c5063e354478686a127b5047e08f811502f6048c028831f0646336447d8af115da0e6c26d83b715ce23c4572411582f6048c2938051063e0c8c66c811f15661f3cb47887523de3d840c58189015e045c02886ed1d920dd429b831f1a9a34c46a2922b23361944241853d121a104c1c8832f05560fbc08a89f28247014418f828b024605ec2938051063e047c55987cf10ea47bc0c481170a6e1bb4764837b10ee353423292850d6612eca4e412382f6149c028831f15661f3c43a91ef0312045c20c8d42823f014418f852702f62acc3e7887523de04369ac818882131cec1be40a7828204349e540559bb2004c5c7405180aa099c02840a5a14e1af40fe904480ab01541944079866a047a030cf290476408202ac26f00a30bbc02a8d7700c2) (q (ReplayFast.packedGroup 6 0x16c059817b1b022c243998d5701aa1ccc1fc85271aae1364a6d811d10e621d408b882123de483c14895371f021d32059d1d311ce003cb9f870109d202ccb6391ff03f241b41979479141e06740b5c1b50e0e2a2c0b5419d8d7e1ad4507801702522554026826922e904a60bd832f002e149c2a594bf27ce30bc46b92610a9a04a4c33827503c20d94c384129982a50bc61340b3a3a6239c197800f2e7e02cc9a38ac1268e2c245208117208e1afc4ed89248167474c473832f001e5cfc00b8527016e04dc3998b09016629fc53c8a7b0a9a209c957410ba6c6067408e405b84de016a06ac6bf09b205d202dc05b01aa39d47388b091c961364232838b0c7203961318d1e81ab016c9c480d480b7098c02d40b389ba04740f5936280b704a40d5821b09d2005c2a5810b19ce347402d80b30f7e06d490a80e529c63412085c1290356086c02d810b03762c240d241bb9ba206d413480e4834b1ccc0d28dcb036a28ac1b780e4834b149ca4b88d724c215346ad410b80b6042c58488508217042c73981a51636374423293a28217042c1878b148217149ca4b810b11ae602c57b405b8a4e3f24373989d00b649a408b8b1b15ee136408e41ab802e149c6358c7112b22feca4b83c911ae2a24930804d0a9a3142094d3890251058e0f487ce8253005c5f58129035606d400b8c0d02522ff4ac481ab0436149c0b1812503761afc92188d724c230245ff854d012d06ee29a84ef141e13a4934955905060a2438293c90aee1c9c111860a82c714d4277821b002e411cae092e70d7e0d5cab089cd02c506ae00b80b7026e0f2453b41299f92627408b938902521f7447f4129802e21fc09441a5a71239320d0d1a9199905f6607816faac251cc5ff4163802e149c60e8c2117da5e6c60a415da68e2b120adcadf25f6365209bc017150e3ae4610413181ea05aa066c0cd1bf1039e00b8c0c81c70cbc1a3934704562b7a06cc29d1eb5035600b8c0a81a30b2c56940b7802e3302058c0171bfa098c13f40979d0a300a03ec141035211c203ac45f2ba5005e03a8013132a00a40d4807d012e036400b80a78282529204bc603005101f603e8075051501f603e868100510246231845d13ee0134706407d816201f401481a9016e025c0458090812f00a40a081a9246a136c38880750a92149c009860f012e13ac327817324ba5da4068854f10ee2204053919313a6258ca4189ec81a311948328dd2816f00a403a8141002602dc275812501a20d2c38696ad0cda1f12068c4eb0a122654b6b40b7805206a497340b180521a0401480b1011601442a58002816300a4009807500fa1c4404b81a92665029e4eb937712c9025ebdd981d1c09021e0e681c704a901f603a80131a9a01f404380290e76025a04dc54d08ca176c208409783520504885870109ee1a0439491ff116d021e03e80750052004c04381c70b0a282c50194b1296e56244dc86e10429021e03a80131a9a01f40148075010e13dc0d49091069e029a043c141035248d42a4817c80fb00a403a81e71a1501d601481ab028201d41a481a501d2179203dd5eb1fad01d61378263005201d40d58141012e03a408180f5034a067c1b285110a3605fc84493e9016e160421184eb093a05ba03ac08700f601d401481ab0282025c03e808b011a07c4131860f0322086c6a98edf20ee417c82190cf0b6e0804068862c812f00a40d5809182821792043c2a7005101ee01481ab028226dc01480e9121d01d601481ab068a01ec03a4081829a0d142a484e90e0a448c024c0e705c100ee26d889f0d7e4d9c43b402981c600ec0148013012e00a4058403b809206e4014c26f00763ae402480e301020d24473826f007606bcad497af050600a4043843301be144428d8181034a49b426384d1089e1a240488dc715b65dca048c7cf10ee22040488d951b9a5e746d5409189ba024413c9446812316a46d940878052038c02481af01020d24ad4828304de00ec3e7887511ce1374bd78087013602446e38db115b605ec3998e83304d026e293853b1b9a36d40e0817b07ca3f347ed8e830626212a048d7af09ba021c22e81af069256a414187cf10ee4a14473800f0a96026c06a848d012256c40ad82f70d7e045c7e68fdb09ce128c16485112baa3eb2048c0911b6503567fa8fd1058a3f7204dcd8b012305ec0d0402980920204137803b0f9e21dc94280e30692239c0d78441002e00a46e38d3b138e56c40ad837f14a900a60d7808106921104024826f00761f3c43b888101c6239cbd780291b2a37346de81c12f3a11747ee847d1b5500a658487cf10ee4a144408875241e21cc1a488e7035e149c29d8091013656c4bce82f70d8a1b044df89bd1d0600a40bd8614813706bc1a4844110ee1acc473826901a9024643b92850d6621d48f78d931b124e5494885350975021e6de8db90b5236ba01dc081035e00ec06f8a3a8077012404083492f5e239c0ae80e30076149c00b809b026e0244098816302ba0124040834911ce5ebc293817b044a139c1a488e7035e56a4bd781a1120e2c5c52a82eb0dee0e3404393912fa2173c35f95b52b7a511a0d0c445095216a2098cd3b15be23bc56e403b835e02041a48441002e012447395a92f5e04dc93495c1070e139c23e9775026200ec1ec807f09a2068209bc0e302ba0124040834911ce) (ReplayFast.packedGroup 6 0x548e98064825327f41404127828a3c2416c411d8a4e23ac58a97a7153501960328e7c81cf061cbe940e58a2a556c3b340e389d645acaed97330705035682c8eef04124072055c0ab0461034e2f8923081a31b9c8e887230e0611fa067c1fd1dd1033652f830b16dd02f682590ad04123c0a027cf85002a013a05bc017004101d6224844b0746471a032c52516e10126382804880b7137409a87d12b750056032805b113e21d48f780151ec21db200ac05b002a3592032c00f1b02016e03a805b002e0194aba8bfc80eb016c00a806500a25f7c43a91ef2a6e14ec439873305720b0c066406580b6005c0078c0a80b7016c0a980d5001e005400b806500ea5f7caba923b032e1b6a03ac06500ea485469e40758e6605e46d992f104c633da032c06509b6047408b81b525cd01969c3873302f2259c72e92f101c9016e03280d5001e005c02d817900ea48540b18adc80eb2b3c2f78d9280cb4e1c06a800f12ce0194aba80d080cb133c58c402f84de0632007c01700ca3034032809723a6003ca3c86670e02005403a89fd292a02dc017922d039228b205bc0970e02474c0078075292a0194473832f2e7e005429397ff017a534c3f091ef02b602dc22a8dbd05a62c1a05ec09723a60194473832f19362b0205bcdb505a62bfa03ac065012e474c473832f001e5cfc00a80752d8e28948ff816a80eb4d1c29397ff16262bfc3db94d280cb025c00a91d3001e239cb9f870109d2005c05e806520da5b1c51286bf23fe07e403a89fd127600ba03ac1290256205a032c0bd0e66474c00794790cce239c197973f0e02005c2e98065292a02dc0678a7b11da29e49578157104a498403a40cf82f6005c2938eb90f9e56b460c89ef10e502de00b8c9d1501019605b801700ca1f1c64e40bda3a6239c19784e92a264f9c9b189e7119902c63a486bf022e034c252409781624e2404b8d848163039c04bc26f002a025c06793890162038c0da8127017a1f1c3bc8dca817b02f46db40b1802a025c067938909ba17bc05840cfa7121ccc0bd84e90a4e14ec0679527253e1afc9f3894726c6235c25484d924c2219471e83fb0aa5033e9c480cf026e038c0a887c71d0a06d409e8e4682a33a140da8e3d027b090c8fc413789ba3ae46e585a91b6d033e9c484e90dce3cac04480e309ba047408b80cf094a012ca2182632295038e58a87c71601033600b8c04812f00541378096816706d41f44075950201d453f4097802e02cc066809701c634ec08cd58918d5038e00b8c0f002e56240b792071851025e00b8c090166033475c8065002e025c26c85a91809025e00b8096819b005c60b8c1d184616a43f284d909ba304460a8e8514f102cec3d80b300ca06d409340b3802e1f3c439922902f9019600b8a810f8e2a1202dd5752476065c0ae402f850241b200fc34711cd005600a801f00b609bc26d94db10e644f4a3188770d66220443a91ef09d6042c9c487110a4e019401780b31a7637942eb846524b2045c9ef40b3836a538c0d58cd3244e3742032c1b509b6536c43b86b311021c4429a92ad025a09a49888a8d0d7e57040668d3b00da1c5c6f284652541016e00b8c0d003e13ac00a84db021500be93497750099007e137801509b6016ca6d8873003e00bc75c842d1a5a016c017801f268e0cbc09a801509b6536c43b928500ca139cae0838724d211f408b815880cb00546be84db29b621dc94286b310ea47bc29a85271ab202cca4d402f9582007e02d801509b6536c439913d28c621d490791ef104205ec00f83f90e6654dc0859575272a047415c802f01c61b0409b940d02323dec18c827304f620343d796e32e72019209bc02f0e6621d490791ef10e620840bd8f7b09fa0c6202dc01f002a005c02d8a87026e227c43b8881027a30cc8e58414827b005c6348535068e04f427395c1070e49a423e8117055e161c97c95af17cd04f644f8877250a1acc43a91ef002e31a40bd8527189e0624059c4650bae192c26d815480b7005426d8535002e02cc05b889f2aea2c2402d93948167005426d83f9272a047435f8117057a05ec293889f10ea47bc0c5920f10e620843998f7d0571007e00a84db01664e24a6d88771b0a4a1435984db0a6a1cccaba91fd1612047400f8ad31b9612ec6d640b3802a005c29380b3150e31a463884bf04d22f9a059c73309b614d400b801f016e227caba91fd1612016e08e887714f2305435992850975007e399817b0a9614d4293853b00a20034756889f05723fcc439862f020203cc12e4015802e016c0598015003e360458480d5001e5cfc0dd84d929b621cc89e842a81ab152c0288ff301fe003200fc01700b602cc60580158e02474c4fe800f19aa5254b9f80150d4a5b1a00accd50cee1c0450785470a6a035400a801f26d20544ae083a90c69035666a84e90502571c74640b380b602cc06a84eb002e06745288c6d1cde01340d58e491bf21364232813d067a12aa0cec4eb0a6a0674584810b09b206d40d581a503770ec46d441ab8a8e0514519870d29c63fa20d2d2ad26221afc9b189db05d9067600b852718ce254c0268c4d0a9a21d4907949704c62fe20acc159055e01b49f040d580b602cc06a819d034a2c5c75c8dcc834b2c246ab852709b2153408e936310e621d441091ef241e3e1c14c8d2a833b2c4475c8dc681ab)))) (q (q (ReplayFast.packedGroup 6 0x98c00a814f003e2d7c00b81970a010426131889281ef46a4ba886bb0ec901f669385332bf6624427881b72d223dfc96e855926b6114423b807d00262e145c18b7916fa2deca1a8b8080e70da4039404984c600541b5804881b30dac2af409784b63c8400a4089af523e9a00ac487169a004c66c8089001e13a400a8375012e1b7c29b80d900a24e34b76960f2112021c265861f250503665a6801319b202240078097002e3e7c3df81b30f11003e3ef800e802b121c044961b169a004c00a8cd881230ba4ace4089969a02245a680911f3e0362071d3730029036600994f919b102465a6801319b2007c2434089802e121a008c70d028a4e8400840699b3e0c0465740118e56008c044873b278e14dc275969d0e1a151c8e293db01b2447c33e8069152a0042034c73b0a6e1c349ed872b09d65a7401193c70112036430d875d0d7e151c88f81770efe0cbc8e282dd05de4dcc0348b63164202445e0825316fd02460268b670a4623745b7865716bd01a639d85370e1a4f6c39584eb2d3a008c9e3808901b2186c3ae86bf0a8e19f43bf832f238a0b7417780f7028a042416d8fe926e604540098d4926e614dc071801309d6290408b84a12db20f04048806918f904560098c3d182630ec6208bd90a4e117426d92f28213004c38693db0e5613acb4e8023278e1cec04480d90cfa199c8e282dd05de0e5409c8117009a042461e8c3b18723104a329469113d0426009877f065e29046a440d98d0a0e7406c40f78e56008c04493c705150366275913b0b123c5436c81f3141a278a044c73b278e4ebc08486470ce607cc32992f480fb36646d08da71b3a10d46d1402380463a1403e8023073e15dc2bc85750af617b4156407d89d6051401193c10a2a15d429b807d01121d841288d90811301f4011875709d6051475793c080fb13ac0a280232782145429b87450ec6142c75f83ab03e608cc127823f1d023a6430b81151d6e12740a284eb027a05c2033c01716bd01960b38ff280471c3c2bb814509d64dcc01181ed1036421a011c14509d61c84387857726e6008c03293c72bf606d400f826f25ce206c34385c91d5606146b9406589d6019c03e80650a6e4fdc25080230e1e051404494b301b102263b193eb024e0dc203ec0f90261019e01193730a6e05142bd857900ca13ac092808900ce01f2044c70f2d3a17149ed406780ce022406cc65b04e1022603385372662008c27581450e42123407b90c880cf008c7578023024a022429b806529660e0c3a885790af6191c16e826726621944033937301c6224c1df95fe811315e42bd864700ca051427593730a6e01f63b193e90a2a01f42e48353131d008e011937306d60d94044402385ba008c307826703e5008e9b98537028a1c3c03284eb0046171c2e284d501b204dc9658757023903660a284eb026e4fda011d3730a6e038c387814509d6036401192cb0ea6054426a854908ce59247498eb104163a7a0a8c02328ea04f607f92e6826b03041f8835480474dcc0a28125027a036438793730a6e038c0a2857b0af2019427593eb09aa17340f78023026a0e0c3ae8251296609c209ac5170a261d5c73c810301ea03a435792e501590366387814500ca13ac29b80d90eae04d49fb815109aa3a3c76081050d5e59520a8c14526e604f62e581378e1e15dc40d41358e1e03643ab81450af615e403284eb023a13541d38135024a1274011884d19e904d60a284eb0e1e03643ab811d09aa049c35782c7125603fca3a412f97b2004c58e41278206041499a411d8a263a3c08280f906a9036616e93730a6e038c0a2870f0ad6019427592cb070604949bd80d90af615e429b84d5074e008c426811d04a207ca08ec3f10eba0d5428e80f1015a08fc0f94027804e31f206ccea71d863a5c75e829d0e29028e00b822e80d3073c780406799b2028c6398b5716aa2d6c5ae8b530a46117cc4440658a6e0514032405985f20bf45a3402f81b23d8a00fc269003e06bc1a28059132d007e017801f278e019c68b805104c601a48a595f901c341a47644089828a4b9c275812502e60f72034cf0f06d6098c0348c7316ba2c7c5ad834127a20c042fb96b728720a5c7cd40699e1e0dac7f28fa703a20a3c5a596b71639019e137826300a2007c29b88b11a2e0dac9e3806900ce0d9404440678a4e152c033408984c6014429b88b106d6089c040cffb1f4e0744b1840678f7e31cc040808900ce3e6c43a82a12a0901a61b2836b09d652a49738125028a01441718126803f005400f406798e602240338877110201a2059c0051985007e00f8b7080d3136ca75811c80cf005c5558deb17f101962758068803f09bc3a2826300ce007c3a2801516de0194bef40898f9e227c5554081adbe5d0c67b4067802a2d32032c875241e525c5b6405ba1a6079482140499f4e404411d8f1e803f007c04080670e0a007c8e786bf30f613a489189672a4e02cc024852502ea1cbc5398b35170a2d2c5d582ff00de016a024c4dd09b2299a00fc049003e019c032406982565eda033c745002901965b6806500ce18e45b98525229a235c930854d1d0a2d92033c263169901965b68263169a18e45b98525229a235c93095bb14bd012627487050dce022404380650a920d140a6941f30be0b8426a827d00d2012403384ff04ee04bc07040658e8a) (q (ReplayFast.packedGroup 6 0x5fac33286a9020e0f6c0d881a901b6004c00b8caf15d2380c037801a81b70e047ab90c9219e43043308f3a815309b40db8483038e131c268814b028e05040bd80db0cca1aa40c7804707be01440548efc818303040c08e2081af14d406b41278026005c71340d782de09b406b800b01b6120c0db879a81b716b40c4816281af09b406b80db0906071c8148127009600f40eb8425031e014413786a901da4acc1ed81a100260cb45b241a187b62d8c00b90c11fda15fc7014119802a079a071c5492b1e03860e39029024e012c21140918342497201dcb6d0516038400f8d3b012200ec07194ff1629038e1a190ab244255044e28b1326b22c4201dc03b1a520a2c07180e081230a2c0708017181100ee14580e1002e007c69d81190516038400f8d3b012200ec0f78009162907be048922100122c4a01dc28b01c2007c69d809103de4d5c01d954100122c4201dc28b01c24d5c00f8d3b01222c54738803b259507be14580e1003e34ec08b81ef067a29020f7c28b01c2007c69d8017023107b61199186802b098c00a41eb84665ff20f4c41700290796acd801483bf08cc79f41dd846635720edc2332cfd075e40f8014839f08ccb6041cd84664f920e5c2330c5107261199562838308cc44941bf8466537a0ddc2332d0106e61199140831f08cc0c741b78466452a0dac233228d06ce11991248357093400a41a584a200520cec249002906661228014832f092c00a4195849e00520c9c23d0029063611f80148187030c00a418b83ae00520c4c23303bd05f6119827082eb08cc114416f84ce00520b5c2610029058e32a801482c308cc33140c9846603220a7c23303e5052612f8014817f02fc00a411f8cb60052063c0c700290386c3c8d72818b047c393408984c602242d88e7b000e003400383968153433c8528f912f421ac2044c263011216b40ef914b008e3b22044c75f000f001c131805104de001415280892296063c0be408984c609bc00282a500120d94028836b002a053c0448163005e49744d881112b8e131c1ee408984c60024003836506d600540a780510eae0224114857d0ab6332c488408984c605ba003c99f06ca001c1b58263002a0144177967f015202243ab975b003e33cc0b04089811202a4088826300a257d41b58015005e053a054c2632cfe0144afa836506d600540a78a610eae0522044c26302ca030406280512bea04f41b58015029e02f4044836b00a20594060813d018a02f413195f5002a02a40a7400781c205941b58051027a001c78e95a9024d05961378004800f014409e836b000e3c7478240e186d6098c1b2894f06d601441b2816504c60054070814f02d60dac13180150abe0386131805122964d440704165ab52265c14140ef81de61e45b540efb0f200241348abb30f23214c3c80ef05e634e40d69879057e301a077c1ad2149039607780e4814f03bc053414381de064a093c0ef1099047e0779282823703bc0cc40bd81de0652042c0ef1ff901fe077807e80fb03bca00407381de1b5a030c0ef0ecd013e07792da809303bc2c4404191f2376c11b80608037059477c400984d206d47f980ef0082006c0da826f26e601f403980a7009e021413182a902ea007c0048143017a1d5c02440bda6e64b2c92e8a60810b4f1c63d87df17a620646444041808201ce0e681c7024e04b411c404f80362cda020c04104d2006c0da9879061a4c44027404181de09a40da987909d6029c00d804f0356007c0108b42803706d4020801b1519010600d826f03f606d4131854300e5006e07a801b03f606d413180150082046cc6182632d01010633281b500360db407a82631126010200dc1b504de098c0fd80510a86006c039c1fb00e6047c040c0bd0102082c1068ef481034ce481a401b81de098c0da81fb00a2150c09e8365002a02141f08131029e006c0404187885203f4210418581ea25a20bec3212b1505ee07781be82ef0b9c1808ddc82eb0a3401041738756182a0b7c55f002900be017816f053627220b7cfe305423e6a017c02f1ed9057609881e681ab43bc53040838106160c65940cf9d4e3a5c1478e9a80e703544bb8203019d01061b2826300e60052004c26306d6014402081db001207742b6815d045a00520b6c2631d890016020826300a23b141b58263002a00140aec36b02ba4042020c04101b3098c00a814f043502a68a28d60808302a4020815d00a2098c10d8b4f0512451470f40a982ba012204fc26301b20052020c15d04c6005405480d901de014409e826306ca28c4530891124e24704020812504363cf424d875304d2027c0b683dd220502a61b2816f04c6451c0ae8051002a086c3ac875302ea09a4114857d015205cc28f417584c659fa0b9d1031cfd05be131815d043614dc314875c82bb098c3318015029e1d5cabb805102ba0a24ba8800b2e6a35820aec263002a198c0a787570eb60574530416b8eae29820b1c263002a29840a7415d84ae4bfa0adc005200505667e58fa7046a3c7a0abcfa71fae0a5c80a413d827a0556009891682a3296c00a413d932a049e093813d04c600540a781cb038e0734530875706ca28c40a8902b20d608dc84941518396071c188413d824e04c6131821a824f049c4c681c7039a410c846828f30d9049e0e581cd1409047628795b6822b06e45af407d80fa) (ReplayFast.packedGroup 6 0x10148cc8f1e808f0bbc00381bd00a20ac402381111fae01540e480ba80ab00ec4d39014801713a4003803b00a21b7c29b961b2b8e45ac0ab4009801601c40058013010602dc275800925cd0086009830100d2136c077871317b1002e00990a50016020c05b8145001e008402a90d7053e3e444da90cf058232cc10780651df9015627580c08043002c852800f20860a6c0548f908017003c010854b002e1ddc85280550016435c9a98293053e1bfc84690ef1f21002e04890432e66557400584ac81230a3c14d852b21190156010854b002e1ddc27b90a5199a05140609043051e0a6c84680911f21008675790a50026008417787011b3e052c17382ff00aa2ba4666814509ee03047f498708153410c75790a50026020c0548021016e1c340a280b121ae0a746488d9f30e213c47f440b7826e361c64882f51b4502c685280831d5e051438691a920024234278828f00d23702054c0830026005c7f981671dfa0824659951d17b1029608e81aa810b1314a5640798a621572004c0ff02e2051409f8009010a01e4054408580a20a1c01d891100f3053c0ce4071800e01443c4815c80df127424c95c702ad018601d834d14ae3e4a003c007016201ba003c061000d01be0308ccd09ee014401d93530e464c7c37f806f136a0352037c03b00a205c4a2582850529018627b803b00c201bc391931f02e208846b0406f801202c2030c15d0dbe057403786ff00a2034c09e87230c0a17ec030808513c501be0ae84f70e4a1274b0d405797ce00b465a404f809e015c097802d01962a42035cee70416049a02cc05107064662019c0f52bfd001e003815c804705740b18753007601e48d4849702920bbc00a80330272168c0b791b922e647fc011846700e202940134033832a06340b185a300f200cc2e1821923721834c2d965d0d5a139c1d0849d07b100ce1778051007600540ae807902c646a40378745034a01ac019816100b20c040734033a15e41bc79880990c2e00cc3fd406f802602dc00b80e7289e015407095f280d706940b581fb007601e40ae81632352033c3ac801500d640d4857906f1e621664062849d2d9d01ae11191a90b46014409e803b01d6037c0a6811905be0b644c490ff023603b40cd806b223e0fd4037416382ba01e40d2803b00a239dc530416180760bbc02c80ee8257352400b8b6280df04ac0374139837a01ea03cc03b1ac2005401d80510b46058403c975b228a044c09c816f029201448dc80830c1e17042df8ea7231105868b1891082731d64011948109d605c409c965081bf037c5cf830314c903ae0758b9f05d62e1a019c0330b2e10148a9415f81b20992024c6e90db2008c02440c9802e004c6208ddd019227120a5ccaf00262d0a069c4f701a5051e0f2811f0641050e1038f96828306dc2124137826e0be417e82e5194504de0bb8cb305d6327a077c0ef195d049e102820f1dc504961d988910f4a10fa064caef18820cf46ee40a18142032208ec21f02f904560ee81968113005400686652bfd0016084826f002a00140b081152bfe09a4044411582ca03e465f410f8d261a44868406780b6076cc17405f836a072c6768174803f078c5bb400f80be0454007806717f9003e0048aaf003e34ac0878d2f001e2d7a087c01f1a564fcc1a08d21021e12ca00fc01f16be252c69040c5846a0f9a043c08701890466028813681d70bf4075409f813e025a053c1a9014d036e06d8130810f021c09e40a583f6029205ec13d0179020e041880a81df005c59e40eb80260b945c840e7973e005c71240e38aca3c92070c2fd05d6376400b8b8681bf004c17e82fb14dd020e146815f0105036e134800680bb169402e40d98e8a0462065c1790a4e615401d40c1aaba091c0b8407b80f63f9205dc01501631b7c0f340a99ac200ea03fc7e9210501e6488803a80e3591c03c802d181d015e58e802d1679013e1778be1195e00b602b804f06b2079c008803b28b600b202bc01316e601c402b405980260162027c04f008501d63a281e680df0494814404f866e00ec17291e6809b483c2318637016100ee06c8051022900a60e780028037006c014803b08de037c1f689d501ba0e8c03a86830182188c29a80e2807700a400d8686805300a4366801b0076013400980171c52013c0d690d4809f199c33785051c31013600d803b009a199c28282b6809b2dcc0148b6301761cbc00d803b0d9a00a405481c7009e01342688141029a27545b5852514be2da45b084dd08ba320a027c6cd16d61cbc36683510ede239493081e702fe060401d85250a9a3bfc027807f14cd013e0278002809b00ec06d80cb035246440cf923501be1a1c026806f21ca03ac0a140cb8076032c43980e681971cbc914876f065e069c06580df07a62da206dc6cd16d502ee36680a90052049c5b840a98d9a02a405d819d01b502a6014814f0152006c0ef803d000502a605480510036199400140a980a202a205dc0510175036e08f80c703ca0c8406bc14922d502ee08f80a98dda1d7a014c01b01521a1c0d78009032200ec0778029056e404a054c1af003611bc06f83ed13aa037403a80bb018203842688ca480df119422e8ba4803705bc00d85390ca2120c13681b7084a047475981c50ec9006e241826d036e02a400d987504b207fa00dc26f01ae0e0413681b70906))) (q (ReplayFast.packedGroup 6 0x8c00480150d561aa4006401580d600840228023002a0034082802500ea0f0c02040258046033a00ac0a5001300840228023001201540068015004a00b405d80af078602c2016c0f1005a159c42187a700ae01bc03b8207087d015e2b388430f4e5d4c0fd8110805b038c05e4025820a054200ac023001200343538055008a008404c81230172019c035802900ae049415a40098012015402285a7043e132401686ad00d600a402b804f004a053c00a4045a2ae01140188023037e0032022c211004604440df86ab001900b610f811080470214019802304da06dc0af8045014200b20afc03304da06dc042801a827704ec02d41278dda0732042c02b00670bbc02d402b8d561aa401580670066013c01083b5003a0214273826d024e0f7a0aec47b00390566240805a82af14e40d980a882a354ec01d402b805600740338021076a013a04cc0670042081c014402b87560034345816f04da06dc0338099004200ac01441238756033c011915a8057164c0158122829f03b4017400d87b600320a6c4890039052e1ce801c828f5ec400e403d807a2464522856b0386078204ec09d02650036000801c8017003400540a5801a029206fc00d01bd050e0068182803f003400f413f801a265209cc00d037904de0068ae6826700346a24131801a3522097c00d156504ae0068c00825300346a84095aa62112202fcd09041a050a011c109012a008c28b851100bd025620e8649012a09b40db4095812a0192011c26d0045017e02f80088047120c09481b70046009c09581c3081a006a095c00f03a20262094c1b70046019401181c106e1046e488800e8047106c20e811b0a7a09b40db80f90366008a093c4d11fd104860068d468237103c20d96830a3d0236046801c80c7018c05b40438266010a060c73b054604f406040b7801a353200ec01d001a350a039c0730235009e0068026810302dc2028080823b0034095411b827a13a438081290e49039e00680e6823300346984111801a05f2087c00d1a9d042607c802e81ef003411740f3801a2d8a077c28b001b61e4006400180020482075c00107a9039e000877681c30004b0440db8002051a06cc001021d0356000815081a7000498740cf80020cb2065c00101ed032600081e8818b000423940c180023c5a05fc001218902f60008f368177000479940b98002430205bc0011ded02c600090be815f000482d40a980021d92053c0010ec5028e0008f52813f000486340998002410a04bc001012d024e00090c28123000484e408980024172041c0011e6902060008ec680ff000481c407b80023be203bc0011e9d01d60008fae80e3000484d406f80023d52035c0011e75019e00090ce8053000482f401580023d5a006c06b0052000400a800901ea0032014c00100ce05b400a81bb03b209ac0144067800201ac033801480d70424000800d01ea0222034c1c1000501861f6910680070004030982f2bfe194407c957d000500ce0008eae80070004019800280cb0004aff40618002047c063809680b70004001405987a200fcc4e860e80af000486a40558002434a028c0012149013e00090c8808f00043cb404180023fb201dc0011dad00e6000875e805f00047f9402d800260ba011c001075900860008efc8037000402d400980020fda003c3ef030d00160358ee7000a11b47724005841a25ea000c0710002014409e80a7000e006c00a803b01be006c002802f1dea41bc0ca819d1e62008c81a80990d8e42b2003c01b002a0bbc05180018036005400380011642006c00a8001005a2d8a000c01b033a004c00d81a5002a0144177800118823894065815f15da4e2471980112b960324bad811700c10006000801b00450006004801b034a0054002802f00760bbc8578ef520de40d404081490c2e16644ad812f009e052c3f787f1113e4c0406c87a5113a21dc02b8001143e190427585370c0d0026009801b002a001401d805105de008c0408149001232cc08b802080630414217400580620104079800503a600e401d8051017e02f4088807a8083074c018803b01e6024a002c005029d00c60e980311e6200ec0288f2305360a3c7838f2d0222366c78f4005806200bc028803b002a001479881d31e460a7414d828f1e863c1c2dc8b9a800b001400a80512aa600bc079842e800b0014017801506d610ba002c005083e1074020803b1ac2016453040418eae04c2018c041034a00c407f90108083011c0e980af005e010406d82230d5205f2023c04703a6015411a80ff1f4d0156023803103a60694081904d21ce03a487185931eb20154875963f20ce08042b1807e80ab01dc8d740478062074c057802f20fa069407f81588063074c057802f0c5e01040748103006240847a8907b0b321e4c201867f0f622274c02907f2c7e41540fe906e8063040c07f80310806401a018c6170132074c01780af0c5e0104074809f00621ea43d887fd113a011c03a8a1e808f3d348d78889209e58fc80e403183a600bc057862f008203fc05c80311f4d00be0c6801b81b6053a005c01b0379001e01782ef000e06f4005815c805f0bbc00381bd007600bc02393571ede0e0405d9015053e3f92017c2ef000e06f401d805526ae2884017405585de001c0de8fa703f613a401d805100de3ffcb0d8381034a02ec0d1901102ae) (q (ReplayFast.packedGroup 6 0x16842d28424800f007c2aa80050036008c2d0803300b90016002800d003e0fb400284230a2200b407f80e9089213440cf80e7003e0fb4002842301d22824333801b0a4200b407780230116001a002c01f0aaa008c00d80ef000a003c0a480270bb60fb40748a0908920e54333806d06f600b43178697115a21241dd84d901ed003e0748a090036007c0588554800b001401785ab00560fb406e801b006202840a480272c7a003a018c01f020e15149fa84c309a200c4019c009029100c60138f89001d00be00f8554800f009c04d80f6800b007c2aa80ed00c228241f680dd003616ac050800702920012016c3ed0a6201e4076809480570024003402980824382011c02301fe00ba011c15d0041007e01580c6803b169402c8057007e000c0b9400f80be00ea002c02703ea0012005c10300b5001e06b800f0a06018c00380250316009c00e800b05aa006c07785d90045002e005800f0b66012c01a8055007e062c00f8026803b002c007818b004e04b47df806323ee00741e6830705ea0b5408c4023802a03dc26d97df10ee2204021400f8016001c007801b00460f3402d4023804a027400d80ef03564efc07b400f83160344007401d8a5e16cc0258035006e00c407785d92159003e0c58023004d002e035800b100e062c00780d100dd003e005880701de00740c580290dce009c2ed800f012100a6005880701de062c2d980270bb61394298801d018e12040d5846b084e0fbc043806301261f3422d8044801700bc076806b003a062c013800b09d2018c00785dd215a131c262818b0386006c086400b8b6601ac00e802f0016062c01380290e021c2c031800f00a617740484029803a00bc09c80c700520fc40c08193015900a601780c7005206ac08282aa8053012c00e802f0272071c03e818b038614d401780c7003606ac08280ef021a155467080be8047003c028401d80d614d495686bf03163f249b982ef0046070c1bd8027004a018c2ee802d0052009c03185dd00360072014c5dd09be01b405a839507761acc43b8028805b137c3798717118a4984014d7df01ed008e7bf80218036016a00fc03d0052019c1028050803b01bc8074019820200ba007c00f019900460078a5e8007000c008801b01de005c0a44011803210948b580970aea14d400884268033006c0778003018e005e023802480230fc41184003813200040018019002e06640084017802e02bc00080c7093a029200bc017023500660078019003e02bc00180170a7201d4000808f010a1454488849d0642030c05540198032120c0ac4019801e120c0778069003e512c04581010032018c06f92c480331b7c0574015801e03ca008d16b0149000e00184c1098a131c27480110042605a008c00f000613ac00f84e901be00640108027002a0242001c0750072000c03a853900220084b994019800601d402a806b2606045405340178a7201d400b80cb0151005e04780170a7201d406584a1001e021400f80af228a044c00c975b0e7e145400b813d0b5e039436f804900c6037c00e89bb01dd007629c81690156000a00bc0af00ea000424a80c7014d00562ed8013803603ba008d5db274a025a007c2ef002e004c098811d025604bc007813309d64e240948011005a0092008c10b09b61364031806b0fce21640fb400f802e004c097811d025604c4008845108c6117c22a808d01de008c00a814b003a019405b800f113d0046009811d025604c42938017025e154c4398875227a47bc008802709d6526ca3181170116211c08c4011802604c4293811d0aa604ac00b812f009a01b4008800f81de21d49078873227a00cc00992c928c604a408c807301820b5405b810f1c82003a008c01302620474008404d809a401c07f807a809b004c09885270aa621dc3598033009a03bc0a68479005e136400a810101f64a5c1dc85dd06f6018c19c810f010227ea026c0130262149c08e8553002321d48f78873227a005c097812b293613ac02692c928c6009409480110231005e07b801702a6039a04cc0990a32021202ec1730b8216f49fa405980ba016201ed65b028a00f2058c5ab014100c60188146815f01d401c40998002031c04c40a980aa01ac250403d842600f202fc06d00bd029e29c80ea814b000406d40a1800207b204cc07506a9023e00080d4810b01d40694077800207aa03ac001023d01be1d5860e803b0f7c00e406b870e0072034c47d003901962ff801c80af0f4400e405589ce0072022c137002629aa019c155027d00c6242801c805b00040644007800206ac003802180020522003c3af007100060108007000200c401680e080630084003803080430084003800100ca03f40274007838214dc0e580a680030004019801b003a03bc230809c8003006c2288045026a015400081b9000e00ac06280d901dd001e2288045026a00040ab8537024e1094003888a800301542288045006600740018057043a000407c80b3024e00e2000c003003a14dc0008371024e02a202bc003036e0614006405588a2011409a80550006087c508814080ab14dc0d980a6808b006c03486650275010622d80148067006c088808f001100b607c815a805703d4004402582862dc2011c4f5003900863328008803705bc01780ff00130424004401596d2004c090400980660024015801a8013) (ReplayFast.packedGroup 3 0x5de03dc00080210032013a000c00108c6004a000c09d0002120c240800a8003008c00d80ef000a010400d80ef000201d401280030b9e18bc011869b115a4984ae982ef01ed000e00a8005003603bc01180410002001400d80ef0046007c00181fb029201dc004885f01d2085c045821d013e024c038808301460224008807f0baa0bec0ea400381de009c2ed80928003008c00d80050006000407780270bb600a2000c01b01de052400080168007000c0a482230011000e00f84250b4a006c01181730006070c00e82ef0041001600d8023003e0014003822300ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36991 : (runProg 6 (evenMask 217) (s36991,get4 s36991 0) p36991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [15] [40, 46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h64 h72 h78 h87 h88 h92 h93 h106 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s36991 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,(R Z7383 u16 16),(R u1 Z3 1)⟩,⟨Z993,Z4576,Z993,Z993⟩,⟨Z1956,(R (R Z5225 u23 23) u87 87),Z1956,Z1956⟩,⟨Z2672,Z5754,Z2672,Z2672⟩⟩,⟨⟨Z175,Z3765,(R (R Z7688 u30 30) u92 92),Z175⟩,⟨Z1296,Z4929,Z1296,Z1296⟩,⟨(R u72 Z2090 72),(R (R Z5332 u23 23) u87 87),(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨Z2834,(R (R Z6100 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u72 Z397 72),Z4104,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1428,Z5035,Z1428,Z1428⟩,⟨(R u45 Z2308 45),Z5450,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3031 107),(R (R Z6873 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4352,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1754,(R Z5123 u78 78),Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R (R Z5584 u23 23) u87 87),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3261 u128 128),Z7246,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R (R Z7422 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1031,Z4618,Z1031,Z1031⟩,⟨Z1990,Z5245,Z1990,Z1990⟩,⟨(R u113 Z2714 113),Z5773,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3821,(R (R Z7738 u30 30) u92 92),(R u65 Z226 65)⟩,⟨Z1327,Z4954,Z1327,Z1327⟩,⟨(R u106 (R Z2203 u105 105) 106),Z5358,(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,⟨(R u88 Z2870 88),(R Z6545 u92 92),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4144 u78 78),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1560,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1560,Z1560⟩,⟨Z2329,(R (R Z5509 u23 23) u87 87),Z2329,Z2329⟩,⟨(R Z3099 u128 128),(R Z6937 u30 30),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z773,(R (R Z4401 u23 23) u87 87),Z773,Z773⟩,⟨(R u107 Z1819 107),(R Z5156 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),Z5613,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3352,(R Z7302 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R Z7459 u30 30),(R u65 Z66 65)⟩,⟨(R u88 Z1124 88),Z4704,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2032,Z5274,Z2032,Z2032⟩,⟨Z2756,Z5798,Z2756,Z2756⟩⟩,⟨⟨(R u72 Z277 72),Z3861,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u72 Z277 72)⟩,⟨(R Z1359 u92 92),(R (R Z4977 u23 23) u87 87),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2227 107),Z5396,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2947,(R (R Z6708 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u107 Z545 107),Z4205,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u29 Z1588 29),(R Z5081 u78 78),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5531 u23 23) u87 87),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3143 109),(R (R Z7033 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4436,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1864,(R Z5184 u78 78),Z1864,Z1864⟩,⟨(R u113 Z2604 113),Z5644,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3415,(R Z7325 u16 16),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R (R Z7545 u64 64) u128 128),(R u65 Z118 65)⟩,⟨(R u88 Z1240 88),(R Z4908 u78 78),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2061,Z5304,Z2061,Z2061⟩,⟨Z2783,Z5843,Z2783,Z2783⟩⟩,⟨⟨Z341,Z3883,(R (R Z7836 u64 64) u128 128),Z341⟩,⟨(R Z1411 u92 92),Z5001,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2251 43),(R (R Z5426 u23 23) u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2985,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z592,Z4268,Z592,Z592⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z5103 u23 23) u78 78) u87 87),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2490 49),(R (R Z5562 u23 23) u87 87),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3207 u128 128),(R Z7177 u16 16),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z933,Z4502,Z933,Z933⟩,⟨Z1889,Z5203,Z1889,Z1889⟩,⟨Z2650,Z5671,Z2650,Z2650⟩,⟨Z3462,(R (R Z7358 u16 16) u92 92),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3557,(R Z7388 u16 16),(R u65 Z20 65)⟩,⟨Z1003,Z4585,Z1003,Z1003⟩,⟨Z1967,(R (R Z5231 u23 23) u87 87),Z1967,Z1967⟩,⟨Z2676,Z5759,Z2676,Z2676⟩⟩,⟨⟨Z181,Z3773,(R Z7697 u30 30),Z181⟩,⟨(R Z1305 u93 93),Z4936,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u72 Z2094 72),(R (R Z5337 u23 23) u87 87),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R Z2838 u87 87),(R Z6273 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z406,Z4116,Z406,Z406⟩,⟨Z1432,Z5041,Z1432,Z1432⟩,⟨(R u45 Z2312 45),Z5477,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3041 107),(R Z6917 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4364,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1770,(R Z5129 u78 78),Z1770,Z1770⟩,⟨(R u113 Z2521 113),Z5589,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3318,(R Z7255 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z7442,(R u1 Z37 1)⟩,⟨(R (R Z1089 u87 87) u93 93),Z4636,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1994,Z5250,Z1994,Z1994⟩,⟨(R u113 Z2725 113),Z5782,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3829,(R (R (R Z7753 u64 64) u92 92) u128 128),(R u65 Z237 65)⟩,⟨Z1340,Z4962,Z1340,Z1340⟩,⟨(R u43 Z2210 43),Z5373,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u88 Z2879 88),(R Z6581 u30 30),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z499,(R Z4158 u78 78),Z499,Z499⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z5064 u78 78),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u45 Z2337 45),(R (R Z5517 u23 23) u87 87),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z6970 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u72 Z808 72),(R (R Z4408 u23 23) u87 87),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1833,(R Z5162 u78 78),Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z5622,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3372,(R Z7307 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3658,(R (R Z7478 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u88 Z1132 88),Z4712,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2044,Z5278,Z2044,Z2044⟩,⟨Z2763,Z5814,Z2763,Z2763⟩⟩,⟨⟨(R Z298 u78 78),Z3866,(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z298 u78 78)⟩,⟨Z1371,Z4982,Z1371,Z1371⟩,⟨(R u107 Z2235 107),Z5411,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2961,(R Z6732 u16 16),Z2961,Z2961⟩⟩,⟨⟨(R u107 Z554 107),Z4216,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1608,(R Z5086 u78 78),Z1608,Z1608⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5546 u23 23) u87 87),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7058 u16 16) u92 92),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4456,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1870,(R Z5188 u78 78),Z1870,Z1870⟩,⟨(R u113 Z2616 113),Z5648,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3433,(R Z7330 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R Z7579 u30 30),(R u65 Z130 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z4913 u78 78),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2076,Z5308,Z2076,Z2076⟩,⟨Z2790,Z5866,Z2790,Z2790⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4050 u78 78),(R (R Z7847 u64 64) u128 128),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1416,Z5016,Z1416,Z1416⟩,⟨(R u107 (R u106 Z2271 106) 107),(R (R Z5430 u23 23) u87 87),(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,⟨(R u106 Z2989 106),(R (R Z6792 u64 64) u128 128),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z609,Z4294,Z609,Z609⟩,⟨(R u88 Z1659 88),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u49 Z2505 49),(R (R Z5567 u23 23) u87 87),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3211,(R Z7183 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z960,Z4510,Z960,Z960⟩,⟨(R u45 Z1904 45),Z5207,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2654,Z5682,Z2654,Z2654⟩,⟨Z3488,(R (R Z7363 u16 16) u30 30),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R (R (R Z7394 u16 16) u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u88 Z1016 88),Z4592,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1979,Z5235,Z1979,Z1979⟩,⟨Z2680,Z5764,Z2680,Z2680⟩⟩,⟨⟨Z187,Z3799,(R (R Z7726 u64 64) u128 128),Z187⟩,⟨Z1310,Z4942,Z1310,Z1310⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5342,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2846,(R Z6312 u92 92),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z440 65),(R Z4122 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),Z5051,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z5487,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3052,(R (R Z6922 u16 16) u92 92),Z3052,Z3052⟩⟩,⟨⟨Z724,(R (R Z4374 u23 23) u87 87),Z724,Z724⟩,⟨(R u106 Z1775 106),(R Z5135 u78 78),(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R u49 Z2525 49),Z5594,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3324,(R (R (R Z7264 u30 30) u64 64) u128 128),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R Z7448 u92 92),(R u1 Z41 1)⟩,⟨(R (R Z1094 u87 87) u93 93),Z4648,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2006,Z5255,Z2006,Z2006⟩,⟨Z2736,Z5786,Z2736,Z2736⟩⟩,⟨⟨Z256,Z3843,(R (R (R Z7768 u64 64) u92 92) u128 128),Z256⟩,⟨Z1350,(R (R Z4967 u23 23) u87 87),Z1350,Z1350⟩,⟨(R u43 Z2216 43),Z5378,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u49 Z2902 49),Z6612,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4176 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1573 29),(R Z5070 u78 78),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2357 109),(R (R Z5522 u23 23) u87 87),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 Z3113 45),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u72 Z812 72),(R (R Z4416 u23 23) u87 87),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1850,(R Z5168 u78 78),Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z5628,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3380,(R Z7314 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,(R (R Z7488 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u88 Z1136 88),Z4722,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2049,Z5284,Z2049,Z2049⟩,⟨Z2774,Z5819,Z2774,Z2774⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3875,(R Z7791 u30 30),(R (R Z321 u8 8) u23 23)⟩,⟨Z1398,Z4989,Z1398,Z1398⟩,⟨(R u107 Z2239 107),Z5416,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2972 u42 42),(R Z6766 u16 16),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨Z559,Z4240,Z559,Z559⟩,⟨(R Z1621 u93 93),(R Z5090 u78 78),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5550 u23 23) u87 87),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3189,(R (R Z7106 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨Z894,Z4473,Z894,Z894⟩,⟨Z1879,(R Z5192 u78 78),Z1879,Z1879⟩,⟨Z2633,Z5652,Z2633,Z2633⟩,⟨Z3439,(R Z7347 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3756,(R Z7599 u30 30),(R Z162 u8 8)⟩,⟨(R u88 (R Z1249 u87 87) 88),(R Z4919 u78 78),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨Z2080,Z5312,Z2080,Z2080⟩,⟨(R Z2810 u23 23),Z5870,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4064,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1420,Z5020,Z1420,Z1420⟩,⟨(R u107 Z2275 107),Z5435,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2994,(R (R Z6839 u30 30) u92 92),Z2994,Z2994⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4314 u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z5571 u23 23) u87 87),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3236 u64 64),Z7191,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z983 u87 87),Z4558,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u109 Z1925 109),Z5213,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2663,Z5699,Z2663,Z2663⟩,⟨Z3496,(R (R Z7368 u16 16) u30 30),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3578,Z7405,(R u65 Z28 65)⟩,⟨(R u88 Z1022 88),Z4610,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1986,Z5240,Z1986,Z1986⟩,⟨(R u49 Z2694 49),Z5769,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3813,(R (R Z7734 u30 30) u92 92),(R u1 Z200 1)⟩,⟨Z1317,Z4950,Z1317,Z1317⟩,⟨(R u106 Z2199 106),Z5349,(R u106 Z2199 106),(R u106 Z2199 106)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6448 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z460,(R (R (R Z4136 u23 23) u78 78) u87 87),Z460,Z460⟩,⟨(R (R u29 Z1491 29) u30 30),Z5055,(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u109 Z2325 109),Z5502,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3074 u64 64),(R Z6927 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4388 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1792 43),(R Z5150 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2529 49),Z5608,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3328,(R Z7294 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R Z7455 u30 30),(R u65 Z62 65)⟩,⟨Z1105,Z4696,Z1105,Z1105⟩,⟨Z2020,Z5269,Z2020,Z2020⟩,⟨Z2749,Z5791,Z2749,Z2749⟩⟩,⟨⟨(R Z270 u8 8),Z3854,(R Z7774 u30 30),(R Z270 u8 8)⟩,⟨(R Z1354 u92 92),(R (R Z4972 u23 23) u87 87),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2222 43),Z5385,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2934 113),(R (R Z6669 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4188 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1579,(R Z5075 u78 78),Z1579,Z1579⟩,⟨(R u109 Z2363 109),(R (R Z5527 u23 23) u87 87),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7005 u30 30),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z822,Z4430,Z822,Z822⟩,⟨Z1859,(R Z5174 u78 78),Z1859,Z1859⟩,⟨(R u49 Z2588 49),Z5634,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3388,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3684,(R (R (R Z7530 u64 64) u92 92) u128 128),(R u1 Z101 1)⟩,⟨Z1140,(R Z4904 u78 78),Z1140,Z1140⟩,⟨Z2054,Z5290,Z2054,Z2054⟩,⟨Z2778,Z5832,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z330 72),Z3879,(R (R Z7811 u64 64) u128 128),(R u72 Z330 72)⟩,⟨(R Z1407 u92 92),Z4997,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2247 43),(R (R Z5421 u23 23) u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u106 Z2978 106),(R Z6773 u16 16),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z587 u16 16),Z4250,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1625,(R Z5098 u78 78),Z1625,Z1625⟩,⟨Z2483,(R (R Z5557 u23 23) u87 87),Z2483,Z2483⟩,⟨Z3203,(R (R Z7169 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z924,Z4480,Z924,Z924⟩,⟨Z1885,Z5198,Z1885,Z1885⟩,⟨Z2646,Z5667,Z2646,Z2646⟩,⟨Z3455,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3761,(R (R Z7611 u64 64) u128 128),(R Z166 u8 8)⟩,⟨(R u29 Z1267 29),Z4924,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u72 Z2085 72),(R (R Z5327 u23 23) u87 87),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2819,Z5972,Z2819,Z2819⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z4076,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1424,Z5029,Z1424,Z1424⟩,⟨(R u45 Z2300 45),Z5442,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3011 43),(R Z6850 u30 30),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u45 Z622 45),Z4321,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5118 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z5580 u23 23) u87 87),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3252,Z7200,Z3252,Z3252⟩⟩,⟨⟨(R Z988 u87 87),Z4563,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1943,Z5219,Z1943,Z1943⟩,⟨Z2668,Z5705,Z2668,Z2668⟩,⟨Z3505,(R Z7374 u16 16),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,(R Z7384 u16 16),(R u1 Z4 1)⟩,⟨Z997,Z4578,Z997,Z997⟩,⟨Z1959,(R (R Z5226 u23 23) u87 87),Z1959,Z1959⟩,⟨Z2673,Z5756,Z2673,Z2673⟩⟩,⟨⟨Z177,Z3767,(R Z7691 u92 92),Z177⟩,⟨(R Z1301 u93 93),Z4932,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u72 Z2091 72),(R (R Z5333 u23 23) u87 87),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨(R Z2835 u87 87),(R (R Z6253 u16 16) u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4108,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1429,Z5038,Z1429,Z1429⟩,⟨(R u45 Z2309 45),Z5451,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3033 107),(R (R Z6877 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4356,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1755 u42 42),(R Z5124 u78 78),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u113 Z2518 113),(R (R Z5585 u23 23) u87 87),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3262 u128 128),(R (R Z7247 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R Z7434 u92 92),(R u65 Z34 65)⟩,⟨(R u88 Z1034 88),Z4620,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1991,Z5246,Z1991,Z1991⟩,⟨(R u113 Z2718 113),Z5779,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R (R Z7739 u30 30) u92 92),(R u65 Z227 65)⟩,⟨(R Z1330 u30 30),Z4957,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u106 (R Z2204 u105 105) 106),Z5360,(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,⟨Z2872,(R Z6549 u92 92),Z2872,Z2872⟩⟩,⟨⟨Z488,(R Z4150 u78 78),Z488,Z488⟩,⟨Z1563,(R Z5060 u78 78),Z1563,Z1563⟩,⟨(R u45 Z2331 45),(R (R Z5511 u23 23) u87 87),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z6945 u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z774,(R (R Z4402 u23 23) u87 87),Z774,Z774⟩,⟨(R u107 Z1827 107),(R Z5157 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),Z5614,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3353,(R Z7303 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R (R (R Z7460 u30 30) u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u88 Z1125 88),Z4706,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2038,Z5275,Z2038,Z2038⟩,⟨Z2757,Z5807,Z2757,Z2757⟩⟩,⟨⟨Z283,Z3862,(R Z7782 u30 30),Z283⟩,⟨Z1360,(R (R Z4978 u23 23) u87 87),Z1360,Z1360⟩,⟨(R u107 Z2228 107),Z5408,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2950,(R (R Z6712 u64 64) u128 128),Z2950,Z2950⟩⟩,⟨⟨(R u107 Z547 107),Z4206,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1591,(R Z5083 u78 78),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5542 u23 23) u87 87),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3145 109),(R (R Z7036 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4450,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1866,(R Z5185 u78 78),Z1866,Z1866⟩,⟨(R u113 Z2605 113),Z5645,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3417,(R Z7326 u16 16),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,Z7552,(R u65 Z126 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z4909 u78 78),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2063,Z5305,Z2063,Z2063⟩,⟨Z2784,Z5863,Z2784,Z2784⟩⟩,⟨⟨(R Z352 u87 87),Z3884,(R (R Z7839 u64 64) u128 128),(R Z352 u87 87)⟩,⟨Z1412,Z5012,Z1412,Z1412⟩,⟨(R u43 Z2252 43),(R (R Z5427 u23 23) u87 87),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u106 Z2986 106),Z6779,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z593,Z4274,Z593,Z593⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R Z5105 u23 23) u78 78) u87 87),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2495 49),(R (R Z5563 u23 23) u87 87),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3208 u128 128),(R (R Z7178 u16 16) u92 92),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z934,Z4504,Z934,Z934⟩,⟨Z1890,Z5204,Z1890,Z1890⟩,⟨Z2651,Z5677,Z2651,Z2651⟩,⟨Z3463,(R (R Z7360 u16 16) u92 92),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,(R Z7389 u16 16),(R u65 Z21 65)⟩,⟨Z1004,Z4586,Z1004,Z1004⟩,⟨Z1968,(R (R Z5232 u23 23) u87 87),Z1968,Z1968⟩,⟨Z2677,Z5760,Z2677,Z2677⟩⟩,⟨⟨(R u72 Z184 72),Z3789,(R Z7702 u30 30),(R u72 Z184 72)⟩,⟨(R Z1306 u93 93),(R (R Z4938 u23 23) u87 87),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u72 Z2095 72),(R (R Z5338 u23 23) u87 87),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2840,(R Z6281 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z414 1),Z4117,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1433,Z5047,Z1433,Z1433⟩,⟨(R u109 Z2313 109),Z5478,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3042 107),(R Z6918 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4368,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u106 Z1771 106),(R Z5130 u78 78),(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨Z2522,Z5590,Z2522,Z2522⟩,⟨Z3319,(R (R (R Z7256 u64 64) u92 92) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R (R Z7443 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R (R Z1090 u87 87) u93 93),Z4640,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1995,Z5251,Z1995,Z1995⟩,⟨(R u113 Z2726 113),Z5783,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R Z7754 u92 92),(R u65 Z239 65)⟩,⟨Z1341,Z4963,Z1341,Z1341⟩,⟨(R u43 Z2212 43),Z5374,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u88 Z2882 88),(R Z6592 u30 30),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4160 u78 78),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z5065 u78 78),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u45 Z2338 45),(R (R Z5518 u23 23) u87 87),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z6983 u30 30),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z809,(R (R Z4410 u23 23) u87 87),Z809,Z809⟩,⟨Z1837,(R Z5164 u78 78),Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z5623,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3373,(R Z7309 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,(R (R Z7482 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u88 Z1133 88),Z4716,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2046,Z5281,Z2046,Z2046⟩,⟨Z2768,Z5815,Z2768,Z2768⟩⟩,⟨⟨Z300,Z3868,(R Z7787 u30 30),Z300⟩,⟨Z1383,Z4986,Z1383,Z1383⟩,⟨(R u107 Z2236 107),Z5413,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2968,(R Z6748 u16 16),Z2968,Z2968⟩⟩,⟨⟨(R u107 Z556 107),Z4220,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1617,(R Z5087 u78 78),Z1617,Z1617⟩,⟨Z2435,(R (R Z5547 u23 23) u87 87),Z2435,Z2435⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7066 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4458,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1875,(R Z5189 u78 78),Z1875,Z1875⟩,⟨(R u113 Z2617 113),Z5649,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3434,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,Z3738,(R (R Z7587 u64 64) u128 128),Z139⟩,⟨(R u88 Z1245 88),(R Z4914 u78 78),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2077,Z5309,Z2077,Z2077⟩,⟨Z2792,Z5867,Z2792,Z2792⟩⟩,⟨⟨(R u72 Z386 72),(R Z4052 u78 78),(R (R Z7850 u64 64) u128 128),(R u72 Z386 72)⟩,⟨Z1417,Z5017,Z1417,Z1417⟩,⟨(R u107 (R u106 Z2272 106) 107),Z5431,(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,⟨Z2990,(R Z6796 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R Z612 u92 92),Z4295,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u88 Z1665 88),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u113 Z2506 113),(R (R Z5568 u23 23) u87 87),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3232 u64 64),(R Z7184 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z970,Z4512,Z970,Z970⟩,⟨Z1913,(R (R Z5208 u23 23) u87 87),Z1913,Z1913⟩,⟨Z2659,Z5684,Z2659,Z2659⟩,⟨Z3489,(R (R Z7364 u16 16) u30 30),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R (R (R Z7396 u16 16) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1018,Z4596,Z1018,Z1018⟩,⟨Z1981,Z5237,Z1981,Z1981⟩,⟨(R u49 Z2682 49),Z5765,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z191,Z3800,(R (R Z7729 u64 64) u128 128),Z191⟩,⟨Z1311,Z4943,Z1311,Z1311⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5343,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2852,Z6320,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z446 65),(R Z4124 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1479 29),Z5052,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2319 109),Z5491,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3056,(R (R Z6923 u16 16) u30 30),Z3056,Z3056⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4376 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1780,(R Z5137 u78 78),Z1780,Z1780⟩,⟨(R u49 Z2526 49),Z5595,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,(R (R Z7271 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R Z7451 u92 92),(R u1 Z42 1)⟩,⟨Z1095,Z4656,Z1095,Z1095⟩,⟨Z2008,Z5256,Z2008,Z2008⟩,⟨Z2745,Z5787,Z2745,Z2745⟩⟩,⟨⟨Z267,Z3847,(R Z7771 u30 30),Z267⟩,⟨Z1351,(R (R Z4969 u23 23) u87 87),Z1351,Z1351⟩,⟨(R u43 Z2217 43),Z5379,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u49 Z2908 49),Z6616,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z512,(R Z4178 u78 78),Z512,Z512⟩,⟨(R u29 Z1575 29),(R Z5071 u78 78),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2358 109),(R (R Z5523 u23 23) u87 87),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7002 u30 30),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z813,(R (R Z4418 u23 23) u87 87),Z813,Z813⟩,⟨Z1853,(R Z5169 u78 78),Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z5629,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3382,(R Z7315 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R Z7492 u30 30),(R u1 Z91 1)⟩,⟨(R u88 Z1137 88),Z4724,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2050,Z5285,Z2050,Z2050⟩,⟨Z2775,Z5828,Z2775,Z2775⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3876,(R (R (R Z7793 u30 30) u64 64) u128 128),(R (R Z323 u8 8) u23 23)⟩,⟨Z1399,Z4990,Z1399,Z1399⟩,⟨(R u107 Z2240 107),Z5417,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2973,(R Z6768 u16 16),Z2973,Z2973⟩⟩,⟨⟨Z565,Z4242,Z565,Z565⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z5093 u78 78),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5551 u23 23) u87 87),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3191,(R Z7139 u30 30),Z3191,Z3191⟩⟩,⟨⟨Z906,Z4474,Z906,Z906⟩,⟨Z1880,(R (R Z5194 u23 23) u87 87),Z1880,Z1880⟩,⟨Z2635,Z5663,Z2635,Z2635⟩,⟨Z3451,(R Z7348 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3758,(R Z7600 u30 30),(R Z163 u8 8)⟩,⟨Z1254,(R Z4920 u78 78),Z1254,Z1254⟩,⟨Z2081,(R (R Z5313 u23 23) u87 87),Z2081,Z2081⟩,⟨Z2815,Z5871,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z390 72),(R (R Z4066 u23 23) u87 87),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1421,Z5026,Z1421,Z1421⟩,⟨(R u107 Z2276 107),Z5438,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2999,(R Z6843 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4316 u23 23) u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z5577 u23 23) u87 87),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3237,(R Z7192 u92 92),Z3237,Z3237⟩⟩,⟨⟨(R Z984 u87 87),Z4560,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u109 Z1931 109),Z5214,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2664,Z5700,Z2664,Z2664⟩,⟨Z3498,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3579,Z7406,(R u65 Z29 65)⟩,⟨Z1025,Z4612,Z1025,Z1025⟩,⟨Z1987,Z5242,Z1987,Z1987⟩,⟨(R u113 Z2708 113),Z5770,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3816,(R (R Z7735 u30 30) u92 92),(R u1 Z201 1)⟩,⟨Z1321,Z4951,Z1321,Z1321⟩,⟨(R u106 Z2200 106),Z5350,(R u106 Z2200 106),(R u106 Z2200 106)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6532 u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z470,(R Z4138 u78 78),Z470,Z470⟩,⟨(R u29 Z1492 29),Z5056,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u109 Z2326 109),Z5503,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3075 u64 64),(R Z6928 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z753,(R (R Z4390 u23 23) u87 87),Z753,Z753⟩,⟨(R u43 Z1793 43),(R Z5152 u78 78),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2530 49),Z5609,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3337,(R (R Z7297 u16 16) u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R Z7456 u30 30),(R u65 Z63 65)⟩,⟨Z1114,Z4700,Z1114,Z1114⟩,⟨Z2021,Z5270,Z2021,Z2021⟩,⟨Z2750,Z5792,Z2750,Z2750⟩⟩,⟨⟨(R Z271 u8 8),Z3858,(R (R (R Z7775 u30 30) u64 64) u128 128),(R Z271 u8 8)⟩,⟨(R Z1355 u92 92),(R (R Z4974 u23 23) u87 87),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2223 43),Z5388,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2937 113),Z6680,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4198 u23 23) u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1582,(R Z5076 u78 78),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5528 u23 23) u87 87),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3134 109),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u72 Z823 72),Z4432,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1861,(R Z5175 u78 78),Z1861,Z1861⟩,⟨Z2600,Z5635,Z2600,Z2600⟩,⟨Z3390,(R Z7321 u16 16),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3686,(R Z7532 u30 30),(R u65 Z115 65)⟩,⟨Z1146,(R Z4905 u78 78),Z1146,Z1146⟩,⟨Z2055,Z5291,Z2055,Z2055⟩,⟨Z2780,Z5834,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z331 72),Z3880,(R (R Z7816 u64 64) u128 128),(R u72 Z331 72)⟩,⟨(R Z1408 u92 92),Z4998,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2248 43),(R (R Z5422 u23 23) u87 87),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2979,(R Z6774 u16 16),Z2979,Z2979⟩⟩,⟨⟨(R Z588 u16 16),Z4252,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R Z5099 u78 78),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R Z2484 u128 128),(R (R Z5558 u23 23) u87 87),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3204,(R Z7173 u16 16),Z3204,Z3204⟩⟩,⟨⟨Z930,Z4484,Z930,Z930⟩,⟨Z1886,Z5199,Z1886,Z1886⟩,⟨Z2647,Z5668,Z2647,Z2647⟩,⟨Z3456,(R (R Z7354 u16 16) u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3762,(R (R Z7622 u64 64) u128 128),(R Z167 u8 8)⟩,⟨Z1278,Z4925,Z1278,Z1278⟩,⟨Z2086,(R (R Z5328 u23 23) u87 87),Z2086,Z2086⟩,⟨Z2821,(R Z5992 u92 92),Z2821,Z2821⟩⟩,⟨⟨(R u72 Z394 72),Z4082,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1425,Z5032,Z1425,Z1425⟩,⟨(R u45 Z2301 45),Z5445,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3016 43),(R Z6851 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4340,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1731,(R Z5119 u78 78),Z1731,Z1731⟩,⟨(R u113 Z2514 113),(R (R Z5581 u23 23) u87 87),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3255,(R (R Z7201 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z989,Z4570,Z989,Z989⟩,⟨Z1947,Z5221,Z1947,Z1947⟩,⟨Z2669,Z5706,Z2669,Z2669⟩,⟨Z3506,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3525,(R Z7386 u16 16),(R u1 Z18 1)⟩,⟨Z998,Z4582,Z998,Z998⟩,⟨Z1962,(R (R Z5227 u23 23) u87 87),Z1962,Z1962⟩,⟨Z2674,Z5757,Z2674,Z2674⟩⟩,⟨⟨(R u72 Z178 72),Z3769,(R Z7695 u92 92),(R u72 Z178 72)⟩,⟨(R Z1302 u93 93),Z4933,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2092,(R (R Z5335 u23 23) u87 87),Z2092,Z2092⟩,⟨(R Z2836 u87 87),(R Z6261 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z4112,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1430,Z5039,Z1430,Z1430⟩,⟨(R u45 Z2310 45),Z5453,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3035 107),(R Z6901 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4358,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1756 u42 42),(R Z5126 u78 78),(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u113 Z2519 113),(R (R Z5586 u23 23) u87 87),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3263,(R (R Z7248 u30 30) u92 92),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R Z7435 u30 30),Z35⟩,⟨Z1042,Z4624,Z1042,Z1042⟩,⟨Z1992,Z5248,Z1992,Z1992⟩,⟨(R u113 Z2719 113),Z5780,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3825,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u65 Z231 65)⟩,⟨Z1338,Z4958,Z1338,Z1338⟩,⟨(R u106 (R Z2205 u105 105) 106),Z5361,(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,⟨(R u88 Z2873 88),(R Z6552 u92 92),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4152 u78 78),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z5061 u78 78),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u45 Z2332 45),(R (R Z5513 u23 23) u87 87),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z6958 u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z775,(R (R Z4403 u23 23) u87 87),Z775,Z775⟩,⟨(R u107 Z1828 107),(R Z5158 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),Z5615,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3357,(R Z7305 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,(R (R Z7467 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1127,Z4708,Z1127,Z1127⟩,⟨Z2041,Z5276,Z2041,Z2041⟩,⟨Z2759,Z5809,Z2759,Z2759⟩⟩,⟨⟨(R u72 Z286 72),Z3863,(R Z7783 u30 30),(R u72 Z286 72)⟩,⟨Z1361,Z4979,Z1361,Z1361⟩,⟨(R u107 Z2229 107),Z5409,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2957,(R Z6715 u16 16),Z2957,Z2957⟩⟩,⟨⟨(R u107 Z548 107),Z4207,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1604,(R Z5084 u78 78),Z1604,Z1604⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5543 u23 23) u87 87),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3158,(R Z7037 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4452,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1867,(R Z5186 u78 78),Z1867,Z1867⟩,⟨(R u113 Z2613 113),Z5646,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3418,(R Z7327 u16 16),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R (R Z7560 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R u88 Z1242 88),(R Z4911 u78 78),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2066,Z5306,Z2066,Z2066⟩,⟨Z2786,Z5864,Z2786,Z2786⟩⟩,⟨⟨(R u72 Z380 72),Z3885,(R (R Z7841 u64 64) u128 128),(R u72 Z380 72)⟩,⟨Z1414,Z5013,Z1414,Z1414⟩,⟨(R u107 (R u106 Z2269 106) 107),(R (R Z5428 u23 23) u87 87),(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,⟨Z2987,(R Z6783 u92 92),Z2987,Z2987⟩⟩,⟨⟨Z596,Z4276,Z596,Z596⟩,⟨(R u88 Z1653 88),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u49 Z2496 49),(R (R Z5564 u23 23) u87 87),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3209,(R (R Z7179 u16 16) u30 30),Z3209,Z3209⟩⟩,⟨⟨(R Z958 u23 23),Z4506,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u45 Z1892 45),Z5205,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2652,Z5678,Z2652,Z2652⟩,⟨Z3465,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3560,(R Z7390 u16 16),(R u65 Z22 65)⟩,⟨Z1005,Z4587,Z1005,Z1005⟩,⟨Z1975,(R (R Z5233 u23 23) u87 87),Z1975,Z1975⟩,⟨Z2678,Z5761,Z2678,Z2678⟩⟩,⟨⟨(R u72 Z185 72),Z3793,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u72 Z185 72)⟩,⟨Z1307,Z4939,Z1307,Z1307⟩,⟨Z2096,(R (R Z5339 u23 23) u87 87),Z2096,Z2096⟩,⟨Z2841,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z434 65),Z4119,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1437,Z5049,Z1437,Z1437⟩,⟨(R u109 Z2315 109),Z5480,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3044 107),(R Z6919 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4370 u23 23) u87 87),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u106 Z1772 106),(R Z5131 u78 78),(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨(R u49 Z2523 49),Z5591,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3322,(R Z7257 u30 30),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R (R Z7444 u30 30) u92 92),(R u1 Z39 1)⟩,⟨(R Z1091 u87 87),Z4642,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1996,Z5253,Z1996,Z1996⟩,⟨Z2731,Z5784,Z2731,Z2731⟩⟩,⟨⟨Z244,Z3831,(R (R (R Z7762 u64 64) u92 92) u128 128),Z244⟩,⟨Z1342,Z4965,Z1342,Z1342⟩,⟨(R u43 Z2213 43),Z5375,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u88 Z2885 88),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4172 u78 78),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1571 u78 78),(R Z5068 u78 78),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2339 45),(R (R Z5519 u23 23) u87 87),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3105,(R (R Z6991 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z810,(R (R Z4412 u23 23) u87 87),Z810,Z810⟩,⟨Z1847,(R Z5165 u78 78),Z1847,Z1847⟩,⟨(R u113 Z2555 113),Z5624,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3375,(R (R Z7310 u16 16) u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z87,Z3671,(R (R Z7485 u64 64) u128 128),Z87⟩,⟨(R u88 Z1134 88),Z4718,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2047,Z5282,Z2047,Z2047⟩,⟨Z2769,Z5816,Z2769,Z2769⟩⟩,⟨⟨Z315,Z3873,(R Z7788 u30 30),Z315⟩,⟨Z1384,Z4987,Z1384,Z1384⟩,⟨(R u107 Z2237 107),Z5414,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2970 u42 42),(R Z6764 u16 16),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u107 Z557 107),Z4234,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R (R Z5088 u23 23) u78 78) u87 87),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R Z2456 u64 64),(R (R Z5548 u23 23) u87 87),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7081 u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4460,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1876,(R Z5190 u78 78),Z1876,Z1876⟩,⟨Z2626,Z5650,Z2626,Z2626⟩,⟨Z3436,(R (R Z7343 u16 16) u92 92),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,Z3739,(R (R Z7588 u30 30) u92 92),Z141⟩,⟨(R u88 (R u72 Z1246 72) 88),(R Z4917 u78 78),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2078,Z5310,Z2078,Z2078⟩,⟨Z2793,Z5868,Z2793,Z2793⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z4054,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨Z1418,Z5018,Z1418,Z1418⟩,⟨(R u107 Z2273 107),Z5433,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u106 Z2991 106),Z6801,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z613,Z4296,Z613,Z613⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R (R Z5111 u23 23) u78 78) u87 87),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2507 113),(R (R Z5569 u23 23) u87 87),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3234 u64 64),(R Z7186 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z971,Z4554,Z971,Z971⟩,⟨(R u109 Z1918 109),Z5209,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2660,Z5686,Z2660,Z2660⟩,⟨Z3491,(R (R Z7365 u16 16) u30 30),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,(R (R (R Z7397 u16 16) u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1019,Z4604,Z1019,Z1019⟩,⟨Z1982,Z5238,Z1982,Z1982⟩,⟨(R u49 Z2687 49),Z5766,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z194,Z3810,(R (R Z7732 u64 64) u128 128),Z194⟩,⟨Z1315,Z4947,Z1315,Z1315⟩,⟨(R u106 Z2195 106),Z5347,(R u106 Z2195 106),(R u106 Z2195 106)⟩,⟨(R Z2861 u64 64),Z6332,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z455 u105 105),(R Z4128 u78 78),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R (R u29 Z1489 29) u30 30),Z5053,(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u109 Z2320 109),Z5499,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3067,(R Z6925 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4382 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1784,(R Z5148 u78 78),Z1784,Z1784⟩,⟨(R u49 Z2527 49),Z5596,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3326,(R (R Z7292 u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R (R (R Z7452 u64 64) u92 92) u128 128),(R u1 Z44 1)⟩,⟨Z1101,Z4666,Z1101,Z1101⟩,⟨Z2017,Z5257,Z2017,Z2017⟩,⟨Z2746,Z5788,Z2746,Z2746⟩⟩,⟨⟨(R Z268 u8 8),Z3848,(R Z7772 u30 30),(R Z268 u8 8)⟩,⟨Z1352,(R (R Z4970 u23 23) u87 87),Z1352,Z1352⟩,⟨(R u43 Z2218 43),Z5380,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2924 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4180 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u29 Z1576 29),(R Z5072 u78 78),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z5524 u23 23) u87 87),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u45 Z3117 45),(R Z7003 u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u72 Z820 72),(R (R Z4420 u23 23) u87 87),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1856,(R Z5170 u78 78),Z1856,Z1856⟩,⟨(R u49 Z2576 49),Z5630,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3384,(R Z7316 u16 16),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3682,(R (R Z7500 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1138,Z4728,Z1138,Z1138⟩,⟨Z2051,Z5288,Z2051,Z2051⟩,⟨Z2776,Z5830,Z2776,Z2776⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3877,(R (R (R Z7795 u30 30) u64 64) u128 128),(R (R Z325 u8 8) u23 23)⟩,⟨Z1403,Z4992,Z1403,Z1403⟩,⟨(R u107 (R Z2241 u105 105) 107),(R (R Z5418 u23 23) u87 87),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨(R u106 Z2975 106),(R (R Z6769 u16 16) u92 92),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z579,Z4246,Z579,Z579⟩,⟨(R Z1623 u87 87),(R Z5094 u78 78),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5554 u23 23) u87 87),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3193,(R Z7140 u30 30),Z3193,Z3193⟩⟩,⟨⟨Z907,Z4475,Z907,Z907⟩,⟨Z1882,Z5195,Z1882,Z1882⟩,⟨Z2640,Z5664,Z2640,Z2640⟩,⟨Z3452,(R Z7349 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3759,(R Z7601 u30 30),(R Z164 u8 8)⟩,⟨(R u29 Z1255 29),Z4921,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u72 Z2082 72),Z5314,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2816,Z5872,Z2816,Z2816⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z4068 u23 23) u87 87),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1422,Z5027,Z1422,Z1422⟩,⟨(R u107 Z2277 107),Z5439,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3005 43),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z617 u92 92),Z4318,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5115 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z5578 u23 23) u87 87),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3248,(R Z7193 u30 30),Z3248,Z3248⟩⟩,⟨⟨(R Z985 u87 87),Z4561,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 Z1936 109),Z5217,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2665,Z5701,Z2665,Z2665⟩,⟨Z3500,(R Z7371 u16 16),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3581,(R (R Z7410 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u88 Z1027 88),Z4614,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1988,Z5243,Z1988,Z1988⟩,⟨(R u113 Z2712 113),Z5771,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3817,(R (R Z7736 u30 30) u92 92),(R u1 Z206 1)⟩,⟨Z1322,(R (R Z4952 u23 23) u87 87),Z1322,Z1322⟩,⟨(R u106 Z2201 106),Z5351,(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨Z2867,(R (R Z6536 u30 30) u92 92),Z2867,Z2867⟩⟩,⟨⟨Z471,(R Z4140 u78 78),Z471,Z471⟩,⟨Z1556,(R Z5057 u78 78),Z1556,Z1556⟩,⟨(R u109 Z2327 109),Z5505,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3077 u64 64),(R Z6930 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z756,(R (R Z4392 u23 23) u87 87),Z756,Z756⟩,⟨(R u107 Z1815 107),(R Z5153 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),Z5610,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3339,(R (R Z7298 u16 16) u30 30),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R Z7457 u30 30),(R u65 Z64 65)⟩,⟨(R u88 Z1122 88),Z4701,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2028,Z5272,Z2028,Z2028⟩,⟨Z2754,Z5795,Z2754,Z2754⟩⟩,⟨⟨Z272,Z3859,(R Z7776 u30 30),Z272⟩,⟨(R Z1356 u92 92),(R (R Z4975 u23 23) u87 87),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2224 43),Z5393,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2942 u105 105),(R (R Z6688 u64 64) u128 128),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4200 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u29 Z1584 29),(R Z5078 u78 78),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5529 u23 23) u87 87),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3137 109),(R (R Z7021 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z826 u78 78),Z4433,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1862,(R Z5177 u78 78),Z1862,Z1862⟩,⟨(R u113 Z2602 113),Z5636,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3412,(R (R Z7322 u16 16) u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3688,(R Z7533 u30 30),(R u65 Z116 65)⟩,⟨(R u88 Z1238 88),(R Z4906 u78 78),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2057,Z5294,Z2057,Z2057⟩,⟨Z2781,Z5836,Z2781,Z2781⟩⟩,⟨⟨(R u72 Z333 72),Z3881,(R (R Z7822 u64 64) u128 128),(R u72 Z333 72)⟩,⟨(R Z1409 u92 92),Z4999,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2249 43),(R (R Z5423 u23 23) u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2983,(R Z6775 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4258 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5101 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2485 u128 128),(R (R Z5559 u23 23) u87 87),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3205 u128 128),(R Z7174 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z931,Z4494,Z931,Z931⟩,⟨Z1887,Z5200,Z1887,Z1887⟩,⟨Z2648,Z5669,Z2648,Z2648⟩,⟨Z3458,(R (R Z7356 u16 16) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3763,(R (R Z7629 u64 64) u128 128),(R u72 Z172 72)⟩,⟨Z1283,Z4927,Z1283,Z1283⟩,⟨(R u72 Z2088 72),(R (R Z5330 u23 23) u87 87),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2827,Z6012,Z2827,Z2827⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4084,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1426,Z5033,Z1426,Z1426⟩,⟨(R u45 Z2306 45),Z5446,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3018 43),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4344,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1743,(R Z5120 u78 78),Z1743,Z1743⟩,⟨(R u113 Z2515 113),(R (R Z5582 u23 23) u87 87),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3258 u128 128),(R Z7238 u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z991,Z4572,Z991,Z991⟩,⟨Z1953,(R (R Z5222 u23 23) u87 87),Z1953,Z1953⟩,⟨Z2670,Z5707,Z2670,Z2670⟩,⟨Z3517,(R Z7379 u16 16),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3553,(R (R (R Z7387 u16 16) u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z999,Z4584,Z999,Z999⟩,⟨Z1964,(R (R Z5230 u23 23) u87 87),Z1964,Z1964⟩,⟨Z2675,Z5758,Z2675,Z2675⟩⟩,⟨⟨(R u72 Z180 72),Z3771,(R (R (R Z7696 u64 64) u92 92) u128 128),(R u72 Z180 72)⟩,⟨Z1304,Z4935,Z1304,Z1304⟩,⟨(R u72 Z2093 72),(R (R Z5336 u23 23) u87 87),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R Z2837 u87 87),(R Z6269 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u72 Z401 72),Z4114,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1431,Z5040,Z1431,Z1431⟩,⟨(R u45 Z2311 45),Z5476,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3037 107),(R (R Z6916 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z693 u16 16),Z4360,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u106 Z1768 106),(R Z5128 u78 78),(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R u113 Z2520 113),Z5588,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3317,(R Z7251 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,Z7438,(R u1 Z36 1)⟩,⟨(R Z1065 u23 23),Z4632,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1993,Z5249,Z1993,Z1993⟩,⟨(R u113 Z2720 113),Z5781,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,(R (R (R Z7747 u64 64) u92 92) u128 128),(R u65 Z232 65)⟩,⟨Z1339,Z4961,Z1339,Z1339⟩,⟨(R u106 (R Z2206 u105 105) 106),Z5362,(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,⟨(R u88 Z2876 88),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4156 u78 78),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5063 u78 78),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 Z2333 45),(R (R Z5516 u23 23) u87 87),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3102 u92 92),(R Z6962 u30 30),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z776,(R (R Z4404 u23 23) u87 87),Z776,Z776⟩,⟨(R u107 Z1830 107),(R Z5161 u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),Z5616,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3359,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,Z7474,(R u65 Z69 65)⟩,⟨Z1131,Z4710,Z1131,Z1131⟩,⟨Z2043,Z5277,Z2043,Z2043⟩,⟨Z2762,Z5813,Z2762,Z2762⟩⟩,⟨⟨(R u72 Z289 72),Z3864,(R Z7784 u30 30),(R u72 Z289 72)⟩,⟨Z1362,Z4981,Z1362,Z1362⟩,⟨(R u107 Z2230 107),Z5410,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2959,(R Z6722 u30 30),Z2959,Z2959⟩⟩,⟨⟨(R u107 Z551 107),Z4208,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1605,(R Z5085 u78 78),Z1605,Z1605⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5544 u23 23) u87 87),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3179 u64 64),(R Z7054 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4454,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1869,(R Z5187 u78 78),Z1869,Z1869⟩,⟨(R u113 Z2614 113),Z5647,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3432,(R Z7328 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R (R Z7563 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R Z4912 u78 78),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R Z2072 u8 8),Z5307,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2787,Z5865,Z2787,Z2787⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3886,(R (R Z7845 u64 64) u128 128),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1415,Z5014,Z1415,Z1415⟩,⟨(R u107 (R u106 Z2270 106) 107),(R (R Z5429 u23 23) u87 87),(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨(R u106 Z2988 106),Z6788,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z602,Z4293,Z602,Z602⟩,⟨Z1654,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1654,Z1654⟩,⟨(R u49 Z2499 49),(R (R Z5565 u23 23) u87 87),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3210 u128 128),(R Z7182 u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z959 u23 23),Z4508,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u45 Z1899 45),Z5206,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2653,Z5679,Z2653,Z2653⟩,⟨Z3467,(R (R Z7362 u16 16) u30 30),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R (R (R Z7391 u16 16) u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1009,Z4588,Z1009,Z1009⟩,⟨Z1976,(R (R Z5234 u23 23) u87 87),Z1976,Z1976⟩,⟨Z2679,Z5763,Z2679,Z2679⟩⟩,⟨⟨(R u72 Z186 72),Z3794,(R (R Z7711 u64 64) u128 128),(R u72 Z186 72)⟩,⟨Z1309,Z4940,Z1309,Z1309⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5340,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2843,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z437 65),Z4120,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1439,Z5050,Z1439,Z1439⟩,⟨(R u109 Z2316 109),Z5485,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3045 107),(R Z6921 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4372 u23 23) u87 87),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u106 Z1774 106),(R Z5133 u78 78),(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R u49 Z2524 49),Z5593,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3323,(R Z7263 u30 30),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R Z7447 u92 92),(R u1 Z40 1)⟩,⟨(R Z1093 u93 93),Z4644,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2000,Z5254,Z2000,Z2000⟩,⟨Z2734,Z5785,Z2734,Z2734⟩⟩,⟨⟨Z247,Z3842,(R (R (R Z7765 u64 64) u92 92) u128 128),Z247⟩,⟨Z1343,(R (R Z4966 u23 23) u87 87),Z1343,Z1343⟩,⟨(R u43 Z2214 43),Z5377,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2887 u128 128),(R (R (R Z6600 u30 30) u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4174 u78 78),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1572,(R Z5069 u78 78),Z1572,Z1572⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z5520 u23 23) u87 87),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u45 Z3108 45),(R (R Z6992 u30 30) u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u72 Z811 72),(R (R Z4414 u23 23) u87 87),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1849,(R Z5167 u78 78),Z1849,Z1849⟩,⟨(R u113 Z2556 113),Z5625,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3378,(R (R Z7311 u16 16) u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3672,(R (R Z7487 u64 64) u128 128),Z88⟩,⟨(R u88 Z1135 88),Z4720,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2048,Z5283,Z2048,Z2048⟩,⟨Z2771,Z5818,Z2771,Z2771⟩⟩,⟨⟨Z318,Z3874,(R (R (R Z7790 u30 30) u64 64) u128 128),Z318⟩,⟨Z1385,Z4988,Z1385,Z1385⟩,⟨(R u107 Z2238 107),Z5415,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2971 u42 42),(R Z6765 u16 16),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u107 Z558 107),Z4236,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5089 u78 78),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R Z2457 u16 16),(R (R Z5549 u23 23) u87 87),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7086 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z883,Z4468,Z883,Z883⟩,⟨Z1877,(R Z5191 u78 78),Z1877,Z1877⟩,⟨Z2628,Z5651,Z2628,Z2628⟩,⟨Z3437,(R (R Z7344 u16 16) u30 30),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z161,Z3741,(R (R (R Z7596 u64 64) u92 92) u128 128),Z161⟩,⟨(R u88 (R u72 Z1247 72) 88),(R Z4918 u78 78),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u72 Z2079 72),Z5311,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2795,Z5869,Z2795,Z2795⟩⟩,⟨⟨(R u72 Z388 72),Z4056,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1419,Z5019,Z1419,Z1419⟩,⟨(R u107 Z2274 107),Z5434,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u106 Z2992 106),(R (R Z6805 u64 64) u128 128),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z614 u92 92),Z4312,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1678,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1678,Z1678⟩,⟨(R u113 Z2508 113),(R (R Z5570 u23 23) u87 87),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3235 u64 64),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z982,Z4556,Z982,Z982⟩,⟨(R u109 Z1924 109),Z5210,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2662,Z5692,Z2662,Z2662⟩,⟨Z3495,(R (R Z7366 u16 16) u30 30),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R Z7401 u92 92),(R u65 Z27 65)⟩,⟨(R u88 Z1021 88),Z4608,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1985,Z5239,Z1985,Z1985⟩,⟨(R u49 Z2688 49),Z5767,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3811,(R (R Z7733 u30 30) u92 92),(R u1 Z195 1)⟩,⟨Z1316,Z4949,Z1316,Z1316⟩,⟨(R u106 Z2197 106),Z5348,(R u106 Z2197 106),(R u106 Z2197 106)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6348 u64 64) u128 128),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z459,(R (R (R Z4134 u23 23) u78 78) u87 87),Z459,Z459⟩,⟨(R (R u29 Z1490 29) u30 30),Z5054,(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u109 Z2321 109),Z5500,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3073 u64 64),(R Z6926 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4384 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1789 43),(R Z5149 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),Z5597,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3327,(R Z7293 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R Z7453 u30 30),(R u1 Z45 1)⟩,⟨Z1102,Z4694,Z1102,Z1102⟩,⟨Z2018,Z5268,Z2018,Z2018⟩,⟨Z2748,Z5789,Z2748,Z2748⟩⟩,⟨⟨(R Z269 u8 8),Z3849,(R Z7773 u30 30),(R Z269 u8 8)⟩,⟨Z1353,(R (R Z4971 u23 23) u87 87),Z1353,Z1353⟩,⟨(R u43 Z2221 43),Z5381,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2928 113),(R (R Z6652 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4184 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1578,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1578,Z1578⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z5525 u23 23) u87 87),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u45 Z3119 45),(R Z7004 u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u72 Z821 72),Z4424,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1858,(R Z5171 u78 78),Z1858,Z1858⟩,⟨(R u49 Z2579 49),Z5631,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3385,(R Z7318 u16 16),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3683,(R Z7526 u92 92),(R u1 Z100 1)⟩,⟨Z1139,Z4732,Z1139,Z1139⟩,⟨Z2052,Z5289,Z2052,Z2052⟩,⟨Z2777,Z5831,Z2777,Z2777⟩⟩,⟨⟨(R u72 Z328 72),Z3878,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u72 Z328 72)⟩,⟨Z1404,Z4993,Z1404,Z1404⟩,⟨Z2242,(R (R Z5419 u23 23) u87 87),Z2242,Z2242⟩,⟨Z2976,(R (R Z6770 u16 16) u30 30),Z2976,Z2976⟩⟩,⟨⟨(R Z586 u16 16),Z4248,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5097 u78 78),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R Z2482 u128 128),(R (R Z5556 u23 23) u87 87),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3202,(R (R (R Z7144 u30 30) u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z920,Z4476,Z920,Z920⟩,⟨Z1884,Z5196,Z1884,Z1884⟩,⟨Z2645,Z5665,Z2645,Z2645⟩,⟨Z3454,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z165,Z3760,(R (R (R Z7604 u30 30) u64 64) u128 128),Z165⟩,⟨(R u29 Z1266 29),(R (R Z4923 u23 23) u87 87),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u72 Z2084 72),Z5324,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2818,(R Z5890 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z392 72),Z4072,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1423,Z5028,Z1423,Z1423⟩,⟨(R u107 Z2278 107),Z5440,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u43 Z3009 43),(R Z6849 u30 30),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z618,Z4320,Z618,Z618⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5117 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z5579 u23 23) u87 87),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3250,Z7196,Z3250,Z3250⟩⟩,⟨⟨Z986,Z4562,Z986,Z986⟩,⟨Z1939,Z5218,Z1939,Z1939⟩,⟨Z2666,Z5703,Z2666,Z2666⟩,⟨Z3501,(R Z7373 u16 16),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3587,(R Z7414 u30 30),(R u65 Z31 65)⟩,⟨(R u88 Z1028 88),Z4616,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1989,Z5244,Z1989,Z1989⟩,⟨(R u113 Z2713 113),Z5772,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3818,(R (R Z7737 u30 30) u92 92),(R u65 Z225 65)⟩,⟨Z1323,Z4953,Z1323,Z1323⟩,⟨(R u106 (R Z2202 u105 105) 106),Z5353,(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,⟨Z2869,(R Z6540 u92 92),Z2869,Z2869⟩⟩,⟨⟨Z476,(R Z4142 u78 78),Z476,Z476⟩,⟨Z1558,(R Z5058 u78 78),Z1558,Z1558⟩,⟨(R u109 (R Z2328 u105 105) 109),Z5507,(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,⟨(R Z3078 u64 64),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z772,(R (R Z4396 u23 23) u87 87),Z772,Z772⟩,⟨(R u107 Z1818 107),(R Z5154 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),Z5612,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3351,(R Z7301 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R Z7458 u30 30),(R u65 Z65 65)⟩,⟨(R u88 Z1123 88),Z4703,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2029,Z5273,Z2029,Z2029⟩,⟨Z2755,Z5797,Z2755,Z2755⟩⟩,⟨⟨(R u72 Z276 72),Z3860,(R Z7777 u30 30),(R u72 Z276 72)⟩,⟨(R Z1357 u92 92),(R (R Z4976 u23 23) u87 87),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2225 43),Z5394,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2946,(R (R Z6700 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z542 107),Z4204,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u29 Z1585 29),(R Z5079 u78 78),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5530 u23 23) u87 87),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3139 109),(R (R Z7026 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4435,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1863,(R Z5183 u78 78),Z1863,Z1863⟩,⟨(R u113 Z2603 113),Z5643,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3413,(R (R Z7323 u16 16) u30 30),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3691,(R (R (R Z7538 u30 30) u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2060,Z5303,Z2060,Z2060⟩,⟨Z2782,Z5837,Z2782,Z2782⟩⟩,⟨⟨(R u72 Z335 72),Z3882,(R (R Z7829 u64 64) u128 128),(R u72 Z335 72)⟩,⟨(R Z1410 u92 92),Z5000,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2250 43),(R (R Z5424 u23 23) u87 87),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u106 Z2984 106),(R Z6777 u16 16),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R Z591 u16 16),Z4266,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R Z5102 u23 23) u78 78) u87 87),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R Z2486 u128 128),(R (R Z5561 u23 23) u87 87),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3206 u128 128),(R Z7175 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z932,Z4496,Z932,Z932⟩,⟨Z1888,Z5201,Z1888,Z1888⟩,⟨Z2649,Z5670,Z2649,Z2649⟩,⟨Z3460,(R (R Z7357 u16 16) u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3764,(R (R Z7631 u64 64) u128 128),(R u72 Z174 72)⟩,⟨Z1284,Z4928,Z1284,Z1284⟩,⟨Z2089,(R (R Z5331 u23 23) u87 87),Z2089,Z2089⟩,⟨Z2830,Z6072,Z2830,Z2830⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z4088,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1427,Z5034,Z1427,Z1427⟩,⟨(R u45 Z2307 45),Z5449,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3028 107),Z6869,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 Z657 109),Z4350,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1744,(R Z5122 u78 78),Z1744,Z1744⟩,⟨(R u113 Z2516 113),(R (R Z5583 u23 23) u87 87),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3260 u128 128),Z7242,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z992,Z4574,Z992,Z992⟩,⟨Z1955,(R (R Z5223 u23 23) u87 87),Z1955,Z1955⟩,⟨Z2671,Z5753,Z2671,Z2671⟩,⟨Z3519,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36991 ok36991)
