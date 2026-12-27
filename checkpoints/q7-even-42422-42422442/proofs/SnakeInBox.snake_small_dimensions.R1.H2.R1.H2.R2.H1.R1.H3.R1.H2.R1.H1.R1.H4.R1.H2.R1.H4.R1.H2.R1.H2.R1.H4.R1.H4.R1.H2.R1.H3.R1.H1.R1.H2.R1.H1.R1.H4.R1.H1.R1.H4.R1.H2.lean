import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s25441 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214866432030) (lf 57349) (lf 57349)) (node (lf 34637770743847) (lf 138551887888456) (lf 34637770743847) (lf 34637770743847)) (node (lf 5436448841) (lf 936856480001851404) (lf 5436448841) (lf 5436448841)) (lf 16175177937)) (node (node (lf 5033517067) (lf 13087014976) (lf 5033517067) (lf 5033517067)) (node (lf 35737953558569) (lf 927853678659469376) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711885001) (lf 8781505953182282924068) (lf 16711885001) (lf 16711885001)) (lf 8255266875)) (node (node (lf 1777801) (lf 1117005965339246622) (lf 1777801) (lf 1777801)) (node (lf 175926223011896) (lf 950360687853895722) (lf 175926223011896) (lf 175926223011896)) (node (lf 15906709733) (lf 8707800052675719594040) (lf 15906709733) (lf 15906709733)) (lf 3293461)) (node (node (lf 31338833174537) (lf 786478) (lf 31338833174537) (lf 31338833174537)) (node (lf 7969930299079227113608) (lf 1062946278210371592) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040943819) (lf 3457359))) (node (node (node (lf 1597587) (lf 131952334995502) (lf 1597587) (lf 1597587)) (node (lf 11879678120) (lf 16107044960) (lf 11879678120) (lf 11879678120)) (node (lf 131955422757064) (lf 792727002435371022) (lf 131955422757064) (lf 131955422757064)) (lf 68727329415253)) (node (node (lf 5301985295) (lf 136352529055840) (lf 5301985295) (lf 5301985295)) (node (lf 34638576115755) (lf 7822338331533634011208) (lf 34638576115755) (lf 34638576115755)) (node (lf 1663131) (lf 846773498377895978) (lf 1663131) (lf 1663131)) (lf 14020088509751603462204)) (node (node (lf 1548437) (lf 113260972589096) (lf 1548437) (lf 1548437)) (node (lf 125908377215173) (lf 129756533489772) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577798375) (lf 8707800055974254477374) (lf 16577798375) (lf 16577798375)) (lf 3309863)) (node (node (lf 128104984289445) (lf 131948912050222) (lf 128104984289445) (lf 128104984289445)) (node (lf 42336231399437) (lf 8781532959386884407304) (lf 42336231399437) (lf 42336231399437)) (lf 139104127639757) (lf 3514795))) (node (node (node (lf 11074183301) (lf 786467) (lf 11074183301) (lf 11074183301)) (node (lf 1089973376418857106) (lf 918834385984782390) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098997070630109332) (lf 7674701296663068655630) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1135041812513980628)) (node (node (lf 12013707411) (lf 6442827806) (lf 12013707411) (lf 12013707411)) (node (lf 9224218816401005428890) (lf 8855392031758801862734) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401457315920) (lf 1044936280431722552) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 137455464202430)) (node (node (lf 1351717) (lf 819749693805674540) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 1044909887320064008) (lf 15503843527) (lf 15503843527)) (lf 108807456308923179341512744) (lf 3211577)) (node (node (lf 102815948431499) (lf 136347495694382) (lf 102815948431499) (lf 102815948431499)) (node (lf 129756332400842) (lf 96766955520012) (lf 129756332400842) (lf 129756332400842)) (lf 1957999) (lf 3441009))) (node (node (node (lf 7305658333200028598407) (lf 954870335600754742) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015777091735) (lf 9298059835337991585850) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023635) (lf 6936723459416915230756) (lf 2023635) (lf 2023635)) (lf 13872496543863466164280)) (node (node (lf 2080563207) (lf 102258876825630) (lf 2080563207) (lf 2080563207)) (node (lf 35738356244527) (lf 936823495659749384) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990891) (lf 1098986073030033476) (lf 1990891) (lf 1990891)) (lf 3449251)) (node (node (lf 88859811120685952419553314) (lf 7527091331768779194412) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 99135754527527676485861384) (lf 6789140484234552836104) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9150666052579048063144) (lf 3178821)) (node (node (lf 33538124849165) (lf 113262180548666) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071971074416656582) (lf 1044928579017981964) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 62129856913489) (lf 3539321)))) (node (node (node (node (lf 1106053) (lf 13087014942) (lf 1106053) (lf 1106053)) (node (lf 61027123585067) (lf 131955086458956) (lf 61027123585067) (lf 61027123585067)) (node (lf 62128917192777) (lf 1062977062656868364) (lf 62128917192777) (lf 62128917192777)) (lf 16175145137)) (node (node (lf 11476885643) (lf 138551552344128) (lf 11476885643) (lf 11476885643)) (node (lf 1405158271937331240) (lf 1135019264605519936) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1007709) (lf 828759099599945766) (lf 1007709) (lf 1007709)) (lf 16980598971)) (node (node (lf 2080595987) (lf 136347495694366) (lf 2080595987) (lf 2080595987)) (node (lf 1614019) (lf 950373881993625642) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 8560172059089269456956) (lf 16443613413) (lf 16443613413)) (lf 3473695)) (node (node (lf 57728185999397) (lf 100059853537326) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443753096) (lf 7674674271766769500168) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9224444023324234301610) (lf 3490133))) (node (node (node (lf 1409359877) (lf 13087719478) (lf 1409359877) (lf 1409359877)) (node (lf 131953275011240) (lf 138554572243056) (lf 131953275011240) (lf 131953275011240)) (node (lf 1990867) (lf 828759097989333006) (lf 1990867) (lf 1990867)) (lf 13724936103172250566740)) (node (node (lf 113259295359110) (lf 927833887449874462) (lf 113259295359110) (lf 113259295359110)) (node (lf 103916399648939) (lf 9298086864632337252424) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321741) (lf 1044931881982558250) (lf 6510321741) (lf 6510321741)) (lf 16980549869)) (node (node (lf 10551960965571011592206) (lf 138549740404776) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125908377182341) (lf 1062965523153518652) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911015) (lf 8781695128555888640080) (lf 16040911015) (lf 16040911015)) (lf 3244331)) (node (node (lf 101716705222793) (lf 109957605818414) (lf 101716705222793) (lf 101716705222793)) (node (lf 59928551661581) (lf 9002947931467330224136) (lf 59928551661581) (lf 59928551661581)) (lf 139104396091597) (lf 3178857))) (node (node (node (lf 1105927) (lf 16107044899) (lf 1105927) (lf 1105927)) (node (lf 31339772796967) (lf 9150539923744552026166) (lf 31339772796967) (lf 31339772796967)) (node (lf 974937) (lf 8781587005880947834894) (lf 974937) (lf 974937)) (lf 16712130803)) (node (node (lf 151734014066692) (lf 12482723870) (lf 151734014066692) (lf 151734014066692)) (node (lf 68723839311931) (lf 1135020364117311566) (lf 68723839311931) (lf 68723839311931)) (node (lf 876647) (lf 882808892869345340) (lf 876647) (lf 876647)) (lf 16980582641)) (node (node (lf 10773348921001831055364) (lf 927836086473179180) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 6124958618387998687240) (lf 1646665) (lf 1646665)) (lf 136904835915977) (lf 3391803)) (node (node (lf 837764100167843978) (lf 12214337590) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 61028331806735) (lf 846766893925957644) (lf 61028331806735) (lf 61028331806735)) (lf 13503521126143666995278) (lf 3539313))) (node (node (node (lf 9740205152082650513412) (lf 107214866481210) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015642841255) (lf 9150512904345811009594) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023575) (lf 8707628904894762926116) (lf 2023575) (lf 2023575)) (lf 16712130805)) (node (node (lf 1499287) (lf 112155286831134) (lf 1499287) (lf 1499287)) (node (lf 35738356146207) (lf 116010289053710) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990819) (lf 1062977067220303976) (lf 1990819) (lf 1990819)) (lf 3178765)) (node (node (lf 100616656707719) (lf 7600977387255553949740) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035271) (lf 792724803009429512) (lf 128107132035271) (lf 128107132035271)) (lf 9150666052578913616040) (lf 3293509)) (node (node (lf 97318390292645) (lf 136351925076026) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071970524325265550) (lf 101166881374220) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 13577312605488510992464) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 918828887084204067) (lf 1597573) (lf 1597573)) (node (lf 61026049777679) (lf 13825212494) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858317001) (lf 7674512145478718750734) (lf 114912858317001) (lf 114912858317001)) (lf 7852679219)) (node (node (lf 5167489029) (lf 112163273048140) (lf 5167489029) (lf 5167489029)) (node (lf 16711622839) (lf 1080980466318344256) (lf 16711622839) (lf 16711622839)) (node (lf 1007691) (lf 1062946280223637542) (lf 1007691) (lf 1007691)) (lf 16846315707)) (node (node (lf 1269907) (lf 774711499179786280) (lf 1269907) (lf 1269907)) (node (lf 46734412161093) (lf 1098994318964588586) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 8781587031169715273788) (lf 16443547813) (lf 16443547813)) (lf 3195173)) (node (node (lf 101716168335525) (lf 102258876825646) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893214411) (lf 8560136001704948105224) (lf 13893214411) (lf 13893214411)) (lf 68727060930605) (lf 3359067))) (node (node (node (lf 2483134469) (lf 13087752250) (lf 2483134469) (lf 2483134469)) (node (lf 11289920815357025861650) (lf 9297996782744185028662) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 102762974726248130400632900) (lf 936845489046421518) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104933028069)) (node (node (lf 5435940877) (lf 918828887084204062) (lf 5435940877) (lf 5435940877)) (node (lf 105015911276699) (lf 1135017065582428232) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389369933) (lf 8707664936990316838954) (lf 8389369933) (lf 8389369933)) (lf 1139548161054703804)) (node (node (lf 303139) (lf 1134999473396121640) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 639585914816921608) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1908841) (lf 3457327)) (node (node (lf 8560118005452542083208) (lf 1117004865827602478) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344827939109294114947084) (lf 96766552817676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104127590573) (lf 3195245))) (node (node (node (lf 9597689991) (lf 16912769148) (lf 9597689991) (lf 9597689991)) (node (lf 34638307680295) (lf 102261024358458) (lf 34638307680295) (lf 34638307680295)) (node (lf 581655) (lf 792723704303091732) (lf 581655) (lf 581655)) (lf 2023667)) (node (node (lf 1220755) (lf 13825064990) (lf 1220755) (lf 1220755)) (node (lf 1423205656064114732) (lf 1135023662652194900) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1925349) (lf 1071960077219250236) (lf 1925349) (lf 1925349)) (lf 3219847)) (node (node (lf 774711505958748292) (lf 102266124582956) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 57730333745221) (lf 7010402333927667777544) (lf 57730333745221) (lf 57730333745221)) (lf 136904835899593) (lf 3350935)) (node (node (lf 1053944578863022218) (lf 116560447045686) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644900102929432590) (lf 1071946878649925644) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507192058063) (lf 3277173))) (node (node (node (lf 11342520453) (lf 954870335869190202) (lf 11342520453) (lf 11342520453)) (node (lf 135801968418983) (lf 9298113878533520130106) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385289) (lf 1044931881579905060) (lf 5973385289) (lf 5973385289)) (lf 16712114409)) (node (node (lf 1237129) (lf 138546787123230) (lf 1237129) (lf 1237129)) (node (lf 34638307647519) (lf 950352989795991572) (lf 34638307647519) (lf 34638307647519)) (node (lf 7852597349) (lf 8707709977384637136946) (lf 7852597349) (lf 7852597349)) (lf 3440913)) (node (node (lf 1035927981128999074) (lf 8855392013067104190508) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107132035269) (lf 7231889363602151653384) (lf 128107132035269) (lf 128107132035269)) (lf 7315742763) (lf 3408201)) (node (node (lf 103915728511141) (lf 13825065024) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465229) (lf 114361021104140) (lf 5436465229) (lf 5436465229)) (lf 132507192107241) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 548910) (lf 1597575) (lf 1597575)) (node (lf 11142328842320922066958) (lf 14227865684) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1080978823360118984) (lf 8781388847497343172622) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16577880243)) (node (node (lf 2080497675) (lf 1080980469741125716) (lf 2080497675) (lf 2080497675)) (node (lf 34638710399027) (lf 136347495694400) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728715) (lf 8707709970787567370278) (lf 1728715) (lf 1728715)) (lf 14020088513050675347548)) (node (node (lf 12550627467) (lf 100066832859176) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115943859833552900) (lf 116011228856382) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 9003074060844199149628) (lf 7047274535) (lf 7047274535)) (lf 3326245)) (node (node (lf 128104984289447) (lf 112155286831150) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893197963) (lf 8560145008904202862600) (lf 13893197963) (lf 13893197963)) (lf 110016382146554406048989228) (lf 3408225))) (node (node (node (lf 4630814725) (lf 13690830915) (lf 4630814725) (lf 4630814725)) (node (lf 133603213598867) (lf 100062001102902) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704738771093) (lf 1098975075632054286) (lf 134704738771093) (lf 134704738771093)) (lf 9298276040563618513108)) (node (node (lf 149538950201352) (lf 100059182383134) (lf 149538950201352) (lf 149538950201352)) (node (lf 7010609527555859234970) (lf 9298113888429124780108) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12986944728738600517712) (lf 8707718980185845383210) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2023663)) (node (node (lf 1351843) (lf 954855486422417448) (lf 1351843) (lf 1351843)) (node (lf 98531217785703672605851654) (lf 96766150148104) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66528037642281) (lf 3195187)) (node (node (lf 90068884532267570048622626) (lf 116554675683374) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 130305886871749) (lf 1044913185854963724) (lf 130305886871749) (lf 130305886871749)) (lf 9298240007368016167084) (lf 3162479))) (node (node (node (lf 11208351879) (lf 100060054945846) (lf 11208351879) (lf 11208351879)) (node (lf 101717107957927) (lf 7600959380553625829434) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777863) (lf 846773496901500948) (lf 1777863) (lf 1777863)) (lf 16577781943)) (node (node (lf 14295408773) (lf 16643981342) (lf 14295408773) (lf 14295408773)) (node (lf 16980091053) (lf 950352988990685192) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 1062953977476120638) (lf 1925351) (lf 1925351)) (lf 3285391)) (node (node (lf 1026915284114751620) (lf 11543511084) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135164195684672269221896) (lf 8781289765007005958152) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 136905372803241) (lf 3473729)) (node (node (lf 59926403964965) (lf 138550679928886) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858267791) (lf 1071947978161569804) (lf 114912858267791) (lf 114912858267791)) (lf 1080995317913796814) (lf 3424633))) (node (node (node (lf 900812293645844612) (lf 1135014320964337722) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9076626847213796245654) (lf 109957605818432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901705) (lf 8707709969688055742500) (lf 8120901705) (lf 8120901705)) (lf 16712016089)) (node (node (lf 1515669) (lf 1080976068271767582) (lf 1515669) (lf 1515669)) (node (lf 1441187619047702584) (lf 950352991003951142) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 7674692312553558081592) (lf 7315693605) (lf 7315693605)) (lf 3178773)) (node (node (lf 1384489) (lf 13422362670) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 855780695350951944) (lf 128106595131529) (lf 128106595131529)) (lf 16846266603) (lf 3391821)) (node (node (lf 8707709976289488486564) (lf 16643981376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223439) (lf 134152230699020) (lf 6510223439) (lf 6510223439)) (lf 16175194321) (lf 1335326))))) (node (node (node (node (node (lf 90119) (lf 13086752798) (lf 90119) (lf 90119)) (node (lf 25841409253391) (lf 113263388508236) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192781) (lf 1044949469739221004) (lf 62128917192781) (lf 62128917192781)) (lf 16175177905)) (node (node (lf 10403045515) (lf 131954482479168) (lf 10403045515) (lf 10403045515)) (node (lf 66524816023607) (lf 112156629106752) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777865) (lf 7674728330355460833316) (lf 1777865) (lf 1777865)) (lf 2072827)) (node (node (lf 1777849) (lf 1135020364117164062) (lf 1777849) (lf 1777849)) (node (lf 565315) (lf 950362886877184042) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 7674701321951836094524) (lf 16443580645) (lf 16443580645)) (lf 3359007)) (node (node (lf 57728185999399) (lf 16107044910) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560226109437932765320) (lf 1098975075229401096) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040943787) (lf 3490127))) (node (node (node (lf 7158066364012550996100) (lf 12214255651) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131953275011240) (lf 16643981408) (lf 131953275011240) (lf 131953275011240)) (node (lf 696403) (lf 7674611224670521081870) (lf 696403) (lf 696403)) (lf 68727597867093)) (node (node (lf 43433863667727) (lf 138551552344160) (lf 43433863667727) (lf 43433863667727)) (node (lf 94905178124558541550600218) (lf 918844281589432392) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056347) (lf 855780697632653354) (lf 2056347) (lf 2056347)) (lf 16980599029)) (node (node (lf 12617728148) (lf 11275075624) (lf 12617728148) (lf 12617728148)) (node (lf 117111478853765) (lf 130856045117550) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 9002947961154144174142) (lf 15638257863) (lf 15638257863)) (lf 3326247)) (node (node (lf 101716168319113) (lf 136347495432238) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162629) (lf 8560226073697495678984) (lf 59928820162629) (lf 59928820162629)) (lf 139104127639725) (lf 3539297))) (node (node (node (lf 13221666949) (lf 1335392) (lf 13221666949) (lf 13221666949)) (node (lf 8929061901273685835922) (lf 9150512902146787754038) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098995421161226388) (lf 7674728318260832927758) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1135043461982748884)) (node (node (lf 12013723795) (lf 136347495284766) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 9150539936938691559502) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 1062950678941237304) (lf 843877) (lf 843877)) (lf 2072825)) (node (node (lf 10773096719422698307588) (lf 837764092583591980) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13893165191) (lf 1062924286097981448) (lf 13893165191) (lf 13893165191)) (lf 108807751456828358694338600) (lf 3227961)) (node (node (lf 129205167038635) (lf 1135039055815114798) (lf 129205167038635) (lf 129205167038635)) (node (lf 129756131049668) (lf 882786895388639244) (lf 129756131049668) (lf 129756131049668)) (lf 62129856929839) (lf 3457393))) (node (node (node (lf 1122313) (lf 1080963973643681827) (lf 1122313) (lf 1122313)) (node (lf 135802505339063) (lf 918836585008037946) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728663) (lf 7674593222366639472676) (lf 1728663) (lf 1728663)) (lf 13872496543863466033208)) (node (node (lf 3691241495) (lf 102261024309278) (lf 3691241495) (lf 3691241495)) (node (lf 35738356244511) (lf 116009885581324) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925315) (lf 1044949474571255888) (lf 1925315) (lf 1925315)) (lf 3514795)) (node (node (lf 88859811084653856798556166) (lf 9150404810258172526636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614661) (lf 6936714436824497684488) (lf 114912455614661) (lf 114912455614661)) (lf 8855486620552901755048) (lf 3195205)) (node (node (lf 59927477723173) (lf 116560715481146) (lf 59927477723173) (lf 59927477723173)) (node (lf 936862535504150670) (lf 1062942977795899404) (lf 936862535504150670) (lf 936862535504150670)) (lf 62129722695761) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 131954482479134) (lf 1138821) (lf 1138821)) (node (lf 61026049810447) (lf 136353133035596) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510223433) (lf 1071984262045827084) (lf 6510223433) (lf 6510223433)) (lf 132506789224625)) (node (node (lf 13624500363) (lf 109964249792584) (lf 13624500363) (lf 13624500363)) (node (lf 1405189058262908968) (lf 1080977167783411776) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 761883) (lf 855780697364217894) (lf 761883) (lf 761883)) (lf 2056435)) (node (node (lf 2080595979) (lf 138546787385374) (lf 2080595979) (lf 2080595979)) (node (lf 1630403) (lf 1044951123436044330) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 8707746011679214305340) (lf 15906676933) (lf 15906676933)) (lf 3490079)) (node (node (lf 57727112224777) (lf 954863182198259758) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 8560117987306438590472) (lf 1663051) (lf 1663051)) (lf 1941613) (lf 3539285))) (node (node (node (lf 2483101701) (lf 12482723875) (lf 2483101701) (lf 2483101701)) (node (lf 11289668611578869858322) (lf 138555109113976) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1728659) (lf 846773496498847758) (lf 1728659) (lf 1728659)) (lf 139104933028083)) (node (node (lf 13825597578) (lf 94561087356958) (lf 13825597578) (lf 13825597578)) (node (lf 103916399583387) (lf 954873078608461896) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389402717) (lf 1062946280492073002) (lf 8389402717) (lf 8389402717)) (lf 16980549821)) (node (node (lf 10551960982613777399830) (lf 837761896110571560) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172896167502018) (lf 950373883335802942) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 8781713142954398154832) (lf 16577781927) (lf 16577781927)) (lf 3309867)) (node (node (lf 128105521225897) (lf 1135017065582231598) (lf 128105521225897) (lf 128105521225897)) (node (lf 100344827939109294114947140) (lf 738668406630367244) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104396091565) (lf 3211625))) (node (node (node (lf 2617319431) (lf 16107044931) (lf 2617319431) (lf 2617319431)) (node (lf 34638441930791) (lf 9298239977124063477814) (lf 34638441930791) (lf 34638441930791)) (node (lf 729111) (lf 8707908115977032499214) (lf 729111) (lf 729111)) (lf 2040055)) (node (node (lf 1243039678052057092) (lf 524318) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 68723570860077) (lf 9150666037728258162766) (lf 68723570860077) (lf 68723570860077)) (node (lf 942183) (lf 936852088397889596) (lf 942183) (lf 942183)) (lf 16913465584)) (node (node (lf 10773348923200854310916) (lf 954857684640055340) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259987013) (lf 6272532570977943535624) (lf 57729259987013) (lf 57729259987013)) (lf 136904835915945) (lf 3178813)) (node (node (lf 1053944578930204834) (lf 109963377180726) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100949364644900102929465414) (lf 882795691481792524) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13503516619794991923246) (lf 3178869))) (node (node (node (lf 11342520455) (lf 900827140340645946) (lf 11342520455) (lf 11342520455)) (node (lf 105015642841239) (lf 954865382027067450) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108004269683425430) (lf 828759099465728036) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 136905775554793)) (node (node (lf 12282159251) (lf 116553870213150) (lf 12282159251) (lf 12282159251)) (node (lf 34638576148527) (lf 950363984509779982) (lf 34638576148527) (lf 34638576148527)) (node (lf 8929278100447367282850) (lf 1071984266475061352) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244301)) (node (node (lf 127005875314855) (lf 7822338316140471222316) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614601) (lf 6936723444023752441864) (lf 114912455614601) (lf 114912455614601)) (lf 1925227) (lf 3342661)) (node (node (lf 103915728511147) (lf 138550948364346) (lf 103915728511147) (lf 103915728511147)) (node (lf 1712209) (lf 103365904662540) (lf 1712209) (lf 1712209)) (lf 1657386792662171728) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 918828892922937388) (lf 1138823) (lf 1138823)) (node (lf 61027123585039) (lf 131955220676686) (lf 61027123585039) (lf 61027123585039)) (node (lf 132505178595533) (lf 792723703900438542) (lf 132505178595533) (lf 132505178595533)) (lf 16577896691)) (node (node (lf 5167751181) (lf 1117004870861127756) (lf 5167751181) (lf 5167751181)) (node (lf 16711622825) (lf 1117009263874179136) (lf 16711622825) (lf 16711622825)) (node (lf 614427) (lf 6936804525309719674918) (lf 614427) (lf 614427)) (lf 16846250171)) (node (node (lf 1269899) (lf 7527046293573482151976) (lf 1269899) (lf 1269899)) (node (lf 46734412128261) (lf 116010423550002) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369543845) (lf 8707908141265799938108) (lf 15369543845) (lf 15369543845)) (lf 3227941)) (node (node (lf 128104447402149) (lf 954865381221548078) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772262603) (lf 8707709954294892953608) (lf 15772262603) (lf 15772262603)) (lf 62129722466349) (lf 3391835))) (node (node (node (lf 4630618117) (lf 1335360) (lf 4630618117) (lf 4630618117)) (node (lf 102816619585683) (lf 918834384642506806) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762089264516544363790356) (lf 1044931880103510030) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104933028053)) (node (node (lf 5435940873) (lf 1080958476085461022) (lf 5435940873) (lf 5435940873)) (node (lf 105015911211163) (lf 9298276015816687157320) (lf 105015911211163) (lf 105015911211163)) (node (lf 794719) (lf 7674692304856976687146) (lf 794719) (lf 794719)) (lf 2056439)) (node (node (lf 319523) (lf 900812290893873192) (lf 319523) (lf 319523)) (node (lf 8412670172895966150788) (lf 738665108095467528) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 66528037642343) (lf 3506479)) (node (node (lf 8560118009301034123400) (lf 113256140750894) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100344827939109294114897932) (lf 846754799297871884) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 130307497500845) (lf 3244397))) (node (node (node (lf 11208302727) (lf 16913031292) (lf 11208302727) (lf 11208302727)) (node (lf 93696104730989123407855638) (lf 1080966172667019322) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974871) (lf 7231862348601457147924) (lf 974871) (lf 974871)) (lf 16577880247)) (node (node (lf 14295408787) (lf 14227767326) (lf 14295408787) (lf 14295408787)) (node (lf 1423205656265465900) (lf 9298239993616737894484) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1990885) (lf 1098981674983522364) (lf 1990885) (lf 1990885)) (lf 3227907)) (node (node (lf 1026915284316102818) (lf 11543248940) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729259970569) (lf 7674485120582419595272) (lf 57729259970569) (lf 57729259970569)) (lf 136904835899561) (lf 3375425)) (node (node (lf 1417261) (lf 12214599734) (lf 1417261) (lf 1417261)) (node (lf 131405666967755) (lf 96768163627020) (lf 131405666967755) (lf 131405666967755)) (lf 16175194319) (lf 3252619))) (node (node (node (lf 13490004101) (lf 107214866743354) (lf 13490004101) (lf 13490004101)) (node (lf 105015642742935) (lf 1080966172667281466) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 1062946280089419812) (lf 8120901717) (lf 8120901717)) (lf 16712114393)) (node (node (lf 1515671) (lf 918844280247222302) (lf 1515671) (lf 1515671)) (node (lf 12819325111) (lf 116010289102868) (lf 12819325111) (lf 12819325111)) (node (lf 7047258181) (lf 7674701316454277955634) (lf 7047258181) (lf 7047258181)) (lf 3457297)) (node (node (lf 1035920284480454790) (lf 12214255662) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912455598217) (lf 7674611221371986198536) (lf 114912455598217) (lf 114912455598217)) (lf 7449960491) (lf 3424585)) (node (node (lf 130304007577765) (lf 14227767360) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750412361) (lf 127555160834060) (lf 53331750412361) (lf 53331750412361)) (lf 16175194349) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 1597486) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594852366) (lf 131955623329876) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1080978823360118984) (lf 792724803412082702) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16846315699)) (node (node (lf 2080497671) (lf 1117009268907638868) (lf 2080497671) (lf 2080497671)) (node (lf 34638710399019) (lf 138546787385408) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056403) (lf 8560226090190170095654) (lf 2056403) (lf 2056403)) (lf 14020088513050675347516)) (node (node (lf 1269909) (lf 102265856147496) (lf 1269909) (lf 1269909)) (node (lf 117111747322053) (lf 116011631509572) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 7674728344649111994430) (lf 7449927719) (lf 7449927719)) (lf 3162407)) (node (node (lf 128104447402121) (lf 113254932676654) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772246155) (lf 8707718961494147710984) (lf 15772246155) (lf 15772246155)) (lf 110016824868412175078228012) (lf 3440993))) (node (node (node (lf 10000343173) (lf 13691805772) (lf 10000343173) (lf 10000343173)) (node (lf 837769598262853778) (lf 1080963973643763766) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704470204565) (lf 7674674275065304383502) (lf 134704470204565) (lf 134704470204565)) (lf 1135043461982863588)) (node (node (lf 149538950184968) (lf 102258474074142) (lf 149538950184968) (lf 149538950184968)) (node (lf 9224227824150620029098) (lf 1080976068271931468) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12986944728738600517712) (lf 7674728333653995716650) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2023615)) (node (node (lf 1368227) (lf 9150539916047970631720) (lf 1368227) (lf 1368227)) (node (lf 13893181639) (lf 846751500762972168) (lf 13893181639) (lf 13893181639)) (lf 62129453998121) (lf 3227955)) (node (node (lf 90068884478223274941366282) (lf 1080980466318344238) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323589) (lf 1062927584632881164) (lf 130306155323589) (lf 130306155323589)) (lf 8855504637150434525356) (lf 3285391))) (node (node (node (lf 13355835527) (lf 107214598045750) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957911) (lf 900822186498523194) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023641) (lf 8707709960891962720276) (lf 2023641) (lf 2023641)) (lf 2039929)) (node (node (lf 14295408773) (lf 16912449566) (lf 14295408773) (lf 14295408773)) (node (lf 138551150198956) (lf 116010289004552) (lf 138551150198956) (lf 138551150198956)) (node (lf 1990887) (lf 1071961176730878014) (lf 1990887) (lf 1990887)) (lf 3293443)) (node (node (lf 1368103) (lf 131952938975276) (lf 1368103) (lf 1368103)) (node (lf 99135754491495030974873608) (lf 792714907404632072) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 132506789159081) (lf 3506497)) (node (node (lf 33538124898317) (lf 12482773050) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405666967695) (lf 96768432095244) (lf 131405666967695) (lf 131405666967695)) (lf 1974385) (lf 3449251))) (node (node (node (lf 1138699) (lf 109964249595968) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651826838) (lf 1080973869248479296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368585) (lf 7674701308757696561188) (lf 14564368585) (lf 14564368585)) (lf 16712016057)) (node (node (lf 1777813) (lf 1117004865827602462) (lf 1777813) (lf 1777813)) (node (lf 1441187619047702584) (lf 116010289250342) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 8707709980683172020280) (lf 7852564549) (lf 7852564549)) (lf 3195157)) (node (node (lf 31338833174565) (lf 13690830894) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668971721) (lf 882802293115224072) (lf 128107668971721) (lf 128107668971721)) (lf 15906726091) (lf 3539277)) (node (node (lf 1062952877965025450) (lf 16912449600) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 7583965263) (lf 936852081955274764) (lf 7583965263) (lf 7583965263)) (lf 16175194289) (lf 1597470))))) (node (node (node (node (node (lf 155655) (lf 109964249595934) (lf 155655) (lf 155655)) (node (lf 61026049810471) (lf 116561923440716) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510223437) (lf 1062963868517138444) (lf 6510223437) (lf 6510223437)) (lf 132507057660081)) (node (node (lf 11476787339) (lf 136350381572160) (lf 11476787339) (lf 11476787339)) (node (lf 66524279136297) (lf 1080976068271767616) (lf 66524279136297) (lf 66524279136297)) (node (lf 2040025) (lf 8560226089090658467876) (lf 2040025) (lf 2040025)) (lf 16980599027)) (node (node (lf 972878684649324680) (lf 116554675683358) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 581699) (lf 950363986388828202) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 8707718990081450033212) (lf 15638241477) (lf 15638241477)) (lf 3408159)) (node (node (lf 57727112241161) (lf 16643981358) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 7674647250169005228040) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846250155) (lf 3539279))) (node (node (node (lf 1089541) (lf 12215148598) (lf 1089541) (lf 1089541)) (node (lf 16107577516) (lf 16912449632) (lf 16107577516) (lf 16107577516)) (node (lf 1745107) (lf 8560054940210190172174) (lf 1745107) (lf 1745107)) (lf 68727329300565)) (node (node (lf 9597698182) (lf 11274616862) (lf 9597698182) (lf 9597698182)) (node (lf 105016045559987) (lf 8855355999663247949896) (lf 105016045559987) (lf 105016045559987)) (node (lf 137453047988378) (lf 882802295396925482) (lf 137453047988378) (lf 137453047988378)) (lf 16980599021)) (node (node (lf 17044242358287) (lf 131952670539816) (lf 17044242358287) (lf 17044242358287)) (node (lf 125908377247941) (lf 950363987328352312) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 8707800059272789360708) (lf 15638257831) (lf 15638257831)) (lf 3162411)) (node (node (lf 128105521160357) (lf 138546787123246) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535388872717) (lf 8707800026287440527368) (lf 44535388872717) (lf 44535388872717)) (lf 130307900154029) (lf 3162467))) (node (node (node (lf 13221798021) (lf 786499) (lf 13221798021) (lf 13221798021)) (node (lf 1499191) (lf 9298086854736732602422) (lf 1499191) (lf 1499191)) (node (lf 729171) (lf 8560226076996030562318) (lf 729171) (lf 729171)) (lf 2023543)) (node (node (lf 12013756563) (lf 138546786975774) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 9298113889528636407886) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 1098979475960266808) (lf 876645) (lf 876645)) (lf 2072817)) (node (node (lf 10773348923201055662114) (lf 900814488306303020) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15503777927) (lf 1071931485486940168) (lf 15503777927) (lf 15503777927)) (lf 136905372803303) (lf 3277113)) (node (node (lf 129204227498123) (lf 1135043453861691438) (lf 129204227498123) (lf 129204227498123)) (node (lf 129756332400836) (lf 765702099425329164) (lf 129756332400836) (lf 129756332400836)) (lf 62129856897071) (lf 3482023))) (node (node (node (lf 2751537159) (lf 1080963977066709046) (lf 2751537159) (lf 2751537159)) (node (lf 101717107859607) (lf 7822347331036307374138) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023623) (lf 792727003911766052) (lf 2023623) (lf 2023623)) (lf 13872496543862660726840)) (node (node (lf 1237139) (lf 1116994970222805022) (lf 1237139) (lf 1237139)) (node (lf 35738356211759) (lf 14161412108) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925283) (lf 1062963873080770640) (lf 1925283) (lf 1925283)) (lf 3178761)) (node (node (lf 88859811120682653817520134) (lf 837764092986343468) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147973) (lf 7674584199774221926408) (lf 128106595147973) (lf 128106595147973)) (lf 9150634525732254580904) (lf 3227973)) (node (node (lf 59926403915789) (lf 12483035194) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071971074416656526) (lf 1071950177184858124) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 13577312605488510992464) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 136352529055774) (lf 1204357) (lf 1204357)) (node (lf 34637770711055) (lf 138552156323916) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583965257) (lf 1071986461069115404) (lf 7583965257) (lf 7583965257)) (lf 16174948529)) (node (node (lf 909820593553129611) (lf 1117002671837872200) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1405189058732695592) (lf 1117005965339246656) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 680011) (lf 936845490657034278) (lf 680011) (lf 680011)) (lf 2056427)) (node (node (lf 3959676955) (lf 1135039055815114782) (lf 3959676955) (lf 3959676955)) (node (lf 1663171) (lf 1062965521945559082) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 8560226102284798001212) (lf 15906676901) (lf 15906676901)) (lf 3522847)) (node (node (lf 57728185999369) (lf 1080963973643681838) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302231115) (lf 7231970428395444469768) (lf 5302231115) (lf 5302231115)) (lf 68727060930667) (lf 3359063))) (node (node (node (lf 4630585349) (lf 12483584058) (lf 4630585349) (lf 4630585349)) (node (lf 11289920815357227327522) (lf 837769590544482358) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1744981) (lf 855780695753605134) (lf 1744981) (lf 1744981)) (lf 136905641320661)) (node (node (lf 13825597574) (lf 11543085086) (lf 13825597574) (lf 13825597574)) (node (lf 138001394393259) (lf 9298113886230101524552) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241820749) (lf 1071953479746830378) (lf 6241820749) (lf 6241820749)) (lf 16980484285)) (node (node (lf 10551960982613777399822) (lf 954855485616947240) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7822338331541218279556) (lf 1062965523287736382) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 9003074071839315427408) (lf 15503777959) (lf 15503777959)) (lf 3326251)) (node (node (lf 128104984289417) (lf 927853678659469358) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344237589254090412032012) (lf 747675606019325964) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132507057627309) (lf 3342697))) (node (node (node (lf 2617368583) (lf 16644333688) (lf 2617368583) (lf 2617368583)) (node (lf 31339772698647) (lf 900822184887844922) (lf 31339772698647) (lf 31339772698647)) (node (lf 679959) (lf 8781695092272004923406) (lf 679959) (lf 679959)) (lf 16712130791)) (node (node (lf 1243039678052057092) (lf 13422362654) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 68723839311917) (lf 9298239990318203011150) (lf 68723839311917) (lf 68723839311917)) (node (lf 106994141370981130044981282) (lf 1044938479454978108) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162371)) (node (node (lf 95119098552453) (lf 1080958476085477420) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874309) (lf 792711608869699592) (lf 57729796874309) (lf 57729796874309)) (lf 128108608430249) (lf 3244349)) (node (node (lf 1053936882281627786) (lf 112162400469046) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100948774286038799349235726) (lf 936838887815544844) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16175194347) (lf 3195253))) (node (node (node (lf 13490004103) (lf 918841538850160698) (lf 13490004103) (lf 13490004103)) (node (lf 135802505322675) (lf 8855392020763685584954) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777753) (lf 846773497975242788) (lf 1777753) (lf 1777753)) (lf 16712130793)) (node (node (lf 12282159239) (lf 6442975262) (lf 12282159239) (lf 12282159239)) (node (lf 34638576148511) (lf 936826793389326350) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 1071986465498316908) (lf 1876069) (lf 1876069)) (lf 3293453)) (node (node (lf 127005875298439) (lf 8855355984270085161004) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595147913) (lf 7674593206973476683784) (lf 128106595147913) (lf 128106595147913)) (lf 7449976939) (lf 3211591)) (node (node (lf 130304007577771) (lf 13422362688) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750412365) (lf 104465416306700) (lf 53331750412365) (lf 53331750412365)) (lf 1657386792662138960) (lf 3473789)))) (node (node (node (node (lf 1204359) (lf 376867) (lf 1204359) (lf 1204359)) (node (lf 11142112669538808283150) (lf 136353267253326) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 132505178595529) (lf 7674584203072756809742) (lf 132505178595529) (lf 132505178595529)) (lf 16846332147)) (node (node (lf 9887797121270128132100) (lf 1135019269370642508) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 136351858475176) (lf 1135023662652096576) (lf 136351858475176) (lf 136351858475176)) (node (lf 1007643) (lf 7674692302657953431590) (lf 1007643) (lf 1007643)) (lf 2072701)) (node (node (lf 1532059) (lf 11274666024) (lf 1532059) (lf 1532059)) (node (lf 97926681079912863791333380) (lf 116010826203192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 8781695117560772362300) (lf 7449944167) (lf 7449944167)) (lf 3260709)) (node (node (lf 101716705222823) (lf 102261024309294) (lf 101716705222823) (lf 101716705222823)) (node (lf 13758980235) (lf 7231979435594699227144) (lf 13758980235) (lf 13758980235)) (lf 68726792233005) (lf 3318163))) (node (node (node (lf 2483200005) (lf 1597504) (lf 2483200005) (lf 2483200005)) (node (lf 133603213631667) (lf 927841584031465526) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400632852) (lf 1062946278613024782) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905641205973)) (node (node (lf 5435924489) (lf 1116987273641295902) (lf 5435924489) (lf 5435924489)) (node (lf 138001528610987) (lf 927853679867445324) (lf 138001528610987) (lf 138001528610987)) (node (lf 778319) (lf 8707709972986590625834) (lf 778319) (lf 778319)) (lf 2056431)) (node (node (lf 352291) (lf 927833888658145320) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 747672307484426248) (lf 1630279) (lf 1630279)) (lf 62129454227529) (lf 3522863)) (node (node (lf 1400875) (lf 1117005965339246638) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 855761998686830604) (lf 114912724082885) (lf 114912724082885)) (lf 139104127393965) (lf 3309933))) (node (node (node (lf 13355786375) (lf 100059853537315) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123407757334) (lf 1116994970222854202) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038938879508502) (lf 792724803814735892) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2023655)) (node (node (lf 1220741) (lf 786462) (lf 1220741) (lf 1220741)) (node (lf 12685107373) (lf 9298276022413756923988) (lf 12685107373) (lf 12685107373)) (node (lf 1876163) (lf 936853187909517374) (lf 1876163) (lf 1876163)) (lf 3252619)) (node (node (lf 8412490009117514285188) (lf 112161729380396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874249) (lf 8559928836122088685576) (lf 57729796874249) (lf 57729796874249)) (lf 128108474212521) (lf 3408193)) (node (node (lf 33538124898341) (lf 131953610063926) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912858300559) (lf 936839987327189004) (lf 114912858300559) (lf 114912858300559)) (lf 16040943823) (lf 3375481))) (node (node (node (lf 110512261111941) (lf 1116999922454822970) (lf 110512261111941) (lf 110512261111941)) (node (lf 135802505322663) (lf 1116994970223116346) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288969) (lf 6936804524210208047140) (lf 6510288969) (lf 6510288969)) (lf 16712114361)) (node (node (lf 12416376969) (lf 927853678659469342) (lf 12416376969) (lf 12416376969)) (node (lf 12819316918) (lf 950352990869733412) (lf 12819316918) (lf 12819316918)) (node (lf 7047258149) (lf 8707718984583891894322) (lf 7047258149) (lf 7047258149)) (lf 3490065)) (node (node (lf 8486322021408760414342) (lf 12482723886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668906181) (lf 828759097586679816) (lf 128107668906181) (lf 128107668906181)) (lf 7181262891) (lf 3457353)) (node (node (lf 130304812916909) (lf 786496) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436465225) (lf 129754184122380) (lf 5436465225) (lf 5436465225)) (lf 132507192107185) (lf 94568939094046)))) (node (node (node (node (lf 1335435) (lf 102259078152238) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594819598) (lf 136353669906516) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131955422773452) (lf 7674593210272011567118) (lf 131955422773452) (lf 131955422773452)) (lf 9224480056519836713138)) (node (node (lf 3154370575) (lf 1135023665269669972) (lf 3154370575) (lf 3154370575)) (node (lf 33539064487979) (lf 1135039055815114816) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728667) (lf 8707800042780114944038) (lf 1728667) (lf 1728667)) (lf 14020088513050675216444)) (node (node (lf 1548443) (lf 11274813480) (lf 1548443) (lf 1548443)) (node (lf 125907840344261) (lf 116012436815952) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 8560172060188781084734) (lf 6912794663) (lf 6912794663)) (lf 3211559)) (node (node (lf 101716705222821) (lf 116553870213166) (lf 101716705222821) (lf 101716705222821)) (node (lf 8634004080183119200394) (lf 8781505937789120135176) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507057873101) (lf 3473761))) (node (node (node (lf 11074084997) (lf 13826023502) (lf 11074084997) (lf 11074084997)) (node (lf 1089973376620322978) (lf 1116992771199598646) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1098997070630109380) (lf 7674692289463813898254) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1135043461982863572)) (node (node (lf 1204243) (lf 4295344158) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029082) (lf 1117004865827766348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585320401457348696) (lf 8560226092389193351210) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1958079)) (node (node (lf 1400995) (lf 1080956277062631464) (lf 1400995) (lf 1400995)) (node (lf 15503794375) (lf 855758700151930888) (lf 15503794375) (lf 15503794375)) (lf 66527500509225) (lf 3359031)) (node (node (lf 90068884532266470469812234) (lf 1135023662652096558) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1062963875027697860) (lf 1071934784021839884) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 9298240007368015970476) (lf 3375473))) (node (node (node (lf 11208417415) (lf 900827140072210486) (lf 11208417415) (lf 11208417415)) (node (lf 135802102669491) (lf 8855337977568157040698) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777815) (lf 8707800032884510294036) (lf 1777815) (lf 1777815)) (lf 66528306077753)) (node (node (lf 1237015) (lf 837769590141796382) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 936823494854443016) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 936856486444400708) (lf 1892547) (lf 1892547)) (lf 3326211)) (node (node (lf 30239724216359) (lf 136350985551916) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527523827993837576) (lf 7674512142180183867400) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 136904835670185) (lf 3522881)) (node (node (lf 59927477723179) (lf 109963645616186) (lf 59927477723179) (lf 59927477723179)) (node (lf 113813078204559) (lf 846770192460890124) (lf 113813078204559) (lf 113813078204559)) (lf 62129856946281) (lf 3473785))) (node (node (node (lf 2885787659) (lf 112163272884288) (lf 2885787659) (lf 2885787659)) (node (lf 9076653868811560468630) (lf 1117002666804314176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885013) (lf 8560145024297365651492) (lf 16711885013) (lf 16711885013)) (lf 9187586568371679461560)) (node (node (lf 12416360585) (lf 1135019264605519902) (lf 12416360585) (lf 12416360585)) (node (lf 175926223028284) (lf 116010289283114) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852564517) (lf 7674701319752812838968) (lf 7852564517) (lf 7852564517)) (lf 3227925)) (node (node (lf 22542605918217) (lf 13825065006) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035209) (lf 936845488643768328) (lf 128107132035209) (lf 128107132035209)) (lf 15906726059) (lf 3359055)) (node (node (lf 1062952877763674276) (lf 13422559304) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395977) (lf 1062952873400696844) (lf 53331750395977) (lf 53331750395977)) (lf 132507191877809) (lf 100066497314846))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 116561319460894) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637770743823) (lf 13690994764) (lf 34637770743823) (lf 34637770743823)) (node (lf 7583965261) (lf 1071971067906097164) (lf 7583965261) (lf 7583965261)) (lf 16175145169)) (node (node (lf 13624270987) (lf 136352529055808) (lf 13624270987) (lf 13624270987)) (node (lf 66524816023593) (lf 1117004865827602496) (lf 66524816023593) (lf 66524816023593)) (node (lf 761931) (lf 8707800041680603316260) (lf 761931) (lf 761931)) (lf 16980599019)) (node (node (lf 1269787) (lf 1135023662652096542) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 950367284923760682) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 7674728343549600366652) (lf 15638241445) (lf 15638241445)) (lf 3440927)) (node (node (lf 31338833158153) (lf 16912449582) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769480) (lf 6936804508817045258248) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15772246187) (lf 3391829))) (node (node (node (lf 872488965) (lf 12214362166) (lf 872488965) (lf 872488965)) (node (lf 16107577512) (lf 136355548954736) (lf 16107577512) (lf 16107577512)) (node (lf 1728707) (lf 8781415869095107444750) (lf 1728707) (lf 1728707)) (lf 13724918087124272316500)) (node (node (lf 113259295359110) (lf 92363272028190) (lf 113259295359110) (lf 113259295359110)) (node (lf 105016045559979) (lf 9150512912042392404040) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321749) (lf 936845490925469738) (lf 6510321749) (lf 6510321749)) (lf 139105067180221)) (node (node (lf 34636696870927) (lf 136350717116456) (lf 34636696870927) (lf 34636696870927)) (node (lf 117111747289221) (lf 950373883201585212) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 8707908152260916215888) (lf 16040911047) (lf 16040911047)) (lf 3195179)) (node (node (lf 128104447385737) (lf 918844280247222318) (lf 128104447385737) (lf 128104447385737)) (node (lf 51132458639373) (lf 8781587002582412951560) (lf 51132458639373) (lf 51132458639373)) (lf 132507057823949) (lf 3309923))) (node (node (node (lf 882795696851320965) (lf 1597536) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 34638441930803) (lf 8855392018564662329398) (lf 34638441930803) (lf 34638441930803)) (node (lf 729159) (lf 8707800029585975410702) (lf 729159) (lf 729159)) (lf 8121147447)) (node (node (lf 1220629) (lf 12214255646) (lf 1220629) (lf 1220629)) (node (lf 35738222026797) (lf 1080977167783559246) (lf 35738222026797) (lf 35738222026797)) (node (lf 942181) (lf 855787295105073212) (lf 942181) (lf 942181)) (lf 2040049)) (node (node (lf 88255274378863047984037892) (lf 918828887084220460) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 6051171642093026263048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132506789404873) (lf 3359035)) (node (node (lf 129205167022219) (lf 102266795671606) (lf 129205167022219) (lf 129205167022219)) (node (lf 1695823) (lf 96768029392908) (lf 1695823) (lf 1695823)) (lf 62129856700463) (lf 3506545))) (node (node (node (lf 4899282953) (lf 1080963973643788342) (lf 4899282953) (lf 4899282953)) (node (lf 135802102669479) (lf 8855364999165921312826) (lf 135802102669479) (lf 135802102669479)) (node (lf 1630359) (lf 6936741473815424745508) (lf 1630359) (lf 1630359)) (lf 13872496542763149099064)) (node (node (lf 1237127) (lf 109955995140126) (lf 1237127) (lf 1237127)) (node (lf 35738356211743) (lf 950352989393338382) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990851) (lf 1071971072335528016) (lf 1990851) (lf 1990851)) (lf 3293449)) (node (node (lf 88859811120685952352403462) (lf 7822320301741961707564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 8707601867903835865096) (lf 110514274869385) (lf 110514274869385)) (lf 9150666052579047833768) (lf 3260741)) (node (node (lf 59927477723149) (lf 131953878499386) (lf 59927477723149) (lf 59927477723149)) (node (lf 1071971074416623758) (lf 97868346441740) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1657386792662171752) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 11544059948) (lf 1335429) (lf 1335429)) (node (lf 61027123585063) (lf 116562057658446) (lf 61027123585063) (lf 61027123585063)) (node (lf 7584096337) (lf 792714907807285262) (lf 7584096337) (lf 7584096337)) (lf 1990771)) (node (node (lf 5167489035) (lf 1135017068199903304) (lf 5167489035) (lf 5167489035)) (node (lf 12416639145) (lf 1135020364117164096) (lf 12416639145) (lf 12416639145)) (node (lf 679963) (lf 1044931881714122790) (lf 679963) (lf 679963)) (lf 2056379)) (node (node (lf 3959644179) (lf 94569274638376) (lf 3959644179) (lf 3959644179)) (node (lf 1613893) (lf 1071972721200316458) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 8707800054874742849596) (lf 16443547845) (lf 16443547845)) (lf 3178789)) (node (node (lf 97318121824421) (lf 1135007169977434158) (lf 97318121824421) (lf 97318121824421)) (node (lf 99740291179273090748661770) (lf 7674692286165279014920) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 68727060930637) (lf 3424599))) (node (node (node (lf 1409392645) (lf 12482797626) (lf 1409392645) (lf 1409392645)) (node (lf 11289920813158002606098) (lf 7822257256844736544822) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327135043605) (lf 882802293517877262) (lf 64327135043605) (lf 64327135043605)) (lf 139104664576213)) (node (node (lf 1006739465) (lf 900814488306286622) (lf 1006739465) (lf 1006739465)) (node (lf 105015911276715) (lf 1080973869248675912) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389369941) (lf 1098975077511102506) (lf 8389369941) (lf 8389369941)) (lf 139104664527037)) (node (node (lf 10551960982613777367054) (lf 92365419708456) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412634141899923931268) (lf 1062965524495695952) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9076870068535266164902) (lf 3359023)) (node (node (lf 6789194545579406164104) (lf 112156629106734) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100344827885064449117683724) (lf 765690004797243404) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 139104127590605) (lf 3178861))) (node (node (node (lf 4765048839) (lf 16644595832) (lf 4765048839) (lf 4765048839)) (node (lf 65424767508519) (lf 954865381221597242) (lf 65424767508519) (lf 65424767508519)) (node (lf 974919) (lf 8781713106670514438158) (lf 974919) (lf 974919)) (lf 16712130743)) (node (node (lf 151738241949700) (lf 13690830878) (lf 151738241949700) (lf 151738241949700)) (node (lf 1423172670715281452) (lf 9298276019115222040654) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1892581) (lf 1062952877964492860) (lf 1892581) (lf 1892581)) (lf 3187075)) (node (node (lf 125905692598437) (lf 100067101294636) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120437257) (lf 6936615357632695353352) (lf 44535120437257) (lf 44535120437257)) (lf 132506789388489) (lf 3277117)) (node (node (lf 8633913990596238000266) (lf 113261912113206) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929465358) (lf 1062939679260966924) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16175194343) (lf 3228021))) (node (node (node (lf 110512261111943) (lf 954865386523361338) (lf 110512261111943) (lf 110512261111943)) (node (lf 100617327796375) (lf 9150539925943575281722) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288981) (lf 936845490522816548) (lf 6510288981) (lf 6510288981)) (lf 16712130745)) (node (node (lf 1237141) (lf 136347495432222) (lf 1237141) (lf 1237141)) (node (lf 34638576082975) (lf 950373880114577422) (lf 34638576082975) (lf 34638576082975)) (node (lf 7315726437) (lf 1099008063262589036) (lf 7315726437) (lf 7315726437)) (lf 3375377)) (node (node (lf 819747502366670982) (lf 9150503889449974857772) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 119311039013061) (lf 792727002032717832) (lf 119311039013061) (lf 119311039013061)) (lf 7315742795) (lf 3342663)) (node (node (lf 130303739125925) (lf 13690830912) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434573) (lf 107763951239180) (lf 62127843434573) (lf 62127843434573)) (lf 1657386792527921232) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 1335342) (lf 1335431) (lf 1335431)) (node (lf 11142328850567594852390) (lf 138552290541646) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 132505178579145) (lf 8560027918612425900046) (lf 132505178579145) (lf 132505178579145)) (lf 16443662515)) (node (node (lf 1171471) (lf 116561319559252) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 131948912312384) (lf 1531963) (lf 1531963)) (node (lf 104576584825608356753915930) (lf 8560136018197622521894) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 68727329366077)) (node (node (lf 12550627475) (lf 92365419561000) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115941660810297348) (lf 116011094638652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 8781713131959281877052) (lf 7047274567) (lf 7047274567)) (lf 3309861)) (node (node (lf 97318121824393) (lf 1116994970222805038) (lf 97318121824393) (lf 97318121824393)) (node (lf 15772278987) (lf 7674701293364533772296) (lf 15772278987) (lf 15772278987)) (lf 110016824881924623630630956) (lf 3375457))) (node (node (node (lf 4630683653) (lf 13690830883) (lf 4630683653) (lf 4630683653)) (node (lf 133602945163411) (lf 954863182198341686) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704738771141) (lf 1071953477867782158) (lf 134704738771141) (lf 134704738771141)) (lf 139104664461525)) (node (node (lf 149538950201356) (lf 376862) (lf 149538950201356) (lf 149538950201356)) (node (lf 102816351084699) (lf 8855365009061525962828) (lf 102816351084699) (lf 102816351084699)) (node (lf 778271) (lf 7674701312056231444522) (lf 778271) (lf 778271)) (lf 2056383)) (node (node (lf 417827) (lf 8855364989270316662824) (lf 417827) (lf 417827)) (node (lf 5302198343) (lf 765686706262343688) (lf 5302198343) (lf 5302198343)) (lf 66528037642313) (lf 3162419)) (node (node (lf 90067113590792198824411146) (lf 1135020364117164078) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323595) (lf 936826793187459084) (lf 130306155323595) (lf 130306155323595)) (lf 9298240007368016167116) (lf 3342701))) (node (node (node (lf 10134610055) (lf 100066497396790) (lf 10134610055) (lf 10134610055)) (node (lf 105015777091763) (lf 1135009369000771642) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777875) (lf 792727002838024212) (lf 1777875) (lf 1777875)) (lf 2023607)) (node (node (lf 1745045) (lf 16107044894) (lf 1745045) (lf 1745045)) (node (lf 16980091067) (lf 1135043453861691488) (lf 16980091067) (lf 16980091067)) (node (lf 1876131) (lf 1044939578966605886) (lf 1876131) (lf 1876131)) (lf 3260675)) (node (node (lf 1026913085091496068) (lf 116559775957036) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99135754527527676485877828) (lf 8707502788712033533960) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 136905372803273) (lf 3440961)) (node (node (lf 24741897609229) (lf 136351656640566) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405666967751) (lf 1044926379994693644) (lf 131405666967751) (lf 131405666967751)) (lf 16040911055) (lf 3408249))) (node (node (node (lf 13490266249) (lf 1135009371618508858) (lf 13490266249) (lf 13490266249)) (node (lf 9076653869361651925142) (lf 1135009369001033786) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967257) (lf 7674692301558441803812) (lf 8120967257) (lf 8120967257)) (lf 136905641238713)) (node (node (lf 1220745) (lf 112156629106718) (lf 1220745) (lf 1220745)) (node (lf 35738356260921) (lf 116010289233956) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315693637) (lf 8707800049377184710706) (lf 7315693637) (lf 7315693637)) (lf 3522833)) (node (node (lf 1035927981061849222) (lf 524334) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502109321) (lf 846773496096194568) (lf 119310502109321) (lf 119310502109321)) (lf 16040960235) (lf 3342667)) (node (node (lf 846773498580123812) (lf 16107044928) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 62128917192783) (lf 130853695766540) (lf 62128917192783) (lf 62128917192783)) (lf 132507192074417) (lf 107213926793246)))) (node (node (node (node (lf 1597579) (lf 10939269166) (lf 1597579) (lf 1597579)) (node (lf 132503030833321) (lf 138552693194836) (lf 132503030833321) (lf 132503030833321)) (node (lf 131955422773448) (lf 8560036925811680657422) (lf 131955422773448) (lf 131955422773448)) (lf 2007157)) (node (node (lf 5301854223) (lf 1135023667417153620) (lf 5301854223) (lf 5301854223)) (node (lf 67624059232299) (lf 1135043453861691456) (lf 67624059232299) (lf 67624059232299)) (node (lf 2056395) (lf 801737502104109098) (lf 2056395) (lf 2056395)) (lf 14020088513050138345532)) (node (node (lf 12684845205) (lf 109962437656616) (lf 12684845205) (lf 12684845205)) (node (lf 112713432342661) (lf 127557510234216) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 8560226103384309628990) (lf 16040927463) (lf 16040927463)) (lf 3227943)) (node (node (lf 97318121808009) (lf 6442975278) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 7674728314962298044424) (lf 1679437) (lf 1679437)) (lf 132507057873069) (lf 3490145))) (node (node (node (lf 13221568645) (lf 14228676692) (lf 13221568645) (lf 13221568645)) (node (lf 1089971177395601554) (lf 1135007169977516086) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 972894631594852500) (lf 8707709957593427836942) (lf 972894631594852500) (lf 972894631594852500)) (lf 1117027414004498644)) (node (node (lf 3422724115) (lf 112155286683678) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150619963546) (lf 1135019264605683788) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401457348688) (lf 936849889374634040) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 16846282943)) (node (node (lf 1466531) (lf 11543101484) (lf 1466531) (lf 1466531)) (node (lf 13490512007) (lf 936823494652559368) (lf 13490512007) (lf 13490512007)) (lf 108807751488355205487820840) (lf 3178809)) (node (node (lf 90068884532267569981440010) (lf 131948912312366) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362968260804) (lf 738671705165299724) (lf 114362968260804) (lf 114362968260804)) (lf 9298240007367613317292) (lf 3408241))) (node (node (node (lf 13356032135) (lf 918841538581725238) (lf 13356032135) (lf 13356032135)) (node (lf 105015777091751) (lf 9150485882748046737466) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728711) (lf 792724804888477732) (lf 1728711) (lf 1728711)) (lf 13872496543863466164312)) (node (node (lf 2080563219) (lf 100059853537310) (lf 2080563219) (lf 2080563219)) (node (lf 35738356244535) (lf 950373879711924232) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892515) (lf 1044942877501489220) (lf 1892515) (lf 1892515)) (lf 3350935)) (node (node (lf 88858040197222780681601030) (lf 138550008840236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99135754527527676485877768) (lf 792723703497785352) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 9150666052579048063176) (lf 3547567)) (node (node (lf 59926403964941) (lf 112162668904506) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532717199) (lf 936842186350477324) (lf 131405532717199) (lf 131405532717199)) (lf 62129856946257) (lf 3506553))) (node (node (node (lf 2885804043) (lf 116561319460928) (lf 2885804043) (lf 2885804043)) (node (lf 1515577) (lf 1135017065582231616) (lf 1515577) (lf 1515577)) (node (lf 1777877) (lf 8707718976887310499876) (lf 1777877) (lf 1777877)) (lf 8389615675)) (node (node (lf 1515657) (lf 113256140750878) (lf 1515657) (lf 1515657)) (node (lf 175926223028280) (lf 950357389318963242) (lf 175926223028280) (lf 175926223028280)) (node (lf 6778560549) (lf 8707718987882426777656) (lf 6778560549) (lf 6778560549)) (lf 3277077)) (node (node (lf 57727112241189) (lf 14227767342) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769540) (lf 1044931879700856840) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16846282987) (lf 3440975)) (node (node (lf 1062952877965025444) (lf 136352864600136) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 62127843418185) (lf 936853181466918924) (lf 62127843418185) (lf 62127843418185)) (lf 132507057856689) (lf 107214597963806))))))
set_option maxRecDepth 524288 in
private def p25441 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2db40a88b5d0c1e244c5c4861f0ec22e143d4824504962e5c1278b8f049a2e8c0d08811173e10bc4b484f18bfe088a1a8c7cf0dd109363078761170a09144898b8904962e5c1278b8f049a1a5c6ca8ba4849b183c4898b890306146432e84f102a22d742c085430692365c31487cb0d9e1c6c126424f827216fa126c60f12262e2432e84f102a22d740c185190b02150c1a48d970c521f4436c87670a7e093c126861f15c22b7456f8d9d0b962e7c181803706a20d2c18c84550f1e1b843bf84430ad2255c2c98ba48b970c240228513065d15a63dc85db0a322b8428685bb0ad615dc2be8ba716e615a46bb85cb071a0f326cec15116ba0e7c6ce8b9f060600dc18c4d9d82a22b7c18480450a260cc46cdc47f0881366635e8ba69b2f10b42178b9f0f9b0c24022851306611606307891317121974278815116ba04e43d586d10f9a16043144d958c0608923d4c15116ba183c09c87a90b0310bc2c047a996da183c09c87a90b032e7c02285808f5336040d08ba30a32183c4898b890cba13c40bc813302a22d7401b8d950bb614fc3d487ab0d9e1b4438d86fb071200140664d958c1e08926c0c60f044125ae09c850702a525a659f8b9f15be2e941e283a903ce110c4b547cf8fc61c923b0c13302a22d743078913171202fc3088249045e1cdc36787610f961f3c4088b9f060613ec01b842f0c4e0c5c32d865d06922e8c30485668f9f183c4898b89049204cc308815116ba02fc11787370d9e1ea40bc81a1174613c432e85190a7e176c11241518c1e04e40208151174a14340ac4151967e162c020860f122604e44b48b7302b205443e784d30a0e144c288818f03ce2e7c1e28b8f075236045d48b89174619745058b6d170a09244e6864f04f2117433e4d8f82e6004c0e6496983be1f3e2c580410c1e04e40ac85130f4b2e7c1d483c512a9183e09c81d303e607c40f48ba5171e2cfc5b9857100fa25a43078b9f0612144c0ab8179031e06740d08b6d17122e8c28c87a516ba36543e783311b1e364a3e7c4ef061210b421d8ba90d2e197431487cd0f9e1b4436a87ab0f66150c2cd8349073e0cba6c9c3091b260cca6cac135017a03045c2829d049206f439487d30e7608aa6c9c023072a0f026c7c33f1aff120c1c347a5974613bc1848571167e2e3c0e980c7005e1e946bf8b851b1e0e7c197833308f60e1c19f8d919aaa048a6c7c61700fa15c409a80950dd21b3c39281bd052e090406281229aff2ea434b8b5d005e01f42b881d315be35fc2cd80950f6a1bb63ca86ec9aff0c241cf832f06661ebe23d84408f4b00bc184807d026a0a7405f81bd0e4a1b3c37486f9012a03341cf842d06651d963e987648c1f2cfc01981f3174a0ea427b830303e22e3c0f48b7312d201f42b8813503a604e4307815709a614445d486970b361ebc3d986cf0daa1c943b281bd06320a5c14e842f170a35fc5ae460f967e00cc0f98ba5075207c40f48b7300fa074c09c8179031e06845b68ba30a32183c3678d7c8c1f2e9459f84f7060601f42b88135171e1c6c39287a51aee06f42668b53052e0a743078b850482363600a8d8b803602924b4c07d0ae204d40e98139001a00940228041173e2d7418184f70752025437486eb0d9e1b543928765037a0c6414b829d085e2e145d489478c2e0902489c19d027220445cf8913128e054a4b0c1c916e5251e0208b5d167e0094005830302721344276850d0a222e945d483a9085e0c643b286d50dd607345b9807d03be0252489c19d102704e40a84811827201142898154838f251c409820504222dcc5a981c7010a07220e3c583174e15f45d2856b128e071c5b6820f16fa2e5c1578b8510220bcc4b04811902209240ae8b89122606740d58b65174613e42ee8599028a17263d983c78fa61c4a0e3c5830b0e251c4b481c7174e15f45d2856b09b2204c02c817316fa063c0cc8b65174613e42ee85150b321ebc36780a90f720f1c2e4496996a60f944b480a31161362627c80350295361e2c3808b039d361630b82a90481360e1548b8e9b030aa46bfc0c1048135f637480949af72d4c5d380851af3160c0e645bf854a08ec11e800d09a605622dec5bd09a216fa6bbc135009a080c0b14d758dde02b63f98702815702ac00980ac9ae7185c31f4d71827e044408a82409adf012c28c81629adb157c0d0850103f935ae0898d69811612925d0c0850afa07425b8c2ff0fb21f6c3ab47758f8a1dd22b4c569040a2e9c1a68ba08ad32dcc1a68b708acf15a426785669acf18341134d6586ea0d942354d638b0617626b0c2af048613840e84d5f8d261a4427543898a3205921c1c38908b20e0a6aec3090876143c1994d5b8272160628981588aff16042bf84a49ab30e5c252857f07d1355e24181049aab044408980229aa71e646a8c7eb0f0d353e3f587988f070e641f446b388d61acc25246e38dc61e0a6a6c33b072210441f14d4b8d121ac26a4c3910779351e5b48b7503062dfa6a2c58303a10aee0e481cd022a16142c384a485570aac04481ce85730aec25182b89a8716842d784ea9a83168c2d884ea9a7f213c42684ea9a6f0b9c69b4d3d8bc2177c6894d3b896611bc25384bc9a7312a420284be9a6f038c09543ad895210141d64b67807200b45b34d3580820562699c13504120a6c0dc4d31818208fa697c131028d) (q (ReplayFast.packedGroup 6 0x1edc39d8ba316fa06ac5c780cd027e08fc30b8dbd175135763dc870e8e7705446d98b648dfb04c40a544c78296093638987d30e9a0b4211cc0cd16fa04fc11f84d309c2180c2dd40cd846e05445b2801b019a08e45c782a91b8d08e60e9813f02a22d940ea81e3049903360a88b6501822d7401a82370472031405e8021001a0a5c0988adf0e762e3c6ae8ba51b862ea428487010d2a1a24168874d0fa61c4c37e814b019a13fc21684c68e0305445b28035026218ec3208677085a2e8c06684f50e02052c3ca87169b8705445b28035026213f46e44d5d81822d7405e8d5c9b7f083449f4d5d82a22d940988d890e2a1eec37f803501911cee0a88b6501822d7401a8237002a0a5c5be813f1b6e0aa41528b73172e19ac353473982fe2db2353c15116ca04c40a5870f0fc61c9439c8ba503ea24fa335c20116da06540b744ed8ae201f40ba87cf03750cce0d5867706650e260a88b6502621c6c392816102ce083c5b98d45174d0cce31f847f0cd610fa11bcdcb04b22db412b8b97048a1a9c5be813f02a22d9409882370482251c5d484fd066635740a5433389c205445b281310e1e1f8c38d8333174614640bf838902c201341008b530e762dca199c4db09a606ac3048dbe846f372c12c8b6d04ae2e5c12e825b048a1a9c0a88b650262003401080bd018a030411b8b5d006a0ccc5d484ed1b8610b406686ff0f761c540a58db70245370e33a863e89db05445b2813109a213b4281814b17461c3c28c817f0fc61c6c6e1433382a22d9401a813109fa052c38787130e2a1f8c3e987bb0e361bac37f80cd085a10bc5cf833309a214145d1851902fe370e6e1816104022dca199c15116ca04c456f833306620e7c6b28ba302fe0e240018095167d372e353813f02a22d94098823d0476185c05e80c117522d7427e80351b93052c38a87bb0dfe0322353c15116ca04fc3538dc796e6075c59f46a783a605445b28adf1b0e37145c782db167e07945d2857d0d4e0aac2524dc582a22d940f08b3e82cf080414d81b9036e132400181669b8704fc0a88b650262074400d808504862d4c122804d02c91b562ee86d49b8301f404a4dbd89b6134c6de8dbf8cf615826dec15116ca13f42ed85f70bfe2e9c5d286970da90c5e181842f062d36ee3e98713029536e609f8015047d34ce5d38b970ae634ca6dbc15116ca13f45d4861702a22d9427684f909ea2e945d186af0cee18ea6dac15116ca04c40a1815116ca35760188b3e8e7702140e846d58ada165a263cb9f1b2e0cca128c7130fa61d34167422d8bb616da0bac07d02a22d945cb813102ea06ec0db857105362e945c781f516f905d6387815116ca00c45cb813115be1ca436a873b02ea2db40a58143098e13b427c84fd09ea13fc0bc817b174a2ea45d18b9f16fa2e2433b85ff03ea159c2b08b8f06ca0dd426d84df0a420a6c2358d5d170a09441164d5d84b6030c11f466b9aca11ac29185648b3f176c2b0423188f611aa0bac70f02a22d940188b971b6a2e8c1188b850a4a04ec0a88b6502622b7c0a5814309da13e427e84ff02f22e945d48b9f0c2e0c24275859f0ac2158c3358d6504de01740ba42319b6a2e8c292813b0e1e05445b2803102620a840a58143098e13b427c84fd09fe05e41168231174a2ea45cf8245048e02fc0ba8b8916ba002433b8d5d0b5a15826dac70f02a22d940188db3826213d40a54db18a5a11aa6d7c0431ab905460a88b7c9b5b15dc2dc41178232045c0114dab826a1c6c3928163000606ea366c6cd000d36a659f8ba506122e7c1e283a91075369e09982490459369628685b89b4702140524da1974a1a5c1684d9f8b0a12926cec30309f610bc18c4d35827234d26cbc3b909491cde3f187369b2b127c1e041578272141c0ab4d8f8a1a361609c81569b07016c2354d8186120cca6bdc05f08d52b863b387d18f761f4256ec05902e525a60b78171002613640e849618a4a2e8a489c51102a704e40a947cb8182251a36fc6df0f6d1ee63f1871a8f5304e4022851302ad1e961cf80948e3f1b5438f47619b062dca39cc57103711b862db86d98af215ec252416d89d6008c0b684eb00461964368c0ed04f5183e00d81c10481056609c85110c2e0564006823e854f1c743f2872682a305440c78d80849f063c09c824f02aa133c2688d8e849f0024005817309b20732126cba516e6071e2be81cc82a305445ae860f12262e2409c8b6d026609345d48511049e2e5c12581c7171e054c0ac81790342002c0068ba3167e1464153820d02c21c7436887270e721b645b986e11b0a2e12370c0bf04551b6603e81bf0ad615cc2b88ba7174a17d435785b8841b08041068b72854f0a5c4a38b85054225820e3c60f16da0a9c5b9824d1752071c307824d17521444367c139001605620e3c1390a2207342be81c68b03045415e420d841e08346bd42a78c1e244c5c4824f172e0bdc5b6813304020a6c59f807d03b60b3c0db87cf0e95093e1268ba90c1e093c5d282a7171e16045b981dd0d9e01143d28b3e8d9f09345d485110c1e16fe09c81588b0309345d4824f054e2e3c2888b6d0c1e04e40e3c159174a04e40058045039a2cfc5cf83c50b060ea40f381c7174d0a9e5d285110c1e04e40ac800b008a2cfc5cf83c5075225540ef8b73054e07222b4c0a516a5093e3078d94849b) (ReplayFast.packedGroup 6 0x1d040a5828d05160b9416f8942829703345c4865d17521aac16d407b819a2e240a88b650262074c03d81eb03ea2dcc5d28b3f09f215c4018807d02962e8c0c481470e1e1c443f187e50e4a1d040dd81bd02ce2e5c17582e10511059e03d81eb16e62cfc03e81d302a22d9409881f5174a15c401884f9019a2e240a58ba30312051c38787e30e4a06f414b87130fa61ecc0b38b9f040e1b546cc420784d605445b2803109f204c40668b890312051c38987d30dd61c443f287ab0d2a02542c782071752185c28786a70c8210dc082420782a22d940c484f90cba14fc28a8d9882cf05445b2803109f204c40668b890312051c38987d30dd609c20a5c14b00f607ac5b98b3f00fa05445b2803103ea2e9427c81d3019a2e240988adf02ce0a940ba8b6d02f6051c38987d30dd609ac1038b9f04e30ea404a42078f4a13220bac13f04d214940cc817082cf01ec0f58b73019a2e2409f8b9702ce13b45b68207059d052e03d81eb16e603345c4813f08b611a430c81050182090469882a504e2059c5b6407b83a605445b28131171e01ec5b981ed174a2cfc27c803102961c4c3e987b30e9a05d45d3856d07122ea434b86d50b362e8c1cf83a9173e0ccc14b82d3019a2e2456f82f7172e1aec264826b84d60bd2264c50506123594195832f08fe010c082433382a22d9403d8b7303da2e9427c813103a62e3c59f803102961c4c3e9838917521d3419943898c2e05445b2813103a603345c48b8f00f62dcc0f68ba509f22cfc018814b0e2a1eec37f813f0e4e132417b8b97055e0e22393c61702a22d9409881d300f62dcc0f68ba509f22cfc018814b0e2a1eec37f813f052e0e263538b5d0712032405e82428d4f04fc3e544c980f62dcc0a88b650262074c5c781ed174a13e459f803104a2052a167c76116a505d603d8b730b0603345c4815116ca04c40e98b8f03da2e9427c8b3f0062052c38987d30e9a1af45cb82f702ea2ea434b82d282eb074c5c7807b16e607b45d28b3f02a22d9409884f90062052c38987d30e9a05d414b82ce82eb185c03d8b73027e183c0e8407b819a2e240a88b6503a601ec5b6817b1b6a1c3c3f1820b02ea2e9a105c5730e7505d60668b8900f62db435e816680f703345c4815116ca2e3c0e9813f026201ec1058189174614943b086a716a62e5c03f820702e9082e0e98db50e1e1c443f187e50e4a1d04393813f02a22d9409887b702e2005402c84db0a52090c5a98ba7052e01fc2b9820b037d01ee0a88b65171e074c09881791b6a1c3c3f18725099214a403d8ba716a634ce2b9820b00fe06ea264cb8f02f2074c6da87110fca1d04393870f0fc61c9409f817700b22d4c2648b971a66082c6cc4d3380fe05445b28131036e258614b82f4899301fc16e820709911c9e0668b89048a09a414482f7172d01ee02c87b70e4e36d438787e30e4a136c0b58529174e15cc6c5813f02a22d940988243052e06f403d80a48f6f1c9c6da870f0fc61c9409f817302de14a41348d328ec314940cc8adc8e4f03345c4813f02a22d940bc818912c205ca264c1d302a22d940988b9702eb0a6c0db87250fc605d459f4203809a080c098872702c6130c26481450f6e1d82393c1310e361c743f187e50e1e1c9c0a284c50ec1059e0a88b6502f6074c0988b970402092c2768b8f02ce1f8c3878db489db074c0a88b65026207d45d284ed167d36a604383dd1b4302946b0c05708d51d3e3dd874e8ec301fc10181ba8e77081428d8daa8e0317ec11346a7827e09a40b8466b8dfe1eec38a44c78902157433e4389827e183c1228b3f03d62e3c0a88b650262074c0f68ba509f200c40a5870f0fc61c6c09f81d11a8a16145d384c7172e0e245b682710d8115a602f8172871303345c4813f02a22d940bd851b0711131e122815116ca03345c4813104d22db40bd851b02c2059410880490ad1097609f82690486358426d801302ed08de098817b041e0582106c0850399033626380cd04b22db412b8b97046e08cc11a825d04b609145be813f01f208e43538b73171e0a5c335870f0e261f8c3e9871b0e9a08345d48dbf066707b46d0420d96ba0a5c0a88b6502622b7c1998ba302fe14640b08165041a012400281ed038236a4011804705a2143c34a87008cd705445b28b5d006a04c456f866a8d4f05445b28b5d006a2e3c0988adf03aa059c3f1870f0cd7052c39d84fd17460ccc5d441678e361c940b344c7819a096412b8237052e2df46db82a916e6131c3358b3e8667140c199466b82a22d945cb8b6d040200c435344c7846e08e66de8b3e819b08dc0a88b6504722e9406681e303b21d82066c15116ca03346dd8ba909fa08dc14b8b7d027e2cfc01884c7171e0aa41528b73172e19ac35344c782a22d9459f803104722e940668dbb175213f411b829702621a5c2634dc38d2e1ac44af47b78f9e1c3a11cc2370f6e045411c4dbb827e185c11f466b840e08043358b5300b22db23dbc0cd027e186c11f4239846e2df409f815116ca2b7c11c839f1b2e2e7c59f84ff00721edc6de8dba8ed31e543b44dbd82a22d940eb81e10ec136ee0a88b65026202546dd86ea8f6f01ec03e8b7303da071a11cc237052e2df40a88b65026208e40e981f503da0afc5b98b3f00fa1edc0de85731b3136ce0d582268f6f05445b280310e521cb43e987510e26))) (q (ReplayFast.packedGroup 6 0x58e099816282c304cc0b041bb826a06ea0dbc135036d06f609a81bc837304d40dc41bf826a06fa18ac30306290c661818318828b04c40a243cd896a0f3221ac423086910c62118430897f12cc25f4129896e04a2097c4b7025d0f4625a83d0879712d41e543cf896a0f3a0a4c1310291050e09881428deb1e8437a46d38fa61b4a3a1c7d30e851d8e3f287628df71f9437d47118fca1c423bcc7e50f611bce3e286f288ab1f6c22a47778fb61f623b6c7eb0ed91d463f58778892f1fcc24b47478fe61d1a397c7f30e5d0e3e3a8838e8dbb1d4436e476f8ea21eb23b5c7510ed51b9e3ca86e68dff1eec37f46cd8fc61b32266c7a70999125e3c884968edb1e4c24b44558f1e11521c7c777071d0ce63b683388dbb1dbc19c40078dba001a36bc6d7000d1b4e36980069bbf14640b2c13302c912e625984b89bbb038c095c4b7025512ee25984ba84b7185c061825b047d34de25b8d368473109411c4d9d806e3672699c1351a65083609e820c95bb04ec56e4ba1827a2e826b9c5111ae5251e09f89469bb714a46b14d45827a3512195c30906550cc618483308c3b10a430e4155827205520bbc13b02ed072609e81c882e704ec0b94171827605c20b7c13b02dd110e2128442887f109421f439d861a0e72196c30906590cbe184832e868f0c2c1a341d1827a07420e5c13d0395073e09e81ce839b04f40e64b6582a22d925c2c07b1709090609f8240847f04fc11f423b827e08ea11ec13f047934c609f8d308e171944385476182761d826c3c13d1b0d093e0f4824e9bb300fc1df4dd7867a11aa6eac31106b1374e0948493079937461c883c09b9f0cec2354dcd86da11aa6e5c0e9020912f625984bc850b0a1432386629b9310242f646858d0e1a142754dc789461ac26e2c7570ee71f6c3b94dbf885611aa219c423086536f603380ba9a9f12dc6a74db7850e0bfa6dac7730fb61bc2220c47d088136c618883568db7001c3ca86da9af304f46bc4d9b884a366a3c4c33b0f651d7e3d087888def1d7c37b477d8fe61df20e3c13d038d11062128440846f109411b47c38eba0c02319c7c50f85110631984409a8f323c0c68d468e6b1d7c39a4dab8eba0bfa398c7c50e6109a625b8268852b12dc04e829505f9366630c87549b172e243314d89872212926b8c4230c4610d26a7c12b1753097417f4b9f87b602aa5c4cd510fad13262598477095613223d7c4250f5d1d263f587488e7b1fcc39e478d8fe61e3422a4b5d8ca2195427549658e260bfa488c61f0cc51d763af875c8f031f143c048ab88f21fa629b8664897311d420484b88f3f10a4252473b88ea102c25d47038ea61d6c3f987a10e061e7c39d812a8e1b1d7c38647df8c9a1924275426984d204aa3e5c7eb0fd21a7a3dbc7530eb61fcc3d087030f3e04ac24584bc8f67174c1f0471b8e361c0a3d2c68d0d1613aa385c4290d161872356c70b0d5a0bf23c3c42508811dc607185f4852b1d6c14a812c887b109421e47458f421e7a3a0c41f07811cee22584bc8e4f19fc164869c8e4b17342e784ea8e371fcc3cb47138f3e1ab63d0875a8c63035406880228c570cec1c346198fd61fa22fac4b705c60434095456986c21e1c3f587708a5b108c23784350a57354c69d44ed8f0e1fac38244c98d3a12f4234cd4f0fd10b4e04f80b88557109431a857f09d50a96315863109d50a563d0870a85131e7c3d087de84d30bec12ec7030fe61d4a121c0e90cae09da0a3c039028d08e623d843e846f0c6c21f420b8a5a14ac23541678276059c133846b0a5a15a20b3c13b02e20a543268db0829704f41558d690399047e287843b0c8501ee03d8b7c819b092c28d823680f705445b28b3f006203340b3807b0262047c14b82af1b7a2dcc0a1807d0e1e1f8c39281bd0ae215cc5d28239174d047e08f8b8f1b8a03346da870f0fc61c6c105814b16e5082e066816700f604fc0a88b65026207240e5801b010a13842c1824304ba2d4c5d3824516da0844026815e8297059c066811f171e37146da870f0fc60a942fd8ba70ae61cec5b6826905e9047e0a88b65167e00c4066816700f604fc0988adf02960304353823b04822ea4134861b023e13f45b684a50292361c3878b730fc6075c1058d98829705445b28b3f02622d741448ba503ca362438887e50f56052c15242cf811212920a5c0cd00f618245d1814b059d0a2603d8288847317d411240cd82ce03345c4815116ca05ec0c48b6d02ea2e8a0b3c16704720b4a1c4c48108d50cce304822285a70b4c5b98b9700f624fc1048ba70bf60892169c167172e01ec0668b8905522e3c17b8952859f05445b284f50bb617ec29f8515174d0a9603d8224840f15f40e541eb9ae212920b3c167171e37140668b89172e0bdc03d896505362dcc10381791b6a1c443f2874103d5081e0668b8905ee01ec09f8dc512ca0a6c5b9815116ca24440bd81cb16da1364103416780f6059c1448ba4851b17fc280852503321582144c6ad05b509c6242826b8c9619f2109c1310e7e1d143f187bb0e361c540b0815f098600040a442078392004c0b94167972e059c5d1807b0c1208920f5cb9700f603345c4813f0392072c00d808509c2160c1218b53174e0914109828912860b8c455416782a22d940b381e5167d059e0668b8902a22d940c484f900f604c40a287110fca) (q (ReplayFast.packedGroup 6 0x3c8e32b8f229e5b0c342138f2b822a1a242524f29890e0f3a75cc47f1d711ece186830b0f652f765ee8b7f18e205f46474e71821a39c2793c47d087d3c9624284270616193c791c0e908d539c6738812a9bc3101c6f047b1882a1ec2711c43b06611a862a58e228d371a6c24486a09e4316442f54949813e02744a44f1b8392072c0058f1a9e3f028448144c1827e04f416041338266130278ec13d039e138c0114f1b89a2055278cc52502e13c5e28381a71e2b00f40aa466b819219ac7794f138dce1c5a788c05902dd3c3e2b685989e1b014c0b94f0b80a63c2629281729153028404e88a89e0f357477e4efb80963bea782c4d103a13c0e0cb80530a5205ca780c24b02c13bfe02581649dfb01341088efb8a36058a77cc5db1dc935de2d284ea9a6735dc1538d329def02146a24e6588de399277ac71b025d3bce01881429de3062c5ba4eef805634ba776c57d03da0832775c0311a5d3ba604f83f90fb204b2773c5c707ee0f3a772c5770b6d3b8e21083e08ba317441a083e09dc30e4420985a7064a0ef276fc3790a0a00fc1984edd88ea0fcc25d4edb88ea08ba3edc4790a6e1f6a76ccbeb18da07946674ecd8afa14340f785ba9d73035c21f4c6983a207da5f1c47717c608ba633c6330f392f8e75c879c924b0d242af491f924a14dc48f4bdd97ba062c0bf8b6897bb3b345af4bc997c6319c5ee81d91791319e0ef8c6697c72ff463c81d719692f3e5e781db03c231a25e7cbe303aa2f3a76bc17f02893b5623b84031cf13b4e04180a49da3005c00c8b5c978700d401c8031178525a623789689d9f1bdc3d14e7188de39c2633c1e518cd3b161768ec49d9b061462f4ecb833e204a764c50d1a693b1e24384ba9d8b0bac45b4e758ab639d2761c4a909753b06254840309753afe0208045087d3af626885d89d77027c1e647e9881608ba3f1c47708121f8c3f44eb98c6617aa75bc33f0701123638487810e0e12dc04f833708aa12341e64eb5861e0d82759c5090c753ac631d850f087d3abe20f841d046f11ec11b4ead89b2157a755c67f0d393aa634c8093076108f6269823c9d4f15043b787189cc339846ee4ea589c218fa3b5c76b06293a8e1ed841c9d430fb474fc38d079d3a762c7867f0d3d362e1888d8b08613a6e05189849d331a343604e9783923a2a74ac3c70dd53a4e2ca869e9d2307dc5d081fe9d1f188c50c4e8d8b5607fa745ce8b1d1a32840f08bda9d1b07540eb8bea9d1731b45e381db18c93a260ea81d9199d3a1e26d863e995f334c5fc81db195d3a160208e838a2216fa740c0431b0139fe256843486d30dec1b4846a8a47148c290846a9cfb129c21a456987fe15a273dc311086539e63318289097539de30b8d309ceb0cec20a83869ce7103c25f4e51822a394211cc32301b608e22d4c5a91a9139c638d8e649cdf18643824e6d8c321a726d2c57d1b4939ae20983e49cd30c342524e67861e0efa732c4a70975398e05687970e75398638d8d3a9cbf027405c4e5d85e202740974e5b8b0e022c0e64e5985de04b272bc54d0aaa13aa72ac57709d5394e0058d909ca31a3c15e4d7d8d9a35f2708c09f1c220f3a727c1070245393604f81288ed71dac38c4e4b8bae17542754e49868e11aa723c67f092d391618783c29c2f385c0944df79bee1c12721c3950785390638687e09c7f1d1425e4e3d8c2a18ea3f8c6f70fe138ee34786c09c73031c0824e3786760f821d8c49107611f6e3bb87730fb51d3e2c7874f0755192603580e71c391876324861c9c6b12841e04e338a1e0cc2718c4a708de0ff41888de29c5f0cc428583c09c070cdc7014d4988263522716c2f30d8138ae2c585ee9c531c6c25d4e27846a1872712c45908ce0412711c55309d538862c783111a49387e1c883e89c3b121414981049c37144c6c04e198f021e7270bc45107993856176810d1bb9384e1e883cf08a2384624981289c1f0cec20e4e0d8aee16ea705c49f0d6115a618884ad0ad210ca704cd8b0869381e19b809f0efe1dcc1af43598ee60d623a7c4910d311b5e3a786d69c0b127c1e1452f82d619642974e03813e12d2700c3cf1bff1e043844dfd87b61b026fdc4530cc537e61c984ea8ef31de43d54df79aa210c26fac0851af11dfe383877f09690f7e2bf83df073937ce1888de49be30e541df4def807e0cb26f6c5090cf937ae28485b89bd30e4c25240eb81da03aa6f3c0ad0f2e12f26f2c4a70c4634ec6a9cd530861378e2198d510f3212ea371c6e30f8d374e6e986c09bc3163c2f54dd38b820f426c9c5310cf935be287832e97132e24218464387220f8231ec64309a618f26b6c38d0799356e24983cc9a7313d469749698976354c21a47f38afe17623f5c3c702851b460b486d08fb71f6c32f47e5808a356a3f1c289045d1f6e22783568fb302b43cb822e8e7f1b3439f47d3876e12923e2c50506551eee36986ea8f6f193c33e47b186760dfa01dc03b007e10fa3d6c05508d51e9e192843c81d703ac01147a18086364a155c62d05551e566b68566896b12d46e94793896634e23c8c4b30f6d1c0e2598702857704f415d452d894e14b23c4c4150f111cee259873a828f13fc0a3478f827a25a236ac4ef0da9081e09e82068c1f007430744c1830a35ba096c4b70259057e099815e845f12cc2604137826e08ba115c1370455) (ReplayFast.packedGroup 6 0x3312224ce3b13ea3f54224425593ea18ec7f88ba884a711cc2568430809f038c32384b708e612b433187d50fae02b439e8d51025e0954129809f009d2ea631d8b2593ea274c0718fb28c77120c4fa80e91e5e195c31d8b2504fe3d1c4c0809d05d227940868665052a04b416287050e1235443198ba9018e035c50c8a2508e612b421a86830d8a187c32e8a210d62101c7154ba981d2355c039806d1b212c9631d87af93ea260404e8ba913c90ec63d7844b076124e61748ff309111ebe1718ff48c77195c074848313ea0e7c32d81150d1e0bcc71d8b251272109475c80d70f5e373c252857f06423f4c1ce86ab011618ec30b82c2964b0bcc34781150cae120c79780e904fe0a1c7a38243124608cc7ef86d101aa04844c086311f060afc04e82e9010a2baa49cc9390a673f84362829713ea2884299898092730bcc32b8e3b022a120c79789f51c12348c49c8fdf051e1b4406a80d1024226e47c182e91649348e22482e91371112617f8d230eae112c22384489c130bcc32b8e3b13ea11cc256900112463f7c06389811c12114c244500193ea348c7eac2e91301348e17f8b710eae114c22784498eee12247ea84490a723ff249ecfd3094924d671d829713ea24d41748916926b24d432d8d23127a14cc48b4d238d8a17e431e8d22926b0fc420389350ba624f27ffc3f1080e3ff64df85d313653fee06b8fec9ff3035c0914ff7813a260273ac0771ce93fd61d88ff388a62dc26ebc6591bad3f5604f838d1fa93fc614189d29fdf027c5084fed88fe3d3475ac03b02091f7616a81228eeb1f7475c87751d693fae2fc8fe98cae0bcc71d4fe788fe035c7a6803b1fc53f96285832a9fc703a414781049fc328643118a249b33366417c4fdf81d201dc1478d569fbb045416b81229d2712c41668e929fb712c43934fd988f212b418884310cba0d5a7ebc2d71a9536c61ff8db0975304341718ba902593f560978dff1f8d2dc65b886629fa71a3c7b182bf1fa3161c1ce4fcf9abe12927e6c09b0d993f2e14180e309113f263ae82fc9f8f0fc41e64fc5930e188c4bf4fc38b161a6a3bdc6f70ef53f0636e89769eb3101c7ac4fbf8a1614041bf4fbd8cba17ba7ddc5c7132135a66b482ba9f73191c14186629f6f14042af47cb8eaa12543e54fb58942048a7d9c48913013ec631b8faf8b621ac27d6c53707fe17b27d5cd451f223ea608984a494a3128c091499594a20ba4171899494a32944177899e9f4f03ac1d94fa582ee0d0429483e89eff133c7bf4fa3861a0e643184fa187d217e41f14f9f81d209ea7cec0510149386e0228e1a9f3701046c24f99818209027cbc16f02e201741054f958b26024c5fa4f939b760af27c8c08b03a10ece19f823082db04fc119816c875f0ebc24383b2892f125c3f64f8f813a30b27c6cf850a16129434985b69f17144c69a4f8988e635c27c3c1150d1e0afa7c2c50b0af616da7c1ce511ec604fc0114f818afa16da7bfc4d90b6d3df626884e10c753dee26884e10c713de626984e10b6d1ffe25b87fe955711cc23c8aaa9eef0cfc1c34f7587da3b0a7b9c50d0b7d3d7e0e082be9d6314446c24e7f8f5e3d7a5c4c5090c7124ae1a183e88a7b296c29e892a8df70cec118451d9d621e1a19cc53d095a0c445c4404f884639fc218878d017e0c4c027851d01921bec19c4f71831a02e27b7c09d016d244613f89109c1f0e1470783829edb06d415f4f6b8a163a026a9c3fd0622354c25d4f698a2218ea7b3c3e507d20cec2104f658a123b967728e990b6d3d8e3478d69057d3d8608a81229d5318643a884b10b2a3aa27afc5cb08853bc623f8ef09ebb027409648ab8c3e1ac2332c10d05920a52299c09d080e0ba424482ff0896114c07180e10ea61d5c3ac80ad0e5e1ddc379812d0cca22ac05b80b9021614e42998093012201a437287b90f9e3bfc10e82150b8606f27adc2f91b321a6a7acc5c71eb21b8c2f54f598b8e3a7a7abcd9905f9353e004800b0149122604e82e9175204ba1d8c10d05c6353a06dc4890761034e06980db00453d562c7869a9ea70b24163895e9ea30ea466e4cf5821a0b8c1638f40997331cc7448caa996327ec31189f285430a8465c8cf5053a3412150c2a1196a0a6465842a185420a6c6784f4f8b2617aa5c4c47317113d3675c847f1ade3bc220cc34308313d2e5fc842f17813d2607380609e8f04fc09d82789e8b1184214824104f1334e6648cd3085e31627a1c33f00c119862828d808893198422486669c8f12b4239853706222e265c486668fff043472347fd8ffa1ffc0114ef181ae1e1a752c4d11d493b5e328823e9cf712b473d4e9d89623a722b4c4710ad137ce23a8df2852b0ba414a4e5d83123bc24b4c4a712d1379627a8ed68dbb038c72e438f88de3792183c307071d0c1618286dc86730c1419c4e238a1e388a765c03d1d95051e04281c8826304c40a34de388de129c6f14f418d5a04b225cc4b908123cfe3ce84978c6617ba118c42504610f2e1f983370795113605684b70cfe17d4086844d092d3cf625283df810e0f7a79dc05506ce0d1a79cc4270616121479bc64b08d53cd61648e9c90a720fc31188529e6711f421e4d3f8612139c26a847f0c7610f2271c4d509ce138c26e8d3e82ab067c0aa4ed589523b52798c1411792078c5e742b385661292797c4270616)))) (q (q (ReplayFast.packedGroup 6 0x1f6e207822e8ec708dc3cb80ad1f810a1614289f68a7b0a0c23b80e30a7910ee1e283c10876382a299c1150fb913b651d8953145a28fc1658591076319fc25587e108d21a7a11bc4ed202627241428477046e031c06b811b13aa103c11787a30eba0ec4299866713150ec62da82d90ec625a424f88aa846f13b480985b505b22724142847702461eac7ee84a10f1a187c1e0830f07d608bc3cc879b1aa2275411b84310a660ec451744eda0262724142847709da27543ed840f022a08bc3d1875d1fe913b614289c9202611dc06380d702422754207822f0f461d74412894f1fe61a2423b822f0f3a18cc3d1875d105227444b4861f0d62162c2d785a10bd617bc5ae85c10cba13b471d47db88ee2754207822f0f461d7409182c505ae39aa11bceb91de208dc187861f0fb6272a809c65b050a1b2a7c4c6ff0ecd10c625384309dc30e444ca83e89cd7095417e4e67858a0bf2142c6c508ee0a144fd8e0393b2038c69fc2830a7b0b9c3c882fe850b0a146b682850a7a33f44e3453d88ee1f8414287a30eba1e646a884ab022a14f416a8d3f024514f64a782cd0a7934fe06380d71f12274229ec53d05f90a1623b87e10f2e02b469f82850c8e272269fc9c91c2a276a142c4770fc21e5c3be80ad0bb60e7c32d84b7022a2724071828513e634fc06b8237106627b42e8840b1c0627c2180c2cd0601391636e899c9c2f35b44e34d49872239aa2e8c4250722104c2e88ee0850b11dc3f0879b0eee1e646a887970c460a122d3c3f9013e1df405684950922385a1a5c327087d0a16142834b0cbd16761c884130ba235242d3859d0f3d384617782ed12e5371e7748a168f5716d46e381228f1b12841e147638b6a048c28bc0c71c8a378a219c0c71cce10ca1e8c3d11c210d2e2558477084635c41c7878d006e13cc28b834b0a820c543b187aaa0231e743198de09c230fe47084e13813e384a807cad31a761e5c05686dd13850f4622883d0a01b16cc0ff8513078537666ec81229cb3043472c500b80ce0d7a804c391082238da803c3910bae1e7a763c709015a1e043cb8ec70799401670c83ce9f6b0fe425484bb0f2e02b43be8fb49f9f26a44f64ee19dc23f3a3cfc4eb1abe1e7a801c48b09753ed61c6809f1c2d396604e8e589dbb0e443c44435886210d418780c707e73ed41df435987e60d6476e4c9b974632140be8c9a897314dc25c5001868211aa7ffc0c7086538267048a368e6b086c39a87a29ff7142c6c04ff9822a1302716c6571c593fd64a78ff3938e09547f84e238086388a030c16900c13fc616382fc9fd71d6c3a28eda9b9314dc6e44d6f887e35bc3c34f3b9e7611aa71fce3f0eb5204e02088129fcf038c173812e9f8f04fc09d827c9f67013c5034fa792ea278c69d87130ccd3e0e63385ec9eaf18bc7134e9f815a17d2749c1691e8514e629c85ec9cf304fc09e82b88f0b010475846e38b8e1b8a386c7850e1a04a2727c50b0b71299e1f680a31d3d1c9632b82f30e4a38ea52ec4d90b71102652e840907e6299a52eca5907ee2972723cb5d08d537662508dd91aa938f627285b89c5f12846aa8327077d358602d8d609c5718243654e0985e226723a7c4b10e9d37ee71783be9bbb0a544de4dab858e0a526c5c4af0c461c9a6b6c4770fc2348e3d1875d05060b9c17f4cfd88ee1f843d1875d05c60b2417e4cc58df203225d4c2cd05f91bf627f86fc9557016405246ad8d5a04aa535c4770fc126e62578f8893530c6c75c499588be129248bc31b046e37c448b498f8e060bf249cc2c90cfe3d5c34e435986b21e6a48bc2391f4e034a192c49f1c7a0c9448b493585b624ce2d683c0922f14241de47e1895612f23ebc4ab08ee39e23eacfeb0d951f0e17482e7131d1b8e2f686e307a11ebe3e187e08f17112c6fd477587ae11aa3afc09d130d1cf6332898081b7165404980db1d251cce14a89808c7725f4202863a875712c434f84910755199e17482fe8c77027c74f453d85d225ca299c28313a113b616e82fe88930fb46b643398ba63fa212ac2e305ce271a129c38d1f8d013e4fa8255009e094c19c89fd0802197430f8ef113ca3f844c0810d05c61a0c04e8295025a0b1438486b10d8a18cc2c585ef14410ce63d78253809e09544fa839f04a609fc143828313fa10044e9868f022a187c77880e90cae0bcc71d8f471fc2211c491898104f6090c16b86c5013a0ba40b582350d620afc2108c411a8215dc1064253809e187c7788532809f09544fa82530c8e0a0c173804f13fa11e433187d50fc22864056875d1bba0bec08382c51ff1013e17382830c8e11cc2568d8b009d094e4e98255073e03a419c827f1ff6286412a8449132a094a244ce4f0259094e4f2898113fa043404e8311025a13b41294339889209544fa839f067218ec224825513ea0ec452d831104a626546d5878a867309544fa81790762296c29e840108f20ce403386670eea29aa224c65701d209544fa839f05e638ec2e0844904fe3fec13d89fd130228640ad8311013a0ba410e82530ebe1cca224c2f30cae09544fa839f0892122431dc63b1fce2aac49c89b88c7724cc48b84791271122612a89f5091210b432b82f308920a3c49a448988e610b432b82f31c760e7c32d863b0d8a108424482e91352391c4df448996e233f422984891ffd18ee365863d0bf6) (q (ReplayFast.packedGroup 6 0x3fb44ee8df313c51fa667e89748f1733f470b463b850a196c3c5868f05e638b436585c10bf6174c055863b0f1b0ba47c7463b88ee1f843cb877d0c7625ea3c5c28508ee1f843d1875d1ada1e2c1748ba90a66253a3c5cd6d12e51d0605b80b9004e35f2142c9fb08ee0a143cb80ad1fea1e2c23b82850f321e5c3be80ad0cb61d043478e2d0d9617042e9878d080a3aa429989528f1b2664540809d07f20f423c5c61f1de232c23a0c477050a1e5c056865f9f8227222d7ce45146d151e23b8e0288133bc44888fec864b151c27542858fc212f42548a88846f039c082411f846e195c23b80e9023e1a0c1928409050a035c06a812101f2046c07d8f471e5e197c69d822f07d61d041c884a5078237ec21485af1c96402232fc0c7052e11dc3cb8799015a35441ab8e7d0c3e1ac42da8ec9040e08947458e59127d0d5e72c897e850b1024192811f050a11dc1ab8d3b045e197c162810d0e4a0a544a247258d563bc232fc47706ae08bc1f58d3b08120c9408f8285024612841e085b50e4a197a3a0ca0f07ee286a32fc945081e25c21abc285064a0b8c3d1875d1cce0a1419282e3021a1e5c056812d012e17d422984510f461d743cd87730eee102414b811f046e11dc091849d0942044c08887410cbe08943f48e5906ad197e6a681110226128422980e90cae16d43d5878d0c3e251c184878b0cbe09fc1438f47048609e448f86bd02d20fa401180711c491fa60748657044a252c15d8ef108fe3ae41938e831e5e11ac7458343101e008a3a0c7e912423f7c2da874092430b8c0868797015a04b41c782c712911fa6171810d0f2e1e8c056875d025a36dc49044098d8a047a1c7cfc90f450c9608f823701d211dc1928d3b045e0e3c06b812101f2046c07d86c51e5e13a42078a6c871f0a1408f83251a7611dc11784bd09161a0c7ee86c5071e0b1408e8409052a264a204c425135212941c88408871f0fac09184a107820e3c392c6a91de1122620789e6871f264c1748488864b047c341823701d20a1423b87990f461e746a8875d0dee18cc362838f018e035c09080f9023603ec79784e9064a16d4358861f1cfa278a192d02712ea11dc4f38fa712a2278c192840f1cfa079c7de44e98cae3d1c34182f31c5a0af415f823504f6160c7e1438f850a047c3d1875d0f2e02b47ee9027058a048c0839022864b407c4f3414b85ba0bf2046c3950119047e11b80e90cae0a1423b865b023e33f40a5851d045e40641f584251de2035c1c784e9064a362228ec797015a39644c3414b850a047c67e810d052e08dc074865708ee052c69d822f07d61c948158f531bba035c09184e987d612841df8309093a196c23f851d071e11ac27483431c5d1c9667e810d052e0b1449a8ddd071f33f4171810d08ee26a42058ee8829733f4171810d08ee1e5c056812d012e35246e3411f846e11dc32d838f0fc234ec117814b023e1b2a0a5ca71081626a4530411f845e0fac0748657022a0bcc71d8fc70be60f041e2830d0296048408f90292049052e11783eb0cae0bcc71d85f307820c3424c83c50b9a03a47e3868f022a34ec3f081230a66052c16182350e4a147418e87e915590e3e32d838f0d9526e62d983c107860c7420f438f8f461d743cc8d51046e03a432b82850cb60e3c06380d7024203e408d80fb0c7a3d1c79790212052278c4dc89eaa05716b41e083c507263e440fe81fb043e1ea2814c5ad0cae0bcc34787d51c4e38ec1e287250bf6144c0ff50218cb64084812c65705e61a3c3ea8e3b057e17cc6b4849907810e3e3d1875d050a08dc8128123058a0e3c16a9027a04e25d249ac391082624d21c7c123058a1e8c3ae86570cb60b6c179868f0faa38ec2f983c1078a12641ca830f05760b0c11a851d071e409e17482fc871f25fc1c78986a04b1e5c0568107022a408e4ba8f5d85d23d72810c97505d2254417e82cd13d5147623f851c9b5716d40fe4971821a36ac4b84945881e26ea1abc09705c611dc8108ff11292353420789450a6e197c1ab835f0c3e02bc7a550219fe225324a5c7a30eba1e5c05682e31cb23fc44a5448994da4084207822f0f2e02b42444e69884e39a2810c09d1325407e2078f6ea03b12ac34f4d498ba6352280dc3450a5d248604f8920a03334ec117840f15a5405e04f8a169dd33ba4554428588ee0a143f08d3b045e405c3628a7b13522a4280bca950816404e75c831b14fd39ae3f089fa9523103c5484a7b8816103c53d4825881e2a72293c5270bb10a1614290130f2d17961e183c50722107a142c285046e03a43ce8633022a209416b86890982195c36282f31c5a3cb42058e51057e17042c182351fba03e44fb827b0a6e17942948ddb0b1639aa80ac06b1fc5209614282370f2e1df432d865705e61f543658e3b0b82174c2f98824850b1e5c1429013815a3fd64ed8ff39cb225da3eec7dd149d3f3e214863e850b0a1411b80e9022a0b5c34484c10cae1b141798e2d1e5a394415f82350b063f7407c827b1f8714a46ed8d431cd713ac1c886b11c17143c1e1428593f6196c14286ca9a7f1e3409142858f323f3c4f6828513e522ae2e986ca904b0f041c583cb13e11f7672c899c850b105c142476380da355a21ac39107c90a1625386191aa211dc311838f086a0c3c1628fc3078908de23b823701c634fc14284770ec6) (ReplayFast.packedGroup 6 0x253429985b3125514766c4845f1dc2190c04b83eb10b1086e08a868f091236242128391043212ac25a86cb0c960a5c28e85c10baa175c2d7840f1ce61e5c3d1879d0e5e1d7437b86331e4217b42f5858b0b1a1894174809d0cce3dbc10e821b0172012c0c18ddf00fa0a9c0de46259316250428b85328b5f04541cf898d10ce218c4328a4705d2027469d87970f4602b43ae86f7025e04b45d480e101be042c3a083eb0dad147608a868f1b12117c255839f1c763b8432182dd012e0fac25f87970f4602b43ae86f7025e04b45d480e101be042c05b80b9004e02543758823104e1b4a244c68f096a1b2c32584ab07a2273c244868f0c9612ac1e88a12891339cc3cb80ad0dba25f210cc4ab096a1b2c32581150d1e0f4424480e905e638b41488fc70b8209ec0ad85290a3a0e442ea86d707d612fc3cb879d0e5e18cc2d7809d13ee3c844a9821905aa3db22d7c1150d1e3624212899d0c4a268228ec5290d1e04544cd8ddb013a0afc05585d905aa15fc1128ae8891312ac25a86cb0c961a3c08a848910aa3624212851d015a1e5c25f8d3b1521147625a86cb0c96122442a81150d1e12ac071881f1242362421286dd0a3a16ba490d0091dc229ec04b88599dea12fa42ac68f09560f44545840f097e1e5c05686dd1335207e244868f096a1b2c32584ab07a2045416e82f10d82266c6c484251c1214764d0881f0c49122634784b50d96192c25583d1022a0e7c51a8a3b10ae216442a8d89081e109425f8a370f2e1e643d1879d015a186437b86330c4a38ec77082dd012e04b428e8989025e1254085810901c202e43a080270db61222312c4ab081e12fc3ce8633022a1a3c6c48429072239a42e08e4b1e42254c29985b30a2d0f4604f83f9126a12fc16e87970d8202b43be85c107a112d608f84b50d8e04543478357159e2a7c1fc899305d2271225ac6c7095612d408a868f06ae047c50a84ab0c4a24d22e8c0ad0dba26d225ac6c70d1e047c25a8a3d1c5a1f5449085fb134602ac54680a307f230c225ac11f022a1a3c73480e3096a2a4c69d8797015a1b744d144b5822a10b44d485d1096a29f2533cd3b143d274669d89d113522a52507c199044d27464128edb14fd266619b8ec6932b047c5154993926a20bc29e879713523b6c55949719dbe00fc198850f0cf9252e554894588163b6a49ac3f9097e10243cb492b87820fac28b45ad8b5a105c1e04921822a0d5e1c8841306ae17cc1e048858f2e20be1fc8408896b0fe404f84750e760cdc3cb8ec70efa12d2134c26905f620ae24a8e6d0ea9205e28886408fb31b7438d84be8f0f14243204783861a0c241e1416d846a05b239ac40f159517464428a930ba22a3237dc42b085208fa266ca270d8628a2155c2ab09991b5e3478e6907820efc285879e8da30a0417f465f9d362852312c2e90c431b1c4c245c58e8a1f822e1ce190799153e1c8892a8a7b12ac2538ad4899b11f43c344898b223c8434c85c50b86188431284cc88a7006400f830b014a0f8a204c77d015a027c097812d08a2356a1abc391082626543214217881e153a08fc65f050a1a5408f8477042e14f436286d1095212f43cb80ad0912396423b84a9097a1e5c05682e3021a04b404b85f508a611443d1875d0f361dcc3bb87991aa203a432b8683102e206c2028ff11f6a36dc17f82fd127e25f448a82c508120d5c7ec897909063f7c19d80771d26373c0638631085225a43c18e4b0c3e3eba244c477095212f43d186f70eba1e5c056882f105625d424490271eba02747b782e90dad1b4623b89df141225ec20787d91cb1102637d84088a7b11dc29e84a9097a1e5c69180ad138e39644b9453d939a3f2c4bd42178cbe0a14341811f08ee045416b8f2d098214f432b80e90d8a0bcc7168713057e17040da8735095212f43cb87a30f3a1cbc3ae86331242100c36882e90cce085c13f815b04f51b4629c89151e9e0a3c49f8fad0da207044bc86311fbd24864c1891f85d2027410d473592f62814174809d0e6a34ea29ec2970d2a11dc29e84a9097a1e5c3d18d23015a1d7437b8823104e25cc20282e9013a3dbc17e812d0daf04bc0488093011e0b4408480e10dad14f629e89cc8cbf0a1408f84770cbe276c4f784a9097a1e5c0568ff28cbf1fa4341847713de27cc2548d3b080a1e5c3cc87a3015a354437b865f0d8a38b44fb85c112ee3dbc5f18fdd07523ffa3f4c0d71fb91c4e08a8683084a129416b84c11e5a0bcc32b8e2d057e3d8c7e98f571c963ec415d454f8e2608ba2a3c4a71409102606b8408864b153c192451d9ede2622142c11f08ee0a1448f854701ae14744904547923e0a1408f84770cb627ec06b854712421e5c3be868f1c5a1b2c2e085d30fd22832490c4bd1a7612a455c491f850a031c23b84ab0fc21e646a88d711242247c67e80d713c52486142891f1ada12ac23b80c70fc21e646a88d710f2e1df408f865b01ae27443478e2d0d9617042e98a0512fe299c507491f850a12ac23b80c70fc21e646a88d7101ae27ca3f4c98714ce285a31dc2ef14590a1608f828508ee196c31d85470fd20ba404e891f141a12a425e851d8a3a27aa48fc68f05e638b436585fb0ba624460558c2c8fd318ec4c3478b8952379c72c463b850a11dc3f08cfd0f461d7431d878b01d21fa41748db705fe277c48d827f1fbe))) (q (q (ReplayFast.packedGroup 6 0x65c0b942a3821a0b8c096421b81d2193c1a341298b6a020616c86b0802b04ac204801507f2103c094832704360e7c69d8081089a145a040c2e3021a12dc255867f059219943f08703089611147f885f50e0a1d243b682a3010215d4183421b87f2086c4d48d3b14c90c9e00a840907f2103c09484330f2e02b472c839f064e26dc3628a12886704ac00a83f913c104a63638a8a802b102400a81290865113610c86c5158110ce2608e650d86145a094c129002a1e5c0568e5912f90d1e1488f46864f04341718797015a04b404c8e590f461d743cc86191fe21132094c12b13c20056094801505c61e9a00ac7a7081204ac36180151cca12fc4a284ab14c226a4538401588120b74361812905ce192c242812b0f2e0c9c2e086c10936127c2518015146221e443b8346802b04ac20481290c961e5c16e83270b821b042d387990c320054243846f0946127c24d86c71aa21214255843304aa03a41488f471e5e375c34f87a50cfa26e430f895109121a62219c6c705ba121420f843304aa03a439a86b2890f128c24f849b05ce0b74325848510e221bc517834781d20a4413d86b30416017c3d283470aa20c746f683c2802b005412a41298f4e102436181291cca12fc4a284ab20262a52094c40905ba1b0c28e82ed021a027c325848502561e5c3cc80ad0efa0c9c6a881290b821b1c06e844b08a21b0479c83cd0936127c25184870d661cb43ee8747067a13b41488f4704ee1a7c3d2867d063a1a9c284810506d60ef2276c49f10ae13b44dc87a48e8f0b74176841f0866272439ac64b090a0a4413d810500a6082c1a3472d802a272228ec40902561cb47328a4f043226a452b851d14991cb609584090f2e0c9c3638fbb14a51a7e2a885490f4911360868747095619fc164844d0d3e0a8c2b78307860e1cb40dd462d825e04b42259002864f1df40568e12802b0a4432782dd01d209ec13b8485084a3ae477889a901ae0c9c3168241020a005403c816b1e75130625584be8813047c3e1840907f21b1439a4409823e13042048e65158626a476d8aa68813102408f8797015a39644da47c3823e1634204811f09822a345678665136913063d38409023e0b8c17789a2881304ac08f8a5514d20fe404f87c308121e5c7328a6f1352297c39d84c1091604b23e1c2e9132d1e9e20482438f2e090a3afc63508fa1e9a1efc4a107bd10c623784308e83194c713470d87723e12328c4711cf518962c38f90891b0fd424645d189623cd22d7ce4f077d16361fc8a148a3b12ac39d44e9823e27a2260c4750816027c4cc44b58c2e1902244c59113cd0f3e04c8fcc855712ac500421b87f2102c52c412b82563cb416b86c5022a1b0c10d80e91fba03e4274421b82563cb408a868905ae130408f82ab1b1210ac214821b0bae350c35886bd1f25086e08a812b0d12047c1558d8908c21fa450e84a70436038c4eb42ab8fd21a241558a1d094e34ec1e887970ba2290a155c1150d120b5c23086510d760afc15e8d691a6214ca121c09f07f224d4117848b090e111c0968dff1d75086606b84408257090c10c84b502561b2c1e785d70baa170408a868f1b1210a421284630722192c2428e6905560bcc1488fc70dae392c1f583db0912270c4de8d3b0f3a18cc2c6448985d2027457542ab822a1a3c6c48429084a117c1c884851cd2122420782ab1a763b6c44e8aad1c96104418e8fbf07790aae3e1875f055512268078a4a879f04543478d89084a117c3258e2d1c764024770864305ba025c1f582ab1a763b6c55642ab8f2e02b409780e313b104ae25a86cb0432090c09585c10c9604543478e69091203a417982911f8e09ec0ad85291bb60afc09082ab0a3a103c2d78e73045e34ec245848708960f3c56245af8f2e1cbc3be821d0b5e26da28ecacd15a6129c1e8448982561704325868f0a3a103c2448e73045e34ec24584870896145c1e7c09f0e1a0f3a244c40f0b82192c3cb877d0b5e291417384888b5f027c79483d08a3b292c56680e305ce027c1fc83d1025e121c700412b8c961a3c7168e3b05ba28a420784890f2e39cc1178d3b0916121c225844702561c243c08ebb0a2f252c4d48ac4891302b44178a450dba26da121c219096a1b2c242868f022a2a744128243151e0e446c48463084a2a5473287970f461e7405686f70c6612242e089a50dba027451f80b90522018c08285eb0b16145a244c68f1b12109454a84a70c9638b451f80e30435090e412864b0d1e027c12185c107a2274424390048487192c71d82dd110a274210dc68f1c760b7428e4219895612d4365864b090a04543478e690432086c07482f31c5a0a447e385c1048609ec11a815b0a5212241c885d51c961b5c1f584bf0f2e1e743978633043a260c2c6c5ed0bd614c42c58e0b0cf90876174809d04391226347821b1c5a12d4365864b05e603a4148827b0b8212ac1e88485022a376c15f812105aa04140318a130956103c73987a30f3a1bdc31980b91e42252210dc2190956045434784891b12086c07182e70a3a163473987a30eba0bf416286bd0df60af22c6c489022a1a3c25582190436038c173851d0bae17546c48425072212d42c686dd015a1e5c25f8d3b07d6226436b458d8912045434784ab0432086c07182e70a3a36242148425072212d473488211376392c23787911752) (ReplayFast.packedGroup 6 0x2b3c7978f47094a148c3d24bc9823602140e886250b0a2af656784a494830da408d82270342089405582f30d1e39a47fc8a4103fa0b04280899909320e641cb83dd014a2d7402b80fb08d5266608d899894831af41b48227044a353c05581ed010a029402d8abd0a9a2f24212849910ce29041f04bc980ae03ec2914abd810a029402b805b044a070c0f6868f1ff202ac1b4811b1cd21af41138abd093203ec72384d30aa62f247154abd8d1e39a41f0879f0a0a1554520c3c308410da61b48457044e06ac0d6846302090da61b482270c923b4c0914369844e06ac0d683691aae25ac7ee8e2a86d30da429982248f2b26bc54188f7157a3f2c52043698f2a353c11381ab035a25ac50088670246128452583690bca10823cac2250a3e3bdc3ca4bcb8056050c78980689793006400b849f072e13ac28186b0978b195c7918dcf0a46016c7db80a5010a07f21b4c2251da6292c08a805b00ae0bd432b836908d619e421085b51c5524ce28d8932978700ac0a14bbf8cae0bd25b5c6bf09490a9e2b982051df60a9c0dd42b3856a0aca58ac00901491de67a58bee8dab0d4c5d244ef89de145436a87790a81219601b886485db0954176476b80721daa589c0851f390e8e27b83a290ab12a442a4acf88562b3a566c01f15992bae0f78da48be315dc2f8431789f60c5a229c30d08a50f7e24c83de834700f40d1408b81163f423d9c7b3048517562ea900695c3160c7d54ad581423d62569c1191ec52b3e2318f44959b0074729445388a6090a3d5c2d90f551e9e20287a695971bbc37980ad0f3a18b210bc6ad05fa112c10b4ac5821a12ac164898e95871d1473947418d221d02560cea702852ae60d28eb08ed713fc3b58130955312143654599880210342cc4aa7954e351c6448aa7954e2dd40c28cc0954f060c0c08b7e94d32a9c5348c6b030631c2553cc5f191206246474a6982fe29a2548cbd317ee08445d84a8b806a215a482c9051216188c48448a39516228a546cbdd09da243a540c18916bd29c62408384848729c44188a8104852a2e31188969503211c08f87fa94ff0a0c16f82fe906b120c79144e385be29ea121c24309c5013e404804f1121090e121883490ab11bc6a9483d9e622152121c8470ff60b8c41e8f3901ba17d4056824294f7043473043bd86120c341de4a718d1e0454734451d834e1472537c6a90b6d29b624d846a8b9315b427c85970b923bba0d1c1a31d6108f611e8d8494d305ec66046538ca608d413b4a659c4a0f9a246c48d08aa123c7264a5f87ea381a52ecebf1d0522d645988b50a6e22ba244cd7b09112966327846a94af32fc637817b191910ce7318e58881312a4219402d805a1022529c94116d5293e20a8e36949b3d4c4a845f18a0217c42dc4a4b8106169e2d380aa948f00a40344a4388fe10f218bc037062d28ee0e987e4946b012c28c818502c928c60e98eca9427367401b842f1425055601e8154945f143469a8e7e94273e24067425d9eba097433342858d2a0a12378cf4d06590d7e2068e5f013a1bbc37880ad0ee60d7c0974a0181ae11fc08249d99f8a26124e8cfeb05fd273e58a8b1304922bea4e2c5230ac51d263a484be93873d746ba8f6e937b112c3f049bb8902373a204c4f30811058e28d8573040a058a4dcc9b918c6061464d49b98282062c64d49b7988a2d4c1a98c42936b32ec1a98b729343047c027499b8a0216da4ccc6fb1a62186c252499785c23fc20e7cd870afa0b3c0e748dd8d6e129245dc017003a02a245cc8db059223221a8c09506a206ea429c42904811b8e05086e28aff15fc46d484f90a6213a12ac2551176237417088b891770b7c17288ba9327335c66d85dd19b11eb607387ac9323077c632498d899e29724c5cf7b1bd515fe31188d285db264445e82ed1311149e235857f0a4d25ae07482f48ac3183411245218a42148c6b2833108fa159a1c4c5630ac2193c1c4494b929634f468685dd1a1d252e6888d150bc6345a4a4cc6d1d1232824a0c1870302318249ec1a112d524d601181171ebd040e08180f308d524ce0158eff1aba34ba156c115055a35a20a9c19d02a5059e0b38f96925703a413b4921899e149444ec6410cf917162e287ee913311a476148859c7e0bf243ccde909d521de02f817290df0b8417e44c78526131a1acc475066e0d62432c4fb10c9219e282833087470e8c1a783148b77074c2dd4865885e0c5c570862882cf09940b3486381d2120c6eb415383e2054a2b8c571037921660048d8490af3c1c0a444f183ea13c242acbc9179e079c0ee8bc4905f177c78740cb817e032a413c4f5029120960bd814882c7058c00181ba9047095c11d48218fd2383c210481f867a0e123f4c48108411f761cb83e88f871ea46c2850707091e9e3c987499d9e02da239c47308ee28623a3c391082624ca39ac08503a1145e1fc84c089db145c276472d8d1e24f21afc44b08a20d7a381c0e31ce11a7e23b822e8b4f0f841f28343014915d66bc801302e5147601e8156805f2f0c0178bbf006e2f2a017c02f0066314a28bc51717ea078476c451783c607945f544ed98e62f1c0f38ed88913082c72444878b0a072a226c42508521902222c2e505fd10ce2028e290db90c9e32b86c084bf097c193440986a60c521a3c1ef1ee50c9e0c8816e841b15f4106430780a6)) (q (ReplayFast.packedGroup 6 0xda428a8d67044e2c242ed8603079208ac2b68b0c86d317040008af90932117c0bc819703322c2c28a83690bb617842ee8b09161a12b41f48432895b126c23080810d8111b62ed82268867117c22b841d083e0eec1c2436995b200ac41387190ede13d413f846308ae14fc2a0865d06920d4c5888b071c460412123c5410c1a0d54584422b831213d401a8b03126e18343018b0904622c340a287190dbe1dbc2cc854082c32c1417b827f08c2118c57f82770532091c516403595fa058456c812115e200d40008af9084a3c0c0cb8b0f04562c2c27a8189104e145438c876f06d2001458685dd0a7e196c355863c86d32c2c13f846108ae2c4433e865d124d08ae0cb8f0a82c3048413f846308ae018c08240058d5e12b2000c001084a001427f84f5160e2c2c76f816115c507d62fb8137835a089a002c005026e2c1c01c800102f62bf40408ae710ae10ca09bc7190ede00040bd814115c608ac09b8b0303c2058421484251dbe2c2c28c8369161207d41a485410a86178c32d865d161a2c443548b8883eb126421281f486d32c0c24d842506e60cb471983bb16222c340fe8dc2826f2b8c11587190ede00040bd8425026e0da456c8edf06e637bc5858e33077614645888b0d0cba14fc2ee84338d7a2c3a1b4c15f000108ae000803f02c32b640afc0af15ce020457e413795c605ec584815f007e04da0afcb0915c61c643b78499084a057c585851902c20d240facdfb065905862a085430bb6178c2f0865d15fa2c345878b110d5614240fa8dac82bf109476f8137816a2b62002c00502f610940af400182f61094000871d0e2204dc0afc4f909fa13d45868b1116162b8c77981d303c22bf458185ff0d5e19c44c5413780021c743888005904a00c45714001960a092c0bd8425000a1cdc38780011bbe059458584c3104a00e40158b071dbe2b62000c17b084a00040258825104e2b6427f8b0b1dbe2c1a002c161160a092c230827f08c6056c13d817b099608ac57f81371b4e0014219815e8457118413f846302b609ec37d4161960a092c230827f08c6056c13d817b085210ac0b08165000a0da4582824b08c209fc231815b04f608ac219c2e113910f7635e8b0486d308fc57f423183c60754586421b88ae12920efc21b03be2f6c0ee8bea83bf079c0ef8ca084372fd465581db199d021e28a802b03160d5456040818156021c04086bd20110206055808706760da46a7848304360f5430685611ace0f7403b83850d7608c45368d811ff6143c26380810d95086e2418bc90e0218aa043c6b7010d04a62968956810f04a405580870c96121410d83dd0866117c236453d8c1a1082236c6bd0d8e3b8a219c46b094a016c76943dd88c625ac08a88dc843712646d440879a9e04a40438f4d01561aec35e86b70dea1834362821b093212841cc83dd014a015c235846d01f610cc162812288670b74410853d086612f417987a30eba0bf44d188ee9043047c41082fd0eb61d145358d3b120d208608f88e911cd10ce29e84bd0f461d7417e84328deb1adc35e86bb025202ac11286cb08420b6410d849909420e641ee80a500ae11ac07d812284370f845258bc48253353c055839104361aec35b86f5044a1b2c09485b507820f0c1ec850f1c460cc4299842508fe1e564b5846a8deb1adc35e83910c1a292c1ab421b8c9602ac1c88369090a086c17a896b05221adc36386c30cfa089c37a8e1d202a065c7698abc8deb046c71184a50bca12b6284844c84370bcc08a84850c9602ac1c883690d6e1b1c112822705aa14cc14989990cfa0b047118eed0bc9021e055808705ea1aec35e86b7022a2f1410d8a230d8e121421083e109320e646d0421b810e196c3ca89a111a9021e1798a3d06d236346a780ab177e1af435b80e904361b14112822708420b6414780871e8e09e44a386b103e606c40288a40843720845df8369012e086c47b8ad1095a1bd44e048219a9e3d3210dcbbf06d223dc37a84b104351bd630f86f50d8e241448446f5844e1b2c554828f0cf9086e16e88f70436238c4d0858f12121b1c4df8a730cca2a5a10dcd4f065a086a043c05915563b4c0438bc507c1086e35b86bd177e0da405582dd012e23dc07488e313421bd448480630d8e1214148821b0cfa208408286a7023609e45e280591f460f82471c8e3127223b237ac9a10dea1b1c48448f7935e23dc54146f594ea04b424a810d0d3229cc52d87ef07fe1bd405c4a758e0a1c2430c86f30d3202e433f840714e5270653b8ad112162a6c55f8ab108e20a8c1888df6921329d44e0890915ae199454c4a638816103c55249059342241252ac425094928f600c801f014923de47b8abf0cca298a219c43314f9268e5438a9313462a6451e846f081123a647488eb1be623c2219ca9911de268c54f8a55095610ca473ca7914fa047c473462b9c6e18ac1cc8f9c9793120c03b862a9547101c2078aa2978b117c1ee84a4948303dc6c8486786a627fa1b4c609044a0da416a822506d207d411381ab035a1d846a780ab14820bd408e81211c4a25ac7ef8a01159e219c25283c30d7e3b8a520cbbf044a02ac24c839907ba029402b846b05b22aa21b4c227034206ac112876101560da408d8a4105ea2f240fe8501179e12641c883990dc20294361805701f62f125e7c501177e0bd408d80fb01de) (ReplayFast.packedGroup 6 0x20be32f88c301422402413c659200120961ec846a8fe736243f9482185c61ab213acd8904e90d2e06c834a90270ba44c742538efa094a408cd5f10f1203e32687df1abe37a23f2c3ed0fca3a82349cd890d26357c3ef90008fcb386425f43f787ee280a2c4c58f0b111f662d28c688f8b1b642dc43cd87f20f323d8c2e911091d8e2418e748c5718ac4e947378aae12043d846f58c9e24aa372c20b04f1052e3aa814a8dc719dc368c3c507820c746fc420b88d6082c43b46cf9b2617ba35bc15b04391abe29d83608cef16cc6bb463b85ca1b42123c6570d1e0bcc12345d989b61762315c281124518161058adc8c07112c74f45ff81423b9a2ecc4e10bb116be17282fc8b33100c2f64589880617aa222c283088915b619b86e28acb3d9c20e455f893e128415e45418bc23332261c477098514fe20787d88a330e3c73944fd893e0efa27cc6dd0e361f6a144c2891f71132e32586c0898f103c79044c392ca1f6a1e6c0a10799122604582b284eb09cc13a8488895b04f474581f7101d125e27a885688c729a4553803d1b1d10ce1fe8eda83ab329c63781d5199510ae6548bf303b633321eeccc917de076c65241e586160c341f0824283c725240f18c7303ba31920f1c94903c632e20ecc7e503b1072e0e581c909a21b3a0ecca5d087907360e681d903ca26420eccbc703b22f6a1e4c5230ac90bbe08a82be825b0bbc09643a3881e17ba199c68b0c261b02096c09d021a04b438d869e864b180453742f181ce1d8a0c3ccc1030e31c2161c68f058507366398cab03ae2fd208cc1cd1cb6072c08c84a485db0954176832505d60bc447043258c76237a130c1cb15a6073212bc645089e374a124c05107b6021405442478bf61b0211fc4f5031634ba115c573040a06ea01ac03507c108a62828d6508d6157c0f8c47d066106ae23e846a832b0984235416580ae02920b0cec51c22231a0afc40311323a720acc16b04f5055e47282e111850556020815682a716bc2de41498856214a09dc58f092e1742034c297174100a624c84251c361f341b883c080032bf40008af5085210ac09d8ad9005207c45718b0300d2067458081490482057c0b0414982762b640008af500522b8c0f8849d0936057c15f406980022bd401481f1093a126c214842b029201a4120823f04ae0afa034c00115ea00a40f88b030936127416081f3161a2b8c24c87a9160e0f0c1d489df13de12643d483c3093a126c1648a0d00d21ac20a4c00115ea00a40f98b0d03e22c0c24d814916221ac434b8929160204ec56c8ae30302063457c8b0b0ec202bc573414980022bd401481f1093a01a63c281228053000457a8149122604ec56c800115ea05247428af1005205e40c7819d03422be45808b0b009614640a98b0706a601a437287b902ca0914124815915fd054e00087e515e9052609d800115ea118422b8b110292054c0ce81a116022c2c33e865d1f162c2c56c845f08ae2c1c1c2886682a700044098af48293000457a849d02922c040aa8b0b0a0e054c091415595e2000457a8149160206744088b07085e04ec56c845f08ae14c41a9838515c610944b3849901262a841df83c30c0a08a20a4c13b08c6115c13f81048277000457a819f0292204c0008af5033e05243c28b110936126421281f103e62c0c3588b0d0d2e04ec5868ae309322c1c1e183a9141905260008af5093a052457881951602000457a819f084a118422b81551e2e2044267851116162c1c588867d085e197449d81831e1a2be20cac00115ea3b2c0008af501fa12740a4c1f1024504ee70d87cd06e60f02000c001160203fc09d4141807e3fea09dcad9032a2c2409d80b315cd04ee56c814115fa1d8457c817d0056052438c86df0e2e1da40ca8b0900022c040d5813b03a6126c24c8429084e109422f82270bfe17dc5868b0f07c2162427c83a3105e22ec1928b07073e1f120cac14115fa182c0008db31601050657e8ad9161605041a4835516122b8c057815f15ce126c230860d1bfa107a0a0cad9093611840ca8b0902822b8c0af86c0832b08ac56c414195fa17f45858ad90056062c0a487170dce00045808227032a050457c422b816a2b8a0a4c13b03a600045808d2f09fa13d458883c9161500d628f8034827708ac27e8afd00022c0409d843315b200ac19981ab16160f740a487190ede091c1128afc866704ec2198ad9005608ac27e8afd00022c040a487190ede0ccc58583dd0452091e2ed824688672bf40008b010352088209dc13b02f20ccc57e413b82762c2a1eec5190a2a2be458781950bf6088a115c22b15fa180c5888001160208ac21286750d52262a115c22b161a079457143c98852109428186770c7d08ae1158b1084631274091422b80022c0433a8b0d09f210a4212863f0a06143c585813b160e00e45858afd00022c044878d2f0352065438b8ad915f21b9c1a98141809601a209dc0011602062c07f8ad88003000457e40358852109c2808e54800308ac58780351606000417b83dc8003000457c822b161e3c0c56c8529027609fc214842708be118422b81410aee13ac28085090a162c2c588867d160e0e1432e835314f9050601a8b03028208c40fe895286d315dc2ec422b8932117c2e083690456359c1f080aa8457000457c822b16161824507422b88be12642e083e915ce))))) (q (q (q (ReplayFast.packedGroup 6 0x4b449f4159915a25640ac895306520d144ab8d3b0f2e02b44a783778dba24fa1a2c0d71ec22542194c959052e0ca44ab86c31de2257c526861f09561712194c2e312b229ec4a7415982b20a444a9864b12b21b0c363895f149a12ac1798fe9115a256c2e080e91ce609ec3cb815b0e5e087449f415992a622b4074829102b21b1c325895912b61b0c4af84ab0afe14644a882dd1fd23e1c2ba827a82b30a444ac86c702b2256c49f87530eb6103c174809d015a1d14316427d92b21e4c739896c84731fd43fb88b1122e22ba0acc9590d8e1214074822505fa2c5c16e82e305d23c8c0ac8943129a3fa47c3840f1ac60f5c6654223823e2572105c3fd1ba9059e30f86970d9d03661b3837708d5032e392803b084a11fc074865908d60d1426f84dd01ae3642054c0a919c633a42ef8cea815302a42f185e119d902a63f38ce4807711fc06c8d9b14a6082c01d86a9122900ee01d80e9084a11fc32c882709b2003c0088a431d7e0364194828f1b3618bc529820b02ce002c1a5839d084a089c2d581fd0d460744252848904f900ee20d842508fe03a4005800f00220d2c75f80d90652366c3178a5304160e7400484eb0d0a350425281fd0b0600ec76983e48077003c06c8d9b0c5e0044105847f14a6350448a80e914860a3c113842508fe002411c800d01b2366c105800f065218bc00884eb1d7e294c6a081fd0386251c2c1856b0836102c0748a43051e059c005834b073a074c22083c90076009421686950bb602a411180cb1746349c64285c91a51032e0658b6516da2e9c24b8b528197032c5e680af1829032e27a823f0e2a1c6437f86df0b2e33dc0658c5c8837082c52980d91b3618bc11c834b0022003c23f841b1a8214f448a441b884a11fc0748ebf14a6082c11c834b104e106c3068e8c8817109423f80e914863afc06c8329051e059c2208239079200ec1a5840b17ba14f443c8c9b0e722d92205c42508fe03a4005800f00220d2c75f80d90652366c3178a530416088c1cec39d09d635042c381fc84470fac1058a5301b2110423f8ebf04720d2c4798e8d1a9e17ec1f289350b1a047c205420b94a60364194844104721094074847f14860a3c1e48d9b1d7e00ec36286a9084a195c10582231519294e06c86ab1b350e7626c8827073910be0ed8c57085e3292525c39307810ade0ed8ca284fb0adc13e4a4388fe036475a4a418ff21fec01147d98fb207fa51cc47f12cb1ea475f8eb11485245675f81fe91e7241c4b28aaf08022aea454c09d081e2b2c4df489d91522452205c405081623ca326c9750a7e23222a5c4db0a96193444e48e591ca07424e2c06f1eed26fe20780b8934709ec58c820a901f203c4e245478952151a49ac8d51f66288a499c11f119108f64d1823c91f312841df4337877607fa0b7c09f066d006e0b8816f09b636e2009c01f0026002c00d8e79126912f67c184bc91331dec0b946af80ce1aba407c66d1b991f9e2ee8ce68fcb10946c446038c06282a076c4711b6101860768060865318dc19446f585221bd23bfc461101d1b463c186d08ef7193444c460389521f92231c17908c505f60be893286530ca422145c58e4e180c246c4ab0b8a3aaa234c071008d036e3c984690f2610143cc875101b50ebe2678e86816f024c2c980b70ef60eba19bc33708f212dc0718647091a1dfa257c4af137d180e30187e68b2b16442ca88f885a70fec1694a2d815e3012507c4d11d591f2e2c88ba90d5a122c3e54a038522372a1d5c7510c320eaa131c1d305b5065613181948f831f042f749c199c20ea45fc49bf896228124dccc31016a2ec24d7c9af189202d45de49af816602bc60348c5918a2f7c0598bae918b02bc05a8c2284cf23144d7426584ca099a3b2c0ef08d51afe35f8764935f34345c783531a0d04662be8119040d268e006823a82331a2408c41938326141c4c5c98b1e3126663098f6890b305c40b784cf10b1262e2928f0900be262a2bac5290ae9218e01e805310c601e24c8c3490841263e0408d04931701741c44967992a32cc1028d1092cb103455149419282294c649494192ca05f44a08c7492cb2d8c0bd8b86918b23146848355171923161a6834f17211b4e80b88c4835710940d5441988322faa05fc0bf0da5239e08080f108d51226045848911cd252645d853303a11d961598ae0862f1d9418b493b81d609e249cc045078524de05389371b0505960428164926f015c05341638f9e058a497c5150a36325a197c349065d24260eb8908925717f411349138072244a490c9091d2a3baa489c3c70df924260188dc084cf099c2354907880a298a482c1d31ee5092e1258dde920328e44cf815d125d23de1ed8d628b0b161439a4821821a2082474c57d0c4a239e16781d091cb18946cf48e389a613842dc48e183a6089246fc8df0b22164c54448df953a165454241598cb2056246ec3c71bc9207e04e809f1ff910665bb80af18550ece21283b3083211aa261c28309851ebe2d18d411cae207a2b6c3fb0a6e15b2331c7af0cc515fe1718ac489df177427744ad8afe236212fc139095908fe015823e80b3016412f48bb80262b321a5c47f069517362e785cd0ba6090c275489989b62482290c4cf0a410ab616a82ac90f3018c4dc487788f2198a433c283118d0d761ae8dc505f9214e45f80a111e9) (q (ReplayFast.packedGroup 6 0x8820e4c1d30391087e10f81288b2b074c2de41ff83fe04a22c6c5b30251161e2d88128829f053c09441f783ee04a22bac1d30b710aee0e982ba83830704094453d8b6a04a229ccfb91c823f9a275c2c7104106ae6d58128802b121414880e9020a192c2128ef1148606ac3d68635002a0d9c413839d0fc9139e1fe84270cf9138e62b81db1781137e5f381db193d137659c81db16dd136667d865d1a2510be6578cd3085e1de226ac45908ce119437241638f72058a266c5830651004600886e2897f00446ec44a7802224ea24bc0110f5d1226008881088a7004433b444380221dfa220c0110d25109e00887de883700442ea441380221672205c0110f3d05b6008816c81a7004406940eb802203aa1fec0110d41045e008811687e3004472543c9802218c2152c01105490ef60088b5c873b00443d24377802236421b3c0111aa90d160088d5e8653004427540238022008a186c4d71c790c2e51f858f14650c261a4856285b710946cb8f8c85b3142425a42d5890a19f2161cf271d66110a140c595050106ae23e8f271ade0d9c0d5428f8332262a140c90d0b2623f210cc28104320fc41fc8aba85030fec203840f156908665638405156d013e41987f9043220b4421804f0afe2142027c6c5009d08660278843043221443fc82850d8e2132112c15905f9013e027882d044a0b140fc422583ca013c416822510860a043fc427d895609f2140c115095604f409f81f905860b5416e812904fb1f2c2258884809f210c3fc82e3044a12ac1648519009d08961128850848708644164225844a1fe408f8842844b1b0c426421985ae08620fcc68f1ff1078e0fc81e3025108663448ff883cb2884027c2191436260c4fb88d7009e279c33281e51451086669d8797015a260c46b804f1cb2279a096c4cf1d79013e09682191452013c4fb42198cb61a5426641e591ae0864096c11f144d013e46b8a21050a289c09684850c96260c174809d02b20bfc027827f050205e44ea80e905e6268a0acc7530eb602b43a289bd025d013e46b809d05d20a14425884905fe04ac50487930f4e1e5c0478091015a3d7436e804f025d04b651088d70cb6212c424857f13ce089c0bc898305d202740958a090f261e9c3cb87a3011e0244056875d1eba1b7409782ff009f042414580e10e7d00863538f990c361ac200fc2d50251006677889a90c3e21dc4fe401180220c2475c4011802209f4121830d009e089400f8889110e21fc43e862310aa21ec3c48018803f090c186830b00323e8413e8011009e056444f80191a761e646a88225112a101409680970e92213c027802108620ea400f415980320a3c112804f03ca2814311847704861f840ac879910be18646c5833910d9079600c828f04fa0044121830d05b2293c427804f025a11dc0f283eb09761e6c3bb87990c323f6c7dc82db10aa21c47f4886085b721ac7f4885c85b3004413e88ab04850a3e13e80110d96013c13e889b044a224c0088243061a0a3c527888d109e2152147c5d30485089612182d9003104b600884a70956227a027c27d00221b2c02782d90485013e13e8011112e228445184e709aa18e41218309061a224400c87890f66222c29e831119c1008630087b2803f09f400884e709aa18e4677860d0f65006613e86cb00231b143418427061a12940838f2d025a0044147804e8023004440d845307d600643cb80ad1cb23d74434401984fa1a7c732889a8023200c4058807100234ec3d1879d0eba18cc0108019003e004413e880d14fe1ff4121830d084e0c2c51e83e90b82372441a8804825b1a0c213830d094a1b140838f2d02520b6c112812c85b722044398809058e0a5440d412d825200640108f2d003e004478e8683084e0c342528309025a200c4038801058e047408d8cd30d52077a096c6c5025200640108f2d003e004478e8683025a109c18684a51e5a09f4184811d0236047c0ef889b10ea1aa41638cd2825b09f4443888310d2103c096881a809f09f402788a085b3104c0f285f307790a3e2da878285130d345cc427d9e4a0c2475c827d108e20a441f883b0ff611bc204881a84fb09f4423812b0ff509f61868309077e0fac79282ed06123ae4792828904f907ee16c812883bf077c0fd8128851320a441f87fb108e138c418427d9102200c42d887f0e0621a2111c547097d07f60fe883d0253256409488ad0446253c1ce895d12a609f416b821912a2138c4ab427d92be24fc4ac84ab025222b44a982c504fa187c778895708de1ec213ec959095604a4111894f12a622b416285af1056204a111c8ad12b2088c09488ad04fa257c16b8951021a254c16289590432255c2538813127d09f609488ad12b21a54255828905b61b1c7f4895b0b8204ac4aa901104f909a6173826885132564456828512b908e606b8f6082b311dc1448a6a82530f244ac812912be0a14456412987920ca41bb8fe90b82195c0ac89590d8a0d1411c88b301d21e7420786330bda17ac29c88b50b16243c03b8fd71fbe0a3c500861f018e04a21a2c345079305644ae4377873a05644ac88ad12c60ca4095896f0f261e5c0568376873b22b41a2c11f12b108e611c895886530ca445642399a761e4c4a2869f12ae0fac11c432992a205644ac8345081e0ca44ae4345868a257c4a9857f12b10d16362895a8653) (ReplayFast.packedGroup 6 0x27d416e82e304ee09ec4f282a90a4a0c1c7f486c3039a007a16bc0db11aa27d41098fd504a907362f881cc8427036c4fa88d5058a007c109425581b627d446a82c50f96289416b82128337036c4fa827d00322354162819b13a618ac17380e30ab2079412a80db13ea23541628213904227920cdc1210032066c2ac85450c9e03a413e827f090a041428e860904fa09fc06d8019090a04144918af318a21eb40bd817318a9066e06d80e9048a10b4298827d04fe0064242865b11aa0794090810500c6147476f82f905f627f42b48a070bca0d640bc81ad0336057c1458c51042631521acc019090a158c2788af30a450bee13e827f01d2006424281051fbe0db42a4822715e60e22109c35f04250be60f285310032036c2a8850113fa17942b48a06852b133c2a5427d81b6235413e89e5021a27d4162873284fb006416d80db11aa27d44c082e904fa006414882d7144a007c24282c50b223d6c30f82f31fd21edc2f88cfe84fb036c59288d484ab0b5c00f87cb1449006600c82550d9509a639e89e484ab036c4fa88d505ae07ec4f28ff719e900660af82550ea602b406d801913a6176c46a893504d23fa412382f30672207c488426981b623544fa89e504fa3fbc151425581b627d4733815f81b623547ea89f48033036c51188d513ea0b14173828305f6036c511864713ea0a0c46a80e3058a1d4c3ab80ad0eee17d469b89e509160b5c5128269126a006474740db81b6057c347897704aa0a544fc82f913f612ac5358797015a1c0a180c3d113e10be616b815e852b036c0af829505ae27ea14ac0db12ee09540af84ab0d8e0794207853f098227243ce8fe90c661704790801e850f28ec1e1415f84aa036c0af811f13f109f62ea86c504c5057e12a827d01b60b1432586c70d8607944fd828713e611bc0af89ef090a036c4f9846f084612ac16287e1091a0ec43cb861f0b1602b43ff8e15071627241e083c3052203a41f5830f0cfa378c76f8e38850f12ac1628ef10c3e3aac56187ee84fb036c4ed4217825625ea06dc28701b6085c12a82c504fa261c14a848b0a320b6e36381e484fb0a1c162838f04aa1f842258d3b09560a1c06d82c50afe0bf43568755092a186434e861f1de2278c00f86c704fa0792143c0db04aa0b1417382e905c60be44ba89730c961b1c7f484ab003e07942e08591050e39cc3cc879d0c3218cc34d85e7055b187c29882d4850f095417480db05ce0a444b940db842e0a1c51584ab04aa0b1406d8a1d08de0ab206dc217050e28ac12a82db003e0b1425582ad08ea27fc4d480db14150b6e10b8287145609542bf89e8842f1b0c36281e505ae095414382c513d20b8c0868216855b1ec44c241d9884a007c34782ad05b6076447081cc85f3261c16b8974850f047c12ac25501d20a1c17c84bb04c60a4424288cb022a235446d84ab009e036c467830111a6109475c89a90ebe280418788cd0882018c1ac88d08603235412a82f90976098c14388db1a761e743198300850f0a1c227825505f212ec13182c511aa236c46c84ad1fd222ac46888b714d613243cb84910efa0f32143c25505f212ec13182c511aa236c46588d9095a3fa445588d10b8211dc53584c90cc61e5c24882870efa0f2c45288cd02423f7a25dc01f05f2236c464867f11aa0b1425d81e50d8e236426484ad8c3e3bc425644bb91aa232c46482f911b612ac162851905c222da180c6c7098e3fa217cc6c511960b5c46481fb03ca0be436188d885f3235423b87db0f461d744cb88b684ab231c46a82c511960be412a89a9119a25143d1875d0b5e22da12ac8cb097623544698d3b0f461e743ae863304aa236c1318ba906020b7443388d90c961b1c71d84c783ca17042634255919612ec16b88c904aa3fc225dc8cb003e232425d88cf0e321e8c3ae82c510de22da38cc8d50e32234c4d4894511991c6669d88d489770e7c17cc8d5119e12a416282f903f6007c46d88c909761e6430c8eab1d3a187c0f28ef10d8e12b225dc79311a90be646787191196235425482c503ca100c39288d908ee219c25d87a30eba0be412a82d70d951c9636188d50e4a232a38cc6c71196233c46a87190e4b036c46d47199196236446a8477119e12a416282d704aa2212381c6dd1392195c7f483d1115627c2372c68905ae0bba371cc31015e2fc236fc50d0ae91b3e22983c28a5714340e9422f8bde319c11744e788ae10a427344318a5610c2112c2e9013a08920e9c1d31b590c360e9830c82533ec409446a183a63a5a008c01102511a4e3ec81288b5b16b409446859d2204a219bc3370251004e00981288cef074c4c6411983a6046232cc1d31e2918e60e988e28c6325240944497892e04a2229c4530251188e0e987c4838f074c0e341cb83a6072a0ecc1d303b109860e98260839f074c0e7415383a6054a106c1d30419186e0e98a2e8c1f074c70645f183a617c22f6c1d3127915860e98560890f074c24345d58e8e04a22e4c1d31cb514ce29981288b8b1eac09445bfa01a04a22dec1d31d91081e0e982068b73074c78d45b583a637d22d9c1d31af1051e0e981468b63074c74245ab8c1e04a22d2c1d31b0d168e2d281288b3b168c09441f383e604a20a6c14d0251165e0e985be83df07bc09441e983d204a20f6c1ed0251070e0e18128838b0714094422183a6))) (q (q (ReplayFast.packedGroup 6 0x457281db162d073e5288fdd024612740e7423999960784637418d831a2a02112cfef1182028447f4217984e30942f08c22842b17240af828683af086c221867c830733ec0c18c98838f344c5c9818d19f506d635286228303172415985c9090e0b3c0e4416f8812001a0afc1c700160d1a071c6c701c627d407189f902be272446580e3000e195c36289fb095629ac3cb80ad1cb2276c34783390601057e07189f908ee001c46586dd015a1e5c3628e6a82b303ac6df8022824f285c16489e0824b18d477840e382b223543638a23009e24d43628a2501c627f44d484171dba18f450c8fe108e6284404f853913a604944f287411fd2173c2f986d0824b362c73782a281c7056436389350d8a289446a826902b223543638a23022a1a3c1ab8a1102de274c12382f3000e02ac3c6409b859a0b1c4f54099800a048a003c09b12e6038c4ba8981000e25ec45b80991c2a25fc05689a90f2e25144bc409b9302001c4bd88b7013625e40af894481c7260445b812b12f6001e4bb88b70f26001c3cb80ad1fce060204dc099135225fa04cc977116e34ec3cb80ad025625d43b88180800f06d40eb89770f261e7431987a30eba1e646a887510f36101404f897d013602642598819102a123c249810d02120494093897501c608541e780070e96089406b897f08de25a43288de312f20c3c241821705fe0bf413f82d10d2a276439b81e5045e059c2f585150c8a0c1422a4225821a25d40718532842f187c2c58fd7130e27642c7873703c9085604883ad061e0c4c75c897e836b1e4c3cc8751103220540eb8493021206d404880370759075e4bb87930f2e02b469b818192e6057e4bb815f030106d61e78cc481c725dc08f898502be25cc17380e3175206d2071c0e312ee0b9c002879108de08e44bf415f82be06d6361898683031e5c05681b509d239640c041b58f2e1cbc0028fe905e63e1c2e081b5123e060608f898482bf05640f2840f0d2a13040af86cb02b207942bf84ab0f3a18cc3d186f70eba1e6430c8797015a196c2078657048a0ba404e88a91eba199c7b78ba9092a042c13f8027030202542c783a3055a1a620c0c79d0c661e8c37b87970e5e103c37586e90e861f3c1458f7103020e8c2b8821482bf075c3ce863302be261c4ba8fe90b82378410b41d7881e013c69d84c10d3e287c515801581ae00520afc2e3021a15fc4c38e591152097407480ad00c609fc3cb8a0114cd0566362815f03ae095c11286c502be075c0ac82850cca0aa20acc6c7050a275c0958a0b013a0a140518a1505d23f9c0ac80ad0c761e5c49384330ec627fa112c6c502be075c142822505920b1436383391fd204ac32f8a150b82180a162c28505531b1c4f442258d8a057c0eb822504af0a1431041d783ae1b1c46c41d78d8a057c0eb85d3116e29ac3cc86190cb612ac1628fe904ad075e362815f0cb6001446882a90d1e22dc16282f31fd2091c3ea85f303ad0b1653587a30eba111446342a98d8a057c53587990c32196c2558257919212b4393415f91b61b1c4ca40a3871a0fb417480a302be04bc31684510b85075e1fc8517014233943cb8cd519961a5c3be82f704ae1f5a017c1d7005d09f602784e684f3075c490424b881a1aba0b7c3f502dd037e05980de83f7060c12541ab83f606aa01cc0390df9076609e81d884ef3a2c0fb4275827e185c1944263809e1e8205bc407016d05ae0b5886283ff13b40ff42598da6405c78f425597d230a40588cbe84a70a444fc415181b6054406f8b4c81b7036c4dc42418a7a0f12109cadb0949076628f84cc839b11dc32e8f3f1d81066e32782d482bf02b43cb87090f023dd4223844882830a4c16a411d9d023f940a08d5681bf02c459c40db81661b8a00dc259003503660c3818b18d500be018807d12121bac37483c70f9e34bc26281ba803f1c2c2294019829212144a3824105aa134c407400581b627d446a8019000a274c17380e305b6095410940058032007c00282da803f03a413e827f003212140908104800b048400c80db090a09f413f80e90c9e007c3db86ab0bb600bc06c8a19144a047406f815f0a120b6400287870dea09e4370861504e9057e06d89fd081a176c2f28a070842388206fc0db0032121413e827f01d2193c00f87b70d56176c01780d9144a3f7c06f850902be12641e18227140e163c590415f8032036c242827d04fe03a4327801f0f6e1aac2ed802f01b2018c46a8f231b9e0cd41b58a11078a027c1698a0704a61bba06fc485089a12d426a8f2281b3143c4b8844d01b100be00f80db0032121413e827f0f6e1aac51288d513ea3ae408e898103b219944f2401f81b627d413e827f0032121446a82c50a6200bc50c8eb901ae0c3c06f81e505ae0374225845101c604144e9806306f2007c1ae89fc81bf1b1c00c402f8a62036c4fa827d04fe006424288d5085a066c06381cd03ca15642ab89230c5627f4074815f00ce11c4082811d0a3a3b7c01780df14be28441098263140e1004188809306c236d46de4263809e16a4209826281bf036c4fa88d5108a210416280e101be032437c83cf0d9a042c7a041cd8336031c21680db13ea09f413f8019090a23544228841058a0b5c06e80e101c6037c08289d30a3a3b7c01780c90df20f3c366810b1e82007e00c864f0a3a09f413f80db11aa) (ReplayFast.packedGroup 6 0x142af4261800a09820efc00503bd075600281d486db00147fc4317800a10ea180c00514a10b0600285be857f001473c42bd800a32ba15cc0051ca10a8600288ba84ef00141bb4257800a3322127c0051879078e00281e28493001462c423f800a2c5a115c005164d08860028d028433001415f420f800a0af2104c0051a1907fe0028cca83fb001464a41fb800a2fea0fac0051675079e0028c76838f00145c741bf800a33e20d5c00517d506a60028b76834700145d94183800a0b020bfc005196505ae0028b4e8267001436f8aeb0af215ec00084a482470c045c04121843203f667280051996079c5f840cd800a095a05fc9b5197902361ca8fa8810f06ac07188e100f3001413b4065881e079202cc113011901461798652809b001469f404b8d1e161200dc0311a71000e0028ccf000a006c68b804b172607d40018d128097001400d8d17009a30fc5fe80b5173e343a001c005009a30fc00d8d1700060924495819f03f9000e002804d187e012c64c805100b22ff468780811a0a019463c80311a721c3c38b87b90dda01e40d48cfb03f6000c0f28407012901e6002801b0e02345a032c0050036345c0cf870080a3001400d8d1702f21c02026c00500b22ff40258c990036345c058804d015e343c5c985fd0246001400d8d170bfa2ff463c803100a2089c0d681a91a2633ec1c7870f0f7207ec35e8d0480b32384002801b0bf6345a028c0050036345c0bc817f044e17dc689404b800a006c68b8f031726012c2fe812100a230fc0578bfc80a3001429488f703f9012e002801b1a2e3c0c0288b92803705ac002801b1726012c028cd0f016a2ff200dc01b1462021a00dc0050096343c00d808716522ff402c80b5199e2e4c0f48133033e00f402880ff010232d403c8cfb1a0a15cc03e848301e208240dd86050e52326438f8f0080b300145fe804b1a1e02c461f404b800a333c043804b0ac207a2025c0050036021c65a8d67033a067c0d0818f1726344c64c892f0096081402c8efb0e421c8c373876f00ca342c27983530a86291c26c8c5b0b623462032ca3b010d0166002801b054e01f45fe401b800a006c61f816b17fa02c41cd8d0e803700146678179078e00140668b93010e2ff401381791a26071c0c28c99049e2b7402c801b196a133c6828cf105720a8409a857300fa3e6c10481bf103a316c03280bf0e5103360028179010e2ca407e800517fa021c066816b02f208840f48cb500fa343c01e805100f23264115872b0dda03fc0c18d1306f2342c01983a5012905ae0028cce819b00145fe8ccf000a05e40438b29044207a465a807d019a03f656e816b1e210336002808702f208840f48cb500a200f403c83731a160df468983491932060c11581a301fa1ca468c831718b5021e0028087019a05e46b381fe819b001466780870ac20332099c0050a3614541d840cd800a2ff4043836d18f204cc689860b0ec236cc64c80cd0e3a1c4477940cd800a33ec1b680cd18f10516252868f11c904ce0028145172631e411f870f0f7200140fe814517260db41d68c990266083c4c743ad810a2aaa0a2c0870c1a001404383ad1a2623840028c7909ea0db40a2870f044e065c64c8163162632d21e3c609044d0ec668987611931021e00283b11a26021c5c980e3026e333a1d8c0051a1e17840f2438f800a050c63c4087800a0db463c80630056333c1c780870ec20ec464c8cfb1282050c0028c7906da1c3c3dc80cd819a263a043c0051a1e1704689894b09ea021a1d8c005199e18246d9438f87160db42e080850b92169a1c5c00503f90db60028c3f17fa0db41c5800503fe0e3c1d6c60b026d0e3e00281ff071e0e6e0bc8d66871f00145fe838b000a07fc1c781971acd0e3e0028c791a262ff401881ff19323bf438e87110ac234e21c5c0af17250e261a48e2286db001461f8bfd0162343a13ac50304e908e6002823886d7013c194435f81ce1eb4082435d800a1ac216bc9c119dd036606c82d686b3365c7fd43578b9a0fc46ed434799961504668428589ae13942db82848673020462443278a120c4e2be8574860b276c16589fa85130a245cb8d1b06a6347a144c289172a0d5468e4289869e0a22180c1e71671077665381dd19950bee5d88c2103b630aa17ccca703b62fc215bccc7056e2fb2171c00503fd0b6e01e890485b307446a28e9885af2e2c72e8b6083370a440cd42d5884a3f3a167c11509110b1616287a8858f0ef436042c58aba1f320f2c0e303c90ab633a86ca8553044c1cd8a54819718dc31780cb06510a2e16e832705d907de0fb88e903fd017e02f805d14b23e5a143cb9d09de2e6a010cd4b00410a1609c813d03c508e611c8bf084d33f5c2d88fdc84bb101405d86f30f3a1e4a0f0cae5162e078457b4231893a1eb41b34123833e089a090c18f044d00a600282308023001400884250242144c2148641084a048428984290d8618fa008c011093a03e409140118022126c358825d0051004622f8457002204842128e1b07760e1c03b87a9024100460908371084a386c09c842914761ea42a6801084bb28ec0904029884a048470d849908c2115c01485ad0cfa1b2a12bcae5162e079c5904121893a026409c849b0852109422f8457008203dc1c287c30ab6141c2ae85970c7e048436584970d61091e0d082268003)) (q (ReplayFast.packedGroup 6 0xc6c00a431f863e00521bac37500290d961b2801486c70d8c00a407580ea00521bec54d00290c861908014863b0c7400a437b8aaa00521bcc54900290dbe2a8801486ab0dec00a435386f200521a7c37d00290d361b7801480db01b400a407380e600521a3c47b00290cfe19f8014867b0cf400a433b890200520a9c08302a50be61f683d085e30f3c20b82f31a610b6e07b827682e7157400a405f80be05ca0e7c369068d072e041853d091d06ae0d58b3d01622d420d5c0b3016a2ed20c8cc4117fe02bc5cb40e59c36172c0228139147206ac072819d05e209da072c121008a004470d85cb0356072c73f847b0272064408282f101ca008c0ef86a31ad506460908139008a386c2e58a39035639fc0e58ab9032203cc34186c508f6020c13b8533138a3d0c1d98ea30d760a2c4c981e483971aa473f41c98caa11aa0d5c0d71c35048607b803f0de201b408cc04f04ed029e071849081070c5c0e5808305b6029a066c2f903fd029e18b81188107020c18b811905c5020e341831701c6020c161835d014e16f40e740a78d060c5c071808305860d7405385bd0131029e041831701c60b0c0a3868306ba16841cf80a708960f7415e811b1426138a053c4a114760efa041c0e3062e03342868ecd0b76183c000857b0db21b0c1a6812102a238dc04180a7090628ec75b4121819a0c5c0718ecd000214342dd86d90c1e15ec2b2841d07b21b0c1a68115106a06aa066c31703be033404281c8819b0c5c071815103be033425080890b661592066c31702a2038c2108121067603340ef8d5903010d361a784ac83930c5c17181c903bd09a61c1801504d20d341a98b7c869b0d341aa8b7a84d30e0c13480148897142c1dd85ba869f051c00a85cb1d9a112a134cce316fe0d3c66f41cb85c6077c13481ca8247048c0a344ad8a1a3b342dd8a0f080112361dd8ffa84af19c412b4449881a07920e4c269039106360c68a1087ef300459f8c03070612320eec1dd19c906360f2840307ed057e0af81ee830f120c00a417d893a2bec57b8b231636084c27f817c81b303640c6818716fd105e08a8182876f1b54692428985120a621c2ca7100290cce164892885b308ec17a82d90a7a114c1b486cb066618721a9ccdd06a6338a124c47d1ac2034a0d1c0b3016a068a0e3c1c70492093a18bc0e311c10aee71a831701310ade13586ca84af19d40d8414781c6051a124c0b3015e07ea0a3c8e1028d06d624d84a3036908fe17a86c0841b0e1400a41ab85da0bd415b41658d1e04543e941478352051c0b2860107760e7c11f83b10586083415e81ab0d4a1f4c08d8257142609220d5c23f028e05940d483b70c020ec410681ab00f20b0c1dd86cb0266192c799808302362aa41fa8937104a03744f189f309d6234a0d5c0791e5604540994165847e0ec40ef80850575051e11f83b1035206ac0ef814701c61b2c20e84210fd2192c0b28dce828f0ec40d581df028e09a417141ab8762112411f81ab095a16520d5c50d082e12b42dd86a90db206ac049861b0236386c1fa8a04895b18040d44417835218047664261882e00520d4c1a903fe02d40d5418183020982253cb7917da02bc616449787e20fa216cc2d903bd125617a8bbf094d124e1718ba100f11246365848f8d060d72182c50b0779099e1c182670029026e04d8304815302a40f24287850e2e6201cc24d007112361a98014823301e40f08118891738c40638fdc8827039c1b38412891312143ca44879afe005223bc53d05c511ce1718f8100f101be037801488e30cec00a4461828e0b640e2873488ab038c365445193760052155c5910555113e1f583ff041d05b60e181c102d9112e26e835307b911261068078888b28ec17141f1890207c2008c42500221f321abc2d50d921132166c111022a251a155c2cd0005050e387814285330e0c00a407780ee005211ac391041f38dc00a415b838e2e5c14c8b84825714d413c41258a1a16da00ac1e5119a27f400a812512f20aac29f412593da005417384c3088900564e588cd002a27b44fe84490afe27744fe8657002a3fa42e082f30d1e04541078235043207e41488f9f02b60d5c092812b13da176c48382230f2e1e7439786330b1208744d34449802a1a5413dc5db0d95005600a88cd013a25e200ac8cd01d2195c4f689fd023e11245598015052234ec3cb80ad0e5e0a8c5308fe905e6170413d86b7135511264fe811f088b1b0c4ff4015911e2ab400a8ab28887162c1c544418b160d72202c45f09322cac2028b1c8877114c7024433859236642e8442f893e0d72216c53b081a402a215c45f09a910660738d7a864f0ba44e842c3858601e417186a9064d0b0e2d88a3b042a077c354863905861e1a209c0ef013110262508098880b02041f1438d871a17fa1a3cd630715076e0ed8cac824310740904005800a0d1a133c00504cd0fce00283f283bb00140ee42fb800a0bea142c00505091006002842a83ef00140fb41e1800a0782000c00500010f7600283dc8043001401041cf800a073a1fcc0050b010fd6002842e856f001415b42ef800a0bba0fcc00503f1097e002825e8253001409443ed800a1a821e8c0050d250f3e0028f86879b00143424337800a0cda1e5c00512cd004e00280128763001420c43ad800a12fa1d2c0050e590e3e002863086ef) (ReplayFast.packedGroup 6 0x3a9418d8a01086e3abc13f854f1ac21914003808708f21f8c5b889f4810f288c4fc832711b101d61da800906960c7c0528ea50692095c2648fa480df0f64041808700de01d4069842f1272030c0a783310785030e1ec808701a610bc06140d3810e0f6406987850f520132069c0870a2201d40378083029a0cc41ec808303be087c0fa407587b201d40cc81ca80eb072c1ec8163010e3ac41ec804f03be01ac0ce8413140101be03a8347063610f404384ad0f0a0f64212804f0d46023406981df067e01bc0d0820c80eb061c01080750d12105a03ac08700ea072c28886830d8618fc16a861301de11ac19f80870a221b0c16a804f018b02341e440c38f520f0a03ac42104c2021c1ec808300ea053411381de80eb013c3618ea5010e144413083bd05aa18fc35183b300423ac403a819d031e1764360808d092901d61ec81de8043069c13083b30042185c1ec808300ea115c22d833b068e0d3431f8d73010e16ac1e184a111ca04b41578e3a80eb045c04180210c2e031404385ab034e09841ec82e307860e4c0a480c304b603ac6dd826f044e01d40d8837d04e905261ec81170786128424c80c5010e00840d382610766052423286250942126415785271c75052623586571cee0262075c04f018603ac6dd4117818a021c01086a3034e185c041831b063e143c1da863f0cea045c37d816d0291045e30b81ea818b069c01083d9009e080c0e489390786085c758831b06c60dcc0628d73128e36ec17e81168393080c0108511034e185c02783b507260e54194833d0d8635cc0e48ebf087e03ac73b42178406008435184a484070f6424c80110785069e0d382cd0041069e01081a7071202620d3c3d9034e07d61e183910691069e01080830c1a069c24c82c106ad069e2fc860d0c0e1b24010861707b2013c02684771c861a9c73b8d730a221e14069901b059d066621b8439009900861ec80210841058e75f838a828301cc0a0414388ce03c400a414180da008a06fc173028102ce07384c68163143432c402f87d6079420683fb080e103c05980df005e02c40b185df0bc2050c604813717e9050e1f38143044e2fcc572850113162a444d9414382f206645f9835306f6069c5f7807902862f1a0ccc17911c2065c0f681ad17ae2f8428d8d3282c702c40f28bf7044e23840cb819f02f206b45ec8bd11816178c1018c0d03da2f92017c3eb03ca02cc06f8407005e2ef461b822711c2067c0bc81ad183231342f184f5189e09e40f68216805f079405980df0bbe17840178c4b186a00ce0d683c6805f07942f083eb081a02cc06f8407005e089c6198ae90a02262c60d803306260bea019cbb106a630bc019816318261374610857300fa08141a841638ed605ec07f8254805f05e40178c3306a6069c1bd8c2f00f2304c0a1c3130ed500be0bc81e511c2065c0cf81ed035a085c60b8bb9005e307a059c1e507d602d405980db135e089c47085df0bc205e45dd8bb903da07cc0cc88c517562eb401581630285037e0f281f50bbe178425180b101be2d0c5a0822711c207b40f9819902f2112c59982031669128e0f285e10bbe101c5a68b3116ae2d5411388e103da07cc0cc817908962d1c5a4802f840a00ba112c1f50bc2177c20683e7080e103c1fd85db156a08945a68b5716aa089c1ec84cc83eb2d140588b5882d707d4058816a88972cdc0588b4a824f00f40e38b8515be0a74252862516e5028600381270b8e02844d78b588357128422584a3093a045426b41918356064226bc6cb0c96122436040bf85320a2420684d7017d139e19e801489cb176c47044e3852e0f3226ec50d062607ba26cc40f140d0c2628f830889af0b7414d83cf879e00f2266c1731c5513160718226806300c4335442d81c6107a201cfe900790dfe77b83e085fb193c6b0806085a7100c0f242918b1e07920acc37f0242005202ac3f107c1014e32b8158807b279426682fd098a193c148803d00a601547cf8acf091100f617e80f7007a1e4c3d186f70f361dcc26a84c50c9e03a4242802900c60794464891b05a62784216846a807b135401e89de807f03dc014403d809e03dc13b82a1075a00f401f804d0c02089c17c44d5809e01ae038806b05b512ae06b809885fb131446486c30956031c06b80f913d60794325848513b6103c260879d0c661e8c3ae89e3000e14b4174816705f912ae25584c9138d10b619a847108ea10b2266c4ab138d13262428a02898f0cfc23544c389860792255c4ab098a2792255c4ab0d8627aa255c9e5095619340f244c5926627a225fc47106fd0f9e23883e68493109412444bb867611c400a44ad868e0c6c21f426d84da3b5a247c47107c505b6157816c88670b842194133810604ca0e6c4030399120e4db8298824f049c4f8411d8a1604720abc15711dd0aee1ec82ba85531a1c154428181060a0223bc08308ed0c4e04183128483020c1204481810614aa0e9c08303a511ee04188de88970f641e044218106171204dc0830135107e0418594861b020c1864129810604a220ac0830ced1046041863887db020c2ce43d9810614f21e8c0830b0d0d261a4841e86570d24195433186920cc2196c34906590e1e1a48566802b0e1c00a437f86fe00521c0c38100290c8e19180148767104400a4383882a00521b8c37100290dce1b980148637)))) (q (q (ReplayFast.packedGroup 6 0x11407f80f1020201ac47387750d821b2c00c842b05e90116012809902220c0429980e30692003c1c883c307b2013c2c685a3077a01141eb83411c4a1b0422982ad10461c2a022c0250a6600f4014800f07220f0c2c683d9009e168c1de8103008a0f6c2eb805f01622aa40d940b1829a011a02fc309044e0ec43658aa90396017c2314045805200940078391078616341ec804f0b460ef429983010d8212243654025862e06040ca81810162051c0128045008206840ef850d07ba020c1cf8601036a1b2c09984810586196c26582bd07ea13ec18c87670fa2189c31486110596137c158803c834308540c0c07905c615f40f08180832b085448281de816302c408a80f7013102c60ca81a103be02c403c41a18b72081c171419584be01aa0c5c44d04f905de0e1803c81d704b42ec851f03b20da407583c482d3076c5fb40cd84721374066413d89320efa054c0a9078903ae008838a81b311141e24059852e0162054c01105c5027e214837906d5016e21a864308be016c1a080a506521a2c046408b8b46292a042c03d057e0d14177407f935e231404282a700fe01f45db4085983a02bc5ea406f884a358202ec50b0a0a02a2029c38b01162b82024c853013a027c4d6400f8092003c00880e300dd01260b480530022003c1a6837306e203641918ef101ae3f8c1c584ab0a6604f4089836703a2351417a82ed03ca01243248f7d0d2a0a1c5e58c7f1902177463e405381c6004400782e3044e014c0b4818a80a70174029842901090176008800f0a1e0e2c075816906c613842c181c500ba10746c08b150fb9017628781a080a70044007850f071603ac0bb84db0c2a184c02e805303a2002c0898d810fe61b0202ec6170c2618540758011001e0b8c113816906c60dcc1a683f905e6017423541778022003c287838b02ee06846d78fdd0c8105de28781d1001606846c0405d80ba03bc7ee40538a1e03ac008800f05c6089c35e86bb071605a41b8836306e60d3417a852f00a607442708085032a11ac13981b0810b143c0d081c080a7189409e816906e20d8c1b9834d001602140e2805308520ca202ec6cb055a095c02e877b02ed062e248864b01bd03ae007801101d5003e0b481f107060eec28580110382003c1ea83db031602042498f2b08e5062e1dd818b060202640b181130d52366c05280090919062e06b8f6a801f142c0b481f107060eec1b181f50b6e1a9419281c106e60d340088ef1091a3dac0c5800f001a3f741f481f7044e3f8c11d870b07e107d62bb87dc83e30eec300841c83171284740809881b305a41b88373002205e40fa839b002205a41b9837101b205e41b1834d03e22c7c57b818b15b507d66b38bdc83e309947cb41cb866624720e0c4251d0200a20d0c0210c810676008819d0715063e08a84aa82d3038c008834913220eec19b8011071604f4113818f022a070429980430342072c1e484ab01f20cc42698505036205a469882b88397045404082b50d7a3b820c7c22700220e2c0c781a1827a01aa0c7c0110716063c0218389039606840f4c0d7066106861c4850501f203ec15b418f827a00a418082a1071e2b84268818f066200240528e1f08b211947f1823e831f3bc423f834b0366063c156419d865a0cac0058f04831f143c010832e818b101c26c405385ea1afc03080530a5e0e746b5408b8116045415983a480b322e4465401181c6144c02280c301ca1ea400880591c360cbc06b8ef1027209dc0598649133101662898045018603943d4813900d6016419880d71de20ab40d9405982721ea40358513008a030c18d80c503e607a40ce81a1031e06cc06881f50792098c0f8805883eb0cfc7a4801503e30ecc05541b3846e09da062c1390f52011407280c504ee192436540c5863604e43d4806b0a26011406180e5002203e436582c504e206cc33488170d16106406241eb86b6111c1b041c9881a14ec67141a785e600f2072c02101c90696795803c82b7056c0e38191053623120ccc139061a0e2a0b6c64b0291058e26586ca829f18941bf4145893e126c34586cb02c60d240a2814e82c7126c27e8d950086142c229833103e21484273414f8d960cec35941498d96008420e414586c60cf421d411781c63de2075c60d05c502fe05f8266810f0e1c1ba80ef0a45008601083d91c6a02641e0842f04820e240c3808681a7312462285dd188d021e1ec80211c6a026402783c1072a10bc12083890932021c15d850f0c7e184c069408780420f6402783c1048238d424c8393085e026415286730cd20e2419e876480eb01dc273406f844e0b8a010c1cb0042144403a80450186021c03740c3830e11fc1984087804201d41da81cb0a22044c043406f809e020c01080750f5201ac022806f03d20f6406185331fc6104c08281a503ca0bd41768d451325030e0108075076a072c28880c280eb020c01082030396144403781e907b2013c1e1804d1c860e443c28eb901f603dc1e480f900ea184c334863e80eb106405981b30c0e0d22010c06f00420f64027847700ea0f0c0268e430c1a0e441a484990c4a0ddc35d80fb01a702cc1e44075839601d428783b50187046c043c06f03961a8c36182d51ad6051203ac08308ee359c10f81e50396187c03783eb009e14cc150830100520e3c6a2828b00d601d413b84130c92) (q (ReplayFast.packedGroup 6 0x1634052801d00b5008e011805709aa11b202bc0210d72008c006825f034203fc07b83ad00520d7a01ac001001a0722011c0350046008413d86bd000a0004006808b071e05b403c8485099211b40b081791c3a015c0a14035800a00040068011006a1af405f402380020084006802304f60cec25d84e70339008e011800d00d2019c1df83910155019e006806680d31034006802500cf010c198850b1ba204b2011c023081a013c3af8425000a003404584270d6a1af4046803d0492027c0ad4025800a000400683c509fa0efc24183f7094202bc093826900f607b40124057800200341cf840d1a3e2ffc65b812b18f5011e000800d00ee121a002c31703ca00040068057019a011c03c840103ee17840b48004808f00340238057801a0362023c57d0b92054a000c00103c9008e010827a80030004010867b04f500060f28023000201140d6800d046619c47788edf01ee0fca000c02303ca0034000804708da02ac02b8066808f071c0d1816a80030794011846d008e008c0f28001001a019c20680691ba207b402b84350d7a056a02bc00d008e37442808391077e07940458087093a044c0528009002e015c1a183bd00b6147c0e04087801a37442808391077e07a404c406981560034023800103ca03ac01080a080cf0794010817304f5011e18b802380ce07940118501008e074c017800d0199019e01181e50a02011c0e9800d015608d420680cc808f008c28081e500420034045825f077a019c03c801111f237c409e84fd07e6362402380f7126e0542033c08700ce008c0f28001001a07bc0eb80690112036c1098b7d0d6a0892043c00d00ce0efc18780230b160794298806306a610340f587730f81019e08a8000808f19e413d4023801a02a4000800d03be038c1e0400183ca008c000851f001a022c00f80eb0722076c0bd4023804610340068041846a02ac0174035801a00440f783c48003008c0008035081a00341e2831b1dbe139400682e30246054405a85b517ea177c5fb40018332010428081c503961394000821880830e2c2f681de8047003401184e5163a01040ea81dd0272141c0e281cb0431010601184e5001a03f401ac501040d008e0e7803503da008c043801f001a019c0c18047004a02040ba8041077e0e4409b40418a02168c1dc804109b60592020c5a30081019e2d18067009e01061fe846c806b073c011808702da007c280800d04be00d427e80d500860de42558330806b073c00f800d02da097c01a80db001a03dc5be4035801a02ac1c88d89178a00d2011c16d003e003409c81ef03e60044020813d09fa37c402380250a3a03040a8802304da03ec6b04087803e073c0068087077e13f41c881af03da0a340238025010204de006846d026e03ac0bc807f80fe01ea0d7c00d010e04f40e78501035e08cc0e88a57048d06be006808709fa060c0e7850104aa08dc292806b035d09560bc8247801a0e7c637876b19b9021e0b681cf0b4614041dc81e9009e091c12a808683d3010c0f44255803e0df40b240878a0200342cf8b1d010d091e0108e2a839f00840068e35078a02a423680991c56010c2828173007a0cc20cec5db039d03ae2ed80ea819b176c066418f852e067201ec18f007909062ed8246824f0a5c093423f8bb626420a7c297029d06662ed8198847b176c20e40878bb6021a050c2970141058e2ed8162805f176c017423b85e200f211bc5db124908ce2ed8386826f176c09b41ab8bb606aa114c4170079089e245803c843f0a5c2304219859e00f210bc5db08e504962ed812480a3014401e42158bb60a3a103c5db0625026e14b809a8407176c14241f9852e0a2a096c5db025907de2ed848083eb0bbc01e41f18bb6107a0f0c6e50079076e0fc803c83b3176c14041d38bb6074a0ebc29705f1004e009803c83a3176c4c541cb8bb610520c9c5db032507162ed84108387176c23d4157852e055a0e0c5db045106d62ed8f6482a7176c0a941b1852e3bda0d0c5db155106562ed899a83170a5c4b5418386da00f20c0cfd7007905f6389803c82f71b5c01e416d8a6600f20b2c40b0079053615f803c8293176c7bf41479fba00f20a2c5db1dc904ce2ed870c822b0a5c31241039c7600f2080c2b9007903e614b878e81c70a5c2d240d5868a00f2059c5db1ac5027e14b8d4480cf1a4401e405f8d1200f2026c68f0079011e10c803c804b060c01e401f822a00f200cc23300790036027805f00320114012818707660984007800b001a035402380b1009a14cc18081f302da0524264823d003e083419e82d8803f0de4338801e80bf017c012800f0032061c022833f041a061c1d98261004a003c0b6814906f202cc21484990d9d017e00c8045030e00940078eb90766098413b836701f203bc1e480211c8616342d186cb00be05143e9845f013e0832022c06d00e6013c16d4019804a003c071834907220f0c1ec8eb9009e168c2c683bd0032046c07d80f701aa03e407786cb00be363c02281650d1e106c20582270852113417881d70d8214940be82af139d017e01285a30b1a0f640c58295073a1f4a022c0d51b1e1b2c0278045068611ac214844d092e09c41e383cc808b00f41138899079a0ec40e5806716ea2d7c0bd8b688033038c1a48025001e0e441e183d9009e16342d183bd013214cc18080290222) (ReplayFast.packedGroup 6 0x50c065c09504e2066c02b80b480b700f402d8143012a0cec32580530cfa00a402b8001007a050c04a833b0c96014c33e81b50b1626940998a8f08e2114407a801480b7000401e857708061e4c3cb80ad00b602d64d28a3f0dba23c202dc03d012a016c026801f0af6295408b80570f0e09c202dc001007a162c298805a80d314c406c403d80021e4c3cb877d01520b4c04a80b5019601a46028c01052200f44d28a9503b20c44547825d067611c4031838080d3000403480ff862e05f2034c0010152032c3c987a30dee0b4c03489a51ede23c2065c0a9019627ea07dc0011ea23392065c0010126024405a87930f3a18cc169829100d2032c672800105a613140cf81e5031e03661db829881970004148800305a60b8c64384c5031e05e41288d3880d3025401d81e900d20b8c262817300d501a60f4803b016a025403484c5033e07941c240698002025414880b5019600040f4803b0c960b5c590867100d203c41c240cb800202540f4833b0522000c054864b0f261e7431982d300ae059a05ac001012a02a432587930f3a18cc3cc86190ea20b4c18789fb01b202fc060814502cd02a63618095800227e44d088ca807707a401d406b830e01dc00a406983d211440ee402f82ce1a6200ac015001e0832013c63302450006017800100d6009403480b50152001c01784c10f461bdc3cb80ad006a027417481a31eba3dbc09780270216042404a80e10f75032634a845481831a5402bc0bb0182015c0038183019209fc0e580cb039603ec3a98759015a18cc09185c10806274c36e88d481f7199c46a40cb81b61e8c3ce875d0c660bfc09182dd0b82040a064c27f00d2036c3d1875d000e199c035405780ae3bc2060c66f08a902fe14883aa8177015c22a89f51de227cc465802f08de196c129816f1391022e02181d680b70b4c3c9879d0c66019a02bc67508a901060f4804080a714240624049833e1312023c50b01890116285812b01fa083a020c1dd001e11c41c2403b88e2077201bc5c1010d00b60008025005a0b7416f82e705ca230c141864701fe187c0a68683010607841ae81770b160f4416385c101f500b600084a9098623640a98006800300040348053005a130c02b402d85ce0b94023400180d2010402d8001004a100c09e85c1018206ac3ce8633010e162c0c0861f0a5a031c0a3400180b6009434186c300023bc41ae80c1035600b42c5846f0f2e1e8c3ce81c1015a1d7431980870b8207e417f865d017e39640224001804a016c341804f0106187c354802d084a032c75c8129007610dc79182a903de003c0728471067e02941b280490002034a016c05b0d861a0c074804f004a03040ce81ab084611bc29684310f2e1e643d1879d018e02b43ae86f70c6600b42e081f905fe09fc01b8187020a01b40398276806f00940f480370812022c05c809707ca0122045c063015e389415183e1017e011c0b2808a806f00943a480bb012e01240318a64805b00dc02d8083004a021c0c984f701920c54016807b017202fc04e8044819312cc3b387690dfe1ed42cd86810ade1db408780c880a71b0c02d40018002014a024c0010091079612081e483df000419741e9800208fc0f241dd83ca000411e41d9871a07920ebc00106590756000832a81a7034c0f2416382c607920acc00102b1074e11981e48243000409041d1800219820e7c44f03c907360f28001042d0636000818c839710cc0f2412583ca000409241c9842a07920e3c4f903c907160f280010405070e0e681e4838308bc0f241b5800210b20d7c00103b207920d6c1e500020c2a0d5c0010445059e0b381e4834722a40f241a1800224d20cec0010a8d06664df81e4832b092c0f24193897a07920c7c3a303c902de05b81e483070004257417d9f2a07920bdc19303c905ae0f28001038503b607681e482d337240f241658ada07920adc59903c9054e29f81e482a33d540f2414983ca00040da413b827607920a2c1a103c9050e000819503c904f6000817c827312e40f2413783ca00040a4413395aa0792096c1e500020512095c13303c9045e0008116824f000479e41239bc2079208ec5d103c903fe76a81e481fb07940008ef881f72f8c0f240eb9d3a0792071c0011d01036e73981e481b31d3c0f240d580020f7a068c0011b5d02ce05981e4819b164c0f240c5800208b40f240c18002281205fc00111f502d600088388153000441b40a187de079204fc3ff03c9023620381e48117000447a40898bd20792043c5eb03c901ee29b81e480f314d40f240758b8e0792035c001119d01a60008a0680cf17bc0f2405b8002283202bc0011415011e00088be808b00044d840418002273201ac00103ca07c4155402f800227ba012c1e500020312011c0a5091d0086000811d031d007673b8228801b11f44b2400586020d72000c1e5001a008c000840d00810006006800108da001461880db16fa008c21a889d006a0112002c00108da003401180050152168c2c6825f00b602aa000c023003a02ac017800109aa0092000c02104f600040068057063a0c6c19d8045009e0a4c1388075008e1134712839d067e046c0688d9704c5015e010827b00ae008c000800d052609c41c481ab0131015e010827b08ce013c000806b052609c41c48e1c803b0034002808b004610d43218dd10686))) (q (q (ReplayFast.packedGroup 6 0x2dc00882e9003639643848633005e138c0408017006600d41c5814f08ca087a01ac001011a08842c581ed0a1632dc14e8cf3027e00d427083ed00aa119409640358002023401b82c680671a0c346804b008e0e2a00bc49f07320e5c08a80d5014a0e2c3608017060900be000800d013a023400d8e590e121bcc05c830f016e004417484051862310460a84c502f22f0c38787150f721bfc013811b008600ac24f8115071612ac1ac402b96d60f92013c00d00020ba404e808d188225841228e590e121bcc05c87310e0e1dcc08689c301221024608848f07ca0f8c2e08335019e087451a80ec8037000404e830f016e004400d80258002000c0468c31098a3054127802505a200cc0cb874d188a237460e401b8002003404682e9013a101418780b7009a007c00d84a507320e5c05281db009a009c04083cf058e132c0f6850f014d009e0008009011a335402e86bb01863582012c001000602341278c31182a2d4c16884c500561d340bc87ea80370004026801f011a1af400d401d8002013400f808d0806069c00dc1271881000e0068001006a0a4434a802f000600ec00d85310a02050c07e856b0afa15ec00e802503fe04ec033817f03e606e43df81e70e52244c05f402580020b4c05081cf136500760008291005e000c34a801b028615ec2be850101fa00ec00e80a1039e063200ec22b03fe07241e5401b801a000401d8695052200bc0018137006a006c01281ff03da0074133830702fe0f2c0fe86bd0402088200ec001001a00bc012829100060324187850b017e052c07f401b800200ec148802f0006032434a801b013e0b4c050833b003a26ca00dc00d00021a5402b803b052200bc0018035037e07fc10481ed03e605fc0fd81e700fa062400d870f0f9e06dc0dd811d0ae6009c3f6403b801a0004148802f00061a5402980c50af603f401d81dd07d2025c06481e906760fac01a80590082018c060826b0c3e02e43f8815080b300340008291005e000c34a8053018a07a42be83eb026e032429881730276021416e805880a70004148802f0006140428480c903d20cec060826a805f000400682c90d2a0134064864b006a0a440468057005e0b7417b81f502ee014c33881431a02330c0f480df0989014e000800d0d2a032402b808d0c9600d4148827102923404661806b098900be000800d0d2a032402b82c9011a192c01a8291005e1af4029805b04e201c4262808102f201ac69580d31a4e01fc034804901ee065c03b8c8718ba327403c8a8a80d301a40688e2480ff00040468291165e239c5168ba480d700ec0f4806a80e30034000808d0192192c01a829119ca2c8401d88e70081016e000800d00a60b2401781a70d7a032404684b1052214c433880671de21f1c3e487450eba036c17f862b000202340bc81730aa607a40ea8b2f19ca34ac6968d25039202040f2803309f62d9c64e8c4710ae321a029c001001a1a54164802f0d7a023402680c9006a12c414880530a6219c40a1850100ce3bc42be87c704521d1406d805902f205cc0f4805b010200cc0ba807e80b700040ea8cdd0622286202cc001001a0a44046802f00a614c403387c90eba0bfc25887c70e8a036c0d3862a80a71a540648057003e013413880530a1215f42bd822914aa12d2017c00d0d2a032402b804d0c9600d40fa8177005e05240a18270805f0034000808d019200d41488b2d19b23484262803b11ce01c200ec045097d0036000801d0152016400680bb1535003604a864b001a01642628293005e007402d8e5911d900be000801d0cfe12c41488095090a0234017405b8002007433f8095090a036202cc001015202543258485001a0074262899f134a0a4c07a402f8e0a1c2430c8633005e03aa006c0950d8627d400e800d036a05ac04d8002801b016c07b8001001a025403881a90f261c6c02c407183d205cc0204059803a016472c800680b7000400681c5012a192c1498485003a00a43c987970f3602b43b98071099202d433f805a80e3000404a84850c960074031807700e208c4473847509560cd4105899d1cb223aa07ac67f01b3016c3c9400d812a1b0c00089f5003a00344d280bb91e2396438d8792801b27d404a801d001a193c33f80bb01b2016c06540d9890a0252065c7930001016e000829105a612a43cc879d0c3218cc34c816720390036000809500b62404169800d0c96036417180ff0a161b0c0a48f3301ea39943cb80ad0a02032a02dc01d12c2003400e809500b603e40b881e3099e03fa02dc01d02c2322a006c001003a025442c800d01b21b0c08181ad0522016c4d2410390b2003404a864b01b21b0c648850d025903fe32586c3025903664b0801c801b000404a890105a6003407a8e650f3a18cc3d186f70f2e02b400e86c301b2040c07f89191c2a229a081c01d1312385445e40ff80020b4c0438067042206140cc40f5933a24b40ae8a3681b3000414881ad134a0574498400d801a025202dc2eb191500f600081b501fd00764fa803d012a192c02d80a9003a03640a180010f261e5c05680ca81b300f4054811700b606d402681770475007602681b500a605240bb81a70039016e04a86c300b600f408b804d0b16007c06c857b14aa1e1c00084a90e761e743198797015a032c298818e81b30004254805b0e761e5c056803d00a6) (ReplayFast.packedGroup 5 0x32000c25d000101260018258808f070c00040458002028c006404382b60002020cf5d001900fe3c580008077199c00640398752000201bc4a9000100d617b800c8067000c522403180062b22017c003142d00a6170800c804f0ba4006402385fe003200bc0031205002601e8009000a11c422a80410c9600fc473401180062892004c003000a0dc41a7801100121154338865b06de13140e68155002e02bc5c18b7b10ca2d6a00bc00508aa0dbc33d8671009e0de41ce8471069e0dc41aa83eb0012131400b8b9f02c60b743368531005204141af80dd0046019c2c58da303bd008e00080030f7a1f1c0568745025e1e4c48540178006196c5748c2f18723cdc0778865181d0046004800506aa0dc423884550ce21314001865b17de2b945fc8f3701de21945e0400982e61152002c00508e2061c004838101ee0014238818700120e04039806d023100260088005030e11c40ac80050a0a07440718009001610240114011800a061c00b80d70642009c00884ab081205b4089820f091e06c41c580a5008a0fb4768806e800b00040178083011a005c46a803101ca3ae446983111c62215466e80c70c3e07cc0024031800200bc00b88d50952036c3ce86330f361dcc23a8083011a00d475c88d3062238c41138c83180206540638031114a102404c80bd08d200cc0898343148100d60178037006a051a01bc0d7011500d6000800d0006005c01788d50952036c3cd877308ea0c3c0ca88a502421e743198409006611642338fe31c3a00b44634033800202341f083e30b8206c42218086805f005c01540278002023418b80268057000c46d4027836a06bc6724017800e00040068003011a0ba42028017004e00ac0178033098a0c5c040817918f6346c110824d026100ce0008003011a07fc66e8c6f047200e2017c00d00020ba40468033005e06d40668ce4806702040f28049051100be000808d17e20004006808d19ba0c0c015809d05d2023c04880fb02be329c09a802f0e123d74097810901c21b6c39581bd0ad615cc0928ce701aa0692017c001011a03ec0af8ca719ba0ea437986330172018c134853102f602241028c8c80570034000809d05d202340868e5913861c2404986f30c6602e4031802b04d2138c66e80fb0a6205ec0af83a9011232341028ca68057000404680810512346c29883a900cd009e0068001002e02341748405013a12dc1278c3118862bb462084c5062e05e40128c1502621c3c38a87b90dfe006c0868e59004e270c382811b074e0e84015876d022a0a7c61140258002023461881e50092120a00dc001011a30c418b8024802f0004006809d061e)) (q (ReplayFast.packedGroup 4 0xdc06d879d0c66019436181a702020f3c20180130032170402180870a62162c0c083af016600141eb83d303d2086c0084007827a0022000c0070012000406b80c7006e036c3d1875d0052008c46986830d8614b446c861f0882011a000c009009e00dc06d87a30dee1e6c3b980650016018c00080b90132044c088814103d2001400786c3105d003e01b806500f604e401c81ea801700f4007804f001600dc06d879d0c6628040828e2508b612140c381e9004200140558015002e258400d8061016209da00dc4c503a609a200bc1e90321005600482dd02ae1a0c36085c102d1003e01b80db0f461d7413f80230052001a005c03d08ba03a407380f301e203bc0c58161009e06cc00580a5094e0644262800f01610036003801701961e5c05680151cb2003200ac009023e1b0c01e8009000a003c75c80cb0f461d7401d827f004e1e7431986f70f2e02b403281e9030e11c4001809d0346010472c8f6f025e018c08380dd002a026429880c7031e162c01c81811bc6140c31f80511491005e00486c3034100460a08014801b02740ee80ab0012006c07280248013001c004844903d2001405580491862093c57784c508aa0a4c61d803518821af419c8075002e00c423a81c7007e007401940098012001c008802b008a00ba001c003005a) (ReplayFast.packedGroup 0 0x688d5001200043618003118d00060008009007a001c00f805f0486))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25441 : (runProg 6 (evenMask 217) (s25441,get4 s25441 0) p25441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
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
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h64 h70 h76 h78 h80 h87 h90 h110 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s25441 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4212 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1159,(R (R Z5623 u26 26) u90 90),Z1159,Z1159⟩,⟨(R u8 Z2062 8),(R Z7016 u70 70),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R u128 Z2880 128)⟩,⟨⟨(R u1 Z213 1),(R (R Z4572 u96 96) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1418,(R Z5761 u96 96),Z1418,Z1418⟩,⟨(R u107 Z2276 107),Z7465,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u45 Z3125 45)⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R Z5295 u79 79),(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z6410,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2549 113),Z7755,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3418⟩,⟨⟨Z997,(R (R (R (R Z5516 u26 26) u87 87) u90 90) u112 112),Z997,Z997⟩,⟨Z1885,(R Z6825 u24 24),Z1885,Z1885⟩,(R u113 Z2719 113),Z3684⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4406 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z5643 u26 26) u90 90) u112 112),(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96)⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z7095 u24 24),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,Z2952⟩,⟨⟨(R u8 Z310 8),(R Z4700 u112 112),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1477,Z5790,Z1477,Z1477⟩,⟨(R u109 Z2326 109),(R Z7569 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z5345 u26 26) u90 90),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1771,(R Z6478 u24 24),Z1771,Z1771⟩,⟨(R u113 Z2603 113),Z7804,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3505⟩,⟨⟨Z1028,(R (R Z5547 u87 87) u96 96),Z1028,Z1028⟩,⟨Z1950,Z6866,Z1950,Z1950⟩,Z2768,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4449 u26 26) u90 90) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1305 u90 90),(R Z5682 u112 112),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2204 u110 110),Z7146,(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R Z2997 u90 90)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5230 u79 79) u87 87) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1517,Z5839,Z1517,Z1517⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7647 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z883,(R Z5419 u87 87),Z883,Z883⟩,⟨(R u107 Z1827 107),(R Z6726 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2651,Z3582⟩,⟨⟨Z1076,(R (R Z5578 u87 87) u112 112),Z1076,Z1076⟩,⟨(R (R Z1993 u70 70) u110 110),(R (R Z6905 u24 24) u70 70),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,Z2787,Z3828⟩⟩,⟨⟨⟨Z139,Z4492,Z139,Z139⟩,⟨Z1392,Z5723,Z1392,Z1392⟩,⟨(R u107 Z2233 107),Z7402,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u43 Z530 43),(R (R Z5258 u79 79) u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1574,Z6007,Z1574,Z1574⟩,⟨(R u113 Z2515 113),(R Z7671 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3333⟩,⟨⟨Z958,Z5446,Z958,Z958⟩,⟨Z1863,Z6783,Z1863,Z1863⟩,Z2676,Z3632⟩,⟨⟨Z1112,(R (R Z5601 u26 26) u90 90),Z1112,Z1112⟩,⟨(R Z2043 u111 111),(R Z6966 u70 70),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2846,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4236 u79 79) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1163,(R (R Z5628 u26 26) u90 90),Z1163,Z1163⟩,⟨Z2066,(R Z7027 u70 70),Z2066,Z2066⟩,(R u128 Z2884 128)⟩,⟨⟨(R u65 Z237 65),(R Z4584 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1434 u12 12) u26 26),(R Z5766 u96 96),(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨(R u45 Z2300 45),(R Z7502 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u45 Z631 45),(R (R Z5304 u79 79) u112 112),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6426,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2553 113),Z7777,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3464⟩,⟨⟨Z1004,(R (R Z5522 u87 87) u96 96),Z1004,Z1004⟩,⟨Z1889,Z6842,Z1889,Z1889⟩,Z2731,Z3713⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4424 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1253 u72 72) u96 96),(R (R Z5648 u26 26) u90 90),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7108 u24 24),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2972 u26 26)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5201 u79 79),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1497,Z5800,Z1497,Z1497⟩,⟨(R u45 Z2331 45),(R Z7573 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 Z3195 128)⟩,⟨⟨(R Z746 u16 16),(R (R Z5350 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1777,Z6586,Z1777,Z1777⟩,⟨(R u113 Z2614 113),Z7834,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3521⟩,⟨⟨Z1032,(R (R Z5554 u87 87) u112 112),Z1032,Z1032⟩,⟨Z1962,Z6872,Z1962,Z1962⟩,Z2774,Z3793⟩⟩,⟨⟨⟨Z88,(R (R Z4453 u26 26) u90 90),Z88,Z88⟩,⟨Z1362,Z5695,Z1362,Z1362⟩,⟨(R u43 Z2213 43),Z7160,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z5236 u26 26) u79 79) u90 90),(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1523,(R Z5845 u112 112),Z1523,Z1523⟩,⟨(R u49 Z2495 49),(R Z7653 u24 24),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u128 Z3301 128)⟩,⟨⟨(R Z907 u26 26),(R Z5424 u87 87),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1837,Z6734,Z1837,Z1837⟩,Z2662,Z3591⟩,⟨⟨(R Z1089 u87 87),(R (R (R Z5588 u26 26) u90 90) u96 96),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2006,(R Z6937 u70 70),Z2006,Z2006⟩,(R Z2808 u63 63),Z3832⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4516 u96 96),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1397,Z5735,Z1397,Z1397⟩,⟨(R u107 Z2240 107),Z7419,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 Z3079 128)⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R Z5269 u79 79) u96 96),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1580,(R Z6122 u24 24),Z1580,Z1580⟩,⟨(R u113 Z2519 113),(R Z7678 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3372⟩,⟨⟨Z970,Z5481,Z970,Z970⟩,⟨Z1869,(R Z6794 u24 24),Z1869,Z1869⟩,Z2680,Z3639⟩,⟨⟨Z1122,(R (R Z5605 u26 26) u90 90),Z1122,Z1122⟩,⟨(R Z2048 u111 111),(R (R Z6972 u24 24) u70 70),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R Z2863 u24 24),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4337,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1167,(R (R (R Z5633 u26 26) u90 90) u112 112),Z1167,Z1167⟩,⟨Z2076,Z7047,Z2076,Z2076⟩,(R u49 Z2902 49)⟩,⟨⟨(R u8 Z260 8),(R Z4632 u112 112),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u76 Z1449 76),(R Z5775 u96 96),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2309 45),(R Z7508 u24 24),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5317 u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1742,Z6442,Z1742,Z1742⟩,⟨(R u113 Z2557 113),Z7784,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3489⟩,⟨⟨Z1017,(R (R Z5532 u87 87) u96 96),Z1017,Z1017⟩,⟨(R u109 Z1918 109),Z6851,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2749,Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4428 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1279 u26 26),Z5661,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2176,(R Z7112 u24 24),Z2176,Z2176⟩,Z2983⟩,⟨⟨(R u8 Z357 8),(R Z5214 u79 79),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1504,(R Z5809 u112 112),Z1504,Z1504⟩,⟨(R u45 Z2337 45),Z7584,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5380 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1781,(R Z6713 u70 70),Z1781,Z1781⟩,Z2628,Z3540⟩,⟨⟨Z1039,(R Z5563 u87 87),Z1039,Z1039⟩,⟨Z1967,(R (R Z6889 u24 24) u70 70),Z1967,Z1967⟩,Z2778,Z3811⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4462 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1371,(R (R Z5712 u96 96) u112 112),Z1371,Z1371⟩,⟨(R u43 Z2223 43),(R Z7190 u24 24),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R (R (R Z5240 u26 26) u79 79) u90 90),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5855 u112 112),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u113 Z2507 113),(R Z7657 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3320⟩,⟨⟨(R Z930 u90 90),(R (R Z5432 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1851,Z6740,Z1851,Z1851⟩,Z2668,Z3613⟩,⟨⟨(R Z1094 u87 87),(R (R Z5592 u26 26) u90 90),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2021,(R Z6943 u70 70),Z2021,Z2021⟩,Z2819,Z3847⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4532,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1401,Z5741,Z1401,Z1401⟩,⟨(R u43 Z2244 43),(R Z7429 u24 24),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5275 u79 79) u96 96),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1589,Z6182,Z1589,Z1589⟩,⟨(R u49 Z2524 49),Z7701,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3394⟩,⟨⟨(R Z984 u87 87),Z5495,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1875,Z6811,Z1875,Z1875⟩,(R u49 Z2688 49),Z3653⟩,⟨⟨Z1132,(R (R (R Z5610 u26 26) u90 90) u96 96),Z1132,Z1132⟩,⟨(R u8 Z2053 8),(R (R Z6976 u24 24) u70 70),(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2867,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4371 u26 26) u87 87) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1171 u24 24),(R (R (R Z5638 u26 26) u90 90) u112 112),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z2096 u112 112),Z7079,(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u8 Z302 8),Z4678,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1467,(R (R Z5780 u96 96) u112 112),Z1467,Z1467⟩,⟨(R u109 Z2322 109),Z7535,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u109 Z664 109),(R (R Z5340 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1756,(R Z6462 u24 24),Z1756,Z1756⟩,⟨(R u49 Z2579 49),Z7792,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3496⟩,⟨⟨Z1022,(R (R Z5543 u87 87) u96 96),Z1022,Z1022⟩,⟨(R u109 Z1931 109),Z6858,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2757,Z3759⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4439 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1299,(R (R Z5667 u96 96) u112 112),Z1299,Z1299⟩,⟨Z2197,(R Z7116 u24 24),Z2197,Z2197⟩,Z2993⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R (R Z5223 u79 79) u87 87),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1513,Z5826,Z1513,Z1513⟩,⟨(R Z2456 u64 64),Z7608,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5403 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1807,(R (R Z6719 u24 24) u70 70),Z1807,Z1807⟩,Z2646,Z3555⟩,⟨⟨Z1064,(R (R Z5572 u87 87) u112 112),Z1064,Z1064⟩,⟨Z1975,(R Z6896 u70 70),Z1975,Z1975⟩,Z2782,Z3818⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4475 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1388,Z5718,Z1388,Z1388⟩,⟨(R u107 Z2228 107),(R Z7229 u24 24),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u76 Z500 76),(R (R (R Z5244 u26 26) u79 79) u90 90),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u78 Z1565 78),Z5978,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u113 Z2511 113),(R Z7663 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3324⟩,⟨⟨(R Z934 u90 90),(R (R (R Z5438 u26 26) u90 90) u112 112),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1859,Z6745,Z1859,Z1859⟩,Z2672,Z3617⟩,⟨⟨Z1102,(R (R Z5596 u26 26) u90 90),Z1102,Z1102⟩,⟨Z2029,(R Z6956 u70 70),Z2029,Z2029⟩,(R Z2836 u87 87),Z3860⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4548,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1410,(R (R Z5756 u96 96) u112 112),Z1410,Z1410⟩,⟨(R u43 Z2250 43),Z7457,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u128 Z3095 128)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z5288 u79 79),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R (R Z1647 u24 24) u64 64),Z6350,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u49 Z2529 49),Z7735,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3412⟩,⟨⟨Z989,(R (R (R Z5512 u26 26) u87 87) u90 90),Z989,Z989⟩,⟨Z1879,(R Z6821 u24 24),Z1879,Z1879⟩,(R u113 Z2712 113),Z3672⟩,⟨⟨Z1143,(R (R (R Z5614 u26 26) u90 90) u96 96),Z1143,Z1143⟩,⟨(R u8 Z2058 8),(R (R Z6980 u24 24) u70 70),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R u128 Z2874 128),(R (R (R Z4202 u26 26) u79 79) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4216 u79 79) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1160,(R (R Z5625 u26 26) u90 90),Z1160,Z1160⟩,⟨Z2063,(R Z7022 u70 70),Z2063,Z2063⟩,(R u128 Z2881 128)⟩,⟨⟨(R u65 Z231 65),(R Z4576 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1420,(R (R Z5763 u96 96) u112 112),Z1420,Z1420⟩,⟨(R u107 (R u76 Z2277 76) 107),Z7468,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R Z5296 u79 79),(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6414,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),Z7770,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3460⟩,⟨⟨Z998,(R (R (R Z5517 u26 26) u87 87) u90 90),Z998,Z998⟩,⟨Z1886,(R Z6827 u24 24),Z1886,Z1886⟩,(R u113 Z2720 113),Z3686⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4421 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1249 u87 87) u96 96),(R (R (R Z5644 u26 26) u90 90) u112 112),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7101,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2958⟩,⟨⟨Z320,(R Z4704 u112 112),Z320,Z320⟩,⟨Z1490,(R Z5791 u112 112),Z1490,Z1490⟩,⟨(R u109 Z2327 109),(R Z7570 u24 24),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u128 Z3185 128)⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R (R Z5347 u26 26) u90 90) u112 112),(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1772,(R Z6482 u24 24),Z1772,Z1772⟩,⟨(R u113 Z2604 113),Z7806,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3506⟩,⟨⟨Z1029,(R (R Z5548 u87 87) u96 96),Z1029,Z1029⟩,⟨Z1955,Z6869,Z1955,Z1955⟩,Z2769,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4450 u26 26) u90 90) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1306,Z5690,Z1306,Z1306⟩,⟨(R Z2206 u110 110),Z7152,(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R Z2998 u90 90)⟩,⟨⟨(R u65 Z446 65),(R (R Z5232 u79 79) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1518,Z5840,Z1518,Z1518⟩,⟨(R u49 Z2490 49),(R Z7648 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨(R Z904 u26 26),(R Z5420 u87 87),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u107 Z1828 107),(R Z6727 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2652,Z3583⟩,⟨⟨Z1077,(R Z5582 u87 87),Z1077,Z1077⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z6910 u70 70),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,Z2791,Z3829⟩⟩,⟨⟨⟨Z141,Z4497,Z141,Z141⟩,⟨Z1393,(R Z5727 u112 112),Z1393,Z1393⟩,⟨(R u107 Z2234 107),Z7405,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u43 Z531 43),(R (R Z5263 u79 79) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1575,(R Z6050 u70 70),Z1575,Z1575⟩,⟨(R u113 Z2516 113),(R Z7673 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3337⟩,⟨⟨Z959,Z5451,Z959,Z959⟩,⟨Z1864,Z6784,Z1864,Z1864⟩,Z2677,Z3633⟩,⟨⟨Z1113,(R (R Z5602 u26 26) u90 90),Z1113,Z1113⟩,⟨(R Z2044 u111 111),(R Z6967 u70 70),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2852,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4240 u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1164,(R (R Z5629 u26 26) u90 90),Z1164,Z1164⟩,⟨(R u8 Z2067 8),(R Z7028 u70 70),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2885⟩,⟨⟨(R u65 Z239 65),(R Z4604 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1437 u12 12) u26 26),(R Z5770 u96 96),(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨(R u45 Z2301 45),(R Z7504 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R u45 Z633 45),(R (R Z5305 u79 79) u112 112),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6430,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2554 113),Z7778,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3465⟩,⟨⟨Z1005,(R Z5526 u87 87),Z1005,Z1005⟩,⟨Z1890,Z6843,Z1890,Z1890⟩,Z2734,Z3715⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4425 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1275 u26 26),(R (R Z5650 u26 26) u90 90),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7109 u24 24),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2973⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R (R Z5208 u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1500,(R Z5802 u112 112),Z1500,Z1500⟩,⟨(R u45 Z2332 45),(R Z7574 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 Z3197 128)⟩,⟨⟨(R Z747 u16 16),(R Z5368 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1778,Z6606,Z1778,Z1778⟩,⟨(R u113 Z2616 113),Z7837,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3524⟩,⟨⟨Z1033,(R Z5557 u87 87),Z1033,Z1033⟩,⟨Z1964,(R Z6886 u70 70),Z1964,Z1964⟩,Z2775,Z3794⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4455 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1365,Z5703,Z1365,Z1365⟩,⟨(R u43 Z2214 43),Z7163,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R (R (R Z5237 u26 26) u79 79) u90 90) u96 96),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1528,Z5847,Z1528,Z1528⟩,⟨(R u49 Z2496 49),(R Z7654 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u128 (R (R Z3316 u96 96) u112 112) 128)⟩,⟨⟨(R Z908 u26 26),(R Z5425 u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1840,Z6735,Z1840,Z1840⟩,Z2663,Z3598⟩,⟨⟨(R Z1090 u87 87),(R (R Z5589 u26 26) u90 90),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2017,(R Z6939 u70 70),Z2017,Z2017⟩,(R Z2813 u63 63),Z3842⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4520,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1398,(R Z5738 u112 112),Z1398,Z1398⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7424 u24 24),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3080⟩,⟨⟨(R u107 Z554 107),(R (R Z5271 u79 79) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1583,Z6138,Z1583,Z1583⟩,⟨(R u113 Z2521 113),(R Z7679 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3375⟩,⟨⟨Z971,Z5482,Z971,Z971⟩,⟨Z1870,Z6797,Z1870,Z1870⟩,Z2681,Z3641⟩,⟨⟨Z1123,(R (R Z5606 u26 26) u90 90),Z1123,Z1123⟩,⟨Z2049,(R (R Z6973 u24 24) u70 70),Z2049,Z2049⟩,(R (R Z2864 u24 24) u64 64),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4338,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1168,(R (R Z5634 u26 26) u90 90),Z1168,Z1168⟩,⟨Z2078,(R Z7070 u24 24),Z2078,Z2078⟩,(R u113 Z2921 113)⟩,⟨⟨(R u8 Z263 8),Z4640,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u76 Z1459 76),(R Z5776 u96 96),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u45 Z2310 45),Z7522,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5319,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1749,(R Z6450 u24 24),Z1749,Z1749⟩,⟨(R u113 Z2558 113),Z7787,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3491⟩,⟨⟨Z1019,(R Z5536 u87 87),Z1019,Z1019⟩,⟨(R u109 Z1924 109),Z6852,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2750,Z3735⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4430 u26 26) u90 90) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1292,(R Z5664 u96 96),Z1292,Z1292⟩,⟨Z2177,(R Z7113 u24 24),Z2177,Z2177⟩,Z2984⟩,⟨⟨(R u8 Z360 8),(R Z5218 u79 79),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1506,Z5814,Z1506,Z1506⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7599,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u128 (R u127 Z3238 127) 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5385 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1782,(R Z6716 u70 70),Z1782,Z1782⟩,Z2633,Z3542⟩,⟨⟨Z1040,(R (R Z5567 u87 87) u112 112),Z1040,Z1040⟩,⟨Z1969,(R Z6892 u70 70),Z1969,Z1969⟩,Z2779,Z3813⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4464 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1383,(R Z5713 u96 96),Z1383,Z1383⟩,⟨(R u43 Z2224 43),Z7195,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u78 Z492 78),(R (R (R Z5241 u26 26) u79 79) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5858,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u113 Z2508 113),(R Z7658 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3321⟩,⟨⟨(R Z931 u90 90),(R (R (R Z5433 u26 26) u90 90) u96 96),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1853,Z6742,Z1853,Z1853⟩,Z2669,Z3614⟩,⟨⟨Z1095,(R (R (R Z5593 u26 26) u90 90) u112 112),Z1095,Z1095⟩,⟨Z2025,(R (R Z6947 u24 24) u70 70),Z2025,Z2025⟩,(R u127 Z2821 127),Z3854⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4536 u112 112),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1403,(R Z5743 u112 112),Z1403,Z1403⟩,⟨(R u43 Z2245 43),(R Z7430 u24 24),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u128 Z3090 128)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z5277 u79 79),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u127 Z1611 127),(R Z6186 u24 24),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2525 49),Z7706,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3395⟩,⟨⟨(R Z985 u87 87),(R (R (R Z5509 u26 26) u87 87) u90 90),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1876,Z6812,Z1876,Z1876⟩,(R u49 Z2694 49),Z3654⟩,⟨⟨Z1134,(R (R (R Z5611 u26 26) u90 90) u96 96),Z1134,Z1134⟩,⟨Z2054,(R (R Z6977 u24 24) u70 70),Z2054,Z2054⟩,(R u128 Z2868 128),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4372 u26 26) u87 87) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1172 u24 24),(R (R Z5639 u26 26) u90 90),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2098 u72 72),(R Z7083 u24 24),(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u8 Z305 8),Z4684,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1468,(R (R Z5781 u96 96) u112 112),Z1468,Z1468⟩,⟨(R u109 Z2323 109),Z7552,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z5341 u26 26) u90 90),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1768,(R Z6466 u24 24),Z1768,Z1768⟩,⟨(R u49 Z2588 49),Z7797,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3498⟩,⟨⟨Z1025,(R (R Z5544 u87 87) u96 96),Z1025,Z1025⟩,⟨(R u109 Z1936 109),Z6859,(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2759,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4440 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1301 u90 90),(R Z5668 u96 96),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2201,Z7131,Z2201,Z2201⟩,(R Z2994 u90 90)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R (R Z5224 u79 79) u87 87),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1514,(R Z5828 u112 112),Z1514,Z1514⟩,⟨(R Z2457 u16 16),Z7612,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5405,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1815 107),(R Z6722 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2647,Z3557⟩,⟨⟨Z1065,(R Z5573 u87 87),Z1065,Z1065⟩,⟨Z1981,(R Z6897 u70 70),Z1981,Z1981⟩,Z2783,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4476 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1389,(R Z5720 u112 112),Z1389,Z1389⟩,⟨(R u107 Z2229 107),Z7261,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3052⟩,⟨⟨(R u78 Z503 78),(R (R (R Z5245 u26 26) u79 79) u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1567 u90 90) u96 96),(R Z5982 u24 24),(R (R Z1567 u90 90) u96 96),(R (R Z1567 u90 90) u96 96)⟩,⟨(R u113 Z2512 113),(R Z7664 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3325⟩,⟨⟨Z936,(R (R Z5439 u26 26) u90 90),Z936,Z936⟩,⟨Z1860,(R Z6752 u24 24),Z1860,Z1860⟩,Z2673,Z3618⟩,⟨⟨Z1103,(R (R (R Z5598 u26 26) u90 90) u96 96),Z1103,Z1103⟩,⟨Z2032,(R (R Z6959 u24 24) u70 70),Z2032,Z2032⟩,Z2840,Z3861⟩⟩,⟨⟨⟨Z194,(R Z4556 u96 96),Z194,Z194⟩,⟨Z1411,(R Z5757 u96 96),Z1411,Z1411⟩,⟨(R u107 Z2270 107),Z7462,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u128 Z3096 128)⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R Z5289 u79 79),(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6354 u24 24),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),Z7737,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3413⟩,⟨⟨Z991,(R (R (R Z5513 u26 26) u87 87) u90 90),Z991,Z991⟩,⟨Z1880,(R Z6822 u24 24),Z1880,Z1880⟩,(R u113 Z2713 113),Z3679⟩,⟨⟨(R Z1145 u70 70),(R (R (R Z5615 u26 26) u90 90) u96 96),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u8 Z2059 8),(R Z7003 u70 70),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R u128 Z2875 128),(R (R (R Z4204 u26 26) u79 79) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4220 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1161,(R (R Z5626 u26 26) u90 90),Z1161,Z1161⟩,⟨(R u8 Z2064 8),(R Z7023 u70 70),(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2882⟩,⟨⟨(R u65 Z232 65),(R Z4578 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1422,(R Z5764 u96 96),Z1422,Z1422⟩,⟨(R u107 (R u76 Z2278 76) 107),Z7474,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u76 Z615 76),(R (R Z5298 u79 79) u112 112),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6418,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2551 113),Z7772,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3462⟩,⟨⟨Z999,(R (R (R Z5518 u26 26) u87 87) u90 90),Z999,Z999⟩,⟨Z1887,Z6833,Z1887,Z1887⟩,(R u113 Z2725 113),Z3688⟩⟩,⟨⟨⟨Z35,(R (R Z4422 u26 26) u90 90),Z35,Z35⟩,⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z5645 u26 26) u90 90) u112 112),(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7102,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2963⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z5195 u26 26) u79 79) u90 90),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1493,Z5792,Z1493,Z1493⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z7571 u24 24),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,(R u128 Z3186 128)⟩,⟨⟨Z735,(R (R Z5348 u26 26) u90 90),Z735,Z735⟩,⟨Z1774,Z6538,Z1774,Z1774⟩,⟨(R u113 Z2605 113),Z7819,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3517⟩,⟨⟨Z1030,(R (R Z5549 u87 87) u96 96),Z1030,Z1030⟩,⟨Z1956,Z6870,Z1956,Z1956⟩,Z2770,Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4451 u26 26) u90 90) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1360,Z5691,Z1360,Z1360⟩,⟨(R u43 Z2210 43),Z7158,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2999⟩,⟨⟨(R u65 Z449 65),(R (R Z5233 u79 79) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1519,Z5841,Z1519,Z1519⟩,⟨(R u49 Z2491 49),(R Z7650 u24 24),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R Z905 u26 26),(R Z5422 u87 87),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u107 Z1830 107),(R Z6728 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2659,Z3585⟩,⟨⟨Z1078,(R Z5584 u87 87),Z1078,Z1078⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z6933 u70 70),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,Z2794,Z3830⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4498,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1394,Z5732,Z1394,Z1394⟩,⟨(R u107 Z2238 107),(R Z7411 u24 24),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z5265 u79 79),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1577,(R (R Z6054 u24 24) u70 70),Z1577,Z1577⟩,⟨(R u113 Z2517 113),(R Z7674 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3351⟩,⟨⟨Z960,(R Z5454 u96 96),Z960,Z960⟩,⟨Z1866,Z6787,Z1866,Z1866⟩,Z2678,Z3635⟩,⟨⟨Z1114,(R (R (R Z5603 u26 26) u90 90) u112 112),Z1114,Z1114⟩,⟨(R Z2046 u111 111),(R Z6968 u70 70),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R Z2861 u64 64),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4244 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1165,(R (R Z5630 u26 26) u90 90),Z1165,Z1165⟩,⟨(R u8 Z2068 8),(R Z7031 u70 70),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R u128 Z2886 128)⟩,⟨⟨(R Z244 u70 70),Z4612,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R Z1439 u12 12) u26 26),(R Z5771 u96 96),(R (R Z1439 u12 12) u26 26),(R (R Z1439 u12 12) u26 26)⟩,⟨(R u45 Z2306 45),(R Z7506 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R u45 Z634 45),(R Z5308 u79 79),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6434,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2555 113),Z7782,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3467⟩,⟨⟨Z1009,(R Z5528 u87 87),Z1009,Z1009⟩,⟨(R u45 Z1892 45),Z6849,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2736,Z3716⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4426 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1276 u26 26),(R Z5653 u96 96),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2155,(R Z7110 u24 24),Z2155,Z2155⟩,Z2975⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z5209 u26 26) u79 79) u90 90),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1501,Z5805,Z1501,Z1501⟩,⟨(R u45 Z2334 45),(R Z7575 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3199 128)⟩,⟨⟨(R Z748 u16 16),(R Z5376 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1779,Z6614,Z1779,Z1779⟩,⟨(R u113 Z2617 113),Z7838,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3525⟩,⟨⟨Z1034,(R Z5559 u87 87),Z1034,Z1034⟩,⟨Z1965,(R Z6887 u70 70),Z1965,Z1965⟩,Z2776,Z3800⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4458 u26 26) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1368,(R Z5708 u96 96),Z1368,Z1368⟩,⟨(R u43 Z2218 43),Z7164,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (R Z5238 u26 26) u79 79) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1534,Z5848,Z1534,Z1534⟩,⟨(R u49 Z2505 49),(R Z7655 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3317⟩,⟨⟨Z921,(R Z5427 u87 87),Z921,Z921⟩,⟨Z1849,(R Z6736 u24 24),Z1849,Z1849⟩,Z2664,Z3601⟩,⟨⟨(R Z1091 u87 87),(R (R Z5590 u26 26) u90 90),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2018,(R Z6940 u70 70),Z2018,Z2018⟩,(R u127 Z2815 127),Z3843⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4524,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1399,Z5739,Z1399,Z1399⟩,⟨Z2242,(R Z7425 u24 24),Z2242,Z2242⟩,(R u128 Z3083 128)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5272 u79 79) u96 96) u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1584,Z6145,Z1584,Z1584⟩,⟨Z2522,(R Z7682 u24 24),Z2522,Z2522⟩,Z3378⟩,⟨⟨Z982,Z5484,Z982,Z982⟩,⟨Z1873,Z6800,Z1873,Z1873⟩,(R u49 Z2682 49),Z3644⟩,⟨⟨Z1125,(R (R (R Z5608 u26 26) u90 90) u96 96),Z1125,Z1125⟩,⟨Z2051,(R (R Z6974 u24 24) u70 70),Z2051,Z2051⟩,(R (R Z2865 u24 24) u64 64),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4369 u26 26) u87 87) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1169 u24 24),(R (R Z5635 u26 26) u90 90),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2081,Z7076,Z2081,Z2081⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z272 u14 14),Z4644,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R Z1461 u90 90) u96 96),(R Z5777 u96 96),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u45 Z2311 45),Z7533,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3158⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R Z5327 u26 26) u87 87) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1754,(R Z6454 u24 24),Z1754,Z1754⟩,⟨(R u49 Z2576 49),Z7788,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3493⟩,⟨⟨Z1020,(R (R Z5537 u87 87) u112 112),Z1020,Z1020⟩,⟨(R u109 Z1925 109),Z6856,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2754,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4432 u26 26) u90 90) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1293,(R Z5665 u96 96),Z1293,Z1293⟩,⟨Z2178,(R Z7114 u24 24),Z2178,Z2178⟩,Z2986⟩,⟨⟨(R u8 Z366 8),(R Z5219 u79 79),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1507,(R Z5818 u112 112),Z1507,Z1507⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7601,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5398 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1784,(R Z6717 u70 70),Z1784,Z1784⟩,Z2640,Z3543⟩,⟨⟨Z1042,(R Z5569 u87 87),Z1042,Z1042⟩,⟨Z1970,(R Z6893 u70 70),Z1970,Z1970⟩,Z2780,Z3816⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4473 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1385,(R Z5714 u96 96),Z1385,Z1385⟩,⟨(R u43 Z2225 43),(R Z7203 u24 24),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R (R (R (R Z5242 u26 26) u79 79) u90 90) u112 112),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u78 Z1553 78),Z5860,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2509 113),(R Z7661 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3322⟩,⟨⟨Z932,(R (R Z5435 u26 26) u90 90),Z932,Z932⟩,⟨Z1856,Z6743,Z1856,Z1856⟩,Z2670,Z3615⟩,⟨⟨Z1100,(R (R Z5594 u26 26) u90 90),Z1100,Z1100⟩,⟨Z2026,(R Z6953 u70 70),Z2026,Z2026⟩,(R u127 Z2827 127),Z3858⟩⟩,⟨⟨⟨Z183,Z4544,Z183,Z183⟩,⟨Z1404,(R Z5744 u112 112),Z1404,Z1404⟩,⟨(R u43 Z2247 43),Z7444,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u128 Z3091 128)⟩,⟨⟨(R u76 Z599 76),(R Z5285 u79 79),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u96 96),Z6298,(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R (R Z1619 u79 79) u87 87) u96 96)⟩,⟨(R u49 Z2526 49),Z7708,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3397⟩,⟨⟨Z986,(R (R (R Z5510 u26 26) u87 87) u90 90),Z986,Z986⟩,⟨Z1877,(R Z6819 u24 24),Z1877,Z1877⟩,(R u49 Z2700 49),Z3656⟩,⟨⟨Z1136,(R (R (R (R Z5612 u26 26) u90 90) u96 96) u112 112),Z1136,Z1136⟩,⟨(R u8 Z2056 8),(R (R Z6978 u24 24) u70 70),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2870,(R Z4194 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4379 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1173 u24 24),(R (R Z5640 u26 26) u90 90),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R Z2099 u72 72) u112 112),Z7089,(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,Z2942⟩,⟨⟨(R u8 Z308 8),Z4686,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1471,(R Z5784 u96 96),Z1471,Z1471⟩,⟨(R u109 Z2324 109),Z7553,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R (R Z5342 u26 26) u90 90) u96 96),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1769,(R Z6470 u24 24),Z1769,Z1769⟩,⟨(R u49 Z2591 49),Z7798,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3500⟩,⟨⟨Z1026,(R (R Z5545 u87 87) u96 96),Z1026,Z1026⟩,⟨Z1939,Z6860,Z1939,Z1939⟩,Z2763,Z3761⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4444 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1302 u90 90),(R Z5669 u96 96),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z2202 u110 110),Z7139,(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R Z2995 u90 90)⟩,⟨⟨Z406,(R (R (R Z5225 u79 79) u87 87) u96 96),Z406,Z406⟩,⟨Z1515,(R Z5829 u112 112),Z1515,Z1515⟩,⟨(R (R Z2458 u16 16) u64 64),Z7618,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5408 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1818 107),(R Z6723 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2648,Z3572⟩,⟨⟨Z1067,(R Z5575 u87 87),Z1067,Z1067⟩,⟨(R Z1990 u110 110),(R Z6898 u70 70),(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z2784,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4480,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1390,Z5721,Z1390,Z1390⟩,⟨(R u107 Z2230 107),Z7279,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3067⟩,⟨⟨Z512,(R Z5247 u79 79),Z512,Z512⟩,⟨Z1572,Z6005,Z1572,Z1572⟩,⟨(R u113 Z2513 113),(R Z7667 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3327⟩,⟨⟨Z941,(R (R Z5440 u26 26) u90 90),Z941,Z941⟩,⟨Z1861,Z6758,Z1861,Z1861⟩,Z2674,Z3619⟩,⟨⟨Z1104,(R (R Z5599 u26 26) u90 90),Z1104,Z1104⟩,⟨Z2035,(R Z6962 u70 70),Z2035,Z2035⟩,Z2841,Z3862⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4560 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1412,(R Z5758 u96 96),Z1412,Z1412⟩,⟨(R u107 Z2271 107),Z7463,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3102⟩,⟨⟨(R u76 Z605 76),(R Z5290 u79 79),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z6402 u24 24),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2531 49),Z7742,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3415⟩,⟨⟨Z992,(R (R (R Z5514 u26 26) u87 87) u90 90),Z992,Z992⟩,⟨Z1882,(R Z6823 u24 24),Z1882,Z1882⟩,(R u113 Z2714 113),Z3680⟩,⟨⟨(R Z1146 u70 70),(R (R (R Z5620 u26 26) u90 90) u112 112),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2060,(R Z7005 u70 70),Z2060,Z2060⟩,Z2876,(R Z4206 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4232 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1162,(R (R (R Z5627 u26 26) u90 90) u112 112),Z1162,Z1162⟩,⟨(R u8 Z2065 8),(R Z7024 u70 70),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R u128 Z2883 128)⟩,⟨⟨(R u65 Z233 65),(R Z4580 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1431,(R Z5765 u96 96),Z1431,Z1431⟩,⟨(R u45 Z2299 45),Z7475,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z618,(R Z5301 u79 79),Z618,Z618⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6422,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2552 113),Z7776,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3463⟩,⟨⟨Z1003,(R (R (R Z5519 u26 26) u87 87) u90 90),Z1003,Z1003⟩,⟨Z1888,Z6839,Z1888,Z1888⟩,(R u113 Z2726 113),Z3708⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4423 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R Z5647 u26 26) u90 90),(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7104,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2970 u26 26)⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R Z5198 u79 79) u96 96),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1494,Z5799,Z1494,Z1494⟩,⟨(R u45 Z2330 45),(R Z7572 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3193⟩,⟨⟨Z738,(R (R Z5349 u26 26) u90 90),Z738,Z738⟩,⟨Z1775,Z6578,Z1775,Z1775⟩,⟨(R u113 Z2613 113),Z7833,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3519⟩,⟨⟨Z1031,(R Z5551 u87 87),Z1031,Z1031⟩,⟨Z1961,Z6871,Z1961,Z1961⟩,Z2772,Z3773⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R (R Z4452 u26 26) u90 90) u112 112),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1361,Z5694,Z1361,Z1361⟩,⟨(R u43 Z2212 43),Z7159,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u43 Z3009 43)⟩,⟨⟨Z459,(R (R (R Z5235 u26 26) u79 79) u90 90),Z459,Z459⟩,⟨Z1521,(R Z5843 u112 112),Z1521,Z1521⟩,⟨(R u49 Z2492 49),(R Z7652 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z906,(R Z5423 u87 87),Z906,Z906⟩,⟨Z1833,Z6733,Z1833,Z1833⟩,Z2660,Z3589⟩,⟨⟨Z1088,(R (R Z5587 u26 26) u90 90),Z1088,Z1088⟩,⟨Z1996,(R (R Z6934 u24 24) u70 70),Z1996,Z1996⟩,Z2797,Z3831⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4499,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1395,Z5734,Z1395,Z1395⟩,⟨(R u107 Z2239 107),Z7414,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z5268 u79 79) u96 96),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1578,Z6118,Z1578,Z1578⟩,⟨(R u113 Z2518 113),(R Z7675 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3357⟩,⟨⟨Z962,Z5475,Z962,Z962⟩,⟨Z1867,Z6789,Z1867,Z1867⟩,Z2679,Z3637⟩,⟨⟨Z1115,(R (R Z5604 u26 26) u90 90),Z1115,Z1115⟩,⟨(R Z2047 u111 111),(R (R Z6971 u24 24) u70 70),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R (R Z2862 u24 24) u64 64),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4318 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1166,(R (R Z5632 u26 26) u90 90),Z1166,Z1166⟩,⟨(R u8 Z2069 8),(R Z7041 u24 24),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2893⟩,⟨⟨(R u8 Z251 8),Z4614,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u76 Z1447 76),(R Z5772 u96 96),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2308 45),(R Z7507 u24 24),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R u45 Z637 45),(R (R Z5314 u26 26) u90 90),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1731,Z6438,Z1731,Z1731⟩,⟨(R u113 Z2556 113),Z7783,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3488⟩,⟨⟨Z1016,(R Z5530 u87 87),Z1016,Z1016⟩,⟨Z1913,Z6850,Z1913,Z1913⟩,Z2748,Z3719⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4427 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1278 u26 26),Z5657,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2175,(R Z7111 u24 24),Z2175,Z2175⟩,Z2978⟩,⟨⟨(R u8 Z354 8),(R Z5213 u79 79),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1503,(R Z5807 u112 112),Z1503,Z1503⟩,⟨(R u45 Z2335 45),(R Z7576 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3202⟩,⟨⟨(R Z749 u16 16),(R (R Z5377 u96 96) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1780,Z6658,Z1780,Z1780⟩,Z2626,Z3536⟩,⟨⟨Z1036,(R (R Z5561 u87 87) u112 112),Z1036,Z1036⟩,⟨Z1966,(R Z6888 u70 70),Z1966,Z1966⟩,Z2777,Z3810⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4460 u26 26) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1369,(R Z5711 u96 96),Z1369,Z1369⟩,⟨(R u43 Z2222 43),Z7167,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z5239 u26 26) u79 79) u90 90),(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5850,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u113 Z2506 113),(R Z7656 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3318⟩,⟨⟨Z922,(R (R Z5431 u26 26) u90 90),Z922,Z922⟩,⟨Z1850,Z6739,Z1850,Z1850⟩,Z2666,Z3602⟩,⟨⟨Z1093,(R (R Z5591 u26 26) u90 90),Z1093,Z1093⟩,⟨Z2020,(R Z6942 u70 70),Z2020,Z2020⟩,(R u127 Z2818 127),Z3845⟩⟩,⟨⟨⟨Z177,Z4530,Z177,Z177⟩,⟨Z1400,Z5740,Z1400,Z1400⟩,⟨(R u43 Z2243 43),(R Z7428 u24 24),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u128 Z3085 128)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5274 u79 79) u96 96),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1586,Z6146,Z1586,Z1586⟩,⟨(R u49 Z2523 49),(R Z7683 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3392⟩,⟨⟨(R Z983 u87 87),Z5485,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1874,(R Z6806 u24 24),Z1874,Z1874⟩,(R u49 Z2687 49),Z3651⟩,⟨⟨Z1128,(R (R (R Z5609 u26 26) u90 90) u96 96),Z1128,Z1128⟩,⟨Z2052,(R (R Z6975 u24 24) u70 70),Z2052,Z2052⟩,(R (R Z2866 u24 24) u64 64),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4370 u26 26) u87 87) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1170 u24 24),(R (R Z5636 u26 26) u90 90),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2087,Z7077,Z2087,Z2087⟩,(R u113 Z2928 113)⟩,⟨⟨Z300,(R Z4676 u112 112),Z300,Z300⟩,⟨Z1466,(R (R Z5779 u96 96) u112 112),Z1466,Z1466⟩,⟨(R u45 Z2312 45),Z7534,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3176⟩,⟨⟨(R u109 Z663 109),(R (R Z5335 u87 87) u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1755,(R Z6458 u24 24),Z1755,Z1755⟩,⟨(R u49 Z2578 49),Z7791,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3495⟩,⟨⟨Z1021,(R Z5539 u87 87),Z1021,Z1021⟩,⟨(R u109 Z1930 109),Z6857,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2756,Z3758⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4437 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1296,(R Z5666 u96 96),Z1296,Z1296⟩,⟨Z2195,(R Z7115 u24 24),Z2195,Z2195⟩,Z2989⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R (R Z5222 u26 26) u79 79) u87 87) u90 90),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1509,Z5819,Z1509,Z1509⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7606,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5399,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1789 43),(R Z6718 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2645,Z3553⟩,⟨⟨Z1063,(R Z5570 u87 87),Z1063,Z1063⟩,⟨Z1972,(R Z6895 u70 70),Z1972,Z1972⟩,Z2781,Z3817⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4474 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1387,(R Z5715 u96 96),Z1387,Z1387⟩,⟨(R u107 Z2226 107),(R Z7215 u24 24),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R (R (R Z5243 u26 26) u79 79) u90 90),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u78 Z1555 78),(R Z5866 u112 112),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u113 Z2510 113),(R Z7662 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3323⟩,⟨⟨(R Z933 u90 90),(R (R Z5437 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1858,Z6744,Z1858,Z1858⟩,Z2671,Z3616⟩,⟨⟨Z1101,(R (R Z5595 u26 26) u90 90),Z1101,Z1101⟩,⟨Z2028,(R Z6954 u70 70),Z2028,Z2028⟩,(R u127 Z2830 127),Z3859⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4546,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1409,(R Z5745 u112 112),Z1409,Z1409⟩,⟨(R u43 Z2248 43),Z7455,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3093⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5287 u79 79) u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1626,(R Z6302 u24 24),Z1626,Z1626⟩,⟨(R u49 Z2528 49),Z7719,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3399⟩,⟨⟨(R Z988 u87 87),(R (R (R (R Z5511 u26 26) u87 87) u90 90) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1878,(R Z6820 u24 24),Z1878,Z1878⟩,(R u113 Z2708 113),Z3670⟩,⟨⟨(R Z1142 u70 70),(R (R (R Z5613 u26 26) u90 90) u96 96),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z2057,(R (R Z6979 u24 24) u70 70),Z2057,Z2057⟩,Z2873,(R Z4196 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4382 u87 87) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1240,(R (R Z5641 u26 26) u90 90),Z1240,Z1240⟩,⟨(R (R Z2100 u72 72) u112 112),Z7090,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,Z2946⟩,⟨⟨(R u8 Z309 8),Z4688,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1475,(R Z5786 u96 96),Z1475,Z1475⟩,⟨(R u109 Z2325 109),(R Z7567 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u78 Z703 78),(R (R Z5343 u26 26) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1770,(R Z6474 u24 24),Z1770,Z1770⟩,⟨(R u113 Z2602 113),Z7803,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3501⟩,⟨⟨Z1027,(R (R (R Z5546 u87 87) u96 96) u112 112),Z1027,Z1027⟩,⟨Z1943,Z6863,Z1943,Z1943⟩,Z2764,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4448 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1304 u90 90),(R Z5670 u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2203 u110 110),Z7141,(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R Z2996 u90 90)⟩,⟨⟨(R u1 Z414 1),(R (R Z5227 u79 79) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1516,(R Z5830 u112 112),Z1516,Z1516⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7646 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5418 u26 26) u87 87) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1819 107),(R Z6725 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2650,Z3581⟩,⟨⟨Z1068,(R (R Z5577 u87 87) u112 112),Z1068,Z1068⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z6902 u70 70),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,Z2786,Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4484,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1391,Z5722,Z1391,Z1391⟩,⟨(R u107 Z2232 107),(R Z7399 u24 24),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u43 Z525 43),(R (R Z5248 u79 79) u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1573,Z6006,Z1573,Z1573⟩,⟨(R u113 Z2514 113),(R Z7668 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3328⟩,⟨⟨Z957,(R (R Z5441 u26 26) u90 90),Z957,Z957⟩,⟨Z1862,(R Z6781 u24 24),Z1862,Z1862⟩,Z2675,Z3620⟩,⟨⟨Z1105,(R (R Z5600 u26 26) u90 90),Z1105,Z1105⟩,⟨Z2038,(R Z6965 u70 70),Z2038,Z2038⟩,Z2843,Z3863⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4568 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1413,(R Z5759 u96 96),Z1413,Z1413⟩,⟨(R u107 (R u76 Z2272 76) 107),Z7464,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5293 u79 79) u112 112),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6406,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2532 49),Z7744,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3417⟩,⟨⟨Z993,(R (R (R Z5515 u26 26) u87 87) u90 90),Z993,Z993⟩,⟨Z1884,(R Z6824 u24 24),Z1884,Z1884⟩,(R u113 Z2718 113),Z3683⟩,⟨⟨(R Z1147 u70 70),(R (R Z5622 u26 26) u90 90),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2061,(R Z7010 u70 70),Z2061,Z2061⟩,Z2879,(R Z4208 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25441 ok25441)
