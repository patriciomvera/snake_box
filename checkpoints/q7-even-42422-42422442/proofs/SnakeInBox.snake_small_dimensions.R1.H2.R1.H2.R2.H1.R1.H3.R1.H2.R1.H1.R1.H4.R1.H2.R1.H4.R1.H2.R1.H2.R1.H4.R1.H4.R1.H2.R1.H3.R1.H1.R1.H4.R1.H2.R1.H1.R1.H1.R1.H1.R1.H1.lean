import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s29554 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 57349) (lf 57349)) (node (lf 15637815465) (lf 1008889887468552216) (lf 15637815465) (lf 15637815465)) (node (lf 13490512007) (lf 16107110512) (lf 13490512007) (lf 13490512007)) (lf 16040911047)) (node (node (lf 110511187435657) (lf 107212987891742) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040419471) (lf 7527091329569755938856) (lf 16040419471) (lf 16040419471)) (node (lf 1062970472097464516) (lf 129752305074196) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507192058063)) (node (node (lf 3422724115) (lf 1144037463741677664) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 8855301946572114755638) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 6494001601647080685604) (lf 1744981) (lf 1744981)) (lf 16577781943)) (node (node (lf 1288063580369010702) (lf 8265060158517142978576) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 69823216705567) (lf 8265069192104676802624) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241820749) (lf 127554758180906) (lf 6241820749) (lf 6241820749)) (lf 3211559))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 59926672416811) (lf 94568603549726) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527523827993837576) (lf 134149546344456) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 132506789388457)) (node (node (lf 909820593553129611) (lf 837769597188259894) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 62126769446957) (lf 8265042157312772997160) (lf 62126769446957) (lf 62126769446957)) (node (lf 1071970524325265550) (lf 103365502009386) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 62129722695761)) (node (node (lf 954846693886673028) (lf 83572547584016) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953395353) (lf 9371954895824997842998) (lf 12953395353) (lf 12953395353)) (node (lf 974937) (lf 8707655926492527198244) (lf 974937) (lf 974937)) (lf 2089087)) (node (node (lf 1351717) (lf 6198817661073102192664) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 7600977402648716738632) (lf 17114325179) (lf 17114325179)) (node (lf 15101296856) (lf 127555160834096) (lf 15101296856) (lf 15101296856)) (lf 3424567))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 7315365933) (lf 9371783745845017919518) (lf 7315365933) (lf 7315365933)) (node (lf 7969930299079227113608) (lf 107761266884616) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040943819)) (node (node (lf 9731956871) (lf 13087752250) (lf 9731956871) (lf 9731956871)) (node (lf 16174817457) (lf 139649252048936) (lf 16174817457) (lf 16174817457)) (node (lf 53331750395921) (lf 1441840) (lf 53331750395921) (lf 53331750395921)) (lf 1085498367919587504)) (node (node (lf 10330573011789929414664) (lf 92368640737296) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105016045559979) (lf 7600977394952135344186) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120901717) (lf 127554355527716) (lf 8120901717) (lf 8120901717)) (lf 3482023)) (node (node (lf 11342766215) (lf 8855256894083166552088) (lf 11342766215) (lf 11342766215)) (node (lf 106115691421873) (lf 8265069198701746569292) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925283) (lf 8707908141265799938108) (lf 1925283) (lf 1925283)) (lf 3375433))) (node (node (node (lf 13745036271621) (lf 837759151089598488) (lf 13745036271621) (lf 13745036271621)) (node (lf 1062952877965025444) (lf 8855355976573503766558) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 59928820162629) (lf 107761669537806) (lf 59928820162629) (lf 59928820162629)) (lf 130307497500845)) (node (node (lf 44533509398543) (lf 954875282128011340) (lf 44533509398543) (lf 44533509398543)) (node (lf 1089973376620322978) (lf 1080958476622889004) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709085556937) (lf 1556542) (lf 123709085556937) (lf 123709085556937)) (lf 134706416615636)) (node (node (lf 1532059) (lf 102264245534736) (lf 1532059) (lf 1532059)) (node (lf 4094124077) (lf 1144016568390189114) (lf 4094124077) (lf 4094124077)) (node (lf 1007709) (lf 6936768498711723900970) (lf 1007709) (lf 1007709)) (lf 3375385)) (node (node (lf 57727649128485) (lf 8265042148516679974936) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713432342661) (lf 9371954909019137376334) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 134153572876356) (lf 16443580645) (lf 16443580645)) (lf 3539285)))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 1143997876692516888) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 81372987424776) (lf 1646665) (lf 1646665)) (lf 9076870068535266164902)) (node (node (lf 7379382255801213173892) (lf 878301994170105896) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040583311) (lf 7084387486198430908456) (lf 16040583311) (lf 16040583311)) (node (lf 12322920481182758551622) (lf 97867541135396) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 16175194319)) (node (node (lf 12013723795) (lf 1144046259834699888) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 8265042165009354391606) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12544308438262711230484) (lf 6494019616045590200356) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 1693419988264583256)) (node (node (lf 104464276209814) (lf 8265069165716397735952) (lf 104464276209814) (lf 104464276209814)) (node (lf 106115691405471) (lf 9371873836529263165504) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832804045) (lf 6936777509209513541680) (lf 14832804045) (lf 14832804045)) (lf 3457321))) (node (node (node (lf 1409359877) (lf 3473785) (lf 1409359877) (lf 1409359877)) (node (lf 4094009387) (lf 8264961087021922041886) (lf 4094009387) (lf 4094009387)) (node (lf 128106595147973) (lf 6936714436824497684488) (lf 128106595147973) (lf 128106595147973)) (lf 1080992019110461608)) (node (node (lf 1206988890464927748) (lf 1008913531129298998) (lf 1206988890464927748) (lf 1206988890464927748)) (node (lf 62125695639569) (lf 8855355982071061905448) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843434573) (lf 129753781469226) (lf 62127843434573) (lf 62127843434573)) (lf 13577312605488510795824)) (node (node (lf 3691241495) (lf 6862900443329807499280) (lf 3691241495) (lf 3691241495)) (node (lf 12215189656) (lf 1144014369366933558) (lf 12215189656) (lf 12215189656)) (node (lf 974871) (lf 97867541135396) (lf 974871) (lf 974871)) (lf 1720444884563640382)) (node (node (lf 125905692598437) (lf 7600770210677578252312) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200551833759) (lf 9371864833728054919240) (lf 140200551833759) (lf 140200551833759)) (node (lf 106994141370981130044981282) (lf 134152230699056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391803))) (node (node (node (lf 2617319431) (lf 837759150552727568) (lf 2617319431) (lf 2617319431)) (node (lf 103915460059301) (lf 7822284265248361283614) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262142083443753096) (lf 130851011411976) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9224444023324234301610)) (node (node (lf 10671480971) (lf 12886237248) (lf 10671480971) (lf 10671480971)) (node (lf 132503030833321) (lf 7527109346167288709164) (lf 132503030833321) (lf 132503030833321)) (node (lf 62127843385361) (lf 1458226) (lf 62127843385361) (lf 62127843385361)) (lf 16577896691)) (node (node (lf 1261056275853246472) (lf 6863008529720864587792) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105015911211163) (lf 113262180548666) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288921) (lf 134151425392676) (lf 6510288921) (lf 6510288921)) (lf 3211529)) (node (node (lf 12282290311) (lf 7379535382582227583000) (lf 12282290311) (lf 12282290311)) (node (lf 1597507) (lf 8855446073854818779212) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 130854501072956) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539273))) (node (node (node (lf 40134926082057) (lf 1080971123154092056) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040468651) (lf 8855364983772758523934) (lf 16040468651) (lf 16040468651)) (node (lf 7315497029) (lf 134150351650836) (lf 7315497029) (lf 7315497029)) (lf 1080994218401956012)) (node (node (lf 44533509398537) (lf 112163273244748) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094058533) (lf 7084387493895012302902) (lf 4094058533) (lf 4094058533)) (node (lf 123709085556881) (lf 129756331606096) (lf 123709085556881) (lf 123709085556881)) (lf 134706416615636)) (node (node (lf 12550627475) (lf 8265006115321614434320) (lf 12550627475) (lf 12550627475)) (node (lf 12685107373) (lf 8265042170506912530496) (lf 12685107373) (lf 12685107373)) (node (lf 1007643) (lf 9002803834970951778346) (lf 1007643) (lf 1007643)) (lf 3490073)) (node (node (lf 10920940892388331913224) (lf 7600977376260437671960) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 125908377247941) (lf 139651802185806) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 130855843250256) (lf 15906676933) (lf 15906676933)) (lf 3473751)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (node (lf 15772000427) (lf 7084306415907579953182) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874311) (lf 96766150443016) (lf 57729796874311) (lf 57729796874311)) (lf 66528037642281)) (node (node (lf 122891) (lf 1080971124227833896) (lf 122891) (lf 122891)) (node (lf 1071961176731369614) (lf 7527136365566029725736) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 12322920480632667160590) (lf 127554355527716) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 16040911055)) (node (node (lf 46730922074131) (lf 17046986878) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819292311) (lf 8265060179407863906358) (lf 12819292311) (lf 12819292311)) (node (lf 134705007206549) (lf 8707628904894762926116) (lf 134705007206549) (lf 134705007206549)) (lf 2056315)) (node (node (lf 303139) (lf 8855391997673941401616) (lf 303139) (lf 303139)) (node (lf 140200686117047) (lf 116561118134336) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332555800657) (lf 103365904662576) (lf 53332555800657) (lf 53332555800657)) (lf 3326251))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 3288703013) (lf 7084387480700872769566) (lf 3288703013) (lf 3288703013)) (node (lf 119311039013061) (lf 8560036922513145774088) (lf 119311039013061) (lf 119311039013061)) (lf 1080992018976014504)) (node (node (lf 1207006484530069508) (lf 12215148598) (lf 1207006484530069508) (lf 1207006484530069508)) (node (lf 11879686313) (lf 9371873823335123632168) (lf 11879686313) (lf 11879686313)) (node (lf 44535523123217) (lf 103365904662576) (lf 44535523123217) (lf 44535523123217)) (lf 132507192107217)) (node (node (lf 12282175639) (lf 7600770206279531741200) (lf 12282175639) (lf 12282175639)) (node (lf 34638710399027) (lf 864793391090106426) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777815) (lf 8707709969688055742500) (lf 1777815) (lf 1777815)) (lf 140204511707326)) (node (node (lf 1026913085091496068) (lf 9371657641756916432920) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356260913) (lf 8265096218100487585864) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876163) (lf 104465550524466) (lf 1876163) (lf 1876163)) (lf 3473729))) (node (node (node (lf 11208302727) (lf 1080971122617221136) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577765) (lf 9371810767442782191646) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214411) (lf 103363622961166) (lf 13893214411) (lf 13893214411)) (lf 110016382146554406048989228)) (node (node (lf 13892837519) (lf 1080973874818842696) (lf 13892837519) (lf 13892837519)) (node (lf 132504104607913) (lf 109962706092076) (lf 132504104607913) (lf 132504104607913)) (node (lf 132505178595533) (lf 127555966140476) (lf 132505178595533) (lf 132505178595533)) (lf 16577880243)) (node (node (lf 14563877013) (lf 8855256889685120040976) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029098) (lf 116560715481146) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272277) (lf 96768163708966) (lf 15101272277) (lf 15101272277)) (lf 3244301)) (node (node (lf 1384489) (lf 8264979098121896673304) (lf 1384489) (lf 1384489)) (node (lf 1663171) (lf 131955086458956) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 127556100358206) (lf 7047258181) (lf 7047258181)) (lf 3440975))) (node (node (node (lf 92918464454791) (lf 1144003925751349272) (lf 92918464454791) (lf 92918464454791)) (node (lf 12819243151) (lf 123155906297886) (lf 12819243151) (lf 12819243151)) (node (lf 121510062301381) (lf 93468420816916) (lf 121510062301381) (lf 121510062301381)) (lf 69826572574799)) (node (node (lf 114910844559503) (lf 13826023502) (lf 114910844559503) (lf 114910844559503)) (node (lf 7852154917) (lf 8264979114614571089974) (lf 7852154917) (lf 7852154917)) (node (lf 132505178546321) (lf 130857453863016) (lf 132505178546321) (lf 132505178546321)) (lf 8523817079)) (node (node (lf 14765211796) (lf 9371810759746200797200) (lf 14765211796) (lf 14765211796)) (node (lf 35738356244535) (lf 9371846814931498893376) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810587) (lf 7674692304856976687146) (lf 1810587) (lf 1810587)) (lf 3473695)) (node (node (lf 15637749927) (lf 112160387203096) (lf 15637749927) (lf 15637749927)) (node (lf 8412634141899923931268) (lf 9372026969911710318676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 130857722298476) (lf 15369543845) (lf 15369543845)) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 7822176178857304195102) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 107761266884616) (lf 57729259970569) (lf 57729259970569)) (lf 132506789404873)) (node (node (lf 11476787339) (lf 107213927415852) (lf 11476787339) (lf 11476787339)) (node (lf 35737416605737) (lf 105564391079976) (lf 35737416605737) (lf 35737416605737)) (node (lf 1071971074416656582) (lf 93469628776486) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 62129856946281)) (node (node (lf 10268876933) (lf 7526956208386795044880) (lf 10268876933) (lf 10268876933)) (node (lf 9076653868811560468630) (lf 9371900852629469298742) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269854716052) (lf 6936768495413189017636) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 17114816699)) (node (node (lf 1351843) (lf 9371954874934276915216) (lf 1351843) (lf 1351843)) (node (lf 12819325111) (lf 131954281152576) (lf 12819325111) (lf 12819325111)) (node (lf 193520556802128) (lf 7674728336952530599984) (lf 193520556802128) (lf 193520556802128)) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3408255) (lf 11074084997) (lf 11074084997)) (node (lf 7315267629) (lf 7822257243650597011486) (lf 7315267629) (lf 7315267629)) (node (lf 119311039013001) (lf 8560081958509419560968) (lf 119311039013001) (lf 119311039013001)) (lf 16846266603)) (node (node (lf 87420906365067) (lf 107214866939962) (lf 87420906365067) (lf 87420906365067)) (node (lf 12953460905) (lf 9371954888128416448552) (lf 12953460905) (lf 12953460905)) (node (lf 53331750395977) (lf 127555160834096) (lf 53331750395977) (lf 53331750395977)) (lf 132507057856721)) (node (node (lf 12282224791) (lf 86871082516496) (lf 12282224791) (lf 12282224791)) (node (lf 34638576115755) (lf 7822320309438543102010) (lf 34638576115755) (lf 34638576115755)) (node (lf 135254427353238) (lf 104464611000356) (lf 135254427353238) (lf 135254427353238)) (lf 3195139)) (node (node (lf 10847144912192706764834) (lf 9371702677753190219800) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1441187619047702576) (lf 9371954905720602493000) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892547) (lf 104466221613116) (lf 1892547) (lf 1892547)) (lf 3178821))) (node (node (node (lf 11208417415) (lf 1144021517400522768) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488486564) (lf 8855337962174994251806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893197963) (lf 93468018163726) (lf 13893197963) (lf 13893197963)) (lf 130307900154029)) (node (node (lf 3288473615) (lf 13422362691) (lf 3288473615) (lf 3288473615)) (node (lf 1466419) (lf 113261241024556) (lf 1466419) (lf 1466419)) (node (lf 114912858284177) (lf 127556100358206) (lf 114912858284177) (lf 114912858284177)) (lf 66528306159701)) (node (node (lf 3959676955) (lf 7379535378184181071888) (lf 3959676955) (lf 3959676955)) (node (lf 9224227823600260169882) (lf 9371954898024021098554) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272217) (lf 114360350015526) (lf 15101272217) (lf 15101272217)) (lf 3293455)) (node (node (lf 26940786663433) (lf 864774699392434200) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115941660810297348) (lf 116562057658446) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 114362363281476) (lf 7315693605) (lf 7315693605)) (lf 3375445))) (node (node (node (lf 84122371432581) (lf 900827138461597726) (lf 84122371432581) (lf 84122371432581)) (node (lf 11476983951) (lf 1144001175227400222) (lf 11476983951) (lf 11476983951)) (node (lf 8707854109071898132676) (lf 104463537258516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13503584176538450182222)) (node (node (lf 936845489248256136) (lf 14228676692) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 7852236821) (lf 9371783759039157452854) (lf 7852236821) (lf 7852236821)) (node (lf 8855378520966094717072) (lf 134156257230956) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 17114783987)) (node (node (lf 14765490324) (lf 8855337954478412857360) (lf 14765490324) (lf 14765490324)) (node (lf 69823350956087) (lf 918839885153534016) (lf 69823350956087) (lf 69823350956087)) (node (lf 137453719077018) (lf 103365502009386) (lf 137453719077018) (lf 137453719077018)) (lf 3195173)) (node (node (lf 11342749833) (lf 113259898847256) (lf 11342749833) (lf 11342749833)) (node (lf 5302198343) (lf 131956428636256) (lf 5302198343) (lf 5302198343)) (lf 16040927463) (lf 3473761))))) (node (node (node (node (node (lf 90117) (lf 3178857) (lf 90117) (lf 90117)) (node (lf 128104984289417) (lf 123155503644696) (lf 128104984289417) (lf 128104984289417)) (node (lf 15503843527) (lf 139654083887216) (lf 15503843527) (lf 15503843527)) (lf 16040911015)) (node (node (lf 110512261177481) (lf 10940039198) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819161231) (lf 7822239234749645635624) (lf 12819161231) (lf 12819161231)) (node (lf 1062970472298815684) (lf 134150351650836) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 16175194343)) (node (node (lf 10134659219) (lf 131954482544752) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 864791192066850870) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135043605) (lf 6936723459416915230756) (lf 64327135043605) (lf 64327135043605)) (lf 1144050111280365750)) (node (node (lf 1288063580368977934) (lf 8855355968876922372112) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 69823216672799) (lf 8855365002464456196160) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305045) (lf 9003074050948594499626) (lf 15101305045) (lf 15101305045)) (lf 3227943))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124898341) (lf 6863008537417445982238) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135754527527676485877768) (lf 1114120) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 128108474212521)) (node (node (lf 3020038155) (lf 900827140072210486) (lf 3020038155) (lf 3020038155)) (node (lf 62125695672337) (lf 109962437656616) (lf 62125695672337) (lf 62125695672337)) (node (lf 1712209) (lf 107763548586026) (lf 1712209) (lf 1712209)) (lf 62129722695729)) (node (node (lf 1237015) (lf 6198817656675055681552) (lf 1237015) (lf 1237015)) (node (lf 105565331456152) (lf 131953610063926) (lf 105565331456152) (lf 105565331456152)) (node (lf 729111) (lf 9002803831672416895012) (lf 729111) (lf 729111)) (lf 1720444884832141422)) (node (node (lf 3020234789) (lf 7084261376612771282968) (lf 3020234789) (lf 3020234789)) (node (lf 140200551866527) (lf 8265060189303468556360) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101296848) (lf 9003074054247129382960) (lf 15101296848) (lf 15101296848)) (lf 3506487))) (node (node (node (lf 882795696851320965) (lf 878288798419763216) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 97318390292645) (lf 7379562407478526738462) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560226109437932765320) (lf 114358336749576) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040943787)) (node (node (lf 10671497359) (lf 900827140743299136) (lf 10671497359) (lf 10671497359)) (node (lf 16174686353) (lf 7527091331768779194412) (lf 16174686353) (lf 16174686353)) (node (lf 62127843418129) (lf 103366038880306) (lf 62127843418129) (lf 62127843418129)) (lf 1085498367919390896)) (node (node (lf 1261056275853262868) (lf 9371702673355143708688) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 103916399648939) (lf 8265060181606887161914) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385241) (lf 8781713118765142343716) (lf 5973385241) (lf 5973385241)) (lf 3514795)) (node (node (lf 15503532199) (lf 819738703118647320) (lf 15503532199) (lf 15503532199)) (node (lf 12953575601) (lf 8855365009061525962828) (lf 12953575601) (lf 12953575601)) (node (lf 1990851) (lf 127555966140476) (lf 1990851) (lf 1990851)) (lf 3408201))) (node (node (node (lf 22541666230281) (lf 900827138058944536) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879669927) (lf 112160789856286) (lf 11879669927) (lf 11879669927)) (node (lf 5436448837) (lf 129751902421006) (lf 5436448837) (lf 5436448837)) (lf 1080994218402152652)) (node (node (lf 3288473609) (lf 954875284275494988) (lf 3288473609) (lf 3288473609)) (node (lf 1089971177395601554) (lf 131952938975276) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178579145) (lf 129755526299716) (lf 132505178579145) (lf 132505178579145)) (lf 16443654372)) (node (node (lf 10671579283) (lf 7379562399781945344016) (lf 10671579283) (lf 10671579283)) (node (lf 4362575917) (lf 139650460008506) (lf 4362575917) (lf 4362575917)) (node (lf 761883) (lf 7010555475006696325162) (lf 761883) (lf 761883)) (lf 3408153)) (node (node (lf 57727112224777) (lf 900803496411463704) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377215173) (lf 1080977168320561230) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 8781695128555888640080) (lf 15638241477) (lf 15638241477)) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 1138821) (lf 1138821)) (node (lf 10994736873683535806474) (lf 139648178307096) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535120453701) (lf 90169080578056) (lf 44535120453701) (lf 44535120453701)) (lf 1908841)) (node (node (lf 7379454317793297612932) (lf 837761900606865448) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 855780697633505422) (lf 8264979106917989695528) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 12322785372643846045710) (lf 103365099356196) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 17114718443)) (node (node (lf 12013756563) (lf 1335416) (lf 12013756563) (lf 12013756563)) (node (lf 12819292339) (lf 8855337975369133785142) (lf 12819292339) (lf 12819292339)) (node (lf 12544308436063486509076) (lf 6936741473815424745508) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 13872496543863466164312)) (node (node (lf 104464276209806) (lf 8855364976076177129488) (lf 104464276209806) (lf 104464276209806)) (node (lf 140200686117051) (lf 8265096213702441074752) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810645) (lf 97868346441776) (lf 1810645) (lf 1810645)) (lf 3162411))) (node (node (node (lf 2483101701) (lf 3506553) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723179) (lf 819742001653530654) (lf 59927477723179) (lf 59927477723179)) (node (lf 110514274869385) (lf 8560027915313891016712) (lf 110514274869385) (lf 110514274869385)) (lf 8855486620552901755048)) (node (node (lf 1207006482650972164) (lf 1080963977066709046) (lf 1207006482650972164) (lf 1207006482650972164)) (node (lf 62126769446929) (lf 112161460944936) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535523155985) (lf 130853293113386) (lf 44535523155985) (lf 44535523155985)) (lf 13577312605488242360368)) (node (node (lf 10268893331) (lf 7084261372214724771856) (lf 10268893331) (lf 10268893331)) (node (lf 105565331456152) (lf 139650191573046) (lf 105565331456152) (lf 105565331456152)) (node (lf 1540295949652901910) (lf 7010609514903689986084) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 14093884496544902529086)) (node (node (lf 774711505958748292) (lf 8264852997332330070040) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 17114325151) (lf 8265069196502723313736) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 103366038880306) (lf 1892581) (lf 1892581)) (lf 3350935))) (node (node (node (lf 2617368583) (lf 878307490117713936) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125925) (lf 8265006123018195828766) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 134149546344456) (lf 1663051) (lf 1663051)) (lf 1941613)) (node (node (lf 13892706443) (lf 13087801408) (lf 13892706443) (lf 13892706443)) (node (lf 106114751766673) (lf 8264979109117012951084) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192721) (lf 104466221613116) (lf 62128917192721) (lf 62128917192721)) (lf 16846332147)) (node (node (lf 10268893333) (lf 7379517363785671557136) (lf 10268893333) (lf 10268893333)) (node (lf 138001528610987) (lf 8265096210403906191418) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901705) (lf 6567806593440074252326) (lf 8120901705) (lf 8120901705)) (lf 3227913)) (node (node (lf 15503646887) (lf 7527109335172172431384) (lf 15503646887) (lf 15503646887)) (node (lf 565315) (lf 123158993305676) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 134153036005436) (lf 1876069) (lf 1876069)) (lf 3457357))) (node (node (node (lf 79791760605864921497911300) (lf 107212585238552) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819243175) (lf 113260301500446) (lf 12819243175) (lf 12819243175)) (node (lf 100344827939109294114947140) (lf 1212436) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1067481769849749676)) (node (node (lf 10035389090457605750792) (lf 13691543628) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4094058517) (lf 7379535399074901999670) (lf 4094058517) (lf 4094058517)) (node (lf 132505178579089) (lf 134154378182736) (lf 132505178579089) (lf 132505178579089)) (lf 16443539668)) (node (node (lf 12684845205) (lf 8855301925681393827856) (lf 12684845205) (lf 12684845205)) (node (lf 12953559213) (lf 8855337980866691924032) (lf 12953559213) (lf 12953559213)) (node (lf 1558312547454107674) (lf 96768432144426) (lf 1558312547454107674) (lf 1558312547454107674)) (lf 3522841)) (node (node (lf 11342766245) (lf 8265060162915189489688) (lf 11342766245) (lf 11342766245)) (node (lf 117111747289221) (lf 8855446078252865290324) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 134154378182736) (lf 15906676901) (lf 15906676901)) (lf 3490135)))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 7379454321087469649950) (lf 12550758539) (lf 12550758539)) (node (lf 57729259986953) (lf 97865662087176) (lf 57729259986953) (lf 57729259986953)) (lf 62129453998121)) (node (node (lf 352267) (lf 13087604776) (lf 352267) (lf 352267)) (node (lf 1071961176731336846) (lf 7822284270745919422504) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 131405666967751) (lf 129753378816036) (lf 131405666967751) (lf 131405666967751)) (lf 17114718415)) (node (node (lf 5704458261) (lf 17047249022) (lf 5704458261) (lf 5704458261)) (node (lf 16577454263) (lf 112162400469046) (lf 16577454263) (lf 16577454263)) (node (lf 134704470204565) (lf 8781415881189735350308) (lf 134704470204565) (lf 134704470204565)) (lf 8523833403)) (node (node (lf 319523) (lf 116557896908816) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 8855446067257749012544) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401323098192) (lf 8560145030894435418160) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3178801))) (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (node (lf 59926672416805) (lf 7379535385880762466334) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035269) (lf 91268592222216) (lf 128107132035269) (lf 128107132035269)) (lf 7315742763)) (node (node (lf 1171471) (lf 13087719478) (lf 1171471) (lf 1171471)) (node (lf 12953460909) (lf 8265096200508301541416) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192783) (lf 104465416306736) (lf 62128917192783) (lf 62128917192783)) (lf 132507192107185)) (node (node (lf 10671546515) (lf 8264852992934283558928) (lf 10671546515) (lf 10671546515)) (node (lf 34638710399019) (lf 105565599039546) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023623) (lf 8781496945983028166692) (lf 2023623) (lf 2023623)) (lf 140204243271870)) (node (node (lf 1026915284114751620) (lf 6715371531134182948888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187619047702576) (lf 116561655005256) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876131) (lf 114361155321906) (lf 1876131) (lf 1876131)) (lf 3506497))) (node (node (node (lf 13355786375) (lf 107212048367632) (lf 13355786375) (lf 13355786375)) (node (lf 130304812916909) (lf 7600959365160463040542) (lf 130304812916909) (lf 130304812916909)) (node (lf 15772262603) (lf 127552879132686) (lf 15772262603) (lf 15772262603)) (lf 13429720636300764741676)) (node (node (lf 7600770206283894702214) (lf 109964249989192) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 132503030800529) (lf 918828890037256236) (lf 132503030800529) (lf 132503030800529)) (node (lf 114912858316945) (lf 129754989428796) (lf 114912858316945) (lf 114912858316945)) (lf 16846315699)) (node (node (lf 14563877001) (lf 100065222246416) (lf 14563877001) (lf 14563877001)) (node (lf 9224227824150620029082) (lf 9371900854828492554298) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368585) (lf 103365233573926) (lf 14564368585) (lf 14564368585)) (lf 3293453)) (node (node (lf 26940786663461) (lf 837753101628162072) (lf 26940786663461) (lf 26940786663461)) (node (lf 1613893) (lf 13691191372) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 129755123646526) (lf 7047258149) (lf 7047258149)) (lf 3457359))) (node (node (node (lf 92919001325703) (lf 1144021517937393688) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040583345) (lf 9371954882630858309662) (lf 16040583345) (lf 16040583345)) (node (lf 130306155323589) (lf 96766955749396) (lf 130306155323589) (lf 130306155323589)) (lf 69826438324303)) (node (node (lf 114910844559497) (lf 1080980471888609364) (lf 114910844559497) (lf 114910844559497)) (node (lf 7852154901) (lf 8855274924974350483510) (lf 7852154901) (lf 7852154901)) (node (lf 132506252353681) (lf 134155988795496) (lf 132506252353681) (lf 132506252353681)) (lf 8121147495)) (node (node (lf 120958896783508) (lf 7527172381168909221904) (lf 120958896783508) (lf 120958896783508)) (node (lf 35738356244511) (lf 7600977398250670227520) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056395) (lf 8560136020396645777450) (lf 2056395) (lf 2056395)) (lf 3490079)) (node (node (lf 11879653541) (lf 9371864807339775852568) (lf 11879653541) (lf 11879653541)) (node (lf 8412670170696942895236) (lf 14228062292) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 134156257230956) (lf 7449944167) (lf 7449944167)) (lf 3375457)))) (node (node (node (node (lf 1204363) (lf 3506545) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 756691606870229022) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 114358336749576) (lf 57729796874249) (lf 57729796874249)) (lf 132506789404841)) (node (node (lf 13624270987) (lf 11544059948) (lf 13624270987) (lf 13624270987)) (node (lf 26941055115281) (lf 9371810772940340330536) (lf 26941055115281) (lf 26941055115281)) (node (lf 936862535504150670) (lf 1359910) (lf 936862535504150670) (lf 936862535504150670)) (lf 62129856946225)) (node (node (lf 14295441557) (lf 8264825971336519286800) (lf 14295441557) (lf 14295441557)) (node (lf 12953510057) (lf 8855446061760190873654) (lf 12953510057) (lf 12953510057)) (node (lf 1098997070629994644) (lf 7010555471708161441828) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 16846315707)) (node (node (lf 1368227) (lf 131951059927056) (lf 1368227) (lf 1368227)) (node (lf 105015911309471) (lf 9372026958916594040896) (lf 105015911309471) (lf 105015911309471)) (node (lf 193520556769360) (lf 8707746005082144538672) (lf 193520556769360) (lf 193520556769360)) (lf 3522869))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 4094009381) (lf 8264979101420431556638) (lf 4094009381) (lf 4094009381)) (node (lf 128107132035209) (lf 96766150443016) (lf 128107132035209) (lf 128107132035209)) (lf 15906726091)) (node (node (lf 9731956875) (lf 12482723875) (lf 9731956875) (lf 9731956875)) (node (lf 11879653521) (lf 1080956277599633448) (lf 11879653521) (lf 11879653521)) (node (lf 62127843418185) (lf 129754184122416) (lf 62127843418185) (lf 62127843418185)) (lf 132507057856689)) (node (node (lf 12282159239) (lf 9371657637358869921808) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 8265042167208377647162) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 8707800041680603316260) (lf 1777753) (lf 1777753)) (lf 3227907)) (node (node (lf 10847144904496058220550) (lf 7527046284777389129752) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 175926223028272) (lf 131954818023496) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892515) (lf 107764756545596) (lf 1892515) (lf 1892515)) (lf 3195205))) (node (node (node (lf 13356032135) (lf 878288798956634136) (lf 13356032135) (lf 13356032135)) (node (lf 1062946280693907620) (lf 109961766567966) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8634004080183119200394) (lf 96766553096206) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507057823949)) (node (node (lf 5435957263) (lf 13423370312) (lf 5435957263) (lf 5435957263)) (node (lf 3959873587) (lf 8265096202707324796972) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353743) (lf 129755123646526) (lf 132506252353743) (lf 132506252353743)) (lf 8121131123)) (node (node (lf 1302683) (lf 7527109330774125920272) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 1080966173204283450) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 127554489745446) (lf 14564270233) (lf 14564270233)) (lf 3375377)) (node (node (lf 57727649128487) (lf 105563317338136) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115943859833552900) (lf 8855446074954330406990) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 127556503011396) (lf 7852564517) (lf 7852564517)) (lf 3391829))) (node (node (node (lf 92918464454789) (lf 918841536971112478) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040419495) (lf 139648580960286) (lf 16040419495) (lf 16040419495)) (node (lf 990906280989769924) (lf 107762072190996) (lf 990906280989769924) (lf 990906280989769924)) (lf 140203907735787)) (node (node (lf 114361021636750) (lf 123158389522528) (lf 114361021636750) (lf 114361021636750)) (node (lf 7852040213) (lf 7527136373262611120182) (lf 7852040213) (lf 7852040213)) (node (lf 8855446076609906966672) (lf 1933420) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16577880247)) (node (node (lf 1302559) (lf 900799098364952592) (lf 1302559) (lf 1302559)) (node (lf 69823350956063) (lf 112163071557696) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810525) (lf 8707746001783609655338) (lf 1810525) (lf 1810525)) (lf 3227941)) (node (node (lf 15637749925) (lf 8265096191712208519192) (lf 15637749925) (lf 15637749925)) (node (lf 5302181895) (lf 15033368672) (lf 5302181895) (lf 5302181895)) (lf 16577798375) (lf 3490145))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 90119) (lf 90119)) (node (lf 15637749897) (lf 131951596797976) (lf 15637749897) (lf 15637749897)) (node (lf 13893165191) (lf 17046683768) (lf 13893165191) (lf 13893165191)) (lf 16577781927)) (node (node (lf 110512261243017) (lf 13087522846) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040583335) (lf 100066832859176) (lf 16040583335) (lf 16040583335)) (node (lf 1695823) (lf 93469494558756) (lf 1695823) (lf 1695823)) (lf 140203907735759)) (node (node (lf 10403094675) (lf 16107462768) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 105565330604086) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12544308438262711230532) (lf 8560036937906308562980) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 13872496543863466164312)) (node (node (lf 10551816850382935736334) (lf 918813496874467344) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115691405495) (lf 927847084408291392) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305037) (lf 129753781469226) (lf 15101305037) (lf 15101305037)) (lf 3309863))) (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (node (lf 3020251173) (lf 7084369466302363254814) (lf 3020251173) (lf 3020251173)) (node (lf 99135754527527676485861384) (lf 6125057697579801018376) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 132506789159081)) (node (node (lf 5167521797) (lf 918841538581725238) (lf 5167521797) (lf 5167521797)) (node (lf 35737416572945) (lf 9371846801737359360040) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523156041) (lf 114360618450986) (lf 44535523156041) (lf 44535523156041)) (lf 62129722499121)) (node (node (lf 2080579607) (lf 6346391609265000529936) (lf 2080579607) (lf 2080579607)) (node (lf 12886393000) (lf 9372026953419035902006) (lf 12886393000) (lf 12886393000)) (node (lf 974919) (lf 96768029491236) (lf 974919) (lf 974919)) (lf 1720444884832141374)) (node (node (lf 88255274378863047984037892) (lf 7379409281792660979736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 8855355999663247949896) (lf 12819292319) (lf 12819292319)) (node (lf 15101264080) (lf 129754184122416) (lf 15101264080) (lf 15101264080)) (lf 3522871))) (node (node (node (lf 1105927) (lf 878296495001272336) (lf 1105927) (lf 1105927)) (node (lf 103915728511147) (lf 7527136360068471586846) (lf 103915728511147) (lf 103915728511147)) (node (lf 8560262138234951729288) (lf 127552476479496) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846250155)) (node (node (lf 113810124972175) (lf 1080969474624847936) (lf 113810124972175) (lf 113810124972175)) (node (lf 106114751766697) (lf 7822239236948668891180) (lf 106114751766697) (lf 106114751766697)) (node (lf 62128917192777) (lf 104465550524466) (lf 62128917192777) (lf 62128917192777)) (lf 1085498367650955440)) (node (node (lf 10330573011789929414664) (lf 774698308798349328) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103916399648923) (lf 112162668904506) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510288969) (lf 9003074047650059616292) (lf 6510288969) (lf 6510288969)) (lf 3547567)) (node (node (lf 100616656707719) (lf 100065759117336) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953559217) (lf 113263388508236) (lf 12953559217) (lf 12953559217)) (node (lf 1990819) (lf 8781713131959281877052) (lf 1990819) (lf 1990819)) (lf 3424585))) (node (node (node (lf 40133852274697) (lf 918841536568459288) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819243179) (lf 7822347315643144585246) (lf 12819243179) (lf 12819243179)) (node (lf 7315529805) (lf 134149948997646) (lf 7315529805) (lf 7315529805)) (lf 1080994218402152620)) (node (node (lf 5435957257) (lf 1008918479804039244) (lf 5435957257) (lf 5435957257)) (node (lf 1089973376418857106) (lf 11543707692) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 114912724066449) (lf 1605700) (lf 114912724066449) (lf 114912724066449)) (lf 16443654356)) (node (node (lf 10671579275) (lf 7527136352371890192400) (lf 10671579275) (lf 10671579275)) (node (lf 106115557187757) (lf 7600959383852160712768) (lf 106115557187757) (lf 106115557187757)) (node (lf 1007691) (lf 7231916403891613597738) (lf 1007691) (lf 1007691)) (lf 3424537)) (node (node (lf 57727649128457) (lf 109961363914776) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111478853765) (lf 131955220676686) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 127557308317776) (lf 15638241445) (lf 15638241445)) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (node (lf 12550774955) (lf 6715371534432717832222) (lf 12550774955) (lf 12550774955)) (node (lf 57729259987013) (lf 91268592222216) (lf 57729259987013) (lf 57729259987013)) (lf 62129454227529)) (node (node (lf 7379454317793767399558) (lf 900827139132686376) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1071961176731369638) (lf 102265856147496) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 12322920481182758551566) (lf 107763145932836) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16040943823)) (node (node (lf 801725406134829203) (lf 1597560) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12282388647) (lf 900819989085880374) (lf 12282388647) (lf 12282388647)) (node (lf 119311307415701) (lf 7674611236765148987428) (lf 119311307415701) (lf 119311307415701)) (lf 1693419988264484952)) (node (node (lf 104464276177038) (lf 927820696129224720) (lf 104464276177038) (lf 104464276177038)) (node (lf 12953575607) (lf 8855392024062220468288) (lf 12953575607) (lf 12953575607)) (node (lf 1810637) (lf 7674692308155511570480) (lf 1810637) (lf 1810637)) (lf 3195179))) (node (node (node (lf 4630585349) (lf 3539321) (lf 4630585349) (lf 4630585349)) (node (lf 7315234859) (lf 100066161770526) (lf 7315234859) (lf 7315234859)) (node (lf 128107132035271) (lf 90169080578056) (lf 128107132035271) (lf 128107132035271)) (lf 1049465172316979368)) (node (node (lf 1207006484530069514) (lf 1080971125167358006) (lf 1207006484530069514) (lf 1207006484530069514)) (node (lf 11216124835161333661736) (lf 7822347321140702724136) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 53331750412361) (lf 134151828045866) (lf 53331750412361) (lf 53331750412361)) (lf 13577312604388730732592)) (node (node (lf 10671562903) (lf 7379409277394614468624) (lf 10671562903) (lf 10671562903)) (node (lf 12886278296) (lf 7527136375461634375738) (lf 12886278296) (lf 12886278296)) (node (lf 1777863) (lf 7674692301558441803812) (lf 1777863) (lf 1777863)) (lf 140204511772910)) (node (node (lf 1026915284316102818) (lf 711652312061558808) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 9371810785588751548574) (lf 8855365006862502707272) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1925349) (lf 8707718984583891894322) (lf 1925349) (lf 1925349)) (lf 3375425))) (node (node (node (lf 9597689991) (lf 900827137522073616) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884139) (lf 864777997927317534) (lf 130304812884139) (lf 130304812884139)) (node (lf 5302231115) (lf 90169483231246) (lf 5302231115) (lf 5302231115)) (lf 62129722712141)) (node (node (lf 10671480967) (lf 918844288233209928) (lf 10671480967) (lf 10671480967)) (node (lf 132504104607917) (lf 102266124582956) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912858317001) (lf 107764756545596) (lf 114912858317001) (lf 114912858317001)) (lf 16443662515)) (node (node (lf 10268876937) (lf 7822239221555506102288) (lf 10268876937) (lf 10268876937)) (node (lf 138001260109995) (lf 8855392020763685584954) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973286937) (lf 93469628776486) (lf 5973286937) (lf 5973286937)) (lf 3293449)) (node (node (lf 127005875298439) (lf 7600896311467144855576) (lf 127005875298439) (lf 127005875298439)) (node (lf 1614019) (lf 9371954907919625748556) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 107764890763326) (lf 7315726437) (lf 7315726437)) (lf 3359055))) (node (node (node (lf 79791760605869319544422404) (lf 10939990040) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11879637135) (lf 116558836432926) (lf 11879637135) (lf 11879637135)) (node (lf 130306155323595) (lf 90169885884436) (lf 130306155323595) (lf 130306155323595)) (lf 1080994217999302828)) (node (node (lf 97316511015049) (lf 13691805772) (lf 97316511015049) (lf 97316511015049)) (node (lf 7852236851) (lf 7600896327959819272246) (lf 7852236851) (lf 7852236851)) (node (lf 132506252353737) (lf 1704016) (lf 132506252353737) (lf 132506252353737)) (lf 2023543)) (node (node (lf 14832607381) (lf 864770301345923088) (lf 14832607381) (lf 14832607381)) (node (lf 105565801365676) (lf 900825486644019264) (lf 105565801365676) (lf 105565801365676)) (node (lf 1810635) (lf 6936777505910978658346) (lf 1810635) (lf 1810635)) (lf 3359007)) (node (node (lf 128104984289447) (lf 8855355973274968883224) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670172896167502018) (lf 123159530176596) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 129757942218856) (lf 16443547845) (lf 16443547845)) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 15772115115) (lf 7527028273677414498334) (lf 15772115115) (lf 15772115115)) (node (lf 57729796874309) (lf 103363220307976) (lf 57729796874309) (lf 57729796874309)) (lf 66527500509225)) (node (node (lf 2885804043) (lf 1144021519011135528) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176328683662) (lf 8265006128515753967656) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 131405666967695) (lf 134151425392676) (lf 131405666967695) (lf 131405666967695)) (lf 9372026984762366017742)) (node (node (lf 10268876947) (lf 5829855753602429288464) (lf 10268876947) (lf 10268876947)) (node (lf 12282290327) (lf 113261912113206) (lf 12282290327) (lf 12282290327)) (node (lf 1098999269854716100) (lf 9002776810074652622884) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 17114816755)) (node (node (lf 352291) (lf 8855446040869469945872) (lf 352291) (lf 352291)) (node (lf 17114341567) (lf 1008911877701107776) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401323098192) (lf 8707718983484380266544) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3211569))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 4094042157) (lf 7527109338470707314718) (lf 4094042157) (lf 4094042157)) (node (lf 114912455598217) (lf 93467615510536) (lf 114912455598217) (lf 114912455598217)) (lf 7449960491)) (node (node (lf 43432789811215) (lf 1144021519950659638) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686289) (lf 116559507521576) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412305) (lf 107763951239216) (lf 53331750412305) (lf 53331750412305)) (lf 132507192074449)) (node (node (lf 12282159251) (lf 8855148803294062952464) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487963) (lf 9371810782835944980538) (lf 33539064487963) (lf 33539064487963)) (node (lf 1630359) (lf 103365099356196) (lf 1630359) (lf 1630359)) (lf 1148555360443678910)) (node (node (lf 1368103) (lf 756688308335345688) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702576) (lf 8855446071655795523656) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 129754318340146) (lf 1925351) (lf 1925351)) (lf 3522881))) (node (node (node (lf 10134610055) (lf 10939924496) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884133) (lf 7822320294045380313118) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 134149948997646) (lf 13758980235) (lf 13758980235)) (lf 132507057873101)) (node (node (lf 1187857) (lf 13422362659) (lf 1187857) (lf 1187857)) (node (lf 132504104607889) (lf 112161729380396) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085573321) (lf 134153036005436) (lf 123709085573321) (lf 123709085573321)) (lf 1126035163149394098)) (node (node (lf 972861642219094152) (lf 9371765723749927010320) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227824150619963546) (lf 1008908579166224442) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564368537) (lf 104464745218086) (lf 14564368537) (lf 14564368537)) (lf 3326221)) (node (node (lf 22542605918217) (lf 102264782405656) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 139651667968076) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 130854635290686) (lf 7852630117) (lf 7852630117)) (lf 3490127))) (node (node (node (lf 110511187370119) (lf 819744752982736926) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040468623) (lf 131951999451166) (lf 16040468623) (lf 16040468623)) (node (lf 130306960662733) (lf 9002812830075578630164) (lf 130306960662733) (lf 130306960662733)) (lf 69826438291535)) (node (node (lf 96766755192968) (lf 116561319755860) (lf 96766755192968) (lf 96766755192968)) (node (lf 4093943829) (lf 837769594302578742) (lf 4093943829) (lf 4093943829)) (node (lf 8855446076609906966728) (lf 1900648) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8121147447)) (node (node (lf 14765490330) (lf 7600959357463881646096) (lf 14765490330) (lf 14765490330)) (node (lf 69823350956091) (lf 8265060184905422045248) (lf 69823350956091) (lf 69823350956091)) (node (lf 1663131) (lf 8707709972986590625834) (lf 1663131) (lf 1663131)) (lf 3522847)) (node (node (lf 97318121808009) (lf 8265069170114444247064) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670172895966150788) (lf 1144030862041350228) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 134156391448686) (lf 7047274535) (lf 7047274535)) (lf 3408225)))) (node (node (node (node (lf 1335435) (lf 3539313) (lf 1335435) (lf 1335435)) (node (lf 33538393350187) (lf 92369580261406) (lf 33538393350187) (lf 33538393350187)) (node (lf 99135754527527676485877828) (lf 127552476479496) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 128108608430249)) (node (node (lf 11476885643) (lf 13087637548) (lf 11476885643) (lf 11476885643)) (node (lf 62125695672361) (lf 7527172394363048755240) (lf 62125695672361) (lf 62125695672361)) (node (lf 1071971074416656526) (lf 96768432144426) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 62129856913489)) (node (node (lf 117108257235077) (lf 8855121781696298680336) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953510041) (lf 1008906380142968886) (lf 12953510041) (lf 12953510041)) (node (lf 1098999269653250196) (lf 7674638258362913259556) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16846250171)) (node (node (lf 1400995) (lf 9664659472) (lf 1400995) (lf 1400995)) (node (lf 140200551866551) (lf 12885884992) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709823844560) (lf 107763951239216) (lf 123709823844560) (lf 123709823844560)) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (node (lf 59927477723173) (lf 837756400163045406) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107668906121) (lf 9002812823478508863496) (lf 128107668906121) (lf 128107668906121)) (lf 15906726059)) (node (node (lf 113809185431691) (lf 12483584058) (lf 113809185431691) (lf 113809185431691)) (node (lf 16174686377) (lf 131952670539816) (lf 16174686377) (lf 16174686377)) (node (lf 44535388905489) (lf 130853695766576) (lf 44535388905489) (lf 44535388905489)) (lf 132507057660081)) (node (node (lf 1253401) (lf 7084306408210998558736) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 900822188109135930) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288981) (lf 114360215797796) (lf 6510288981) (lf 6510288981)) (lf 3252619)) (node (node (lf 88859811120682653817520134) (lf 94568200896536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223011888) (lf 13422755912) (lf 175926223011888) (lf 175926223011888)) (node (lf 1990891) (lf 8707800054874742849596) (lf 1990891) (lf 1990891)) (lf 3227973))) (node (node (node (lf 7305658333200028598407) (lf 878296495538143256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877965025450) (lf 7600977379558972555294) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1679437) (lf 103363622961166) (lf 1679437) (lf 1679437)) (lf 132507057823917)) (node (node (lf 26939175854089) (lf 1144024269602144328) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213631667) (lf 116559775957036) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085573265) (lf 130854635290686) (lf 123709085573265) (lf 123709085573265)) (lf 66528306045013)) (node (node (lf 1269907) (lf 7822257235954015617040) (lf 1269907) (lf 1269907)) (node (lf 4362575931) (lf 131953878499386) (lf 4362575931) (lf 4362575931)) (node (lf 1008925627771322520) (lf 129753513033766) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3457297)) (node (node (lf 57727112241161) (lf 7527172385566955733016) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747322053) (lf 1008919574282502222) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 129755526299716) (lf 6778560549) (lf 6778560549)) (lf 3473749))) (node (node (node (lf 92919001325701) (lf 1008913529518686238) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819193999) (lf 94569274638376) (lf 12819193999) (lf 12819193999)) (node (lf 1062963875027697860) (lf 114359142055956) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16175194347)) (node (node (lf 936845489248256136) (lf 15033720928) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1387172460931465236) (lf 7600923349557583544374) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 8855446076609906933904) (lf 1949806) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 17114783975)) (node (node (lf 1288046537603203086) (lf 109960827043856) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 34638576148511) (lf 9371864829330008408128) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321749) (lf 107763548586026) (lf 6510321749) (lf 6510321749)) (lf 3326245)) (node (node (lf 128104447385737) (lf 116558433779736) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893181639) (lf 1144037459111116896) (lf 13893181639) (lf 13893181639)) (lf 15638257863) (lf 3514795))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560081976655523119240) (lf 10201530392) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8486430125394151096454) (lf 78074452492296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15503777959)) (node (node (lf 6198790635083801870468) (lf 1144021518340046878) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040386703) (lf 9371765736944066543656) (lf 16040386703) (lf 16040386703)) (node (lf 61028331806735) (lf 96768029491236) (lf 61028331806735) (lf 61028331806735)) (lf 17114734831)) (node (node (lf 12013707411) (lf 16107724912) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 9371810780636921724982) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544200349672429617172) (lf 91270471270436) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 1693419988264583272)) (node (node (lf 87421510402190) (lf 112159850332176) (lf 87421510402190) (lf 87421510402190)) (node (lf 12953575611) (lf 113262583201856) (lf 12953575611) (lf 12953575611)) (node (lf 1843421) (lf 134151828045866) (lf 1843421) (lf 1843421)) (lf 3326247))) (node (node (node (lf 73733) (lf 3449251) (lf 73733) (lf 73733)) (node (lf 59926403964965) (lf 7822239229252087496734) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614661) (lf 6493992579054663139336) (lf 114912455614661) (lf 114912455614661)) (lf 1080992019110461640)) (node (node (lf 5167751185) (lf 954870335600754742) (lf 5167751185) (lf 5167751185)) (node (lf 62126769446953) (lf 7600977385056530694184) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750412365) (lf 127554758180906) (lf 53331750412365) (lf 53331750412365)) (lf 62129454063665)) (node (node (lf 3691192343) (lf 6715326490739862650896) (lf 3691192343) (lf 3691192343)) (node (lf 12886392984) (lf 12214796342) (lf 12886392984) (lf 12886392984)) (node (lf 581655) (lf 6936777502612443775012) (lf 581655) (lf 581655)) (lf 1720444884832075838)) (node (node (lf 95119098552453) (lf 7526983234382605828120) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325175) (lf 112163608428616) (lf 17114325175) (lf 17114325175)) (node (lf 876647) (lf 130853695766576) (lf 876647) (lf 876647)) (lf 3359035))) (node (node (node (lf 1006706695) (lf 878301992559493136) (lf 1006706695) (lf 1006706695)) (node (lf 130304007577771) (lf 7600923336363444011038) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769480) (lf 129751499767816) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15772246187)) (node (node (lf 13892722831) (lf 1080971125838446656) (lf 13892722831) (lf 13892722831)) (node (lf 97318390276241) (lf 100067101294636) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750363153) (lf 134152364916786) (lf 53331750363153) (lf 53331750363153)) (lf 1085497268139327664)) (node (node (lf 1261056275853262856) (lf 94567664025616) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 103916399583387) (lf 7822347331036307374138) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120967257) (lf 129753378816036) (lf 8120967257) (lf 8120967257)) (lf 3178761)) (node (node (lf 127004935774343) (lf 9371765728147973521432) (lf 127004935774343) (lf 127004935774343)) (node (lf 106115624304816) (lf 116561923440716) (lf 106115624304816) (lf 106115624304816)) (node (lf 1597603) (lf 129754989428796) (lf 1597603) (lf 1597603)) (lf 3457353))) (node (node (node (lf 40134926016521) (lf 1008913529116033048) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879669903) (lf 8265069173412979130398) (lf 11879669903) (lf 11879669903)) (node (lf 59929625468997) (lf 93468420816916) (lf 59929625468997) (lf 59929625468997)) (lf 8855504637150434525356)) (node (node (lf 5436219409) (lf 1080976073842098252) (lf 5436219409) (lf 5436219409)) (node (lf 8929061901273685835922) (lf 139649520484396) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132506252353741) (lf 127557308317776) (lf 132506252353741) (lf 132506252353741)) (lf 134706416615636)) (node (node (lf 12550660251) (lf 7600923328666862616592) (lf 12550660251) (lf 12550660251)) (node (lf 12953559227) (lf 7822320312737077985344) (lf 12953559227) (lf 12953559227)) (node (lf 614427) (lf 8707655929791062081578) (lf 614427) (lf 614427)) (lf 3473689)) (node (node (lf 10920940892388331929608) (lf 9371846792941266337816) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 125907571875973) (lf 13825409102) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443613413) (lf 129756331606096) (lf 16443613413) (lf 16443613413)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3211631) (lf 1335429) (lf 1335429)) (node (lf 11611234443) (lf 6862945487022662680606) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 93467615510536) (lf 40136939708425) (lf 40136939708425)) (lf 66528037642313)) (node (node (lf 7379454317793767399556) (lf 1008913530189774888) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1071953479747289230) (lf 9371783751342576058408) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 12322920481182758518798) (lf 114360215797796) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 17114718439)) (node (node (lf 1220629) (lf 139651063988344) (lf 1220629) (lf 1220629)) (node (lf 12819292327) (lf 109963377180726) (lf 12819292327) (lf 12819292327)) (node (lf 121510330671253) (lf 8560054952304818077732) (lf 121510330671253) (lf 121510330671253)) (lf 1693419988130267224)) (node (node (lf 855771350710796430) (lf 113259361976336) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115691372703) (lf 954868682172563520) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 8707709976285125509168) (lf 1843297) (lf 1843297)) (lf 3309867))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 33538393350181) (lf 9371765731446508404766) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455614601) (lf 6494001586253917896712) (lf 114912455614601) (lf 114912455614601)) (lf 1080992019110232232)) (node (node (lf 1207006484530020356) (lf 107214598504502) (lf 1207006484530020356) (lf 1207006484530020356)) (node (lf 11216124826914660876304) (lf 113260972589096) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843434569) (lf 1392682) (lf 62127843434569) (lf 62127843434569)) (lf 132507192107241)) (node (node (lf 10268893319) (lf 7526983229984559317008) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 8855301948771138011194) (lf 1531963) (lf 1531963)) (node (lf 2023641) (lf 8560136017098110894116) (lf 2023641) (lf 2023641)) (lf 140204511772862)) (node (node (lf 8412490009117514285188) (lf 86871619387416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 113263120072776) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 9002866889763781591090) (lf 1990885) (lf 1990885)) (lf 3440961))) (node (node (node (lf 10134560903) (lf 1008913528579162128) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511141) (lf 105563719991326) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214667) (lf 96766553096206) (lf 5302214667) (lf 5302214667)) (lf 62129722466349)) (node (node (lf 13892706439) (lf 927851487487967304) (lf 13892706439) (lf 13892706439)) (node (lf 106114751733905) (lf 105564659515436) (lf 106114751733905) (lf 106114751733905)) (node (lf 123709085573325) (lf 114361826410556) (lf 123709085573325) (lf 123709085573325)) (lf 16846348531)) (node (node (lf 119307280490633) (lf 8264961079325340647440) (lf 119307280490633) (lf 119307280490633)) (node (lf 7010609527555859234970) (lf 954865383637680186) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8120901657) (lf 8560081975002093977638) (lf 8120901657) (lf 8120901657)) (lf 3178765)) (node (node (lf 8486322021408760414342) (lf 7822257240352062128152) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 1080976068808933452) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 114361960628286) (lf 7852597349) (lf 7852597349)) (lf 3408207))) (node (node (node (lf 84122371432583) (lf 13087473688) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040468647) (lf 9371900839435329765406) (lf 16040468647) (lf 16040468647)) (node (lf 130305886871749) (lf 6494019607249497178132) (lf 130305886871749) (lf 130305886871749)) (lf 1957999)) (node (node (lf 114908697059465) (lf 1080977171206242382) (lf 114908697059465) (lf 114908697059465)) (node (lf 3422855189) (lf 7822257256844736544822) (lf 3422855189) (lf 3422855189)) (node (lf 123709085524113) (lf 129757942218856) (lf 123709085524113) (lf 123709085524113)) (lf 8121147507)) (node (node (lf 12617728148) (lf 105562780467216) (lf 12617728148) (lf 12617728148)) (node (lf 1564735) (lf 109964048269376) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 97867943788586) (lf 2056413) (lf 2056413)) (lf 3440927)) (node (node (lf 11342766217) (lf 918817894920978456) (lf 11342766217) (lf 11342766217)) (node (lf 7822338331541218279556) (lf 131955623329876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 134155988795496) (lf 16443547813) (lf 16443547813)) (lf 3391835)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 8633913990596238000266) (lf 7600815249972386922526) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120437257) (lf 104462731952136) (lf 44535120437257) (lf 44535120437257)) (lf 108807456308923179341512744)) (node (node (lf 10403045515) (lf 918841537910636588) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 864783495485456424) (lf 1450033) (lf 1450033)) (node (lf 131405532717199) (lf 1343524) (lf 131405532717199) (lf 131405532717199)) (lf 1974385)) (node (node (lf 14295408787) (lf 7084234350616960499728) (lf 14295408787) (lf 14295408787)) (node (lf 16577388711) (lf 116560447045686) (lf 16577388711) (lf 16577388711)) (node (lf 990910679573102740) (lf 93469494558756) (lf 990910679573102740) (lf 990910679573102740)) (lf 17114816747)) (node (node (lf 417827) (lf 123154966773776) (lf 417827) (lf 417827)) (node (lf 140200686117023) (lf 123158187999296) (lf 140200686117023) (lf 140200686117023)) (node (lf 193520556802136) (lf 104465416306736) (lf 193520556802136) (lf 193520556802136)) (lf 3375413))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 59927477755949) (lf 7600896314765679738910) (lf 59927477755949) (lf 59927477755949)) (node (lf 128107668971721) (lf 7010555456314998652936) (lf 128107668971721) (lf 128107668971721)) (lf 16040960235)) (node (node (lf 9961593089371192508422) (lf 1008913531397734458) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174686381) (lf 123156577386536) (lf 16174686381) (lf 16174686381)) (node (lf 62127843434513) (lf 114361021104176) (lf 62127843434513) (lf 62127843434513)) (lf 132507191877809)) (node (node (lf 10671546503) (lf 711647914015047696) (lf 10671546503) (lf 10671546503)) (node (lf 67624059232307) (lf 7527172404258653405242) (lf 67624059232307) (lf 67624059232307)) (node (lf 2023575) (lf 8707718976887310499876) (lf 2023575) (lf 2023575)) (lf 3187075)) (node (node (lf 10846928731713944436742) (lf 92369177608216) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 175926223028284) (lf 123158724870216) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990887) (lf 134152364916786) (lf 1990887) (lf 1990887)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 13087408144) (lf 13355835527) (lf 13355835527)) (node (lf 846773498580123812) (lf 8265042151815214858270) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15772278987) (lf 1163278) (lf 15772278987) (lf 15772278987)) (lf 132507057873069)) (node (node (lf 1140973577) (lf 13423108168) (lf 1140973577) (lf 1140973577)) (node (lf 8855301943827363070096) (lf 9371864818334892130348) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 132505178595529) (lf 1540156) (lf 132505178595529) (lf 132505178595529)) (lf 2007157)) (node (node (lf 1269787) (lf 7084387473004291375120) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 123157785346106) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272265) (lf 107763280150566) (lf 15101272265) (lf 15101272265)) (lf 3162383)) (node (node (lf 57727112241189) (lf 7527136356769936703512) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 8265096221399022469198) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 134153170223166) (lf 7315693637) (lf 7315693637)) (lf 3539279))) (node (node (node (lf 110512261111943) (lf 878301993499017246) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819194023) (lf 10604183582) (lf 12819194023) (lf 12819194023)) (node (lf 130306960629957) (lf 97866467393556) (lf 130306960629957) (lf 130306960629957)) (lf 13503521126143666995278)) (node (node (lf 114358941237384) (lf 14228414548) (lf 114358941237384) (lf 114358941237384)) (node (lf 7852236837) (lf 102266795671606) (lf 7852236837) (lf 7852236837)) (node (lf 8265082710607389065360) (lf 130857722298476) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8523800631)) (node (node (lf 120958896783508) (lf 8265042144118633463824) (lf 120958896783508) (lf 120958896783508)) (node (lf 35738356211743) (lf 8855355995265201438784) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056347) (lf 8781496949281563050026) (lf 2056347) (lf 2056347)) (lf 3178789)) (node (node (lf 128104984289445) (lf 927825094175735832) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630279) (lf 139652204838996) (lf 1630279) (lf 1630279)) (lf 7449927719) (lf 3440993)))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 3288703019) (lf 9371702681051725103134) (lf 3288703019) (lf 3288703019)) (node (lf 99135164195684672269221896) (lf 129751499767816) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 132506789388489)) (node (node (lf 13624500363) (lf 1144021519279570988) (lf 13624500363) (lf 13624500363)) (node (lf 35737416605713) (lf 7600959370658021179432) (lf 35737416605713) (lf 35737416605713)) (node (lf 1071971074416623758) (lf 97867943788586) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 62129856913457)) (node (node (lf 14295408773) (lf 684626316250775568) (lf 14295408773) (lf 14295408773)) (node (lf 12282306713) (lf 123157516910646) (lf 12282306713) (lf 12282306713)) (node (lf 729159) (lf 8560081973902582349860) (lf 729159) (lf 729159)) (lf 1144052310303654074)) (node (node (lf 1466531) (lf 139647641436176) (lf 1466531) (lf 1466531)) (node (lf 12819325087) (lf 139650862661696) (lf 12819325087) (lf 12819325087)) (node (lf 123709823844560) (lf 8707800048277673082928) (lf 123709823844560) (lf 123709823844560)) (lf 3408183))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 7315234853) (lf 102265185058846) (lf 7315234853) (lf 7315234853)) (node (lf 8560262142083443769540) (lf 104462731952136) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16846282987)) (node (node (lf 87420906365063) (lf 12482797626) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953460881) (lf 11275272232) (lf 12953460881) (lf 12953460881)) (node (lf 62128917192781) (lf 134152230699056) (lf 62128917192781) (lf 62128917192781)) (lf 132506789224625)) (node (node (lf 1261021641035644936) (lf 7600815242275805528080) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105016045559987) (lf 109963645616186) (lf 105016045559987) (lf 105016045559987)) (node (lf 5973385289) (lf 8707908128071660404772) (lf 5973385289) (lf 5973385289)) (lf 3293443)) (node (node (lf 12282306727) (lf 7527091320773662916632) (lf 12282306727) (lf 12282306727)) (node (lf 12953575613) (lf 139651399532616) (lf 12953575613) (lf 12953575613)) (node (lf 1925315) (lf 114361826410556) (lf 1925315) (lf 1925315)) (lf 3342661))) (node (node (node (lf 1122313) (lf 819744752580083736) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674276) (lf 8265060166213724373022) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388921925) (lf 104463134605326) (lf 44535388921925) (lf 44535388921925)) (lf 132507057627309)) (node (node (lf 44531361898505) (lf 927853686511222860) (lf 44531361898505) (lf 44531361898505)) (node (lf 837769598262853778) (lf 123156845821996) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132505178595473) (lf 134153170223166) (lf 132505178595473) (lf 132505178595473)) (lf 8121131093)) (node (node (lf 1269899) (lf 8264979093723850162192) (lf 1269899) (lf 1269899)) (node (lf 35738222026797) (lf 12483231802) (lf 35738222026797) (lf 35738222026797)) (node (lf 761931) (lf 134151559610406) (lf 761931) (lf 761931)) (lf 3522833)) (node (node (lf 26940786647049) (lf 7822320290746845429784) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907840344261) (lf 123159127523406) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 130855037943876) (lf 15906709733) (lf 15906709733)) (lf 3490133))) (node (node (node (lf 92919001391241) (lf 1080971123556745246) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040583339) (lf 7379517376979811090472) (lf 16040583339) (lf 16040583339)) (node (lf 1062970472298815690) (lf 127553281785876) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 140203907735783)) (node (node (lf 114361021636744) (lf 15033983072) (lf 114361021636744) (lf 114361021636744)) (node (lf 1387172460931350548) (lf 7822284278442500816950) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 8855446076609772716176) (lf 1998964) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 17114783927)) (node (node (lf 1288063580369010710) (lf 7600977371862391160848) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 69823216705591) (lf 7822347334334842257472) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321741) (lf 114360618450986) (lf 6510321741) (lf 6510321741)) (lf 3162407)) (node (node (lf 11879653513) (lf 9371900836136794882072) (lf 11879653513) (lf 11879653513)) (node (lf 15503794375) (lf 139653010145376) (lf 15503794375) (lf 15503794375)) (lf 15638257831) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p29554 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc1419d879f0f5320cc3d44e8b9d160c123cec8370f391f6e3ed883310461c22779c58b1de51a2e3458f769f030e546704f7f8afa38247bec6df1dc53dee3848e8b9d161e727bccef910411f8e41b87e30a553dde37c86fd0b913dd679383970a6e1cba7b9c2f902853dc678083ba9edf15a47784f6d89da16762ab859c9ed715f436f8edc8f6b1edc3da4f69907a1f4e40c87d29ecf01940a34f658dea38627b1c4f30b4538761d18e1c9ec3152c7afc60f0e193bbe7238eee871f056c1c745938a8a13142c94f5d818a38da777c39906a60d5416e8eee9eb7019460d4f5982720e947034f578192008a7aac4df093d3d4e29284229ea3151426385949e9f14dc7a6c3891c393c3e3d687b3106e1ff43b687fb1e1e05fa7a5ceeb024a1ffc0bf87758f6e1dd27a4c58509d2167a7a3c2f71a513d163b78f43860a1e8641387a09e83050c79fc7f71e7b209c3b24f3b8b0e1462784c3b70e26056478487ac9e73045c0114f379d8e05fa79ac7ad0f6620dc3fe876d0ff605fc799c5630b2d3cc641b879d06093b9e1bc8ee71ded3b0e76188349e5f0e7c70e4ec1873e3b02796c68509313cae1cb81890aee1cba794c12706fa3c92793c3971c0d3c36786876c9e4b15240ac8f239e2e05fa77fc7170e2a172236ac7150da91dce3b98eff07713c861ee851489a71634269845108f53c7e0948ee09e3b177c3324f1b8272381a357c7fd0ff5199e31b86af0ccd3c6608382de9e2f389c0a14f15824a3b82789c3ab011f1a1c399408d811a00240474f118e320db2747c5f90bbe3a3a787c5230b2d19fe345868f0b9119ee33d867f0b913c3641b87f2871f0e3c09c81889e17165c3f98f09906e1db441a8ed48c6304dc318416582ca02e40c34f078b0e05ca76cc5431db11e963db87a49e0b3824781c3b71e031fec77fc7fd0f653bf62a181250226050c3b08763106e20cc3b687db02fe158c2844efb8fe63be641b88349def1bdc1bc87249deb043c0b94ef3823605ca778c6f707061c92777c2150b913bb61cd81391c393bae2a485969dd31c94773c835106e1eb41db4ee5823204540114edf8a8615f476f4ee39c821422770c37302b205fa76fc1131db51f0e3ed88330f853b7629e8edb8a1239047044ed98a12050c76bc7db10661d8a76ace3902fd3b4e1d0872e9da317e43964ecf816a03aa766c7fd0ee53b2e3848ec98ff61ff44154ec7876e3b163b68ec3906e1eb2760c12d1c39069601a81a49d7f154c75ec58b0a2d1dfe2c483dd0a2d1d1e2a781468c0f01ac3bf882f0e8d181630386050a713aee38c8eb98dfe1cba02dc19b0c0e016a75bc82b1d6b1ff43b44e8d8bda3a32759c5df0c513ac62f086288ccf177c3334eaf8bce19aa756c09d0af13aae2de866483db1aec2ef85ff03da18a2754c6351d493a9e02a85389d4b02541054ea382423a862c581749d3f120c3bb4e9d9d0a1dda74dc5e70dc53a662fd85c89d2f10040114e95812602ba749c6970cc53a462a985389d1f1abc3154e8d8a261baa02dc05b039d391601f8e449d1720dc41047398e72001a6fdc5eb0cc911de0cc8dfa88df11dc23785789d13051c3a2c7450ed506c60cc85e503613a1e2f5880b833206c21fac3cd07e91e2e3198651832a194239bc5ef035b06640d64651812611a4328880b0e6e1e2c1054e85905e1dfa3c1c199008217c40d8473d8e7a1e0a31cc6390c7615e2741c16d0af13a063bf882f0f2539fe36686e29cfb1e043c6c8310f1906ce0cc81b29cf7120c3a74e79879a01042f883f08373064c0dc4e77833217940d64483905e1e2a23ec4830ada11f273ac015080204842ad8446901b390c0bb46538ca602bc40687538fe21d4a739c5531ce3162c28c4e6f8ea21ef640f87bc9cdb1b341724e6b812608b405741ab833206aa734c199008217c40d7477b903e1dea733c647013e085a336c5830aa2167a334c6690b5a19b2732c195009606ea3adc75b1cc320dc3b64e5f8d9a1b9a4bac9751cc2397c25d84a5131525d67328e5f12f212a44ba4e659cca2e942558bac9ccb130c25b8ba09cc7067c0ae816105c9398626484bd09622f0a72fc97f130612bc4b94e5d809217d40dd4e5b82be396604f85789caf1bc43868e5587761d0e41288270f5d1d06414882b0e821d0c3e387690846149c0a24e539052394640c87c69c9f155c277859e8c6302fc724462f8c6216ac3174e4d8aa214e2615c1db03a630aa725c12102e139260ad81869c8f1c7438d85c8889305940114443889214b42214e45879a144c2f683f48c8306642f881b28c7f190431f85789c8705740af80229c831fd471fc8330fb538f622c84a08fab1d0c3ea4e3b873e0eac5474e398a521c9271bc3fd08a2133424d4e3589aa38ce1fe849e9c631c643984e2f89c216142ce4e2d88a211e2715c6ff0e321cd414083549c53051c713c76d106e1d82712c7250ee61ff441f4351868e027410b434f86a215dc1a746778be618d433b4e238266058c0c74e218bc2189a70fc35d076d38760b381889c370dc470cc2db0609385e08981449c2b14cc2978e13810a1112708c2db06ba0bf2707c54f0e1138361bb8e049c17055403f83249c1314f42be85969c0f056c0c44e05825205fa701c4cb1c0315242cd4dff8afe13046fec5490b2517062e085ad1bf700f40d94df9820e0b8a6fbc1910349) (ReplayFast.packedGroup 6 0x4e41d28188a1030fe405a907f20a53b763498edca0ff1f14211507d8a9a1b5c28e83d3209f413c20f507b8ae61202816c159205941e60268088a0ef049483ac0b5201941ce1d590718e321cba837c7d30ee141b60898ed8a08f1524823506b9c7e1b7c28250698286419e29487089daf3b5c09f50658aca1c8a831c5690e4941863b08fb19cc23be47b7cf6f1f61417e37f83a70e5d417636f81131f05416e3788722a0b33bc47bc901e8e77111c22183f707a61cec71f8504a0af411475b8fc8a0ab00dc04447c38f861412829c76f0fa24032828d0451d6e407a70bc5431c2d413e2938146a09b1c4c825c6f10e493f7636b8fdc892f18fc24b845aa0930ff424d504782263df222ac45508f541160938146a0870fe424550418b52201281fc5e70cc940f62c38e4e826b04ec09a4f3985a603fc038807b1e7140ee344849c9c8339042824f3988a216342698e4308fe03ec0b8865b017a3ce41f950399df6165a3e5c5071c7e1fd42cb446b87aa141c23587cb0fb93df62be8f7ca06f141c71f87f50b291f1e2c083d50f8e141a3eac7d5103538862f08e21206b16dc37150338266008a818c5ed07e140be7c385048dd7114424c46e58dd616bc372502d8e260df4712502b889a122a7f6c5d31bed3df67be85949dc73b8c2ca410d8266043219bc3370ad53f2e20987e29f8f178c1f84fad9dae050276ec1bf052520de3f688371cea0f4c36b851c9cbb39740a346418082190272ecf3d1cb93a96764859a9ceb183c3874e5d8fee166a715ce6118571fcc2cd48378f8a1fb4307841d0a4a1c32419c44d091120c636f8508905f030c7ca47499dae141a39cc6710911001e0038750805300a4088806b0e721d22413c0370076145a029c0530a7104d609a80228e8315343a04825801239d240fc55b1fd920660ac8fca902314fc7e348098afa3b723c5c22d0f1520061cc8e2a8ffb135c7d641a58bba06923f8c1931d491fbe0ec8c2a8f6f077472e41b7832606da0ddc1930375082e0ca820a87af0f2c1eb43d987960f621edc3cb07b51e6e3db879a8fcb1ff43f24007903e001a3a5c81f0e9516a641885a88e7320c439c47bb90621eea3bcc8310ef11f2e40c87ca8ebb20643ae478990321e223f3c8270fcd1fb641388248fd320cc3f4479990661e622b5c8370ad51e9e41b87a68f571eac40847eb8f5620223dfc7ab0f7d1d663f887588e9b1fc43a64757905e1d5a2d4c8010b5115ae3f6856a8fd31fbc2b5452b8fd214aa3f3c7e70a551f963f5852a8e771f9429540078e76001a814c6f11f2f1c4c0ac8f96837b064c0de50278bc21b8a812c01b05c93c862a985891e41408e0ad9021825a062280fc6f51c1d3f562ad8fd49fa7135c7e94f19833e3c62754c1951d5139b60cf8e6c87db0f341f643f3879a0fca1a8c19d06a106be0cc81ae839f066c0e7445b87a2116a1f7c3cd07dd0fc61e683f0880f0f3c2034217833a085a172c19f05c90b9e0cf82e685c7067c17142df833e0b7a170c19f05c137e60cf8df89f2b0e6c7ca46d58df21b52733c19d1ccd38be2ab8e2e9f8f12f47e3501d8b0e3d8a80dc5871ed940660878170a02f056c80ac139074a063a809c57d1db1404609281130285403e2c68170a01b05f4805c5670915402600a8120a00f15240a38f3f1bf940162a48e0920073a243ff4f25824a3c92800c0c31fff059c1cf818a9ffb3de43844ffb87523c6a7fcc5b70c513b4637e8ed09fef044c7df4ff58de23e42210c61508413fce1fe85389fd3049c76c4ed38bca18aa3fdc7191da51f1e3e1841c8ecb3bac3fd87f70ffa209c41587651f791da67c3870e884301a42a78fe90a5214940a387670ed220643fe87c7105610843878ff187a61b5c28a40bf903214943e38422817302e405f80229f7b153c03486151f793fbe0968e1c9fdb13c404081550a6a111a7f5c6f50e113fa62a786151fca1c342938829105620643fe87c70ed210847f3c13f07a6043c28b4fe58a9e01a430a8fe3828e3adc3864fe1824a05fa7efc10f027d3b0e76183ba9fbb043c28c476d8a461db23e2c8270f893f6e79f813e9fb33ea40a34fd78a9a051a7decfbd028d3f56096808102a93f4e3448fc09f1b1c4c7c64fd18e1a208441ac837106a1c927e7cec90e193f36389837f0dee1c92785cf0b0a4614847124fcb8a8e1c4c1c08f0a9f931bd43864fc78c2a019c1ea84249f8b0eac0c44fc382921f027e0c0d11c653eae7d583bc9f7f1b7c76c476d87761eb43d78837104e1db4412817f1f7b14a43864fbb87aa376a7dcc3f908453ede16180fa8e7f001c3f8873e9f6b04940a140fd810213c407e4fb380c6051a7d8c3831c093ebe0aa813106493eb61fe8f2c8fbf39443b347cd8ffa1f7a3afc7b70ebd052641b87cc827f0524291813e8ed71dac24687b70fad3eae0a18fa99e7a1eba7d3c6150a96019c1fc84b108453e963ff8fa38f6a0ef240bc819102d0ec667083b119ad3e8626b8e329f3f049c18381dd028d3e761b981251f370edc7628ee09f331a4c71a4f97870238927c1c54f1f053e5609c8167031d3e4e22885789ee73dcc3844f918a8e382436f8eca9ea73d4c3824e259c4a05fa7c7c56f0ae20d4a75dc39d1d753e3637883751dd13e2e0bf8f899d8a0eea7c3ce3f104501be03c806f00453e1636f87089f07050c75b8e0e8f3f)) (q (ReplayFast.packedGroup 6 0x14bc2988f2b14ee0df41ca8cc4881f3fa4190831b081e446a4e3c2db198d103e207858f06363fa4190810f227215044e889c715ee275409386df212a10342c09145167d271e4e389d18dea1bc459549c7a2661b7c2a090950e121584410879d1df243840ad89c7165629ec16d812706fa0c124e3c7251f9a0e04516440f86363fa4190810f081e1c2c57786f52272448c5ab440f86360c840878fe9081e056c3859139138e2ffc36f87132121271e2be917322d5103e20791612272455c7c889d1163e40b45ff440f938e103c5948b1c881f103c1bf83831479271e4ff870b13f62c644e38a2f164215f40928fbe93ff1bd48c38a271f2227fa513ca2716b1461e37a837f070627447c88a3893f71bc44fd8aeea307460c1188225047635828c1d1831a3208a46845183843e08d4685517d843608cc1178d748447088c1138d8ea01300248045177807a41662f781b29e4b056c0ba4b538016006c0904b2995ea2ca4515838122ed2bbe57c86f115dd28a61c08f2493ff2c645a98a6f1e5227fa513c37d14e527ee1c08a2693a3457c4fd8af113a22d2c51d8b590dbe45f482c470b8a8e27ea206c40d0fb21f8471f87e30e8a208c0a284130e15289e5149123144d2bbe578912315dd458637a916122be1bc457c8f25145d3c8e1fc87c697fb0494791450b807e0fd2207cbfd23062d82206c50b081e05143b087450fc620b4206440f881e10643f188210e15422e032908aa30b15842cb518394f23ca450449fb8a82153c4fd45fd8b021422216c437085a14e22fdc5fd0bf614e28c0c49b051212627c3c5811f0e1422609c06505b6304a8bec561212945de57a8a2b1e4a270a661c4cd08f50ba666182e8a2cf049c36f9012a2471b7c8ae4f47a2461652661ccc305da3d1a4aac6f10dea25528aec57d212945260938f649fd3459c8ae832106ce0584087831b02ea15ec2c3858d22ee1bc47f485471f22165c4fe8b170fee049c8a451699e8237fa66ac12702850ba666a82e9198d459e18d915d22ce29dc602917d164d459e1b38161021e0e240c4812302ea15ec8b38bf30a8645a48bfc1431e7e165a8bec3670dee04a41c190f7060a335c17683870dca337a8bdc54122f31b7c2c09094a2ef2fdc5ea8b2b0a8245d62c091738dbe1bd484a517187aa141a8b7cffd0e4945b637886f5163145ae2a08b2b0dbe1bc484a51698b0e2fea8b3c321140d459638491639d9216528b0c6f10dea271a8afc6f10dea2c828aec367063637e61c58df8a2b71b4439751598a9e1fb479e870d0a52050a8abca6d145a42b45384df98e32449c39786d11bf145563668df89fd32fb45018b1f0dbe3fa28a8c06518410ba61748c9499874544661515389b6168a8a8c2f11915453e2b185611c4945362c385a0a29708341aa513b8b1a05d23d2c7a51081446e89d8a06a1c3424459590e1141542462a086f1212a1c242be85811042208c4158ef91c7e3ad4392850b1df244cc88d8fcd2122049c8a287e3081e2cfa88dc36f15ee2c7c58983811c5e28b458781890246446c0a251499e7a050a8a3c4e70b4545165ab8e2f1689450e2ab85a0a2831b7c4fe513f8b420efc2988188a27b10646725133938a281c50589d50dea150436f9132a2772c9c6028b5f1e873f341bf812705b61bdc7a1513993fa2c5c5fb8bf316a244de09391358dea3f341bf82db1e873d0c41d478d8f1a1e52899cffd1f9944c61df8c78a25f0ff426b8446a25b132c2cc512b86ee04a479a83b6a253139407c512782c243aa879d0f30b2d44961f2811f1d7d448e41a87f2a243018c09f511f80160222235c53f08d5447604c8022a237103c3f1511984f61cd26fdc63d1bf5445e1c886ff011d4456837848ea2270e2c888c6870e61443e7d887f2a21b0c143ce8760881b1034385510b871644263438e30a20f0f4c23d51058afa1652786cf0d1c11440e1ca86930e65415e032860f20ad44060e48022a1ff3bfc39650fd9c1243ee1be90f982b21fcc7308e04a1ef1e8c3d08ecd1edf20ec7b74f0b82b20e043898f0aa1eb1bc4384461d8c3a188c2e450f39d92407a878c3950e5d401e0319006a1df1a4c14950ed84ea1262875c71906a543a603190c510563ad40a350a1816a428424650e7842a0d52872c0b502f9438e1c88eff0e5d424e0ac9092a1c31bd4093905ca1bf1efc3be50dd8bd20fc286dc66919a5101e2038538a05b04a481650d9816a410a86bc5051f0e1c1286ac7e51055429e853817ca1a71dd441650d18d5e165a867c6cb0dc543363f68708a1971c6439a50c987fa1262863c12f02a94316308870ea18711342b550c18aea11fa85fc5ed07e542f605a8180a1770fe441950378afa14f425c83d5206d42e61f985e908fd42de0c790b581920334011503b89a2114481d507587f241d2716c4d11c593d4e03386151ea53d563448f5482cb04b40b286311dc942ce24780dd0d5542c622884a0a15f17c41fa50ad8dea3e42855c12d1c9142a63e987f8a14f149c24547698ed21422852c37d02b23812851c671091e123429390a18ace05f284fc36f0e5d42763378734a1370df47b250998a7a043c7be50978a6612823b5c125016a1dac0a150958fb61422849c3811fc142460938144a11f1a2424c508d89123da4391508b824a02d40a090899e7a414a843c58702e9421629b8188a107) (ReplayFast.packedGroup 6 0x3b8e29e8ee2a38f08946bc4d459a5a08c46c64d23847e342a3cdc2cf06510bfe3f0879b05fd345668a8d450442348a8e2c2f11905470e69282391a8d470619c8cae9a03077468051bf8a8e18447e78596a37b07d40d551bb8bd606b24f6c5830aa2168248ec91d0982132c4f6491d923a12fc48c51b98a8e165a8dbc55f0b2946d61b7917ea36714c48d8c3931c0d46be2bf8594a35b0e5c05c51ab8afe12fc2ca51a98c6245828d3c0dd18ad46962a484c700ca166c79f9044a347410430b51a1807a14728cfc03d0082145a8cec58b0a29453e09486f50a8e0e0c8a7910fa21e165a8cdc16102ed4666251859a9fbb1fb479e8fdc9d4b151c2628ea51ebd465e0c98197060d465608791938b1627ea8c8d1910edd10962a7860f00ca051c3ef8424a3230fe43f34e318d2638c28c7c54f0285415e2a79056a31b05840ba4fdd8a9e3f7480f518b8aca12227eecfdd0285456e3668e9a9eaf0b84369915a826f404c8a38e0702b6062c08f81371ead462637185ed0a2d461e2b7857106a93de63848f790e4545fe34387330e6214bc37e856f0a2e14642f68efea2e71164011516d893e127429a8575031d1dfe2a9877e882310443f141798b16047c0bc516b80e2459e06080f48173404c05c51619c863a8205cc0b90893404c0c6818b026e11228abcf770e65454605d80c10045451e2c5815b02e145160af815d227f01ec038802282df05bc2b88178a2730df46eb513389ca03fa891ceff0d171cbc3458730a237135c34286c48efb185c3f5877ca22b1c4c7a350e18a6214d42224f0d9e1a3812848c5d31bee3a740dd42cfa1220b3c7dfc6e50e171b7c67f42fd8de24572167c32105fa42447df82cf06364384385911507160e5c58b8a6d139e2d4288ad16d077e27f458b9139024e27ec2bd909b19ad438618d8b17212243841b38b51139e0b6c536901305be3322870c2b9078d43561b3816102dd426e2cb87f70fda3cf47b9509197e60c848488a069db715f476d50919f7e15f429e831b02262c9c093917e9f7f0bf47df8bfaa117437c1eb508589e203fa086c1630219362610d8d88a0670df40948cc502b21e8c76681849f7f3efc19082fd14053efe17e82cf1f7e2fb2809c1331c0d3efe36f8fbe9fd3056c0b94fbf82261b946344ecb9d96165a7bfc61700d61d344034f4f8e323d3c3974f75892a13ea795c44d0919273e66289cf21493c8e106834e9e2f15cc398416982d20b8a789c13720651ce625d844d07f21ce26d9c0c30315188e2c2862293bf15042a589de9b5f0e1c1e34dad8726030c0c64b1d963a168429785311e55304e86a870c963b15c42b78397210a0e5c397495d8d0e1b023f2c585228d1e5e728852a8c4713a42d1440f80be110217ec31b06420b3c3118b1d12ba103c2a086f51826161c4fd86df05b61f9408981270dca0bf420687970f3a3d941be914314b51f9636f840f0a821bd43f285811b5a0f543edc7db0a093316094909a8fcb161c2d185411826331437a89af13e204a41be84cf1eca27e43d183f90fc936b62c38cc5a2862792207c58713f61b9436f840f13a9257631182cf0b0e27ec18d895d16a2161c60989fb02f2161c7b183bf06d6168c27484dd198a0b8416f85bd0da6006c0ae845b0af1331633482db14da2b745f78bc706fa193c6d6495d859e304c536862302522c7437a82cf0b0e27ec8a1895d198a2ce24e7cecd0f4525762c385a10a76168c251862302522c7416789fb064236bc4e7895d00ca41143b08e61029241d45a3915320ae2d326d7c62302522c7437a8cc585b605641be83050f463b347024b1d97e60c841678b1d0c4531d688a8184963b304c2c389fb140e044c2a18b5f163a29da17ecc7505fa0b7c1ad8c3d82ba05ca311c31b164e0c6c3118b169827161c0ad913f02e527ee0b0836702e5188e36f82cf06420c6c37289c5081f044c63442cf859e0c6c19089fb081e2c5c385810f1efe2c7a207c32113f61c2c311840f0dca0c6c7f48f19021e304c61e8bed16a23ca44fe4c3d864230f45ab86df05b60df41ca8dae987b15f409486df0a121f643ce901321362752609ca6d14e2459c4d749c78dca33fa167c3210b0e168429d91430c4627ec372900906363fa478c810f059e415461e89c713aa3c5c4e249c7938e2c5c58789530dbe45424e3c9c716a22ecc6098992938f1bd409286df081a271c59f4c3d945a28fc52d89af127229b416d80650dbe30f2167c3210b0e168429d85a30946450c31189fb0dca0c6c7f48f19021e0b3c7b184e909ba3c4c7918cc514c6296c53a8a6d1b6629aa791c9d51e2f45044e34f13962e2c8c5878b13162a36ce3078f22998b049408786f5198a2cfc5a886df0819331637a8125021e056416d837d060a1e8c75a8ecd028a061402f8b29816603d2590c395078d2c760ac837d163304a478b8e0495df0fe48454a27842e0a044bac7170e69188e1908fe9081e0e5c0ad818b1e4e14dc0998121007a00fc01b8011001e14c4372831b1e323dd42b78f250b420f1439985730ade03440618f130d1e0a1c77f82070c46177c27e848112ea37ac6d982f11a7927fe3bd875093f7103c372832106363fa478c810f16be2c9c50382db13f62fec7948a771e4e04cc090803d05d20f141b58d8b1a5208c457249fb86362c9c7f48b5f05b6103c78c85870b42))) (q (q (ReplayFast.packedGroup 6 0x45c08f80229ee7153c41087611ee520d6378837b07763e2c3d6856910694a761bd929ba09615a47f0529986ea3b0c9294e2786e6049490b8e270e8d4a5e7308ef9030215a482552958c9e2d72949c54f0e1936662348d989fc7153c7f152918a9616041ea86df21ad423622683f921194a3e30d86211dfd4a3634383a705254a2e69082231acd4a261d0871920614a1e36f8b90a06305841b4914a9ef7057c0ba4da3842e16b40d94d9b879e14e26bdc5411ef534568e38555206249c2119c52f0a6e1bfc705421b9a2a35ec119821b1b0535ee6d182271ad10bfe17f85fc9acb359411c821f1af535966cd822d1ac94a16097805c9573156c0408fae88b315bc2bb81708143057c22c80a095432a8455c86f10fb5490e04092431ae149661b99258a507111c22085e307e94a062ad8155010a0c9293fd27f1d213e162a08f84a4ff156c8e3811b0856055293ec4c3097e12a44c4527b90721ea419d47e98b021fa23e1c7c308391c1e38385210e1d49e634490c89e571bc433887291ed23caa817c5810a82183c1ea8f7ba05e1c3a71ec6f51ef6331203cd1c724e201e48184877819638f243ac87510ee008a93bc37306ee252293ac883110a008a939c12f00ea05523edc54b0b020f5436f87daa4e3046c738526f96ae44d458f5049818e1364824526d8d1238ca846c6f10e2619c4846526b86be0a841da52698dfe1be417152678aae499626a859ea2f3153c0899178a13b0fe4226858107aa10743e081490ad61224388909ca4c7137492f92618a5a167a92fc0c70d26127a729c51924461b5c1e9870f1ca61072842c2c32109497633884a90d51496e2c09170a4b30dc41ba8a2ea10b020c842516b857645aa17ec54705f9289e04c8a26a4af153c7d950518a9e414292ac54f21893d7e2a28f5e8f8f14fc3e34e758a8a39d2518c379146147be10f91ee975b2e845d651e589664792771c57d1dc51df631e877c9e9f0e8c7a742238436088a7e4c54f1f9148962a79044a37b161c91249df807246f222ac54f13bd06962c68454832306440d24f4d825a3d32911c5512445494e389837520954946338918b0e4d493e3b98180a2e7127c24e840522e549362c984c50ff2205c356524b8c5e13fc67347318dfa1be477f867b0e61125e2bc809b092d48c61e685c30b62162c9185249889a47a208ec713023936ce0ad8db2a3db056c8f644f581f603d404184f4a46f0f341e785b90b62154c91b524785960982922c89d11da193c48352438b7216c43168c250c51490636f88f8a47f16fc2d8923b0cca48f61e683d10b1a13ac23d523b8b1a3df28e3c58b238d48e62a885830a2948de21f8441010618a291ac5850b4148ce1e685c30b621554918c6e30a2948be38f857891eb14fc2a588f49efb0f341e8848091e7151c47988e71efa40dc2518d4f11a1472e2a38f7ca22b1bc488a4d0589ca11ea61cc1f5035d30c62bf91ca984b13c46a747ef984a30e43f78d0503be30c26b8c3cd079e156c2224d0d9ae23432916c3811da948ae294817e86930d242bc4d899b12349a709c55b079a0f3c3128e12a4530f3c85ec6ff2451237e1c090bc919f237c25384b9119d237e46f84ad1199471e2aa91c69a9f0f341e780810ab6110268fc4f1010d30e66128c391a3e07546a75229826214e2913c1b3058a202a05ec0bd08b2126a912c4dd0b45488e2c18516a443161c8fa4f4b8ac215a47a5521f897a2da233ec6830cfa172290ec19f033a0d5a3dbc1930f6d486e7d28e08a43310242f9521782b23f8290ac5e503fa00e40d7478d843e1e32909c28b0c061a52880c051009a0a3a59ac20f2201294659a8a5095d30e04574478b8bae1e2a908c63304153f8e0928fe28cef121c33b502d8dee40b219bc40909e90cd619a8336a41f0dec1bc8375144548364ff80a8a4170e0454d520986ea287a518c38306fe28c2903c04923fd2cd61be8b34a40b18cc8f747958ef21e541575203809206f2900c63504152a3e1bd8a8ea3ff17dc0dd51fd8cb217228fdc5f5037547e62cc859b0abe147c24551058a7a44128fbc04d01a53a7e74f820aa3eb15642d040ab80660f5c73780aaa3e700ac6fb477d8bd6092c33545f38be61df23c6c0930f191df62e9877d23e300c46fb478d8c6a0abc3c6820aa3df024c10551ed872636ca8f5c5591e9147a61fc84ad0915238647188e10045479e0688f94975b2eb45d284ad178547868f08bcb097e12ec5db4ba1897e2e828f2c4a9095e2e8a5d0c4b3098a2e825d6c4a709722eb28f1c6370cc5478625f84c5174d1a0634084030931477e2c4845109a2196c1f48478820b15142568594812f041404b8022a3bb15142cd51db8b1a05da08ec4b30ce2047439185210a4a16548548488823b20f441f87d30d5e122428f859480f3155403c811d02a9476608d91d78b1605c28eacf030b2d474e68c823f1b1d33de67b8cbd0d4633c27bcc6f11ef1471e08d8516985f0b541e34c278812189a612cc2703c2076c0f28c24984f309c0f181d7185d34068e391d31b21309e6808c26a3a708ec69251c7846a08c469a408b806e022a6bcd1c71a2e08ec6bc51c78452471c69a4d71845208946964d0d9ae208ec68651d1820e0b9a8e7c23b192d348e8e7822d1a45473e69882251ae94736114823b1a21472e2a384bf22c9472600b80191eed) (ReplayFast.packedGroup 6 0x2cfa1c2d2b50fe639842bf8b0b0b1627ec462858b13f62bdc45988b1236a485a05ec385017a26ba4a8c7ed1f0902f61c28a2d12a244942a98e731d7e0f341f18b01164a13c436b85470afe1b8c53d80bd0de229ac38484a722c52c964a88e731d7e0f341f18b010dae151c2bf8ecb0a8e15fc49d84c11bfe1fdc3f687090a52401c18d8a1e96032c94371495192a229b48bc86f114f525461c886ff0e6629b43429047094e29aa22fca6d160224e21c2c38509e22d347a6845f224a154c7398ebf23260f341f189510a8e15fc4ea86e314160e0438980bd0de23d1c25389f892a30e4437f8733164a21b433d40bd8df6171405e445fa1aa2cbc50586f10a8e15fc4ea89fd228205641c0871312a23d1c41c8e3f08be1fa2597c721165d3d3627882d50a8e049495a87f71e7a051c02f80fe9e4f19e45fb4b4d961639cc75f919307c62d344e24b8d870225425a6c57f256a1fcc7308af7118a1b8c86792170df2427a585c9c50cf22c5a4e0c1130dbe17f21c2c57f13822c2c2a98e731d7e0f341f18385169a27543718819164a282a5a6c6d70a8e049495a87f30fee39840a487ed1e7a051c384870700be1494378860b225e1b8c592899f17d2130483b4b258df617142db90e2870b0d9c0b0838525792c2e4e08b0b164a15fc5978f0b13a92cd626b926c965f445c5054b259d7627f47fa8a0a88bf117c2824b0b9382151c09292b50fee3cf47fb81471326018c18d8ab495db151c38449c19616271475f83e31ce615fc4e083670dc6433c46286c921e127062a98e731d7e0f8c1e686d70afe151c2cb87f31cc22c6c5769093242e0dbc45889c116551cc6398808e9637162c8cd4aed824a15fc2a385970fee3cf43f687f3029239844a484c1028e1c24383805f0a4a182c897907715d92c2e4e28953162e2c06260904695e7195c2e449c18e6226461ca808e92ab15bc88949518de2412c95b871313a923ce1498b35052123be4ea881914151b0e30f86c308ae19aa463c38b20e1231657b8a2d10322caa455c4d724f102e67cf80b9115623145c988c711de043c08d8165171a4b344b548ef8a8e15fc811815b11de16543fb87ed13822c0437a8f8523b22e32477c4b909822dac7ea896a915704b41c78f4d1e4e22ac37a8951021e046c477917b17d523be08d810f0dea408c1b7812d1c9211742bf854713222bcc26084a712aa23cc06288ef02c92bce2a385951e8e1fd43898e3f169925465fc88ab0dea056c4a891d917761f6c5f749518a8e15fc0968f271e9a408c1b78fd516ba300c4cd8713115b13047a348ab825a3c9c7a6838f20460dbc58d88ab115a2bcc592857f0a8e1bc43898f4709721304585895102ca3f524e0ceed13822cba05ccf9f01722e625cdc4a7170527062a3836f075244545cd40b993822fe48d692d125a64b6c1b38bef177628144838905226e047c8d283970172266a96dd1ad17de4b562c58f24a26f2814601913716b94b4696a91ad8a8e15fc5dd91a98dbe39024e0cbf90a8e4b444e0810f25a646a41b38bef140a241c4828b5d224a049c96c9135133646b460151a98a8e4b6c5f78907120a266c89291a8a5b7043c50292d9824e45a24e0d2d113821b5c7398beea5a31b7c4e0c5470afe4b4496a810f13821bd4384882b0d5e46bc26091ed133527061c789c125af151c2cb87f70fda3cf483452d5a28e2fba969c38f16454b46280838f0f353e7e7cf8b98a59f0c7c55c52cd8982472a965c4c119d54b262f4850aa58f046c0b752c587aa3762720c4b907aa39042ca52c3a4e6390a765c6f11d9502f61fe8ff3017a04d2960c5ef0dc54afe1a7830d051945d634987350ae6127425083fd09fd25d68f189750cc5396638c8e5906a93e7e5fc8a751f3e281418e857f16461bd42a385970fe639848528b5d06ce05847798f9117dd3e7e5fc85470afe117409292b50fe61fdc730879d0fda3cf47cf8b230cf23ed40a38bef021e017c8c98b5d1e16056490b8c0302fa0dbc059917513360afc07a5175816604948ba52bda19e1b8c16e8352a2eb495c05a8abd17ca43be0df82b921dd3e7e09285470dea453c80f8fc9214a48947da8c030dae182c2e78b5d00be043c1b3838b224e0b647cf8307157a06d42fa87b70f0e0ae43f582070c2e0b3c204858b17e339e428e4991964a45d45f84955932225548bd4979897225e25a6c83116994aee36b92b98aaa49c295bcf4b0e494ad62bf8eeaa56715fc7da92b19e7e3baa957c57f1031496608d8d15104e0552907c2a105563e2694489469caf058457cc36902e929061ae8f8c901f0a841dd4789824a3e5a3b6c6df205d1bce1bb837315f11bbe9079259148119e68bc85291fed19367c481828b530dec41a85231cad07a60ac83730eda4a8a0f3ca8d098604942a780630c2243a492b8fe30ec21d9c29286f30dde39840a48789102e41dc0f381e90d5a1aac0c985db0c9a19e445f85a9101d4ab622680b502fa41bc24552ab854e0a8453e52a986ba3e727b9c1250de20dec7b9929d9cc23be494e52a786c60a7c1de52a586f63cdc2b48ee89de3049c0a18b190ec215a477c8ef0a54705641b98f8a8a2f4a2437f83a70e6a0a3414992a3041e033c94f85190a2e17b486752a38dfe0e9c39a828d05261c5410780d3002a04ec950c2e506313dce3d68f73076d3fde2c08ff6a53f)) (q (ReplayFast.packedGroup 6 0x161c80d85a3011a1afc7b1d2df25a64b444be4daf85721f3e6d78f630b0e28144fe89212036454c2a085810b4627944fc84a307aa113405a83f9091641ac3e74f638b0e3d8c50252d180c6308a6d7d26f059e4b6c96892e106ce36ba970c6f122f204947cb8b50a5bf250455192dd80ca308a96dd26f059e161c8a1808d25b62af431792d317754b6e88b879aa5a718540348c44a5a3267c6018ac12036018c93cc08d184549be16785871ec640f45f78abd177616041ea86150dbe35ea7e8c6f10e260e047e84f878dbe044c7c390c4a4ab101401150f7a1ee0e0c182524b8e1220847308ef920c63f82923c03d185d489e05e8a0323c319e45f640bd93da02f28d6c9d11f2e46a64e78b2aa2df16b42d7871e9597041c1724975939e2c7a05ec3af02f602f434b8acb0dae162c22e8975078a0afc4cb84c319da335c27f8553224a14541f182f7244e325a4baca03075e05ec05e858b08ba25d44cb84c322de0c6c58f89cf1f8e2d5a8b7c9970d2e2adc30882a900c6492c65c8cb7087630424bac58b1f8e280c092854f075e05ec05e8b5721c645bc5ff88ff11fa05e48b0801516ae25d48d6832910160e4437f813b0b5e0b948d451ad863607e458f80f5016640ca4bac8ff11fa05e48b080150d2e162c22e91ad248e25d48b58328a35b2d5c34b845d0cd22b7c32783611a6208c46c7516f96ae1bc43898381209620ec3f6870d0c222adc18d926ea1c71a5c22e836b077e4acc56f864f1ba636941be829d21c52b2e4f68aca9f8f0d9c8c64e219f8e388491c4acb95960ebc0bd80bd0d2e162c22e8e570cd249e2565cacb075e05ec05e845d22de4b44087811f11fe23f45018b5722c246b48698b1ea35b0c6c37f813b156e4b3492a8bb723c246b2968c69708ba0dac1e292b315be193c6d28df3046245dc8e152cd88023a4295ec63d042d4ade0cc819d04ad438e8718b1ea5670dac3344acb875e05ec05e8acb161649e656f926d8c9e33ea565cb0b075e05ec05e869708ba19a2545cacb1516193c0d1829d1a4145be5018b5717fe153c3788713070245ba869d01f21a642928dac60f1bc946b6034861e9d7315dc75c5119a23217a42bc871d0cc53f1e2198fc6a353072418c4975872219a41b582cb12e9469e5a6882aa337153c09290e8a31307ac14651198bd218ec33149758dfe19a46fc89751ef60b942d885b30bd605d409a82570aee446418c517f8d26432a8b1c5b50cc544de01e8120a263308c8d38cc08d971b2c38f4f83824a3e0a0e0c1c1040d446e2d685bd0dc5444e05a848aa21737e474d4eb987223ae2879c2510cd143c609290e4a1ab1bfc399428b837e0a2a6fcc5af0b7a198a5d8c5410a962ec2477c04d01764a7a30fc6150e8102f605e861f11de43540878ecb060237e48a78a0aa1ab02f430f88ef021e3b2c4e789d49de3129c8d74ecb82524ad479f918e91df280c05c80bd0c3e043c2a78ecb221623bc5ff4df986ce37e2765c61f017a043c094918f0ec239848528b56985f17ac0d948ef87063bc230fc0bd1d96187c47789c487170d9c1c58c2e91df02e405e8ecb0c3e23bc087857f21aa1bc40b083670a8e0c6c8bd89fd0b16165c3fb87ed0e121c3436b886f10da26dc30a861913c9435675d8a0a9c67031c71948ef8c3e445c2bf88ee9ddf031c07d461f8a8e043c9594619a1aa187c30c8eee9d97280c05c8ecb221602e405e8ecb17fe2c7c37881250a9e043c0a18f830e8a1b5c416870d0c1643c48bc8beca1e323f447f816106ce162c86a8bb71fca438e18d8ab6a1ab154c28a83e31dde1c041ff81cb0d061822765cecb222e2c7a83bc5ef10152d3675a8fb4817b02f45388b4d017a02e483b8f6497e3162c7398bf0a0ef280c885854f02521bd45ff83831de243dc7b783050fda0bcc80f4f6f8ede3dba838c76f1fab3cf492b4f9f880a12827b2c9cf16ad2d3605e8b4d14e13d362c58578969b02f450180bd01722d3458f4ecb97fe2d5c5c6c6f10f112d3688b816f0a9e0d6c1b38bff16ae1bc438981590702412c41c883b0f521fb419d870905e644c2592c3f925592c06106828c8d87162c342d1891ce1117e04c8292870b033c01140bd817202f41c289af0dea151c2bf812708be45e459286850b2a1fcc3ce8ef91106221451f8a6d0d8646d47b246858972296a22fc6f508be2c2c8bc8b250d0a407c36b8e7314d91a1627882d50a8e1174410882b1df21abc8d784a70d0a1b0a22fc54708be39cc36b8b00870b02f405c8b4d0a8e15fc2cb83850fe61e7466289d495db1bd45764b4d969a151c95a87f71e7a48943f68fc90dea04a43f98e610afe443c7e58bbf214a442c59f4b4da56a1fdc3f6901f0dae0c04739879a965f162c28e46c3947e3f3453d468594d61a143fe86c322352c062bf90f2870b151c2bf910b221e282a05ec385017202f42a3857f145a296c25c85950fe61fdc0a487ed160229ec378870d0c2a0c6c50e4b25a32629b2580c3910dfe1ccc3378685217629aa17ac2f51a790e1605c80bd0a8e15fc1c289c51602162c4fd89e5097216543f98ef913aa2c945c68a0a964b21b4437839122fd2c2e1b5816e960327944fe88c58a8e15fc8d44385817202f42bf92b50fe639841c28b012326445c46287651616424c18d8a8c96170c6c5604b018cf215fc18d8ab50eca2eca462cbbf2126) (ReplayFast.packedGroup 6 0x2d494b87ad254e0eec1db89bd052e0d6c176820d20d618644e2812921ed41ae73c906b07e11d9e91381e714160dec378928d12424a444ea876713f2113405a929710421c24291851f1e0f060c837922e8ecf282c378816110da21bc78391730ece3f8c4e2929b86b604a49524f0786f61bc4436886f13ca152c384882d0f6a0edc8b9835b1e0d4a464e78a41138a436c505528da51a079c4f69140a51b079c81e89e5203a281481789ed13f949be3088706a4db1bd41bb8e559caa1c2272cc7191cb20d54323c64708b5499615583bca49714a4866522f8956122a8b9c117023e136c3449173019e032c94f50d9897a113486c522783ce276a911c35b02e945c63078fc8a2c73aec19341e783ce0c9a884c3a12211145e2a88f3a83cf079c75d85169d2f0f3c74b514382c2161c739922322363a2c1f185c9219e1b342bc83590426116a886c2a1218b0d8c1de4ff188261f9a28bcff10a2d41ae2f482589fe327b47b98f269fc705847834eb78b02183c8b887c71c7e14944118f608a2f079c28b8e5382c2421a710c6f11fc5145e0f385170d2e0da422e8daf8cd249b456748338aae4532387c6d71ce64a1a28bc1e706d22b3c28b901d1731145e053896e89131bc4952441d8fda1f143878ff10839079e244910d2552230445e8721024a153c2c3817b0f9e19e457b8b510dfe15444198961074e023c5ae82ab0986079c21281bf167e43145a4844d1b5e463c3b58f3d0cde1ebc9538acd0562145a6d7c10f1b5d20ce33c8b510aa2230445e81250a9e161c22e903d203a2cfc3368b5d20d6108425184dd0c1e2a345a483f91ca6043c08b811f22b238843e8905319de20cc059864f0cde3adc566513992fa0aac5dd510d89124aa47b98b62a1c71bfc1d38734a1bb019405a83f921121d1a86dc6ff074e023a857c54f0de20dec9254767a24a154491883fd0d1221dc71a8135019e393494f86fb244639cc1f186e2817f3f8c05f8766964b06fc15e928c891304942a78587164a2ccc0ac867917221544244896f215e2dbc7b68b99098643145c380b5255a05f4292876f1e7a1fb40a18709021e1b5c79d50c58b0e4992857c1250a9e019425e8147084a1d845cc8e61029241d433684db170d122633c8b910aa2153c2c3845d207a40745b7866d173241ac21084a309ba183c54c8b87058e11341fc8e53021e047c8ac8e210fa233bc65c869b09113ade16383a711e510962128eb707a61b5c91c4eb78a9e019430781471d6e1c1a835d10b0a2a39c401f90dc964b04942c38acf166605648148679173e2e44835864f173240743368f6d12de128c26d8b6f164a2e1a835cb33159e0d841b6845d21b60db43368dc70d620c9c7c1c6ff074e1cca7b1c5df0c4d181e3db80490c0d3cc61b98f308f0b280c3c2906b1ec51f3e1bb81251f760edc37a81250f9e0be4176910d231d1f3e37a8125203e1f3c7c1506b824a3d147b98bff25122c7c1bb8fbb076e0d8c56f4785a0d6280a39fc73f0f0942761b183b4a0d73d147b98f631d762ffa81ac39905253f1e7308ef925353d1605e8b969633049458c8e0505d63d127ddc6f50a9e1eb43d7879d0fda3cf4182901f05e6050a7c3c35b076d3d8e05e8cc49e630ddc5784ebf8bde433a745c5ab206936be2a98ebf1ce60f8c91886e30b8a1b2489291d702be390c6cdc135259933165018b5725522e5a14dc5b10b861b8a05ec0bd24420a6a545c6df17dd27ee2d885b90c5125562d591628e0716e42e187031b3517f62e185bf07a248ba2fdc5b10b72189a14ec5fb0c4d0a6e14d80bd075e0a7405c8bed1516150436f810f0bfa38fc41190c506422ada14ec29b017a0a745f685410dbe0c7458f8feb0dea20848bd879d021e33145ab895513f536862a09094853b0a6c5f68bff0de20a74087917a853b0a7414d86e517da1b7c6e586f1017a320c175831d1f0a2c7c410812907063cc2545c29d02dd1fa63ed8bb68f9f0bac745429d853602f41b386e5063a0efc5f68b57163e1b7c89c429b817a4b1c22e80bd05360ebc05c8321238e046c8c9836b25661e0c1e290e315150a6e22e80bd0642471c14e8997258e2adc1b5878315be068c14d83c51a490a761908ab7238e155493885ed02360b545858adf1cd2446c0d1866b238502f605e9227053a1f3c34b858708ba27f42a087e90b4616848a184a30a5e2794463860f13aa05646d789f9237a248405389bd06d62044167862f1b4136be1ca909c8fd302f4913829d0f9e161c50587e9207a499c49089f9098602d479583811f8e27523f4c0bd244e0a7450586f113fa1f3c4f2860f25210a7614e87cf0d2e161c8a182cf011a18bc7b1461f808242ba14ec2bf0f9e40f434b858708ba0b3c317829d10220f1c1b7861f1b420e1c1ca8b3f0fd22efa6d0c60f1f75187e1ca854f156a2ecc5fb861100d212ec3788fd10e1a187c5a8810f13f520461f7803f02dd0a7634b903d059e18bc2a7836b053a1db47c38aa2853b2ad456e8611053a36823f4c6f1024a153c0ac8713209620e441d883f0fd21f9c766844b089a0fdc0c28baf0166137424d47cf8f9e20446d78587140a248480d82d10b4627944db808d0d7e1854033c067188936be16a8a04902304943e782970b0e36bc937906b13362fbc55e806324ae1d9c728875d10222eec2ab92670b3e2f942518ecea0d7)))) (q (q (q (ReplayFast.packedGroup 6 0x3f616180fc929b02f42bf85470b2e1ffc3da894d1e4e2fac05e894d1e4e151c36f86791c6a2752793cfbf158b15fc2a385970fee1fb43f9879d13fa3c1c94e8ebb1e4d253637280bd0afe151c2cb87f70fda1fcc3ce894d0e163c1a4a6c94d0dca02f42bf85470b2e1ffc3da8ac517d72d445ebc3731c3d2b1605e857f158a1b7c2a385970fea38fc284810f17d52b1605e857f0a8e165c3fa8e3f075e2f5c36f8ac49af70a941dd4ac58a8e4b2c71a8960929b1b9405e857f0a8e165c3fb87ed0fe61e744a68cff15162b1436f8f06958b0c7c75d86df156a2fdc37891be929b02f42bf85470b2e1fdc3f687f30f3a2b142788d7b129a3c1c05e857f0a8e165c3fa8e3f10623bce087816e9af713c42bf85470b2e1ffc3da831f1d7635ec4c98ab517ee0a941bd83ba9af7128c84c8beb8262156c0aa842f0a721bb47c84ac58dca02f42bf85470b2e1fdc3f687f30f3a2b1478380bd0afe151c2cb87f51c7e0ebc418810f103e3bca562cac50ade05842ad80bd0afe151c2cb87ff0f6a0ebc22e8beb1af64b3c0408c25023205b4941921d01ee03fc2008ee501320a5c8c3836f07752fae098855b0dca02f42bf85470b2e1fd471f83af17d62f5e5eb92ce9c2b129c8154beb8afe151c2cb87f70fda1b7c7c292cb19d61bb42538ff3131d253605e857f0a8e165c3ff87b506b60da472a894d0afe151c2cb87ff0f6a1fdc3f68e15254e2b1a562cac509e2128c05e857f0a8e165c3ff87b515d2043c5f5816113264a9c57c8adc97d7472c05e4ac5817a15fc2a385970fee1fb43fa8e3f0fe61e745f58ac5021e20c4783c547162e2ace37a837702520c145598e54958b2fac0b086e5017a15fc2a385970ffe1ed41d78173103e0d6c1b48e551de6253656292a712993bce2bf85470b2e1fdc3f68e150dbe4b2a72ac547225538564a98dcf8dea3e125f5c55b017a117418f8beb15d204646bd80812522395c0d58ab517b22b7425381a3191d35ee5a5899297d702f42bf85470b2e1fd471f8ae917af043c4184b4b898233b2574c16102e12b6e2a5860f1fa12ace176870895430ddc57b464d8dfe0e748bf45a9889a2e1a141c38315d102f62d49221017907a61bb81290c9904ae226922e817b16a46bd80bd154204ac7a285a915661bd41bb81e915b62d2c2a58709104220b41418e610f6a38141db815706b63bca5a5cf9916752b6e9448161176e152c72a8709053e20b456d87b51f0e3bca0f4c37703d12ace8af8b1e817b16a46bd80bd21c10a0e7cc8b4a83d304a437a85410b0242541418708817b16a46bd8ab3154202f40f4812b1e8a16a49448b1f17ae0a7c56d91c7023639cc3fd83e30df21b8a5ebc12906ee1bd41d0871902c20eec3d687af0f3a1fb4182870705b2182c1ac819d042a23fc3fd8f77156e2fb41f18e1495672a847a2812b25122acc14f8ade956715040f48f4524da2c7a05ec1d1017a0c940f4c5a922be1b5c95c81e90dbe2aca0f4c5a922be1b5c95c8f31154204ac7a282a522f62d2c6e781e9016602d43088bd71e0e3e845f5517b8dbe457e79890e19e8a3e645ab4ab3863e2aca72cce590af13cc655086ff0ff62a82783c6870d262f6a705c6df1f3135ee36b8c83a572435a55cc399037e0af414947e9816a1134783417786d205da17fc6ff073a432a141c821105a1e743da830505d60eda095c12b132d08ce2f483ec830b156c08d912524e6471c1e6915e82572a847a285a90256043c08d828304660612141d0d717da15042c0850922f61f8471f86f50f6a208c3838b1f063e2d5c55b837306ba0ed40f082fe846745ec37687fa830b16a4095811b17d904ae2d480bd08ba08cc0c2855b010241ac55c92cf1c16435c372812b19061fec16f8db705d60bbc6e58d4906da07ec0d481a707ea43820c2c0bd0b5211740c290d717da0a0c58f831f176e16041ea8d7b156d0a0e37a87e8830b08cc8e3858b0aaa49c403c8d1523b239e436b81230262209c0bc81570aee0584798836d064a0b1c07a80b3030a1dbc3f687070c16081c141872ea52f0da40b7529187fa1364941528d873240c2866c37b0de24a941db8523219a1eba40fcab90c4a207a8afce4323b12a862d48aa1176e41ac37290d719fd41ae8e3858b0aaa046c93892330bda1b8c2e2912525864762550c5a91e8a41ac550915f0fb62fb45ab90f782c24762550c409026243dc86b831f17da10242c083d5154235ee30a8d7aa1ef11742c5855524b141ae2d4906b21ed45ce1d68db118f20bbc69c50f79f32435e36f8beca0d7155493886d71f3305641b9835d1c6a148c79b4f3b889a02d49174e3586e605641ae8e1f1e6e492c3d747858a82435a2d4c0bd0b521e123e3c73d0ea11d9e1fc87c68c3306fc10345a983ce489c94689210c3228142d48e3512421d9c15581e91b9e183c0598f9913c938d64fc80b505561d9c6e7c15906e60d74927476793aa4a2405389bc8b53489c0f3928d1242186450282ab0986282c1bd9299106a16a44ea81291b9e0e644e245a986f60eec2d488350f5a183c29381491df2279492884d513f1186691381e7251a248494889d52212282c30c86f106f627f47c287db1042279477c92970e5202cc05a866f1c6a27e230cc55103ce489c9468921252227540b0886d10de161c22e8a0b0de20dec3b386d724723cec08f917313f2) (ReplayFast.packedGroup 6 0x85422584790cf61b7c36b894d0e861bfc07e8bd717d62d147908b3e81fb151c36f86d70f5a1ebc3d98f351cc21fb435781230a5204942cd85970e1a158c0c080b30f46116c2128bb3063e38dc55a8bd90c2212d45f780fd0c7d116e79092b908b51e8e5d38bc724fe27c233dc6d7075e320c6624479875e085422586d706e607a45ab894d168a1b7c5a8854706ee2bdc37f909f0ae615dc23c858902e911e67908b3f0b124ae40b889d5021e3ed479e87f723ba128c262876b16b9112e10a81e9129a3e645ab8b450a8e112c675835b0b1a05bc0ba810f02ae2ff44ea811b0cf5112e10a8f9908962cfc0f48b570a8e2d3457b86ff129a2d1484f8cff0dca433c23c84a323ba1fcc3fb8e6102921fb45628e7516ba477c2758b4920ea2582225cf99042a07a45ab8547169a2bdc37f88c1117a25345a2844b213e33ac1ad858d1ef605bc08784530cf73b6c5a84453a24a366c94f444b9f3233fc2b9856f129a2d1437290cf07ba179c240421583d2253422586d70dbe3aec3a1854b0f9e0854229835b05da339c324c6f502521e8a229ce55076e2c5c79a92b9024a271210ac71906ee2c4c45888b3162e1fec2c4852f0dda1be437e85151d4a0fa4591867b0b92195422982150c911f3e36b8b1f21ae1f3c95c8a028e871b7c36b87430a8e33e437a83770252395417687a3860a1e8c3578ecd11d533e65898b171e422c3a3a1c6d717962edc79090d6889707a44a6844b0a963aec3a1835b103a2d3467347438a961d0c58f8b130ff614cc3768ea50e122c8c41586870d5e477425184ad0dd62c523a1c3771fd61d0c1db4ceb876e1ebc7838f34889707a44a687fb0dda1bfc225835b103a151c38488211056398435785970ac63834673c8151625112e3fd86f90dfe1bb4299852f129a339c2a38e551f221c245898b0f162e20ac22586af2331339e3fd86ff0a6e07a41d78bb7163e0e841bb87cf19be280c372811b25012d367f588211056398435788eb9e66383240ecbcb102b058489d44798ae615bc86783e908f11dae1b686a78cbe11fa23cc5e708f1112e79083dd204e10fa20ec54722c90a9e34390e283d325340f482a7089616148fa841c8c7f264c7058960883b38bc22d854b0c1e10742128f990e0e27545a8882b02262d32212c6df22824aa45a8441d9c5e116c2c2866d0aa2128c274841d0f5e2f5c4b0842513a9116e59f92a913c9112e5a2828b02b20dcc7cc89cf06ba2f5c36b86df16263cdc3d78bc70dfe04c429487ed0cda48e47268f61084e2e9a153c1e9129a0a9c8708b451f321b7c4f68bc6854f07a44a6909505172d1495489f083d30a2c870828b20ce25340f48fbf178d07a62ac866d0b06128c15384ef09aa261c5e282ab016a112c0f48b1288970e7437f8131063e432c29c8aab0cde0fdc30886ab0faa123a153c4a3174e183c20e876f102a0a9c5898e0d0843055c8ec42a789460e7437f90cb0cde0c7c35582a715550a2e1d78327051638bc833844b08aa1b9434b8719073a1bfc865866f08b618fc30786a708420aac2648cb719ce080431746a7a0ce1c641458e2f08961b941ce86ff219619bc22d863f0c1e161434b83af0d4e12bc3b586df24c62f623b5c69719e60cb42fc82011ec632fc3528cf88d4f339c3178205040203fa31fc45513ca2ecc36f811319d63ed479e87450f5e20b4818870715a21a9c862445b88aa128c27484cf08b6183c21082ab0d56206c40a881d1d6a1fb43da8707077a0be47da91408843264c210892088b711544f2897d175e2ecc09286df02263b642af876a88971614717866d094613a4267844b08b61f3c49089e521ba27e222dcb0f12a62714212c1250849112e33684a30aa21c641ce86ff219619bc225860f083a205490786aa889727944be8baf0a9e058422581708517419c38c894d13e204942a787cf16260e7437f90cb0cde0a2c5d388eb178e1b9436f81131db231a42bd816116a6499c2bc863f08b523ae47588ed0cda160c25184ef09aa261c5e2914302c2112e087857908961daa145c7cf1626153c307828b178e108636f8113234e1c1a145c60f024a19b42a885830842128c5558425083a261c40a84dd0d562f1414b82a107f2414c56a80b3041a0a2a833c94d20ce4264870c58523e9437605a854b0dea0ddc0949191030542668848bd0a0cf253483390959c5e16142d184a309d2139c267899b140a2eec5f2812521b9419e4f88ebb0f9e2c4a7d1cfa310592b1629190669567124c29c494d95662b144a680bd0a8e15fc2cb87f70ffe1fb43da8bd716c61bc47b9870925762752559cac5129a117405e85470afe165c3f987f70ffe39843ce87ed1e7a1ed45598bd715ee162c37f909502ae15dc84f8fe102fe2754091855520d6496284ac58b23b2275480c8fb4a057163c05e4f87824a05f27a2ccc11846077c64b4f31841a096a783c52324952b1656280bd0afe151c2cb87f70ffe1ed479e894d02c2162c8ec9223076e0dec50581251c6b40648c74ac5929a0ebc0b091d922c52ace2a38ab2883b183c2a587ed083a14947b0494d929a2b145a8815906e602f42bf8f0f17d5253605e8541158a1b7c71a88c5129a2cfa562cfbf017a15fc2a385970fee1fb43f9879d158a3c1c798894d17653cc62bf85470b2e1fdc3f68ebb17ee1bc418f870d0c2a2ad2793c4f30b49)) (q (ReplayFast.packedGroup 6 0x151c3e6482582520ddc0c1481f9e0238223e6c7ad0f661e1677c86af15f11da60cf819b06311cee07a80ff0166128c24546f38a821b7c71e464986f61bca282c0bd13b9104636f86f11ffa494a176c54706ee44ac5a682ed0c91102e1fe925e85fb067c0ce834e85a70c3c397409b81fa0b4c4ed878517220bf45cc809b16de102c8f5850516f5026e07e809b160a1e145c882d313b6102c727857b250e1cea205c0fd01362c1437a878517223e445cb42fd81fa0b4c4ed82fd198a2e5a17ec0fd01362c1437a81290f0a2e442a0857d05fa2dbc9438feb0816107420888208a13031c7aa42fd81fa026c58286f50f0a2e442a082d313b64a1c40f810f22b9026e07e878517220b4c4ed809b23d62dec2c0881917320bf45b78505a50e40ba04dc2d301fa276c3c28b91172e15f404d8b9905fa2dbc30786e5250e37bc18f862e85fb04c45c885410102156c18f815515324a1c08786110ed1026e5c8857d0a82026c5b79287118a2dec275858d0f9a2a643b5882b0d5e14140828451170d026e5c8857d0262150446488cb0102156c2788155250e043c08c81150a12472c17e8e3f173e208c383860b088e110c897882507fe3a5c5c38e43094e03dc5bd809b0b1a0f7c726478585a603f44ed87850b1e33168f580bd16f51e1616980fd13b62e5c2aa88c91196162c2259271030a49645bd86d716de04c42bf84b91c162c12205c5410e0a1e14410882b0fc61abc205859490331564793473b810213bc2a0855902521bd439d87090c162062416c3f9094a107a40cc78510420f4c3f183f708811c3e2f485e70a29116e0a287df1f710b4e07e82d3172e188c22d45a98fae1dd40be456b81ea017c7dc445b81fa04f41698b97244e2dea212c5e90cc9104e2a7845a85a7153c092813d01fa104c1698b99084a0584807810f02860c9c3b08f3d0e8a3aec77c87f7105a2e7c2cb859b0de21584386869d0e45109616980fd1732104c09e8425160a1bd4752832b16de020c27282bb01fd109607e8125166640a45cf82d31732153c37f84250ec23cf473087f7242e166c1b784b30e661a4c5c34425998a050a169c4130a9e049409e84eb084a0584807810f02861d8479e8e610fee165c2b1817d016603ec169832c884b104c27580fd0a9e0494599856b0ede3cf40a1810f084915ae0ac812502fa02cc7db441381fa2dec95a87f70fda3cf42b58b3308262e642d48b051d96043c94b8dae8b53049475d8b9f0de2153c0a187091ebe043c2d44413827a104c19345a98e1e2dba209c0fd16f615ac59992b50fee1fcc2a781251d762e7c37887e30586330479e87ed0a9e051c386841303ca2dbc8428a988ad74ad43f98e610afe03f4852921702b22064582836f173e1bfc39787110e6615ac34985a89ceb078c64b4e4d9dfe15e26cdc5b50cc933e60b08d9a8f9b01fc67c45058d5e1f342ca85050946441a714c63d06a1382e37a841c9b370d9c89d4cf985a603fa675c57502e9339e8a880f499bf0494714817c884b13ac2c6842480af015c7534cc5821e116482f4c8389763ada609c125025227125f5c99312fa0f544c34af9a30a412a574d0b908f52aa61bb81291f152a76275847c929b1c6415348ef821e4562475c7b50771237e0ac88de903b0aac05a8373249d0fae1f58827233e010a0bfc77302fd1f3e25290ba8cf7151c1bd86f1024a4a747a584798fe63ccc71240fd81fa1bc41bd8a4119c211e48a7867b1f222c5c1cc8b508cf7253407e8a4106f6338423c914f0f9e19ec08d91c7257231ac1f486d70dc6433436682eb19911f3e5a28399162511e623c80fd06f63384520894d16ae0e643e790cd06b6207207ec67b01fa25345ea88eb0b12046c95c86d71f322ba45b147a388f219ec4a687a306f6290467088ef0dca33fc36f90d716a22f1c8a78b17063e0c2c2c68e5702c2332480782f1023206ac64b48ef88f21e8c520867b129a23bc2c492330236112c0b88161117923be2aa8bcb229e2c4c098906b00f11e8e07e867b129a2f543d188eb8dca1c2c5fb47a392262444225476b8c2a1c1a3a1c3dd238d1bae15283bc8cf703f433d86e519fe1b7c8a08f7317ed19ee1d780fd08f20cb44a6867b1ee64aa45ea8bff16c616240b086eb133e1d0c57c8ae68e874a9c14f87b319821abc15e8e0318051bae0b089131222153c092913b201e0d6c087918f1e7a1ebc3fb83bd0b360a5c25180ff11de03ea33dc3af01fa0c9c505837b148233841cc89d488f311e42c291f501fa11e44f686e51c5e1bac33d8f7317ee2efc4cf86df022601946348c2120124152375c62308f119ee37280fd075e282c8a0837b1482337c4ea863f87320c9a23cc0fd13da25345e38bd50dbe42bc91089f088b71bd4609444ba3b2155408d91c702be05741f5802300de431a212d00f02de15d43b5428b87ba1dfc0d28452842b08545d2861515510856308860f153907a62c284cf24c21baa07ec1e9042a112c23c867b01fa253436b86df051610242a3842511ee23e45f587af0f663cd43f686af0a524774752870d094612b42638bef0c2a2f6431f8f39156910962a386d70b124ae42128bd7076e27541ad82f917fa055c0ba44258812151c3d787b31e6a1fb43578529024a4774752870d10de21b425184ad098e281430a89f912423ce44db428b978e4ae414540fd83d2) (ReplayFast.packedGroup 6 0x3e161128c9c9a63267436f89929a334a1c5ce4d0b833606741474a8b95163002492c6f11f09088e07e8924844308848be82231ac1088668c8d310442342a979c1f71ced31d61fc84b1016a31d274ec02b24063a746fb49df849e277a978c5d9047e47c22c9c6f10b253c962c38f24a5d712fc2cc527b8e260dfc16d927b1f994b8e66283b8a1a31484868522f86ea0eda7cdc35d1f35487e1d59022a073151c81c9252a0c71eb49178f0f1df21484831515f8736408a832c3a525d53b5e1c990229c0b15248af83b68ee71dcc702465b8cb61722650c1131dad325625391af20ca1fca230c461082e0f5a2d2c5590b490bbe17782f319290ce619c8ca080b74b8c64b405980b6073c02c85389d671aec75951cda43e25a2691ccc101b2315a3accd230482473221ec153087a023204ac0951d5202dc3ac878e8f0f1e1c3c880058376001410552ef99ae33841e08cc0a2db0eac34980d122d93d9e2a68f66a4f303540329278a5db0dac792416382c6061a975c13901a20632408c45d0a020f544088c189daf3b5c91640798aaa06142258078a5d30e9481152e78236464a8e0cce123823322972c3bf064d4b8e63582ef19910ffe1ff844488af115c2504e8780163a1a795c4a91e553b2616f8f1902120552743c099244d007600f801d00264582382ce8704ba06aa2c9c5470c1e164c7648704a5c31b3417052df825a36b2353c58d08a2134435347b78ba21edc1eb92738f761e028e9d1d324e5396638c8e58a5b7148c293842288bf117c10b52d3a4ce18ba968c11902dd3bee9678efb24a54b3e2a3859aa597052477c848c9fd3408c1df8fe8803709241a192ad05ca006c6d152c3807206c20c5c15b0315474e118823b23a549ce93982390482474a939cd21046a34c2302c605080d18fe1c3863ea18715fc2608598a0cb15fc8614ee3898e3b8a395c15b06ce05d2246c48f091a149483245a98936159e29a8186892312d483587f324e616a20c0c1830302149c29485670ad212447b4872a8c5b1784745862ca55b003400583430492085c2de82e4a54b05847515297804e1734234841907ad4a461258c2ea507035485c8b6909922e4a93fc37302b2151c7138fe1219a39840748c2aa4c305641b98180a4b70dec92d4e2b86e638aa92dcef91cc24982835c1491cc241aa2d4c5990b36157c2d45035816a39840a4900b06de1ccc3379034a4b312d4715d00b0fe6147a3cdce2b242d1bbe3cd83268c9319243775111872a44425d8c547176148b629f925aa137152484d440d8a9a1032859c4b7216543a62a790e89ea7152c7a950698a9e41a28b0c17922c145762a0915c884b109423d4e97a12e1cca207c6c508e61b020a0c3dd224a1dfc2a981a5021e045c74b840f028146460ac8ef91cc21c4c916506f8252464228fc0b5096a49642cd85630abe147c0c0906f222516a629185a8a4e7158c2cc45a9816a16a424652718d26492a475c8eb0ffd488e7d89222a4db197c2405263896a402a930c181030615a471c525f898e477292cc4b50b32402c3f95255879e4952928c65f041a0adc1b4825ca01b1fcc71681492019493e2a2912a9e833d042cd524b8742432a915ce611df21c9c3948569245548be1bd87ad0f663cd477c86af230a38e2913c25d1d0e095a911c7f30b3148760108011024144de0839136a41f3d0470151f58bca11da8bfcf3f0281144e289917e85eb0bd46df51df8e52149492851bf8a9244aa887c7611e7a39843fb910ea36f1d840a351a79c6e09d48174f5588a23e7a76dcf551db62daa7aac4c51ea946663578ecd221f3bac2b18fe09c4b152409283830dee443c7a585631c49464637b8e24a2ff40fc240500b8292398405a81830302149c805517b8996457a8b2c10f1ce520c62a38830a2bf3c042cd47858a8e1e128acc7f71e7a44ba23ccf4b024a151c3788fc708f1102e26c840aa287035c61f512f8a8e3ed2883c531063143861bb83baa1bb155436150cd824a4a8a864c6df17b1431e265859aa18b0dec1db50b9a172258c2658b6aa1770d8459946e78b62170c37350b9898e13144b550af88a21272853c6df1fd520c62be883082ef05840bb50a3824a463a850c6df162d427e14f82a514f9072e0e5828ca133154c21f50958c4a10fa842c451115541d627184429cbb131c0328e5c91df02d485148378a8e183c71e84c50fee23bc41b438581960e12835c0b52069419e37f9174a06b4284293848ea05f114426690c89ffb0e843454ee380ca03aa716c7711cc21f4c3f991b709151a060898ee287bf134422886811ffa196c1ef8e2c9ffb391c2bc4ff78dfe0e443994ff1889a02d48534fb7896a2f12796c45109a23cb27b7c4b516911ff622887fc9ec7137c796450987fa14227afc1251fed3b6e2628eda8ed71b7c8828ec90ed53d562598b649e7315d40b84c318dbe30c2799c5951d9249ba5cdc4bf17353c9e7ee8f6e9e0f1b5c87a4efd8afa044c36f92d69db712b45c14ed9821e3ca275bc1ab0f06047c28e4ea7837e40d2752c4a301f507160e2805c9c9f08fc65d4e4d8dbe3bf271ec4c50b351e1641087851055382e5fe8fb50ac64ac20dbc2af1d0206da547c373151d36be3c18260998b43443d94b4d807a06aa57cc1250a961bc494e837b10421d847f0870d0e8e3fc43b749dd9846325c0ea8c9a8f9b))) (q (q (ReplayFast.packedGroup 6 0x1bec2aa811b0d85108656e842102ca251c7508a2124422b7c7938ad521861fcc7308add0aaa38c456883fd217a2b1c7958acd1c1a4b9c5674f2ba4422b7c0b289471d4228847938ad521861fcc0a48e61098215fc56e8e3115a215540ac8f0b214a3fc45738ac715b20ff485e4f2795ba38c43a18ad09d43061456e4e3182ca251c9108adf24be4ae436b87f70f8a1fb45728165128e488456f84c70a8a3d4c7f58a7d063e2b1a0c2c15b23b105960b28acf030a0c74563418595ca0c040c28ad11c6228840b28acf24422b7c44e889b1d422b74973844b25722b3496892e106fa0b6c1df8db09d4323143798ad519f22b320c2cea1021e0594567831d158e488456f889b030a2b745728f258dbe1bd48ae4ea19c6228840b28acf11360c745728ac7030a05bc56e83670de62b32718c16525be2b3a0b2c165075e4004510809b15c92b4e9738ad29633288456f8b191d422b9c04d8e3119f20e2c56a84bf15c53a864de81250de219ec567905d15ba05841b38ea096332c644de4e35824a3c9a463c183137a231c56f8b199dfa3c9456e48c7959e231c297914c8307251c4de8a21113a226c1d78f2b0b1e38d456880bd15aa3dcc573818322120ddc5718ac705fe1bfc337869315b212dc8358761214613841458b189c6b049471a8f6715ce4a743b04f25944226f479289ed1e572b3c09289470a9e2b7c33d8e5d15ce1c640c1905f06ee2b1a792c947144227b456f8f250996130426384b515c62b54568908515b13c964f68e3115bd38d605f910915c538c64de854f0b361fdc79e9047225e465456e4165875e488456f836d113622747188a2102ca05ba718cacd113a226c1b98e31158e04c403c835d1e0a2b72718cacd02b20dcc1d7889d11363c3456e844b06da05e2175c7f30fee1e7479e830505d6335256bc0c51c91060625b81808a3f3be40a48671096e477a0c1c125128e147c7308183242e02d45668ad90ffb0e84718451f928e2b443f9848d15be380c95a851f15c61ff456a4ad395ba3efc572448da442088a0c0c37b0ce2123405a818093773eec1dd422384462b4236ec0d11ffd088e4de86dd1376088a24bc27504e6062a111d03d092e2b3c1118ac99eb20c9a24bce2f0aae161c9338ad5092e2b3c56c8ac9158e3d6451081e715c92b2615585870b3e128c1dd87ad0f5e402c510815b15ca3cf40938e34892f38bc2c38ad5159e163c1b78ac915ce2b9405e8a2102b63fec0c58189158e14dc1b88acd0e32125c8654ac986f20dec5638ac39eb2288236ed01b15c51b6636e86d9234526ee5689339163a38bc1c78f2b15a62b0c4dd8ad7024e3c9489a8ac89e574ce458e858720360e3c9338ae715ca2b8c56c8f25195a3cac059933b8726062a99cca211c5e2b542c780bd15c91cee416805f0e75422605a84b107f204948448f66a33f467c82c47c38a7e0f5425283f90f850ece1d98f669faf01a47eb5337806e048294bc03f07dd3ade0938f668f3f0e0c37b81270e260b6c3cf4cdf824e3eca656cac706fe2b32651c393026d1ff63fe8ad88c0b0c5418b86049943018c0ac8cde993f1cdc75b4bfd8a862ff264ec06519411e7e0ac879e9633044c56e479f96321e7a64cc9ed059d0b8619f82e0990b0cbc1734c678aaa1452006c22d0019303e10c81aa8f730864320400d847e321464e81f3193a08fc6428219001a4bcc653400d847e321410c8b4d266e303c11f8c85043239a46518c67252e1ee474281ab001a1cdc0d68cad0b5e0bcc64f82e306020c3464c81bd809217d40ee81bca34316248d05337847e321499ac1f92667086401c81aaa66307fc0a6832c987300e461c532f9596398c0b845bd8b7a179c1b686e90b16058431c532b84324caa996c41919c54cae88d866aa65317ac23b8bf0a64f08c410f8c84a64b16f4335532388120222990d321193b08e41168c9ca64332a410f8cba817f04942a7860f0992019405f8f668c0b07243024fdda5b63d9a7ddc1271f75146e734851a9f53049c7ee43b39f520eca5fec37302b22ff2915c37b245512363ba88410ee21f4c05a86710919437e86f8190a3d314840a35055a0aa05c23ecc7d92459468602091a0a097030c80b473b87f2113439d4f4787f212c424745958e261c9a2b2c7b50775157e2a384ad0abe47a40a487d30fe620f42ca85612095157e2a386f10aca157c7a3531f825a4c627f4c58b02363fa298ec57d20714c6e09680d11c911f663ec81490f9d3c5e0b385789d2f3c5c74b507d854a03aa7efcfdf20f94c660618e48a62f04b47248271204548be40f835d245d2ff60898bfc906b049441a52eda05e0a2471b4f2586ce3c9268ac58d25d9112e22581851a294c562c68e56a627163467584809ccb059c38c83a306a900162fb863500091fc674284831cca169c3f853118bbe198a987c3dd08f54c362c68f92a61742d413e90129fb73f6c2cb4da18dbe368274fce670c7a3ab410b4af586ee0dcc57a4cdd8c664bc40498e9e99b7336c34c8cdca6130d7451f40af8c66024c0578e7b04154c1e09492a2a60b04b40c35303973a4c065bd80bd149d25165ce809b149d088e1118944a5ff300407e8a7499cf21fc07e890280df01bc67352fda482243297dca7725f31b7c5364e6f9cde02ba97bc4190155085605e82149f0b3e1464352f5845a34226cdc5ab1b35) (ReplayFast.packedGroup 6 0x12bc30792530ce2423441d883d1bc621ec3e287d3102e13a439488428ee3232c2df81830b72104c34a85fb11e21dc404d88f1003e0064069860f19e2314c33880b510b11dc62c780bd11ba2334929883d107e1f4c766909310c647ac2d2884d094623ba209c8db0306232c2098771144e243244fcd47044a36123b8c0c3113d104e47883f9244217ec008801901121dc47ac83ab1c0e048c43788af10a62144423860f082522be0328c1d182e0dc4591860f115d227e724853122991dc691088f114fa23d4437888510ae3c543b8875d024a05641b984b100ca02d463a8e27210203ac34f89028307060c46d901d14fa004400c922101120f3442b88f913761f9460c83d511d9219691e88648307236c47f818311e2227c48685451de21fcc0a4924901661fdc79e87ed144e392485581390a8a21bc56988b2944f026c442489f91fe060c478845d119613dc2a28ef10fe6052477c844d095a0fe4008801910ae24348899253110a244c90f80891376306a44cc1390319060e47688f1119623fc2568a271132060c19785bf003e289c10b88f1095a00346768caf19f61af410f8cc091330cbc513889906be0db466b489991323bec44f4acd8b1248ca220c08708812b1e2a78ca09587154c9184a7d8aa248c2394c4b70a96183c1fc8728944f16341e683d124d928861e683cf0aae13b484a49bd8a7a39024ddc86f00ca236a4a3c15921e1231e1e683d10b1a34123c6c0e30f1905ae0b58e8287270e4c810489d9cf64842414c3751051226e78783b6912f44f467a48298e2619c439347c182b23c323d5c1fd25851e962518d4f119d1e5e12787368f231974579473b8f561e42395c1f920ed1ca68598fb88e2314fc7d6922c8ad74a5c0b8448b87f20f54226882d1f86122a295c3f90f2e20b2248c127231e3cfc8dc448d87f20f543f1852b0f821f4c39d44218ac238e220dc3791375103e1fc84af0ce2462c82d43df80ca183c2648f61105220ac7288eb51fb90e2605e889682cb05944de818315ce2b943788389159a1e242078a208713106c567836707be2b7c572818315ce1bc40b289bd07122b1c7768a21024a417456e85832319106e572818315ce05944de840f1ee62882207c3891eb22b1a0c1cae507122b1c0b289bd074e3c6c510840f159e4aa4566809b0305103e1ef8adf15ca0e2456383a71e36288405e8ad502ca26f499c848d0c460c6c93c894687bf0e24563840f159a2b9456183df159e05944de927f0136251a207c3df159e05944de85490b1e0e24563889d11360e645728b191dfa36cc8f38f9515ba251c56c80b3019a03242c584b5253e166c3f987f70ffe106c3f687b506b60ef414b82ab15c6253457386f125961c24949866f0dae182c739851d0d8a103c27b441b82ca163c5728b1907122b1c7ca80cd137a3bf456e889d1136032494f8b1a87bf163c1c48ac702ca0e3c1ef8acd16322b921efc389158e0e3c51083df15ce106c5688389158e0e4437f815902ca26f42a48ff70e5e19bc388911722062b8c56c8491096632544a38ced09ca2b5220dc389158e0f7c57386ff071e28840ac8165137a04942a4911715c638f426287f30fee39843f687c51e7a05f4059841b128e43948818ad888372b9415f8389158e445c571839102ca26f47de860f14fa43bc2b58ad887bf0e24563838f144205944de812520522b921c4cae502ca26f41ef8adf0a920e245108b19159a0564852837d21a63ca43b78e61221e3c3436b810f0fda1fcc9128add1ce63f242cd841b15a10f7e1c48a2102ca26f409383df091a2b9404d86f51fca326453e43df95ca1bd41c48a2102ca26f409389cf20ba2b3456e88c70aa2160c71a8ae6871305944de838915be049c57286f520ba27b456e438982ca26f4180889d1136152470c8acf07120f7c57391ed195a251c3958ca30b1a2b7456a811325b10f7e0ad8e19159e0e241b781890a6e062c1808f4f1eae2b3451391c0871338340b289bd024e3864567854907be2b8c718859b0fe61e742108305159a0b641c483671f1e1caa1efc165137a049c70c8acf02b615243948ae707be166c3f9879d1df210841828725159a0b64388838906ce0d4a394c39719c10f7e0b289bd024e3864567815b0a92227444d91ed128e397426084b515a22b5456c858d205e0f7c3378acd0e521e942104e31899612fc25984c5128e2b5456c8f5d15a138661d7816506020c9a706c6f515c92b4e09386f51f923f2c912464d875636ca210c1271c3105963268ac70842488456f8e0915a62b9c3f98ef91f9a2b340b28ec114412b4e0b2921f144119360b28a21204605941d28a2082cb10849108adf1c121fdc3f6853d02ca2b1c8538ae482cb38347188acd15a610849108adf02ca251c70487ff0f6a1fcc567864d15ce0dec92d922b016619bc1dd82971d4e427a718c42124422b7c704831d159e0dcc1ae8f029c1b10849108adf02ca251c70487f315b2498c7188acd06e63832718c165128e488456f8ad9092219bc2108e090fe6498c17f8ae706f6383618e8ace884305944a3922115be2b742aa8ea114423c9c56a84c121861fcc73081491e562b342108ad924c602d4226911307ee4b9c567882506f62b1c85e8ae68843488456f8165128e3a845108f2715aa430c3f98add1c622b442aa842115ce3ec456381311fe6)) (q (ReplayFast.packedGroup 6 0x1c2438386f50de2113c1c588b487130b14014817b121a23c400f801901a6215c2e185b125ce1b8492083fa866333e41624305858a0d9c72942d589622bba111c8cb005203f448640298052230411188ff110a0b54182853102ce004401085872462392a182cf2f11090b564428ec1044600a491088b685a31f4441d840e858b00a4460422380522214460822304362434478839f1b66244c42b86f1079a471c2a384b50b361fdc3f68f3d10de48c42a9858b079a471c70786d70a3a043c4dd813e8447243447888f9073e36cc811885710de12d4823421b9c3a14dc8394215874636ca0d7c06320f900a6014890c83070e5c810402980520cbc4788305042a060c16282d514fa110422a87e5002200840d7821b024205ba10dc5c30b621b8400885bf003e0dac10b866b25fa06cc10d8388835f161c2d184a3203a00442df801f0b620b3416886bd042e06bc1e2816f0eb2043c111885d15de2112173c5870b4214bc4c842d591fe0b16182821505aa0b1419780210b860b9c01485bf003e33241c8836f0662470466b836b042d0e467c0802885ab0c140c182150052445c162c86f12260e0423c4183920e060c16288f1096600a416a8cf513f633b421b9231059d0b562fd8cf4858b0b5447f418385aa0854182815902f600a447885bf003e16c400c8559120e18441c88867111e02f409288e50306163446380b501a605f43b78f3d1efa19941628c5b01c6489418d88a8872323c4182890709664b3c3f98e61214a22cc4788305042a156448384b3259e1fcc8c8891300520f342e185b107221bfc397856f0aee05c4371882924391566483848d8c1e236a227c44f0c1e1854448444f91a2184444642d5842a00a453e832f0022170c01085b105ca1b9c90e92fd198e31a417782cf101508561828029079a16e42d891c705aa113c190862924861b9c246858f0ab23d2497e821519e512361e691c70052113c1909243063a0b5418288f111fe23e43798b231112228c259876a889f0c140bd88f1003e006406983cd238e1b9c97e885707f702d462a42d5860a00a4478844f063a0fec1e691c725fa215c2a383cd238e48f461282d5091a229c45288a30afa3902246c6f5025223b447c848d11b5113e00c830502f6007c06a80d311e202d41e691c70dce4bf462a43fba44223fa19ad1b322990c16442830500520e3c19483fb066a48c21fdc2cf00510cd68d98028860b3b5c0144183909e231c4724029830600a441988fe80531dc44868183119623c42a3856500522144182855b0e06166c3f987ff0f6a0cd43e0887f10860f2615583ba866b39841b990a524c6211a182c851107a22ca014c565121a151c4658771030623c406a88c70e1a00a49678ef10966239a014c40900522b0c47c4029879221bc459857d0ffe1ed43fb8f3d0fda1fcc3ce85470dea0dc47e48127244a33543f18f050776465c18281e507f60cd422780288e1b231c2a383cd238e02043d28d710c161f4c3fb87ed0e0e1c3436f86f5114d1f4e8d7910511c51f060088021003e00641b78371204621d22b2c771121a060c46588f10fa6156c91487c10a8e21442cd8efb0ffe242442c82ab0aca38ac44347d38fa621bc4868547119623c43b888510b361fcc7308efb1e2a214a428c4b509662142429c771120e24342a388cb11e212cc2cd87ff0f6a214c42182ab06ba0ef2429c139121a151c46588f10966166c3ff87b5074a0634489885721aa0aac13a828107760ef41998d6a8fa7232c4868a410136218c7fd88848f830c7c9214771921a060c46588f1079e1dc43e9885310ca156c85e83cd238e1f044c9931d10b11f067098547096a166c77d87ff112a1f043da8d7b0aca0dcc443486590de23c44658183121a1dc43e9885310ca215c47888cb030624343b887d302720f3c25a8efb12261bfc7488efd11f12196465890d01fa2212429cc251482214c7fd8a2690a748f42a3885317aa3bc43f98e611e2a218e7ac888690a7219443984a71df51f4e0c187d30ee224340c188cb079e156c80d8e13184a42f4447884f12020a9494c47718306232c3b887d30ab6406c7098c251152223c42782a50e064c1c43e4703825a408c1d587028fa723fc220d03d08811dc64868183119623c43b888b30fa620f425a8856907b0dc437a85470b361fcc3fb879d0fda3cf47f5886f024e335417983049053154c8ce47d38dea151c1e6801100420f3c00f8019247a13c43e987af0f661fb4357870d1c123bc4305909911c11f4e1b88e1e8ee324340c188cb11e20f348e38e13184a1dc43e987b30d5e382496784b513251f4e1b883bb10ae1f0615288928ee30f348e380110042007c00c88a71112211c2be84b5054a16643ff87b50aca35ec1b9887488830f3400883cf0032155c51084ed08811596811836f0ac91ca61b887c08bfb1484392448f90fa104e05e88e4830724342e185b10826060c24789070dc217ec46d860f25fa37ba247c907121a162c247923310dd123e2c588ff106e236a209c32f0b0e104c247815b0bf9123e209858f0306232c478848f10fe240c4849253017a20fc4738ecd212621a48f588df10a1123e20988cb11e21ca4469890f11020fe425788290ce220f441f87d31d9a123c39c9093016a23a443591eb10a51ca62df81830b72104c34a85fb119623c43b88879110e) (q (ReplayFast.packedGroup 6 0x39ec90049ab93d626ac05e8a0098cf16bc75546458c8a1c7a62dccd3047e322a62ac827040d314e2d79324989f1554320919f18cd3096502864f13e130668a08a06981b2e643278b7a980f34cc1128d7695df1554577851887070e0c83745a18c263072211c60f0a96132437885a105a20fe420787c501ba108a5d8c6df1809262e15b898a918f1b5c46349918ce22642216c42d0c4d2e962348dc6881f183c2074709838608f2355cfa30e11103e33886ab1026052477c840e9747075474e46b7844e33721a2cb4d068903c607886b68cef1a7433b488f8056223a070c46901c121961d288648a3b093428e4461805a118258dc589261d2046204881083cf04f40f34b19833a4c2a57ac1131b412bce1d7832695df1b344354ae794163e344ea4ae587561a2a570c2b71e611b1e95586c705322b8256cc44d15b11c5e1e783d113791a2e38b868a82ff0dcc0bf4ae3867e3c6228dc3770a352b7e01484df04552b762a2859695b312948214169869e05a41aa4a219442059256acf03218514fe31c8664891714fc252848a8fb319c43ec4ad380524542568ca3307aa28d2567c0d1215d059e0b3839f22952b0e33091fc9577193c5e946c7a5562aea164c2c90d8d2aa62f4844287630ec4660444987560c148098029089119fe34980290cfd2a8651f837114591dce1bb8772947b070c77f46c78cba18843634a2b8bba37623e4ce890f911496292907e944f193c0b24a218c9e2fba2d0c6710b41219e1b8835d05b6219c1da490f8a8e243a4fdd0fb218d148e8c887f3218e148c2908f9690cf219c19d48eb91d644b232dc56f0ae611ea32ac6550cb526f625080289377114434990972495264625992ca9317197c36048f581a20a420a3c3790a920edc4c58ee681d3152477b88f5024e20ec41f8f3d0d5e051c074859a93171584662490fa18e242678083c892070aac1388cc091d70aac475490185563e9247acec31ded23ce479823f048234ba479cd3f047637022eed0df0bb90b8e17182df0da63c5a478c4b923b923be2a48fda8acf15d42b348e99b5235240ef8c4a91cf33fc17d8c6a91cb01242fa8f7e8cfb14b4297860889331064303423d8cfa0a32115c3cf07a212640144221844208f4115821d046e3442115cd210456342211ec22122fa08f494548dd879e0f4401484df211d1e163c290f48cfb1a24014867c9097212c10f8239046a35d2380c5b70e024a82224d0b50891229646e8e4f190d211e42388a491c708e463748e19ad208e46c148a5914a08fc97a48df8b5a16bc812821688d7113423548dd852e08c48e148d399de338c20a8ce891a305841aa46fd8d1e1bf492548cf83ae3032466c4cf0b45231e790862e916f27b49108120916b161c2d140df81be2242457c5611ef122a60968154914f1c641ac48a5908e34841128d6691472bd451583711479226e0ac83731135227e09c83a5216d22562a687c51e7a413a3e1c3a30f8503862eb803307ad037e06f80e101d2301a06fcc1101be313a448ccb701c6306a447c5d303c637da303c1dd0c0d082e04981d5044a082a303c0270c0d2236006889e911312cc67648878052448c34a48858bd6095423b47178e2a1c5c33f9156867336e419c8daa9103066c0ce828c8e1f1c3c36085e30bc2145243ec5470a7a2fca43dcb230996254a43ac52f220521ce2a8868490d71554342486986e62a82212c4250cd1219e3d387ac90cb04e4061818e90c71c4c1ba83b71dd243443d9485d8afa10723dfc6b123c5169e2d391ee837317dc0dc47558f7e1d5405841b183f606c242cc0f304b5214e204808c90a3053499b477188321dc2427c58d08fd212e4258241045a3582425cd670452363a423c2310472087c6884845898e132c5d2483d907a130c25f8976907b25cc2658ba2905320a46ec84651bb920a623484631bcd18d63f68f3d1f790d2e2fb8e9c841718d49038e7d04150d261a583488fc71bec74c47d3a64e3e123e1c16721d51f06059818c8d6f1adc7ba47b786f6418a3d2c7191ff91dc601687b68323153472e4035806a06423b5c24903551d5e2c087c285ab153416a44618bae11822fdc57f137917762ee85fa8e57092c6fd42e186160b8221ec20508791c8e36490268e1b00e43954647849a38a204fc09f0c8d1c1e68588f288b7153422d45418a82320a381c54922d11b9e2a492d88d3f0e6495f46818a92382a235c58108d518a62a28e3c8c2b15247da428386f60a0a2fdc03507b516863918f691e8d1596155817f0772148c8bd451b85562aa41dd85630f661abc89643f58b1a162c1fa43458e6e146a0c8c5dd21160642085c345021639b21f5c58907d5156627c923509f9147631e8eae8a2747146364441894e262a0d5c1ad035616b40058216886f067499d80d100520e5c65182ce882717648f943fb99ee0fec34d869f19dd0fee65d869919710e5e76b838f06510e463ab874e855b0ab474081b8871733f462b848719d90e262d78ff88663085c006430587561a4c0688e96858b026c07e884a84471624289402984460b1467c8331058a00a448683050712464c918810f0aa6233c476886f0afe45646fe4389921a0c1419888f1248223e4476886f094e1a02182c3050052104c4864331860a23fc16292e7121a0c141c482cf24862ec4920831d06621e943e987f70fda) (ReplayFast.packedGroup 6 0x3bb44f68d6081b3488406c41e987f2152c09486f50fce414a06cc62301b10606150883481b3161471780d90fca168c25184cf030224844f68d3113260cd44ce893912fa263c4cd81250c1e044c22d840d00d21bd44a0831b12a506062c280d90b46133c25183670fca38bc0f48181163a27944d789f9140e275405a9033138a3fdc3378f470fa21f147d3831b136d06068a6836b03022c744f681650546103c5f981131911103e372853b0a5e103c21180652112183c8648cf3087a3082211cbaf176640d408987611f69103e37292fb078a32fa0c0cb1d030229d20f4c58501b2168c26783670fca38bc0f48423140d07a62c280d90b46133c3f28e2f229a14c44f6836b06ce1f7c8d889ed0dca0d6c67f92fb02ca0a8c97781e90702360c5df41e9967e42245a44181977642245f240d9830203644b7418181b224840f4818101b20d6c8b18d2083d3103c0c0c0d903020d6c244899c830303640c0835b0fa90606776832681b3060406c89da830303642928181081e07a434b835b22c62072207d14d02b614c47e241818a4a036428f8181119a27e20c0c2ab096e38bc481840f0302282a207c9b1081e26b2481c9e70302269228fc52501b222d48a6815b099e14c40c489f906b60dbc15583b906de1eb428f8a0a8a4b0364273c8b509ce28121b6c3a70d15036648185251c5e2d9403288cd16e227b43728d191896023460a91f718ca1bbc75d836d05620362466c58511992dc66bb852512062d940328b9d149e2e7c3078e2096cb38bc5b74903a29a15446b98525120601943728d191895240e8a6853102b606242a888b5099e14946bb8e2f16da2d945b388af07562dc2292cd8f120635dc1ad852514ee0494032854d1fb24992292c0650a9a14926c7c35b1c5e240c6c783691b42296a6c7cd8f22c60db26c7c9031c5e363c5df49039aee4534298815b0312240c0c34dab98ca036606c8da89b433e7459f464994ee4aa45af42838c920a0a6c7cb6f14b63dcc5de4d8394f642245f44d77916a139c6bad14d0aa21f7e54589c6827f1f7c09f442394162754502842313c932265de8be705aa29da457c671115d0ece0938371076507a634981e88a4b132493283df0c1e14943d7475b928e1d6c6444d738b0e38bc57a4d699ad2281a6a7cd67140d336e1b481648e73296c5358a6314ea0a8439c4cd9841e0282663c23f1a3532ce9098290891729dc4ce8bbd17a62f9c2458bf28fb728cc51a87db14712bd60ad8af50032415257ac15b20aa30540048017009a02c2457c54f0de22bd436f88ae991312dc7674c1796a227f45c68a6c93e726c405e89f28847108c4fc4789824a1e2403191910a4246da608ca451a9e2de2583c2ef198e0bec64444238e26108a544ccdb19b1294613c87ee9463304465c81e3190d289e65980e3182d2846508920b15110a0e1418a51160d28965128b9e92af255c4954a25944e293a141c28314491d06264860f00ca1d047b049bb816626ea512ca31144931a61bd8c689ae312dc80548a78742229a699c21906d91f564cf89610e263b9c69947398c9e1ce43ea925c9383153c4e04d698b1e19346b3c9f1017a26ba690cd211271358697d8a6d022641a240eca0513aa26bc49089f902b22072355c54f1ac23e7453a92fb14da24e408982ab1f5614a43554d6196ba28fc4b08b51024a0aac0898faa9a9f1bc405e87891659255e1c089569a7f3d6457b4d339eb2254a697c6f11a5a3e3433ccb510cf22d12696c9e513fa1f6c4f84d2192423e744b04c6f97aa02f453d4489927212244cf49a398de268a688cec51049342e05e89e313e124664b68b6d097a2de248ac919122933be049888e92cb12fc4b242d38dfe0b4a18bc315062d1c3e297870e990711044ca49738c06066c349897298a31a4c014819d19dd2eb65d68bb5179212945ed410982120b7a5d0cba11905058e01c880a826704cc0b14c158026447a304cf770c111e7e2a4879e8e7734bc1128d7280a7014c60a46778e7619da113c22718a1342620484fe98a31fc43bb841280a7035c628404f809e014a682c56f20f533e62b890c0937b170c1e8867f137920f6264883c99ef2d340b74cf19b7a08fc6964cef84fe1a2a675ca21178d038620c80e087b7133431340b19e263922056d27307b5000e0568003016101ae013806a8c13182487f448b816a122a090c15d0241001624180049873102427c49bd879e26f21f8c40907e127fe61c89ff23e130e60188e94930700040dd46b588761ad24bcc14d011525ce1428886911f00ac906888e8d6b1ad44bc4317862e14e2422c9730fd7130442244418882260a3c3c5f50c2e1fac3c347558bd6094461c4463806639bc1eb40e1806608e4234875501c102ae0728463015530be10c8c2e92f317e40fe8ed292e725cc25f897899bb15b46754cd5829a05ba662c5cd08d24bda65bc2190cd125ce4c184c512e52aa63319311155132b60eb8dc29947024406b80a88a0b14144d24ca1881213da5d1c5f5174532562a1901099171c4c5ab42d784320b5a5d2cba51b75320e8f28bab09762f0263ac4bb13011226092848893c7049405e848917a9141628289e282ff05640bf4ad195a228e2637c9d7017a276248cc91f017a2462636cbcb017a2fea635c0bd172931a61ba8928944f0e041bd8b3294032fe45138bca93d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192632489ed10b919263248a710c920acc7b2464990e621742c58875127229d470190570fee192452d48758b160acc4e7896116ba380c82b87f70c922cfa439c1e10566280c4d78547124228144fd89d490bb1bbc0f0c36b258e48840f046f39e3230f416f41e186420dac15986f303c20b2c58592d1256e043c08a814d244e03d407f80990166128c42e8873121a01ba439d1cb162e40cc536485d90ba22e4037485da3962d42379c2b316ae2fec58f8a710de62fb20f0c32110e607845938a7710fa26744fd8c0083c32174850887b150a2c5c2be81e090bb1bd44e7893925f229d453684cb10b921ce1598b5f05662bdc19082b30dea2a344b0883d16b91f2626087c8907b151c3088fcf218d0796849812520e1078620e86f503c22c8a0efca3103be302c0f28c90903b2a8c4db9089155d1f764f98a08870f11cc13041e9816a07a21b2cc6d14e10ace1c38365041a461c15987dd103920b626084b912f920760bb9227007a095a3f0c57f0fc11f9e95886148fc3130480341e18a8e428479941df946207840ef8c1c8fbb0b3c2c58e568fb7152409290031dd51f662a4812522fe3baa1c8c029018e0e423eac9cf16251f262658a60872316c44de40b7872202da3dbc4cb12c91db625a8b828ecf308c0718cc08eaf14bc37c86848e9331a44ab47458d0e25ca055c417015503a61bc80e8811f0b04047422783aa089a39ccba117591c7606a883c8e2f009c65141c582760712383c7170e0d1c460ee88e48e1f0364658434b83aa0d2a2c1c58310e51aae0688029216919a638e90e68c93154c7d44585912a1fda28fc37b0a3d160625c89628a2f0dec28b456b89be3bba2a5c0fd16c1150e10c87d3257a2292292c239198d147e1dc85178f5a1edc7308ef90ac6158476a44f981a2263a245c9cd1f8227221b6c36d066a00a222dc3a92045107e0328fde881b0dc41db4309853e4b8a173c6d722c9061e0068cfa811f1a1c1ca88810d0e44441ca808f0d1615bc38740d986120dac0b2840d09f20c24173818713da20cc910841f08b6036450289f913ca27f42458a0681b3061c184836b13da1b9417380d90cd213e4206841f0a2e300455d8df28a2f0b9c1848833116a163c0c389ed163a128c27c840d017a29b449c8a5b14ea29dc8de860f02261d9c535441f93da48846988c1913da2a2c32791bd116a128c4198517177a2fcc20f8be68a2f2c744f6902b25f5103627c840c88b721d48a6440d830e0c244f680d9178e0b9c45a84a3163a20cc9108bd317a2298c4f88ba7130e044c36f81250c1e46f42068bc50dea116c589806906362aaa27cc30901b20b9c45a8187229a14bc41980d5220613e2173c30905ce061a245c60f0ead122605e89f6866b1a4c7c1430981b2061c91089ed0612122c244903d1ad22ef453b8bd3066a2fca244c48b01b2163c981848b13da1b9407e92fb19fd0c261848b9d09160c24910818701b220cc28b87fd0911145e53b8a0716be2ff45f9430989160c24910818701b2147c8b1922101b2163c1ad85168a3f2dec4ed8a4f1ebe2e4228bc6ab1acd122e0c38ffb24420c9a184d22106120c9a211c4231b4912265de899d091601945034309a1b6061a0dac1b50dda0c22235c54d0f9220b219ac54d066911566208469188d108e2348d9c83131bb4774418781b2061c0c489ed237a407481e8c0508aa108c5f94455a442281a211cbd302262f9c5de87d9180106260c4818713390cd62c0811307aa1d248084187866a061a20fc11308d50cd64f686e5229a14c41b588332442062406c858f054640748de92b3083e0cd45df8c030eda2f5220fcbc7017a28846f98dad25f10cd64f686e50de2059419a91790dbe30946f9433593e22f444578bc485471b946988cfe830f27b40c380d90b1e31bc0c39221031203642c786f1066a40f404d894508aa4be487a88211df2494c3ed83690546059219ac91512de3dcc49c4187a29a056c2988187018645340ad855701b2161c2a8856b03121b946988beb1bc10a8e80e91bd207a163c04d93010e7229ea0c4c9ed0546062406c8bd306d6103a151d221066a2fdc19a82a3141620cc8bc8113177e14a40328710866b062419a914d0a620d9c8d88c16866b0a8c2c780bd05461bc40c4914d0a6246c48bc89ae854703645ea82a301b206241b389f1171a2d12151c1890dca0cd497c8cfe831348844f68423031227644198b6d00ca035406c891916f22e3c2a183d5022648b43ee87e11ca21d1420f85271c2d062621189db13da0a8c211818903ce145c2448b9e8a2f161c06a8a49229a155c57a92dd16cd122637882a3084645e40c4c0d90b1e2f5459686f1182245340ad85310aa206245e3836f209a254441d44238846281c21182a3106619242c380d515ea308c0328bbc88470a8c211835b15cd108e15180d906b627b42c789e3091220cc2114489906634ba211c58701aa29ec5df8af525b904fe91c851707a6043c09f882c85470a8c5ce82a313da4a1c4e342a385460da406c8422881f029c0b242a386d203640b2840f0d2e19a41518c2519f50a8e1ad858f01b20da40b2829f1a160d6c151443d89b622d2211c165014e2f4a207c36901b2163c1ad81651a16103c0538bd4881f161c06c86f1081e28147b6914d0aa234b2207c35b06d2059414f82a3877a1ebc79e87ed064e) (ReplayFast.packedGroup 6 0x212c12e81648e830eb41418ce08e3b1aac855470b91fe130447646df80521344115c6890455097e12f875902c910362a3833b86e2103416d87ad0f661e9c357833b0b2d0b3616680f48c9305e422541b58d0e1fec1d081b5052518c628b90c48c2b151c88a46118a7a15f448485968bbb14f42be85970fee3cf464a40c5818a03ea2d0d0130d56062a2c2c37302523e6a295c71306ba3b9a229cfc70ec2428a20ec06f1e150cee2b1856106750f1e25a8549259630aa1cbc06524be131c2c243958c6245821c6c7ad0f66052435791f887130fe42568545024a40348ee41d5988a07546ad420b983635fc69e8d59041637a21c1c23b0482324a1b5c21f195d0ca62a384b3132230aa173c4690bb908fe64b823f19f50b360638ad285670f3426980288553136491b41e183c221144bb8c75132907962b0838283c31fac38e8bb5097a2f220c1cac524ad05f6779922c81733d0c584408d8afe1072037c57f0afa2f1a033c11311dd00761b5801d00ce4b541674067872e0076033817d00de2c2c08782cd06d64adc80e82b303c202e4167831b003a045c0c1808d0636060c0f28bfb11fe21cc58f41e58636060c0f28b2716562e344e241e58c923ca443a4183830628fa05cc1e100ce05f40378b0b021e407405c82b3136e2a3450e8ab714522b02037c2cd06d64adc585832100dd05f605c8067056607840be831b064232640f28a3f011b26bc0468a2c83cb07940c1897517f507962c7818303ca281c602879f164d079660991ac82fb2afc4a08a8d143a2b041c0817d156e161c8a99221106620720bed14f08f22a1418e89b68173019c0be80b883072d8c4ea8b571c4a2bda0bec36b059a0e2205cc0b900ce074419482cd06d64adc58581d100df4b4408a814d244e03d4743828115be01ba05cc2b303c202e46028a7716be26740be8789140d05f618e902d164d02e60f0817d14f61bc449c81d100ce0b341b58183135e02e4531917914da07944f68a7083cb24e4031857f09821d94477841d05ce296a0c1c6f1056628fc3898067059a0dac18e82a9017228b42a38a6306fe15fc456417d871a07840e88067059a0dac0be8183063a02e41ca83c703ca04943f08bd4878f282c95789f0830707841c6817d03a2060c1944395817a359c0f28bd48307019c166836b055202e48d492af0fa905f60e88067059a0dac159817d063a02e44ea8b45024a1f8405e417d85662d8c0e8806715ee453c5ab80bd0552060c0be438d83c2267c37882b312c20e0438981590e4a20fc766902d12a60c747f089208553019c166836b244202e40a241e186d6019c1668b208307153c0c189291476288c031858722a6406c3f289ed024e1bd451b8a33146a2b4429541838a9e02f40c1858722a6406c3f28b3712b642245a0418392be2bc45ac906119bd05f63f289ca8173197c6d79312811b3d0c53d40678172019c0468abf0642078205cc2a900ce34541d780b900ce05f468a818303c10b2e5898b451e862f520c1c15b071e0c847f48183156e2aac55a89d118610aa691081e186d6019c1c792d50ddd05f6033808d871e3b5c0e8832880cf0acc0f0831d0636019c0be858714ee2d7c6008a07157e0b2c4ce806305521d6c5f39267177a023431785a085970dac2c382cb161627b481e92b702ea4874804862f1c8625e401e80f514a2095a0bec06703c20c6c18e8a7717f630045038abf0a920acc5af8159024a0e344ce82cb1616043c30a87611e7a39843fb817d0b3602cc752438d8a92018c8018e0280cf019c165836b03c20e261c683c6817302e45e8414594e202f45e54067871227b40f0831b0dca019c3858ab480cf07841c480670a9e161c159839500c6114c3088a6d14ea4be4089926f104620ac71f8eb51382051453185291c5e1d0452d46118636049456380b50fbe18448748cf525a64322229cb51147e2d7436f919a872b163c1b582b312c224e44cd80bd0c22261c7e8913b1d72267a033c31b063a26dc4908a050c22163c6b38e2f13ca0234317806687130e241ca81e106360dac1598453132e29c45fc8ab7017a0494308887b1795114e229893914ea2874701883d0fee14a47ea44538b1604947bd885d205221544cd8905120e300c0c886ff1776114c0b74855824a40a40ac858b106e215470187f30fee398479e8fe102fa439492b836f01662abc5608aa31c6e419a42ac58b10ae21544be899f224a1bfc09a8453259a203242ec961151a21745ae4389872a162c0f0831b063a0dac1598921136e280c4ea886d135e281443785230c22282c67a8f7b0dfe0e2243dccf5118e43a21c4c3890c5e154c22986c2872b078418d831d0dca0e5443d899721ae29c45fc919b156d21ee43d88819dfa29b243dc1251dfa264c55a8bef10bb495c79f8e02872b450467f41e18566078442e8395161627b40878b5f164e19265038a771e522fea1cac2b303c20e54165836b10ba00744f692b71616045c194810f0c9222cc8b591608c9305e443d864922d649d2324c8811e5240cc47f86489103162c5ab8b5d118220dc765913f167e44cc5a2487b935e21d64ea886f10e740cc324d13f16510e5642e89ed0c9228b415981e10c922c8c4e2885d0b1604944a98b1f15ee148c701883702b22cac3f987f7161e398479e839502fa251c30a80b3162a043c71b875722e9)) (q (ReplayFast.packedGroup 6 0x5922e4c2190cd5085e10c821684c309840b2425b84b605922e3c66102c906a60d481648b8b19740b2425784ae05922e1c2190cc90b1e16381648b7f1aac0584525a51a0592118c525046110361ae840c8b730364963409d83e60b3c0b78219248e00f42c5884b1b4602740ba40059d0a0012008c0110c910e560088394870b00441c2408f8022023a2d9c0110c1116c60088a3c8163004405845ad80222b922c9c011158514a600886548a27004444f4503802242da27fc0110d15134e00887e289a300443c8448f80222c62225c0110895123600887a480f3004403c428b80220a2a231c0112289117e008928e889f004494f4135802204d204bc011012d11060089160826f004409b44378022187220fc0111dc9103e0088f7687a3004477f43cf802220321e6c0111c850f0e0088e46875300442e440238022008a15cc16f248e1904989417d9c7e05f20e7ccf104820ae2009c0110e6216ac2d6868708be085c00981ce841b08340b2439184be09a48e94383881218aa1b5cedb16d22e042578b9286d3179c72f4339a1724a0c4b4433186d63302190c01d05ca059218dc23b1a250c0e04e913a857308ec69d41ab8706316a006c00d06360d9c15c8331075200741b48641256605945a681ab17e20f0c675400d875200740b2800d003a05941d4839106ce0ce406c8a0106620da40d58437059e0c841818bf11db230921e1c22d11c2359428188e285730da41e18367003a0ae21e1c01d02ca00341d4433186d20ea41b3801d20b2002c00e816522360cc21d4d2b319f50e4e13c80f4846334dc1188d9487232c8c3278b1286d34acc1214339a52a2d12181ca750c9e298a15cc2b9035506261818189067212ac25a8bc88673320c181d27d060612cc25b8980860749f44bf84cb178106265ed844109822f0a00bc01703122322158c54923a9066e0b0819a83130ac40c488bd06d205940ce819905cb32bc159c225192d062615982e510da4aa40c4888285cb04f41c8888305ca0c0c2e28338872317141b9830306734374158835b05663c1447b43038566043c08d88f71ed6242a177c54706f61e12174d31502c9066e0ce819f114d06261ae8549067622c40cd8139074a24443b4871306ea0622172c36f06e20dd4172902310e10b960cd921f10bd0b160988318857f325c66482f119fd0ad648090c685670acc47e419b8dfe066c0cf83a902720c62159c0d9056317140cc85b3033e1b8c17442a98d7a097a14dc01711910966158816484570bbc2894221833a066495b829a83c309641108164802f005c00e8165033a06643e94017878a00740b2819d033e07841a782b3055208ac00b42b386c222f2154c19d0332007414dd18302c9078600e8165033a06641e19182802f07840ce819f069e00740b28199001e066c00b82bf0572212444581a31a56340c18188a1063a21840438063185107860ce819f069e00740b281991ada349c0f081a30572222a115c01d02ca0d840ce819f067107860cc819f1b1100a68188164804300440ce911c803f08ec6874019803a059400c8157072500661b0927a8023243411583cd002200644768857238e48c42c58a7d10de154c47f870b1bfe236c0c887f70a521fb43e28f3d083e383a00cc8dd00320084008801f121a08ac01483cd238e48c42c58a7d0a622b5c247809b10b621e441b887e804308ac1548028803308ac53e85b10022243411585b92462154c0f0862709fe236c8da8906802316c42dc822b2462154c36f8627079a00a42698acd002200640448531003e24340108e4919ea33946118419118603f443c4021803e232c14d86df079a00a4269801f121a004401085c719821aac67382ab058a210a14dc5c300420acc98a82e5053648ec129825105d1007e00f822b14fa23fa00fc22b2462154c00e88db003e23c4476923f24be215a00fc22b2462154c46d83cd238e21bc48687f70fda007c45986350636224a00fc22b2462154c46d83cd238e21bc298890d005200441e88021079e007c00c9171234a241c42b8ad71ec649d47128912856708ac01483cd07a216fc2d8858909a1090e00e823f02c908ae014822b237a488400880190b0e499c04485b10b72090c313890705660ad41c88065188a12344864391805208ac2c3926711b50ad6115922110dd0ace014822b237a215a121c79f045708ac465824311fe16c42df88f911da113c331890707220acc42b8cc1056a0ac420742b591fe090c476844f120e21f48d587f70fda243444992fd24dd0ace1e682b3056a108a1c8c90d0f4e00a41e885c70556215c1c890490b26244a227c24311da23e447f802907a222ac46d92fd0bf5090e36f85bf0b6248ec332845d00520f34269876125fa24342e185b10dc216e4313822b1bde113c0e88907079a37842e882190c1e230c4268463006a0aac0498d491b52090c6c347a78afa23e2115c8ff0f4e23e448680290dbe23b411584d7118a236a115c22b00511e9e47c801d0faa05922c9c8db25fa164a159c9070b7e16c43328029079a0acc92288ed1bba12fc1ea87a71bcd1f562df85b10cca00a41e6923b248a23b46ee80a710520f5442b87a789b2236a3cfc02909b608aa3c4c15b0eb5123e24788fa8ecb0ad40b2476180520f341e8858d19851d6e06c90868eb34a240b244d19efa11ec268866484bb) (ReplayFast.packedGroup 6 0xed666d818906d619bc12980d9003a0ed43188bde876b128c06c835b05322f345a18b75103a322c1ba89810e4e21043da80e7076918c606c84a3003a12ac300cb9704a603640bf840b0acb2074538446f81b229cc40e899886d7062431b86090d2a16dc1b58cdb0e3d0dae304846f01b22fe4129856505120dac290456581b22fe4752852088df007425182530aca0a2407d828908de16b61d290ab25c915960c486370c120074126825319660dac23785ad099612cc27c446f81b214a40bf83af099612cc498436b8c1209340c4863704a632cc34a86010bf200742518017018603041b585650c62110c1f083cd08dd18c62ad801d01060cb22b2c565088d16b62c284b70815161606c8bde8a5314a45c084b712d114a626584b312cd0ebe1d784b7046114865f284b51335062634386930c6e128c06c801d0a52171c2908739031215960418081065914a63438693003a14a45cc80d9172e12cc5c34529803a1a4c34380170b5a0dac27f828906da128c129817f14ea14a41d784b7046203e40408083064514a62598a6a86d703641b5817f0a522fe452c84ad14d114a606c8529075e12bc52b4529898a12cc52945218b8e2aa439c43af81b2299c0bf8b808533036452f817f16e908c606c893312d205fe0bf823105324aa41d742998a420a641ad85290c623012294c23105320dcc1ad8f9914823c1436b92b917ed14861188373074e33821d7c231065e0ebc14c815906e60d6c5038bd70136226c3d689210afe498c2b28a0513e219844fc451f837e0aec147440b81b2265a118c2310533036407e8bfa846305fc118852106b6336c28f829f05320c7c3188ebb0816250a28fc521046205fc1ad851f19b63aec6028547077a1ecc18f86af158238242cb81a317ee15ec3c88c9688171e8c602417f82fe03f4593423182fe2bdc29482310a42102c4b0831f20be2a342b787150a8a1ecc3578e0916a2152e08d886a88170ebc20545298a52152a2a2c35b0dd514a61ad8631046303641184521836a14840bf80d9163e03642908a030a423aec06c8bfb1ee62ffa290c52106b618c42a483af0a52026c8b183af06b6267c66d832d053e0ad466082bd180514a61ad863102fe301438c905f164d14861ad80fd0a4218c4504452181fa05fc75d89c28817026c5af423181fa2d520dac0fd16bd05fe1ad817f19b608c472a8585036a46fc4e941b58b0a0d6c1188e5502fe336c094837722563c1479b83b70a8a055c2b187ad0f66398435788250b3202cc25181b5169e0ddc0948f370ac60edc3d986af0b322cfc4b0874309822d120dad1d9036a2ce2118c12906ee3e6c0bf8cdb01b22d5a0dac08101ed05fe118817f036a0d6c72a812906ee3e6c3188b60836b05fc1ad82311caa0ddc0b091bf0c623c1450491d917e905fe294812906ee0ebc1ad817f058634cc1db87ad1cc21e7441280b3036905fe205835b04620ddc3b986fd0a4205fc0598ec7104914861bb83a119c105fe1ad82311caa04a41bb8521054246fc0bf8f371e0a274c0ab91d9169d1486294835b046239540948be316b605fc85282970d8e1dbc73080830f421fcc8948e1b179e1484778477386b6493a205c52906b608c4205924f0dfb0d6c1188e55177914a61ad82311caa0ddc1d786fd213a1dcc3d685631cc21e74412884b0a5223ac9318d33109a1ff45f1484d816604a418081b5057a0c92425c2310dfa0ddc84e8517133e08c41bb86fd213a1eb4730882501661ecc357835b0ee6158c28b88eb24c63d445f48c03166a40ec8618ba88dfb0a7c294c35b046239544ce423181b208c44cb80d90f462fea118c0d904622fe415083af109a2ffc3328d3302c20ddc84e87ad1ae2029c5ef930d179508c61d78d33109a03645ff86fd07420ddc0bd801717f61fec0a285330df23cb42948bdf0462265c14f80b51a224272149c84b075a0a4a426c6f72535212e1478341052521161b98f0883970adc00b824d03961342118ca9d05861ee411846619a661982421c41f02e11e6e2a4879a907b4aec4c943eb823e0faa419c6d725724bea415c5cd0bea077430b48238bd6170a04ec09d0039207606180fa901b31cc6c582f31b511c760ad913a8433045408c80170e39004e10c80128fd7086462942b984320ae20b2ccd902c91f8e10c8c9e8fc33c8c0b24387870e059200ec01d02c91f7e57081648fab08646cd47a7843233da333c2190ccd1e9610c8a008f3f086463347918432313a3c2c98b02c91b1e10c86c68b27164c0b2453f843214fa0b3c16702c90b2616481648ed3086446f4761843247d239bc2191d3d1cc610c8f1c884b0864212470b90b20592383c21925790d1610c834489a313440b246e184322d3236fc2191ced1a9e10c93288b7b08642de468b84324bca335c2190e6d199610c8f108cc31a9c0b2465f96020592111c2190445197610c903e8cb349440b2417782ee059232bc219248d195638381648c93086490a4641843246ea31ac21922ed11de10c84768c57086473446278432399a30ec65902c9170610c85c084ab09540b2425184a205920d3c1a702c906ce10c81b284a7094c0b2424f849e05921a8c21906a1093612681648497092c0b2424984920592123c24702c908461088164848b09140b2420f841e05920d6c2190359183e32b8164856f0adc0b246098cbe))) (q (q (ReplayFast.packedGroup 6 0x100c1c290b0821b0954129824d029604340efc6e5057d072e00e832702660954129801d05f5052e00e81cb065a094c12a81330396077c3f780890296054400e807d0c12171c30e80b903de11cc00b832503e2164c34a86fb156507c600e869107fe156482582ca83df11b400b868f07a205aa0efc08902a202e403e861d0b8e182400b801d050a180c4438493062e0c920e5c1330172022403e861d0b8e182412a8253002e186410382850c060a1c2c981c302a2052c0c68745110e124c29c86d10d9208aa0e1c01d064d04ce03e8609003a171c30e8089026602e412682530386077c0e5810d15c60c940f8828c83bf1c8c7458eb103e20a340ef814b0859077e19383110859072e12a82be838717e41ed86948267005c246836d1e320c94193811b02a2052c37286d5086e0a72044c07d0b8e095402d8e7f021101f6099807d0d6202e203ec089049a094c086807d19b63c62086c30d06160a3203ec08903861b44369807d003a043439681ca821b007404481c30da21b34369807d04aa1cd408641cb867e0eb2086ccdb0219070e04481330b8a09341298017003a1344170823d0396070c192408b850645ca044c08904aa016a044c1df026602e435c86b10b8a183c03e824d04aa094c00b801d19b602240a6808b040e186416f81ee81173d14165408999b6077c09980b90d721ac42e2860f0d2e01f4126825504a6005c00e82f1006e440404581d10522022465c8c87243232f2148c0ef05220a3c28f82df0759022e01b8d1f01150bc60ef80b902661ae435885c50c1e09541298017003a0c4c207872d05e216c4103431399b604cc35c807d049a0954129801d03de0bee30c832c83df00741d682831a3630dc6b18d93144e33ba0efc01d04a60954126807d0266183c2e280b919b607bc35c86b10d2e077a178d0db064907be35c86b1220207bc01b8979029a347a0f7c037002e05340f7828d051e03bc83c8439085e16cc1d68311062614e216fc40f0b621cb20efc1df184633f43c68cae826704cc12a910b057d0b2e50e817f153108ce37f83188457095400e8cdb02a906261158d29031236da0aac283075a375c69c82f11b6104ce66d82551bf22b2c73191d706d20422086c2831bae34e417d8c788213239c64b407d80fa036400e80b919b63d6416f8f19021204cc98c80d109ee4a0419340b9817233b203ec2cb04aa00741198ac90192033400b812d1eb2107c086815500fa1aaa119c0c9019a005c7ac832702a6107c2aa855b021a08cc02186aa8597007480b8299a1560c9a118c68911e9062617d8c7680fb01f419240c582b60b2a05cc0d9017208c45e5836b04620a640bf8189018a128c06c801d0c122fe426484b7076a0ebc8178a56876b2b3c2c2436b846206242054339802e154c1f583dd0efe069408b85be846302e40c482310672132c7db86090a410ce605c829902fe128c12986c70462062419c84b3131d0ce60c4860913350b2e85580cd0192210a118c0c5094608c4068849d0ace127a118c0b9053205fc0c480c50462126c81787c9125d08c605c829902fe182453140b9853205fc0c480c5094602e411884c105963f0449c42cb8462129c2608189131d08c60c4840b01b2130c5fc84ab17be02e414c817f01b23f4c53840b9853205fc0c480c50946093412980d9105a08c425e84ab14ae2eac66d916d01a22cec5dc829121560e9405c89e08463062414c80d9105a05fc06284a3049a094c00e823112ee129466d898912be0c14068846f052242ac1d2891b1e86253a14cc18901b200741658299239a13042c042998596007406c80c503120a6419c896909562e047e98c6b14950ce600e84c112dd0b2e00e80d9018a062414c860916f50a66165829906710b2e165896909862fe2165c4c1097e25aa14cc299059640bc3db8b76859714a43b6896a85332fe45ba902f0a51062614c817f0312128c12980d90ac90a660c480d9003a2e5a0c4c0c50946094c00e881d03120a6425c84bf094e128c165817f14b238cc53442cb897212fc2518b9b1c662daa14cc1890afe12e4253825309462074062824d003a0a64165809b1dde2e12165ca470a12290a14cc81d01aa0d6c0bf829905620dbc14880c70cc10a6607d80ff018e294c04089a88313094c251881d0312182453181890c1200740bf809b16f1062612984a3103a062453a801d02fe2e620c4c2530946007425980fb018e06240bf8b86831312cc25186308207103c92540c583120dac344801d05320ed434884a304a6005c66d80c508a2164c2c6847b1dde040c85c817f059605c40ad849b8936132c2638a58893724b4262893485971634228803f15d2045c1c2816524aa126a081c58d08a2005c71b92ed16360f8414380cf070a0f347c986cf0da605c4081811506321bba062c689094603145bb8eef0f6d03160bf8a630946031406890ab123a41941654299876a00740c4836b01b20d6c66d85a905322f345ba8c8b20ca3b9c58845a9803a128c1b580d9172e114430080d102b616a2300c17f01b229c21dac36b0d12128c06c83b517f2130c06c801d0c010ed61b586890946094c00e84bf09822e644cd817f103a29d21b5c253003a0dac1da86930dd6129c5c346eb96f61a4e251817f0d26129c25a86c7930e20745314693978a05fc25184c10cc3263c318c81d14d5) (ReplayFast.packedGroup 6 0x6c1a285550659006e00d82b7057a0b0405c86410cd618ac34b81ad1a3237843c58df2871f08b46f982f39b6a0bcc64043819ade31c41798d86835b34646c3401b856e0af40d685af0dc24ccc160826504c6006c1bfc2c50a5e3ebc1964019803225c2162c325058a0cb20a0c2b705820af41bf40b9828202e415b81a3192d0ce600c893a8613036c6264141857a0b0415b837f266618ac3458141017205fc161830906720e0400c85450f661abc92f8e092186295483a8bc6870305fc49d8a6f103e151219cc2c1057a4c5c19643098b161f8a0a0c17f01b229c416082bd028204f41964141a62e036450140b981b202e415e8ab68173050413880b920460b0c15e8941057a050405c80d1056e029c9538f0124be3824184838f0b350c2625184b5154e2a7c19c8aac81730504059817f06b60b0c15b82c1057a0a5c05c80a7142a0c244d08549077a1ec43d9875d0d5e3b8c2cd8a13096a469c50b430982fe0e920a0c17f05860adc15e8141061200640c5838113420e961d287ff0f6a4a9a1d2d0c31c12497c50a8a190e86284a1c0c2bd058605041848019031605fc1ad82970a920ef43d986af2186166c50a84b52076285a184c17f06120e021c7c5490a8e26d21c0c2bd14390c260a082bd05820adc0ad818f0a6e2b0434386650e69050615e82c302fe0d6c14b827302820ebc1dc83ab074a38ec1848381071e2a1c1d984b5154a3e8455843b982fe0af450f83a1074e283c0998a0c875f0af42a4854714360c261d590ab1371050613982bd056e0b0c0bf835b052e1c8400c838f0946131c25a84c1143a42ac1cf81410a921644431848a82830dbc1ad83b90f661abc70487af1e7a1eb477c8017069a0c2421090ab074a26cc5418a81028229fa1c7c36f06b60a5c1c783b90f5a1ecc77c86af0b32166c2b085fc871f0dbc15e817f06b6287c8558e0513710e0600c894286ff1a1c33290e306490a2e14588a3149a0df4581431d8b5e1b0a145c8a3166108a61148cae84a72dbc1ae8b3e847b0d744ea412d933a2484096823d1e2a1dbc3d08371229104b64a98f5912724aa449041059012264a027c04f0799006600c812d1dda041449c412d80320d9c4a9896f081604b41ad8147124104b600c81051d8224e2082c01906ce05fc4b7401986b6094c4b0801902b249ec4a9401984a6254c49c8961020a00644b08f431241006600c8d32820b25847a18921003a25847e6883f0d5e0d6c93d856306fe094c2058017025a42ac06880cd0192107c940828b131a04144bd428b8166102c27c855f12f9094e4b0828b1326094c205831d1fea25b218ec28b132648bc205428b8e26094c205801706b60c74974838112da247c1ba8e050562128c774857f0dda2614145897b095a41944c64381948225ba18ec2530e920c744958a41126d0c76205817f12da151c82684791076245c3f68f072571094e205838f12c224e41c0899d08f20c74490419781c612620cac01d196e0b04129863d003a065400683670a3a1fac2e487070bd61da41df80130c8a06240b68e5a8027067400e808f21b60b3c0094195803a3404129863d075e00720c9c193032a065c6a54253803a11b421c825302de10e6236801d0872052c32086a7059d10e6236843888eb0804759446f9b1a08ec68e431b980e08a418d446d803a0b0465b44398fa600721edc6a10d3a0f6a21bc63d0b8510be01e816e885b05bc89d8403806e0f321ffc58d07a1007e39d8229003d0f6e6e2823b1a850f461e6817485530aa412b43b58c7a0ebe2f585c8875335e439b81aa86d7195c0b743698dbe190436043538d7e1ae40f0434d86f20eec3d687b31df21abc8c28ef6850b0a141e1433f8afe4baa19dc56d1e710c5e092837b07763e2c3d687af0ad23be479e91e90e490c4e4348aa0844b08944ff41e9896207a2166c1f305990c463828256850b16ec142424b8b7a01f20b2c6d30495032e065816485f7211c12d42f18cba01f212bd18304ad0b7e1cc82fd07860d4c33482dd075104fe2a6813e83b7076c3c342cd8f4e0072130c7890fca163c4c38939017a267211ec789127107868e9826083530adc0df8285047a13440d481e0853b03642c3918d0f120a741668b5f05be0d7442242df853a29dc166ca410b1e02f451f429d8fca0a7416685a51032136c3c485a509462f1c531898717a62f141bd892520162082166c7890fca298c3f2829d178e163c1bd8bd31c9a353a14ec7e50f1216e45318bd30b1e3dcc6a74291802e056c9828b5301610a3624780b0850b16dc2d582bd0e1109561b1870e84a7097432b9182849b1b24371424b869a1912115c1a704c107c60b0875a83df177c2e441cb803a0cb20b5c7070495055629791068297052c0a8ccfb047233020a5c5ef02961634995414b829618d40b8414b8f7219ac2b8857502a2191c96087eb0f3e11ec358814b077e46220a8d11b06a24c820a5c1611a6504ce1ae833a8233333c11d8c8e821b1ddc8f840c581c602a205cc92302fe24f2044c6d1159501f612a8017003a01f42e3861d011202e423680c5029a336c193836d02d61c7c36586d3057d031603e80b908e6072c8e38089039605440a5813300fa02e4236847508e61874304825504a6005c00e810d19b6045408c80c51d920b340f7859302d61c54365815483df005c06c83ff09fa)) (q (ReplayFast.packedGroup 6 0x7404789db00960034124801d002e408c5c8858b02364ae457791c7011617b427f408f8602012c0068249003a140404790230dca34646eb815505163d5c5838f24811f003400e89da80970034124804b0dca0c2c02586e5001a00741248245011e062417082770b5e1b4c368827f061209f42d68292811f00341248f19057d012e006801d04fe012c7c1808f02360c9a047c00d003a162c3ab872d0e2a21ac193404b801a00740584019811e042c95c8697001a092403e8245003a0cb419381d1037e0c04025816504fe0a0444c800d003a4ae419390db065a0064006820f048a007400b824d0396118c22791d680330034122801d1a4600620b2c1d10d2e1b0410281651b4a349461d8d510366369a0b2c16518663574683841301c61e520b2c16d03723a143c982af02ca038c61641658bb605920b6cc490092038c0db416583721e043bc91f0809737cc6a48d5f00964bc414087771bea3a140dc410b811e0034124807d048a00740858165060205b46d48df31a9217640cb828104f21b046fa8d5f0696074c62582050595065e00682491a9200c403e8df30bb209146d490db003a31946d58091003202a43a8877b23e2074447481d3065a054c0408d5f0ad618120b6cd1902fe4bea025cc651b5236ac6af804b036d0596085808f001a084403e8245003a005c192832705e605544ae845f0d0e1cb4310840e82ab0eb41418dd68217003400e815b0216405414c410b801a084403e8245003a005c06c827d0502033406890230d820cb419386210c4a186c26981390aba101a047c6e5001a01f4122808f0d8209ec13f8213041e092400e858b02ca042c00b81550d0a1b241628c55063105960068249003a4b8421c8326811f084c2f08e7f001a092402d40138dca1c8c196862d064a471c09884291d21003604781a30426023c009800d03e61e5a047cd33078a00360068213011e003600681971a65023e0a5800d002634ca006c08f001a0d9c32381950b1a05c4109870700164a443138165057d023e00683670e0e191c0ca858d02e2084c1df801709fe1da40059291057d004e1a1805a801b00341df8012801b0d9c31386e52236162c1a883391e9a023c38a82230019004e1b3834502da22942e084770682085c006801322de396a1a2c367114a1ee43b5835917e20b3a1a0c6270f7212020d1c367032f0d141248341032e1b843b0845d0f724cd40f581a28683065c1a3900e832f0d1412483b5032e0e3c0a84197868a09241da834504924cd41a18341032e203413181f306fd0d161a182be8513162c00e801707820c9c08d855511524ae42258757063a433c397872d051244c41a243c199b6007400b832702361554454844b05060eb451380188163005c124834104fa083c1e0811f01620eb4109830b86160afa1e0c27d049216b41d6830b00b506c601e81b08673085c36586271d5904860b7812102e905361e0832d064a0c2c3b2827104ca0ce40c4814d01ed10e603e82130fbe050412d86c112ba0a04855808a884337743518dda867319043708338844715cc6828459044617b4374416b8b1a05d48c6815f02d508e611c8cd3046a32ea11cc241047232c2205ce6302e90ffe01c8c2e87b3397c085c10b23ad0f5e2c68cb6877315247a043b38a92483a1d7cd3300f90e9636b92b905e50e4e2a48132871f07cc370438b84c60e4a1c0d209141d0796911856303c90416698810486b3163479c8480868b25bc0bf893885e720cc0bf8d18836717541a540c58066175c234865280db009c062402d8b9a1a8c2fa8049005a10644158803100a201c74287bb0e9a480c1eb83d900da049c233906c832f0a5c11c8235043e371c6c2814b1be6065c01e92ad05e5065e11c87b91bba06cc60785e51bda4cd40f58c47032e35720e5d16b03950bc61b18b988497092c1784339871e0e02184cc510e590b9e13e82810e65093607a9131003300640bf833884270c241c5832d064e06fc74686e5023e084c442834484270e2c18483270dca047c19681bf06b2050400b82e700fa179c8ad8d330fa6093431f8213063304d418c42e787160c2419681d106b2050437285011d1a2294173438b86b20504372851122360074047814b06ce1b2c00e88a50e6e1f4a1acd11b05e20d6400e83c5029622921acd11b05e20c2474686e5065a047c1ac823f03a21404173ccfb19ca0b9c64b4359864e06fc1a2c70d036233ec672846903450c263728e8d238d0b5e0a082d682cb05942bc42c19dea20c215ec3851f3e008a15bc1230a0508ee96883fe8283050400d82b7057a1e9a0d6c30b061a0a520d1cce519ea308c3b88c9a8283006c15b8d790346006c15b826904ce050435e81ad19ae0464160823b06110b0e06d8c5685830b0c160838b12cd068e15b801b02820d1435e86b305860af40d683631a6a37246df8c5d01b6068c243893e868b099c6bc41ad99ba1272081c3a102c219a408141ab86c642ea0a0c01b03560ada05cc39f230d019e2be80668037050405c80d9056e0b0415e81ad0036068c54a8a9715363fd4549401b8036325a0eecd411a0e077461641ad85820af419692b9057a0b0415b832d064a06b469991c70bda046c2c5816107322bbc8678358835b0af4160832d0236098c13282bd05820adc19685551a661b0c1a186c90589006e15b82c1057a) (ReplayFast.packedGroup 6 0x1c12e41d3800e1f0a0e5c0072275070e0038e64837b001c98941bb800e4a920dcc007102106de00381e08367001c17a41a7800e0bf20d1c0070d3d065e00391868327001c2204189800e449a0bfc0071d4505d600383ce82e7001c4004171800e33320b7c00704bd05b60038cca82cb001c0ba4163800e0d520aac00706ad054e003834e829b001c6a9414b800e372a0a1c0071b2104d6003801d013a058411c8007003a065432b91da82630d845ab409d813a065400e8131000e0c0c383409d8486001c2178007003a02746074131800e0dac6bc410d943a018c4d7410b8c72208a080c00711a103865088a8f0701036e0038cce81b3001c68640c5800e095a057c00719ad02ae003823a812b001c0b7408f8bea1dec39e89831fd9022e00383b080fb001c8c1863d03de01e60038d010c1101b600382cc80b7001c6568d348097001c0b94039800e4b1a000cea90f1e1d4c048848701b602a40008094805f001c669402d800e1c7200dc00700363512012c0071a01006e003823508dd004e2db8e9a801b3344003c00d000e0c84003801d078a052c0a8804b01161902003c0ab0026001c06c800d19fe32bc74680930c660314672401399f6006c1d7400780720034055807d00b6093c03c8007188e36146d28d5d00da076402487510e9e1cf424185a70375001e03c80d90156016c086824f00fa0034047878320ee4b0401780250d9a001c071802d1a9a355c0098093198a356a016c0ab00fa016c127807901b2023c3c1802f021a41dc01292c10d9a001c0ec80130059001e00681931ad631cc2118d9d1aa2362c0498e6b079601240808006811f093c03e800d03a207ec047802f004e02bc6b5842301c239aa057c00d01c600b46a68d5b1aae024c662402d80fa00340578d7d005a3602057c027026900be03e8039001a30d46048455005e02ba047c1fb034e04342f7824f007200340478c35181230ec6198c450c6600bc2e686a3015e076c22e83f0811f093c0478cc081c300346b5807d0e9e120c070408f83f60034047810b1b01023e071810d001a1734351808f02163532047c027034e093c01c8711081239e404790be80f3016c0f5832501b202ac086830f062a3afc1699077004a1e0c1278039026201e4143818d049904c603e8039001a30d40988c4680f30364055805b021a07ac83b80250f06093c03e800d028636146b58d7d0026038c03c4143812604d46d28df113d601b209ac093242202bc3c784230ea601b2086c24f021904c622a80ae80b702ac03e80d9003600e467f8cfb1846325c02d85d925c20f64180830d0bc2326c5d18cf4821b01f401c800d1b0e312c6d4810b1be5036601c800d015601f406c824f184632bc67d8cc10217024c44e806d812601b2070d2051b490366055807d0dae006c01c800d0212325c65782bf19f63c6418689dd0d6d02ae00d8d32811f0a2422e830101b2000a03cc0e11b01006e0068cdb05ca01e400d8cdb02c200e400687b90d16023c6388c0918f631fc2e8822d0126320405585eb18fa1af41eb853e811f336c0068885030d01e666d8079011e22140a8408f8036336c0068c71043e31ca00dccdb001a0cc4047810f19b605840b8858d0035023e0478cda8037006c65b40d98f8e06f2058d0a911e1023e0068186811706548d082ce80f300343e9808e8073003401c8079003a01f412d9331001a01e403e803904b607fc045801d002e0cb437281530d86162c41391d70d92013a045c00d00f201f401c825b003a4cc40844079807200343e9807903fe0f1416b4079811601f403c8cfa8117022c01c800d002e1f4c44680ed01e60f1410185df0d76092c0a681ed052a18dc33385f91d1e469c443408b811600e4159808b00f200e4006807d04b61c2c6a38ded01da379c2e98c63016237c41378d5d03ae1fc408640b18cee3aa2047c07d04b5022e03c8039001a3614172807c80f300e4006864b05f622343b2403980f2277c3d58039009601f40fc87831016172c6608cfb19ea339431986a30ca101e60068cae809730bc0a8401983f2058a006c00d041a022c0bf804b001a007406c801900f20c4c5388a2d147e0e4c16d89af1b620e947ab92e102a901e600c804b2046023a00cc08b02fe012c00c80d906b602c403c8bf914ea2d7409c818d050243544318c0280f3012c78d808b02fe03645388a3f00f229b429e810b14f6104453b410b8dfe012c39787150ade4354085827b265e08ca03cc10b011605fc51f80b100f20dd40988a7a80f30364045817f14e2012c006807d048a005c1ad8d971ba623ac35289391c0a01e44d741318b160364538804b21aa1bfc397827b0e2a08cc53b854b159626bc34288370aa6296a085c08b02fe28fc06c8a7101620d6c2988123026226bc2a4859710c61fdc53d905f1e7a15bc38a8143021e044c3428a6c8163022c0bf800d002e03640588531027229c42bf857d14c629b41f5820f026902c6045817f00960064006807d002e03640588a71147e29d42bf857d14c629b40858a7b0dfe1cbc68283e906d9042e2b08563001a01f4122820906b60dd46cb8dd3067a1a6c3d488390b2902c60258e068117003400e808b160a3d64006801d0096022c5828245128a33844b78a251a461bfc173408b801a007406c8b97011604f4180808f801a070a045c301001a)))) (q (q (q (ReplayFast.packedGroup 6 0x252422482ed12510ce61af896085bb00e41624261861a24e416e8953074e3aec0b6837312c104b6130812d13350b7649c82ed132d04b619c878924420c3449c82dd025a258216ed22112420c344ce871903120cf44a982dd0682428c79e87af221a3e221a0c10f0226160c4c9433d861a0ddc7dd880f00510ce69108921061a0eac49c92a90742258219ac55700c10cb62ce806085d7049c17542f1896626443f98e00803b007417841ab803a06aa195c01d0e810ca600e8a2481c300740704327803a268a192c01d18190c8e00e8d1883cf00740f34321803a2c1218ec01d16f90c6e00e8a90863300745b94317803a291218ac01d16f10c4600e8afa861f00745ba430d803a25ba185c01d17090c2600e8b7e860f00745c44303803a291a17ec01d15f90bd600e8b8085e7007457f42e7803a2e2a170c01d170d0b7e00e8b9885b700745c842d9803a2e7216bc01d16f50b4e00e8a92859f007454b42cd803a2a62165c01d13ad0b2600e89da858b007419642a9803a2e7a153c01d14950a1600e8a4884ab00745274253803a2e52121c01d166508c600e8326844b072c2b88577028208943dc80c502c21cda112c1410f722292111c1190f7205942bb816104ad046600e858d0b0e15b410d8223044a32dc35986bd048612740578363172e2dec5c384a70231089610d8095071e08fa111c21b0446099c0c342238436090c13382e484370544121802483a7083c0ec4081810201820e6c44300c1066e67a8ced082a3392042c08500c105a638c82a7074208340b441118c1a0892051c1d9018a026e2f5866280c30734030809b1775018688480608137026c030821b167e026c0518789176d040e7b88e008147044408180a306e225f40cd835d11d5066e0888697020644e405185630ac2219a081c1030137026c52d41038c9a0182051c0a3161d026e00e80a30446040c4a5809b1619040e088810305da2ef2081cbb72442088c0bd81030462066c00e811104461a5c04d81d312b108c61118bb7244205ec081811100c20ddc3ac82a107763eec5de4103976e040c490422382f6018408882ab044608c4094837704a62edc91090e10a0a1eb49518e611ae2272441289bb175d094e088851b0463028c08880fd1619088e08880a3177a088c1e48fbb161d088e08880a306ee2c3a10acfbb21c1028e051806180c22efa0b9c3730f35028e0888bbd02e61e8c05141739ff6296a051c17302221a5c89c80a3027a05ec10a871905fe05841ce81630eb209a412a40a382e63fec52d811101464aa459f40a3976e1bfc1ce85dd1766162c0514173803a2794910845b02e6296c1118ffb12fa296c05a8335175d05ce0b98c568447026c5de41739ff605cc5de801d058a25f20b9cbb7099605cc3ff92cf177905ce0888ffb0eea296c9308b3f02c205ca0f8c54706ba0ad2081c6230a09018608880610222073408181f1039908560888b3f13ca296c0e9d1392199073600e8253015d018614e80611779018e0318316833704449548b3c822300745b740a382c208b493881ee80c3028c03087a3263e296a030c2cf0146018485580d10d2e2edc5d784fd1111028e167811114822edc0ad8061033627244ac82ab1c06106c3f98aeb202a419405980a28337066c7ca80b323ce0ca45d7419b8d2e151c58791390699044600e809b14b600740ad8865064d01860308a41167d01860308bba82072edc5dd8bbd0206296c0e691390551040e3788017176e040c5878379121e25f40168223174e30c45d94103976e20bc8af8f9512fa27940598e030fe64194051c991175d018603082cd05962efc0518b0f1f2a457c8f389e501661bc45db897d11ae236446a85470d2e2ebc1e384b50ce619d496780cd01921fdc3ff87ed0ebe4a4c87a81af0db22ecc227809481472edc03082cb12fa2efc46b82cd06f21f341dd8d7b052e0a7c551839f041a1964142823109ee0b22030c2cf042a25f40308305175d018616783a3204627944a68b0f024e1bd45db88d911aa074c16c819b0a8e12d496783b90eb21a1c3fd81030fe61fdc087852f0f3a1fb479e831d060e4a4c9128fb3176601248fd80610146044439f42cf81fa296a166ca5b01fa2ef2165cbbd20020074162c09b14b50b061bd8452839b007404d41c7803a071c0e6832a8573083c0624285873e08341428166856727f45368f1516a10abe00e8b9685530dec28b83ba85330074191429586f603f46024293a442139c4f841958e5a18e4207416b8ade15dc0b2409d821e0252036c5fb05f240da00ec06d003a08fc04e81610396065209ac62b0c8206f2036c06d0269001e003816a8517001c5d24289800e0aa2143c00708150486003812082f3001c0bc4283800e0c6a05cc007017109de00383d084bf001c160425d800e3f8a081c0070205007e003801e84b7001c2164257800e0ea208cc0070231093e00383528457001c115424d800e3352125c00705bd092600383da848b001c21741a9800e06a2121c00706d508ee00382b882cf001c0b34239800e3dea119c0070721073e00381ce82fb001c0be4011800e0042116c0071029088600382208447001c1ca421f800e337210bc0070de5084e00387e08413001c1c341ff800e19a2029c00700a507be0038e5882d3001c0b441ed800e23ca0f0c0072319076e003831083b3) (ReplayFast.packedGroup 6 0x90a0abc35b065903260e18b5716c60a7400e80c9055606445af8835083634fc51f40c9853a00740c880c316be28fc0c08587012a087c064810f0eb6055c16f80c3053a00740c886f115f23d8451a87ed0a820b4451c8a3706a619b20e1cb6303220adc5af867b03850ade5af81910cf628fc0c886f10a920e341ef8e03121e1fdc1b787ed21ea1b5c15b82f10b1a19e2178c6f10322152470187f70fda43d436b83df056e056c025810f0766048c0c680b301a20bc47c88b46856f056c0c8858b06a214547388017007e043c08b82b707650e3600e814102b61bc40c8838d0b1e02742a48af7117e22ec8329015169202cc25a83c70ce619d4700866f0fee1ffc3f6875f21ea4a4c0d7860b0b9e1e1436283d10c2e1b6c820438d8b1e02740c88af716be2d8c33d8a3f0386056c8329015169202cc25a838d254d01a60348629098a184c3fb87c51e7a4b6c7eb43c180760eba16fc33505bd06464ea819124422d5a039c073015506464ea819100722d420c8c095021e06421d4c12d0702127a08cc11900390e6e344801c83170f240c541919ed62d7a0a3c1e30a71038e0d580ae813b02740618a3f16ae0bb45af409d813a2d5c5a890ad16bd027601c8b5701c62754093809d032206ac5af86f51dfa426c5a8857f168a18241c782c508f9038e071839b030a27540718b57028e0e6c061812703220d442c58b5f1f521fdc70083051edd051e5ab814716c50e6e51f839b16ae46fc72a89d2873700e4071cb5701c62d4429e912b147d038e5ab839b16a22d5c90d8b570186275409380e320090e6e061902306de3c1456a802d178d0d7e0a0801c86470e8409683a880c70a9403143138792076a175c03700e2008a16fc35f0b3d03261e0866d0b3e11fc23d83350b8e00fc1d8409d8192030c1c9830103860c4c04e86808387030c51f40c9824e007404e83b2803b02bc00e82eb16460f640e18b5d1f2a0e6c1918a05002e056c1ed8d7517f20f8406680c90a4a08341098be5096a380422c87f7021e113c89b8f3d018a448412c8abc83870b7c0e18c0314823002191c2eb16460b7c1ec915f064602ba175c1c305be0f6c6ba8bf907b2300c2958b5d01d23b0450240e986f21bdc2a4814701d20bac8c243e181a240520e1c3d907560f647fd81c316ba0b7c1ec9023140a2c8c6ba839317f1070e1ec81c3041a007405743dd866a45321edc0c307b34bfc16f40d581aa4c8a1ebc0d518710f4606a8ca0879f035468443b981aa0ee2043c0d5010d0f2e06a84fa81a7035406940ff81aa214a007c0ff001d03de07b800e81f703ec0074387870e003a1c0c381001d046608c800e8107020c00740818102003a1e4c765001d0f16275800e878313a400743bf89be003a1a9c4dd001d0b6e279800e81df03bc00740f381e6003a03dc07b001d031e063800e858f0b1c007407180e2003a15dc2bb001d0306060800e817702ec00740ed81da003a061c0c3001d0ace15982da801b0d4c0064229845202ba19cc263033d075e29e8338811f075c04743b9881213f21dac40907d90ec620483f2875f10241f743ad881218ba030c44700c10ea621f8060874b0f9403043a3899a01821d0c4d700c10e562198060872310d4030438f87ba01821c5c3e100c10e1e272806087031364030437f885601821bac42700c10dc631280608107020c030436d87c601821b5c3e700c10d9e21d806086c310c4030407580ea01821a8c55300c1078e200806080230044007417786ee1a04087817683bb0d4462141d583ba07540f188ce86bf0184277800e86b713b4030407f80fe003a1acc4e100c10d5e1ae889a81f3450c62f40df81be03e4007435584f244c2117c22f19190d4e648822f19710d466f284191bb10d3e6f6932d188d0d3626a80608697084406243479e7a3f9c44a429181fa27da0c3c58f064e0a743ee40c3843e00b40618db3263214d41488187068e1282148c0c3028203ec14880f4868f09fc34684970145061e6d980c3005a0d1c3b28265196e061a1a3c15b0eb600b427a81da8523056c0b2858b012a00dc0778290868b325c17b8cfe8687156c0304341912e308a0aac16102a90cf68e780ae867315f43e5432386ba2d720e9c17503a6113a13bc1990b1a091413b430d8f8e000a177c32f15950b762228060858b138c03042a3864633fa0edc1db049a0b120edc2c501ea025408d81db04fa1b9467f808b0645076e0ed82450189062e8b3800e81eb03d40c54261a4420b120cfc38b04f2062e898800e831317d40eb9090826f036c0b8841500190466278806080ef01dc030400f933a046409b813d0462003c4cf830d026e19ec7ac8938826f003c4cf830d124248844cb899d026e24e417786d725720a8a09bc1850545003e186800f133904b61fe80608233265c4f682a2801f003c0968996820b1b940a5400f8b1e04640078f591d7604141304119815e04140b08363133e1bc47c8899323b20b7431f8259011504161ae8960801f003c09b810502c2062408c804b020e49a43fd4137801e0dbc1d083391e0a264c01c8af2820b0414007833902da49dc4948371124d041690f8af2801f0d041d5818b001e04dc04a810f0209062e1a083ab03161d6419e85a1091e067c8e043418eb20d0493b82ed12920d747cc8f05107a2bca1a0c75912521034493433d9092)) (q (ReplayFast.packedGroup 6 0x4ea066c03102120e441aa8028806700c41d2836d005205e4084839506ea0e4400c81410d2e0844107820d005606742c58195004606342d991310382033413e80e1006500ae134827b040e027415b80ae80530064084819b019e03c40148031072a0e44062826f04e6046c6aa802b1ba6317c61f82271a71046e00c819b034903c601080f10d620bea067c01902c6033c00c819b0a160252067c019033604240e381410796046c06780170325046e00b803106ea00640cd8109038e05041e584a10aea15b443b825907220d8408d817f007e04ec722804a8277146495c844f00ba04ec14c417f8032058e2f4816e823700c40e38141003a00a41ca826b023617a4544411b80620dd400c819b0212071c0a083cb094215cc2ba826b02c615b401f81530326072410b403f8aea15b4285804a805302bc00c819b005200fc0d282fa807f00a40e2801900620e541c8827504de00ae68b8c351b0231646a6802b008e0622014c1c5038e005c00c819b0282007401883950052329c6548699195500a60188375021205041e588770bd200a401f92c9023600ec1fa819502fd00a62f4810902820f2c12c836f02f200c41ba801908b200a433185e902820dbc22b819f09fe03820e3c01901890716199809d003203141b78161032e00640cd8141223205ba0d2c5e90f7d067e13380d10796066e239816e833312841e5418d86aa0a220bcc031072a0e4400c8cf51cea308a084c031072200640848313058e04e60cf80c4821300640188391072a0f2407cc20703b5037e71182e2809300fc238850f075d00c601883c900320824024403b8aea057415e4031806200ec00c8049836e17a40244031828200c2020c58b02c900ee018801902820822018c03100320ee41e7847308e208240b7819d04b20834131826504ce09a47aa90b102ca15dc1e6803b0a661cd429a818d008101261f88179076901061d680f903aa0382018d22113da161c0188094804312541e540198042094400c8199008217c430f83f10f06064c03b8767031500863c18139058e07640cc80410be20fd400c861f032a00843c18139058e07640848199008217c41fa80190c3e06541f8804901be0dd41078023038a08c204fc09f02c20d240f741398f06096409c4195802a045c0ba41398ece042600c861f0be201041f883f50f0606640fa807703a5006613b85f10f060064038818a8033006412c876681b301c4007408586420abc7948254809301242f880410f0600e41d8808503e61d9a024c783008217c40cc8011058e187c1d8804881830e8400e40b981720272010c0c1004102b61ce809c81530d6c00e405180a2021a03cce070272408c118401f8506007c34e80d8806734e46ea85f31ba10096054809c8027007400b850d06a213241dc8013034a309c227804d03b9004e009811b021e162428085b70b56005c22e847b2472069428a8451089e0d440228025038e19f4341801d0cfe066c6f28d591bb2184c30691fb006602b2012c017034a113c0228589002614541a8923908f611442ba865b0236043c28081090b6a16ac22e85ff0bf2009403c801d0b860eb40e7819503a21eac0cd8a2b1a7901e62fc860900f2186c1b441cf804a00742e183ad032a07440cd8d591bd2224418691fe8337132426284af0186299c17a8be117ba0b044fa40258d7600742e183ad004a094412382030415004e0098108828f33e40b24131839e07b41198248821333e40e540f7863e0c42076c7590139039e21e801c81cb0c1c7e682fc81530e7c1094093841a0272040c59f19da132419a404981020122047c12f028d01ae1fb82dc80930e1c0074031807e0482013c23d0591001e1fd86c10039000e3728108800333b40008cc101ce000a002c4bd098e0c3a001c00103b602540b5821f0442003c07d8037009a020c12d83cd1e9a0f04102819a8003001c0a080011846000c07b802704ce32bc1148093058e09440548c970ea21d3c447874b19ea177c1368c9b13ba0014024806b19fa17e41c1400399da001c0a0801d19f61a8467a8001184602bc04a821f0482119442782c700061d443de846119ca00fc72285e319fe202c17b8c968003001c0578ced000233ec12083c8800303b462b80910eaa325c19e8031048e02a46578751000233f41378c9b011e33d42fc8474800f0d7c67684c90986132c45a84b7000e2f04096821f21da0b0a003c007015e33b4174858d005a087c161809d047211ec0728267184632bc026837f0666034c8c08ce0800f22d40578ced000e0074265813102c2072c65b87a519f504de041800e800f05040038cc0804b1a5c26483ad184e1f541634007804a003400381db02a20cc43958371044a0ffc0e6401b86e20072006c151026e0092003c1db000e006c10e87d3114a18f465b85c90c42003210ec151000e04de3be83308037036c00d8237043a33a43be8ca4800f001c11a80da800f009400387b9026e08dc057413791a6338c3248417183d001e0128007066100362f4800d026e105411742b786ba0b32152c0ff1eb5090e2c3832c83870bfc04e41b5877e00720d7c1d103b5054e8e08153013903262a482a51c02040c3fb87ff06de3cf43af8fb3035e048c3e0409d848606d40648af7048602743c48a3e8323436c00e40c9819206060b5905e82af161c0ab40c98192) (ReplayFast.packedGroup 6 0x38b492d9261006a2f5204bc35f016201fc0ed407b8012017c11080c303b6025407d807b00e2043c04b816514c60d944f8857b0fb102c601180fd06be002402f82210186076c04a807b00e2043c1e68165135e0d942bd88ee810b02c456c4023801a0d7c042802301890216006835f020e0764011c0d9012a043c0b380c30046021404941078012091406c8095021e059c06180230efa038c042c085059103661af80d881c705ac04a8155020e038a06cc17f01b1059e0b3800d80120d7c006416786be08840ed807f01ea02ee04a818b0176107a011c35f00460c7c0ed402386be086c04a835f0442076c0bc82b902ce01c422780370046041c0ef416786be003c0b3861882f30d7c0618179033a003c07a81b5023202cc0cc419d86be07e40ed41798012030c0c881790186095400482d703ce0b620cdc0bd04a9036611081db012a1d6c00780d9080504de09b81da8217042c1534169860602f4185410b80120c3c05e8252803f007c0b486f90215066615782c904aa0e24170419786be03860d782cc80130024000409f865e0382010c6970041027604f809c832b1a5c1e741938d2e0cda0c6c69707ad061e34b83ca82ef05dc04e401d864600720abc157003905fe16d801c82ab055404e4179830e00720bacfef0139028e34b80a282e30cbc1594169813a05a400e409b8d2e026a0b7c29d0039059e127801c82c7092c04e4161835200720a8c1670139053e34b8cb6829b149404e41478dba02720a0d0f7013904ee0ff809c82731ff404e4135865e0ca2098c1ef013904be34b83248243078404e411b8d2e221a088c6970e55042e925809c82130cbc98441018d2e4c4207cd15f0139038e0dd809c81ab02744a6801c8157197c04e40a1813a2ae400e408f9d4e0272044cb25003901d634b895480e70074884809c80bb1a5c879405b8d2e37e202bc697221501560d1809c809f0cbc8e8404d832e0272021cf95013900d675d809c805b1c6c04e40278e32027200fc687003900560b0809c80270e6404e400b873e0272004c0e300120d6400f9221002603fc12c84cf0f12348c02680d50016034a009c00904c2004c00a80e3041a09640624015802600243f292210f12133c1ac80e3003e09640db80c52262171c04c827d04f2034c0e0801500aa08c43808c26802700240e58095048a057445b400981c600c400f8009002e004c0de825103b6009c3b340138026325a013c07704b5004e02b81a1018a00b407180310086007c0de864b0946004c00482c5003a0a5c354881b1d6a16340f0809d012a043c22e8053015e00d48908026805b00b402740138026015e0718009006211740de824703b6074401a8ce4802719bc0d080e30086025400483a3058a163400f816f018a171c174809d005a08e402791c100b6022406990090026015a02dc58d013a47040d6821680a737340b883331af9013e07182e900620dbc135827119ca038c021801f03420024251845d006a0384029836700b5010e00b80090086038c01683430b1a00c40de80ab03c2171c30e81e3011e0b7426991c90655010e03a8017015500262c680e30062007c07c83b908a212040808017039602ac0f08095001202740218073009a053c0ed8f55009e091c04482732381010e080801f01f20ee400b80ab0012072c0ae83850b1a038c01884510902007c8988251048e028402e841f008605d202ec405025e3d54137805c8203040400f8095006e03540268d230202007c07c83b908a2163407180ff03a200c4240801d08ba0944123820319ea325c0888cae8203007c01580f9015e16340f0809d01c600b4018801f0772114424085c702021d9c1288247238209641368287056e16dc1c181d482030784251836f01c103e607180310c1206f2071c22d01c501f619781aa803f007c2c681e102d601f415d813504ad01f600f81cb02be16340f0823b0a85007e1e481db044203e41e481db003e062c13b8139040d007e00f807d020207f40c58276820301f4189401f80fa0f2400f80c5041a06dc2ef83c5003a0e1c0578c27020205ac7684101813a030c1ae80f105522b6c16c40f980e2096a070c09d01e2009c1ae879b055d01f6070801f078a01f42c680af03560584085815080fb038403e81b681c3038415d8135047d038600f83c5070e177c3ea8437070607dc172405b80b6053203ec5df00fa10dc062401f8b1a051c00f80e107920aec0a0858d0e62177c31d847b0c5603e200fc0e105760f240a0801d0b1a040400f8637043e109200fc58d01c2050400e83c90576040400f821f08f5007e00e85e90c5610dc00f410188fa18ac09840f9886e0b92078c32f26120952070c22103b6003c06c825a819f02740d383c3020103360188000807f097404e403180620d848a680288077091c19c80f8806718dc22b402b9846035c62b402980620e541c88019005200ac019827901f100ce018802b02120e44898402b805600a4084803106ea0504133826900660dac1c5803f033100ce014826904ce098c0a0802b033a04240188375072203341e5847103960f349428120805700a41068179021200c41ca8375072200641c7802b00660f2c01d8267019b087c250403b80620e3c0848033079600641b08391072a05e4014820f041a0e94015819d06ea0334103858b0076065402583851c8a))) (q (q (ReplayFast.packedGroup 6 0x424c10d802c803f000c09e82a5001d006e014803f0036007c07880ae803f008c01f801b14e2010400b8003001e007c0168a7b01d228b200dc01b02b6005c001813d228e047c08b8513046101061af8072807f000c9548009004605ec1b280030036162c00a804b021e0d7c340836f0115006e0048003001e04f4020854900de165c3f98e6100aa00fc00d806b17ee05c4536925b2456018c059866f01422ad2035c0090006006c020854900de165c3fb8f3d192a4bec76f401b801201ac00d8bd280d7006c5f980410006003c26080c900362afc004801b00aa3014485803f000601042a4800f00de165c3ff87b5245e4a9c016403f807e006c5934055807e006c5938ffb0012010400d80030a9201bc2cb87f31cc229dc0928ee10069010600d802317f500fe00480030036003c0118bfb17e62f4c08986e680370254004810f0006008c00d814500de1f9c440401b9eb200240878003004601ac03c836f00aa0024001800f00d600fc2a7806f11de165c24880650fe61fd43ff804116262c5c0a48e3f0f6a006c38185070776149c1e980dd025607340608b1480d700240018023028a01bc24887e7145900fe0048003004600fc02ad1e1179500fe004803f02b6017c001854f001e01bc47785970fe61fdc0a487ed1e7a1d1c91281230a4e2b1402a8bc7162e130417c8e0506de063c05983e102562f6202acefd000501060048003001e2a1458984c1019100fe004805f0006153c011836500de165c3ed87f514c629b471f89c080070104001803f00f201541648a410015015601f8a06809b130416b404180820134001818517ee1b945d88cfe809b487c00140419416000c1d58078807f000c10c809480530d7c0ed401d80263382006c00917a9000e01f800d0082000c00e835d06c60024007883314c629dc260808d0de203b453d401d8072000c419810480070024006803900de0d5c004800f001a00e4014806f00460054001853b0686165c26387f50fee38fc3f680af19da0f4400e804d04be01b46e7856f029a2c4a026c6e506be024c00f839b17ee015467f81e5214100760048bf300da2f4a001c039012a1b940018345015d000e08a810f000621440d880af001201bc007887d009a165c3f98149003a02d470a808500d5007602680ab17b20d0400e40ab80da3dac00e8be6809b00245e38f6b17a500a61b180ae8007088c0118029000600241e9800f021e075c5a58bc68007002430f8002808300240118364801b008c085825501560054020800f0162430c3fa8e3f0fe6003405580ed06be06bc02683211f620aa2026c093002a005c009802d009a0b3c12f82d28163002400680ab01da0c741af8315035e453c07b831a815700241af80ab007206bc5e3831b21fa03da055c00f21861fcc73090a5032e0c7c19040a980120b5a04ec0090afe0b5a01fc03f059100b60098093029a00b40b0403f8012008c4d5803f00f7128c000403f807e33b403d80c1135e003c14a9259052101ee004800f004633b401f835f00e606bc11883d123ba1ffc3da839b013a26dc14a8073037e387c03d409d8012269c4d889ad134215fc81c81bf00f7004c0554073801e0a7c660403f807e0354118403f8012003c01f8073098227c2039c009004626aa01fc00919da008c4d582c9135e0d7c00781af06e6496414880c123ba1fcc7308f1f24c202cc4db80891389008e9108023140e48843c4858f004626bc05e8292804701cc011803f001e4224121407380121e245318023007e003c2558cec807f0024011878901ce003c01f807314ba090c25e80650cda310c53283c1258901ce0738be7001200fc073858f001e02f40ab831900ca05bc713807317a900fe00492210f12039c2c789a9091227a2011c0230f12039c53580230b1e00fc05e80e717cd00fe004802301ce2f12011c0090f12008c531802324421e244d7807b0152003c032803f004605bc25185870f1202742a883470f5e1f449538ad90f9e00c4059866f1d7a047c08b80b106ba070c53d40b1877a0edc14b836f0ca9027603d8023007e05bc0548789001e327453780350dca4bec084814a80f702a40078065007e008c0b78789013a28b4054800f00ca00fc011858701ce3adc093876308d61e641e983d50162154475e813f021e1b5c708807a81631e24536409d94f228bc093905108d61b5c1e983d5247229ba011c0a907f200fc0b7858f001e02d40118f3b017a42243eb877524c220949108a09006a270a011c009007e05bc0549221001e2f5404e8023032226fa04ec0a92112003a01fc009015248843c480e7001e00fc18b831921120b2a01fc0e7007e163c3c48168807f1e2400780a9007e436412a403f801202a491087890b1e1f5c3ba809d064e003c4a3803e813b1e2412a403f85aa043c01f40979f9a051a03dc009013a009c01a915502a9008e00483f903d20ddc09487e913dd003e06c835f012e003c08c807b002a008c1ae80ae80f7002404a810f02ca2fec5e9858b206e2fca007c1db001e04dc676807f00f612e45fd4097801202c404b835f0442030c01183650a8e15fc2cb87f71e7a025407a800f021e02cc0da8119010a40dc5358bd92146004414840b18012025c061802314c60d94176854716260024061836514c6008c1af80f5001e02cc25181b50232166c5e287f307f2) (ReplayFast.packedGroup 6 0x434138829519c100b601b808700a201140c48c9a803700041c08029004a04b41a1824d00350026000838119f60014014803108d23392001c00500020e040538011000a0004096834d070200940018031011a128c06a90c30ffe1fe43af881701d602cc00280010946087c67284a108d20022001c05f01ae006c297816b18ae000c396401d803a002a012c011000202bc1c0802500520d740054025800a0004251834d07020d9c1ca80350c16076c6728c2308d2035c67d80750bbe0014008808d007e11a401688131036398435790c314e249844128024807f3184133827100a6033a01ac011000a182c04680d50afe02743fc8817005a192c10084228053029c0024025963e00540b1402384b203fa00fc01f000900761ae80108017054406885730086024c00580250172037a00bc0051b32367a008c01d0022005c09c82a8803b001416c8029017a008c014801d064100a612a8011002e0c141544011800a00a4008858f03360b62014c0110186161c2d1810107b9004600b82a9001a030c08580230642095400e801101d9009e04a83c90442107c03f818a801b00340024023802e0604154401f80c633b200ec00506fa43e40734017802e0b2401c801f004e007491082ae803b001400f804d003a032401191050fe63be412a8721003a056c855908301a20392013d221003a0b9c0648023050a4c6c1844023800a15fc22680ac803f00140618721003a005c164813524420abc2bf80550c2a0b6200ec01d002a476401382a2803b005c164401b80c200c416e4017802e1e240028017018601341578549235e006c3f9800106423be404b80fc80373d6400bc00505b21bc400b810b04aa15fc092909b015d005e00281e704a9004606e80cd19f5003e0028063020e33b2006c04d0051001605480050186007c0068011001e488401f4011a552006c007800d8022001400f8017001a0dec7128f4b2332008c41f87270cde022403680c7075201a4020806f02e60aec0474017a5521774035858b006a4aa48df836302ed004600280110a0201cc00b801f01f6003200bc073002e007c006802306f60072039c017003e01cc01ac035004501ce00b802306e615f40ac8f0f0162001401f83c9074e0c7c0b681af056d005e0398005003e1ca4008c06b007e005c008407380e6007c006807b03c901ce076808b003e00fc1bb8129028201ac29e8f352139004e04980130276028a025c0f30eb602540ed815f02ba0baa01dc1b700760312023cda905ee3492013c0390dc900862f38072800f086c11081d9036e00642118829000e03a46ee85e500f2377c14086b5004e318422a84850122008438b40278bf2190c13f80c0800f076c0db81fb043606dc00c81f908aa11a40ec8ded000e0d3c13d86071ab9008602380b68037161c09040098cde012a002c01b004200140068009007e0e4c05f8549004e038400f836302a1002600d8021001201ac0c280bf003d002600d853d000a003400d8021026602fc0ba801e800b006c010808d000a07941bc801f020600fc0c280088037003c00d8789003d006e0108377011a488401f8215003500a607e8cec804300a4011803f2442003c00d80f701f200d400f82950039002606c806a800700240108002820f00240ca8002820b000c00481928203000c004818c81fb000c004818680d301a400140818102000a051c0090146000a07dc009083903de0f880028137000c004809a81d3108400140e7867e000a070c2b500050376004814f00050366308800281ab00241b240cd8006002409740c98a46000a060c11b000502fe28d8002816b00240808002816349ac00140758006002403a405d8006002402e405b8012016c00140578006002402b40ad823a000a055d24d000502860888002813b44b4001408d8556000a045c2a1000502263388002810b193c00140798d36000a039c0091d26000a037c009155501b60048bc480d700245e340678952000a031c4bb0005015625f8002809b130c001404b8d52000a020c4c5000500fe00489f0805b1ab4001402980122f4c016878900060024016858700520aac0118a63106a02fc8668bd5069a00540568130805b00240148b13000600240c3801b179600b48328a62805b000c487927f006a0a52014c00519d9008e0048b12803f0024531401b80122f4a007c0091795001600180090986132c26484a304862f2a001c0030012006c16b40038052008c007800321861fdc79e87ed0fe6398400f857f000a1b5c00d825505b2060c166802d006a05647c380b3011100b6001801b003e095409282d900460aa405786f1213500a6011800f21861fdc3f680050dae006c00182d9203e0c8200fc0090036008c007804d0012000c0118549000a1b5c00d8e010fee1fb400f831521ea2bb418e8ffb0621007e0018023003e162c0ad80050dae15fc014901925ad00a600d82d88047008c00d82ae803f1b94002c01b00460abc0028003001e00b4032801b0a9202742cb87f71e7a411403388ef072e0bcc08783d3165d0016004801f037e07441af83010046003c00d802d000a33b41e8839b0036330464d8cfd0bee086c156401f80120644007802d0046006c002801f07a24194014402d805a0d448ce8223019900b600d82a28053006c14d82a906be000c2a4809d0b2e1fcc73080e104aa)) (q (ReplayFast.packedGroup 4 0x12c0798220800b26bc0218a0680070f74001800b01fa0014003800901b6003469e801705ee06cc6f58e8d18f9005e001800b01fa001c0048005001a005c69e80db05ee015c6f540178006002c07e804c801b017400c804c801700241e480058006001c0058005001a030c0ec8095018a016c01e801701c60bbc0a9836f013e02ba00bc00b0012000c006813701de088405d400b8006076c07a800d0105001600180070012002c0508019000a00b407e8016801706dc04c82210012000c31e80b5012a076c01d808300ee00dc14680d2801300ac06e800b005d001e00d802517bd000e0008381005200240008031000600740284005800e0012008c393002101560b9801080a70ac4008405185160012027c17d000901364148004808f218c008404583720012021c0bd0009010681b8004807f0f5400240358afe0012016c08d002100ae0428004804b019c002402180c6001200dc0550009002e1b1801080130024001800b20ca0344096805b048e006c250827302a6388c642401b80060344096803300420024128805b0016419419d804f057d00260088005000603440008031070202340968423028600cc010809b008d000e0088001070202346608005002200240008381000600a4012825104b2006c04a8cf5192e02940168c230056) (q (ReplayFast.packedGroup 3 0x3404a80f3052e003c01a80030056037400c80ab183e0124996400d8436003400a80010016000c08280c70026024c0ec80c5014601d43468033051e14b429981eb00b100360018001020a002c0618021001e003402a80c7002228b40348a1d006a03c4023805314f60dbc76e400f8016030c06a400d8006003c00b8a030006008467681050012003200bc003002e1214082801e802f002c01a800315ba1fd400b89f90036013c4fe401b818e21b42c5801904720f2404a844f03b601c407a401980560374017807d0241005e01c800900060254087804117b2003606583c9004e076a005c00f0005001e001802119da) (ReplayFast.packedGroup 2 0x120004910858f00160014001800700ca000400789ed0019003e0008587000e0204018802d2442000c01f8045004632d2006c00b0002163c536804317e5002e3c48000800f00042c38165000e0f2411081db03160f34122822b069602d401d4001801600341e480010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29554 : (runProg 6 (evenMask 217) (s29554,get4 s29554 0) p29554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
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
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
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
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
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
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h62 h64 h70 h78 h80 h87 h90 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6289 u16 16) u64 64) u80 80) u128 128)
  have u105 := (R (R (R (R Z6290 u16 16) u64 64) u80 80) u128 128)
  have u47 := (R (R (R (R Z6291 u16 16) u64 64) u80 80) u128 128)
  have u111 := (R (R (R (R Z6292 u16 16) u64 64) u80 80) u128 128)
  have u6 := (R (R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80) u128 128)
  have u92 := (R (R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80) u128 128)
  have good : Claims4 f s29554 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u92 Z1033 92),(R Z5048 u124 124),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u107 Z1819 107),(R (R (R Z5869 u62 62) u124 124) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2613 113)⟩,⟨⟨Z185,(R Z4244 u124 124),Z185,Z185⟩,⟨(R u87 Z1190 87),Z5355,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z1994 u70 70),(R (R Z7289 u64 64) u128 128),(R Z1994 u70 70),(R Z1994 u70 70)⟩,Z2819⟩,⟨⟨(R u1 Z414 1),Z4708,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1360,Z5668,Z1360,Z1360⟩,⟨Z2155,Z7399,Z2155,Z2155⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4878,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1588,Z5769,Z1588,Z1588⟩,⟨(R u45 Z2334 45),(R (R Z7626 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1099,(R (R Z5220 u62 62) u126 126),Z1099,Z1099⟩,⟨Z1861,(R (R Z6777 u16 16) u80 80),Z1861,Z1861⟩,Z2667⟩,⟨⟨(R Z244 u70 70),Z4470,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1216,Z5385,Z1216,Z1216⟩,⟨(R Z2048 u111 111),(R (R Z7323 u16 16) u80 80),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2852⟩,⟨⟨(R Z509 u90 90),(R (R Z4749 u62 62) u126 126),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u92 Z1456 92),Z5701,(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u43 Z2213 43),Z7430,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3211⟩,⟨⟨Z883,Z4921,Z883,Z883⟩,⟨(R u87 Z1613 87),Z5789,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R Z7681 u64 64) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u6 Z1115 6),Z5267,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨Z1885,(R (R Z6868 u64 64) u128 128),Z1885,Z1885⟩,(R u113 Z2719 113)⟩,⟨⟨(R u87 Z332 87),(R (R Z4548 u62 62) u126 126),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1236 87),(R (R Z5417 u62 62) u126 126),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2064,(R (R (R (R Z7342 u16 16) u64 64) u80 80) u128 128),Z2064,Z2064⟩,(R Z2888 u128 128)⟩,⟨⟨(R Z587 u16 16),(R (R Z4797 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1494,Z5725,Z1494,Z1494⟩,⟨(R u43 Z2245 43),(R (R Z7482 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3335⟩,⟨⟨(R u87 Z968 87),Z4998,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1653,Z5818,Z1653,Z1653⟩,⟨(R u113 Z2517 113),Z7787,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3652⟩⟩,⟨⟨⟨Z152,Z4078,Z152,Z152⟩,⟨(R Z1147 u70 70),Z5288,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1955,(R (R Z7157 u64 64) u128 128),Z1955,Z1955⟩,Z2779⟩,⟨⟨Z363,Z4626,Z363,Z363⟩,⟨(R Z1302 u90 90),(R Z5503 u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2086,(R (R (R (R Z7376 u16 16) u64 64) u80 80) u128 128),Z2086,Z2086⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4857 u62 62) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1524 26),(R Z5751 u124 124),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2300 45),Z7569,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3432⟩,⟨⟨Z1002,Z5024,Z1002,Z1002⟩,⟨Z1770,Z5846,Z1770,Z1770⟩,⟨(R u113 Z2550 113),(R (R Z7832 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1042,(R Z5055 u124 124),Z1042,Z1042⟩,⟨Z1837,(R (R Z6763 u64 64) u128 128),Z1837,Z1837⟩,Z2626⟩,⟨⟨Z189,Z4268,Z189,Z189⟩,⟨(R u87 Z1194 87),Z5363,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2017 u47 47),(R (R Z7296 u16 16) u80 80),(R Z2017 u47 47),(R Z2017 u47 47)⟩,(R u87 Z2823 87)⟩,⟨⟨(R u65 Z446 65),Z4720,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1385 u28 28),Z5675,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2178 u41 41),Z7411,(R Z2178 u41 41),(R Z2178 u41 41)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4884,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1601,Z5773,Z1601,Z1601⟩,⟨(R u109 Z2360 109),Z7634,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u6 Z1103 6),Z5253,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨Z1866,Z6784,Z1866,Z1866⟩,(R Z2676 u124 124)⟩,⟨⟨(R (R u6 Z268 6) u14 14),Z4496,(R (R u6 Z268 6) u14 14),(R (R u6 Z268 6) u14 14)⟩,⟨Z1220,Z5393,Z1220,Z1220⟩,⟨Z2052,(R (R Z7328 u16 16) u80 80),Z2052,Z2052⟩,(R Z2864 u64 64)⟩,⟨⟨(R u43 Z531 43),Z4773,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R u92 (R Z1463 u90 90) 92) u124 124),(R Z5706 u124 124),(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R u92 (R Z1463 u90 90) 92) u124 124)⟩,⟨(R u43 Z2224 43),(R (R Z7443 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z922,Z4930,Z922,Z922⟩,⟨Z1617,Z5795,Z1617,Z1617⟩,⟨(R u49 Z2505 49),(R (R Z7687 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4006,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1126,Z5271,Z1126,Z1126⟩,⟨Z1889,(R (R Z6882 u64 64) u128 128),Z1889,Z1889⟩,Z2731⟩,⟨⟨(R u87 Z340 87),(R (R Z4582 u62 62) u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1240,Z5456,Z1240,Z1240⟩,⟨Z2068,(R (R (R (R Z7352 u16 16) u64 64) u80 80) u128 128),Z2068,Z2068⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4838,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1506,(R (R Z5736 u62 62) u126 126),Z1506,Z1506⟩,⟨(R u43 Z2249 43),(R (R Z7488 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3352⟩,⟨⟨(R u87 Z979 87),Z5003,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1678,Z5828,Z1678,Z1678⟩,⟨(R u113 Z2521 113),(R (R Z7795 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3660⟩⟩,⟨⟨⟨Z161,Z4108,Z161,Z161⟩,⟨(R u87 Z1178 87),Z5294,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u6 Z1962 6),(R (R Z7186 u16 16) u80 80),(R u6 Z1962 6),(R u6 Z1962 6)⟩,(R Z2784 u126 126)⟩,⟨⟨Z372,(R Z4640 u124 124),Z372,Z372⟩,⟨(R u26 Z1312 26),Z5653,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2090,(R (R Z7384 u16 16) u80 80),Z2090,Z2090⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u109 Z663 109),Z4863,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u78 Z1553 78),Z5756,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2311 45),Z7576,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3437⟩,⟨⟨(R Z1015 u28 28),Z5029,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1774,(R (R Z5852 u62 62) u126 126),Z1774,Z1774⟩,⟨(R u113 Z2554 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1072 87),Z5198,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1843,(R (R Z6767 u16 16) u80 80),Z1843,Z1843⟩,Z2646⟩,⟨⟨(R u6 (R u1 Z195 1) 6),Z4300,(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,⟨(R u87 Z1198 87),Z5374,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z2022 u47 47),(R (R Z7302 u16 16) u80 80),(R Z2022 u47 47),(R Z2022 u47 47)⟩,(R u87 Z2832 87)⟩,⟨⟨Z463,(R (R Z4730 u62 62) u126 126),Z463,Z463⟩,⟨(R u92 Z1392 92),Z5682,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2200,Z7419,Z2200,Z2200⟩,Z3105⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4890,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1605,(R (R Z5777 u62 62) u126 126),Z1605,Z1605⟩,⟨Z2446,(R (R Z7659 u64 64) u128 128),Z2446,Z2446⟩,Z3525⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3868,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1107 6),Z5258,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨Z1874,Z6801,Z1874,Z1874⟩,(R Z2680 u124 124)⟩,⟨⟨(R (R u6 Z273 6) u14 14),(R (R Z4506 u62 62) u126 126),(R (R u6 Z273 6) u14 14),(R (R u6 Z273 6) u14 14)⟩,⟨(R u87 Z1228 87),Z5402,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2056,(R (R Z7334 u16 16) u80 80),Z2056,Z2056⟩,Z2869⟩,⟨⟨(R u107 Z548 107),Z4777,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1467,(R Z5714 u124 124),Z1467,Z1467⟩,⟨(R u107 Z2230 107),Z7457,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R Z933 u90 90),Z4936,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1627,Z5802,Z1627,Z1627⟩,⟨(R u113 Z2509 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1134,Z5276,Z1134,Z1134⟩,⟨(R u109 Z1918 109),(R (R Z7059 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2757⟩,⟨⟨(R u87 Z346 87),Z4608,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1245,(R (R Z5479 u62 62) u126 126),Z1245,Z1245⟩,⟨Z2078,(R (R Z7365 u16 16) u80 80),Z2078,Z2078⟩,(R u113 Z2934 113)⟩,⟨⟨(R u92 Z607 92),Z4845,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1514,(R (R Z5741 u62 62) u126 126),Z1514,Z1514⟩,⟨(R u107 Z2269 107),(R (R Z7511 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3375⟩,⟨⟨Z989,Z5007,Z989,Z989⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5833 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z7811 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3683⟩⟩,⟨⟨⟨Z173,Z4118,Z173,Z173⟩,⟨(R u87 Z1182 87),(R (R Z5305 u62 62) u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1980,(R (R Z7226 u64 64) u128 128),Z1980,Z1980⟩,Z2795⟩,⟨⟨Z389,(R (R Z4668 u62 62) u126 126),Z389,Z389⟩,⟨(R u26 Z1316 26),Z5658,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2094,(R (R Z7389 u16 16) u80 80),Z2094,Z2094⟩,(R u43 Z3005 43)⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4867,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1573,Z5760,Z1573,Z1573⟩,⟨(R u109 Z2317 109),Z7599,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3464⟩,⟨⟨(R u92 Z1024 92),(R (R Z5034 u62 62) u126 126),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1780,Z5859,Z1780,Z1780⟩,⟨(R u113 Z2558 113),(R (R Z7850 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,Z5202,Z1095,Z1095⟩,⟨Z1853,(R (R Z6772 u16 16) u80 80),Z1853,Z1853⟩,Z2660⟩,⟨⟨(R u65 Z232 65),(R Z4360 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1212,(R (R Z5380 u62 62) u126 126),Z1212,Z1212⟩,⟨(R Z2043 u111 111),(R (R Z7307 u16 16) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2841⟩,⟨⟨(R u78 Z496 78),Z4743,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1412,Z5697,Z1412,Z1412⟩,⟨(R Z2204 u105 105),Z7425,(R Z2204 u105 105),(R Z2204 u105 105)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4897,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1609 87),(R (R Z5784 u62 62) u126 126),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z7667,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u6 Z1111 6),Z5262,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨Z1881,Z6824,Z1881,Z1881⟩,(R u113 Z2712 113)⟩,⟨⟨Z328,(R Z4544 u124 124),Z328,Z328⟩,⟨(R u87 Z1232 87),Z5411,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2060,(R (R Z7338 u16 16) u80 80),Z2060,Z2060⟩,Z2878⟩,⟨⟨(R u107 Z557 107),(R (R Z4782 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1477,Z5719,Z1477,Z1477⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R Z7467 u64 64) u128 128),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3319⟩,⟨⟨(R Z958 u23 23),Z4951,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5810,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z7775 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1143,Z5281,Z1143,Z1143⟩,⟨(R u109 Z1931 109),(R (R Z7106 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2770⟩,⟨⟨(R u6 Z356 6),(R (R Z4615 u62 62) u126 126),(R u6 Z356 6),(R u6 Z356 6)⟩,⟨Z1254,(R (R Z5492 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2082,(R (R Z7372 u16 16) u80 80),Z2082,Z2082⟩,Z2949⟩,⟨⟨(R u45 Z634 45),Z4850,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1518,Z5746,Z1518,Z1518⟩,⟨(R u107 Z2275 107),(R (R Z7556 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3388⟩,⟨⟨Z995,(R Z5018 u124 124),Z995,Z995⟩,⟨Z1755,(R (R Z5841 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u49 Z2529 49),(R (R Z7822 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3707⟩⟩,⟨⟨⟨Z178,Z4220,Z178,Z178⟩,⟨(R u87 Z1186 87),(R Z5311 u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1990,(R (R Z7271 u64 64) u128 128),Z1990,Z1990⟩,(R Z2813 u23 23)⟩,⟨⟨(R Z402 u70 70),(R (R Z4688 u62 62) u126 126),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u26 Z1326 26),Z5662,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2098,(R (R Z7393 u16 16) u80 80),Z2098,Z2098⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4872,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1579,(R Z5765 u124 124),Z1579,Z1579⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R Z7604 u64 64) u128 128),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,Z3489⟩,⟨⟨(R u92 Z1029 92),(R (R Z5040 u62 62) u126 126),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u43 Z1789 43),(R (R Z5864 u62 62) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2602 113),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3793,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1034,(R (R Z5049 u62 62) u126 126),Z1034,Z1034⟩,⟨(R u107 Z1827 107),(R (R Z5871 u62 62) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2614 113)⟩,⟨⟨Z186,(R (R Z4246 u62 62) u126 126),Z186,Z186⟩,⟨(R u87 Z1191 87),Z5357,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z1995 u70 70),(R (R Z7292 u64 64) u128 128),(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R u87 Z2820 87)⟩,⟨⟨(R u65 Z434 65),(R Z4712 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,(R Z5669 u124 124),Z1371,Z1371⟩,⟨Z2175,Z7402,Z2175,Z2175⟩,(R Z3047 u124 124)⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4879,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1591,Z5770,Z1591,Z1591⟩,⟨(R u109 Z2356 109),Z7628,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1100,Z5247,Z1100,Z1100⟩,⟨Z1862,(R (R (R (R Z6778 u16 16) u64 64) u80 80) u128 128),Z1862,Z1862⟩,Z2670⟩,⟨⟨(R u6 Z250 6),Z4480,(R u6 Z250 6),(R u6 Z250 6)⟩,⟨Z1217,(R (R Z5388 u62 62) u126 126),Z1217,Z1217⟩,⟨Z2049,(R (R Z7325 u16 16) u80 80),Z2049,Z2049⟩,Z2853⟩,⟨⟨Z512,Z4768,Z512,Z512⟩,⟨(R u92 (R Z1460 u90 90) 92),(R (R Z5703 u62 62) u126 126),(R u92 (R Z1460 u90 90) 92),(R u92 (R Z1460 u90 90) 92)⟩,⟨(R u43 Z2214 43),Z7432,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u26 Z894 26),Z4927,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1614,Z5791,Z1614,Z1614⟩,⟨(R (R (R Z2485 u80 80) u111 111) u128 128),Z7683,(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩,Z3578⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3984,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1122,Z5268,Z1122,Z1122⟩,⟨Z1886,(R (R Z6873 u64 64) u128 128),Z1886,Z1886⟩,(R u113 Z2720 113)⟩,⟨⟨(R u87 Z334 87),Z4556,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1237 87),Z5446,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2065,(R (R Z7344 u16 16) u80 80),Z2065,Z2065⟩,(R Z2890 u128 128)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4798,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1497,Z5727,Z1497,Z1497⟩,⟨(R u43 Z2246 43),Z7483,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3337⟩,⟨⟨(R u87 Z969 87),(R Z4999 u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u92 Z1656 92),Z5819,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2518 113),(R (R Z7790 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3653⟩⟩,⟨⟨⟨Z158,Z4088,Z158,Z158⟩,⟨(R u87 Z1175 87),(R (R Z5290 u62 62) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u6 Z1956 6),(R (R Z7169 u64 64) u128 128),(R u6 Z1956 6),(R u6 Z1956 6)⟩,(R Z2781 u126 126)⟩,⟨⟨(R u6 Z365 6),Z4628,(R u6 Z365 6),(R u6 Z365 6)⟩,⟨(R Z1304 u90 90),(R (R Z5504 u62 62) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2087,(R (R Z7379 u16 16) u80 80),Z2087,Z2087⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R u109 Z657 109),Z4859,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 Z1530 26),(R (R Z5752 u62 62) u126 126),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2301 45),Z7570,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3433⟩,⟨⟨Z1005,(R Z5026 u124 124),Z1005,Z1005⟩,⟨Z1771,(R Z5847 u124 124),Z1771,Z1771⟩,⟨(R u113 Z2551 113),Z7834,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1065 u23 23),(R (R Z5056 u62 62) u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1838,(R (R Z6764 u16 16) u80 80),Z1838,Z1838⟩,Z2628⟩,⟨⟨Z191,Z4270,Z191,Z191⟩,⟨(R u87 Z1195 87),Z5368,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z2018 u47 47),(R (R Z7298 u16 16) u80 80),(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R u87 Z2828 87)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4722 u62 62) u124 124) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1387 92),Z5676,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R Z2179 u41 41),Z7414,(R Z2179 u41 41),(R Z2179 u41 41)⟩,(R Z3076 u28 28)⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4885,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1602,Z5774,Z1602,Z1602⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7642 u64 64) u128 128),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1104,(R Z5255 u124 124),Z1104,Z1104⟩,⟨Z1867,Z6788,Z1867,Z1867⟩,Z2677⟩,⟨⟨(R (R u6 Z269 6) u14 14),Z4498,(R (R u6 Z269 6) u14 14),(R (R u6 Z269 6) u14 14)⟩,⟨Z1221,(R (R Z5395 u62 62) u126 126),Z1221,Z1221⟩,⟨Z2053,(R (R Z7329 u16 16) u80 80),Z2053,Z2053⟩,(R Z2865 u64 64)⟩,⟨⟨(R u107 Z542 107),Z4774,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R u92 Z1464 92) u124 124),(R (R Z5707 u62 62) u126 126),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),Z7453,(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,(R Z3237 u47 47)⟩,⟨⟨(R Z930 u90 90),Z4932,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u87 Z1618 87),Z5797,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2506 113),(R (R Z7704 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4012,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1128,Z5272,Z1128,Z1128⟩,⟨Z1890,(R (R Z6883 u64 64) u128 128),Z1890,Z1890⟩,Z2734⟩,⟨⟨(R u87 Z342 87),(R (R Z4584 u62 62) u126 126),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1241,Z5459,Z1241,Z1241⟩,⟨Z2069,(R (R Z7362 u16 16) u80 80),Z2069,Z2069⟩,(R u113 Z2924 113)⟩,⟨⟨(R u92 Z594 92),Z4840,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1507,Z5738,Z1507,Z1507⟩,⟨(R u43 Z2250 43),Z7490,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3353⟩,⟨⟨(R u87 Z980 87),Z5004,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5830 u62 62) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2522,(R (R Z7796 u64 64) u128 128),Z2522,Z2522⟩,Z3675⟩⟩,⟨⟨⟨Z164,(R Z4112 u124 124),Z164,Z164⟩,⟨(R u87 Z1179 87),(R (R Z5296 u62 62) u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1964,(R (R (R (R Z7187 u16 16) u64 64) u80 80) u128 128),Z1964,Z1964⟩,(R Z2785 u126 126)⟩,⟨⟨(R Z378 u16 16),(R (R Z4642 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u26 Z1313 26),Z5654,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2091,(R (R Z7386 u16 16) u80 80),Z2091,Z2091⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R u78 Z703 78),Z4864,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u78 Z1559 78),Z5757,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R Z7577 u64 64) u128 128),(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R u45 (R Z2312 u41 41) 45) u47 47)⟩,Z3439⟩,⟨⟨(R u92 Z1017 92),Z5031,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1775,Z5853,Z1775,Z1775⟩,⟨(R u113 Z2555 113),(R (R Z7842 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1082 87),Z5199,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1847,(R (R Z6768 u16 16) u80 80),Z1847,Z1847⟩,Z2647⟩,⟨⟨(R u6 (R u1 Z200 1) 6),(R (R Z4308 u62 62) u126 126),(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨(R u87 Z1199 87),Z5376,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2028,(R (R Z7303 u16 16) u80 80),Z2028,Z2028⟩,(R u87 Z2833 87)⟩,⟨⟨(R u26 Z475 26),(R (R Z4732 u62 62) u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u92 Z1393 92),(R (R Z5685 u62 62) u126 126),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2201,Z7420,Z2201,Z2201⟩,(R u45 Z3121 45)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4892 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1606 87),Z5779,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R Z2456 u47 47) u64 64),Z7662,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3545⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3875,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1108,Z5259,Z1108,Z1108⟩,⟨Z1875,(R (R Z6805 u64 64) u128 128),Z1875,Z1875⟩,(R u49 Z2688 49)⟩,⟨⟨Z300,(R (R Z4508 u62 62) u126 126),Z300,Z300⟩,⟨(R u87 Z1229 87),Z5403,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2057,(R (R Z7335 u16 16) u80 80),Z2057,Z2057⟩,Z2870⟩,⟨⟨(R u107 Z551 107),Z4779,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1468,(R (R Z5715 u62 62) u126 126),Z1468,Z1468⟩,⟨(R u107 Z2238 107),Z7458,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R Z934 u90 90),Z4940,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R Z5805 u62 62) u126 126),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2510 113),(R (R Z7722 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4040 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1136,Z5278,Z1136,Z1136⟩,⟨(R u109 Z1924 109),(R (R Z7063 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2759 u62 62)⟩,⟨⟨Z348,(R Z4612 u124 124),Z348,Z348⟩,⟨Z1246,(R Z5485 u124 124),Z1246,Z1246⟩,⟨Z2079,(R (R Z7366 u16 16) u80 80),Z2079,Z2079⟩,(R u113 Z2937 113)⟩,⟨⟨(R u92 Z611 92),(R (R Z4847 u62 62) u126 126),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1515,Z5742,Z1515,Z1515⟩,⟨(R u107 Z2270 107),(R (R Z7538 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3378⟩,⟨⟨Z990,(R Z5009 u124 124),Z990,Z990⟩,⟨Z1731,(R (R (R Z5835 u62 62) u124 124) u126 126),Z1731,Z1731⟩,⟨(R u49 Z2526 49),(R (R Z7814 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3684⟩⟩,⟨⟨⟨Z175,Z4120,Z175,Z175⟩,⟨(R u87 Z1183 87),Z5306,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1981,(R (R Z7237 u64 64) u128 128),Z1981,Z1981⟩,Z2801⟩,⟨⟨Z398,Z4680,Z398,Z398⟩,⟨(R u26 Z1317 26),Z5659,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2095,(R (R Z7390 u16 16) u80 80),Z2095,Z2095⟩,(R u43 Z3007 43)⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4868,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1575,Z5761,Z1575,Z1575⟩,⟨(R u109 Z2325 109),Z7600,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3465⟩,⟨⟨(R u92 Z1026 92),Z5035,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1781,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1781,Z1781⟩,⟨(R u49 Z2576 49),(R (R Z7851 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3831,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1096,(R Z5205 u124 124),Z1096,Z1096⟩,⟨Z1856,(R (R Z6773 u16 16) u80 80),Z1856,Z1856⟩,Z2661⟩,⟨⟨(R u65 Z233 65),(R (R Z4362 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1213,Z5381,Z1213,Z1213⟩,⟨(R Z2044 u111 111),(R (R (R (R Z7319 u16 16) u64 64) u80 80) u128 128),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2844⟩,⟨⟨(R u78 Z498 78),Z4746,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u92 Z1444 92),Z5698,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R Z2205 u105 105),Z7426,(R Z2205 u105 105),(R Z2205 u105 105)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4899 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1610,Z5785,Z1610,Z1610⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z7669,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u6 Z1112 6),Z5263,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨Z1882,(R (R Z6828 u64 64) u128 128),Z1882,Z1882⟩,(R u113 Z2713 113)⟩,⟨⟨(R u87 Z329 87),(R (R Z4545 u62 62) u126 126),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1233 87),(R Z5412 u124 124),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2061,(R (R Z7339 u16 16) u80 80),Z2061,Z2061⟩,Z2879⟩,⟨⟨(R u107 Z558 107),Z4783,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1489,Z5720,Z1489,Z1489⟩,⟨Z2242,Z7475,Z2242,Z2242⟩,Z3321⟩,⟨⟨(R Z959 u23 23),Z4958,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5812 u62 62) u126 126),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z7781 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4056,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1144 u70 70),(R (R Z5283 u62 62) u126 126),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1939,(R (R Z7117 u64 64) u128 128),Z1939,Z1939⟩,Z2772⟩,⟨⟨(R u6 Z357 6),(R (R Z4616 u62 62) u126 126),(R u6 Z357 6),(R u6 Z357 6)⟩,⟨(R u26 Z1255 26),Z5494,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2083,(R (R Z7373 u16 16) u80 80),Z2083,Z2083⟩,(R u26 Z2950 26)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4851,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1519,(R Z5747 u124 124),Z1519,Z1519⟩,⟨(R u107 Z2277 107),(R (R Z7560 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3392⟩,⟨⟨Z996,(R (R Z5019 u62 62) u126 126),Z996,Z996⟩,⟨Z1756,Z5843,Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R (R Z7826 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3708⟩⟩,⟨⟨⟨Z179,Z4224,Z179,Z179⟩,⟨(R u87 Z1187 87),(R (R Z5312 u62 62) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z1991 u70 70),(R (R Z7277 u64 64) u128 128),(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2815⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z4700 u124 124),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R u26 Z1327 26),Z5664,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2099,(R (R (R (R Z7394 u16 16) u64 64) u80 80) u128 128),Z2099,Z2099⟩,(R u107 Z3041 107)⟩,⟨⟨Z724,(R Z4873 u124 124),Z724,Z724⟩,⟨Z1582,(R (R Z5766 u62 62) u126 126),Z1582,Z1582⟩,⟨Z2329,Z7614,Z2329,Z2329⟩,Z3491⟩,⟨⟨(R u92 Z1030 92),Z5042,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u43 Z1802 43),(R (R (R Z5866 u62 62) u124 124) u126 126),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2603 113),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u92 Z1035 92),(R (R Z5052 u62 62) u126 126),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u107 Z1828 107),(R (R (R Z5872 u62 62) u124 124) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2616 113)⟩,⟨⟨Z187,(R (R Z4248 u62 62) u126 126),Z187,Z187⟩,⟨(R u87 Z1192 87),(R (R Z5361 u62 62) u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1996,(R (R Z7294 u16 16) u80 80),Z1996,Z1996⟩,Z2821⟩,⟨⟨(R u65 Z437 65),(R (R Z4714 u62 62) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1383 u28 28),(R (R Z5670 u62 62) u126 126),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2176 u41 41),Z7406,(R Z2176 u41 41),(R Z2176 u41 41)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z750 u47 47),(R Z4880 u124 124),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1599,(R Z5771 u124 124),Z1599,Z1599⟩,⟨(R u109 Z2357 109),(R (R Z7629 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3505⟩⟩,⟨⟨⟨Z35,Z3860,Z35,Z35⟩,⟨(R u6 Z1101 6),Z5248,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨Z1863,Z6779,Z1863,Z1863⟩,Z2673⟩,⟨⟨(R u6 Z260 6),Z4484,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1218,Z5389,Z1218,Z1218⟩,⟨Z2050,(R (R Z7326 u16 16) u80 80),Z2050,Z2050⟩,Z2856⟩,⟨⟨(R u43 Z519 43),Z4769,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u124 124),Z5704,(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R u92 (R Z1461 u90 90) 92) u124 124)⟩,⟨(R u43 Z2222 43),(R (R Z7433 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z906,Z4928,Z906,Z906⟩,⟨(R u87 Z1615 87),Z5792,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R Z7684 u64 64) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩,Z3579⟩⟩,⟨⟨⟨Z88,Z3992,Z88,Z88⟩,⟨Z1123,Z5269,Z1123,Z1123⟩,⟨Z1887,(R (R Z6877 u64 64) u128 128),Z1887,Z1887⟩,(R u113 Z2725 113)⟩,⟨⟨Z335,Z4574,Z335,Z335⟩,⟨Z1238,Z5448,Z1238,Z1238⟩,⟨Z2066,(R (R Z7345 u16 16) u80 80),Z2066,Z2066⟩,(R Z2891 u128 128)⟩,⟨⟨(R Z589 u28 28),(R Z4810 u124 124),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1498,(R (R Z5730 u62 62) u126 126),Z1498,Z1498⟩,⟨(R u43 Z2247 43),Z7484,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3339⟩,⟨⟨Z970,(R (R Z5000 u62 62) u126 126),Z970,Z970⟩,⟨(R u92 Z1662 92),(R (R Z5821 u62 62) u126 126),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u113 Z2519 113),Z7791,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3654⟩⟩,⟨⟨⟨Z159,Z4092,Z159,Z159⟩,⟨(R u87 Z1176 87),Z5292,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u6 Z1959 6),(R (R Z7172 u64 64) u128 128),(R u6 Z1959 6),(R u6 Z1959 6)⟩,(R Z2782 u126 126)⟩,⟨⟨(R u6 Z366 6),Z4632,(R u6 Z366 6),(R u6 Z366 6)⟩,⟨(R Z1305 u90 90),(R (R (R Z5506 u62 62) u124 124) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2088,(R (R (R (R Z7382 u16 16) u64 64) u80 80) u128 128),Z2088,Z2088⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R u109 Z659 109),Z4860,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1547,Z5754,Z1547,Z1547⟩,⟨(R u45 Z2309 45),Z7571,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3434⟩,⟨⟨Z1008,(R (R Z5027 u62 62) u126 126),Z1008,Z1008⟩,⟨Z1772,(R (R Z5848 u62 62) u126 126),Z1772,Z1772⟩,⟨(R u113 Z2552 113),(R (R Z7836 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1070 87),Z5196,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1840,(R (R Z6765 u16 16) u80 80),Z1840,Z1840⟩,Z2640⟩,⟨⟨Z192,Z4280,Z192,Z192⟩,⟨(R u87 Z1196 87),(R (R Z5371 u62 62) u126 126),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z2020 u47 47),(R (R Z7300 u16 16) u80 80),(R Z2020 u47 47),(R Z2020 u47 47)⟩,(R u87 Z2829 87)⟩,⟨⟨(R Z455 u105 105),(R (R (R Z4724 u62 62) u124 124) u126 126),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R u92 Z1388 92),(R Z5677 u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2196,Z7417,Z2196,Z2196⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z4886 u124 124),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u87 Z1603 87),Z5775,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7654,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u6 Z1105 6),(R (R Z5256 u62 62) u126 126),(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨Z1869,(R (R Z6792 u64 64) u128 128),Z1869,Z1869⟩,(R Z2678 u124 124)⟩,⟨⟨(R (R u6 Z271 6) u14 14),Z4500,(R (R u6 Z271 6) u14 14),(R (R u6 Z271 6) u14 14)⟩,⟨(R Z1223 u23 23),Z5397,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2054,(R (R Z7330 u16 16) u80 80),Z2054,Z2054⟩,(R Z2866 u64 64)⟩,⟨⟨(R u107 Z545 107),Z4775,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u124 124),Z5709,(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R u92 (R Z1465 u90 90) 92) u124 124)⟩,⟨(R u107 Z2228 107),Z7455,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R Z931 u90 90),(R Z4934 u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1621,Z5798,Z1621,Z1621⟩,⟨(R u113 Z2507 113),Z7708,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4016,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1130,(R Z5274 u124 124),Z1130,Z1130⟩,⟨(R u45 Z1892 45),(R (R Z7053 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2737⟩,⟨⟨(R u87 Z343 87),Z4592,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1242,(R (R Z5462 u62 62) u126 126),Z1242,Z1242⟩,⟨Z2076,(R (R Z7363 u16 16) u80 80),Z2076,Z2076⟩,(R u113 Z2928 113)⟩,⟨⟨(R u92 Z605 92),Z4843,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1510,Z5739,Z1510,Z1510⟩,⟨(R u43 Z2251 43),(R (R Z7500 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3357⟩,⟨⟨Z982,Z5005,Z982,Z982⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5831,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z7802 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3680⟩⟩,⟨⟨⟨Z165,(R (R Z4114 u62 62) u126 126),Z165,Z165⟩,⟨(R u87 Z1180 87),(R (R Z5301 u62 62) u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1972,(R (R Z7201 u64 64) u128 128),Z1972,Z1972⟩,(R Z2786 u126 126)⟩,⟨⟨Z385,(R (R Z4644 u62 62) u126 126),Z385,Z385⟩,⟨(R u26 Z1314 26),Z5656,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2092,(R (R (R (R Z7387 u16 16) u64 64) u80 80) u128 128),Z2092,Z2092⟩,Z2999⟩,⟨⟨(R u78 Z716 78),(R Z4865 u124 124),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5758 u124 124),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2315 109),Z7579,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3460⟩,⟨⟨Z1022,Z5032,Z1022,Z1022⟩,⟨Z1778,(R (R Z5855 u62 62) u126 126),Z1778,Z1778⟩,⟨(R u113 Z2556 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1083 87),Z5200,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1849,(R (R Z6770 u16 16) u80 80),Z1849,Z1849⟩,Z2648⟩,⟨⟨(R u1 Z206 1),Z4312,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1200 87),Z5377,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2032,(R (R Z7305 u16 16) u80 80),Z2032,Z2032⟩,Z2834⟩,⟨⟨(R u78 Z486 78),Z4734,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u92 Z1394 92),(R (R Z5691 u62 62) u126 126),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R Z2202 u105 105),Z7421,(R Z2202 u105 105),(R Z2202 u105 105)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4894,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1607 87),(R Z5780 u124 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R (R Z2457 u16 16) u47 47),Z7663,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u6 Z1109 6),Z5260,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨Z1876,(R (R Z6817 u64 64) u128 128),Z1876,Z1876⟩,(R u49 Z2694 49)⟩,⟨⟨Z309,Z4512,Z309,Z309⟩,⟨(R u87 Z1230 87),(R (R Z5406 u62 62) u126 126),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2058,(R (R Z7336 u16 16) u80 80),Z2058,Z2058⟩,Z2872⟩,⟨⟨(R u107 Z554 107),Z4780,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1472,Z5716,Z1472,Z1472⟩,⟨(R u107 Z2239 107),(R (R Z7460 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3263 u111 111)⟩,⟨⟨Z936,(R Z4949 u124 124),Z936,Z936⟩,⟨(R (R Z1647 u28 28) u64 64),Z5807,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4042 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1139,Z5279,Z1139,Z1139⟩,⟨(R u109 Z1925 109),(R (R Z7066 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2763⟩,⟨⟨Z353,(R (R Z4613 u62 62) u126 126),Z353,Z353⟩,⟨Z1247,(R (R Z5486 u62 62) u126 126),Z1247,Z1247⟩,⟨Z2080,(R (R Z7368 u16 16) u80 80),Z2080,Z2080⟩,(R Z2942 u105 105)⟩,⟨⟨(R Z613 u80 80),Z4848,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1516,(R Z5744 u124 124),Z1516,Z1516⟩,⟨(R u107 Z2272 107),(R (R Z7545 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3380⟩,⟨⟨Z992,(R (R Z5010 u62 62) u126 126),Z992,Z992⟩,⟨Z1742,(R (R Z5837 u62 62) u126 126),Z1742,Z1742⟩,⟨(R u49 Z2527 49),(R (R Z7816 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3686⟩⟩,⟨⟨⟨Z176,Z4206,Z176,Z176⟩,⟨(R u87 Z1184 87),(R (R Z5308 u62 62) u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1983,Z7246,Z1983,Z1983⟩,Z2804⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R Z4684 u124 124),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u26 Z1324 26),(R Z5660 u124 124),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2096,(R (R (R (R Z7391 u16 16) u64 64) u80 80) u128 128),Z2096,Z2096⟩,(R u43 Z3009 43)⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4869,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1576,Z5763,Z1576,Z1576⟩,⟨(R u109 Z2326 109),Z7601,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3467⟩,⟨⟨Z1027,Z5037,Z1027,Z1027⟩,⟨Z1782,(R Z5861 u124 124),Z1782,Z1782⟩,⟨(R u49 Z2579 49),(R (R Z7852 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3832,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1097,(R (R Z5206 u62 62) u126 126),Z1097,Z1097⟩,⟨Z1858,(R (R Z6774 u16 16) u80 80),Z1858,Z1858⟩,Z2664⟩,⟨⟨(R u65 Z237 65),(R (R Z4364 u62 62) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1214,Z5382,Z1214,Z1214⟩,⟨(R Z2046 u111 111),(R (R Z7320 u16 16) u80 80),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2846⟩,⟨⟨Z500,Z4747,Z500,Z500⟩,⟨(R u92 Z1445 92),(R Z5699 u124 124),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R Z2206 u105 105),Z7428,(R Z2206 u105 105),(R Z2206 u105 105)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4901 u62 62) u124 124) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1611,(R (R (R Z5786 u62 62) u124 124) u126 126),Z1611,Z1611⟩,⟨(R (R Z2482 u111 111) u128 128),(R (R Z7672 u64 64) u128 128),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1113,(R Z5265 u124 124),Z1113,Z1113⟩,⟨Z1883,Z6837,Z1883,Z1883⟩,(R u113 Z2714 113)⟩,⟨⟨Z330,(R (R Z4546 u62 62) u126 126),Z330,Z330⟩,⟨(R u87 Z1234 87),(R (R Z5413 u62 62) u126 126),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2062,(R (R Z7340 u16 16) u80 80),Z2062,Z2062⟩,Z2882⟩,⟨⟨Z565,Z4789,Z565,Z565⟩,⟨Z1490,(R Z5722 u124 124),Z1490,Z1490⟩,⟨(R u43 Z2243 43),(R (R Z7478 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3322⟩,⟨⟨Z960,(R (R Z4964 u62 62) u126 126),Z960,Z960⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z5814 u62 62) u124 124) u126 126),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2515 113),Z7783,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3635⟩⟩,⟨⟨⟨Z139,Z4064,Z139,Z139⟩,⟨(R Z1145 u70 70),Z5285,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1943,(R (R Z7144 u64 64) u128 128),Z1943,Z1943⟩,Z2773⟩,⟨⟨Z359,Z4620,Z359,Z359⟩,⟨Z1293,(R (R Z5497 u62 62) u126 126),Z1293,Z1293⟩,⟨Z2084,(R (R Z7374 u16 16) u80 80),Z2084,Z2084⟩,Z2960⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4853,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1520 26),(R (R Z5748 u62 62) u126 126),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R Z2294 u124 124),(R (R Z7563 u64 64) u128 128),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3395⟩,⟨⟨Z999,Z5021,Z999,Z999⟩,⟨Z1768,(R Z5844 u124 124),Z1768,Z1768⟩,⟨(R u49 Z2532 49),(R (R Z7829 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3712⟩⟩,⟨⟨⟨Z181,Z4236,Z181,Z181⟩,⟨(R u87 Z1188 87),(R (R Z5325 u62 62) u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z1992 u70 70),(R (R Z7282 u64 64) u128 128),(R Z1992 u70 70),(R Z1992 u70 70)⟩,(R u87 Z2817 87)⟩,⟨⟨(R Z404 u80 80),(R (R Z4702 u62 62) u126 126),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R u26 Z1330 26) u28 28),Z5665,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨Z2100,(R (R (R (R Z7396 u16 16) u64 64) u80 80) u128 128),Z2100,Z2100⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z4874 u62 62) u126 126),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1584,Z5767,Z1584,Z1584⟩,⟨(R u45 Z2330 45),(R (R Z7617 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3496⟩,⟨⟨Z1031,(R (R Z5045 u62 62) u126 126),Z1031,Z1031⟩,⟨(R u107 Z1815 107),(R Z5867 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2604 113),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1038,(R (R (R Z5054 u62 62) u124 124) u126 126),Z1038,Z1038⟩,⟨Z1833,(R (R Z6732 u16 16) u80 80),Z1833,Z1833⟩,(R u113 Z2617 113)⟩,⟨⟨Z188,Z4252,Z188,Z188⟩,⟨(R u87 Z1193 87),Z5362,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2006,(R (R Z7295 u16 16) u80 80),Z2006,Z2006⟩,(R u87 Z2822 87)⟩,⟨⟨(R u65 Z440 65),(R (R Z4716 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1384 u28 28),Z5671,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2177 u41 41),(R (R Z7410 u64 64) u128 128),(R Z2177 u41 41),(R Z2177 u41 41)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z4881 u62 62) u126 126),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u87 Z1600 87),(R (R Z5772 u62 62) u126 126),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7632 u64 64) u128 128),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3861,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1102,Z5252,Z1102,Z1102⟩,⟨Z1864,Z6781,Z1864,Z1864⟩,(R Z2675 u124 124)⟩,⟨⟨(R u6 Z263 6),Z4492,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1219,Z5390,Z1219,Z1219⟩,⟨Z2051,(R (R Z7327 u16 16) u80 80),Z2051,Z2051⟩,Z2859⟩,⟨⟨(R u43 Z522 43),Z4772,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R (R Z5705 u62 62) u124 124) u126 126),(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R u92 (R Z1462 u90 90) 92) u124 124)⟩,⟨(R u43 Z2223 43),Z7435,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z921,Z4929,Z921,Z921⟩,⟨(R u87 Z1616 87),(R (R Z5794 u62 62) u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2495 49),(R (R Z7686 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4004,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1125,Z5270,Z1125,Z1125⟩,⟨Z1888,(R (R Z6880 u64 64) u128 128),Z1888,Z1888⟩,(R u113 Z2726 113)⟩,⟨⟨(R u87 Z336 87),Z4576,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1239,(R (R Z5452 u62 62) u126 126),Z1239,Z1239⟩,⟨Z2067,(R (R Z7351 u16 16) u80 80),Z2067,Z2067⟩,(R Z2892 u128 128)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4811 u62 62) u126 126),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1500,Z5732,Z1500,Z1500⟩,⟨(R u43 Z2248 43),(R (R Z7485 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3351⟩,⟨⟨Z972,Z5001,Z972,Z972⟩,⟨(R (R Z1675 u80 80) u128 128),(R (R Z5826 u62 62) u126 126),(R (R Z1675 u80 80) u128 128),(R (R Z1675 u80 80) u128 128)⟩,⟨(R u113 Z2520 113),(R (R Z7793 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3656⟩⟩,⟨⟨⟨Z160,Z4104,Z160,Z160⟩,⟨(R u87 Z1177 87),Z5293,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1960,(R (R Z7175 u16 16) u80 80),Z1960,Z1960⟩,Z2783⟩,⟨⟨(R u6 Z369 6),Z4636,(R u6 Z369 6),(R u6 Z369 6)⟩,⟨Z1306,(R (R Z5508 u62 62) u126 126),Z1306,Z1306⟩,⟨Z2089,(R (R Z7383 u16 16) u80 80),Z2089,Z2089⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u109 Z660 109),Z4861,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u78 Z1548 78),Z5755,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2310 45),Z7574,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3436⟩,⟨⟨(R Z1014 u28 28),Z5028,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1773,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1773,Z1773⟩,⟨(R u113 Z2553 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3820,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1071 87),Z5197,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1841,(R (R Z6766 u16 16) u80 80),Z1841,Z1841⟩,Z2645⟩,⟨⟨Z193,Z4296,Z193,Z193⟩,⟨(R u87 Z1197 87),Z5372,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2021 u47 47),(R (R Z7301 u16 16) u80 80),(R Z2021 u47 47),(R Z2021 u47 47)⟩,(R u87 Z2831 87)⟩,⟨⟨Z459,(R Z4728 u124 124),Z459,Z459⟩,⟨(R u92 Z1391 92),(R (R Z5678 u62 62) u126 126),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2199,Z7418,Z2199,Z2199⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R Z776 u111 111),(R (R Z4887 u62 62) u126 126),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1604,(R Z5776 u124 124),Z1604,Z1604⟩,⟨Z2435,Z7656,Z2435,Z2435⟩,Z3524⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3866,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1106,Z5257,Z1106,Z1106⟩,⟨Z1870,Z6794,Z1870,Z1870⟩,(R Z2679 u124 124)⟩,⟨⟨(R (R u6 Z272 6) u14 14),(R Z4504 u124 124),(R (R u6 Z272 6) u14 14),(R (R u6 Z272 6) u14 14)⟩,⟨(R Z1224 u23 23),(R (R Z5401 u62 62) u126 126),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2055,(R (R (R (R Z7331 u16 16) u64 64) u80 80) u128 128),Z2055,Z2055⟩,Z2867⟩,⟨⟨(R u107 Z547 107),Z4776,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1466,Z5713,Z1466,Z1466⟩,⟨(R u107 Z2229 107),Z7456,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z932,(R (R Z4935 u62 62) u126 126),Z932,Z932⟩,⟨Z1625,(R (R Z5800 u62 62) u126 126),Z1625,Z1625⟩,⟨(R u113 Z2508 113),Z7710,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1132,(R (R Z5275 u62 62) u126 126),Z1132,Z1132⟩,⟨(R u45 Z1905 45),(R (R Z7056 u16 16) u80 80),(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2750⟩,⟨⟨(R u87 Z345 87),Z4596,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1244,(R (R Z5471 u62 62) u126 126),Z1244,Z1244⟩,⟨Z2077,(R (R Z7364 u16 16) u80 80),Z2077,Z2077⟩,(R u113 Z2930 113)⟩,⟨⟨Z606,Z4844,Z606,Z606⟩,⟨Z1513,(R Z5740 u124 124),Z1513,Z1513⟩,⟨(R u43 Z2252 43),Z7507,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3372⟩,⟨⟨Z986,Z5006,Z986,Z986⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5832 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z7807 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3682⟩⟩,⟨⟨⟨Z172,(R (R Z4116 u62 62) u126 126),Z172,Z172⟩,⟨(R u87 Z1181 87),Z5302,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1975,Z7215,Z1975,Z1975⟩,Z2787⟩,⟨⟨Z386,Z4658,Z386,Z386⟩,⟨(R u26 Z1315 26),Z5657,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2093,(R (R Z7388 u16 16) u80 80),Z2093,Z2093⟩,(R u43 Z3002 43)⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R Z4866 u62 62) u126 126),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1572,(R (R Z5759 u62 62) u126 126),Z1572,Z1572⟩,⟨(R u109 Z2316 109),(R (R Z7587 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3463⟩,⟨⟨(R u92 Z1023 92),(R Z5033 u124 124),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1779,(R (R Z5858 u62 62) u126 126),Z1779,Z1779⟩,⟨(R u113 Z2557 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1093,Z5201,Z1093,Z1093⟩,⟨Z1850,(R (R Z6771 u16 16) u80 80),Z1850,Z1850⟩,Z2651⟩,⟨⟨(R u65 Z231 65),Z4340,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1201,(R Z5379 u124 124),Z1201,Z1201⟩,⟨Z2038,(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),Z2038,Z2038⟩,Z2840⟩,⟨⟨(R u78 Z492 78),Z4741,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u92 Z1395 92),(R (R Z5696 u62 62) u126 126),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R Z2203 u105 105),(R (R Z7422 u64 64) u128 128),(R Z2203 u105 105),(R Z2203 u105 105)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4896 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1608,(R (R Z5781 u62 62) u126 126),Z1608,Z1608⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z7666 u64 64) u128 128),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1110,Z5261,Z1110,Z1110⟩,⟨Z1880,Z6821,Z1880,Z1880⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z323 u23 23),Z4536,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1231 87),(R (R Z5410 u62 62) u126 126),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2059,(R (R Z7337 u16 16) u80 80),Z2059,Z2059⟩,Z2876⟩,⟨⟨(R u107 Z556 107),(R Z4781 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1473,Z5717,Z1473,Z1473⟩,⟨(R u107 Z2240 107),Z7464,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3318⟩,⟨⟨(R Z957 u23 23),(R (R Z4950 u62 62) u126 126),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z5809 u62 62) u126 126),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4044 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1142 u70 70),Z5280,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u109 Z1930 109),(R (R (R (R Z7067 u16 16) u64 64) u80 80) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2764⟩,⟨⟨(R u6 Z354 6),(R (R Z4614 u62 62) u126 126),(R u6 Z354 6),(R u6 Z354 6)⟩,⟨Z1253,Z5487,Z1253,Z1253⟩,⟨Z2081,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u128 128),Z2081,Z2081⟩,Z2946⟩,⟨⟨Z618,Z4849,Z618,Z618⟩,⟨Z1517,(R (R Z5745 u62 62) u126 126),Z1517,Z1517⟩,⟨(R u107 Z2273 107),(R (R Z7551 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3382⟩,⟨⟨Z993,Z5013,Z993,Z993⟩,⟨Z1754,Z5838,Z1754,Z1754⟩,⟨(R u49 Z2528 49),(R (R Z7817 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3688⟩⟩,⟨⟨⟨Z177,Z4208,Z177,Z177⟩,⟨(R u87 Z1185 87),(R (R (R Z5310 u62 62) u124 124) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1986,(R (R Z7247 u64 64) u128 128),Z1986,Z1986⟩,(R Z2810 u23 23)⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z4686 u62 62) u126 126),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u26 Z1325 26),(R (R Z5661 u62 62) u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2097,(R (R Z7392 u16 16) u80 80),Z2097,Z2097⟩,(R u43 Z3018 43)⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4871,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1578,Z5764,Z1578,Z1578⟩,⟨(R u109 Z2327 109),Z7602,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3488⟩,⟨⟨Z1028,(R Z5039 u124 124),Z1028,Z1028⟩,⟨Z1784,(R (R Z5862 u62 62) u126 126),Z1784,Z1784⟩,(R u49 Z2588 49),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u6 Z1098 6),Z5207,(R u6 Z1098 6),(R u6 Z1098 6)⟩,⟨Z1859,(R (R Z6775 u16 16) u80 80),Z1859,Z1859⟩,Z2666⟩,⟨⟨(R u65 Z239 65),Z4368,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1215,Z5383,Z1215,Z1215⟩,⟨(R Z2047 u111 111),(R (R Z7321 u16 16) u80 80),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2847⟩,⟨⟨(R u78 Z503 78),(R Z4748 u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u92 Z1447 92),(R (R Z5700 u62 62) u126 126),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u43 Z2212 43),Z7429,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4903 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1612 87),(R (R Z5788 u62 62) u126 126),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R (R Z2483 u80 80) u111 111),Z7674,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u6 Z1114 6),(R (R Z5266 u62 62) u126 126),(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨Z1884,(R (R Z6862 u64 64) u128 128),Z1884,Z1884⟩,(R u113 Z2718 113)⟩,⟨⟨Z331,(R (R Z4547 u62 62) u126 126),Z331,Z331⟩,⟨(R u87 Z1235 87),(R (R (R Z5415 u62 62) u124 124) u126 126),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2063,(R (R Z7341 u16 16) u80 80),Z2063,Z2063⟩,Z2885⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4792,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1493,(R (R Z5723 u62 62) u126 126),Z1493,Z1493⟩,⟨(R u43 Z2244 43),Z7479,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3325⟩,⟨⟨(R u87 Z967 87),Z4994,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u92 Z1652 92),(R (R Z5816 u62 62) u126 126),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2516 113),(R (R Z7786 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3641⟩⟩,⟨⟨⟨Z141,Z4074,Z141,Z141⟩,⟨(R Z1146 u70 70),Z5287,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1944,(R (R Z7151 u64 64) u128 128),Z1944,Z1944⟩,Z2776⟩,⟨⟨Z360,Z4624,Z360,Z360⟩,⟨(R Z1301 u90 90),(R (R Z5501 u62 62) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2085,(R (R Z7375 u16 16) u80 80),Z2085,Z2085⟩,(R u26 Z2962 26)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4854,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1521,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1521,Z1521⟩,⟨(R u45 Z2299 45),(R (R Z7566 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3399⟩,⟨⟨Z1001,Z5023,Z1001,Z1001⟩,⟨Z1769,(R (R Z5845 u62 62) u126 126),Z1769,Z1769⟩,⟨(R u113 Z2549 113),(R (R Z7831 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3713⟩⟩,⟨⟨⟨Z184,Z4240,Z184,Z184⟩,⟨(R u87 Z1189 87),Z5354,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z1993 u70 70),(R (R Z7286 u64 64) u128 128),(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z2818⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R (R Z4704 u62 62) u126 126),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R (R u26 Z1333 26) u28 28),Z5666,(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨Z2101,(R (R (R (R Z7397 u16 16) u64 64) u80 80) u128 128),Z2101,Z2101⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4876,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1585,Z5768,Z1585,Z1585⟩,⟨(R u45 Z2331 45),(R (R Z7622 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3498⟩,⟨⟨(R u92 Z1032 92),Z5046,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u107 Z1818 107),(R (R Z5868 u62 62) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2605 113),Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29554 ok29554)
