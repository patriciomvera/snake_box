import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s14935 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1062940782262845478) (lf 57349) (lf 57349)) (lf 12886450356) (lf 16846315699) (lf 138549740404776)) (node (node (lf 13691363466) (lf 8781587019075087368230) (lf 13691363466) (lf 13691363466)) (lf 1695823) (lf 3195149) (lf 810734797835190300)) (node (node (lf 810740302977712260) (lf 1099008064202113132) (lf 810740302977712260) (lf 810740302977712260)) (lf 1585320401457348688) (lf 3514795) (lf 139646433427500)) (node (lf 7449436199) (lf 16040960235) (lf 107212987596830) (lf 9002776796880513089548))) (node (node (node (lf 2483101701) (lf 129753110380600) (lf 2483101701) (lf 2483101701)) (lf 106115557105825) (lf 138554908639412) (lf 131953475846196)) (node (node (lf 29139004465157) (lf 12752076842) (lf 29139004465157) (lf 29139004465157)) (lf 53331750412361) (lf 3195173) (lf 100060390408220)) (node (lf 57727649128487) (lf 1990851) (lf 3309941) (lf 105559559307328)) (node (lf 133602945179827) (lf 1135039063399416036) (lf 131954482479176) (lf 9003074034455920082956))) (node (node (node (lf 1006706695) (lf 846770199440212004) (lf 1006706695) (lf 1006706695)) (lf 112163408068740) (lf 17114816747) (lf 131954281152576)) (node (node (lf 253979) (lf 1062953977476120624) (lf 253979) (lf 253979)) (lf 680007) (lf 3506491) (lf 8053850140)) (node (lf 128104984289447) (lf 16443613413) (lf 3408255) (lf 1540191)) (node (lf 11363446580124630417428) (lf 140203773452495) (lf 1135039060579942512) (lf 846766899831537684))) (node (node (node (lf 9597722763) (lf 1062939679261130788) (lf 9597722763) (lf 9597722763)) (lf 44535388872717) (lf 140204578824383) (lf 138552290541646)) (node (node (lf 855771900802187406) (lf 134153036005432) (lf 855771900802187406) (lf 855771900802187406)) (lf 137453719077018) (lf 3359055) (lf 819742001653530654)) (node (lf 26941055131661) (lf 108807751456828358694338600) (lf 16912449603) (lf 1062937482385784844)) (node (lf 11437512781245968695334) (lf 132507192107241) (lf 92369580261406) (lf 1098959680723943444)))) (node (node (node (node (lf 1204357) (lf 103365502828586) (lf 1204357) (lf 1204357)) (lf 106115691372703) (lf 68727597867093) (lf 688172)) (node (node (lf 2080497675) (lf 8707655929791062081578) (lf 2080497675) (lf 2080497675)) (lf 100948774286038799349235726) (lf 3277077) (lf 918826688060915740)) (node (node (lf 6912663591) (lf 114362363281476) (lf 6912663591) (lf 6912663591)) (lf 876647) (lf 3178857) (lf 9371765743541136310324)) (node (lf 1450033) (lf 15772246187) (lf 107214463991860) (lf 7231916387398939181068))) (node (node (node (lf 4630618117) (lf 129754989854828) (lf 4630618117) (lf 4630618117)) (lf 106115624206496) (lf 66528306077753) (lf 105565330604086)) (node (node (lf 12147925125) (lf 9003074050948594499626) (lf 12147925125) (lf 12147925125)) (lf 62128917192781) (lf 3326245) (lf 1135007169977434140)) (node (lf 31339370061861) (lf 7047258181) (lf 3449251) (lf 1135012667535818816)) (node (lf 1089970077883973778) (lf 1135039063399366860) (lf 1080976073842098252) (lf 855777397218557966))) (node (node (node (lf 11208351879) (lf 6567833613938326896676) (lf 11208351879) (lf 11208351879)) (lf 5302198343) (lf 139105067245757) (lf 13690830920)) (node (node (lf 1279072873654468628) (lf 107763951239216) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 974871) (lf 3408193) (lf 138546787581980)) (node (lf 128104447385737) (lf 16443547813) (lf 13087719478) (lf 12617580552)) (node (lf 99517816152213) (lf 1144046262788374734) (lf 360476) (lf 846770198366470164))) (node (node (node (lf 11476885643) (lf 936852087592583204) (lf 11476885643) (lf 11476885643)) (lf 130305886871693) (lf 140204511707326) (lf 16912449620)) (node (node (lf 12886220958) (lf 936856480001851448) (lf 12886220958) (lf 12886220958)) (lf 6510321693) (lf 3391829) (lf 86869472444446)) (node (lf 59926403964941) (lf 132506789388457) (lf 107214597963804) (lf 6567779557548658819084)) (node (lf 12752183462) (lf 132507192074417) (lf 10603888670) (lf 12617678868)))) (node (node (node (node (lf 1597575) (lf 1062942981286101034) (lf 1597575) (lf 1597575)) (lf 1581121) (lf 68727329169461) (lf 16912449580)) (node (node (lf 86871016292486) (lf 8707664936990316838954) (lf 86871016292486) (lf 86871016292486)) (lf 114363102478478) (lf 3440925) (lf 112155286667292)) (node (node (lf 1035927981061849222) (lf 130855843250256) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1990885) (lf 3342697) (lf 9298023803242437673012)) (node (lf 7583834161) (lf 68726792233005) (lf 1135014320561684532) (lf 855781795130916876))) (node (node (node (lf 11074084997) (lf 1556640) (lf 11074084997) (lf 11074084997)) (lf 1614019) (lf 8523849851) (lf 12214796342)) (node (node (lf 2080563207) (lf 9002812845468741419056) (lf 2080563207) (lf 2080563207)) (lf 131955422773452) (lf 3244337) (lf 112155286896668)) (node (lf 57728185999397) (lf 7315693605) (lf 3375485) (lf 9372081002112122585152)) (node (lf 64325255864371) (lf 7584211023) (lf 131954482479188) (lf 801728704534691860))) (node (node (node (lf 9740205152082650513412) (lf 8707655926492527198244) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 57729796874249) (lf 139104127525053) (lf 16912449608)) (node (node (lf 10551960965571011592206) (lf 1062947375842525234) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1007643) (lf 3547567) (lf 86867056099358)) (node (lf 368683) (lf 7047274535) (lf 13691805772) (lf 8707529812508821061644)) (node (lf 134702859460773) (lf 62129856946257) (lf 13690830876) (lf 792714902036152340))) (node (node (node (lf 9887652997285959254020) (lf 1062953976670814244) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 130306155323533) (lf 3293443) (lf 16912449632)) (node (node (lf 417827) (lf 13154877508) (lf 417827) (lf 417827)) (lf 6241755165) (lf 3359067) (lf 8855301938875533361192)) (node (lf 59926403915789) (lf 128108541542568) (lf 13087014940) (lf 8707601870102859120652)) (node (lf 66524816023607) (lf 132507057660081) (lf 138549069316126) (lf 765702107344224292)))) (node (node (node (node (lf 7158066364012550996100) (lf 11812470832) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 175926222979120) (lf 138554908754148) (lf 12080185396)) (node (node (lf 1812111379) (lf 936852087995236394) (lf 1812111379) (lf 1812111379)) (lf 1712209) (lf 3408159) (lf 131948911886364)) (node (lf 22542605918217) (lf 1892547) (lf 3342701) (lf 1144013269855305780)) (node (lf 16107700401) (lf 110016824881924623227781164) (lf 112155286896675) (lf 12617613324))) (node (node (node (lf 13221601413) (lf 1099008062188847212) (lf 13221601413) (lf 13221601413)) (lf 97926681079912863791333380) (lf 1007723) (lf 112163071557696)) (node (node (lf 10738630792) (lf 882808892869345328) (lf 10738630792) (lf 10738630792)) (lf 696403) (lf 3522869) (lf 6443139100)) (node (lf 97318121824421) (lf 15906709733) (lf 3506557) (lf 1135039055815114848)) (node (lf 31339638464533) (lf 140203907735783) (lf 131954482479200) (lf 10738630676))) (node (node (node (lf 92368171745412) (lf 8707664933691781955620) (lf 92368171745412) (lf 92368171745412)) (lf 5302231115) (lf 1139544861982818492) (lf 138552156323916)) (node (node (lf 105014166282383) (lf 1062953977610338354) (lf 105014166282383) (lf 105014166282383)) (lf 1810587) (lf 3260741) (lf 6715425577628246376478)) (node (lf 128654337392778) (lf 66528037642313) (lf 786499) (lf 792721504743063564)) (node (lf 31339772796967) (lf 62129856716849) (lf 16107044892) (lf 96766955749396))) (node (node (node (lf 9887797121271134789636) (lf 134151425392676) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8707800064226900869260) (lf 3211529) (lf 16912449656)) (node (node (lf 1466531) (lf 15839232108) (lf 1466531) (lf 1466531)) (lf 778319) (lf 3408225) (lf 139646433132588)) (node (lf 3288653839) (lf 7449976939) (lf 139651063988252) (lf 846770197829599244)) (node (lf 172631513251882) (lf 1085498367650955440) (lf 112161460944936) (lf 1062939682751217700))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 792727003643379754) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 138551351550132) (lf 137455330025650) (lf 12214255660)) (node (node (lf 112159649513604) (lf 846773498377797674) (lf 112159649513604) (lf 112159649513604)) (lf 61028331806735) (lf 3244301) (lf 86867861291036)) (node (node (lf 1026919682362613922) (lf 15839248492) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 193520556818524) (lf 3539297) (lf 819754093865517108)) (node (lf 7449436175) (lf 15906726059) (lf 131948911886371) (lf 93467883945996))) (node (node (node (lf 4630585349) (lf 134151156957240) (lf 4630585349) (lf 4630585349)) (lf 869299194305052832) (lf 8523817079) (lf 12080578612)) (node (node (lf 46732801187861) (lf 8707746001783609655338) (lf 46732801187861) (lf 46732801187861)) (lf 62127843434569) (lf 3227941) (lf 918834384642424860)) (node (lf 31338833174537) (lf 8929278100447367282850) (lf 3252619) (lf 918839883542921280)) (node (lf 819754100241744018) (lf 1080994218402152652) (lf 13087211592) (lf 129751768203276))) (node (node (node (lf 2617319431) (lf 855777398694952996) (lf 2617319431) (lf 2617319431)) (lf 1026932878448541828) (lf 2072701) (lf 12885884992)) (node (node (lf 10671579283) (lf 1098982774495150128) (lf 10671579283) (lf 10671579283)) (lf 974931) (lf 3522875) (lf 138546787385372)) (node (lf 128104447402121) (lf 15906676933) (lf 3473791) (lf 720652915320127496)) (node (lf 11363716797751741530132) (lf 9372026984762366017742) (lf 138551552344184) (lf 9002749779680795328532))) (node (node (node (lf 10403029131) (lf 1098968476816965668) (lf 10403029131) (lf 10403029131)) (lf 59928820162573) (lf 17114808558) (lf 786516)) (node (node (lf 104464343359630) (lf 1540152) (lf 104464343359630) (lf 104464343359630)) (lf 6510321749) (lf 3457359) (lf 86867861733406)) (node (lf 59926672416811) (lf 108807751488355205487591464) (lf 16913031292) (lf 10738565132)) (node (lf 11437512781245968695318) (lf 132507192107217) (lf 10603560990) (lf 9932570644)))) (node (node (node (node (lf 1597573) (lf 104465014456362) (lf 1597573) (lf 1597573)) (lf 140200686117047) (lf 68727597867061) (lf 786476)) (node (node (lf 5301854223) (lf 9002803834970951778346) (lf 5301854223) (lf 5301854223)) (lf 100949364644900102929465358) (lf 3293461) (lf 98959536521244)) (node (node (lf 88859811120682653817520134) (lf 127556503011396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 106994141370981130044981282) (lf 3211625) (lf 864790090139303988)) (node (lf 3288703017) (lf 1941613) (lf 1080962874132037667) (lf 8707655913298387664908))) (node (node (node (lf 4630683653) (lf 134153036365940) (lf 4630683653) (lf 4630683653)) (lf 106115489988768) (lf 1693419988264583272) (lf 12214501430)) (node (node (lf 98966046916740) (lf 801737494453698608) (lf 98966046916740) (lf 98966046916740)) (lf 62128917192777) (lf 3162407) (lf 918839882200645660)) (node (lf 26940786647049) (lf 7047258149) (lf 3506553) (lf 1080969471739166784)) (node (lf 1482805) (lf 1957999) (lf 1144026468625399884) (lf 12617629710))) (node (node (node (lf 1122313) (lf 792723698129174564) (lf 1122313) (lf 1122313)) (lf 57729796874309) (lf 139105067180221) (lf 786504)) (node (node (lf 1279072873654468620) (lf 9003074054247129382960) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 1007709) (lf 3440961) (lf 1144052852273938460)) (node (lf 128104984289417) (lf 15369543845) (lf 12886237248) (lf 6272559594774731063308)) (node (lf 134702322573477) (lf 1144046262788341966) (lf 12080021532) (lf 855777397621211156))) (node (node (node (lf 13624500363) (lf 1062952877159186468) (lf 13624500363) (lf 13624500363)) (lf 121510062301381) (lf 3162371) (lf 17046683732)) (node (node (lf 303139) (lf 16375513144) (lf 303139) (lf 303139)) (lf 6241820749) (lf 3424597) (lf 1080950780041494558)) (node (lf 26941055082509) (lf 131957033582820) (lf 13086818332) (lf 738667308461096972)) (node (lf 104465887019174) (lf 132507191877809) (lf 10603986974) (lf 1062953975597072404)))) (node (node (node (node (lf 1204363) (lf 1098971778305130538) (lf 1204363) (lf 1204363)) (lf 175926222979120) (lf 112434676543674628493180980) (lf 17046683692)) (node (node (lf 113259295359110) (lf 97867943788586) (lf 113259295359110) (lf 113259295359110)) (lf 1071971074416656526) (lf 3490077) (lf 113254932512796)) (node (node (lf 1384489) (lf 134155988795496) (lf 1384489) (lf 1384489)) (lf 1876163) (lf 3178861) (lf 1080962874132299828)) (node (lf 11216124835161333661736) (lf 110016824881924623630630988) (lf 107214598111286) (lf 8707664920497642422284))) (node (node (node (lf 13221568645) (lf 1062957274937262148) (lf 13221568645) (lf 13221568645)) (lf 1663171) (lf 1024123) (lf 138550679928886)) (node (node (lf 3691241495) (lf 104465416257584) (lf 3691241495) (lf 3691241495)) (lf 14027440332) (lf 3277107) (lf 112155823800348)) (node (lf 57727112224777) (lf 7852564549) (lf 3391869) (lf 131949449314388)) (node (lf 29140480991253) (lf 8523735119) (lf 13087211604) (lf 87970862792724))) (node (node (node (lf 1188989886728839174) (lf 9002803831672416895012) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 12101532530700077023300) (lf 1139548161054703836) (lf 13690994764)) (node (node (lf 1288081172555055126) (lf 1098976173398360114) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 104576584825608356753915930) (lf 3178821) (lf 1080950779504066590)) (node (lf 352267) (lf 16040927463) (lf 13826023502) (lf 738678309214519308)) (node (lf 134702322458773) (lf 62129856946225) (lf 13825064988) (lf 846773496901402644))) (node (node (node (lf 9887797112474035109892) (lf 12752027684) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 130305886822541) (lf 3318163) (lf 17046683744)) (node (node (lf 1351843) (lf 1062963873886077008) (lf 1351843) (lf 1351843)) (lf 8389369885) (lf 3391835) (lf 98962489376812)) (node (lf 3288686631) (lf 131957033582760) (lf 131954482479132) (lf 9002749775282748817420)) (node (lf 66524816023605) (lf 132506789224625) (lf 11274649640) (lf 792723705108496420)))) (node (node (node (node (lf 1089541) (lf 1062947379332612146) (lf 1089541) (lf 1089541)) (lf 106115691421873) (lf 1135041812513980596) (lf 112162266251316)) (node (node (lf 3422724115) (lf 1062952877561839658) (lf 3422724115) (lf 3422724115)) (lf 44535523156041) (lf 3473695) (lf 8053424156)) (node (lf 57727112241189) (lf 1990891) (lf 3162479) (lf 9372080995515052818484)) (node (lf 1466419) (lf 139104396091627) (lf 112163272884296) (lf 1062953975060201484))) (node (node (node (lf 11074183301) (lf 15839002732) (lf 11074183301) (lf 11074183301)) (lf 97926681115941660810297348) (lf 17114833147) (lf 113262583201856)) (node (node (lf 1269787) (lf 1062952877964492848) (lf 1269787) (lf 1269787)) (lf 64327135043605) (lf 3359031) (lf 131948912214044)) (node (lf 92919941079177) (lf 16443580645) (lf 3539325) (lf 1144052852273938528)) (node (lf 64325255864357) (lf 132507192058063) (lf 13087211616) (lf 6493992585651732906004))) (node (node (node (lf 1138699) (lf 9002812838871671652388) (lf 1138699) (lf 1138699)) (lf 13893214411) (lf 1720444884832141406) (lf 13825114190)) (node (node (lf 105014032031887) (lf 12752142386) (lf 105014032031887) (lf 105014032031887)) (lf 2056395) (lf 3293509) (lf 810734799982854174)) (node (lf 128654337392778) (lf 108807751488355205487820872) (lf 1597536) (lf 103364831576076)) (node (lf 65424767508531) (lf 62129722695761) (lf 983068) (lf 801722101290909716))) (node (node (node (lf 9463480452) (lf 93469628776486) (lf 9463480452) (lf 9463480452)) (lf 8707854109071898132620) (lf 3227913) (lf 17046683768)) (node (node (lf 88255274414894044227608610) (lf 15973449838) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1040479) (lf 3440993) (lf 131948912312364)) (node (lf 7449485351) (lf 8255283307) (lf 89620801224734) (lf 855777397084340236)) (node (lf 172631513251866) (lf 1085497268139327664) (lf 11275075624) (lf 1098968479770247204))))) (node (node (node (node (node (lf 1106053) (lf 801734202898137130) (lf 1106053) (lf 1106053)) (lf 16913006781) (lf 2007157) (lf 12885426220)) (node (node (lf 13691363460) (lf 855780697632538666) (lf 13691363460) (lf 13691363460)) (lf 61028197556295) (lf 3293453) (lf 86869471903772)) (node (node (lf 1026913085091496068) (lf 16376119412) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 193520556818512) (lf 3162467) (lf 819754096281436212)) (node (lf 7449403407) (lf 16040943787) (lf 131948912074796) (lf 846773496364531724))) (node (node (node (lf 1409392645) (lf 1310776) (lf 1409392645) (lf 1409392645)) (lf 106115624304816) (lf 8121147447) (lf 138550545711156)) (node (node (lf 10182836931262867980292) (lf 8781587021274110623786) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 62128917192783) (lf 3260709) (lf 100062001020956)) (node (lf 57728185999399) (lf 1876069) (lf 3408249) (lf 105559559405632)) (node (lf 1089971177462849698) (lf 1135039063399416012) (lf 138551552344136) (lf 134149814779916))) (node (node (node (lf 9597689991) (lf 8707628904894762926116) (lf 9597689991) (lf 9597689991)) (lf 125357547602052) (lf 1711436586065756252) (lf 138551351017536)) (node (node (lf 10671579275) (lf 12752126000) (lf 10671579275) (lf 10671579275)) (lf 778311) (lf 3350935) (lf 131949449314332)) (node (lf 97318121808009) (lf 15906676901) (lf 1597468) (lf 765699906710355976)) (node (lf 103915996995749) (lf 1144046262788374758) (lf 10603446300) (lf 90169885884436))) (node (node (node (lf 11476770955) (lf 11006312484) (lf 11476770955) (lf 11476770955)) (lf 59928551661581) (lf 17114808510) (lf 16107044948)) (node (node (lf 104464276209806) (lf 129755123646520) (lf 104464276209806) (lf 104464276209806)) (lf 6510321741) (lf 3244369) (lf 86869472346142)) (node (lf 24741897609229) (lf 108807751488355205353373736) (lf 17047249022) (lf 6272631652368769122316)) (node (lf 12752183474) (lf 132507192107185) (lf 98966650126366) (lf 1062952876085444628)))) (node (node (node (node (lf 1138823) (lf 882798996190953514) (lf 1138823) (lf 1138823)) (lf 140200686117023) (lf 66528306044981) (lf 16107044908)) (node (node (lf 113810124955787) (lf 96768432144426) (lf 113810124955787) (lf 113810124955787)) (lf 131405666967695) (lf 3375389) (lf 100059182366748)) (node (node (lf 127005875314855) (lf 8781695128555888640080) (lf 127005875314855) (lf 127005875314855)) (lf 1892581) (lf 3228009) (lf 864790090944610356)) (node (lf 4362477613) (lf 68727060930605) (lf 1080962874132160564) (lf 9002803818478277361676))) (node (node (node (lf 4630814725) (lf 1540256) (lf 4630814725) (lf 4630814725)) (lf 565315) (lf 1693419988264583224) (lf 12214599734)) (node (node (lf 2080563219) (lf 855781797546836016) (lf 2080563219) (lf 2080563219)) (lf 12396716465226540220488) (lf 3457327) (lf 1080969471201902620)) (node (lf 57727649128485) (lf 7852630117) (lf 3187075) (lf 9298239982621621616704)) (node (lf 31339638579237) (lf 69826572574799) (lf 113262784675918) (lf 738678309751390228))) (node (node (node (lf 1188972292462395396) (lf 846773497975144484) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 44535120437257) (lf 139104664527037) (lf 16107044936)) (node (node (lf 10478164980977407000588) (lf 129754184122416) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 761883) (lf 3506497) (lf 810734797835304990)) (node (lf 1044928033423917192) (lf 9003074085041038983332) (lf 13087801408) (lf 6493920523659648335884)) (node (lf 134702322573461) (lf 1974385) (lf 12885426204) (lf 8707628896098669903892))) (node (node (node (lf 1155085) (lf 1098981674178215972) (lf 1155085) (lf 1155085)) (lf 130306155323589) (lf 3260675) (lf 16107044960)) (node (node (lf 319523) (lf 1556668) (lf 319523) (lf 319523)) (lf 8389369941) (lf 3490133) (lf 9298239963929923944478)) (node (lf 59926672416805) (lf 1080992019110461608) (lf 10939432988) (lf 846766899294666764)) (node (lf 35737953558581) (lf 132507057856721) (lf 131951999451166) (lf 12751896596)))) (node (node (node (node (lf 1597579) (lf 11409817642) (lf 1597579) (lf 1597579)) (lf 21475369016) (lf 139104664576181) (lf 100067638165556)) (node (node (lf 113260302033034) (lf 11408965674) (lf 113260302033034) (lf 113260302033034)) (lf 130855844044942) (lf 3522845) (lf 5637505052)) (node (node (lf 26940786663461) (lf 134156257230956) (lf 26940786663461) (lf 26940786663461)) (lf 1925351) (lf 3244397) (lf 1080962874669400116)) (node (lf 132504104607913) (lf 110016824881924623630630956) (lf 107215269593152) (lf 1098955282677432332))) (node (node (node (lf 10000375941) (lf 1062977066146562152) (lf 10000375941) (lf 10000375941)) (lf 1613893) (lf 1040507) (lf 139650191573046)) (node (node (lf 3691175943) (lf 1098975073886732336) (lf 3691175943) (lf 3691175943)) (lf 16107839694) (lf 3309875) (lf 112156629106716)) (node (lf 57727649128457) (lf 7852564517) (lf 3416479) (lf 1135039055815114836)) (node (lf 64324987412517) (lf 110621361578709332567834702) (lf 138551552344148) (lf 1062937482922655764))) (node (node (node (lf 1188989886728839172) (lf 96768029491236) (lf 1188989886728839172) (lf 1188989886728839172)) (lf 12101424440460528091144) (lf 1139548161054703804) (lf 131955086458956)) (node (node (lf 1288081172555055118) (lf 11945836594) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 1810635) (lf 3195205) (lf 86869472018462)) (node (lf 11476942986) (lf 15638257831) (lf 786467) (lf 747685508469276684)) (node (lf 1098981675319459988) (lf 62129856913489) (lf 688156) (lf 855780696156143636))) (node (node (node (lf 9887797121270128132100) (lf 9003074047650059616292) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 8707854109071898132676) (lf 3350935) (lf 16107110512)) (node (node (lf 1368227) (lf 13960183888) (lf 1368227) (lf 1368227)) (lf 16980353229) (lf 3318163) (lf 1144013269854748716)) (node (lf 3288686607) (lf 131957033566376) (lf 13087211548) (lf 90169349013516)) (node (lf 66524816023593) (lf 1085498367919587504) (lf 105564391079976) (lf 801730904363253796)))) (node (node (node (node (lf 872488965) (lf 11946688562) (lf 872488965) (lf 872488965)) (lf 106115691421857) (lf 138554908754100) (lf 113261777895476)) (node (node (lf 12013707411) (lf 12617859114) (lf 12013707411) (lf 12013707411)) (lf 53331750412365) (lf 3490079) (lf 139646432804892)) (node (lf 31339370061863) (lf 1925315) (lf 3285391) (lf 864791190456238134)) (node (lf 3691421747) (lf 139104396091621) (lf 13086916680) (lf 1098982772079230988))) (node (node (node (lf 13221798021) (lf 16375873652) (lf 13221798021) (lf 13221798021)) (lf 97926681115943859833552900) (lf 16980599027) (lf 12885590080)) (node (node (lf 2080612379) (lf 1098981674983522352) (lf 2080612379) (lf 2080612379)) (lf 12544308438262509879364) (lf 3359035) (lf 8053751836)) (node (lf 128104447402149) (lf 15638241477) (lf 3359103) (lf 1135039055815180400)) (node (lf 64325255864341) (lf 140203907735759) (lf 138551552344160) (lf 6567779561946705330196))) (node (node (node (lf 1006739467) (lf 97867541135396) (lf 1006739467) (lf 1006739467)) (lf 1679437) (lf 1720444884832075870) (lf 13825212494)) (node (node (lf 87971601793166) (lf 9003074055346641010738) (lf 87971601793166) (lf 87971601793166)) (lf 1663131) (lf 3342661) (lf 810734802398773278)) (node (lf 128654337392778) (lf 108807751488355205487820840) (lf 1597560) (lf 882793497290637324)) (node (lf 65424767508519) (lf 62129722695729) (lf 16912449564) (lf 9002812830075578630164))) (node (node (node (lf 112159649513604) (lf 1071960076548161574) (lf 112159649513604) (lf 112159649513604)) (lf 8707854107422429315212) (lf 3293449) (lf 139654889193596)) (node (node (lf 88255274378863047984037892) (lf 16376103028) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 778271) (lf 3473761) (lf 8053850156)) (node (lf 7449485327) (lf 7315742795) (lf 107212987269150) (lf 7231889365801174908940)) (node (lf 172631513186330) (lf 7852679219) (lf 131952670539816) (lf 11007164452))))) (node (node (node (node (node (lf 1138821) (lf 93469226237994) (lf 1138821) (lf 1138821)) (lf 16912982196) (lf 68727597867123) (lf 13825065004)) (node (node (lf 1171471) (lf 7231916403891613597738) (lf 1171471) (lf 1171471)) (lf 100949364644900102929465414) (lf 3326221) (lf 1134993975837704220)) (node (node (lf 1026919682161262724) (lf 8560226106682844512324) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 843877) (lf 3309923) (lf 9297978767246163886132)) (node (lf 1360147563826987046) (lf 16846250155) (lf 13087211564) (lf 855780695619272716))) (node (node (node (lf 2483134469) (lf 127555966599272) (lf 2483134469) (lf 2483134469)) (lf 106115624304800) (lf 8523800631) (lf 139650057355316)) (node (node (lf 10182981059645083369476) (lf 127554758180906) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 53331750395977) (lf 3309861) (lf 100063611633692)) (node (lf 57727112241161) (lf 7315726437) (lf 3424633) (lf 105561170018368)) (node (lf 8929043885775664726162) (lf 1135037413930598604) (lf 139651063988296) (lf 765699907113009166))) (node (node (node (lf 11208302727) (lf 93469494558756) (lf 11208302727) (lf 11208302727)) (lf 1026932878448541828) (lf 1711436586065690716) (lf 139650862661696)) (node (node (lf 86871821664394) (lf 8707746005082144538672) (lf 86871821664394) (lf 86871821664394)) (lf 581655) (lf 3375425) (lf 1135039055815114780)) (node (lf 128104984289445) (lf 16443547845) (lf 13087522846) (lf 1062937482117349384)) (node (lf 103915996995733) (lf 1080995317913796814) (lf 11274616860) (lf 6494019607249497178132))) (node (node (node (lf 11476787339) (lf 882808892064038948) (lf 11476787339) (lf 11476787339)) (lf 114912724082885) (lf 17114710206) (lf 983124)) (node (node (lf 12953329823) (lf 1556536) (lf 12953329823) (lf 12953329823)) (lf 8389402717) (lf 3293521) (lf 1134993975838146590)) (node (lf 59926403964965) (lf 132506789404841) (lf 107212987154460) (lf 6493992581253686394892)) (node (lf 12282380454) (lf 132507192074449) (lf 105563719991326) (lf 1098981673104474132)))) (node (node (node (node (lf 1204359) (lf 1044928582776586282) (lf 1204359) (lf 1204359)) (lf 140200551833759) (lf 66528305913909) (lf 983084)) (node (node (lf 113810124955783) (lf 855781797144182826) (lf 113810124955783) (lf 113810124955783)) (lf 130855844045002) (lf 3391773) (lf 4832198684)) (node (node (lf 1035920284480454790) (lf 127557308317776) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1925349) (lf 3309929) (lf 864790092555223092)) (node (lf 7583703085) (lf 62129722466349) (lf 107214464286772) (lf 96766418878476))) (node (node (node (lf 9463472261) (lf 129755124072556) (lf 9463472261) (lf 9463472261)) (lf 581699) (lf 2056315) (lf 131953610063926)) (node (node (lf 3691175955) (lf 8707664940288851722288) (lf 3691175955) (lf 3691175955)) (lf 132505178595533) (lf 3211569) (lf 1135012667535654940)) (node (lf 31338833158153) (lf 7315693637) (lf 3219847) (lf 1135012667536113728)) (node (lf 31339638579221) (lf 8523751535) (lf 13087014996) (lf 765699907515662356))) (node (node (node (lf 9740205152082650513412) (lf 855780697229885476) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 57729259970569) (lf 139104664395965) (lf 983112)) (node (node (lf 1302559) (lf 134152230699056) (lf 1302559) (lf 1302559)) (lf 1007691) (lf 3522881) (lf 819741997224263710)) (node (lf 1044931881915941000) (lf 7449944167) (lf 1597512) (lf 855765302456254476)) (node (lf 103915996881045) (lf 62129856946281) (lf 589852) (lf 6567833605142233874452))) (node (node (node (lf 42334217805837) (lf 12617809956) (lf 42334217805837) (lf 42334217805837)) (lf 114912724033677) (lf 3285391) (lf 983136)) (node (node (lf 352291) (lf 1062957276816310340) (lf 352291) (lf 352291)) (lf 6241820701) (lf 3539285) (lf 1134993975838441502)) (node (lf 59926672416781) (lf 1080992019110461608) (lf 13086916636) (lf 855774098549407756)) (node (lf 66524279136309) (lf 132507057856689) (lf 10604183582) (lf 134150351650836)))) (node (node (node (node (lf 1597587) (lf 1062946279820984368) (lf 1597587) (lf 1597587)) (lf 21475369008) (lf 139104664461493) (lf 105565196386356)) (node (node (lf 113260302033030) (lf 882808892466692138) (lf 113260302033030) (lf 113260302033030)) (lf 130855776895118) (lf 3359007) (lf 6442811420)) (node (lf 31338833174565) (lf 1990887) (lf 3309933) (lf 9298239976024551850036)) (node (lf 16107577512) (lf 110016382146554406048989228) (lf 1135014321366990912) (lf 1062952875548573708))) (node (node (node (lf 11074117765) (lf 15570567272) (lf 11074117765) (lf 11074117765)) (lf 46734412161093) (lf 1007731) (lf 12885491776)) (node (node (lf 1319049) (lf 11811618864) (lf 1319049) (lf 1319049)) (lf 16107839692) (lf 3391797) (lf 1080976068271767580)) (node (lf 57728185999369) (lf 6778560549) (lf 3441021) (lf 138546787582036)) (node (lf 64324987412501) (lf 140203907735787) (lf 139651063988308) (lf 1098966279941685268))) (node (node (node (lf 11342520453) (lf 801730897383931940) (lf 11342520453) (lf 11342520453)) (lf 12101532526851584983048) (lf 1139548160517701820) (lf 13691191372)) (node (node (lf 1288081172555022350) (lf 12617924658) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 2056413) (lf 3227973) (lf 1144001175226777630)) (node (lf 15704875170) (lf 16040911015) (lf 1335392) (lf 765699906978791436)) (node (lf 1499191) (lf 62129856913457) (lf 786460) (lf 8707655917696434176020))) (node (node (node (lf 81000834017453136196747268) (lf 129753378816036) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 8117504253868195217548) (lf 3178761) (lf 139654083887216)) (node (node (lf 1400995) (lf 15570796648) (lf 1400995) (lf 1400995)) (lf 794719) (lf 3375457) (lf 100063611633708)) (node (lf 7449485355) (lf 1925227) (lf 138551552344092) (lf 6494019602851450667020)) (node (lf 172626681348122) (lf 1085498367919390896) (lf 11274879016) (lf 90170691354660)))) (node (node (node (node (lf 1409359877) (lf 12617777208) (lf 1409359877) (lf 1409359877)) (lf 106115691323553) (lf 134706416615604) (lf 12080382004)) (node (node (lf 1220629) (lf 1098982774092496938) (lf 1220629) (lf 1220629)) (lf 62127843434573) (lf 3178789) (lf 819754091852234780)) (node (lf 26940786663433) (lf 1925283) (lf 3482023) (lf 1135007169977974838)) (node (lf 92487031301390908245950482) (lf 139104396091597) (lf 13087014984) (lf 12751831052))) (node (node (node (lf 1105927) (lf 6494019616045590200356) (lf 1105927) (lf 1105927)) (lf 125358017388738) (lf 17114816755) (lf 12885688384)) (node (node (lf 237595) (lf 12617908272) (lf 237595) (lf 237595)) (lf 12544308438262509879316) (lf 3391803) (lf 139646433132572)) (node (lf 97318121824393) (lf 15638241445) (lf 3383707) (lf 1540179)) (node (lf 64324987297813) (lf 140203773485263) (lf 131954482544752) (lf 738671706507608084))) (node (node (node (lf 2885787659) (lf 103365099323428) (lf 2885787659) (lf 2885787659)) (lf 59928820162629) (lf 1720444884563640414) (lf 13825409102)) (node (node (lf 104464343359642) (lf 134152364916786) (lf 104464343359642) (lf 104464343359642)) (lf 2056347) (lf 3424585) (lf 9297969747952281223198)) (node (lf 26941055131685) (lf 108807456308923179341512744) (lf 16912449571) (lf 1044923083876270092)) (node (lf 11437233557518980268054) (lf 62129722499121) (lf 17046683676) (lf 103364025581588))) (node (node (node (lf 112159649513604) (lf 12617826342) (lf 112159649513604) (lf 112159649513604)) (lf 8707854109071898083468) (lf 3326217) (lf 86864371630108)) (node (node (lf 125906229469349) (lf 1071971073275052112) (lf 125906229469349) (lf 125906229469349)) (lf 1585320401457348688) (lf 3490145) (lf 1144046255204073516)) (node (lf 2886000655) (lf 7315742763) (lf 107212987498526) (lf 8707628891700623392780)) (node (lf 139101174472885) (lf 16443662515) (lf 11275272232) (lf 765703206855852070))))))
set_option maxRecDepth 524288 in
private def p14935 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9fa0abc0f502ad035617e80d4833f0bdc18240f181e2067a11cc22d047108f6116823c81f703ac07d428985f20a2215cc2b90579034617e80d081af0bf406b42fb85f61172143c2f9050d0a2e17c828a8987134426144b989a212e2249c501092511ee291847a89ab14bc26a44f58a52149a236c53508d912de29a84b685a714fc16944bd8a7e12f2262c4c50a21137626284dc89cf13d4273447d89ea11f2244c51d09110c2e296830a88d714b423544f38a5a146a185c505061513c6283830a85a713c4169446d89e60b4a001c46d0005042e1a880ed81da042a17fc2f705fd034e17e80d286030bdc180498b93be0c6c0aa80130351117e17d845e92af03e44c544d9805613624a0c0f51281252e07b894a927f03d449f493381ee255a1bac0f706e9100607c89328753072c1d441a78396069a083c0f9080103ce0798106847f08c411f424584620912492c0f71249040e0798102820b03cc082410181e60402088c0f50221055607b8154821f03d40874241846209024efc0f702ad056607b8158835303e40d441a381f2068a0d2c0f90349277610589a68a3303dc28c494d81ea2532035c0f700d5276e21d89c690bf06f40df885e93b326a424c44eb882213aa4ebc4f90a6714d4299852185e6261226bc3970a42135a4eac2f31311274620889d089d70ae417984ea93a70cfc1b744eb888a028c27544978a7e125c48d49d185e61242181c2f70605273e20489cd886624aa4cec5350a66111226fc0f313390e7629484de87370e741cd44958a062624268849487370e6c19149cb882a105c4c149bb8a7e0bec4dd4997817e0ba417b8435132e0c0a29ec53f0a7a258a4b8c53f0a7a25be21a896e92c710d44b844bf884e272c4e28963097d25861748435017e25824e5c435133d272621a8960938f083c23249c5886a116e17d845a93870ba44bbc423086a0bec4bb49c1891e1322248c0a3092126fe0db80c888e3000c27a8470879703dc1e5491b85fa246a276c50109d9138629f84e082bb03dc0ae42bf8572028c20782ef057d26f617b89a512f2248a229c2f5073e114a28fc2f508a5115e17a8456895b147c2564525885a149429949bb8a7a116a4dcc40b125513fe27f8501099a25aa4dbc2f705ce10c44bb49b581460bbc20784908a4b14d429249b38866102c22249b18572102415f49af84b60ada4d6c28d012925764ae821685b30b6406f49ab88122612495c2f705ce24aa4d4c535097d12ee29f84ba899f134426744e38a3e138a4d3c43b08c92696174830293470bdc212843512ef116c4bb8302934307c44bdc2f705d225ec181499f833a249a4b7c2fb12dd0bfe15582fe933b0cfc081499b833607924ccc4cd0a0213fc181499785f613dc27f853f0a0212f429e84cd03fa11740bb8216932b131c266853f0a02125c27f80d3059a0c0a4aec95d0a7926064c0849693270a341e34991888210fc191498f816614da4c6c50109fd262e04e81a2931302fc0644987892e14fc263821692870d4c19c894289230ae42484985886611124c1c3b707720c8a4b0c2fb12c1260629f84f692ff082406f4961860613dc29f84970a7a25824bec91d12f708544bcc4ff0a0213324bbc4f712eb14fc29e497385ea0e7c22b497185f6109c22d496f875e11724b6c0c108660bf4059819d03f612fc29a849901a525ae0c8821692d314d4299453785fa030406944eb8a6e0afc29484ea92cf0ae415f84e91239259629989638a6a15024b0c0d30592116a248c2bf09d614a424880c892bf0d4c231492b888a0c0c4958532893b140424e448f8a6a123a295c4ff0a0214aa4aec53f098d256e218844492b3031406f40fd805a03f24abc065079525561c283c4863f0c7c18a8047021d0db619c836c92a70ce41d1415b81ee056a28cc38302b701940ad44a18a3212824a0c355128125461ab83c4810b01a417040818102001c042427f86ae0e1413f8110929f0e0c0ab41cd81f207324a6c355028224fa0e6c09d039a24ca4a5c06702b1252611682650479136e27a84da872b0f3c1ca494780be01da11dc22d057608ea1cac3790729251602e807092870f841b7450d8a4614324a0c04902211206297848088d711ac00145218a46145226cc22d06660aec11e447381e600ec0e7810688b311cc290445588aa0b5c22c42478462091a237c09b09b211bc24480a6927f012408745198a5e12ba1d4c0f3075111d623a8518895714b425541a781e60d241ff81070012069a16ac13901e624fc082830d061e0b5249fc005000e043c18a8158896711bc2594243846200f41a58242927b08c401e834b0489122e053847388e6122a16ac10f04ff00340ac427984fe0b5413c493b8a2e121627a84849273120c49bc52309ad24d6079803d06960412251c5150713148c251406b871201ac0ad493387fe06a21d4c34907fe06a40048106874b0e9418783a8812f14fc24b4095812a003404b49318c46199c208867886eb019c0aec38302b90dce1ba830d06e524be032807a925b0e141e344e989f20d9629a84e886c70d941838362925714d427c492984b609d2200c40103510f2e1c2815c87930f2c18a83c8924f02fc0fd492580d2056a491c1f30429248617e80bd1235078e0f6819d03c5247e0ce81c2923b0bdc1718302923702cc069491981d603f248bc03500f9) (q (ReplayFast.packedGroup 6 0x2a0621b80f08e6b14ec2ee45b5818216d229dc735150214ec3314a818e6a175a49dc93b072d122e04d848a8e6b1cd44af448b891612d253fc2ed13551c5e02480908a77102405e84330a4214c429d8097097a133c38b4987930e034a143c29b050d26c617689b092f325e44afc2e706051cd627b8503012e12f426780c108661c5e06a821702ea07f2294c211040620b2248c40f017a124217bc29d0a510bae0f882f68573105c20a832284a70bac11b82b90852094a1b5c95f06d51c4e39a87130e2d08660c6821894fb120423c4a7b86720daa394c40908890a7e14f808b0e511cd6389840f0e6929e6189831906d529ce18c831d046629ca120c045012108fe120823f048600cc19e814e868f0d1c11f4a778076283253ac0610121027604e81a894330c4450c4a6f8416119220dc3ff0835278614e8a328e0710242058702917b08dc48448b9808e0162297c2a7046e14bc180441b8692106a389c40908161c4a20fc30f083d1936153864c914705440fe472987620a2a388c9e105110d9e1b3836913211c2e388840b08121c2a388c711081e1ca23c6c78d05761d32443c88702de05844514887918e05a444341e781f203d40f347d3917222f415d87d2948701142b7c02f00b101562b6856f0031014e029800100a9128e0b884a294270e0c1d141e1837a078222ac06508a91f7601887dc9227019c0aa40fd81d603f215ec0290579074e0e98a128b6b07ec26089a9093a150453744eb93a20b44275459184b2290a2c4c5b50b1210242c845b5881e102c2da47e18812244a3e1c7bd0fc206b43e14a73878a0a5a538c145020928ee51d85b894df0304536c45b0592034a13ac2af046208cc13a4a6b846208cc17a839f04f929a611989f68b6f051c53145ab841607920fcc5ab0b4e08dc2db41f783f20b440fb4a678602260406a48c986aa04e419f88c881ef03dc0ac831d003116b601b85ac94cb01940aa4a63867e298601b810482930cfc0a480310209297e1bc839694bb011c52dc355021d01c650a807094b3022c06a4a578082013252ac13f14a7011c1ab810e81db010c0764a5184a20d7a1ebc3d7149f0d3c1af486d86ae24fa0f0c1b910d9077e0f082c903bd24e60148239127201ca526c0211231292e024829089470cc452484a3072d28961a7832b144a29224c9c38106ae0f8c4c94a49804e2462184c30706120e5a523c04f148b137423f4a4384920a841444a41837206bc4244a3f8f721ff40dc882487770eec147486b858e0c044c080d288ab00dc041434786860d1c22a4841917e21bc0b587988edb21ac420877902ce1db2420c169108121ae3cb886b02ca226a51ec0150016020a51dc5bb06b2167a2d6c34502090a8e15185ad0b420aa42cd45ad85560a9c2d442a38b72167c15185ac81bf039c06f49258692040a420c1711081240e01b810090eb02fc24847738ee621d40b7885290ef21543ba816f10ed234e49282e08f3f2284462815f02c60584439890314521e7a42dc38513bd1f760a281008fb7004c05547bd8fb61f7442d81bd0f791f760dd81b90fb91f6e46987db037e215a51cc345020528de01a80aa93d70d5c4f5453d8a7a0c0a51ac1511139202e0aa8151101528ce1728300946300e429a4a2f87f60a341fa4a2d86320c741e3453d8a7a13da515c2e7060128a601b8a0c944f01840494a2586be131425449f593ea246a20fc31b083d288e06180de94431f6411c41c3857e028c0ce81c2943f0d7c50ec04f143711f4287428b84b20a2a50cc31b0745285e20589cc8a4b0b9c292484d82aa213250ac389090514962058524909b213450b8a151105285e0af816b0ef128560b28784909b213442081610ed9284e01d8a11869203ca500c2cb06050cee19d8a00941f067431649bb93760c02506c34501e5282e2078624885b10b429583009413001c0ac49b38e0a102438345258a4a26ca503c0bf05e6032a17bc0b305ee0852502c0bf019524a61cf8928937726ec27b44ef89261302274c4e9057d09d617a839f04e912e617784951239070e27784b90385280e01b807a94030ce422a49ff855e0a4a4fec23305c127ee0ca822493f30b8c18049f7877a0a3a4fac981123926de21389b6892f030424b84f693e7030406a49f1806e03ca278c4f109b608e2464c105000a043a3ecc4dd09510f0646482bb0fb10efe1e083bf0645091e1a18246811b031404680dc93cf02f406940d193ce0342261c4c30a7527be030807a93db0964169428784920a1a13dc245068609ea4f5c04902212086214882092530abc49449e9809602e227ec4e309f9279e163828893cb083c06f49e3841e079216dc2db04f92786271849a93930b2421649a5806600bc13c4999806a01ea201c1a1080514ce2998540932b019c1e54967857610aa4a7c43508bf108c22d43b38766117a4a4c423136d247e12482888a7f0d041d0453580c2020a297c4e9057114b6211843108b510861a38246883b1084188841c8943246425081928a530964144452786ae0442291c47109e1147601e834b01e5146e1de843b08c50a1e12c82868a23129c242807889230bbc24842f785ee2652283c2f7133111be0d8846e8a0b03044e4450185c6259a268c1ed123d03f619b80fc88bb0bdc4d2439581ea253a182c32707290bf607b894e857b0cbc4a4427f81ee) (ReplayFast.packedGroup 6 0x202444088130576029c26e847f100e11bc1c78805049e0714407833f13e1029e00f80ef0fe20e2c42f883f006e20244408813065a08ec26c824f0722203c19f80f3035607140538804805703bc3f8838b00620af442f8803107e2024015813b0ffe05e4116402b806222044098935020220340e281cf100a1ebc403802b057611bc26c825d11490af607787f100620e2c3ee8499028a0d241a58813101a11ac3ad8757038a073c15e44df801a01ea235c83100f50e3e0288041045b27bc3d340ef82ce205200dc92503a60d2450889f10226006c01e8031071e217c3a384df02721d0c40887b51066208441a880101de017c11683510086014423b84ab08d603b404d81d7034e206a3a1c169101a203c3ff824f151e010c523438f822620fc3b0875d0e86137c09c832f0ebe1d5412783510086014423c847f09aa131411c838f06bd1d6e414875a903f0fbc4a942bd8f5e201440382bb005211bc15e47478e8e05a43a24499806229c2123c033048d0c960e98473039e0c941a284df003a00ec40f8101022604e424c8169106a20844008351008628741b044999022203c40687ff151e093c1a88498904320d41278832903f00ec470882110520d140828147103e209c214882a904311cc19f8345104123860b488e1102611cc19f880f107310a440348219072208441a4829905223860b48808906f20f441b84291049237613086488caf195c03785da91a7234c3ab815f0ea5234e0b581610fe1229642f8081107d22060e88a1090bf217c0b781691005217e4088161102d20fe3ac876102c61d5a0fdc0bf03f51f663ec80fc8fbf0124049443d92f2085a201c43d080501f6006807c892b12541804733935e0a5a38ac03101711c4e21a89c50e1f15044d48aaa87930a341e446e786522a32372c8a502fe220236fc8fb113a06060c0887e8db701ac1c188d28b1f06b446e440b88161b6c36f45898b12163a205c40b0dde1044372440b8816103c37346db88121b6a335c66b0fe51c2e0b4883e8cd7200c0b287588cb724c432d80b28cd31c2c397872708221c3a2c7c5b30b1e10442e146638e261cf438a84110e65196e2048a0a896b12d410b463d870e216c231411791c621bc08b887e8c5723f421488f68c131f7c42f88e089bf051c26f45e98416079408384648bab036404a44998c660d8222fc33102e22922059c6630cd22a9c335865b0c7a08342f485d5041618ac05989e7093226a4304843308bd19a62ea865b0c7a2a9c33589a70cd20b9c21980bf0a5617a44c0830303f618aa553caa708bf117c3344667841623b222fc65b0c7a199c55487110cd610d422f854113521754304c609155702fc4514aa98cc617a42ea865b0c7a0ba44b083030cd613dc4ee8097131e18aa551c4331145249e21989268ccb239c10d88b683db07b410a465b8cb618ac55486630cce0c0c28184cf1549196e5518aab09ee025c5568665155e19ac4ed85e90a36196c4f94aaf9552198c4bb8666955b13fc555caa90606198a554c66305d21752551caa30cd619a43318aa79292199a551c6630baa11743348aa70bd22a8c21980bf041e07ea553c211019e199c07482ea954b07c410a4aa38c56198c4bc821503e2199a292c4250a492a8610188e285f30a7451982f909ed13c611684f0953f0d5449f43d184be093411c42ad87a20a0c1564a9d87e60dca1b6c3ef06d92a6e03d8a9980c60372435c2eb0bb520c6006800700b10ff61e98a5e81e30ff40784819905a20c410d881886e311a416f80e4867b0cf41b84711841a269a061c20901be030c22cc1e9127e079418b81a88827022c06a886b0e21029e04d82bb07fa029c22c8412903b06cc40e4a0f941e187a54bc749049e23c254ac9eb06ae025451683c9078e271c18789909527099425146b385c60b9417486b294cf02f45334a918652093c0298a45047114ae106842b81ce20c217fc35905fe14ac21549ed80820074027499b864e0d4412883db06bd07ee27b84bd133607ea113c209044d275e4eb891c8fdf003408747bf825a2922236c7bf036e218a1c3c38713bd0be617c82e513d90b063f788eb037221e2142c2c1050a11b2547c01d064e0994546c24f04712a2e0d181a5001e0c5c0884981931e26044af4a8983da084a541ca8301a92a1e17382d094db03044ba8097086a29b238bc35712a913f60338716888f10c4223428989fa0a2239bc2e705c61cda148c011002a0244148440d881a148a32dc08b0cb52a160c68216859f0ef416749ff8c6e0aac320429384b60a4a168c433071a111a167c25b13fd0346270809705a20b3c068466181161982319c4d50a15125e24b863295070b341804a018416119a4fbc25b055e27da4e5ca010a8113a6274891c92e710ec4b944538876114c4e58462940326a40fe49d982e2205a283c507042d2706155819e933b0d2c122469d831a1a72153c2a704a51cd601d8100896b131c2668975131a12d22b0c0f901ea07aa229c43b08a5157e21982ed133914ee14e808b051514de4ec81fc8a53270406544b59402117a13dc27b04ed015e02b80a901710bc6178806f01950bae29d8671096a14ec1758632896b075c29d852903561cd405e82e908ba13dc27c8503012e12f424784cf0a6e262406a8217019602b4058802500ba157c2b0817508e311c40fe81f7096a))) (q (q (ReplayFast.packedGroup 6 0x1106078810708820b7c06f80bf0dd226d43714441834a25b40788107034a18b410581e5033613ba21fca170dc110460d28107017e10444e880b2882310fc30f843b08220aac30c443f887e187c27580b2887f0bcc21d830109f225a432d89848823198c4e6410d821a07a2078c42f087603c40d281070cd210444e6870c882321d439289b90e4d07860538091077a0a5a083c5cb088210440d2896d03c2082c08341e18d4e285c352410788220794083800f087610fc2a7841d03d2081c0f0444185be104406f81a50d021a0c50b8684882303c42e641a5887606942ee41e194020d5c11281e10272043a055c0ab133d06960d2843b017e19e44da80b2834b10ec31240f188761044312843b0422080c0788441087e069450788d6888325e422040f18822172c208862305e6075c208842f0a8e123c4d48969124e26ac2228989140e026e04d8025091603c22a3c43b0422080c26484418882085a297c18510fd10462a3843b0422080c29784110aa514be29785470876084410186bd11c610ec2a88553883a23f22a8c1bd036213be4ea84ef124d153e04e81e48a9327ac43f45478876084410188e303e610ec33c44418882151c47d817702fa14b444e454788c223b229fc17f030621f2299c4bd098d02ae05584c08a5f07cc21d8211154114b60ac80670f55149606c80e889cb24ec03c44d986ae043c00683ca893b0c9c1cb446f89b6145c287830906bd11b6319835e87db0cac08d835106bd0ce619c83ed06dd0106020804e88d704fc52e43d184be0f42233c8bb0f0a05a4441445b88b605ac0b781611089116e22d877102be1dfa22dc16302da1d92229c1bb0b1d02460088015012110a612688dc83c318240f087c103761f9a209c0d9043e03a21e8c361049a24dc27282ac8787064433643c184960a2a1d8c78d0f110eb6469866a858b018414687de850b0b14142438f80462a421c5c0f5152909d613a8452851700b41454371803a295a120c06704810d8619783d085f307bc29242eb82d61efa11ec33704790a4611982908587110c17542b194e6029a152ca69014d09d613a80a685230a44053423d805a08f2151c1ff0c4d0a8601789ee853f00bc497428b866e288407e42878662246213bc277142a117a13bc02704c601d2129c16d02de1d4a124c3c1119d08c617a820683f7040c080830f1411031648980c481c30cc452640c581c203140aa41f985d2299a0cfc4090165035605e80d4814f029c2ae40cf8e220d82053c55b033e07ec2a880a70a8e039c06785650a8a0ba44d181f90a91033e00a80110461029e2a282e9019e14142b280a708cd037e10680de83f7154c12e82b303f602ca118c20d071507ee118855b0a9e0a7445e41f984120e3a0cfc19f03f60a8c158854d049229e411881f90b4216e42d885a905c608dc2978907085223a20fcc19f03f61534124855303f20ec415182b114f2094c1ac8a2d1219094e15182b10b3e16742cd89f909ee13842a9828b063a005418c801102b20f1c14f86e511fe15fc107811083f30a8c158855304620c7418c83c3122224241d681f883f7067c0fd82f50462002c1198015056a09da124c5530b7616fc2d982a509fe27e20fdc19f0aa607ec12485bb0e6e170c1528a2b09f225a4168858684930c84189819f083229e41248a3b0b7a1f842d742498aa6067c0fd8a79054a09242d28359056a243a124c5530a9a067c0fd82a505ce13fc18041fb8b4216fc2dc85c10b620a844fc84090abe13e20cfc54d0aa6067c2b5859f017e117427b809703f629642bf41fb8b3e168c17489770b4e117428184cf154a164c4ed820f0b4a10cc0fd419f8a9a154c2ad819f0a8a02fc161856513c2140c26784f709c21644043828707561574552824906e21522124c24905ca02fc12c82a1082509264f082a109f2157427d839d06ca09244bd82530b010b0e4f084f712ea10d422d82c305f1067e2a885530ab60a842a280bf05d2067c27c848f019601b4535855d08cf158c20ac9cf0165103e44e88bf02c623e2201c423086a26ea1b8c20f06e109de03d8276814f10ec17a80a68723022c0a887a8865b0cb43de81b1036a11b2192c325109e210c0b0876e871f005400880e70717024c0714363818227d21b0c43b014d0cb63de87c3035e06cc4314325864a05ac0b28884864b1e1c0af877a8483036412042fb8a5a10242994235832208d215ec415080508ee00380f2846b257417d422d841e119a0e7c14314b9071617a89288387103c0f781c281df008c37340ab893a263a053c015002e031c4fe405187020f9429f402b87020f941d1401f803e014200dc15101de1fc400d893d1019006e05380ef0fe208b40a3880f02721ffc1a8802b064e044c1c588090e8a093c0118235100e071400d8813017210a401d832506c21d5c28584d5015507160e781d10f5e204c0e2823a845b03bc3f8822d007604040e78808845b00ac05c41c583a2204c15d81c5100a11bc40340a7805603bc3f8838b10be20fc01b8809014e04040e780b8814f03bc3f8838b10be20fc01b880310122204409802b0e8a044c0538473039e0cfc1a5880f101a093c1ee80ab09b6143c41c83628157008c373825d0156004c48b40a781de1fc41c5885f107e00dc01587450f5e029c4ce880c814f007c08980ef0fe20e2c42f883f006e) (ReplayFast.packedGroup 6 0x1172050c0a1030d026e53f809a84af0d644b3825683ef296404581f709350be619382f887a3008c1e8427780ba09da093c1271335106e4d08186834b00840d241cb8396106a1b0c02306c10bae19582ea881b12440c34367937a061a191c3b9076e0ef4053832283ef138c0fb43358f5605e445f41f383e207cc36c429b9246185212bc35904ad07de12c81f6843302fc2998218846b083c2b0836683ef0a6c48f4187830e02ca0f6c17f1139078e037865283c3063428341df875e08d2051c0a30971070600789c6833b05d40fb41878cde0bbc2838153831a183a084c4bd03ed033610781e8816b08cc0f040af830e07640fb408f84a2122a046c4ff06050066046808f003102860f88425033a07b40f180cd03be07dc21b8439015e02d44e480a10212054c20640cd817e06740f1899f038213440ef81f7015e02d4165843708720cd40848153019a009c29145918452065422c457f92ca253a178c0bf05e109ee4f7827a8ad729943cc42238412088a2b1c209044914de0a885368abf22fc10f88ec8aa710d4387896e8a6714cc45145218a4227922a8c503099e2a12213c42703a511ce0a884728987130c5554469954614cc542436786d20d9c4c184688a9f210428c8a348a430b7c4e3409b817e249c179852113aa281c4df809a8a5325c4298423d8fb208f2099c74910de04cc47b4453810628da0d8c1b10a5205b422941b1835a06c43b94445888a235442e81bb11bd14a63b4884902de2162222c44510ca06d447545018f4206dc3c9407d800a01f2245c04306a2287a220c4411139119e0ba889c888305843cc443f88ce10fc22081610f2d110644d843f82de058c3bc40838026002404142a3837a1fea0e6c1ff039a10fc151848b03fe187a21fc1ff0b950a8e1518441087d130603280f6891b22ac42b816d11a1122e4b085e482bf006c239815f102d11ce00d881082bf057c3fc443f838a07fc21f82fd0476116e532825388b6094c3fc816b0ec1116e3f989d90eb110fe0a881c510290c9601782a11535076e22d848a839b1c440e281ff039a08240ed87090d3e1c140eec0bf0649076e0a880dd112a08240ee8a8b1126076c31387130b9503760aa891300d203720eec151112a21ec0ec81dd03ee26a42a089c50c4d0c9621181d3886a05444e589c4839b07144ac880a838b07fc0e6832508e6074c10e856b03890c9621f8325038a087424680e70a9e1b4221fc325038a10fc28080bf0e0226d437c4325864a0712249c7c702de1d2a1d9c88b0f0205bc45443a9875205840b487d687531d340b18750864b0734110821d03fe08ec1d484c1064a0ecc24988e70aa606bc2af8790875308ec110821d075211cc2a985630a5215422b1c56311cd154e11d88e70aa6158e44f81bd0f95154e294849288e711cc188809c8aa305840b487d501be2302294c52902c222cc0de88c28a53239c0de88c30f3a058c51489008983239c44781b1035e154c44f423b93be0554187823a8767074c06f855102c60eca249c7d50e9e058c51487ea8767236447281b112010c960b081690aa2113446041c583fe10fc29481ff087e0734311851d064a063c31385cb0c4210d421180bf155613044d484930a820bc41d9861b038a1872192c221043a23120e6c43f03fe073419285298b461bd2192c5630a5215fc0b583248a53088410e81ff14ca1e7a192c221043a0c942c885288b43057c0b587828ac707fc10e82210ac61e7a2c0c5a110a9158e2c88221119a08842c0859d0ac5122e24585a502e21c2a2d2c76702ce1dda2c0ca6504422154446816709d50e7e1cf8080839b087447385a5043a169c0dc87ed039a16022d3c21d10e5169610e88db10e606b447341b38b4a169c3e881b31155169e0dc81ad0f9d16964258a410f75163e009858e8aff0874110876f064a16442bf45a38d161bcc4b080e70d99168644681650f1d167e466859d82e21e3a294c5290f0d166e00387da8b271dd442a8161108d1646228844b0db5160647385811209163e004807a8b0f05bc43042c18582161c0dd81bd0f89161e3f181bf10c916060dd88728aff05ac0b788708a6f030429b898e8ad7241447381b111b515462a888b28ac7088442a455f869227c2042c06b010a05522a9c1d30f95154646181b11159151e01881008a0310fc2ef448d81ce140405182ef017e26244da848d091e29b427c891d0dd11406073821d0a8e14042e2854f886a1fb42da81af11cd151e2a388e68a03027c28085d68a8f10d40d885b50b8914a63cd816d0edd13be0c4887702da05ac3d144eb9076088446642ff884a0bfa22cca2308b2038a0f6c99f0a6607b2245c45b10a222240b2878a842714a41094445835a06c443c44418436269a21fc21d134d104642f883e84ef05c413b440b8816104445881ad10a510460dd81b11091102e45a884b036a22aa033c045051a019a17cc3cf14bd019e0338092834b0cac0998918820f006c3b0881102ca1fe2078c33f028e0dba06fc34508e502ae0bc887e801f003c205844105be03c406f8107034a02ac20882f90bdd104605582df01be10fa055c42f015626e4318440b834a03c416f80df088210ec00784110dba102c4e6441193021112007c0f1082210ec1058a010bd207a41dc800f021e081c4fd44458e0a1c0c4e644418c3e041c22080a30165)) (q (ReplayFast.packedGroup 6 0xb22020c8bf10de04ac010825d04e209cc47a88f1066e09341458239146a137423f8041059103863a488bf10de04ac010803304ba23e40b68287094e121407080790f310386019825d117e23e4437833102da1d24010812b050e12a423a80e111ea0f7c1cb837706fe277c44e40e18066097445f88f910de0cc40b68749004204ac14384a908ea0ff447d80e10f5605d4499889c81c322fc4ca82c500e311a444e403384aa23d4019807101c202043cc85d7048e0da447886b10556092c1b386b68483041409d82a6845f2274120882c80e300cc3a480e100e209843cc8255045e23d2130c3450056115401b85ad113a27bc09c853f0f5501c607080330bae095447a807104c223da038c74904aa23d4040879901c200cc1e1886f04a20a0403888f106860f5a130c3ef05510956070803307e20ada038c02100e20692121c47b00a508be12188f104c2093435840e1917e038401985c905fa1102070c8bf084a020442085c8806723e40408799064611c4040879911f2038421688f7006621bc0a28031048623c4132868900b2011c092c87f01d7049447140338bae11c407080810f3223e421688f705320adc1e683eb11f610dc1a7837902e203ac193804b08be28942518a93093e12a44788475098a28cc0198421060a0d7427d88fd073a101c12a822f06150ee609b88e281c302043cc847111f2175c07083b8892305e43d54323864623d2238c0810f3223e445f816f0b91109622a8424833b0234436819d117d11a60b9887e887324cc47d44378262238a216c3f3056d109644e84250119097e12f828a861b0c340874425806e14d220dc3cf149d10360ba81730f5621fc09d886c87af21bc3a481650056227447d838306ea284c40f87ab079a23dc099832b069e27b450d835e876f0e4c44e43b5868a12621c9c17310fe05d41aa813d127e1eaa1adc12f11c50b9613089388253092c11c40fd90de03f409488e2856704ec529424f826a05dc44e8383049e0ca41eb850f08fa27b429642a9876e0aa4326428184960984194893881c30f343a4840d11ea0fcc1f588fb01c20a0415940e186f223dc1a783270e92175c1ad88f1048621bc099817101c2128c24f84a905ca13cc26283b508060d721adc379069e0c9c00e8265049e2a3c2cc84d309b613c427985170a1e0ed41c9835f06b6108c1738137080e10b2206c263081a1922091c12311c5103613183cd003a094412688f711e20fa412188fb10de0de40b8833109c90f0e02f805d059222721dcc2b711ea098c1dbc655055619221cdc17d11f50da6131826111f2091c478436787de23da1a6c19d1139090612088ec8647098c2e842ef91f6019c3d542cf82fe1eaa164c3750f550b0e146892c85731c8c39282370e410a9e0bd887e853721fc12bc18511f508fe0bb889c8433179c045863a842b060c44e421388261eaa108c1830f5507f60b2879883ef295443f402582e605d40bb802483eb0bf444e41f3828221fa0f1c8e310de045c0978a550e9106760bb88fa830f006c417416b92c6253c37b40ff82d6161a06ac1cd040d00ee2a38101007602e2069c1dd0cdd02c62af882c815b07bc47140a18006190204dc0030c8902360ba87aa811321fc0bc817302f61eac44e899511f5009647d85490f55000e04d81e305d2028404681e308ba13dc04b80d5011202f406980b1015a140c2678a85124207cc0d584f9091e12f417485850b0628144c4821701fe00940ba8003043207f207fc45d0a06133c27b84bd033a085a050c09b0142078c05e845d09ee025c28184cf150a296430389610a36184a050c1e308ba13dc04b809b01aa021c05e80d3058e13ec1ce84f906ca061c050821101d20b0c05986510cc225844bd867d054e0b3c32c409b8136078c22e8503099e02844b585ec8137078c22e8503099e061c10b818912f607d420d84f9091e25a427b84bd013607cc0fb8975129e028454285e10be21b5c2be857b04ea08fc07f41f783c6106c22e8503099e028454286ce83e7085410980bd03ee07cc0eb81e308ba140c26784f9091e13dc25e809705d2034c06a80ad016202245028989042e25ac01281750b161634238421989662a0210ac213017a078c22e84f7012e296410a81f70c3a258428d8438842b028410981f7030e084407482c30c49084e0fb80a10bc907ce0f1845d0a06133c27b8097030e07cc490829a83ef0d9c0f141f383c6117428184cf030e02840f9821483c7078c10c821303ee19ca07fc43b08c60edc1dc82bd05720c8c1cd80fe83ef02f40508187042203a432581f70cda0f0c4c38217058e0b2426484cb091e13d41ce80b305de032404f89e904ad07de2ab80bd0a3602cc32e840d03ee187c13a865281ff03fc1b4834c843302840c38213042203a41618670842717ac050c0a1132e02840f1c60b03ba061a050c491084a19cc248818d0142078c10c89db042508661088199031a061c31681f1116d084e108843683c7078c4ed846883c706340c381e30c5a07c405f82190596084a0f1c1e308d302fc234867083c7078c2ab8274814319cc248800f138e06342aa85590c3e18b454484c70992132c25d84bd091e12dc27a80a08923182c309849108ba13e4247841b12d213dc25e809b13b61842248c41b0c05026e04d818688730d9c31344378332081445f44258aa2) (ReplayFast.packedGroup 6 0xcc12e81a5094e121426d808901de026202dc04f00b6010204cc8f104e61e6202dc86f11ee0cac019825d0a3205743cc805b004e01dc2418389086e2462027c04f113a1b7c014806711f5013e014804111f60dd43d5804f08d614ba027c04110de00a41ba87ab11f61d240278119072a21fa027c5f3030a07ca020c8fb005223e4020804f013222740b481670f3221bc01b814511721b7a04cc09909320b54187887f1296038204cc8f910de05c414f8798809f010447d88f9005200cc12e87490132013c44e81690f3216dc47b832701560ee402c40ab926a04e40c0404f80520b54027409991f201044378167113a05c42b540598e920a04478404191f200a402088f700b202643a4803110fe051407585f2806300c40a288b88133016447d803304ba0be428a893701de23c404c887f030a0aa436f4099805204e449a405991f600cc12e82f90a2e121428a8389005221bc0d2874900b222740c187ab01121e6403981808113009c4a34073827e290a02cc03304ba0be428a838910de06943a483cf06f2016443f811b08be0614029879880b321bc0d28749005200cc12e813f063e056c3cc8437094501060148041067e016424c874880b300a447d8073028e0b5443f81230be50106019802911f601043a4846b10fe03840a5804500b22a744d2404190de23ec014804100e7227436f8067929a0842020c041009f21fc0c282a8808300a40a0835b0be500a645f802900e6013c0208067068a00c44ca80fc80cf103444e4029809e153c43788bf00ce23dc096802911ea013c019825d011101ce0278041117e23ec039854f00620d141204073805223ec039809907f223d445f83d90d3101ce01488f5009e22fc019825d10de01cc47b812d011302243cc8273014b0f044784073917e02943d580730155029645f88fb054e029402040e1830a1eaa014c04f0052010445f80e111f60f8c159887f02f21eac14682b481fb04143d5813b015503860278029068a01040188241117d00a6027803304e221043cc826d11e200a402088bf04ba03f42538485128a01dc3d5805f045d02960a18a9e809f22fc47c80a511ee0f7402783fb0bb1014e15087aa809f22fc027804101c223ec159805310fd0386020804f01c222fa08ac115117e0acc1234115917e23ec070c2a70062011c09d8058814b013c04cc14900810226013851105d5013e43788bf00ce013c1fd88f911ea0f7c0b6869880cf22fc0398088809f23e445f886f02da00cc12e804f0f32009c033887f00e623dc1ee812d05d6128c253837906fe121447d8079913a01dc02d83ca80cf009c45f816d06620104019825d022a0a1c25384a9090a11d40b9806680e7073c0204067928a0ff4177889c809f23e445f886f02da0cc4020803304ba1cfc3a0826f11e200b402788f707ba04b4143823d094a12a42448475098a0c241cc839706ba110c176837b06fa102439488fd0a6214e420e82d309da06ac4d880990149013e437802d11f222fc0b68331009e21fc08a8287095211d41fe88fb00a704ac0338490809f011c0a1856e808322fc019825d0e9201040708053023e23d4027879908820e0c03c88f7026a0944296801d00ba27b453e807280f31d2401988bf00820384029811f11ea013c220807910fe05ee0bd88fb132a1242027c25d04e616b44788113049a013c1c788f6809f008c089813d11c621fc021804f08ee11e425584d504720c1c19980ed11fa075c0ec81a711ad047e019825d04da09c447887990882008c08f88fb132a1eac02e8073090624dc07788f7050602aa08fc03304e21e6413688f1049e23dc153807986aa04f43f7815c80a703840208749117e00cc12e811f11ea09543cc801d00f2120c23d826111ee04d4128805284c3010445f8261076d0a0e09e894284c303840198041117e1d2408f826107c226541454261917e23ec11f88fb11ea0dd43d582930506181a12ac749023e23d4019827311e20934347411f80660974136827111e21e640118079090624dc07788f7023e21fc0bd88fb05560eda08fc355027a0ce2070c0410e9222fc019825d11f203843cc801d02de01e424184870a1a11ec23a82ad113a095447a827907be0d2c1848261023e23dc193813514a1047e3cc816f003a00cc12e8079090e11d4241847b055a2274161887f0086047c02642c3870a0d4c09e87ef02b1098647c88bf11f60fdc0bd82f910fe23dc1aa8260855b05bc1bf839311ee0f7424e425584ba05bc12a88fb055623dc09a899506e21eaa155c3e706a60b0c145c7ab01560d4c19f8261827a0dba12ac3fd02f60be4197887f11ee23c41aa813d0679038647c8041117e038420789330e920a2c47a803304ba23ec13089350226095447b832704a2106c28784e7055a0aa648987aa851700cc137843904c323c419787490066097413088f7026a0a0654b80ef0c66106a130ca6304ab04f415340e191f222fc07088f507be1a641fb83fb0082095445f40e191f201043a488bf0066097413788f1065e038447b83dd026a2a5c23780ee81c322fc47c80e111f60956531813d048f21fc499812b82e62272070c26f11e20cbc12e83fd0a2a24dc0bd80ef10fe23dc09e8a6280831d2445f803304ba21bc01080e100821e64420807909060e2417588f7025623ec1f0835314f504ae0bb889d02fa)))) (q (q (ReplayFast.packedGroup 6 0xcbc0b4826509ad01be44e886f11f2059c00f85f300cb238c097813100dd00de0118003003e019401b8139081e1812032c89d003e019445f807110da0232038c065069a22fa037c8f714ba1d22032c037003e01941ab8a5511c61d24011800300e21bc44e9806e80e31d24011800307d223dc09b85f480cb019444e406f826e23da032c8fb105a060c10988ec806f23e444e8023000600dc437405d8092036453a405981b213f2021c35506dd00365018a61001a0c3201cc14114b6001600284de803f21fc00f88bf02f6007c03888be803f00b400f402f864e24cc040892f11f6097401c802f00b100fe0008080805b0624058401f803e009e45f887f02f601ca00fc8f90046000c013802d0f32007c0a2805c803f00b43cc887f003e23dc47c802700ca010c47187490046000c0898079113a1814037803f11ea00f415483eb04ad01e60bf804d0f55019601687990046000c47c805d80ba21ba016c01f0046000c47c8027005a0514017892f10de227401bc1670c0900b643f814d006e27bc016404588ce22fa00fc023000623e400f88bf008a1e640b78604808b007c43f804500c901ce09588be80cb23e445f8023000621bc0b68604803f008c00188f9004e051c437801f00c31e6402ec1710c09013647685251059012e22f84a7090a05c40108277005223d200fc01f00870f340cc402d805a1eaa00fc87f004e052c3a4804300961eac01e806102961d240a38023000623e408983f30c0a27bc4cc89130072007a025c87f005b01cc12b402980ba01d412e82b6803f00a4016804b049a0d84522801e807b02842ec4027804e21fc026803d11ee22fc09088f907ba17f201ec027007a21fa026c8bf11f200f447b8121009a019408a879902de17ca032c8bf024223e4437816d0be501361e6803d11ee22fc09080650e92010c47c8023000601143cc801d02de064c258847b0099011601b88bf02f20112032c74911f20c9c45f8023000621bc0b680538042128201ec03d11f222fc2f9816f02da1e64531886e807b22fc08e88e2806728bc2ea402780ca009c01e80530f3223e401185f3126a01bc2fe85f9071a00cc22b860080a70194013879911f201e4437403d91f2009c3cc806500f221bc2ff803d00a6238c3158349093100f61e6879910fe23e43a4801d007a23dc1938935152e122a01ec79907e6022447a803d11e209e42144089867e041203cc1710be5019608b887f02461d2402980eb11ed014e19f849880670b5c16d4027832e009c43f893311f623e40328081140601ec12e886f007200bc19888f10e92046402c88f707e623d41e882a8804f009c01b89ef006621fa013c6df07d20fac47c887f113a21bc47b88f502ce046c000802702fe23c451887aa80971f243e081670fc9010612d8a4a805b00b44774029805223ca016c86702ce225a014c89902ce21a2013c24b04bd008e014802d00460f940c480b10331008e0168029008223dc0118027009500ce0f687aa804f008c02083b911ed008e0138033005200b447c804111ee00040118749028a014c49a827880a705141f58196804700cc014802d11f2010447b80010f320c9c00e802310fe014c47a83db011d014e011887f005a014c3d5817f00ef216c44e4053805200b41f5803311f2010447b80010f32007412e89ad0792265444e8077090624dc07788f111da099c13580db08c20b82011c033005200b402088f7004e09740114027808223dc016802910de009c099811b03ed009e0198029005a23e402088f700021e64013817104ba117c2538485011201e2000c0010772012e3a48a5502490006499889d00021d2452a887f02fe014a000c00110de00dc12e802310fe24cc44e817f008b27bc3d5403f80860d4409382510a12142c28784ab09aa11f407680ef003e076447887e911ae072428e402380960d5c09c810f126a00fc4788a9701de008c5234001926622741bf825d02ce02643a48a5510fe046c52a887f06a224cc44e816706fe0c9c0bf87ab008a289c14688f507b60e5c289851509560e24286828701f60d7400080ad02150266193825d034a129c25484db08ea03bc1cb88f107b609bc47a4041805a00a41f4835301e2010401481e300590106014802d06a60fa402080f110dd01de02f816900ed01060198029005a010443f80730f3223e412e8171004e144422f407392662274167882d082623b2020c02d06a600a41f480330282043c1b7830f078e096c54e8a4a805b23ec020802d10fe06143d583750dbd013e1a7874904ba09c413988f511e22a5c1ea832908da03ba016c09911ee00a4020802d076a04e42d689350f3223c454b83c306520b9447a83f1032d00b602088fb006621bc027809911ee01cc43f80a50f560dd444e81650f3209c4139802d11ea23c426d83d50496143c1f640a580e60a6a016c32b04ba09c413988f511e200b4094407391f6026447b834f10de0cac0278041005200cc12e80a5113a05943cc827104e623d447883d5005a092c11c84db0a1e060c1af87ab00e604ca052c39500810266020802901321b7c0148041013221fc47d837501c1026647d894d0f56016e1ca8214809f21bc020803304ba013c47b832b00b6227404c887f023602943cc8089142a2922052c25d04e209cc05288f48133010404c8749005204fc21b85f28133) (q (ReplayFast.packedGroup 6 0x19cc02080b300461a5c17d86fc80470104059843100b6008c360405b8082034a02cc71d00061a92020c205008200cc02c805b082a1c0202dc05d086602cc011c57f004501660208033016601644e7870080b3018402c89b70ded01660598433004614c44ba816a80830104102405782aa041a020c04100b1012643b84ef0b3a13aa022c04505fa13bc2cf8876808301041738505129217ba013c027017101162c085a10b25010617380e70166247427c8969008a111a01cc2af077624fc02b827a805f024c02481e8805700ac01786c30c221ce401985530e7500be019802b0ce600ac336802b01660bb4218852905a21ca437e402b806600ac01780390e62000c3654039805600bc01c802f0056026c21a81df0d5d00ae01780330cfa016c017802b0d8e2584376402b80b600bc308855300821a1c211802a80b700bc019867d005e184402d86c703ba1cf202dc0e70c22054402d80dd0412228202fc42303a60b344bb405b92de0ebc0a8818f0aa615042a186650d5226a425680ae808b037400d402f80be01641738045060613dc4ba802e808b017c02c805b00c210c41738505008a1baa017c94f005d017e02c843103be016402d805f08620b9c2828061008a17ba030c2090855017e02c89490c850166019805880bb1b544b0869a80b7016c20a863080b700cc173805b0cee268c33a405b85ce01644b1854112d2256c543819f0c1d016621980450cf5014e16682cb114500ce019820480a30eb4027c2fd04a501363eb88c70576232a025c21d0436057a023c1f112f9010e436822c806700cc30880430a56178a021c60f0086182c4c086028087182c537842f008900ce02180330bb9010e0198043008e012c29585f08097125c22e40478b56066c021845d09ee054408440438ce200ce02185db008e010c29580330416280431e83bd012a17bc1c8865e808f011c02182f312be13e44b482d10ce9011e33780438866010c022c19f1255010e2eb80b308660bcc2618728808307fc364403f8d92000c39740398e5a000c363403786b21a82018c5e700061712016c6370006173a015c0c103a500a600185da804f071c0f2402385da1ca2010c02100020662010c02100020132010c7ab117e0e6c3d5833510fe011431e871680031d24000803100420fc40ca83ef11ea23dc12885f70062000401083ef11ee0ee43a440218062065c018800100420dd444e8087004e04e4437814111ee044c011802911f600b43cc81650c1a182c1ea83af0c2623b40fc820d0bc500a601080270062238c0a088f70e9200044c989eb006e23d44ee825100a218ac32740218f56009c000802100b623ea010c7ab0062009c0a088f7027221bc19581130e9200041c08357006e0f1c31e889d004200ac0208667022100860108001007e1e640b28a49094e121401440318062009c01c87ab045621b447d804300b223b2021c23f117d00e645f839b02ea01da018c0310086044c01c83cd117e009c3a48023000600041f183e111ea23dc4fd825104560dd402e84410326090c2584043917e1eac1cd80770f5605d445f4039804e010c45f80010072011c47d403980720892021c8bf0f560e6c45f87ab004e00041c0835702ea0f1402188ec806323ec01888bf0002011e1ba823e806323ec01887aa80872274105827e807f09c4040402d8002013c0404027805a009a015c8f50e920004015808106861e6421488f080730e041ab83c5041627aa01bc38112a100ce33c86310bde10cc29b402f8e56000c362401f8b1e031a000c00110b600bc00f800105aa22fc47d8033045608940be80590f5500ce017801f006604f447b88f900020b541fa88bf07ba02840114033803e000426c801f005e000447d80330f5624fc18a894a80670b54018c17d117d00be000885b005e000445f88fb02fa0aa2017c86f0002007c018803306ae00bc0ca863d12a900ce00f814111ee044c00088f911f60f3c0178037008500be00f814111ee23e400081130046000c01780608063000443788f9006600c447b85f3006f00bc0064031803e23e401c85f3001b05c43cc400191f2007c00683cd003a000445f83dd11ee04f40184001803a00341e6889d11f2007c09c803711f60d5c52a87490062043c47b8001077217ca01bc139079a0f3c01888f6803b00341e6889d0046000c47c801f10de059c00e88bf07be0f741e9860511ea23dc47d8225008a1eac4a0820b07910076437800d079a23e400f801d0226050409f88f70e920f3c1ed88fb11ea00fc3cc804b0f560a341c5401d913a23e44378167003a17ca019c86f00ca007a00ec01d03c623ea00ec89d11f2003400f83cf00ce23da006c89d0046000c47c801f006e00340898033027204ec45f840f0e9208ac11280450f56036402e879900be00740bb819311f612bc240807504c626b447a4033801a00dc47c889d0046007c4378167008622fc01986fb05d205dc47d8053029e011c11285270ac6082c36985050dfd014e0118003113a044c47c81670662014c45f4033803e23e444e8037001a21bc0b38043117e0cc4037822b044a00cc046406f8226008c00180538286014c3a44043832a1832006c00d113a007c0ce88be801b01bc44e88f9001a007a000c1690f32000403e4031867e010a006c37f126a2324018800d11e223dc3a48799151e) (ReplayFast.packedGroup 6 0x8c01c89351472040c0808735124a07ec1888009016606a400b804d00ce015428081b702c20eca01cc1c50072013c03a4039838a00e203ec5fb0032171a03dc035133227bc54c4079944611640d1400b801608d203bc00b077d01c60058990801f1134007406d820e01d2029c05300da06e4151406d904606fc3fb402780da2074013406d8f621ecc0d687ac80a7014c3db4039875a01d2017c21b00ea00340fa81fd10dd0036437800d11f1005e01783b3002e0aec249402f82c605a41d8401b8072008c11d806100ea006c0174067915e1e4c0b08890805f0184017883a80c30714020405587521f3201cc0390093018403a4039809200e401180830802114c1604049805e003a01cc02f00ea00e4040808f03b500e601c8041089e11240424039865a008c2cd81548067102c019848d01fe1e540da876a805f0e940e28075039a113401c8445074a071401c844d00ea28640e68023005d00e601180df0e2a2832017c09d0581005e443877c802b20543fe81650ec5004607a80f9041e07aa007c07500920884036400b8072002c017800f000602cc2cb84090b29002e007800b002e005400885770aea102402a4039805e003c1908313083200e447e402f811215c40448075005e019c038838d0ae501c618e8313001e019c1d083210626003c20c89150b12008c47c4067805e022403a83210626003c20c80a700160c7400b8015002201e44fb82a500fe0e9c07b807d032a041403b807100cd01e602f8579136e15a2038c0230b1100be0448577001f01c4007800b063a005403d808d005d01c62a280190ab5003e03c871113ba003c0058017002a004402a85690ace0d8c2b8400f863a0c4c03c80750122269c4ef8093001e0e8c51e807d0b72063c03840938e2202d2046c159014e08cc0464049809201d2048c2f5019d02361488091011a0a5a047c221020d02361f183eb00f901de00a884d07e201da03ec07500160c4c03e81db004603ca044c00f0ab501de18e801502b201da03ec43f00e901e62a680030a8901de3b680758b92000c302800f0c1501ce10480e280df1c8c00186b48097086c22d804a80a7014c3d9405f801e01bc4ee85df00e6017c2ed4073801e1722038c21f103101be00785dd0166003c4e785da80db1ff441d81710ec5019e43c891502e21e9202ec5db003219ba017c0910561009e3fa81af0fed003e059806d004e003c01789dd017e028c4fa8614801f009c03680b300ba003c537806680bb2584051805d0e31009e013806d8046000600080b71059019e48e84f7012e263c05189b313ae1c1a029c1bb0f5900be4b080a30c4d009e05980190146179200cc06d005e009c00c8053016500be0368067004e00bc00c82e9000601bc31c845d09f2123c178860480df18a401189731346191a036c067004e0064174800313b625dc3234067804e006400180b3139e1912029c0030c2e070c314402f85d2009c001801913fe0c0427c8365005e185c15f80b2805f00bc04f82e9000600644ff8494805f00640018641004e00640178053080a0ba4001802d05fe18a2029c0b3000600640118053127a18140cc806c805f019c4ed802e80db063c3e9406785d2000c00c89ff060213e44b486410032000c3028003150e1912017c019004e000c4ff82e900cd009e00c80030c85006629580e7104a00bc00c82e9004e25dc03681ef0c6901b6174806c804f006401780270c4501764e7871a805f008c073882c804f19ec25f86308033039c4bf82df14de006405180b28033039c1048019004e164200cc2e90032189c4bb862280330ba40178018804f039c013402f81ce082402e80a900dd0066073897f05ba08244ac80e314461584017801906320c742b2855d078a0a3c14c840280df02e40f4813f032d01b6313853d0c29019e201864680cb06840f240638c56238a00fc063003d018601180d480bb008c111405b804608c2029c02303a901060118206807f008c10040398046080a019c1890361009e1138023804e008c2eb400785ea01ac17e80068047008c0ff8003004e18fa003c9df02aa299413e830f000e0912013c027007200fc001804100660c0c2838503099e2a940c6868c806700cc011802700060b8c359856d04e90106001869b0d7a0b8c0f0403f8072008c019843b004e000c4ed84630a360eac0f382750d660c0c27b84e1007e1a4433f853b0d2500fe01180330072079c13a86b303c2009a01cc027000600e40a9869d000610d44a789770a820b3417189a911461a5201cc0270006085c266898d123a1afc25a86bc8067009c00180390d760b8c01985068073009c4b580270006131c26684bd131a247434a8053060500ce001818d03221a62013c023004e07fc2e64027804e008c0ff86050166247427c848f05e2152c31c803304ea191a019c02303fe00ae30280b300562472013c0bf00460ba40ff86050166247427c848f0196032401e806d013e0664022818f03a224f41244023804619c40138023006619f2013c0270006008c2ee4027804e008c308804112c2017c377402b89ee12f421a8aaa804f009c0118611008202fc389842708461c7a013c023004e1abc4e1803e804f008c01580e7041225fc308802701ba07a416c895901c602ec16e8325005e00e40a881d30ef6108c32b404180be1b22011c0410066))) (q (q (ReplayFast.packedGroup 5 0xdc01c827f0039001600c8007041e01740e0800d00160012006c20f08ca0b7c0728043019900161078011019a04340028465027201c401f800c800b278c00a81cb0009005600a80748017019400540198042006405b85208033004c01480210066000c3178035008a06441b9814b0045005e39982948027000400b400780ba10ec4e38019005a001c001801306b200d405980470cd9004e0248044800f0064024802d00260d6400d8075000e0544453401b805a013400d890b046e02ca024c43b00960daa00cc05d009e01340168051009202cc00c89db009e08dc00d80470d450146000802d009e013402882b900910146000804f00de000c02886b8805b00040164051846e012201fc341000900ce0f8803e80270004009401b80021aac00c806e802b00cc0118015003500160028062804b0014012404f800a25ca026c005068d012e002833a809300144784045800a23da020c0050f5500560b68014807f00144714001800a000201dc00511d900e600288fa806f001444e4021800a0082019c0050a9d008e00288be803b001443f401b800a21ba006c00d14ca001400e400d800a003403a4015800a23e2004c82d000b0014030803e800b001400d80090046010403a8473002a113453b8825107a06f43dc401b807e01842c78023146e01d40028009004611cc5148a3e802719b400c86ac800b01d4009806b007e05541c3806900360654002401b8036016c170401385fa010401189df13160e1c11d841f00120cb40118013006500d601b862e800b0014020402f800621aa015c63f0c8e00ac2e640278c8a105431f401f8c2e01d4004815111da227411d8a65005e0112007c259053a022c00780d715060b1c14440178c7e00642e640138a3e114a007c09709ee2782004c0230012012430b40098006008c2e540058046071400280130012003a009c0751472240c0fd8410801f071403a822900a2012c040801f08a209a401c40058026005c0028075039a003c2224013802e071403a81cd0046004c1ff802712ae014a013c01307fe0c6c18b8017000a086c0e2805f03d2055c036836d106e19ba009c017000a071403a81cd004606a404e801300a6113402b40058046240c0e28075039a163c002803500a61004013403988960b82002c197073e163c00284c1043607140c380748013071400480230076086c03d890300ea00e40e6403b8012008c0e2803b00ea07342c7890300ea068c03d81b3031601f201dc1c50046030c039403980f2009a004c1c50012086c0628009038a008c10d807900ea005c0e68039089a111201cc1c500ea041c00bc1c5004600ea004c075039a) (ReplayFast.packedGroup 3 0x12c41b400d801e0044004800508ba13dc04b8021017a246c009400b801e00440028021001202f41748001009e146c00680250015003e00280190042000c2eb801d005e013c21d84630ba20ef400785d2803b000c2eb801d005a13fc4e0402593c213dc27c84e1053a022c29d82f701a20a12000c001004d008e000802a80430004018401d800200f200dc0010431006600080e8802b00042a54013800218a2008c0010c7d003600086388017000431d400980021732003c0290002190a002c005000e0024009802900020624005803300b1002e001843d0bb90026005803b00820364004400b800a008c012817d02f2)) (q (ReplayFast.packedGroup 1 0xc2eb80b305c6177c4bb80068003003c0048011002a00140108019000e002c22e84f7012e003400080b309d2007c15e89f3010e006c00b8077082e) (ReplayFast.packedGroup 0 0x10046)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14935 : (runProg 6 (evenMask 217) (s14935,get4 s14935 0) p14935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h29 h30 h31 h64 h72 h76 h78 h86 h87 h92 h93 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u111 := (R u108 (R u107 Z2227 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s14935 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7316 u16 16),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z1566 u78 78) u86 86) u93 93),(R u113 Z2937 113),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z7554,(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,Z1996,Z3373,(R Z5060 u78 78)⟩,⟨⟨(R Z930 u86 86),(R Z7813 u31 31),(R Z930 u86 86),(R Z930 u86 86)⟩,(R (R Z2457 u16 16) u44 44),Z3763,(R (R Z5507 u86 86) u124 124)⟩,⟨(R u23 Z1161 23),(R u113 Z2708 113),(R Z4232 u106 106),Z6969⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7358 u16 16) u92 92),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1665,(R (R Z2998 u106 106) u124 124),(R (R Z4834 u8 8) u72 72)⟩,⟨⟨Z476,(R (R (R Z7611 u31 31) u64 64) u128 128),Z476,Z476⟩,Z2054,Z3489,(R (R Z5129 u78 78) u100 100)⟩,⟨Z996,(R u113 Z2518 113),Z3848,(R (R Z5756 u100 100) u112 112)⟩,⟨Z1284,(R Z2782 u86 86),(R Z4608 u100 100),Z7032⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z7414 u30 30),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1779 u100 100) u106 106),(R u109 Z3145 109),(R (R Z4864 u8 8) u72 72)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z7663 u31 31),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u43 Z2216 43),Z3595,(R (R (R Z5184 u78 78) u112 112) u124 124)⟩,⟨Z1022,(R u113 Z2553 113),Z3882,(R (R (R Z6599 u30 30) u64 64) u128 128)⟩,⟨(R Z1328 u30 30),Z2830,Z4716,(R Z7193 u30 30)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7449 u92 92),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1956,Z3252,(R (R Z4887 u8 8) u72 72)⟩,⟨⟨(R Z774 u111 111),(R (R Z7739 u30 30) u92 92),(R Z774 u111 111),(R Z774 u111 111)⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3680,(R Z5255 u124 124)⟩,⟨Z1098,Z2652,(R (R Z4043 u8 8) u72 72),(R Z6928 u16 16)⟩,⟨(R Z1382 u31 31),Z2867,(R (R Z4768 u8 8) u72 72),(R Z7255 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7323 u16 16) u30 30),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1604,Z2958,(R (R (R (R Z4807 u8 8) u72 72) u86 86) u106 106)⟩,⟨⟨(R u23 Z314 23),Z7574,(R u23 Z314 23),(R u23 Z314 23)⟩,Z2018,Z3417,(R Z5080 u78 78)⟩,⟨⟨(R u23 Z954 23),(R (R Z7822 u64 64) u128 128),(R u23 Z954 23),(R u23 Z954 23)⟩,(R u49 Z2495 49),Z3793,Z5597⟩,⟨Z1201,(R u113 Z2726 113),(R Z4448 u106 106),Z6975⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7366 u16 16) u30 30),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1676 u92 92) u128 128),Z3067,(R (R Z4839 u8 8) u72 72)⟩,⟨⟨(R u76 Z499 76),Z7628,(R u76 Z499 76),(R u76 Z499 76)⟩,Z2063,Z3496,(R Z5136 u78 78)⟩,⟨Z1000,(R u49 Z2525 49),Z3861,(R Z5777 u106 106)⟩,⟨(R Z1305 u93 93),(R Z2786 u86 86),Z4636,(R Z7099 u31 31)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7423,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u43 Z1789 43),Z3191,(R (R (R Z4868 u8 8) u72 72) u100 100)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z7672 u64 64) u128 128),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u43 Z2224 43),Z3615,(R (R Z5190 u78 78) u124 124)⟩,⟨Z1031,(R u113 Z2557 113),(R (R Z4004 u8 8) u72 72),(R (R (R Z6855 u30 30) u64 64) u128 128)⟩,⟨Z1341,(R Z2837 u87 87),(R (R (R (R Z4753 u8 8) u72 72) u78 78) u86 86),(R Z7218 u30 30)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7455 u30 30),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1979,(R (R Z3263 u111 111) u123 123),(R (R (R Z4892 u8 8) u72 72) u106 106)⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u112 112),(R Z7748 u92 92),(R (R (R Z827 u72 72) u78 78) u112 112),(R (R (R Z827 u72 72) u78 78) u112 112)⟩,(R u45 Z2333 45),Z3708,(R (R Z5304 u112 112) u124 124)⟩,⟨Z1105,Z2667,(R Z4144 u78 78),Z6935⟩,⟨(R (R (R Z1411 u75 75) u92 92) u123 123),Z2873,(R (R (R Z4778 u8 8) u72 72) u106 106),(R (R (R Z7264 u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7328 u16 16),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1625,Z2965,(R (R (R Z4811 u8 8) u72 72) u86 86)⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z7584,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,(R (R Z2044 u99 99) u111 111),Z3454,(R (R Z5094 u78 78) u86 86)⟩,⟨⟨(R Z988 u87 87),(R (R Z7841 u64 64) u128 128),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u113 Z2508 113),Z3800,Z5615⟩,⟨(R u23 Z1210 23),Z2754,Z4464,(R Z6984 u31 31)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z7376 u16 16) u31 31) u64 64) u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u113 (R u65 Z1714 65) 113),(R u45 Z3108 45),(R (R (R Z4846 u8 8) u72 72) u124 124)⟩,⟨⟨(R u43 Z530 43),Z7641,(R u43 Z530 43),(R u43 Z530 43)⟩,(R (R Z2096 u100 100) u112 112),Z3547,(R (R Z5157 u78 78) u100 100)⟩,⟨Z1004,(R u49 Z2529 49),Z3873,Z5788⟩,⟨Z1311,(R u23 Z2797 23),(R Z4680 u106 106),(R Z7177 u16 16)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z7430,(R Z165 u12 12),(R Z165 u12 12)⟩,Z1856,Z3204,(R (R (R Z4874 u8 8) u72 72) u100 100)⟩,⟨⟨(R Z746 u16 16),(R Z7693 u92 92),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u45 Z2311 45),Z3620,(R (R Z5216 u86 86) u106 106)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R u49 Z2579 49),(R (R Z4020 u8 8) u72 72),Z6913⟩,⟨Z1351,Z2843,(R (R (R Z4760 u8 8) u72 72) u78 78),(R Z7228 u92 92)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z7464 u31 31),(R Z268 u8 8),(R Z268 u8 8)⟩,Z1985,Z3325,(R (R (R Z4896 u8 8) u72 72) u112 112)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u45 Z2338 45),Z3733,Z5378⟩,⟨Z1114,(R (R Z2678 u100 100) u124 124),(R (R Z4172 u78 78) u112 112),Z6942⟩,⟨Z1420,Z2882,(R (R Z4782 u8 8) u72 72),(R Z7294 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R Z2993 u106 106) u124 124),(R (R (R Z4829 u8 8) u72 72) u100 100)⟩,⟨⟨(R u1 Z411 1),(R Z7599 u30 30),(R u1 Z411 1),(R u1 Z411 1)⟩,Z2049,Z3462,(R (R Z5098 u78 78) u86 86)⟩,⟨Z992,(R u113 Z2513 113),Z3817,(R Z5651 u124 124)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),Z2760,(R Z4589 u100 100),(R (R (R Z7008 u30 30) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7393 u16 16),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1754,(R u45 (R u29 Z3125 29) 45),(R (R Z4860 u8 8) u72 72)⟩,⟨⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R Z7653 u30 30),(R (R u76 (R Z612 u75 75) 76) u92 92),(R (R u76 (R Z612 u75 75) 76) u92 92)⟩,(R u45 (R u43 Z2103 43) 45),Z3570,(R (R (R Z5178 u78 78) u106 106) u112 112)⟩,⟨Z1016,(R u113 Z2549 113),Z3878,(R Z5864 u112 112)⟩,⟨Z1321,Z2818,(R Z4696 u112 112),(R (R (R Z7187 u16 16) u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z7440,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,(R u45 Z1892 45),(R Z3210 u128 128),(R (R Z4881 u8 8) u72 72)⟩,⟨⟨Z758,(R Z7708 u31 31),Z758,Z758⟩,(R u109 Z2317 109),Z3637,Z5235⟩,⟨(R (R Z1091 u86 86) u87 87),Z2645,(R (R (R Z4031 u8 8) u72 72) u112 112),(R Z6920 u16 16)⟩,⟨Z1362,Z2850,(R (R (R Z4764 u8 8) u72 72) u78 78),(R (R Z7237 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z273 u8 8),(R (R Z7488 u64 64) u128 128),(R Z273 u8 8),(R Z273 u8 8)⟩,Z1992,Z3352,(R (R (R Z4901 u8 8) u72 72) u124 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u45 (R u43 Z2393 43) 45),Z3759,(R (R Z5498 u86 86) u106 106)⟩,⟨(R u23 Z1154 23),(R u49 Z2682 49),(R Z4188 u78 78),(R Z6962 u30 30)⟩,⟨(R (R (R u29 Z1488 29) u30 30) u31 31),(R Z2891 u128 128),(R (R Z4791 u8 8) u72 72),(R Z7303 u16 16)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7320 u16 16),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R Z1568 u78 78) u93 93),(R (R Z2942 u105 105) u123 123),(R (R (R Z4801 u8 8) u72 72) u86 86)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z7569 u30 30),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,Z2006,Z3375,(R (R Z5068 u78 78) u112 112)⟩,⟨⟨(R Z931 u86 86),(R (R (R Z7814 u31 31) u64 64) u128 128),(R Z931 u86 86),(R Z931 u86 86)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3764,(R Z5592 u106 106)⟩,⟨(R u23 Z1164 23),(R u113 Z2714 113),(R Z4353 u86 86),(R (R Z6970 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7360 u16 16) u92 92),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1672 u92 92),(R u43 Z3005 43),(R (R (R Z4835 u8 8) u72 72) u124 124)⟩,⟨⟨Z478,Z7614,Z478,Z478⟩,Z2055,Z3491,(R Z5130 u78 78)⟩,⟨Z997,(R u113 Z2521 113),Z3854,(R Z5763 u112 112)⟩,⟨(R Z1301 u93 93),(R Z2783 u86 86),(R (R Z4612 u100 100) u124 124),(R (R Z7033 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7415 u31 31),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1780 u100 100),Z3158,(R (R (R Z4865 u8 8) u72 72) u124 124)⟩,⟨⟨(R u109 Z657 109),(R Z7665 u31 31),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u43 Z2217 43),Z3596,(R (R Z5185 u78 78) u112 112)⟩,⟨Z1025,(R u113 Z2554 113),Z3884,(R Z6715 u16 16)⟩,⟨(R Z1330 u30 30),Z2834,(R Z4724 u124 124),Z7200⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7451 u92 92),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1959,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R (R Z4889 u8 8) u72 72) u106 106) u112 112)⟩,⟨⟨(R (R Z775 u75 75) u111 111),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,(R u45 Z2330 45),Z3684,(R (R Z5298 u106 106) u112 112)⟩,⟨Z1099,Z2653,(R (R Z4044 u8 8) u72 72),(R (R (R Z6931 u16 16) u64 64) u128 128)⟩,⟨(R Z1383 u31 31),Z2869,(R (R (R Z4769 u8 8) u72 72) u86 86),(R (R (R Z7256 u64 64) u92 92) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7324 u16 16) u31 31),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1605,Z2959,(R (R (R (R Z4808 u8 8) u72 72) u86 86) u112 112)⟩,⟨⟨(R u23 Z320 23),Z7576,(R u23 Z320 23),(R u23 Z320 23)⟩,Z2020,Z3418,(R (R Z5089 u78 78) u86 86)⟩,⟨⟨Z960,(R (R Z7826 u64 64) u128 128),Z960,Z960⟩,(R u49 Z2505 49),Z3794,(R Z5611 u106 106)⟩,⟨(R u23 Z1202 23),Z2734,Z4453,Z6978⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7368 u16 16) u30 30),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1677 u92 92) u128 128),(R (R Z3073 u44 44) u64 64),(R (R (R Z4843 u8 8) u72 72) u106 106)⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z7633 u92 92),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,Z2066,Z3498,(R Z5149 u78 78)⟩,⟨Z1001,(R u49 Z2526 49),Z3863,(R Z5783 u124 124)⟩,⟨Z1307,Z2787,Z4648,(R (R (R Z7144 u30 30) u64 64) u128 128)⟩⟩,⟨⟨⟨Z141,(R Z7424 u92 92),Z141,Z141⟩,Z1849,Z3193,(R (R (R (R Z4871 u8 8) u72 72) u100 100) u112 112)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z7683,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u45 Z2300 45),Z3616,(R Z5192 u78 78)⟩,⟨Z1034,(R u113 Z2558 113),(R (R Z4010 u8 8) u72 72),Z6904⟩,⟨Z1342,(R Z2838 u87 87),(R (R (R Z4755 u8 8) u72 72) u78 78),(R Z7219 u31 31)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7457 u30 30),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1980,Z3317,(R (R (R Z4893 u8 8) u72 72) u106 106)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z7768 u64 64) u92 92) u128 128),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u45 Z2334 45),Z3710,(R Z5307 u124 124)⟩,⟨Z1107,(R (R Z2675 u100 100) u124 124),(R (R Z4156 u78 78) u100 100),(R Z6936 u92 92)⟩,⟨(R (R Z1412 u75 75) u123 123),Z2876,(R (R (R Z4779 u8 8) u72 72) u112 112),(R Z7268 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7330 u16 16),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1646 u16 16) u30 30) u31 31),Z2971,(R (R (R Z4812 u8 8) u72 72) u86 86)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z7587 u64 64) u128 128),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,(R Z2046 u111 111),Z3456,(R (R Z5095 u78 78) u86 86)⟩,⟨⟨Z989,(R (R Z7848 u64 64) u128 128),Z989,Z989⟩,(R u113 Z2509 113),Z3810,(R Z5639 u106 106)⟩,⟨(R Z1227 u8 8),Z2755,(R Z4480 u100 100),Z6988⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7379 u16 16),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u113 (R u65 Z1723 65) 113),(R u45 (R u29 Z3115 29) 45),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨(R u43 Z531 43),(R (R Z7644 u31 31) u92 92),(R u43 Z531 43),(R u43 Z531 43)⟩,(R (R (R Z2097 u72 72) u100 100) u112 112),Z3559,(R (R Z5166 u78 78) u106 106)⟩,⟨Z1005,(R u49 Z2530 49),Z3874,(R (R Z5857 u106 106) u124 124)⟩,⟨Z1315,(R u23 Z2807 23),(R (R Z4684 u106 106) u124 124),(R (R Z7178 u16 16) u92 92)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z7432,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,(R Z1858 u44 44),(R Z3205 u128 128),(R (R (R Z4878 u8 8) u72 72) u112 112)⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z7695 u92 92),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,(R u45 Z2312 45),Z3632,(R Z5218 u86 86)⟩,⟨(R u29 (R u23 Z1056 23) 29),(R u113 Z2602 113),(R (R Z4024 u8 8) u72 72),(R Z6917 u16 16)⟩,⟨Z1353,Z2844,(R (R (R Z4761 u8 8) u72 72) u78 78),(R Z7229 u30 30)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R (R Z7467 u31 31) u64 64) u128 128),(R Z269 u8 8),(R Z269 u8 8)⟩,Z1988,Z3326,(R (R (R Z4897 u8 8) u72 72) u112 112)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7783 u30 30),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u45 Z2339 45),Z3735,(R (R Z5438 u86 86) u112 112)⟩,⟨(R u23 Z1149 23),(R (R Z2679 u100 100) u124 124),(R Z4176 u78 78),Z6944⟩,⟨Z1426,Z2885,(R (R (R Z4784 u8 8) u72 72) u86 86),(R Z7295 u16 16)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7349 u16 16),Z35,Z35⟩,Z1653,(R Z2994 u124 124),(R (R Z4830 u8 8) u72 72)⟩,⟨⟨(R u1 Z414 1),(R Z7601 u30 30),(R u1 Z414 1),(R u1 Z414 1)⟩,Z2050,Z3464,(R (R (R Z5099 u78 78) u86 86) u124 124)⟩,⟨Z993,(R u113 Z2515 113),Z3818,Z5652⟩,⟨Z1254,Z2762,(R Z4592 u100 100),(R Z7012 u31 31)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1755,(R u109 Z3134 109),(R (R Z4861 u8 8) u72 72)⟩,⟨⟨Z618,(R Z7656 u30 30),Z618,Z618⟩,Z2175,Z3572,(R (R Z5179 u78 78) u106 106)⟩,⟨Z1018,(R u113 Z2550 113),Z3879,(R Z5868 u112 112)⟩,⟨Z1322,Z2819,(R (R Z4700 u112 112) u124 124),Z7190⟩⟩,⟨⟨⟨Z194,Z7442,Z194,Z194⟩,(R u109 Z1918 109),(R (R Z3234 u31 31) u64 64),(R (R (R Z4883 u8 8) u72 72) u106 106)⟩,⟨⟨Z764,(R (R (R Z7711 u31 31) u64 64) u128 128),Z764,Z764⟩,(R u109 Z2325 109),Z3639,(R Z5241 u106 106)⟩,⟨(R (R Z1093 u86 86) u93 93),Z2649,(R (R (R Z4032 u8 8) u72 72) u112 112),(R (R Z6923 u16 16) u30 30)⟩,⟨Z1364,Z2852,(R (R (R (R Z4765 u8 8) u72 72) u78 78) u124 124),(R Z7238 u92 92)⟩⟩,⟨⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R Z7500 u64 64) u128 128),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,Z1993,Z3353,(R (R (R Z4902 u8 8) u72 72) u124 124)⟩,⟨⟨Z905,(R (R (R Z7795 u30 30) u64 64) u128 128),Z905,Z905⟩,(R u45 (R u43 Z2394 43) 45),Z3760,(R (R Z5499 u86 86) u112 112)⟩,⟨(R u23 Z1155 23),(R u49 Z2686 49),(R Z4194 u86 86),(R Z6963 u31 31)⟩,⟨(R (R (R u29 Z1489 29) u30 30) u31 31),(R Z2892 u128 128),(R (R (R Z4794 u8 8) u72 72) u112 112),(R Z7305 u16 16)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7321 u16 16),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1569 u78 78) u86 86) u93 93),Z2946,(R (R (R Z4803 u8 8) u72 72) u86 86)⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R Z7570 u31 31),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,Z2008,Z3378,(R (R Z5070 u78 78) u124 124)⟩,⟨⟨(R Z932 u86 86),(R (R (R Z7817 u31 31) u64 64) u128 128),(R Z932 u86 86),(R Z932 u86 86)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3765,(R Z5595 u124 124)⟩,⟨(R u23 Z1167 23),(R u113 Z2720 113),(R Z4355 u86 86),(R Z6973 u30 30)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1673 u92 92) u128 128),(R u43 Z3009 43),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨(R Z480 u12 12),Z7620,(R Z480 u12 12),(R Z480 u12 12)⟩,Z2057,Z3493,(R (R Z5133 u78 78) u112 112)⟩,⟨Z998,Z2522,Z3859,(R (R Z5774 u106 106) u112 112)⟩,⟨(R Z1302 u93 93),(R Z2784 u86 86),(R Z4616 u100 100),(R (R Z7036 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7419,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1781 u100 100) u106 106),(R (R Z3181 u30 30) u64 64),(R (R Z4866 u8 8) u72 72)⟩,⟨⟨(R u109 Z659 109),(R (R (R Z7666 u31 31) u64 64) u128 128),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u43 Z2219 43),Z3613,(R (R Z5187 u78 78) u124 124)⟩,⟨Z1027,(R u113 Z2555 113),(R (R (R Z3980 u8 8) u72 72) u78 78),(R Z6766 u16 16)⟩,⟨Z1338,(R Z2835 u87 87),(R (R (R Z4751 u8 8) u72 72) u78 78),(R (R Z7201 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1962,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z4890 u8 8) u72 72) u106 106)⟩,⟨⟨(R (R Z776 u75 75) u111 111),(R (R Z7744 u31 31) u92 92),(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,(R u45 Z2331 45),Z3691,(R (R Z5300 u106 106) u124 124)⟩,⟨Z1101,Z2654,(R (R Z4048 u8 8) u72 72),Z6933⟩,⟨(R (R (R Z1409 u75 75) u92 92) u123 123),Z2870,(R (R Z4771 u8 8) u72 72),(R Z7261 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7325 u16 16),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1608,Z2961,(R (R (R Z4809 u8 8) u72 72) u86 86)⟩,⟨⟨Z341,(R (R Z7577 u64 64) u128 128),Z341,Z341⟩,Z2032,Z3451,(R (R Z5090 u78 78) u86 86)⟩,⟨⟨Z971,Z7834,Z971,Z971⟩,(R u113 Z2506 113),Z3795,(R Z5612 u112 112)⟩,⟨(R u23 Z1203 23),Z2749,Z4455,Z6980⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u49 (R u1 Z1688 1) 49),(R (R Z3075 u44 44) u64 64),(R (R (R Z4844 u8 8) u72 72) u112 112)⟩,⟨⟨(R u43 Z525 43),(R Z7635 u31 31),(R u43 Z525 43),(R u43 Z525 43)⟩,(R Z2072 u8 8),Z3540,(R Z5153 u78 78)⟩,⟨Z1002,(R u49 Z2527 49),Z3866,Z5784⟩,⟨Z1309,Z2795,(R Z4656 u112 112),(R Z7173 u16 16)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z7425 u30 30),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,Z1850,Z3202,(R (R (R Z4872 u8 8) u72 72) u100 100)⟩,⟨⟨(R Z696 u30 30),(R (R Z7684 u64 64) u128 128),(R Z696 u30 30),(R Z696 u30 30)⟩,(R u45 Z2301 45),Z3618,(R Z5209 u86 86)⟩,⟨(R Z1039 u92 92),Z2574,(R (R Z4012 u8 8) u72 72),Z6905⟩,⟨Z1343,Z2840,(R (R (R Z4758 u8 8) u72 72) u78 78),Z7223⟩⟩,⟨⟨⟨Z247,(R Z7459 u30 30),Z247,Z247⟩,Z1981,Z3323,(R (R (R Z4894 u8 8) u72 72) u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R Z7775 u30 30) u31 31) u64 64) u128 128),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u45 Z2335 45),Z3713,Z5308⟩,⟨Z1108,(R Z2676 u124 124),(R (R Z4166 u78 78) u106 106),(R Z6937 u30 30)⟩,⟨Z1414,Z2878,(R (R Z4780 u8 8) u72 72),(R (R (R Z7271 u31 31) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),Z2979,(R (R Z4826 u8 8) u72 72)⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R (R Z7596 u64 64) u92 92) u128 128),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,(R (R Z2047 u99 99) u111 111),Z3458,(R (R (R Z5096 u78 78) u86 86) u106 106)⟩,⟨⟨Z990,(R (R Z7851 u64 64) u128 128),Z990,Z990⟩,(R u113 Z2511 113),Z3813,(R Z5647 u124 124)⟩,⟨Z1245,Z2756,(R Z4580 u124 124),(R Z6999 u92 92)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7388 u16 16),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1731,(R u45 (R u29 Z3121 29) 45),(R (R Z4848 u8 8) u72 72)⟩,⟨⟨(R u43 Z532 43),(R Z7650 u92 92),(R u43 Z532 43),(R u43 Z532 43)⟩,(R (R (R Z2100 u72 72) u100 100) u112 112),Z3560,(R (R Z5167 u78 78) u112 112)⟩,⟨Z1008,(R u49 Z2531 49),Z3875,(R Z5858 u106 106)⟩,⟨Z1316,Z2808,(R Z4688 u106 106),(R Z7184 u16 16)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z7433 u64 64) u128 128),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,(R Z1859 u44 44),(R Z3206 u128 128),(R (R Z4879 u8 8) u72 72)⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R (R Z7696 u64 64) u92 92) u128 128),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,(R u109 Z2315 109),Z3633,(R (R Z5219 u86 86) u124 124)⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R u113 Z2605 113),(R (R (R Z4029 u8 8) u72 72) u112 112),(R Z6918 u16 16)⟩,⟨(R Z1359 u92 92),Z2846,(R (R (R (R Z4762 u8 8) u72 72) u78 78) u106 106),(R Z7230 u31 31)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z7484,(R Z270 u8 8),(R Z270 u8 8)⟩,Z1990,Z3328,(R (R (R Z4898 u8 8) u72 72) u124 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z2363 109),Z3756,(R Z5442 u86 86)⟩,⟨(R u23 Z1151 23),(R (R Z2680 u100 100) u124 124),(R (R Z4180 u78 78) u124 124),(R (R Z6945 u64 64) u128 128)⟩,⟨Z1431,(R Z2888 u128 128),(R (R Z4789 u8 8) u72 72),(R Z7296 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1654,(R (R Z2995 u106 106) u124 124),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u65 Z440 65),(R u65 Z440 65)⟩,Z2051,Z3465,(R (R Z5101 u78 78) u86 86)⟩,⟨Z994,(R u113 Z2516 113),Z3823,(R Z5667 u112 112)⟩,⟨(R u29 Z1255 29),Z2771,(R (R Z4600 u100 100) u106 106),(R Z7014 u31 31)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1756,(R u109 Z3137 109),(R (R (R Z4862 u8 8) u72 72) u106 106)⟩,⟨⟨(R u45 Z622 45),(R Z7658 u30 30),(R u45 Z622 45),(R u45 Z622 45)⟩,(R Z2176 u44 44),Z3589,(R (R (R Z5180 u78 78) u106 106) u124 124)⟩,⟨Z1019,(R u113 Z2551 113),Z3880,(R Z5869 u124 124)⟩,⟨Z1323,Z2821,(R Z4704 u112 112),Z7191⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7443 u64 64) u128 128),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1943,(R (R Z3235 u31 31) u64 64),(R (R (R Z4884 u8 8) u72 72) u112 112)⟩,⟨⟨(R (R Z772 u75 75) u111 111),Z7728,(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,(R u109 Z2326 109),Z3641,(R Z5244 u124 124)⟩,⟨(R (R Z1094 u87 87) u93 93),Z2650,(R (R (R Z4040 u8 8) u72 72) u124 124),(R Z6925 u16 16)⟩,⟨Z1369,Z2853,(R (R (R Z4766 u8 8) u72 72) u78 78),Z7246⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),(R Z7536 u30 30),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,Z1994,Z3357,(R (R Z4903 u8 8) u72 72)⟩,⟨⟨Z906,(R (R (R Z7796 u30 30) u64 64) u128 128),Z906,Z906⟩,(R u45 (R u43 Z2395 43) 45),Z3761,(R (R (R Z5500 u86 86) u112 112) u124 124)⟩,⟨(R u23 Z1158 23),(R u49 Z2687 49),(R Z4196 u86 86),Z6964⟩,⟨(R (R (R u29 Z1490 29) u30 30) u31 31),(R u49 Z2902 49),(R (R Z4795 u8 8) u72 72),(R (R (R Z7306 u16 16) u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7322 u16 16) u92 92),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R (R Z1570 u78 78) u86 86) u93 93),Z2947,(R (R (R Z4806 u8 8) u72 72) u86 86)⟩,⟨⟨Z300,Z7571,Z300,Z300⟩,Z2017,Z3380,(R Z5071 u78 78)⟩,⟨⟨(R Z934 u86 86),Z7818,(R Z934 u86 86),(R Z934 u86 86)⟩,(R u49 Z2490 49),Z3773,Z5596⟩,⟨(R (R u23 Z1170 23) u31 31),(R u113 Z2725 113),(R (R Z4360 u86 86) u124 124),(R Z6974 u31 31)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7365 u16 16) u30 30),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1674 u92 92) u128 128),(R u43 Z3018 43),(R (R Z4837 u8 8) u72 72)⟩,⟨⟨(R Z483 u12 12),(R (R Z7626 u64 64) u128 128),(R Z483 u12 12),(R Z483 u12 12)⟩,Z2060,Z3495,(R (R Z5135 u78 78) u124 124)⟩,⟨Z999,(R u49 Z2523 49),Z3860,(R (R Z5776 u106 106) u124 124)⟩,⟨Z1304,(R Z2785 u86 86),(R Z4620 u100 100),(R Z7055 u16 16)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7422 u64 64) u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1782 u106 106),(R (R Z3182 u30 30) u64 64),(R (R Z4867 u8 8) u72 72)⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z7669,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,(R u43 Z2223 43),Z3614,(R Z5188 u78 78)⟩,⟨Z1028,(R u113 Z2556 113),(R (R Z3984 u8 8) u72 72),(R Z6775 u16 16)⟩,⟨Z1339,(R Z2836 u87 87),(R (R (R Z4752 u8 8) u72 72) u78 78),Z7215⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7454 u30 30),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1970,(R (R (R Z3262 u111 111) u123 123) u128 128),(R (R (R (R Z4891 u8 8) u72 72) u106 106) u124 124)⟩,⟨⟨(R u76 Z809 76),(R (R (R (R Z7747 u31 31) u64 64) u92 92) u128 128),(R u76 Z809 76),(R u76 Z809 76)⟩,(R u45 Z2332 45),Z3694,(R Z5301 u106 106)⟩,⟨Z1102,Z2661,(R Z4124 u78 78),Z6934⟩,⟨(R (R (R Z1410 u75 75) u92 92) u123 123),Z2872,(R (R Z4774 u8 8) u72 72),(R Z7263 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7327 u16 16),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1617,Z2962,(R (R (R (R Z4810 u8 8) u72 72) u86 86) u124 124)⟩,⟨⟨Z344,(R Z7580 u31 31),Z344,Z344⟩,(R (R Z2043 u99 99) u111 111),Z3452,(R (R (R Z5093 u78 78) u86 86) u100 100)⟩,⟨⟨(R Z985 u87 87),(R (R Z7836 u64 64) u128 128),(R Z985 u87 87),(R Z985 u87 87)⟩,(R u113 Z2507 113),Z3799,(R Z5614 u124 124)⟩,⟨(R u23 Z1205 23),Z2750,(R Z4460 u124 124),(R (R Z6981 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7373 u16 16) u31 31),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u49 (R u1 Z1694 1) 49),Z3105,(R (R Z4845 u8 8) u72 72)⟩,⟨⟨(R u43 Z528 43),Z7639,(R u43 Z528 43),(R u43 Z528 43)⟩,Z2078,Z3546,(R Z5155 u78 78)⟩,⟨Z1003,(R u49 Z2528 49),Z3868,(R Z5786 u124 124)⟩,⟨Z1310,(R u23 Z2796 23),(R (R Z4676 u106 106) u112 112),(R Z7175 u16 16)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z7426 u31 31),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1853,Z3203,(R (R (R (R Z4873 u8 8) u72 72) u100 100) u124 124)⟩,⟨⟨Z724,(R (R Z7687 u64 64) u128 128),Z724,Z724⟩,(R u45 Z2309 45),Z3619,(R Z5210 u86 86)⟩,⟨(R Z1041 u92 92),(R u49 Z2576 49),(R (R (R Z4016 u8 8) u72 72) u100 100),(R Z6909 u31 31)⟩,⟨Z1350,Z2841,(R (R (R (R Z4759 u8 8) u72 72) u78 78) u100 100),Z7227⟩⟩,⟨⟨⟨Z267,(R (R (R Z7460 u30 30) u64 64) u128 128),Z267,Z267⟩,Z1982,Z3324,(R (R (R (R Z4895 u8 8) u72 72) u112 112) u124 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z7778 u30 30),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u45 Z2336 45),Z3715,(R Z5310 u124 124)⟩,⟨Z1111,(R Z2677 u100 100),(R (R Z4168 u78 78) u106 106),(R Z6938 u31 31)⟩,⟨Z1417,Z2879,(R (R (R Z4781 u8 8) u72 72) u124 124),(R (R Z7292 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7339 u16 16),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),Z2990,(R (R Z4828 u8 8) u72 72)⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z7598 u30 30),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,(R (R Z2048 u99 99) u111 111),Z3460,(R (R (R Z5097 u78 78) u86 86) u112 112)⟩,⟨Z991,(R u113 Z2512 113),Z3816,Z5648⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),Z2757,Z4584,(R Z7005 u30 30)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1742,(R u45 (R u29 Z3124 29) 45),(R (R (R Z4859 u8 8) u72 72) u100 100)⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,(R (R (R Z2101 u72 72) u100 100) u112 112),Z3564,(R Z5168 u78 78)⟩,⟨Z1009,(R u49 Z2532 49),Z3876,(R (R Z5860 u106 106) u124 124)⟩,⟨Z1317,Z2815,(R Z4692 u106 106),(R Z7186 u16 16)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z7434 u92 92),(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1861 u44 44),(R Z3208 u128 128),(R (R (R Z4880 u8 8) u72 72) u124 124)⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R (R (R Z7704 u30 30) u64 64) u128 128),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,(R u109 Z2316 109),Z3635,(R Z5221 u86 86)⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R u113 Z2614 113),(R (R (R Z4030 u8 8) u72 72) u112 112),(R Z6919 u16 16)⟩,⟨Z1360,Z2847,(R (R (R (R Z4763 u8 8) u72 72) u78 78) u112 112),Z7234⟩⟩,⟨⟨⟨Z272,(R (R Z7485 u64 64) u128 128),Z272,Z272⟩,Z1991,Z3351,(R (R Z4900 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u45 (R u43 Z2383 43) 45),Z3758,(R (R Z5451 u86 86) u124 124)⟩,⟨(R u23 Z1152 23),Z2681,(R Z4184 u78 78),Z6959⟩,⟨(R (R (R u29 Z1487 29) u30 30) u31 31),(R Z2890 u128 128),(R (R (R Z4790 u8 8) u72 72) u100 100),(R (R Z7297 u16 16) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1659,(R (R Z2996 u106 106) u124 124),(R (R (R Z4833 u8 8) u72 72) u112 112)⟩,⟨⟨Z459,(R Z7610 u31 31),Z459,Z459⟩,Z2052,Z3488,(R Z5115 u78 78)⟩,⟨Z995,(R u113 Z2517 113),Z3830,(R Z5705 u124 124)⟩,⟨Z1278,Z2774,(R (R Z4604 u100 100) u112 112),(R (R (R Z7015 u31 31) u64 64) u128 128)⟩⟩,⟨⟨⟨Z88,Z7411,Z88,Z88⟩,(R (R Z1778 u100 100) u106 106),(R u109 Z3143 109),(R (R (R Z4863 u8 8) u72 72) u112 112)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R Z2178 u44 44),Z3591,(R (R Z5182 u78 78) u106 106)⟩,⟨Z1021,(R u113 Z2552 113),Z3881,(R (R (R Z6597 u30 30) u64 64) u128 128)⟩,⟨Z1327,Z2827,(R Z4712 u124 124),(R Z7192 u92 92)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z7444 u30 30) u92 92),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1955,(R (R Z3236 u31 31) u64 64),(R (R (R Z4886 u8 8) u72 72) u124 124)⟩,⟨⟨(R (R Z773 u75 75) u111 111),(R (R Z7732 u64 64) u128 128),(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,(R u109 Z2327 109),Z3654,Z5245⟩,⟨Z1096,Z2651,(R (R Z4041 u8 8) u72 72),(R Z6927 u16 16)⟩,⟨(R Z1381 u31 31),Z2856,(R (R (R Z4767 u8 8) u72 72) u78 78),(R (R Z7248 u30 30) u92 92)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u86 86),(R (R (R Z7538 u30 30) u64 64) u128 128),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,Z1995,Z3359,(R (R Z5058 u78 78) u86 86)⟩,⟨⟨Z924,(R Z7805 u31 31),Z924,Z924⟩,(R (R Z2456 u44 44) u64 64),Z3762,(R Z5505 u86 86)⟩,⟨(R u23 Z1160 23),(R u49 Z2688 49),(R Z4220 u100 100),Z6967⟩,⟨Z1558,(R u113 Z2928 113),(R (R (R Z4796 u8 8) u72 72) u124 124),(R Z7307 u16 16)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14935 ok14935)
