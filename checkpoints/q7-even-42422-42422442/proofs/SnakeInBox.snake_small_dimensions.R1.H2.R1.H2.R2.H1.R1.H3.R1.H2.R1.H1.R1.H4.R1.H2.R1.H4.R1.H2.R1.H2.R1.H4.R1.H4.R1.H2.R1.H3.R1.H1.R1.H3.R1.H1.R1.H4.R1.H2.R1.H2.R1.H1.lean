import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s35619 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1139544861982818492) (lf 57349) (lf 57349)) (node (lf 1279038238836817932) (lf 1135017070347386952) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1663171) (lf 14161526846) (lf 1663171) (lf 1663171)) (node (lf 1013431976714698912) (lf 8560090982201348735014) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 79790579942186610048679940) (lf 3473695) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 954873077803057180) (lf 1384489) (lf 1384489)) (node (lf 1925323) (lf 97865662087176) (lf 1925323) (lf 1925323)) (node (lf 15503777959) (lf 1062977068025610344) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956875) (lf 3490133) (lf 9731956875) (lf 9731956875)) (node (lf 103915728511117) (lf 131954818023496) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085573265) (lf 936836692953399310) (lf 123709085573265) (lf 123709085573265)) (lf 62129856929871)) (node (node (lf 15944596496389) (lf 3506559) (lf 15944596496389) (lf 15944596496389)) (node (lf 133052988022946) (lf 116009618112550) (lf 133052988022946) (lf 133052988022946)) (node (lf 1777877) (lf 1062942981286101034) (lf 1777877) (lf 1777877)) (lf 64329148440629))) (node (node (node (lf 1335443) (lf 3195139) (lf 1335443) (lf 1335443)) (node (lf 105014166282391) (lf 92368640737296) (lf 105014166282391) (lf 105014166282391)) (node (lf 6912811079) (lf 15973736558) (lf 6912811079) (lf 6912811079)) (node (lf 1925351) (lf 1071960076816597034) (lf 1925351) (lf 1925351))) (node (node (lf 110512261177481) (lf 3244331) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318121824393) (lf 138549069316126) (lf 97318121824393) (lf 97318121824393)) (node (lf 15906414733) (lf 720654015100207116) (lf 15906414733) (lf 15906414733)) (node (lf 15638257833) (lf 8781713156148537688168) (lf 15638257833) (lf 15638257833))) (node (node (lf 44531361898509) (lf 3490145) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879637135) (lf 139654083887216) (lf 11879637135) (lf 11879637135)) (node (lf 1728707) (lf 792721505279934484) (lf 1728707) (lf 1728707)) (lf 16175194319)) (node (node (lf 954862087250813074) (lf 109964249595932) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12685058213) (lf 950363985986175012) (lf 12685058213) (lf 12685058213)) (node (lf 1007643) (lf 114361827065936) (lf 1007643) (lf 1007643)) (lf 16443547829))) (node (node (node (lf 11074084997) (lf 3178765) (lf 11074084997) (lf 11074084997)) (node (lf 123156108083344) (lf 9371873810140984098832) (lf 123156108083344) (lf 123156108083344)) (node (lf 57729259970569) (lf 8559955857719852957704) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 9002866888664269963312) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476770955) (lf 3359031) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 8855446054063609479208) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 1044923083876270092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7181262891)) (node (node (lf 88520417992841) (lf 3309933) (lf 88520417992841) (lf 88520417992841)) (node (lf 1071961176731369638) (lf 1071972718918615048) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 9003002017000365523092) (lf 936852086518841364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 62129722695761)) (node (node (lf 711652314142883974) (lf 12080144436) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1396180759832051734) (lf 14161362986) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 9224371956932425629850) (lf 16375873652) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2023669))) (node (node (node (lf 9597689991) (lf 3277077) (lf 9597689991) (lf 9597689991)) (node (lf 88255274414894044026257412) (lf 139648178307096) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128106595131529) (lf 90169080578056) (lf 128106595131529) (lf 128106595131529)) (node (lf 9003074085041038983332) (lf 855787295239290930) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95117487743115) (lf 3424585) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055082509) (lf 138550545711156) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412305) (lf 882808890453426188) (lf 53331750412305) (lf 53331750412305)) (lf 13429788191944845590572)) (node (node (lf 7674566190327676371080) (lf 3252619) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11879686313) (lf 1044951121556996110) (lf 11879686313) (lf 11879686313)) (node (lf 1728711) (lf 936838893184614436) (lf 1728711) (lf 1728711)) (lf 132506789224625)) (node (node (lf 14563877013) (lf 14227767363) (lf 14563877013) (lf 14563877013)) (node (lf 139100905971885) (lf 116011631607876) (lf 139100905971885) (lf 139100905971885)) (node (lf 778271) (lf 1062952877159186468) (lf 778271) (lf 778271)) (lf 2072701)))) (node (node (node (node (lf 1106053) (lf 14093884496544365527102) (lf 1106053) (lf 1106053)) (node (lf 10478164980977407000588) (lf 1080980471888609364) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115941660810297348) (lf 1062965524495695952) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 1071960076548161574) (lf 942181) (lf 942181))) (node (node (lf 79791760605869320014209030) (lf 3195173) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786663433) (lf 1080977167783411740) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906513099) (lf 1044938476770623496) (lf 15906513099) (lf 15906513099)) (node (lf 62129454243881) (lf 15839232108) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10671497359) (lf 3490135) (lf 10671497359) (lf 10671497359)) (node (lf 130303739076749) (lf 123159127523406) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399313) (lf 846770197963816974) (lf 14027399313) (lf 14027399313)) (lf 69826438291535)) (node (node (lf 46731190509573) (lf 10200834072) (lf 46731190509573) (lf 46731190509573)) (node (lf 29140480991253) (lf 116011631378500) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272217) (lf 855780696961564720) (lf 15101272217) (lf 15101272217)) (lf 13724904574675183108148))) (node (node (node (lf 872488965) (lf 3293443) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843104910) (lf 7600833256674315042832) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 6912794631) (lf 6493884492663606050824) (lf 6912794631) (lf 6912794631)) (node (lf 1990891) (lf 7010564485504485965872) (lf 1990891) (lf 1990891))) (node (node (lf 7379454313395251101828) (lf 3391789) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 9298239963929923944478) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062963874826322060) (lf 78074720927756) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 15638241481) (lf 134156257230956) (lf 15638241481) (lf 15638241481))) (node (node (lf 26939175837705) (lf 3195235) (lf 26939175837705) (lf 26939175837705)) (node (lf 16040468623) (lf 9298167936022699835476) (lf 16040468623) (lf 16040468623)) (node (lf 64327403610181) (lf 846766899831537684) (lf 64327403610181) (lf 64327403610181)) (lf 140203773452495)) (node (node (lf 1237015) (lf 131954482479132) (lf 1237015) (lf 1237015)) (node (lf 16443154597) (lf 1062965521542905892) (lf 16443154597) (lf 16443154597)) (node (lf 1810635) (lf 1540256) (lf 1810635) (lf 1810635)) (lf 139104664330421))) (node (node (node (lf 13221601413) (lf 3326221) (lf 13221601413) (lf 13221601413)) (node (lf 417827) (lf 86871619387416) (lf 417827) (lf 417827)) (node (lf 99135754491495030974873608) (lf 765699906710355976) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7852564517) (lf 107763951239216) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624500363) (lf 3391803) (lf 13624500363) (lf 13624500363)) (node (lf 90068884532266470469812234) (lf 113261241024556) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405666967695) (lf 846766899294666764) (lf 131405666967695) (lf 131405666967695)) (lf 15906726059)) (node (node (lf 114909770817679) (lf 3285391) (lf 114909770817679) (lf 114909770817679)) (node (lf 1071961176328683662) (lf 116011094343692) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 729111) (lf 104463537258516) (lf 729111) (lf 729111)) (lf 13577312605488510992464)) (node (node (lf 1261056275853262868) (lf 548922) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1482905) (lf 122608164405296) (lf 1482905) (lf 1482905)) (node (lf 8389369941) (lf 8560036937906308562980) (lf 8389369941) (lf 8389369941)) (lf 1908953))) (node (node (node (lf 10134610055) (lf 3424537) (lf 10134610055) (lf 10134610055)) (node (lf 125906229436549) (lf 900814488306286620) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107668906121) (lf 8560036922513145774088) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927751) (lf 104465550524466) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731940485) (lf 3293515) (lf 9731940485) (lf 9731940485)) (node (lf 11068532859376786292772) (lf 13825065018) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 62127843385361) (lf 1071960074803331084) (lf 62127843385361) (lf 62127843385361)) (lf 15906726061)) (node (node (lf 7674638256168252833928) (lf 3375485) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174686377) (lf 950349691261059092) (lf 16174686377) (lf 16174686377)) (node (lf 2023623) (lf 11007164452) (lf 2023623) (lf 2023623)) (lf 1085498367919390896)) (node (node (lf 14563877001) (lf 15033172035) (lf 14563877001) (lf 14563877001)) (node (lf 138551150149804) (lf 129756533588076) (lf 138551150149804) (lf 138551150149804)) (node (lf 1826975) (lf 9002866882067200196644) (lf 1826975) (lf 1826975)) (lf 1711436586065690716)))) (node (node (node (node (lf 1597573) (lf 140204578824383) (lf 1597573) (lf 1597573)) (node (lf 10551960982613777399830) (lf 1135039060579942512) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490495621) (lf 1071984268823871592) (lf 13490495621) (lf 13490495621)) (node (lf 942187) (lf 114360350015526) (lf 942187) (lf 942187))) (node (node (lf 110510650499207) (lf 3326245) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727649128485) (lf 98966650126366) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832771269) (lf 7231979435594699227144) (lf 14832771269) (lf 14832771269)) (node (lf 108807456308923179341512744) (lf 134153170223166) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13892706443) (lf 3440987) (lf 13892706443) (lf 13892706443)) (node (lf 8707709976289488486540) (lf 123159530176596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132506252353737) (lf 855787292823371790) (lf 132506252353737) (lf 132506252353737)) (lf 140203907735787)) (node (node (lf 117108257235091) (lf 900827138058944536) (lf 117108257235091) (lf 117108257235091)) (node (lf 1387172460461703188) (lf 129756533358700) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 761931) (lf 1062946279820984368) (lf 761931) (lf 761931)) (lf 16443662549))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 123705863954585) (lf 1134986279256539152) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503843527) (lf 720654014831771656) (lf 15503843527) (lf 15503843527)) (node (lf 1990819) (lf 1044938479454978096) (lf 1990819) (lf 1990819))) (node (node (lf 1138699) (lf 3309873) (lf 1138699) (lf 1138699)) (node (lf 11342749833) (lf 11274764328) (lf 11342749833) (lf 11342749833)) (node (lf 1695823) (lf 738678309214519308) (lf 1695823) (lf 1695823)) (lf 16175145129)) (node (node (lf 10035244958226898321416) (lf 3178857) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12819193999) (lf 950340894362599432) (lf 12819193999) (lf 12819193999)) (node (lf 102762089264516544363790356) (lf 8560036929110215540756) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9372026984762366017742)) (node (node (lf 2080563207) (lf 13087522846) (lf 2080563207) (lf 2080563207)) (node (lf 134702859460757) (lf 14966620196) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056415) (lf 1062957274937262148) (lf 2056415) (lf 2056415)) (lf 974963))) (node (node (node (lf 7231862348606289805445) (lf 3293455) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1466531) (lf 98966247473176) (lf 1466531) (lf 1466531)) (node (lf 128106595147973) (lf 936836692550746120) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 114361021104176) (lf 15638241477) (lf 15638241477))) (node (node (lf 15944059559941) (lf 3547567) (lf 15944059559941) (lf 15944059559941)) (node (lf 1053936882281627786) (lf 138550008840236) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125297806) (lf 91268860657676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16846250155)) (node (node (lf 114908697043081) (lf 3457393) (lf 114908697043081) (lf 114908697043081)) (node (lf 62125695672337) (lf 14966423564) (lf 62125695672337) (lf 62125695672337)) (node (lf 581655) (lf 134150351650836) (lf 581655) (lf 581655)) (lf 132507192107241)) (node (node (lf 84122774184073) (lf 13422362691) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576115739) (lf 1098994319367241776) (lf 34638576115739) (lf 34638576115739)) (node (lf 1843421) (lf 8560081973902582349860) (lf 1843421) (lf 1843421)) (lf 8389615675))) (node (node (node (lf 13356032135) (lf 3391773) (lf 13356032135) (lf 13356032135)) (node (lf 8412526037914533249156) (lf 13422362652) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8560262138234951729288) (lf 7010555456314998652936) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040927463) (lf 12752224318) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 3457359) (lf 1171471) (lf 1171471)) (node (lf 103915460059301) (lf 16912449594) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448521) (lf 114358605185036) (lf 14027448521) (lf 14027448521)) (lf 139104396091565)) (node (node (lf 10403094675) (lf 3473789) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 950363984912433172) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510288981) (lf 103365234393126) (lf 6510288981) (lf 6510288981)) (lf 7852679219)) (node (node (lf 1946378259) (lf 16107044931) (lf 1946378259) (lf 1946378259)) (node (lf 69823216705567) (lf 1540179) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457348696) (lf 127554355527716) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 139105067245757)))) (node (node (node (node (lf 1597575) (lf 1148553160883421374) (lf 1597575) (lf 1597575)) (node (lf 88521357615255) (lf 9663905808) (lf 88521357615255) (lf 88521357615255)) (node (lf 14295801989) (lf 1099008065611399276) (lf 14295801989) (lf 14295801989)) (node (lf 1925349) (lf 882808892466692138) (lf 1925349) (lf 1925349))) (node (node (lf 92918464454789) (lf 3309863) (lf 92918464454789) (lf 92918464454789)) (node (lf 11342766245) (lf 113260301500446) (lf 11342766245) (lf 11342766245)) (node (lf 14832771213) (lf 8560226073697495678984) (lf 14832771213) (lf 14832771213)) (node (lf 16175145191) (lf 127557308317776) (lf 16175145191) (lf 16175145191))) (node (node (lf 7600770206283894702214) (lf 3375457) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819243179) (lf 131956428636256) (lf 12819243179) (lf 12819243179)) (node (lf 8855446076609906933904) (lf 1062952875682791438) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 132507192058063)) (node (node (lf 117110136316053) (lf 107213658325020) (lf 117110136316053) (lf 117110136316053)) (node (lf 16443154611) (lf 950350791846445092) (lf 16443154611) (lf 16443154611)) (node (lf 1007699) (lf 855781796473192498) (lf 1007699) (lf 1007699)) (lf 16980549861))) (node (node (node (lf 4630683653) (lf 3211529) (lf 4630683653) (lf 4630683653)) (node (lf 1008894837821472912) (lf 123154966773776) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1646665) (lf 6124985639985762959368) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 12617908272) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033287691) (lf 3277107) (lf 5033287691) (lf 5033287691)) (node (lf 15637815465) (lf 123156577386536) (lf 15637815465) (lf 15637815465)) (node (lf 61028197556239) (lf 103364831576076) (lf 61028197556239) (lf 61028197556239)) (lf 7449976939)) (node (node (lf 79724190736521) (lf 3342697) (lf 79724190736521) (lf 79724190736521)) (node (lf 16040583335) (lf 116011094310920) (lf 16040583335) (lf 16040583335)) (node (lf 9003002018649834406084) (lf 96766955749396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 62129856946225)) (node (node (lf 10671562903) (lf 11544059948) (lf 10671562903) (lf 10671562903)) (node (lf 4228276247) (lf 1062965521677123622) (lf 4228276247) (lf 4228276247)) (node (lf 1728667) (lf 1062977066146562152) (lf 1728667) (lf 1728667)) (lf 2089207))) (node (node (node (lf 1543626759) (lf 3440913) (lf 1543626759) (lf 1543626759)) (node (lf 88253503491431971867082756) (lf 116558433779736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 119311039013061) (lf 6493992579054663139336) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676901) (lf 8781713125362212110384) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887652990688889487364) (lf 3260741) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926672416811) (lf 113261777895476) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750412361) (lf 7674638245168773726220) (lf 53331750412361) (lf 53331750412361)) (lf 68727060930667)) (node (node (lf 114909770817673) (lf 3228021) (lf 114909770817673) (lf 114909770817673)) (node (lf 11216124826914660876304) (lf 950350790370050062) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1827033) (lf 801730904363253796) (lf 1827033) (lf 1827033)) (lf 132507192074417)) (node (node (lf 10268893321) (lf 13825065027) (lf 10268893321) (lf 10268893321)) (node (lf 11585104751532957909018) (lf 1044951123972915250) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2072797) (lf 97867541135396) (lf 2072797) (lf 2072797)) (lf 16980599019))) (node (node (node (lf 22541666230281) (lf 3522845) (lf 22541666230281) (lf 22541666230281)) (node (lf 11342766215) (lf 16107044892) (lf 11342766215) (lf 11342766215)) (node (lf 7181295691) (lf 96766150443016) (lf 7181295691) (lf 7181295691)) (node (lf 16577847527) (lf 1044949475376562256) (lf 16577847527) (lf 16577847527))) (node (node (lf 9961593089371192508422) (lf 3293521) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 130303739125901) (lf 1135039055815114810) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573321) (lf 738678309348737038) (lf 123709085573321) (lf 123709085573321)) (lf 16980484269)) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 3959840787) (lf 1098994317488193556) (lf 3959840787) (lf 3959840787)) (node (lf 6510288921) (lf 801734202898137130) (lf 6510288921) (lf 6510288921)) (lf 9224480056519836713138)) (node (node (lf 10671579283) (lf 17046683683) (lf 10671579283) (lf 10671579283)) (node (lf 565315) (lf 1044951124778221630) (lf 565315) (lf 565315)) (node (lf 123709622460577) (lf 846770199574429734) (lf 123709622460577) (lf 123709622460577)) (lf 1139548161054703804))))) (node (node (node (node (node (lf 90117) (lf 2089087) (lf 90117) (lf 90117)) (node (lf 10478164980977407000588) (lf 1144024269602144328) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 14966833214) (lf 1613893) (lf 1613893)) (node (lf 1013431976446263456) (lf 882808892198256678) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 79791760533807327459983364) (lf 3490079) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 1008916274136809500) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663115) (lf 855787292420718600) (lf 1663115) (lf 1663115)) (node (lf 9076870068535266164902) (lf 1071984267280367720) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87420906365063) (lf 3539285) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304007577741) (lf 138551887888456) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178595473) (lf 10738581518) (lf 132505178595473) (lf 132505178595473)) (lf 62129856897103)) (node (node (lf 29139004497941) (lf 3539327) (lf 29139004497941) (lf 29139004497941)) (node (lf 1089970077883973778) (lf 116010289201200) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14564368537) (lf 1098971778305130538) (lf 14564368537) (lf 14564368537)) (lf 68727329300565))) (node (node (node (lf 1597587) (lf 3227907) (lf 1597587) (lf 1597587)) (node (lf 105014166282383) (lf 8855193839290336739344) (lf 105014166282383) (lf 105014166282383)) (node (lf 4899528711) (lf 16376291444) (lf 4899528711) (lf 4899528711)) (node (lf 1990887) (lf 12617859114) (lf 1990887) (lf 1990887))) (node (node (lf 110512261243017) (lf 3260715) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289447) (lf 139648580960286) (lf 128104984289447) (lf 128104984289447)) (node (lf 15906611341) (lf 6493893502061884063756) (lf 15906611341) (lf 15906611341)) (node (lf 128108608430249) (lf 129757942218856) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 26939175854089) (lf 3514795) (lf 26939175854089) (lf 26939175854089)) (node (lf 16040468647) (lf 139654889193596) (lf 16040468647) (lf 16040468647)) (node (lf 1990867) (lf 103364831641620) (lf 1990867) (lf 1990867)) (lf 140203773485263)) (node (node (lf 7822230218758660702340) (lf 116559171977244) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685058197) (lf 950367284521107492) (lf 12685058197) (lf 12685058197)) (node (lf 104576584825608356753915930) (lf 127555966599272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16443416757))) (node (node (node (lf 13221568645) (lf 3195149) (lf 13221568645) (lf 13221568645)) (node (lf 303139) (lf 8855446040869469945872) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 81372987424776) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 104465416306736) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 3408183) (lf 13624254603) (lf 13624254603)) (node (lf 10994520700901422022666) (lf 98967589650476) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 100949364644900102929432590) (lf 1062937482385784844) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16040960235)) (node (node (lf 97316511015049) (lf 3342701) (lf 97316511015049) (lf 97316511015049)) (node (lf 1071953479747289230) (lf 1098994316682887176) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 729171) (lf 1098981673104474132) (lf 729171) (lf 729171)) (lf 62129722695729)) (node (node (lf 1253401) (lf 13087703092) (lf 1253401) (lf 1253401)) (node (lf 1396180759831953430) (lf 14966669354) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 6510321749) (lf 6494001601647080685604) (lf 6510321749) (lf 6510321749)) (lf 2023657))) (node (node (node (lf 10134560903) (lf 3293461) (lf 10134560903) (lf 10134560903)) (node (lf 99517413531813) (lf 10603446300) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668971721) (lf 6494001586253917896712) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 1098981675117740082) (lf 1892455) (lf 1892455))) (node (node (lf 9731940491) (lf 3457353) (lf 9731940491) (lf 9731940491)) (node (lf 59926672416805) (lf 139650057355316) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843434513) (lf 936852085981970444) (lf 62127843434513) (lf 62127843434513)) (lf 139104396091627)) (node (node (lf 7674638247921714299016) (lf 3449251) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11879686289) (lf 1071972719321268238) (lf 11879686289) (lf 11879686289)) (node (lf 2023635) (lf 1044925284241702948) (lf 2023635) (lf 2023635)) (lf 1085498367919587536)) (node (node (lf 10805780617) (lf 14228676692) (lf 10805780617) (lf 10805780617)) (node (lf 12685050028) (lf 114361826435152) (lf 12685050028) (lf 12685050028)) (node (lf 1843423) (lf 1071960076413943844) (lf 1843423) (lf 1843423)) (lf 68727732084845)))) (node (node (node (node (lf 1138821) (lf 14093884494345342271550) (lf 1138821) (lf 1138821)) (node (lf 1279072873654419468) (lf 1144030866671910996) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 11953940565910645915652) (lf 1071972723750453328) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 827459) (lf 12617826342) (lf 827459) (lf 827459))) (node (node (lf 79791760605869320014209028) (lf 3227941) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727649128487) (lf 1144030862041055260) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906463941) (lf 1062952875280138248) (lf 15906463941) (lf 15906463941)) (node (lf 62129453998121) (lf 15973449838) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124972175) (lf 3539287) (lf 113810124972175) (lf 113810124972175)) (node (lf 6936768500368374268044) (lf 131955220676686) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16175079633) (lf 846773496498749454) (lf 16175079633) (lf 16175079633)) (lf 13503584177088541573222)) (node (node (lf 46732801187861) (lf 10939990040) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412517) (lf 116012436684880) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777865) (lf 882802294725836848) (lf 1777865) (lf 1777865)) (lf 112434676543674628493180980))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140627843072142) (lf 98965710602256) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893181639) (lf 846753704886501384) (lf 13893181639) (lf 13893181639)) (node (lf 1925315) (lf 97868346441776) (lf 1925315) (lf 1925315))) (node (node (lf 7379454317793297612932) (lf 3178801) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879653541) (lf 94569274638376) (lf 11879653541) (lf 11879653541)) (node (lf 1062970472298791052) (lf 720657313635139596) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 15638241449)) (node (node (lf 44531361882121) (lf 3228003) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819194023) (lf 9372081013107238862932) (lf 12819194023) (lf 12819194023)) (node (lf 64327403610133) (lf 7010501419716539875348) (lf 64327403610133) (lf 64327403610133)) (lf 17114718439)) (node (node (lf 2080579607) (lf 138551552344092) (lf 2080579607) (lf 2080579607)) (node (lf 16443154581) (lf 1071972720797663268) (lf 16443154581) (lf 16443154581)) (node (lf 2056413) (lf 1062953976402378814) (lf 2056413) (lf 2056413)) (lf 134705544077493))) (node (node (node (lf 11074183301) (lf 3162383) (lf 11074183301) (lf 11074183301)) (node (lf 1351843) (lf 92369177608216) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877768) (lf 792721504474628104) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6778560549) (lf 8560226095687728234544) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 3506491) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10994736881380117200906) (lf 116559775957036) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532684431) (lf 7231862344203410636812) (lf 131405532684431) (lf 131405532684431)) (lf 16846282987)) (node (node (lf 114910844559503) (lf 3342703) (lf 114910844559503) (lf 114910844559503)) (node (lf 1450033) (lf 122608164110348) (lf 1450033) (lf 1450033)) (node (lf 680007) (lf 114359142055956) (lf 680007) (lf 680007)) (lf 13577312605488510795824)) (node (node (lf 10330573011789929414664) (lf 1597498) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1384601) (lf 950373882396278832) (lf 1384601) (lf 1384601)) (node (lf 6241820701) (lf 91270471270436) (lf 6241820701) (lf 6241820701)) (lf 135256306680024))) (node (node (node (lf 11208351879) (lf 3473689) (lf 11208351879) (lf 11208351879)) (node (lf 6641602578041397330052) (lf 1080958476085461020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8560262142083443769540) (lf 91268592222216) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927719) (lf 129754318340146) (lf 7449927719) (lf 7449927719))) (node (node (lf 11611021453) (lf 3359055) (lf 11611021453) (lf 11611021453)) (node (lf 97318390292645) (lf 14227767354) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192721) (lf 12617613324) (lf 62128917192721) (lf 62128917192721)) (lf 139104396091621)) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 16174686353) (lf 950350790772703252) (lf 16174686353) (lf 16174686353)) (node (lf 1630359) (lf 765703206855852070) (lf 1630359) (lf 1630359)) (lf 1085498367650955440)) (node (node (lf 7969714099905612644488) (lf 15033983072) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564735) (lf 129757338894444) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 104464611000356) (lf 1843297) (lf 1843297)) (lf 14020088513050675347548)))) (node (node (node (node (lf 1138823) (lf 1148555360443678942) (lf 1138823) (lf 1138823)) (node (lf 10551960982613777399822) (lf 1144052856904466556) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377215173) (lf 1099005866588143720) (lf 125908377215173) (lf 125908377215173)) (node (lf 876611) (lf 129753513033766) (lf 876611) (lf 876611))) (node (node (lf 110511187370119) (lf 3162407) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112224777) (lf 10603675678) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906513093) (lf 8560145008904202862600) (lf 15906513093) (lf 15906513093)) (node (lf 13282128667113555558440) (lf 129755526299716) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671480967) (lf 3490139) (lf 10671480967) (lf 10671480967)) (node (lf 8707709974640019669132) (lf 131955623329876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085524113) (lf 882808890587643918) (lf 123709085524113) (lf 123709085524113)) (lf 132507192090831)) (node (node (lf 117110136283283) (lf 1080971123154092056) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058227) (lf 130856044986478) (lf 12685058227) (lf 12685058227)) (node (lf 1007709) (lf 1098975076840013872) (lf 1007709) (lf 1007709)) (lf 16443662517))) (node (node (node (lf 2483134469) (lf 3547567) (lf 2483134469) (lf 2483134469)) (node (lf 123705863954577) (lf 109960827043856) (lf 123705863954577) (lf 123705863954577)) (node (lf 13893165191) (lf 6493893499862860808200) (lf 13893165191) (lf 13893165191)) (node (lf 1597603) (lf 1062952877964492848) (lf 1597603) (lf 1597603))) (node (node (lf 1006739467) (lf 3326257) (lf 1006739467) (lf 1006739467)) (node (lf 15637749925) (lf 109962437656616) (lf 15637749925) (lf 15637749925)) (node (lf 44535523139599) (lf 747685508469276684) (lf 44535523139599) (lf 44535523139599)) (lf 132506789159081)) (node (node (lf 10035389090457605750796) (lf 3211625) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16040583339) (lf 116009215262728) (lf 16040583339) (lf 16040583339)) (node (lf 102762974726248130400632852) (lf 93468420816916) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1974385)) (node (node (lf 253975) (lf 954870333990141982) (lf 253975) (lf 253975)) (node (lf 134702322458773) (lf 116011094556710) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826971) (lf 13154648132) (lf 1826971) (lf 1826971)) (lf 1040503))) (node (node (node (lf 1105927) (lf 3326223) (lf 1105927) (lf 1105927)) (node (lf 1351717) (lf 10201022488) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 1044923083607834632) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 8707908134668730171440) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957921293) (lf 3178821) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 139649520484396) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125265038) (lf 846770197829599244) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 15772246187)) (node (node (lf 97317584773261) (lf 3482023) (lf 97317584773261) (lf 97317584773261)) (node (lf 62125695639569) (lf 950340894765252622) (lf 62125695639569) (lf 62125695639569)) (node (lf 974871) (lf 747687708834709540) (lf 974871) (lf 974871)) (lf 132507192107217)) (node (node (lf 10268893333) (lf 13423370312) (lf 10268893333) (lf 10268893333)) (node (lf 67624193450035) (lf 14161412144) (lf 67624193450035) (lf 67624193450035)) (node (lf 16980386013) (lf 96768029491236) (lf 16980386013) (lf 16980386013)) (lf 8523833403))) (node (node (node (lf 7305658333200028598407) (lf 3440925) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8412526040113556504708) (lf 13825064988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8560262142083443769480) (lf 7231916385199915925512) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577798375) (lf 936856487249707076) (lf 16577798375) (lf 16577798375))) (node (node (lf 43431850270727) (lf 3490127) (lf 43431850270727) (lf 43431850270727)) (node (lf 95119232770189) (lf 17046683706) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206735) (lf 127552744914956) (lf 15101206735) (lf 15101206735)) (lf 16175177901)) (node (node (lf 12013707411) (lf 3506557) (lf 12013707411) (lf 12013707411)) (node (lf 132503030800529) (lf 950367283447365652) (lf 132503030800529) (lf 132503030800529)) (node (lf 5973385289) (lf 1044926383753330726) (lf 5973385289) (lf 5973385289)) (lf 16443662515)) (node (node (lf 1946378251) (lf 16107724912) (lf 1946378251) (lf 1946378251)) (node (lf 8523341855) (lf 1728700) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348688) (lf 129753378816036) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 139104664527037)))) (node (node (node (node (lf 1204363) (lf 9408965512754617893054) (lf 1204363) (lf 1204363)) (node (lf 88521357615247) (lf 1080943082922541072) (lf 88521357615247) (lf 88521357615247)) (node (lf 8412670170696942895236) (lf 15839420524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 936852087995236394) (lf 1990885) (lf 1990885))) (node (node (lf 110510650499205) (lf 3326247) (lf 110510650499205) (lf 110510650499205)) (node (lf 92919941079177) (lf 116558836432926) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906513037) (lf 114358336749576) (lf 15906513037) (lf 15906513037)) (node (lf 132506789404873) (lf 8781713142954398154832) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1187857) (lf 3408225) (lf 1187857) (lf 1187857)) (node (lf 11879669903) (lf 138553498501216) (lf 11879669903) (lf 11879669903)) (node (lf 1728595) (lf 12617629710) (lf 1728595) (lf 1728595)) (lf 16175194343)) (node (node (lf 117110136283269) (lf 13086703644) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996995749) (lf 950357388916310052) (lf 103915996995749) (lf 103915996995749)) (node (lf 679963) (lf 1044932980823097394) (lf 679963) (lf 679963)) (lf 16980549845))) (node (node (node (lf 4630814725) (lf 3227913) (lf 4630814725) (lf 4630814725)) (node (lf 123156108132504) (lf 131951059927056) (lf 123156108132504) (lf 123156108132504)) (node (lf 40136939708425) (lf 846758102933078024) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 8560145030894435418160) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033517067) (lf 3309875) (lf 5033517067) (lf 5033517067)) (node (lf 128104984289417) (lf 131952670539816) (lf 128104984289417) (lf 128104984289417)) (node (lf 61028197523471) (lf 855771899526365196) (lf 61028197523471) (lf 61028197523471)) (lf 7315742795)) (node (node (lf 88520417992845) (lf 3178861) (lf 88520417992845) (lf 88520417992845)) (node (lf 16040386703) (lf 950367282642059272) (lf 16040386703) (lf 16040386703)) (node (lf 8117540287063797563540) (lf 846774596413046804) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 62129856913489)) (node (node (lf 10268893319) (lf 13087637548) (lf 10268893319) (lf 10268893319)) (node (lf 7986470963) (lf 1071972720931880998) (lf 7986470963) (lf 7986470963)) (node (lf 2056395) (lf 15570567272) (lf 2056395) (lf 2056395)) (lf 2023655))) (node (node (node (lf 2617368583) (lf 3457297) (lf 2617368583) (lf 2617368583)) (node (lf 88255274414894044227608610) (lf 123155503644696) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128107132035269) (lf 846766899026231304) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 129754184122416) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887652997286160605194) (lf 3293509) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 24741897609229) (lf 116560312827956) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434569) (lf 96766418878476) (lf 62127843434569) (lf 62127843434569)) (lf 68727060930661)) (node (node (lf 114910844559497) (lf 3277173) (lf 114910844559497) (lf 114910844559497)) (node (lf 1369155862660481040) (lf 950357387439915022) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1777863) (lf 103365100175396) (lf 1777863) (lf 1777863)) (lf 132507057856721)) (node (node (lf 88520954912905) (lf 13826023502) (lf 88520954912905) (lf 88520954912905)) (node (lf 11585104751532957843482) (lf 14161428530) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 794719) (lf 882808892064038948) (lf 794719) (lf 794719)) (lf 17114816755))) (node (node (node (lf 40133852274697) (lf 3359007) (lf 40133852274697) (lf 40133852274697)) (node (lf 15503532199) (lf 16912449564) (lf 15503532199) (lf 15503532199)) (node (lf 5302214667) (lf 846774595607740424) (lf 5302214667) (lf 5302214667)) (node (lf 16040911047) (lf 1062963873886077008) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961593097067841052682) (lf 3342673) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 103915728511141) (lf 113263120072776) (lf 103915728511141) (lf 103915728511141)) (node (lf 132505178595529) (lf 765699907113009166) (lf 132505178595529) (lf 132505178595529)) (lf 9298240007368016167084)) (node (node (lf 15944596496403) (lf 3408255) (lf 15944596496403) (lf 15944596496403)) (node (lf 7718002739) (lf 14161182740) (lf 7718002739) (lf 7718002739)) (node (lf 5973286937) (lf 103365502828586) (lf 5973286937) (lf 5973286937)) (lf 2007157)) (node (node (lf 10671579275) (lf 17046986878) (lf 10671579275) (lf 10671579275)) (node (lf 614467) (lf 1062965523287736382) (lf 614467) (lf 614467)) (node (lf 1013431976714764496) (lf 846773498109362214) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1139548161054572732))))) (node (node (node (node (node (lf 90119) (lf 14093884496544902529118) (lf 90119) (lf 90119)) (node (lf 1279072873654468628) (lf 1135020366734786638) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 11953868501719538221060) (lf 14161576004) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 843877) (lf 936852087726800934) (lf 843877) (lf 843877))) (node (node (lf 79791760605864921497911300) (lf 3522847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 954876376337989660) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893197963) (lf 882808890184990728) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 15570796648) (lf 1908841) (lf 1908841))) (node (node (lf 9731956871) (lf 3359063) (lf 9731956871) (lf 9731956871)) (node (lf 103915460010125) (lf 139651399532616) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206729) (lf 846766899428884494) (lf 15101206729) (lf 15101206729)) (lf 69826572574799)) (node (node (lf 46731190542357) (lf 10939924496) (lf 46731190542357) (lf 46731190542357)) (node (lf 133052920774802) (lf 14161510560) (lf 133052920774802) (lf 133052920774802)) (node (lf 15101272265) (lf 11409817642) (lf 15101272265) (lf 15101272265)) (lf 68727329300533))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191075032088930599054) (lf 9297915697060171284496) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 6912860231) (lf 5239505895649074839560) (lf 6912860231) (lf 6912860231)) (node (lf 1892547) (lf 129753781469226) (lf 1892547) (lf 1892547))) (node (node (lf 6198790635083801870468) (lf 3309867) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11342766217) (lf 9371873817837565493278) (lf 11342766217) (lf 11342766217)) (node (lf 1062970472298791108) (lf 846754804666581004) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16175145189) (lf 130857453863016) (lf 16175145189) (lf 16175145189))) (node (node (lf 44531361898505) (lf 3539297) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819243151) (lf 9298086864632337252424) (lf 12819243151) (lf 12819243151)) (node (lf 1728659) (lf 855771900063236116) (lf 1728659) (lf 1728659)) (lf 17114718443)) (node (node (lf 954862087049461892) (lf 116561319460892) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16443220149) (lf 950373881590972452) (lf 16443220149) (lf 16443220149)) (node (lf 1827037) (lf 129754989854828) (lf 1827037) (lf 1827037)) (lf 139104664461525))) (node (node (node (lf 10000375941) (lf 3244301) (lf 10000375941) (lf 10000375941)) (node (lf 319523) (lf 10200776728) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877828) (lf 738678308946083848) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 7674728336952530599984) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 3506487) (lf 11476787339) (lf 11476787339)) (node (lf 10994736881380184383522) (lf 11543199788) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 100949364644899552838074382) (lf 1098966279404814348) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16846266603)) (node (node (lf 114908697059465) (lf 3162479) (lf 114908697059465) (lf 114908697059465)) (node (lf 1071961176731369614) (lf 9127485448) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 729159) (lf 12617678868) (lf 729159) (lf 729159)) (lf 62129722499121)) (node (node (lf 1261021641035644936) (lf 475171) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12148088985) (lf 950357389721616432) (lf 12148088985) (lf 12148088985)) (node (lf 8389402717) (lf 846768000416923684) (lf 8389402717) (lf 8389402717)) (lf 2007273))) (node (node (node (lf 11208302727) (lf 3375385) (lf 11208302727) (lf 11208302727)) (node (lf 95119098552453) (lf 11274616860) (lf 95119098552453) (lf 95119098552453)) (node (lf 119311039013001) (lf 6567788562548890320904) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449944167) (lf 12617924658) (lf 7449944167) (lf 7449944167))) (node (node (lf 11610988683) (lf 3539273) (lf 11610988683) (lf 11610988683)) (node (lf 59926672416781) (lf 7822320306140008218676) (lf 59926672416781) (lf 59926672416781)) (node (lf 62128917192777) (lf 1044938477039058956) (lf 62128917192777) (lf 62128917192777)) (lf 16175177963)) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16174686381) (lf 14161133582) (lf 16174686381) (lf 16174686381)) (node (lf 1728663) (lf 1062939682751217700) (lf 1728663) (lf 1728663)) (lf 1085498367919587504)) (node (node (lf 119307817394313) (lf 15033172003) (lf 119307817394313) (lf 119307817394313)) (node (lf 16912982196) (lf 116012436914256) (lf 16912982196) (lf 16912982196)) (node (lf 1827023) (lf 1098981674178215972) (lf 1827023) (lf 1827023)) (lf 1711436586065756268)))) (node (node (node (node (lf 1204357) (lf 115457101795695841518534718) (lf 1204357) (lf 1204357)) (node (lf 1302559) (lf 1135030262339436640) (lf 1302559) (lf 1302559)) (node (lf 14295834821) (lf 14966980688) (lf 14295834821) (lf 14295834821)) (node (lf 876647) (lf 104464745218086) (lf 876647) (lf 876647))) (node (node (lf 84122371432583) (lf 3260709) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112241161) (lf 92369580261406) (lf 57727112241161) (lf 57727112241161)) (node (lf 13624713357) (lf 1071960074534895624) (lf 13624713357) (lf 13624713357)) (node (lf 13282160193960349040712) (lf 16376103028) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13892722831) (lf 3359067) (lf 13892722831) (lf 13892722831)) (node (lf 8707709976289488486564) (lf 138552290541646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101206673) (lf 7674638246268285353998) (lf 15101206673) (lf 15101206673)) (lf 13503521126143666995278)) (node (node (lf 83418980840614172431630340) (lf 10201096216) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987412501) (lf 122609506451536) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564270233) (lf 936845490254381104) (lf 14564270233) (lf 14564270233)) (lf 13724936101521842143284))) (node (node (node (lf 2483101701) (lf 3326211) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 8264952072126085890064) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503794375) (lf 7231754255613330292744) (lf 15503794375) (lf 15503794375)) (node (lf 1925283) (lf 882808892869345328) (lf 1925283) (lf 1925283))) (node (node (lf 7379454317793767399558) (lf 3211569) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318121808009) (lf 98967321215016) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062970471896088716) (lf 7010429357724455305228) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 128108474212521)) (node (node (lf 44533509398541) (lf 3309923) (lf 44533509398541) (lf 44533509398541)) (node (lf 11476983951) (lf 116009483362340) (lf 11476983951) (lf 11476983951)) (node (lf 64327672045589) (lf 90169885884436) (lf 64327672045589) (lf 64327672045589)) (lf 16040911055)) (node (node (lf 204823) (lf 139651063988252) (lf 204823) (lf 204823)) (node (lf 103915996881045) (lf 1098994318561935396) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810587) (lf 1098982773421408318) (lf 1810587) (lf 1810587)) (lf 9298262528114529304756))) (node (node (node (lf 13221666949) (lf 3211535) (lf 13221666949) (lf 13221666949)) (node (lf 1368227) (lf 94568200896536) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485861384) (lf 103364831543304) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906709733) (lf 8707800048277673082928) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3522875) (lf 1155085) (lf 1155085)) (node (lf 11611234443) (lf 123156845821996) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125297862) (lf 90169349013516) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16040943819)) (node (node (lf 88520417976457) (lf 3375473) (lf 88520417976457) (lf 88520417976457)) (node (lf 26941055115281) (lf 1044951121422778380) (lf 26941055115281) (lf 26941055115281)) (node (lf 778311) (lf 127553281785876) (lf 778311) (lf 778311)) (lf 13577312605488242360368)) (node (node (lf 1261056275853262856) (lf 13422362659) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12080971928) (lf 1044951123838697520) (lf 12080971928) (lf 12080971928)) (node (lf 8389369885) (lf 846770199440212004) (lf 8389369885) (lf 8389369885)) (lf 2056315))) (node (node (node (lf 13355835527) (lf 3522841) (lf 13355835527) (lf 13355835527)) (node (lf 8412526040113757855906) (lf 12080021532) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7969930299079227113608) (lf 846770197561163784) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986798631) (lf 134152364916786) (lf 7986798631) (lf 7986798631))) (node (node (lf 11610988677) (lf 3408207) (lf 11610988677) (lf 11610988677)) (node (lf 97318390292621) (lf 15033172026) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502259728) (lf 9002866868873060663308) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 16175177957)) (node (node (lf 3422724115) (lf 3416479) (lf 3422724115) (lf 3422724115)) (node (lf 97318390276241) (lf 950356288330924052) (lf 97318390276241) (lf 97318390276241)) (node (lf 2023575) (lf 792724804620124198) (lf 2023575) (lf 2023575)) (lf 1085497268139327664)) (node (node (lf 1269787) (lf 16107044899) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 130856045215854) (lf 4228341791) (lf 4228341791)) (node (lf 12986944728738600517712) (lf 8560226089090658467876) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1711436585663037532)))) (node (node (node (node (lf 1204359) (lf 1148555360443547838) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777367054) (lf 83572547584016) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111478853765) (lf 15570985064) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 846773498377797674) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261111943) (lf 3211559) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727649128457) (lf 1134993975837933598) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027366541) (lf 9002866866674037407752) (lf 14027366541) (lf 14027366541)) (node (lf 13282160193960348811304) (lf 8707908152260916215888) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 13892706439) (lf 3539291) (lf 13892706439) (lf 13892706439)) (node (lf 8707709976289488437388) (lf 138552693194836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132505178546321) (lf 936852086116188174) (lf 132505178546321) (lf 132505178546321)) (lf 16175194347)) (node (node (lf 99516071190661) (lf 1144021517937393688) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170917) (lf 134154579869812) (lf 12148170917) (lf 12148170917)) (node (lf 761883) (lf 11812470832) (lf 761883) (lf 761883)) (lf 139104664576181))) (node (node (node (lf 4630618117) (lf 3424519) (lf 4630618117) (lf 4630618117)) (node (lf 123705863905425) (lf 113259361976336) (lf 123705863905425) (lf 123705863905425)) (node (lf 15503777927) (lf 846754804398145544) (lf 15503777927) (lf 15503777927)) (node (lf 8929278100447367282850) (lf 1071960077219250224) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885787659) (lf 3162419) (lf 2885787659) (lf 2885787659)) (node (lf 128104447385737) (lf 113260972589096) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028331806735) (lf 765699906978791436) (lf 61028331806735) (lf 61028331806735)) (lf 15638012073)) (node (node (lf 10035389090457605750792) (lf 3228009) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16040419471) (lf 950349690455752712) (lf 16040419471) (lf 16040419471)) (node (lf 121510330671253) (lf 846773496901402644) (lf 121510330671253) (lf 121510330671253)) (lf 62129856946281)) (node (node (lf 188423) (lf 11275624488) (lf 188423) (lf 188423)) (node (lf 9002857884217955877012) (lf 950367284655325222) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728715) (lf 1062963872007028816) (lf 1728715) (lf 1728715)) (lf 974951))) (node (node (node (lf 1006706695) (lf 3375377) (lf 1006706695) (lf 1006706695)) (node (lf 29140078370853) (lf 109961363914776) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035271) (lf 10738532360) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443613413) (lf 8781695110963702595632) (lf 16443613413) (lf 16443613413))) (node (node (lf 80999653353768227677749252) (lf 3195205) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 12080070708) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092016033906830) (lf 93467883945996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9224444023324234301610)) (node (node (lf 114910844559501) (lf 3506545) (lf 114910844559501) (lf 114910844559501)) (node (lf 1369121227708629008) (lf 116009215311886) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 103367511432038938879508502) (lf 765702107344224292) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 132507192107185)) (node (node (lf 88520954929289) (lf 13825064995) (lf 88520954929289) (lf 88520954929289)) (node (lf 32439015923739) (lf 14966718512) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810645) (lf 846774597486788644) (lf 1810645) (lf 1810645)) (lf 17114833147))) (node (node (node (lf 1122313) (lf 3473693) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 14227767324) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443753096) (lf 7674638242969750470664) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257863) (lf 1044942878306795588) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789811215) (lf 3539279) (lf 43432789811215) (lf 43432789811215)) (node (lf 130303739125925) (lf 1135020364117164090) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174948559) (lf 129751768203276) (lf 16174948559) (lf 16174948559)) (lf 16980484325)) (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (node (lf 1080961228892078224) (lf 1044951121959649300) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5973385241) (lf 11141382182) (lf 5973385241) (lf 5973385241)) (lf 16577880243)) (node (node (lf 3959660571) (lf 16912769148) (lf 3959660571) (lf 3959660571)) (node (lf 17114325151) (lf 1540191) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457315920) (lf 130852890460196) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 139104664395965)))) (node (node (node (node (lf 1335435) (lf 3162371) (lf 1335435) (lf 1335435)) (node (lf 105014166282395) (lf 86871082516496) (lf 105014166282395) (lf 105014166282395)) (node (lf 1630279) (lf 1099009165123027054) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1044938479052324906) (lf 1876163) (lf 1876163))) (node (node (lf 92919001391241) (lf 3162411) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447402149) (lf 123155906297886) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906611397) (lf 129751499767816) (lf 15906611397) (lf 15906611397)) (node (lf 132506789404841) (lf 129756331606096) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9346855575561) (lf 3440993) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040468651) (lf 139653010145376) (lf 16040468651) (lf 16040468651)) (node (lf 696403) (lf 738678309751390228) (lf 696403) (lf 696403)) (lf 140203907735759)) (node (node (lf 810731505810817156) (lf 1335324) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996995733) (lf 116011094540324) (lf 103915996995733) (lf 103915996995733)) (node (lf 1007691) (lf 11946688562) (lf 1007691) (lf 1007691)) (lf 16980549813))) (node (node (node (lf 9463472261) (lf 3293449) (lf 9463472261) (lf 9463472261)) (node (lf 123156108132496) (lf 138548129792016) (lf 123156108132496) (lf 123156108132496)) (node (lf 57729796874309) (lf 7010429355525432049672) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 8707718983484380266544) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 3326259) (lf 9597722763) (lf 9597722763)) (node (lf 15637749897) (lf 138549740404776) (lf 15637749897) (lf 15637749897)) (node (lf 100949364644900102929465414) (lf 882793497290637324) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7315742763)) (node (node (lf 97316511015053) (lf 3195245) (lf 97316511015053) (lf 97316511015053)) (node (lf 16040583311) (lf 1044951121154342920) (lf 16040583311) (lf 16040583311)) (node (lf 9003002018649834406036) (lf 7010564470111323176980) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 62129856913457)) (node (node (lf 10671546515) (lf 12080021539) (lf 10671546515) (lf 10671546515)) (node (lf 7986372647) (lf 1098994318696153126) (lf 7986372647) (lf 7986372647)) (node (lf 1663131) (lf 15839002732) (lf 1663131) (lf 1663131)) (lf 17114783987))) (node (node (node (lf 4765048839) (lf 3522833) (lf 4765048839) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 131951596797976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455598217) (lf 7231862342004387381256) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 130853695766576) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887652997285959254020) (lf 3342661) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926403964965) (lf 123157382692916) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523123217) (lf 7010564465713276665868) (lf 44535523123217) (lf 44535523123217)) (lf 68727060930605)) (node (node (lf 114910844690577) (lf 3309941) (lf 114910844690577) (lf 114910844690577)) (node (lf 1369155862660448272) (lf 116011094360078) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 2023641) (lf 855774099891798052) (lf 2023641) (lf 2023641)) (lf 132507057856689)) (node (node (lf 10805780629) (lf 14227767331) (lf 10805780629) (lf 10805780629)) (node (lf 11585104749883086422042) (lf 104466221785150) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 778319) (lf 936852087592583204) (lf 778319) (lf 778319)) (lf 17114816747))) (node (node (node (lf 40134926016521) (lf 3408159) (lf 40134926016521) (lf 40134926016521)) (node (lf 15503515783) (lf 17046683676) (lf 15503515783) (lf 15503515783)) (node (lf 12175328513094792527882) (lf 7010564463514253410312) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911015) (lf 1071971073140834384) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961593097067841052678) (lf 3391829) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 97318390243469) (lf 116561655005256) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858284177) (lf 792721504877281294) (lf 114912858284177) (lf 114912858284177)) (lf 1957999)) (node (node (lf 46731190509587) (lf 3441023) (lf 46731190509587) (lf 46731190509587)) (node (lf 92487031319405306755432466) (lf 116009483894820) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15101272277) (lf 882798996190953514) (lf 15101272277) (lf 15101272277)) (lf 68727329415253)) (node (node (lf 86871821664394) (lf 17047249022) (lf 86871821664394) (lf 86871821664394)) (node (lf 1614019) (lf 1071972722542493758) (lf 1614019) (lf 1614019)) (node (lf 8302034753247350751392) (lf 8560081975002093977638) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1139548160517701820))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544902398014) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1279072873654468620) (lf 1008922877850550356) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 11953940559313576148996) (lf 1044951125986181200) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 876645) (lf 1044938478783889446) (lf 876645) (lf 876645))) (node (node (lf 79791760605869319544422404) (lf 3178789) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 1008919572671741980) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027415749) (lf 936852085713534984) (lf 14027415749) (lf 14027415749)) (node (lf 62129454243913) (lf 1071986466303623276) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 113809185431687) (lf 3424599) (lf 113809185431687) (lf 113809185431687)) (node (lf 130304812884133) (lf 116562057658446) (lf 130304812884133) (lf 130304812884133)) (node (lf 16174948553) (lf 846767998940528654) (lf 16174948553) (lf 16174948553)) (lf 69826438324303)) (node (node (lf 46732801155093) (lf 13087408144) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 14966816928) (lf 1482805) (lf 1482805)) (node (lf 1843417) (lf 103365905481776) (lf 1843417) (lf 1843417)) (lf 68727329169461))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 8191210140627843104918) (lf 94567664025616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5302181895) (lf 720652915320127496) (lf 5302181895) (lf 5302181895)) (node (lf 1892515) (lf 134151828045866) (lf 1892515) (lf 1892515))) (node (node (lf 7379382255801213173892) (lf 3326251) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637749927) (lf 9371900839435329765406) (lf 15637749927) (lf 15637749927)) (node (lf 990906280788394124) (lf 7674485122781442850828) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 132506789388457) (lf 130857722298476) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 44533509398543) (lf 3162467) (lf 44533509398543) (lf 44533509398543)) (node (lf 16040583345) (lf 9298239990318203011150) (lf 16040583345) (lf 16040583345)) (node (lf 1744981) (lf 10738630676) (lf 1744981) (lf 1744981)) (lf 16040943823)) (node (node (lf 954862087250813060) (lf 123158389325852) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12148056213) (lf 1044951123033391140) (lf 12148056213) (lf 12148056213)) (node (lf 1810643) (lf 134153036365940) (lf 1810643) (lf 1810643)) (lf 139104664461493))) (node (node (node (lf 11074117765) (lf 3293453) (lf 11074117765) (lf 11074117765)) (node (lf 352291) (lf 900803493189877784) (lf 352291) (lf 352291)) (node (lf 99135164195684672269221896) (lf 747685508200841224) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 8560172052492199690288) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476885643) (lf 3359035) (lf 11476885643) (lf 11476885643)) (node (lf 10994736873683535806474) (lf 109962706092076) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912858267791) (lf 10738565132) (lf 114912858267791) (lf 114912858267791)) (lf 15906726091)) (node (node (lf 97317584773263) (lf 3244399) (lf 97317584773263) (lf 97317584773263)) (node (lf 1071961176731336846) (lf 116009215295500) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 974937) (lf 9002866873271107174420) (lf 974937) (lf 974937)) (lf 62129454063665)) (node (node (lf 10330573011789929414664) (lf 1335354) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1482921) (lf 116011094638640) (lf 1482921) (lf 1482921)) (node (lf 6510321693) (lf 7674593222366639472676) (lf 6510321693) (lf 6510321693)) (lf 2007257))) (node (node (node (lf 13355786375) (lf 3408153) (lf 13355786375) (lf 13355786375)) (node (lf 125906229502117) (lf 11543085084) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035209) (lf 846767998537875464) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 9002866889763781591090) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743109) (lf 3244363) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403915789) (lf 13422362682) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750363153) (lf 1062952875548573708) (lf 53331750363153) (lf 53331750363153)) (lf 16980484331)) (node (node (lf 7674638256168252850312) (lf 3219847) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11879653521) (lf 116009215361044) (lf 11879653521) (lf 11879653521)) (node (lf 1827015) (lf 1071946882005975076) (lf 1827015) (lf 1827015)) (lf 8892402629997261095088)) (node (node (lf 14563942553) (lf 15033720928) (lf 14563942553) (lf 14563942553)) (node (lf 16912982188) (lf 127557510332520) (lf 16912982188) (lf 16912982188)) (node (lf 2089183) (lf 12617809956) (lf 2089183) (lf 2089183)) (lf 1711436586065756252)))) (node (node (node (node (lf 1335429) (lf 140204578889967) (lf 1335429) (lf 1335429)) (node (lf 10551960965571011592206) (lf 1135030264486920288) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15369576645) (lf 1062977069569114216) (lf 15369576645) (lf 15369576645)) (node (lf 942183) (lf 8560226090190170095654) (lf 942183) (lf 942183))) (node (node (lf 92918464454791) (lf 3309861) (lf 92918464454791) (lf 92918464454791)) (node (lf 26940786647049) (lf 94568603549726) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906463885) (lf 12617580552) (lf 15906463885) (lf 15906463885)) (node (lf 13282160193960349040680) (lf 127556100358206) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10671480971) (lf 3391835) (lf 10671480971) (lf 10671480971)) (node (lf 8707655931444491223180) (lf 139651802185806) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16174948497) (lf 96766553096206) (lf 16174948497) (lf 16174948497)) (lf 13503584176538450182222)) (node (node (lf 99516071190675) (lf 13087473688) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987297813) (lf 127557510103144) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777817) (lf 1044931881311469616) (lf 1777817) (lf 1777817)) (lf 16980549875))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 88521357598865) (lf 9664151568) (lf 88521357598865) (lf 88521357598865)) (node (lf 13490512007) (lf 76974940848136) (lf 13490512007) (lf 13490512007)) (node (lf 1990851) (lf 936852088397889584) (lf 1990851) (lf 1990851))) (node (node (lf 7379454317793767399556) (lf 3244337) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104984289445) (lf 7822230227550390878248) (lf 128104984289445) (lf 128104984289445)) (node (lf 1062970472298741900) (lf 81373255860236) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 16175145161)) (node (node (lf 44533509398537) (lf 3342691) (lf 44533509398537) (lf 44533509398537)) (node (lf 16040419495) (lf 950337595827666952) (lf 16040419495) (lf 16040419495)) (node (lf 64327135043605) (lf 846767999343181844) (lf 64327135043605) (lf 64327135043605)) (lf 17114718415)) (node (node (lf 2080563219) (lf 10940039198) (lf 2080563219) (lf 2080563219)) (node (lf 134702859460773) (lf 14161313828) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827019) (lf 12751994942) (lf 1827019) (lf 1827019)) (lf 2023543))) (node (node (node (lf 13221798021) (lf 3244303) (lf 13221798021) (lf 13221798021)) (node (lf 1400995) (lf 7379472332187444281368) (lf 1400995) (lf 1400995)) (node (lf 114912455614661) (lf 855771899257929736) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 8781587024572645507120) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944059559947) (lf 3350935) (lf 15944059559947) (lf 15944059559947)) (node (lf 15772000427) (lf 131952938975276) (lf 15772000427) (lf 15772000427)) (node (lf 8191291231262545068174) (lf 846767998806310924) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16040943787)) (node (node (lf 97316510998665) (lf 3408241) (lf 97316510998665) (lf 97316510998665)) (node (lf 62125695672361) (lf 1098994316951322636) (lf 62125695672361) (lf 62125695672361)) (node (lf 974919) (lf 129752305074196) (lf 974919) (lf 974919)) (lf 13577312604388730732592)) (node (node (lf 1261056275853246472) (lf 13423108168) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 34638576115755) (lf 1062965522348212272) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305045) (lf 846773497975144484) (lf 15101305045) (lf 15101305045)) (lf 8523849851))) (node (node (node (lf 11208417415) (lf 3375389) (lf 11208417415) (lf 11208417415)) (node (lf 8412490009117514285188) (lf 475164) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560226109437932765320) (lf 846773496096096264) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6912794663) (lf 936853188714823742) (lf 6912794663) (lf 6912794663))) (node (node (lf 774698310208405636) (lf 3440975) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304007577771) (lf 16107044922) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396716465226540187664) (lf 107761535320076) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 16980517101)) (node (node (lf 10134659219) (lf 3441021) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833321) (lf 116011094409236) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002143725928598) (lf 801732003874881574) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1990771)) (node (node (lf 2080612379) (lf 16107462768) (lf 2080612379) (lf 2080612379)) (node (lf 8523341883) (lf 134154580099188) (lf 8523341883) (lf 8523341883)) (node (lf 12986944728738600517712) (lf 114360215797796) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 139105067245805)))) (node (node (node (node (lf 1335431) (lf 1148555359906676926) (lf 1335431) (lf 1335431)) (node (lf 86441664369572064459407374) (lf 756683904920027152) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15369674949) (lf 1071986467847127148) (lf 15369674949) (lf 15369674949)) (node (lf 1892581) (lf 97867943788586) (lf 1892581) (lf 1892581))) (node (node (lf 84122371432581) (lf 3227943) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318121824421) (lf 109961766567966) (lf 97318121824421) (lf 97318121824421)) (node (lf 15906611409) (lf 104462731952136) (lf 15906611409) (lf 15906611409)) (node (lf 13282160193960214593576) (lf 8781695128555888640080) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 13892837519) (lf 3318163) (lf 13892837519) (lf 13892837519)) (node (lf 11879669927) (lf 139652204838996) (lf 11879669927) (lf 11879669927)) (node (lf 132506252353681) (lf 1044938477173276686) (lf 132506252353681) (lf 132506252353681)) (lf 140203907735783)) (node (node (lf 117108257235077) (lf 107212987154460) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170901) (lf 1826976) (lf 12148170901) (lf 12148170901)) (node (lf 680011) (lf 103366039699506) (lf 680011) (lf 680011)) (lf 134706483601589))) (node (node (node (lf 2483200005) (lf 3178761) (lf 2483200005) (lf 2483200005)) (node (lf 88521290481808) (lf 116557896908816) (lf 88521290481808) (lf 88521290481808)) (node (lf 8486430125394151096454) (lf 78074452492296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 1098981674983522352) (lf 1876069) (lf 1876069))) (node (node (lf 2885804043) (lf 3227955) (lf 2885804043) (lf 2885804043)) (node (lf 11879653513) (lf 116559507521576) (lf 11879653513) (lf 11879653513)) (node (lf 61028197556295) (lf 792721504743063564) (lf 61028197556295) (lf 61028197556295)) (lf 8855486620552901755048)) (node (node (lf 10035389090457605734408) (lf 3309929) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12819161231) (lf 950350789967396872) (lf 12819161231) (lf 12819161231)) (node (lf 134704470204565) (lf 7010555462912068419604) (lf 134704470204565) (lf 134704470204565)) (lf 62129856946257)) (node (node (lf 10268893331) (lf 13087604776) (lf 10268893331) (lf 10268893331)) (node (lf 4228276263) (lf 1044951123167608870) (lf 4228276263) (lf 4228276263)) (node (lf 2056403) (lf 13959954512) (lf 2056403) (lf 2056403)) (lf 2023667))) (node (node (node (lf 2617319431) (lf 3408145) (lf 2617319431) (lf 2617319431)) (node (lf 55528357437477) (lf 113259898847256) (lf 55528357437477) (lf 55528357437477)) (node (lf 128106595147913) (lf 6125057697579801018376) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676933) (lf 127555160834096) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887580933094851559428) (lf 3227973) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941055131661) (lf 109963242962996) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 846773496364531724) (lf 1712209) (lf 1712209)) (lf 1941613)) (node (node (lf 97317584773257) (lf 3178869) (lf 97317584773257) (lf 97317584773257)) (node (lf 1369155862660481064) (lf 950349690858405902) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1777875) (lf 792723705108496420) (lf 1777875) (lf 1777875)) (lf 132507192074449)) (node (node (lf 10805780631) (lf 13825761358) (lf 10805780631) (lf 10805780631)) (node (lf 67623924949035) (lf 116011094655026) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353237) (lf 7010564478907416199204) (lf 16980353237) (lf 16980353237)) (lf 16980599027))) (node (node (node (lf 40133315338247) (lf 3490077) (lf 40133315338247) (lf 40133315338247)) (node (lf 10847144904496058220550) (lf 15033171996) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663051) (lf 8560081958509419560968) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 13154877508) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961376916589078724614) (lf 3244369) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130304812884139) (lf 1144037459110920250) (lf 130304812884139) (lf 130304812884139)) (node (lf 14027448465) (lf 134149814779916) (lf 14027448465) (lf 14027448465)) (lf 15906676909)) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 1071972719723921428) (lf 3959857203) (lf 3959857203)) (node (lf 6510288969) (lf 792727003643379754) (lf 6510288969) (lf 6510288969)) (lf 16846315699)) (node (node (lf 3959676955) (lf 16913031292) (lf 3959676955) (lf 3959676955)) (node (lf 17047216286) (lf 1827004) (lf 17047216286) (lf 17047216286)) (node (lf 123709890896033) (lf 134151425392676) (lf 123709890896033) (lf 123709890896033)) (lf 1139548161054703836)))) (node (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 88521357582479) (lf 9297870661063897497616) (lf 88521357582479) (lf 88521357582479)) (node (lf 5302198343) (lf 15973638254) (lf 5302198343) (lf 5302198343)) (node (lf 1876131) (lf 1062952877561839658) (lf 1876131) (lf 1876131))) (node (node (lf 110511187435657) (lf 3195179) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879653543) (lf 131951999451166) (lf 11879653543) (lf 11879653543)) (node (lf 14832672909) (lf 130851011411976) (lf 14832672909) (lf 14832672909)) (node (lf 15638257865) (lf 130855843250256) (lf 15638257865) (lf 15638257865))) (node (node (lf 26939175854093) (lf 3473761) (lf 26939175854093) (lf 26939175854093)) (node (lf 12819243175) (lf 138554572243056) (lf 12819243175) (lf 12819243175)) (node (lf 1745107) (lf 765699907515662356) (lf 1745107) (lf 1745107)) (lf 17114734831)) (node (node (lf 954846693886673028) (lf 1597468) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 99517816152213) (lf 122608164306980) (lf 99517816152213) (lf 99517816152213)) (node (lf 614427) (lf 107764757299268) (lf 614427) (lf 614427)) (lf 16443547861))) (node (node (node (lf 10000343173) (lf 3326217) (lf 10000343173) (lf 10000343173)) (node (lf 1008894837821472912) (lf 139647641436176) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535120437257) (lf 7674512142180183867400) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 8781505959779352690736) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403029131) (lf 3424565) (lf 10403029131) (lf 10403029131)) (node (lf 8560081976655523119240) (lf 139649252048936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100948774286038799349235726) (lf 936836692819181580) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7449960491)) (node (node (lf 114908697059469) (lf 3244397) (lf 114908697059469) (lf 114908697059469)) (node (lf 855780697633505422) (lf 1062965519663857672) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 9002984002601856041108) (lf 97866467393556) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 62129856716849)) (node (node (lf 10671546503) (lf 12080930868) (lf 10671546503) (lf 10671546503)) (node (lf 4228177943) (lf 14161330214) (lf 4228177943) (lf 4228177943)) (node (lf 2056347) (lf 15973220462) (lf 2056347) (lf 2056347)) (lf 17114783975))) (node (node (node (lf 79187223900077411688054791) (lf 3227925) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 88255274414891845003001860) (lf 138548666662936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107668906181) (lf 8560027915313891016712) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 134152230699056) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887652997286160605188) (lf 3375433) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 59926403964941) (lf 131953475846196) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192783) (lf 97865930522636) (lf 62128917192783) (lf 62128917192783)) (lf 13429734148749317144620)) (node (node (lf 6493974569610265067656) (lf 3342709) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11216124826914660876304) (lf 950363984509779982) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1777815) (lf 882795697656070180) (lf 1777815) (lf 1777815)) (lf 132507057660081)) (node (node (lf 10268876937) (lf 14228414548) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124557991190806554) (lf 116011228954686) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1040479) (lf 1044938478649671716) (lf 1040479) (lf 1040479)) (lf 1144052860663513322))) (node (node (node (lf 40134926082057) (lf 3440927) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035920284480454790) (lf 927851479636181020) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1695947) (lf 8560090965708674318344) (lf 1695947) (lf 1695947)) (node (lf 16577781927) (lf 13960183888) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365067) (lf 3424597) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304007577765) (lf 123158724870216) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353743) (lf 103364831592462) (lf 132506252353743) (lf 132506252353743)) (lf 69826572574827)) (node (node (lf 46732801122323) (lf 3473791) (lf 46732801122323) (lf 46732801122323)) (node (lf 98968060313746) (lf 122606553661476) (lf 98968060313746) (lf 98968060313746)) (node (lf 14564368585) (lf 1044928582776586282) (lf 14564368585) (lf 14564368585)) (lf 68727329415221)) (node (node (lf 51129237020685) (lf 1080973874818842696) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630403) (lf 1098994320306765886) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764448) (lf 96768163708966) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 9335178535360133824700))))))
set_option maxRecDepth 524288 in
private def p35619 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17b62bb84e50bd9409e0858ec6a04b19dc35b502380f6326a810c7d70ff5407e28184d2a03b174480dc50b0bf5404635290110c6940660c18204a02f06b40e350158bc6161c7c8501380f6071a808c6e30fb21fda807c65304d93d8e1028f6312ed3fd63e78ff51d5940362bb84e70bdd402e2eb853ca013043476350078b8e3e7a802c10904813d4e28f8f52a0073e7c0d58925042222164688884a003174428685fc9fff16fc3fd4ffd8b8e15e47cf81c91ff724747fcc96310d13fde3dd87b70c693fd675d8fa092d725b44b587e89fe71554432897912093fc62738db69f673ecc43d4fef8fba1f6c31a4fed8a461f6c3bc4feb8216133a7f4c51f0baa14f27f3c51f0a7914e620685389fcb13dc23f84a69fc7193437d4fe188ee12b27efc0cd040d3f7628f85389243248c4904fdb82e60dfa7ecc1ad03913f5e0fa82049fab08147e9cf6f10cd3d9e0f781ab1ece08427e8cebf03913f3e2f383f50e3e2062057c1bf085e15ba056c0ad001202ba7e6c5d30ff53de63528f789e7319c43268f389f9703c409a4fc986ee39927e3c7910f3e3f16392872b0c693f0e3c987a10c693f0638f88129f731ee42f3878f0f321f547dc4fbf830a3dfe28e8f7e9f7b193c3d648839d5a0ddc4418eb91246232a7ddc7d10fcd3ee64098fb78e221c5c31a4fb58bb63abc48c897910f63ab27c2c5df1f093ece4bc89189f0b17c448c897910f625dc7c24f9d8bc63e727d8c1fb01fe08927d7c3771d713e262ba851d1f113eb67c385329f5714742ba81ab030e0724432886712f225b443d88fd042216542994fa38b863e8a7d4c9191f4f25e44bb4fa58bb21bbc3fe4fa3830e3e3a7d0c5df0f660fcc4034f9f8af217c27cec5810b9e17fa7cdc1f70fa217840d9837707da0f64464896d10fa08427ccc5e31f013e5e4b6896a9f2b25bc47f85329f27246c75749019202248c4b987e69f2317442ff48ff92c623fa7c7c51d0ae214cc76a8eae9f1b25ac7c5c96d12f53e2629981c91f0f23f44b688669f0b08442a988069f0723f44b6887c9f03161c7b64f7f8a6623fc4b1887304093df633888129ef71f9c2f88ecd9d9a25aa7bcc7b90bce1a6431a87dd0e22204a7bbc77b0fcd3dd63c787990c693dce49188829ee33b3c1024f6f92da21c27b6c5d30bfd3dae2f387b910293da63e787e69ecf08147b2c87b1ec725e44374ee98bc63ba27b0c1fb044d097601d825c9ebf1754206853a912702144498965106d3d76340867f0add257e126868112bd3d6e16786349eb322d44434f57827a03ba7a8c6c901820be41684f0d86aa3c344444f4184a21dd47a0827e913f1afc7aa425b80b6090c44f82770c0a183412d8f511ea9227e1218893112a25944b38887113e096c3038f5480d301a42b74ee18ab615747704f55816e0b1a7a9c5cf0a79102e1fc840a9ea33bec44348db922e236a7a7cf0b110d3d36022819c9e971af43704f4985da0b427a3c42f00493d1605a80dc9e870fe429784089e8300541c24ccb84a2332a79fc0b3023e035279ec57f0add3cee026853703493ce63a886b692bf01c413f482f905e257a49ac96112693cde36186fa9087259c4214f358bb21fea799c8a1104a3b9a40ec81d000d3cc608f83549e5f224c4b28f2d91560d52410c821000d3cae32c86fa9e53199439e868e92b32564793c961127d3c96781835c9e470fe4323852f08153c86125804b075a09ca78fc85f12c2211278ec57f0a79257624e848b0b8122d64b288b490db0734419c83310d920ae2dd84aa900320ac4ae47f98ff216ac4004f1b8ce21ada78cc3f908161e2c78bc8d912b725244ad4f159e1a24f2789c8d9104f209c4ad87889e23092c023830504d5207e35e8247103d227644e896511a53c3e4218f0d92ce22b240fc0b50dbe24ec40f889d058d250e41789429e1725944494f098496013c32f8270912f24ec36f4825904a225a497c615105e24ba783c3ff00da132c33d84368d8f1b1436385c09e0b0d5c781c89312ca22aa780c8951dff259c44f48b9904e22e277ecefb1081218e1fe804f0cbe106a415c82b10c53bee4b2889c895f014c13f44a9895e16a42544ef9890612aa77bc0dd1deb2504423c917108d3bce4228ef192c2235a777c24b009e197c1374eed927e222e4b0888a8da7191401b826081931b4c06482d09257209449586149dd71b7c44e896512753ba62e7857d0bf93b9e123805b04ed3b964bc887a9dc7015c33382769dc3178c2fc88130b761332471c95311c53b7e2f1851f0afa15ba62fc28b0506317a76ec5e30b0e17fa76dc5e309e611fc2674ec58bca3b1276cc0c105da03ba228c45f08a215ba76bc6cb0e611b36759822d08eb07ec012446f88ea156c23746cb8d9a1b2c2e04ed592361a5e4b688fc8d2b1a5c30286949da707ec0654ed18b8e080c2f78ecf90e23b364b6891a9d97121426a4ec99abe0aac6c548f399620aac65b4831906223ca763c5e5085611fc27884ce9d8b10ac2694ec38bc614142e885fa9d8311fc2524ebf90f625e44324ebd900e3aee441892313013ae60fa83d89d6f031c1684eb58cca1afc3864eb3837a07e411646e78dce1bd431a4eb18e761cdc7404eaf8bb615c42e185f09d5b06cc1084eab8af217b2061c0bf01861702665c17307053176121825c985b3174019802d18593176665802918b9) (ReplayFast.packedGroup 6 0x2b12878c1e3155608bc513807d191d43be43483c907d236a2441c1ef0fa20fb444150e9a07e21f27d8c5e91f61439603a840308d93e563c38f9490e3178c2e885050bf917c643885f120cf162c76145f195962b342f88a4d1f3f0614793c5db20cd17c6566886915a217c456548fd8dbe235e79388d68be343a42b885cd0bb617c448d896d11fa1474299878721c921c6565886915a217345558ac710e2163c2c38a4d159a061403f85db1f3d42f62e68fd690e32b2c43890bd203a293e2e88acf0bc62aac2fd850d144e0dd41a98a4ea17b2b2c4388ac70ae621a456890bd04622a3c0f783c9158643763c390dca17b2b2c7c888709feb07bc7fa4f958a3a17347ca4f918bc63e4280ec5e3203921c65638acd10e22aac03f81850bb621a456885cd1f3f42f47cf4445883e08142978444a1db07bc10250eb8ca61ada438ca4d159a176c563857310d22b442e685f1123625b44388ac503ea0814874c18b21c9439e3e785cd0fcd3dee2ed8f7a9f2b1f9c0c58f94a1cb0f2456150078bb6401a871c5051dd1438607f90df8206009286ec5cd211d436e2ed85f0a1b33f540e250d792da21c410550d586d60902869c47f0ba213cc25250d187460f32867c5e103560842866c5cb030a3f5a865c4d92139403e125900ea19305e40e250c782f23f9a860c7d90fae18d285fc4f7094923864b188e0a17b3fec0e250b98c6a3dd43db87caa15725b40bc88711fad426e4928fd710f3234443c50938ba640d2846c1b9045e027c0f5508183de420a831c7d518e13ab63ea8eac9f830e8c1f1497792f2177c4bb88069edb178c7b64ead8bce1c7c8554c718bce3f0245bc50f216921ee4b088b690d321a456685871d8621ec4348acd0bc6161c2e98c71149a2aac563807f1d5a1f543dc88131f5a1fdc3e5864d1e353ab65558ac718e22b147568ad2a0373fe40e24ead949a15ec0d690632182219243dc869159a161c80d486995562b146388ead159e420456987d5149a07d48468ac70af2171c2ed81ad20c62194434897912c621ec48e90931d562a3c26f84eb1592409c513508d8af2171c2ed807f09ca1a2c755891d12c62384434844b0aa2418a840ca4d2017176c86290069d5b2b147568ad31f031f547bfc5e70f723f02756c7d3149a15e42e385db07de1ecc0d6906310ca21a44bc896312ee24744068eab0dfa135c846836b144e40343778ac70d5e1d8a638cac503ea163c63887d51d5a2b342e98f810ef61e743cd8ac3159642e42e58ec31efe15cc5634f818ff60f241f14ead98e21f547b583f5151e176c3ea8f6b07d6163c56281f51d5a21ec4bc908098e342fc567858f15562b4c85e8acd0bc63e0411a8a2706ea0d4c7618ac700fa1a2c5628ad3214e2a3c1f885e31f0208d4513858f0ba617ec26b81f507ee31c484181db10f6402c4bc8acb0ae6426a862c919218325e44bb8f8b8fa6177c1f790c091933e2c46450c38b8e1f4c0fa83f11f0b3e142a485470f5543063d98806a17f163c4dc89bb218242fc80d8acca183163c2f387d50f723ee440987cb0ea20f241f187f8a17f2b4c85ec5c70b1e2b140fa83c9158642e4102886f12f2231c85dc7d307de3eba85cc1790316402c56550b78dde1fe285ac22f037217a41b5810902ce08940468097216707e423a50b1845e06e42f485ad02120892857c5e70e3a204c2b4810d203d3fae2f4842b09fa3faa856c10b159140a62c19028a1570fd440b50a981d20092298c51d0a61429e2f485d30b1208c42ff50a58bc617fc2fd8517046d428e03e8136a14301f463c501b8ba6178c80d509f8b96417284ec41f0895426e46f8855089604d420e841f01e23b6c564509982f2425e2c0900aa12b062c10250818b8e21bc48c8eaf1596147c3cd9080a12717848418ead15a60fac7b5509189ca137c5638ec71591423e0c58f7ea11b135c37787689053001c48b8828a11708f46d750898b8e07bc801c5e1200540a63d49028a10f193431a5085813e14540b350818bae4202841c5e107e63ab2840c20502f214f283fc91b12da21c4103507d9ede215a83dc8e310d52176468885c949f2aac0568a4f18f123ae4bc88ea949f01e403e8a4e839f00f407741c5839e15240e24fad8ef61e743cd8ac31596060c28e85cb0aea3eb40e750798f963fb47bc50718bce41c283bc5a10b260812805c51f201514e628f8538a0eb147c7af5073881e12a2838c71f102d25464a98950a0df1764836c6ef0fed41ae3dd86990f9541a635286eb0ec9419e0d68ffca0cb17643fb5063839207340bc8183030a01fc5618acb158e3c7628f85d70f523c72805c79b201540b62ba902ca053147c2eb9028a0c317643fe505f89f63b1282ec1850409416e28f9028a0b317340c1901920af3f4c0e44ebd87e21eae2ef8ebc8f2f1e5c3d58634a0ab066c0c98024a0a707d480c50518bae1ffa827c47f0b8141362de84aca057176c2e287cf2055412e43b892312e541262e5818503563e2275ecebd0421411e0bc8204a08b160c7f45043812e0234012504187820f64461c8c3207f25b446448c192f2230281ec725207140ee20f890592f224142aa50398f7a1efc31a50378b423e8281ac5e30a2216142fd503392fe23c64a988f0a0631bbc28784aaa05f01ec0e6502d830a07227fac5e107e63fd2815c8071f5217c2814c1990a79)) (q (ReplayFast.packedGroup 6 0x2b3484784d91592175423f90ff094e424429d80cd10ce05e486b50ff9f1e299c2f88ee9159a317c563908f09b22b2423f8aab149a01fc20c8c550156018403384cea1fb05e47f4508f9f1e299c2f88ee9159a2aac5268c5f158e01fc4348ad10b9a43e27c7ca4d18be2b1c555807f14ce21a456885cd1f1e135c8478517219343e4566508f9f1e293462f8ac70af62aac03f8a6710d22b442e685f1159e1a2c847840309ae17542869091215b2b347fc891d2225423e26b844d11c224742f7900d8a1a2b327c7ca4d18be2b1c53385f10b0221a45688f8f201a3d54566823b09b22b24085847f09a21bf438e8ad30f9e401c48c8fa71dc540367c78a4d18be2b1c2bd8aab00fe299c4348ad10b9a17c42c0900d0282055c7aa8acd222624744708ff9211e1a14225844d083a107c2018ac9212216a4267508f958e15ec03f876d211e1754848c581219214ea847cac70806111c20e841f0916133c564501f8f462b0a806c07f19353e3e5558a4d18be2b1c03f8a670be22b3c8068141029a3e3c26d84e515922b3476d85d508fe019c88384a69f1f299c62f8aab149a2b1c03f8acf0d1615ec4348ad10b9a17c42c08f55159a444c48e88e11ff2112c2268e7f0aa2100c1f481c70f463e3a80cc03f008614ea808c0670add40365638acf0be2160464d84e51e933d545664ed1882e3f7262fc5091e92299c2f88a4d1dd22b3476886af18be01d48038ffd923a3fe47dfc581219241d2768c5f11dd22b344348acf1f7e36dc567909102723b427dfcee9159a16046db84df15921034215846c9e9314247a44f8f82f214fa7a4ca670be216044dc89bb1e921abc7b381570ed61db43618f8f081a14e423587911f5710b431a4f8f8caa195c3e5856908d53d9e3578c5e9e93299c2f885811eaa21a47a4814d1da13d562e785fa9e932b3c53388690be216045558acd047642b487f8c5f0d523d2472881531da13d261478def04de09b477783a9009614fa78cc6d70fd13b8e3d988049da3175420685390952129c32a84810df5317e206846e92f31a64808496d8bba43f24b3c5cb211d25962ed8ffc92c717847b349618b963efa4a9c6471e3112be12684ae8d9b17a4366494b8bb63b424a4c5c31f1d25162f08faa927b173480c481f85be207a49cc5e5203d24b62ed900c84bb192c12e40af8bd202ba494c24f1e91249e1228f549247190c20549178512317a468c28d1dc51b4e12186d28427178410945f58bb617d21bec24906f909de1228276858f091c16342c3848e0b0a164c24705910b1612382c48597091c165440787f2101a204c3f9081110161fc840484c3090c13044bf8bba12fa299c51d0a6517ce2ed85f2900f177c40342178bc2085a107c5e1041d08562f082149013177c40448058bbe2012406c5df101913162ee84c48987177426144bd8bba12f2260c5dd0981097e121825e84b3090c12c48cd91a22332484c923121120d6491883490ef248c43b482392c2208a42fc96110bd20ee4b0883a921b259c486482192ce208246ac96711a922264b38888922b259c49e485b92a6216a473c96311cd017e4b1805e917f258c45f48e992da23a2454c96d1151241e4bc8906918f25e446348cf919e252a489c8cf127123ee46788fa91bb233c46e447d922e11f247cc91711f1214648b8850907b245c41e48619292218230ac9650c2920764b2881c922325944a2484b92ca212a30ac9270c29243e4968614921b24a430a45a3922a168a485c9110b45242648985a2920f24342d148e9921e168a2aac90b0aa9239e4838554906b24242aa447d91d211f2416c8e708f9017e41a805e800f20b400348239046001a75ec7d303ee3af22f6c5db0bd944560d982118bc20842889c5790bdf176c2f7511180360e0a887c399221b1dcc0ba83828a7315fc2ea8538a21706e4113480b8bbe202a7bec5e71ef940062f19000a11b163484650718faa41c27b0c5e91ec13f6e1288fda9e8319fc7a04f2380723c8a44fc247113d3b2e2f28eca84e7092c1394271849609c220dc3fd08351de629187789d6f093c75b41778a4a05da136c24b04d909be125826e84d7092c135427f849a09fa300c5e30c0117fe2f185fe8bfb178c2fe45fb8bc617ea2a0c51f0a8114ee28f853a8a7f147c29f44cf8bca133a301c5e30c0510de1ff843685a3093c16844d18bca1342266c5e50999134e2f284d289ab179426a481b8bce206a409c5e71025205e2f38816870b09441c2438384a20e0a1bfc25106fd0e061288380845717a411542258bd20892113c5e9044d08a62f48228902b179c40a48198bce2062438c58510e144263ea8f6a9fdb1ef47f64f51849e3d42064c24f01913ace2f48eb2a1f743ec5675107808602aa882c043094d08b62f4822ca20710b42b751018a5e072a87fc509193543f6107859f097d43ee26f9091021a2b22856c4df215a424287cc1ad1d5715e42ed81cd1ff63aaa87bc47f095543d64368924a1e7162c878c6af0f9543be01e80a49efb1efc7be48838dc640e229ec5f1110621a455583c907d214f45638ec38be21604761453d8b9e178c2c0851f0bfe17ec11a81dd03c6289c29e807d0a161f14644868b159d3d7e2f2842b0add220e43483c907d2220c2f885810a3e36a40ee8f5e91072b3456390ef10d22b441e48ac307d2176c8788a8f1106) (q (ReplayFast.packedGroup 6 0x4c456585f90bae29345338713144e2b3456784eb18be24742bc879b0a722b1c03d91788bf329343898a27159a2b3c2758ad10a222b1c03d8a670b8e446a288ca4d14ce2b3462f891b02622b2c29c877b1f2e3dbc5338acd0b8e2934848912882632b34561911714ce29340c285c70e26289c28886b10bf2216448e8c5f125a135c2708ac71592162c37785d908563b1c23f876d095611cc078834b019a01d40984ac394ce2934566857915a2445c8b98c5f12361a5c87191611585445e5668713144e2b3c275911690d31c4c513851109ae139c2708ac715921acc2068868a2f323847fc9142a2ef0fc486751758bbe06b43d98835130220128b9c4d70e26289c27384e1158e2b24215847f0e4213328b8c4bd206620128b7c1ab01ea071c8b6cff911dd446e88d8acca2c30f1c288514b883e03d48a588ee9f0f3e1c299514b91c2112a8a2c8e1088d438e2e481870f0e14ca86bc79b1fb93eb62dd84ac95a7010c05344138afe1e7c2098fdc8bf329342ba90e28bef2b4c8a591450bf217dc2888fad15961e6c7ee84930ff20f1c1f14fad949a451453390912296141456384f31592107c2ee857b0e26289c03d851d1f5a1ebc0d691509f5b45145338a4d2122452c2828ac709e62b2420f857b0e26289c03d8ad30bf2135c86b8fad10d61f2c4719160a2d301840534ad3a2d245148a58a4d14ce42442fc85f70a222b4c56583c7149a1c4c5138ac700f60fa46478d45203245ae053915f802a0672569d169158e29345338ad10af614448af8ad30f9e45aa8afd15f14ce29348b48ac70af62b4428887b907ea20543e6916b9f2a0f1c5615169a29614148a2516791e222028b2d0c10b81458e3e78804a2c31a14225515f8e2608da8aecfa711bd456e02280eea2b3120431a51578b3a20128aacee51f4e40de81b9082a2a71dec7f351519fe6071a8a7c6b90c721a448a6c6df122a24ca8a5cec32289452600d819ca28f00f425348ef90fe23bc4b651458e2609028a1c581212e1e6c0bc8fdd038e100c8a0c551088d431e3bd90c6a27f41ac89dd0c10ff544d624184a6a23743e452650fb883e12fa75fc117099d2a3e32a86fa9377174c4dc494b8b0e4002389c7130ba2252c26b89b98b0e17ea3cbc10d09a11c4e28890fb06e62b344a584d7149a446c56384d9159211fc89d8a67226a01d43898ad10dde1764255813922711c4e2e3847f0af226e44dd8ebf21b605e40c2818312322b2c5618ee5151e133c268855b08621c4c3cb8fe8951f03c40858a8f227b06ac0f7820ea26b171c2bc816701e2042c54781ab226944ee4a58acd22362b1c26c8ac908fe43ec26b823b021644e639084d0a237144487d8acd1296135c52680a10d6611bc201840d1596170c2bc8eaf12361a5c88d8530a26f171c89ad0db03de44ce48c8ee5041d43ee56690fb12953afe2e28579226603c40858a8f035607bc0e38ebf041d44ce26886fd0e3a2b4c3e790db123224747d38ff9100a154c0e351319f52436a897c6971236436a87fc5310d2e246c2f74831897a1d2441889549297252c28690fea25b06f4012512b8f9e201a87fcacd224643fa894d0770fcd43fe526857921fe4492893c3f5221144962bc85f4a24729345339091830a4244565512192de1f9a7fec9130d1d36de2bc8ffc9297252c6db511f88fe133288ec5870c05446e0c28a66a233167c25f4ed58bde3b542994177837a05da88bc511078e2b0c52685790b86061c87f85eea19320a448750ad8b9a3eea7c3cf87038d4036027865f04e53d263ea8812929740344a54c5f8b8e444a4a5ca67129642b462f8581149a06b47558f4898bf317c806d00d14ce252c8648a4d0af2441e2e3911321ff2474871cff921af3f6452650c9949a42462ea8f8e98bf299c4a590ad00ea14445268c5f158e15ec84850ad8b02171c7a45091929616047a48a4d035a4242527ca4f01b142464a58a67149a444c48e8ff90baa3e3c0e4508f88fe133a80fc6d70955317e2068c5e9f1f16040bc8183203e3f9a4a5cf8f1296299c5268acb030a172c2ba850d1ffa2b327c7cf8f1296299c5268acb030a172c2ba8ffda22624747fc90169297299c5268acb1296143456681ad0b96444c48e8ff920593efe24485c09297252c7c7cacd1d87161c562c5d10bf5252e5338a4d159606142ba8ec3019a252c0fa8ac49d87299c52681850aea172c889891b0d2e14c428880750806317c563844109521b5c5338a4d0b96444c48f89510bd608ec288810902c60d2c1b9874f159d317e35a846e949f208c42245f1911e211c06f451194ce17c42c08c5f144e293c28884d71dd22b3427384eb09c22b1c2068acf15921abc434c42b08d514465558a4d18be289c03c8a6710d22b442e685f11d863e3c2888ac70af6175428584f5159a2b24889841f123a23847fc844708064242288ca2700f214448644f8f949e2aac5268c5f144e01e4533886915a217342f88acf06ea0d4c62580ad21c642b47df4ec3949e2aac5268c5f144e01e4533886915a217342f88ee918a22b340568ffd2225293e62f82411f1e142c5338ec30be216045274f8f94ce17c47aac5811ea9317e7c78a670be2160462f8acd0b9e17fa62fca6710d229345558ad10b9a317c563807f211e135c87c508f9f1e2aac5268c5f158e01fc533886915a217342f885811dd2) (ReplayFast.packedGroup 6 0x35bc1438d9aa5174a2c6f3529b9bba0b6c6715285a5364a1466982dd19914a1616f9284a537339c6f082db1c3d4a6616f8e7aa52f0a1c1458dcea52b0104949c65904dd3b562b88ed4a5230f3c711528f90ba2492946c4f30bf54a2e67582db1c454a2632e826ca50f377467182e11c5d4a161738dcca507011c135528190ce3dbc1004df383ea259a6a8c38b1aa133366e98ccd05ca37ca93fc3cf1b093ade75b85c09b870a346e1527d855a09aa93dc1ad20af15e482b52799fba069293bc65904d949d602281a48417487c62e42018402165410552738b2217ba938c1231a0549be07881a9044949b60258540a4d7012c027853aa4d3470486d51f18a0e47c2933c597097949962e285eea4c70fac88a45e1910223c443f85e101ea107c4738597097d1446288887ca4c3100c226525d9fba49747f3525f9fce3f740b9925d809a067292dc3ed1ce146ce1f991b321011ace3598472a4b309ec34152579ee6420292aceb324aa08b436685bd0866133a92ac56b037e133c242c485004941d62bf9074a4a70114024853aa1c348f487042bf8c9a0afa870d0e124a348f41158229037e11d281cd0391031493e08081050049493604c808f0049480e0239202a4973fbc81ec815207a205a755c4e71d5549262bc90daa48f186c1c0524592262242921c4df12ed49062dd84a4a47f101c46a884c820f10cc08384cea43b028490e51139b2e348c1c48d5a9f673ecc889502b8f6640aa91ec1f9037a089a4a4c7871291448e2e19122a4771ca4203417783f205da91cc5d90df21ff2003c0d1000d48de3488085246b20f449b52339236401a4b2c1ad12c9415e0c185c720ad48c60fc85c0a0af415c8294f89830e3e22917c5bb102d44b60df912ca45b06142ba8fd183de3f42915d0bb207e48a64bd8f8aa44f04241154a418bbe1774520503b8bba40ea912c1ef219d439620e90e4a3d7061c8f54e6186ee0fb47305223a396085a910c90912e53e262e48f88a2df107c8b74901920214ca90fc88b10894876359851508dd485e90b921f243a385290fc2d505c2334a90ec2db19ad485e6e792171b99486e16a82e31c3d486616e8e32a42f0b5c66452158096484e32e8272a423002c00d81a29fa306ac7e890ce9d5701ec755516f80f645ba7d4c97d1f15118e4058fa90bdd115623184550add483e33a86730add48362e18532a4171cb426851db8c9e476a904c24705aa0972903ce8d1cca0e2c6f352058f6625de4bb85eea40719641848272a40324842f751eb8b9247aa8ffc0b70585230e2208db2878306b41bb83ef0f6642ec46183c0a3fb3bfc45651fb83ea17341034ca1994230c40948cfca3f313ac2f950ed8b8e43b24b2c18312c947de4a186de9f9f1ee47e751f59df60b1a0e4c18303913b063778ec092ef25dc48c51f390ee232a7c9cf6f1f25069e2ec86ef094906860d3800d034147c6377876ca3df045c76351ed8b161abc23551eb835a1e1c7c451e9881e1bb425251e79ede42f28e6c5cb239a3aba8f2c50f02c5478e7cb887ca35f46bc43746ff90521bfa003c0cf080e237400351e1808e03ba8efc0c500494776495882ca3b719343fc51d983ea3d8e7b18f8aa3af045c26a51d5899214628e9c7cf1f29293608b8a4c8dff1bfc48751d18c2a234a795c6c91e553dc60c285cb1ee1473e7679006a39b246c7b790ec9ee33dc480351cba2ce130a8e4c5872039471e2d485faa16f1e7485b51c589ea1da28e1ceaf2383455448c51bf89ea13428dec06521dd46ee20085c0a3731c7c40c51b780fa04d28dac5c30bdd46ce75d880a9f1f3e3c39551b18f0e3eea8d7cee50e5546b63388feea3573abc8d4c3ed03ee24647729114a06f25f481b4f8583ee0fc43e98f84a34f011c13946ad8d461ab431a51a59d5e24747fc81871fb1468e3618634a343243c46d8406a33f11fc19484cca33b3bcc203471381ea1c4c260420f81ea083a8bbc1f722ed466e13791998cee002413f519780f243e2394c8dd11211c8e39487230c69464640988150dfa0fac8c884c28bf31c143e78fa70bf2202407883eb045546560f78210a32710dc2b74f918b123e4275ec1b31d79043e0fd810f0449464647a88850425463e3c3818b1a8546363d988e712f921a6434820e94cf10cc08a8eda8a7b14bc226413194ce04c41e5853ca31707747f351898366083a466c3d9119a25d28c3d0ed230b3b3c86d5183817a03ba8c0c42b099945fe48d91299ede3e5c894517d924217ca441c6eb110545ee2ae856d03d545e6377850f0ed945ce2de84aaa2c3012489cc65b083544be07a8212a24744bc299511b8836195c2555117845a441e08781130049424627a847f2271405e7d687fe9d8313d476048978c2a225a49cc7211271405613c80729f1f3ecc2f74ee38faa2b463dc8812959b17a42b4856115992b3e26181230e992b3640d821d0b812b2e3d9912a95931c147714ac78d5618d2526c47f09a9289e478891e90d3154425f472b87da07dc88a47258e0a130c26085510e27167c10745f99f4e23ac3e78705100a153c26145f78e561c947ba45119ede080a098c5f7202a04c456585110bae17e45268acd0af2299c2c08f8f10d2441a288cad1149a299c3898a27159a17e42bc917318be24747fc8511158e01ec8919016958715a426a4511959a17e48b985108bf3)))) (q (q (ReplayFast.packedGroup 6 0x406606982068fcb1b743f24051882a4064929926b00a14d362e884f3269a447a9e2c4f30bf94f0e2c485fca28b451448e53c18b8a436a9dfc1ab1f114ef61f28da892e325444b84d0f8a2a1db266dccdb18f2047468753bb87ee4ee67348d49071237aa3cac7a70f2a18d29dbc82510893d4e2be8f52a76b161421584f908d93d1e1ff8f46a767210c41c535188564d429d8c36102614ebe7db8812a75b14047744901830e24029d5c2d51bcd4ea63e787d115e54e9e468805711254e9627e8ec4a7470b0418553a1814211ca9cfc04726f523364668fba8fbf3d7413f462b8c5e18ac20087dea73b0ce426a539b855a4e12485c8e712154e661d39397809609c21efc24704920f7a9cac04b26fd4e4e36482d0a723092c127830a95ef0fb41f98af6a71f098c185439782e60e5c1c1538d8cb209c2938cc5524e236529c5c07f03954e2607a84bea70f018405253858cba0bf45e145598ab217029c1c5e7019203042e087dd05a14e0603a8166a6ff1964139537d8dae0c429bdc65d04e14de628184d0a06f21fc81b5377886613529bac7d50ff93cf62f2842b1e794dce39084d2a6e303141a35351a6a2134c9b7c11500494db632f91a6a6d73b347dd536984aa379a9b3c42d0d051ef63de91b8a6a7231c1ed44fb89f64d4a9b2c65d0ffd4d8e80c81eaa6c31a743538feea6bf0b4430c8272a6bb0ffc290856ea6b703840738024a6b3155c2b281eaa6af09f413f5355837601ca80ac42f202938de93b826d0cba1fda69acc971d1e0a4c6f549a59c5a38dc2978d349347018401e80a88117268c4d2802481130224000808aa6a71c848c0535182223b2a9a7c22b0452157c2d685fca69b156c2fe534b821a1cbc26953498a0217f42ad855f099e16f41124eed85ce3bb295bc28b256d4d1e2e392689f131e1c7c441c9835a072213ec24d04f94c6e0ad931aa6830b5c9574ed58b863b52960c28f2581486616a921888fb0fec23e482d87f620b2999c5e72681196e32d933297d70a845f5528d8ba24a3293ec04124f9438e2ba90e284bb090c12e4923806a248a87fc5710b8643fa99ac57d266948561d99214a39b062c8e6448589a6134421984848f7f17b4272891f12a21d3a3dec7bf0f7a3fbc7db88169e7b147c79e534589b2107c25e4f95a1ba16847ca53438f66201a9a0c52107fe163c3dc856ea53b1f4c94e52238f3a1fe2900c50f094d24063c389009d2b48044b94dfd8afa173c7ee4dd18e0a0fcc9114dc98a1237f23efc7df0b8131a674a8e4b0e723a5a62bc2ad04dd245e62b8dd1122e37241478c68a5374a6c70d49678ef615cc4b3512f87e244ba99fc4f5034d4cf626b81a787fa10040d34dfd87fa0ffc04f858d08d9374662b8c771ba20a146fe51ed87fa0ffc8f6507f8b8641fc8da533b855e4c9299cc5810a754cde62f8ecf20a524a60608928a66b173c29d53338a6e106a563c6a1158d25862ba89608fdb0d4499947e58fca164c3f653338dba1d2a998c3ed2111462648c8ee5231147068e085f2a65f164c2d09002a65b106c252532b957e0fcc546531f8e361c5431a51bd862e1a0a5a5d31f16951b5636a86349e07016c78148d1848a23427accf5906f92fae0a791bc979305440774b9f97d62f241718b9ea653011425090d7033d4a4e0239292a64f15c493453258ca62f0e023826e96a32f0c16d8b50a5ff1dc41be4b97a5fe2e5a867c1f7219d4c8e32982b526430104137530985524c2298fcb9f05ce2faa98ec83d111d4aee16b92baa6370aec3b08374a6331d741ba5317859a009298ac67d04fd4c4e23380a8a6233bf444f52ff87924bfa13ec62504fa0092987c67704fd4c36032806106854bd697a85e70bd24c2e97992ef1545207e321881ea61319dc983c06504fd4c1635e82c6a6071ae436f5301896a3ad297fc5e30bd208ea97ec11d00aa020297dcebb10193af63d98ebca5f33d3c97052f78aee2bf297acc030bce17a41fb52f387e60fbc54952f180ae4b6a977c3ed15e54bb62f185e902ae08f2975c0b7058d4ba60918354a5cf1afc16352e58e7a4b8e3328690a5c3016c96d52df80b609da96ec6710bca179c36187510e614b6e3358276a5b31ba431a52d7817a046296ac05b0cce09da969c1ef0b8e080a968c919236b15c48da52cfa0fe17ca966c5e30bd208f2965c2770d224b26489889aa57302dc95c8354a58f00cc12c52c58b1217fa961c035080e3bcc06b52c185aa4afe0168c5c9ddb191495e8eed0dbd4aee05a92baa57b00cc62e52bb8d7e0d6495cd1fd058d4ade02d86671e070d647818276a56b181430686dea5670214958c8dd107d4abe05a82c6a55b162411a9000a557107c26c84be9adf018c0e88d6ea1af16042eb90d68e331c6421884cca2cb17648b252a988c21944021841aa54f193432a87caa54b15dc26c85eea54715dc93252a18aee17d294fc53914a94a7626f8705253a20142a3854f0bde289c25e529d92fe26044788921097a15142f74e018b06025c0cb81ea9b8715dc27289769b37335c6e782e71c65318e17a9276803b003c00e80ee98b3195c32d87f898af3164148828b052a315a62ccc5905260a1c6314d739ae638e262ccdc318b135ce6f382e119d5358e6ef8ce505c238c263fcc531ae60a146b14c6598fe0a4c1438c6498ff38041428c7e9adf00fc0554d599ab2) (ReplayFast.packedGroup 6 0xbd49914d299a7634a46f2838d1ba934ee7318d3b0716350a731c38f0712398aa6ec01300160292a6dc7392605536639b9302a9af053c01e8ed8a9ab07a423480ac831b05b40c6531d805e4c7404254d381f2214445254d180160b3413754cf9136229ca66c277000a0b1a10ac1b30429532e28994c98b0a17eaa63c235258940be2bd902ea4ff16347a38025012611b289ac1f904491546280855080a3027c2c685d5081a41d4284805108da06447a380e322693d2e6d7927f1b39200616e8f4a8f1705b42978771031a20043c54861831a218420549538a5e1dc44a954c5850a0a3c6ff54c39a4e0e246ce54c19bce35141c48e64a97f323c2208e769d4f1cf43a18ea6a97b0dfc7ed817503d544ce0f791330be546262e381ef231217caa5dc7871be552e60f78fb4a63b4c7412e54b79ede246c2f954b59e1209c43298470a51f4a3c0994f779eee3d4aa59d2b1080d43269c6831104d5383676790bc884b10948644c979c863834145828905063a3c64b8deb29630104a57c65304e152b6292851f03493946a568e570e763942a56c73f0e7a3a629b1c583032e4d8aa55c7730701085e0fb81b307da085a9cbc3b3272d52a602a8029023a0212a53c6390cce110c3a08690a94b18f4a4688d0a947235444a54a183c60292a30d0551ea5366e6cd9460a6e34dc4168505b8b06416a368c6d105a12e365c58b8d0b81527e4758fa709814fbe4378969217a42b40bc93eea93b1c74771549ba6721eb2a4cc39b05e2522c1c1801b26bd525e1d4937aa92b0a4495e5493816603626cdd4931b360b84673549385ce0b8c66b54619bc251846cd54918f660f0aa47c36526b74c7c3b253498306258a911c3e1244521a64758ee510d140ce2eb87d50fed153e28f85230f59152e0848363045a058c75981bf26b512de2a584b711d1130626184c10a9e455a2a8c10b269208cc2d485ad099e15ac11244c5842a084c2a885530b3e168426290331019152648c8548a91b225446a8406a917003400582f105a218a41c154898882101aa43c11b287e2bfc2748b18a90b145c88e54838b8e436a7dccfb927d51aa6354869f1fdd520657483f1161d4516579870515dd152610a82130a924512a3fc5c50be5509e07a8ee511d64d2c1f588190dfa509aa3ec4e122cf4d2c48c9166a8f71714a194ed18f3e16047685015812a40529a4c233269148362b8920c934704e44d151438bae450a567c4e3159d37460d98dd08bc313742f05479835a41627c3c5751f0d4f6e9ed84a6a8ef17144964ac395862062a37c57728dd51d62a7880ca8df139c07a946ea6d717149b593c0a8e71e6c29c54718d6a11c2766c5c51d9951ae0d9944ca7131384a3692d0a2cf03d4270946b0bea16542c885450426459c9c4471381ea1384a3585f307d6246440d8ee511d61bf4389546f883e12faa36c4e1269551ae27085f326962462a34c6f30a0e12aaa33c69f085a11aa396c72d09a951962cd8904a8c71a2c3df546185ca3322a2fc7870fc951767fd81c6a8b719543d653cda4264f34139545988020ff42564d0d8f9e1fa2653cca702523432a2bc72f287541ce2849072a8ab1ee43e594538d620f32a10cec7065249ca9bbc47f26ed37b6a108ded160150862729420a8a301e40e6544f89d6465a997c57903560fcc3d99269265e16543d5544d8f661eaaa25c5811fd15126357846ea2fb45f44c050f980fe43e29a5c8eb1dca03d488cc2150426154488c44fd89fa4d2aa23c483019546ee29091baa88b13ac2fa544391164af2a1fd43f146613ac5805441895a12a423f8518a87f139c2728a3aa87b17147b4543b821a50e627b943788fe1342a1ac6f90ffd3b3676687e890c3218446c54338fa250c636e87e8a85f1b74744542d88fe13d425554258a0e1d9a8dfc47f237d413e2f2904ea6df106429d44fb88fe13ea392c0f50e490446088936e8e275094389542b880e50a646a89328e27138438954278e2650962a884c2a8271cbc939c47f09e2460225fc8811dca23c448c9273097d45162ca85ee90d303d443450318bb240c2707c4d9228a4a926f6c4e52825326664c8ded050a383aa11c5c7230a4b4aa10c4df15f5507e37e8342a30f171c8c3541d8e562bcaa0dc70514e514ce0c28532a833003c010819ca82f0fb457550c9884e4322a0ad03f07b5504e26c8b0aa823142457f52ef87e64bbaa07c00d0c360e0aa06c04b0349502e2c884bc8cb7013432d540985ce3642a03c4e50be950162ad84cea807197c20d5401866a1d9a9ffc8cf11354ff60bc8fd6a7f7176407586f9278d4fe6025826a80a316340cb8050a7ef411c7f353f59112097a9f9c36b0e3e1bbc2878768a7e31ea47a953ef8ef63d4a9f6c28925e13f562e5902d030a3f529a5c42b269541463d49050a7d71f548374939821a24e29f4c8e3123d4f9e0bc90bca7cb1bcc1b88314a7c7246c7b790eca7c301ac13f507b8cae19547ee41cb839641ec84e53df808a067a9eec36302614f6e32b86faa11f13dc847500387da400a9ecc6210df54f5e31686faa7ab3c2425649018b922402034c06d00d1400e2e29002a1d343a41ed53d380c2009288dd11b094d4f462868ee89e3f3c7c06c53cf8a1e12a29e6c4170a814f2e2878164a793242446553c788fe13dc25546098c7e09821bec37d0c120982897c1f7225d)) (q (ReplayFast.packedGroup 6 0x2abc16f8cb10d261a146d486430d7a0b4c0a7803d1aaa33e407794dd1a3e077c68e4d1f80b602dc13a83f9048e4684203876f11a63c2c40e8ee702d605b46ac8393070533eeab38aaf05be32c434982d3004e00bc01c8c451a3a053c07781df29b91a4e3218aaf05be559c16982810d26009c0178d1f1ad6199c67d8cb1188a053c8c18d7719f133ee68f8d6b0cce0a0432182df05b20ab46bb8cfa9a3f0a0432182df05b2355c625829b1a3e35b43338d77aab63b9a349caaf05b2559c34986671aee355c14c8d6c9aef0aacab386930cce19946bb4d798642354a349c64328560a0432186929aef354c1918d669ad735ac6238297188935ae15082ad1aa5355601e814f2305347e1698d57196e33f4020957499f70b4c6228c4b184e30c40238f56996b110401794a4989300e43218f430f1a3c4c46d86dd0c1e2b9649b868c955f35ec65a8d7d0c862b94ab38d550dae0b4c1d09565155e0ac415582b3189235dc6bf8cfb2ae52abe6c183a104d609b4004800d0096010430b861b0ca6347c6248d7f0a5e35e4557828d04fe35aa557c539155d3d0e01c8f42996b559c6aa804f05a6197c9e6827295cb559c6aa8cb505562b9267dc93311aa500a572ccb52ace355436b82d315ca35fca7f93252add2b96ab38d5505a62b94025826b075a35ea572ccfb1892559c6aa82d31dde35f422086d71a3e553caab9571001a0e84944826d1b06186c2978ae51af30e341c18d7895cb2b942ea926caa9f011c13593cd874235ea65ad5671aaa1b5c169954f196a011c6bd957105a6559c6aa8d771af633ec6248281279a3c84329865f1afe35f4220874329135554a01c02f29114f3616995671aaa1b5caa78cb5008e35ec67d8c491a3e55b46be9403093e0e849e6556d85a6559c6aa86d72a9e32d40238d771af655446c186412ada236c49b9572aaef194c8d3557385020a641598d6b1afe199c22087430d2155b616995671aaa1b5caa78cb5008e35ecaa88f231b0533eeab38d550dae0b4c02093231afe18e4ab6954f1aee32d43a18d7b2ae60a0414d8d6b0cce1a3c4988f0b25be33ecabac139230555ce16980412ae30e84135556daace355416980410dae49f4156956d2adf0e84aab556d829e55ae6a180ee83b3018c0ec80a4a5970a1c333805b25955486333805b2a4140961519024aad3199c02b9520a5ff05b497f4f57817a3d5aab3c2dd1b09559616992890cba469cab282ab2a9d55961558cb4aaaf555c65c55638cce548262bc04118ad55866c282db1ad1557e2b487caaabb0ea41559276aab74b2434955599e162342a7bc66729ed555e6d282df1af55556a148694aaa710e40535551875e484aaa7d54f05ca0b7c6bb554f9b020b5c6c84cb5996e330c16c8cb4a59f16047f351198b8e07d406992ce898322144c1888111e203d438284c091db23b443e91188e531ca412e526d809e49b2aa6d12d0add552e20f84dd098541e63dc9078aa931ce43a18c10a2af455c9a25547830a14c2aa2c5c71fad550e8239538aa8305e4a9c553f8f9654f656383cc8a67172c299512191fe1684890553b881a11aa917c5a1040d2b0e9178ac2aa731e8ca25553782f20802a9ac5cb030a080aa99c1850b8e15e484d85eeaa6341547f3552f8f36546aa96c2351f31428e1a690a2aa571e8c82d5529a51e17ca7afc58b1ebd549e2de85ad0a12104407484a6a02f176437c9016a72f19749cb54898c7a5222a66c66b0d7e5332a92cf0b1df63b9c3068926aa47159c2ad856b0ac2483c15d84570d6d371e15c86b69933548c6e3828d1931548e12982931931548613b92c90d1d30b60178c2caa3f175420684a4aa3b0fd408b881b0b7616fc26a856b0459546e7ce951983ba3d4aa8bd21706170c2c0985515a66627f275bc0c90d923adaa89c4930ff154463cd87faaa1f401c48e950d9ff20722a85c11d038d542601995078d7a02d406e95059dfa0b1a71fce3f15760d445104e3f869a0d3c51d4e3d996e04746254e3b9c7638fc39a8e3caa073bcc06e53d98376404290dc28704bd486630b93d89f0f107c2ee857b0a3a06142e58f87038e1dec432886b120a238c3d7909d0d0a1f2a339c673241e1144758c58108353a0e7418eb11cf21cd473d4e839cfa3a0c3a08e869bc3054c09e82249b9b373490d92191c2937366e78de105b23732a80c1fb044951360d981ef289953fe157900ea12b172c84a54fd8b1e1ee40dc85e904624b142d385ab0b5a15bc5688f07044953ee1188602a9d71d5ca7554f9854e4c3aa7bd4290d2553d60f381d70add53ce17d927ca9e3191417392bca78b17449e254318b9a50c29d1c1f523f60f6c06693a2a9df17349a44eb98fa23ae2a76c6f1244553ae7bc87db15a123363e88377119917de3dc85f71e9153a67448de729cf0b7471154e58af20722376c6ed0c69383e2bb841f1c1d401607280ed0049089e1139005045946861fc91a0a9c70d5c457882525c13cce79989269eb31ee440c46118c0e18447ac82608dab148429185b50b6e1b523c6c6470f195386328841aa5d71af49754f17887e101a301c5890c051e362978f431e2e1e32789c52f1e263d0aa6fc73709df12d4277437d9142222c43d837ca5f3188435b4e638de612a2037c95f04fe01bc2b74de5871e1b4a12fd2f904bd375605f82249a87004c00580a89a77) (q (ReplayFast.packedGroup 6 0xfb48b341a793b6007c0d3408b8116269c2e685cb1355022e2e2808a8c570c9c40a41a7834e37244e941a787fa069c4fb90d70c563b947d389910e5626c24c8c1b91f165452315c9eb09b24b444f142178b7e1fda0d3c9eb1b92274c2bb84d9034e26c42e28f8e834f17143e881b92a2a0fbc902401f93b6007c0d392ad130d07f64e1922b13f9069e0d38a131361069e2f1820d01ea085c0d389f70ba626ec68f84d70f9a1f544fe8993239227ca0d3c7d10bc603d410b852107fe17448e489f309c6264ca8a856d29ea3b7200fc9db003e161c4d8898f2aaa267c4f181a71422261a0d3c1ad030a069c4fb81c19afa42f20d3d1c913e6138c2c389bb0a0a33e44e9401f841a069c2e885870bc61484011801f03fa18ac3dc81c0834f26ec0d3850d130d069e4ed87e103ee069c83389910356083c43f8ff9132a27fc5048fd3030a26a24cac9bb09ae174c2f181f70356083c43f8ff901ea1f841068d1f0f9a1f544c989ad136646ec5014993910a260c44088f10e0a0fc4a3a84c29323419c0d380f51376135c2e9820d0bc6264c4c8841f1a3e1f544ca8705239644ba8f3c7d10b9a47ec85e87e9006202d48c6c0d920033bf49824f91a3ce25ea509c2311f212846119900092b319043c489590dbd022e2e385c3011528064ed84d909ae4cf48f68a0094130ff450490d7142127fe8e4906713fd230e4618dba941706b48c68f8a940f1f4c382880893670ff450590d7142526ae1fe89aa932f265c2f381c307fa004401187d521ae347c4d9819f0ba6061411d8d269357283c86b8a0681170ff40088023003e006404590d7135547d635e86410f1247d44ab555587fa004401193351bfa1e8c0ce49018aea24028b6c58122d9069e28581a6aa9f06e499954b1856a52c28d2c571234953ce0c28d44a9a715cc86e54a58b6e16c42b750cb8aee432a947d28f0bdd52162e39336a8df0bec6c9546d8bae3f72a28c5d30bf5331635c8cc4a867211c42880d9000203da1d6c04b075a09aaa15c5870f9545fe803818322fd4f661758c56a3bb0ac4a4b470f8d7a4d0235dc6bf0e1d1a1e08f8d1a88fb13ac88c4421883e10848ee43df89d225ec7cb85c9286625fc4a888f112fa238481f87d30bbe15cc28e81f51d7242b41ef88e90fd20f6c3b8878307f61aec05d82c711422294495847d08421c243438acf21394f3608f8c269ac335841fe90d6a2574f042a3912a9ac316046b05247a48e09c29b6c5d9209d45e66f09178a6bb08942de8feaa51314347aa50a58ba6161c852526d8a1a26ea918c117212146ee0c28fd2a35b16f4252516d8f4614fa8b5cecf0401452e0cc9074a27f0664a9c50cd8b0e4a32809d01325e142ee3d18f52a08306e40848224a05f1c1426080f50989404e7a792be9ff73e9c4064fd98466521228bc51713753f4e2bd90129f9703d426e841f035645b48174f8789ba452a79ad26b24253c460c58ed4842307bc8768f6504213b2629292309be715c46f948c98f661f4c85d88c910193b062ec8ec08a9303d4a37946d0a91364e1d792889b1f3f4c0e34d8b8fae3cd26c1c03f22d535fe0d690cd1afb3f4c8164d7b8f5240ca0e0c019004607049ae4d798a1212aa6bbc7b91eb246b440a4d6d807e068a6b5c5791acf06b4a284d61a1ae1e6c2eb8c59227d07860f081d30add357e7b9872a9a3f007c01181fd2375347693b92890ff133e603d8f869983135c7e54cbd8a8e4102659c7911f6d2dfe7fd8fd8955f19343a886fa8d2b01542208085246a1a52479c39307011a3622d8dc683d302dc25a94d30595009e0138aaf05be0b64ab382d303d2356c6cf8d8705563bba0f4c1e90d1a32f44798eee8d1b0e848d38f110cbe3b220f4ccb31aae32c46af81e9092a35820f4cd1d00922dfc5be8cc1188a0adc0ec868d1aa601945f581e90fbd1a3615b8d5506ea01240ec87410c721af467c89310d1a10e4ab5468d8cce1a3267cccf9016e3bec48882cb1a3e4c046b34d1f8e3e0c9c6ae822b25e60fb45514cfb8cce33ea660c7410c72110c6608cf91a3e0c846a98d590652359a6acc6650d2255644984d1f851a35e2660c07501e202dc02a81251981347631c811b029e04f40aa8c4519f2358405b80550e82330668e8d67096a3ad466080f89a3b311467c84431a3a0c8c6a94d1d8cce0a3467dc69125923b9a659ccb31ad1331639b866b096a03e43868cc1919e214a659c3a11966362c9b68cb6804f2abc16f82d92ace0b4c6d480271ad20e846598cb72aee363a659c3a1055653fc7888cc099571d840aa837490c314bc321816d10c13126488870c83a31f0c9ec40279b522abc16f82d92ace0b4c0138439088210f40e883a118923c441358041184d312615582b1189507466ab8cb1188a074415b803d2ad51a4e2c18fdc83a3053c0aa8c50804f36a455782df05b2559c1698693004e355c65b80471e2255441c383ad1b26312469040278d2636a401381d115cb0e8478841d1955e36a434980270c860b7c36b82d303a2559413594f304da3314004804b184e185c6558f4311a63c2c468827f196507461c383ad075e32ac6248cc4804f559c3498aaf05be32c467d8d5316fe2df432183231ace2b942038027005e00e46228d1d029e01945f580a903a216343ef4ae58cca1cd446d8ae499f7559c67d8cb5188933ee67d86672ace) (ReplayFast.packedGroup 6 0x53e45de40fb82da016401982c9079e0b5c05a8247070e03ec1ea8bfd17760a0c963825b110e2d8c77d93410c262e4c40e822300ae2d040f18141046d0f561e783d518020cf45b243d580660b5c1c3851f07aa0a441478283176e2cdc3e292a9177a2ed43b886490a5e0984413888c87ab0b5c1c392c7111222b479840fb80b200cc16483cf05ae0e1c12683d717fa2f7c1d28bff0c92098444388891df622b407d94d517f6468c1ea8bf887af016419c816d00660b5c05a8247070e2fb41d28c1d0c92098444388891df622b419b8b63058e184c40e805329f230441eac29105ae3cc21bec52f0f1107fe111823a81f72d7c19d8bfc80b30b5c05a837d00b203ec35f92e71142229442382d7016a0b04123834b019a0e841d4829916de2fbc018816d03fe2f84777831101b2124c0968be483ff1dc41fc8647105224ac33184ae81f70b241e783a117be0ce45f6405986fa0b241e783d507ae2da45d08031165a09d416b80b50a360ce419b8bab16ae1afc973811f114a229c4238851119e3cfc0ff861107ee083407b80fb00a6016425c94f912122e9c462873d0cca524438546118b6e158c409437d85920f3c16b80b50b6e158c3088b99173a2da45d083a5175a228c5d592e7114a21445be837d10260fda451c16d00620f3c5d082d7016a228c4528847067a2d5c45cc11f01b10df6106822306fa2d5a451c03105ae02d4123930526822ea4309860d117222544518ba70c9a1d44338833d16ae016c96f881d05020a2446986b7166a10e42308f431745228e14592d5114522e601880b5048e208402d88a3867a2d5a43dc28b174d18461d08bf286fb047c02d80f685930b5c05a82c906fa0e841d48b6f11462fba1becb9d16d20e941618bad114221ec97f42c985ae02d41c3825300660b240b688b8859318441be82c891730b5c05a838716de2da41d2803316f2192413088b9110d562e1d08b3891733bec16148a3a5fe22e445182c2ab1303342d384030b6a12b2ac3c52f016a248c4698efb2609528602082b12941561646d8941126e4ad43485583a8521a42ac0c2b3295d55fe2b0855708e21254239540d8a3e1494a06557d8082147c29283a703be068aabdc63f050e199c3485579887202b2abbc327045955d639f8358aae719343ad86b6a34719c48d14d6d83be35b28d1c5230a4219348d1557180aa048c042556fa56a1a3aab6c1db0345446e2da851f0b4e446a9e9c03d0a42149405e93d28ab3155c2ac5565824a5592662c12119894ffe33592e127fe1c32719c89910a203e270ace3319ae0b7c70a556b85c20b945d44f018d7e4bc478082c6aacf00a40958084998b016c66255659e2e10fc77888f729bd33160598cc49d9b05cc0cf478d887a48ea2facecd0be904ce1a881328a9b00e43c644b78a9a12da4a9c38d12a544ce2e39132a47700ec91d52fd80524bf2789c2f11e25448e2b891229e9315ec7a448c987de23222a4c4dd0a91551e2ba95469f734cfc7dc4f178c863c5a400c6451001525617094948817192c20554d585b24baa795c2f51e5550ae3dc942aa5ff0e3497f4aaf8d862aba616c075185914ce2ba8532a9170af4a6a4f438c8e3d0a1cdc39b2915477602091dca6770bf499d529386124a4a768c5d51da14cfe99f801ea28715ec8a141cb8af6072a003c3f9000d1c962718724a7cb03ac9f251b18b9246c2a03c577280d102e01d840aaab707bc80c4e01837238048705559a12e05e4aabc1b3042154ce01e9182979300f40608bc8aa3f0acca4b523b8c9648ec12e551d80960e9c13555158c8a3172a3ad475243e53c2a3ac03302420362658c2e305ca32c26fbc389071a37da9b7c5d526dd3c4e1d094749aa3191c7894d2d9aa234b2a3ac26d04d6186400582d0a7cf191495f4e9d89c24462678ccf11d3a0b9c6f753d198ba181496f534f887210da9a4d3d10ba221c4996533d8e5e5472561c3f50e5e045c561533781d61bcc28789db0ece4bee95481629fa308cc286934e997b0ddc1f681f703664d247e88593197945fe2e3917e82f705ec411516f9d323a7439a8e9e9e9313748b7455d8e0a46ca29dc55d1e9104ce069813287673f741d9853aa24706148914a0983722822817c4e3205d4b461f987b325f64202921d08110fa3dbc84a44c189c61302913c0751c1d289e51391b4a2af1ecc8ab51ed8a0e47b28abc70522ad007e00f89caa32b0fac8ca520582a6129a8e5c68b213946ee2ea9338a2fb1744253516787e2084a7c7c5c720b93e360bc877b1b91398e7c687e899f308bc0dc8cf89b93173485e887912ea3eea67cc3f5244d28261179226940708cc4a54a0185ae331a4ffce231c720b6474449db8a1e03ac73149b38a0e1bcca8f49ab84664f424d3d335242a37f24cbc07b132e162c4e9499787fa0ffc03a807b28e2274a4cac07d193526463d18538834f3fe4a72401f934e27f40d3898f003e27ac4ed899f011626444e9858b200e246c7b78f97132a27dc88483eb21120fd44cb499587fa42f48568179030a1dec29f89e293230ff426c899518be4cdc86b85811236270c4fb8f6f0f4626424d3c1a7003e276c1fe87d313d6263c2bc87b307de267c0459243205627cc4fb8a0121ae2656a9989e293234f9c29f41a793b6007c0d38987132226c40dc951513d613840458993a2fa3e2a4c8c9eb09c2))))) (q (q (q (ReplayFast.packedGroup 6 0xc74711452b847636a228dc3f5046d13be85e91f31d7109ee13d8e068977410c0f544b98cf610da257c02300220ff40ce933887ab3f9c7ee942b07fa1944a8d94191aed0f4619d8e0a876f1f6c3ee953d28550ebe2e687cd0b563dbc7cb8205218e1f9a1d0c7db07010df6784865d29350bde02594ae857f196415f42c99abe232a13dc2931b89096e3e881f527920f6a124c2490e721d146054249982e1cfc604405397e6092412d82c906fa0e841db8053178212bc1ea8c1f075e0bdc364838704b2222445684b918464e4c0628b65023e192412f8359177e1cf413d83d1182912e63f98a8e875f307c1c382591122244c25c83af182912e634e83d087ab0edc1c3824904b60b241be83a104b222444a183d4895f0e1c124825b05920df41d082591122250c1db805317822aac17b83d5983e306c32294da875f18fc79443a184b62eba1bec25b05c22eba12dc3b700a62f042b0856304b60e841ea84af06fa0eba257c3d50742096c12483b700a62f042b0856306fa12ba1eac3a104b609241db805317820f5455582f5095f2fa45f68be72a921ae43328639229a1a3a1eac5610ac60b4c1d78eef16de2fb45f38659104e2f84018873d04de1a0c020832d16722d74094869487a73c3c1ac43af85ca2fa21bed259104d096e06685b50b4e096c41484ac84b7014c5e080cd0b6a169c41382f504b61a743ad8eef094d096e0298bc11e561f8417a86c90ca6093c29185210a3e2fcca4c83af2726002c13786ad10c62dec0188c051846254c5ed424980a62f04140824905120df41e982f504b50f4e1248283175d0df61be824905120a0c1db851f07a62da43058bab166a2ea49548ba30c86536c49f8ef11e462eb41d28b9c87a709241458245076e03341d08b6f17d22fb45f3839507521ae4335882917ae2fbc5f087710c8214bc1fc890f11b6248a1bec2e506fa55ac1d08be886fb0d34169824905120a0c14080531782147c12d82c916d2182c59a84af07260e945cd8bad2552193436480cd0b6a147c2d38ba312a614bc3f08a3724021bea12dd2952b1509265df83b700a62f04331824904b60cb433b83d12ad60df41479309070e2d045978b3f023e1b4c39c8889115a0d6a1bec67707a255ac1968bab16ae047c1be88b117521ce41ad43d1849e148c290861286fb047c0598031049e148c290884711b60df45d18f2301b22eb4ab586550d9218d21bec847023e02cc12785230a42194431a86c92ad6036212dc70b0492198c1db805317820e1c40e83d505c20d341a7832d174e0e4c1d28b9b175a096c3b885610b6a13545ab8b2d1756019414085b90b6e158c2b2827f0656185c40d8ba1045a0f4497f88bb117a23e441783d306fa2e8a1e9c51f0086106c21c845d09de2e921e8c3b90776146c28f83ed07a20f4c1f78aa7154a14ac29684b90976242a1eac2490e16198c01883b700a62f0443d83d517562e9c39e832d16ae047c79f884711620d6a1eac031070e0a441d283d5111e211c79f832d16c121ee124881d0e16198c01883b700a62f041c385b70ac621ec1488b8f07260e940f18bd907aa304c3b88887111a192445a895b25fe0cac40d8bf90f120fbc0c28a6090f720745be81e30b7215942d3832d065608b411b823b02b226e2385c2490e1619dc5ce829117cd207640e8291051e2cf240ecb35052a2e9a385c249050209fc0328b9d051e2ce2124c2810e164c1c0298bc10e16209c140824916720bc47779589167509261d4805317821c2c4138663052a0e8401880cd17d22fbc5f38395065a20a45eb8b5d17c209240b680b300aa0fe4297881d11a6248a414c5b50a3e169c431845b0955209e12785230a421b2432c86348e1719dc385829507422f9a385d58b0c2e0a040298bc1049e1484292804100ca4c5c1374663870e014c5e0866307422dba331c51f05922da41708291051e2dd4598832d25522d4c5b980b3023e192c33182608c271b2484343b780a62f0430983b716d21c2c14188288e17184c16483b716d20b844138b53070e096444788470e1520a61978b6a904f014c19a8bc0876f014c5e08335076d182e141887a8c130a2c96a43b78c260b240298bc10c12182c5d782d3070e0a0c12c888f108e1c2c5ae839316b60edc413470b816622e2305c60905a6184c16480531782182c17b83a5065e2e645de8b59177202cc08f8de50cc7223c42380d88c13014c5e086090c260b240298bc1049e03342da851f0b4e198c141828905162e9c59a91a3255212b2331c6cf049e198c06685b50a4614842d38829174e19c48d186350ca212b2331c3870cce198c1c983a50e162d5c414c2e10261209e1998b5e8e17096c33392df112a2224a4a8b9b076e0ccc5d04663973a2d7417082591e9e4b7a309c05317820ccc1d0839500a62f0419786128c770a2c9db92d48c272f5c5ef83b71765182e1978bb28c130cbc5df44af85c22e721ebcbe90e862f9a1eac60904c21924609405380a60e4c5f942c9806600c45b4425b8c7e18ec5d640fb915e016649a868e80a72f6c16b80b5070e0b241e780590066014c5b78b71074a2de43248261110e3bec9738b7706722dac141825b067a2d4a029c05900660b5c05a8247070e05b407d92e711422294445825904c20a0414882830c161924414805307ae0e941ea43d797664c3c5f343d59826) (ReplayFast.packedGroup 6 0x31141438c468a7714ec7b64b418bb250d259fc5bd0b5a0bf49ea4b3d8096332c30d8270967713ac74a4b378f72069c40a4b358baa16047ee4b318a121be42544b2f8df21764a2048978c82225a596cf911f1513be1f584ee964b2c9454648cd87d62332594c3ef20552c9e81f8eb8964b2c9455c8ab105920f245254b25955a3e6c5584af98b7a16b407484f70216129c021816095eb11fc85f4aa98a7241d43bd817914612a9e7d3892122552a962e3909b1d5d2a561739474951f162c3dc90f0946317348944a278e6a4c0a507c643006a101a506c735229d28165028127025e30c2502cc4b024a33f24e0cd8d18a204a465f49538b160f341d287ca927b010c88d49238cb20bfc62b849305fe218c77782af08e5245e31f829318b9242616d8b9c91970a3445d48c5816a0a1416d8f008ef31e3c3bc48bd8bb212aa45dc029274d22e62ea904e916b16042b748a38baa43da446c653055e1ada43dc5d9094d20be142931c904f007c9258730860f19641838f20903b0b6409194d523fa0d62408c5c7296e08023f5d25d03410f3e6418c6d079e31ea385c7db0fba3f1481c46d38cce3cca331ce7125223992327c24d049e0d022f0c5e1041d132e0c18cbc882700248af43af8de60e8607584aa834f069c3ea83e50c9e0e821bed39706f9069e1d7858f0386198c0d383a103ea17343e685ab138226f42098613298e2a4451583ed0e5621f44408f6f207e3e5c47890bd040e40641ed8eb901a2033c1bd91c920ce4a3456f8ad715b203d4aa586bf0e060b1c450885f1256063436d87830fd5104e1d787b90faa0f9433181a7074207d43e685b70bce2b746d4841307d60fd4548823d0e5606cc08d887d04223dbc81f8f9702f20f6c3568adf099653d2356d47b23cd132e3ed8381137e270c2c787d50b560f2c7bc907906d62ab44af837d03c6245a13dc27b18cd104e1d787d507ca2b746d489bf1386163c3dc85bf0b6e16ac2f38f590dfa1ab411781b9045a28ac2b780f10996107433d8f0715b23fbc20984e115b6289c26146ad87421f541f2925b15211a062b890dc875f0e841d787db07021ab21d7c663034e0e840fa8a510d022b747b88adb0b020ebc9194681937e270c52887b90cc60e840fa87db0fba161c3408adb12c21deca9f46818b0e16ac2fd8edd137e270c3dc87db0e16143411b83f50da515260c5818314b10ede005914887430edc57783a123922bb21d0c9cb0fb6271c1db8aef1ef21ee456a87d507ca069c33185cd0fba16ec3e685b70b56179c40e8aeb0b021c2c3e58635104e15240bc81832672294c20183cb07422ac41be911329ea078c40886810862245c5738ae91c1e01f464c815d145d15262dd83b715de272c3ed89c71ef216ac3e681a70cc62b5440e8aeb0b021f743dc870b0c6a209c7db8f5907d61f2c2f587d507ca20bc287850709ea28bc5738ae90a923f3c549482f8b7616ac6d08d410ed6077429b92050481209e26b871915d21364573842d2a7520762e687870316483476a890311fe135c43c896f04021fac066901e901f160438543b7876e2b52369cfc51eb10ede33181a7076e203c57586d3239a2bb2369c6d314a6163c0f787b90b5617eca6384d7145e534c84a8ae710de13e4a138ae8901f069c33183b70da6294c2c789cb138e1f541f287b90fb61f742db85ab0bce1c2c31a880f1dba531c517881115ce53d40ee81e30796546c3e2867b0d0210c41be8ab11eb22ba448b868b01ea0c9468b48118f7216dc2f3842d29e9203e4e381ef041a17345768da9075e08f448d85ed00a22b9a369c1ef29de24f41f5887311fe438c57585811396271c3dc87db0b563d643858fc4876f1b4c5498aed07ea0eda385c3d50f3e1f2a1dbcf591396271c2d5861314a6069c1db91eb1f8e2baa369c1a70cc617343ea87cd0b560f945498da90da6163c1178a2f09d617cc48d8f970fce1dec3c3918b15d51b4e331896514a51ab63ea83e51f911aa60ee8d288cc71f541f28a6d14de193e3ed83811f91182e27290f8895f061c53a42c983ee400a0d3c7d514f6069c3ea82c915410f56328864f1fb90b2633187d50f9a0b2457841a7834e182a164c3ed05923eba0d3c4af034e204433187d50b7e2c6c52f83d5154206e4885822d045e28f43ea89f713ea203c3ed87dd0b6e16ac2f3858f0ade19ec78384cb0c6a1aa42098b0d0f962c54270877b1e210f5633187d507ca20443ed83d4895f069c40886630fb61f542d583e514be184c55083d595e20e0473041a78faa2bc40d383d50cc61f545068a0f03ea1f6c7e28ed10da62ca21eac6ad038616ac408857d07aa12bc3ea89f51f8d1ab635686630306070c3ea81a10e160f942868d408e171f5433181f5030627d44fb8b15147a172c4b0877b21b250ac03d86a916051b4e2ba90952a1a21ca356c1a70b56135c4dc87d51635069e33186ad0e3e1cbc40887d50da6415c57a8af909be069a369c7d50b7e06a40d5822d15522a5436994848d5b1ab40d386d30e3e1f5493d8af88da715e42e387d509be1c2c57a46ad8d5a15e42e387d50da61c2e8c290528da703c42bc8a3102162a540d591368d5b1cbc3ed87d50b7616ac00f81a709ae139c27084eb164e2c9450291e91f6d069e62f81a71239198e3ea8ae08cab003405446498b8e24b2309c2312589182e1fa8f588a5b)) (q (ReplayFast.packedGroup 6 0x10a606693ce836b208c49581b50852239a854c7b323653b5e33d8ed693c32784595509d83ea425284dc4e302661c14a4f8854a11f1be4911455d8f6615727f2c5d91fc9421e7c8840f895212ac2079158a0fb13cc88f507986c24e3a4b0c5cb12c1417e07280ed225a445a82bc117286d25864b091210a65412e18d8e22a07309046d4501fa2ba4272801d0c51d5d3f7611783c927793f2632886b69f8b19348124fb98bb2387c1f187fa9f6f1c7482f4f918dee4b623d3c7a70dea41927bcc5d11edb13cc87b4f4f87ea3d3c91e801f17353d3e1fa933d022e15b41154f43853a3cd61fa83469e53007c2c787b90bce1abc3e28f7920f2148c788837e9e43078c6d44f1f861a15241884f11802a06dc8c94f0f834e3dfa409c7b90b1e3c3c2e989bb1f32204c2f385f71f8a50ac3fb85230796075c22a8f389e1f4a9c2e987990fed3c1e397801f1f893b567f78ad09d3b0fd459b439183161e1c1c84e6182b612a2356c1f50d5a1f441ee49498316252270fc6f920c9385608594389b73042c8474c3189b630c26d8c5871b2314345624d818ba63b8c3ea879d28561fdc1e38f389acb1bcc3b34103820601ca472c593203121b6618807f10da2392593cb2712f5357e7fc8d669aaf16ec3fd4c5981ea107c26e91908e3313d47608c590e31347e0c18fd298cf1f3c4b8c57b083e1c143d98c668fdb50c44b887ec96e308044f0d07d026d255e4b49430921f1734a18904b2031225e8d494448c2b143c1b880eb045e05a40ef8614832b48f4883822a8173278405c8aeb121e0654589813108fa28dc67c8b172456347a0cac90f15d6278405c85c7162606544ab8a3712b2246448d88c716e23e5c58a87d10fd21b5c7b781f5040e03340dc87b9112e347e1e48ada912f0fd43e8838706ee069c1f2889710360d8459fc329063a08b459f831296e32c4c893819492af33e40cac9e313be06e42e38957162e1f4c9158f8b0f662b6c4c08dc312422bf44ac8a3701d608bc7d8908d013e14240ca818f21be05824acc5c723f1243e57589e10172243c09889e313be347a487c90f1f9e278230ac6f30a1e0dc44ed822f211a1852487caeb017227845b8890f12ae0b4c39981f50b8e2c5458b922b1f1625ec81f8f971d720f6c7b487e906f61af44ac4b71a67e277c5b881311a3f22dc9188a371d3a2c1a5b8c9df1f7253b458b922b15b5278657580b91aae070c4f08b7115362c54589872b0fa2478ca184b719a3e0e1c0fa85c715362c5458994170e5606cc3e8887d1dca08445b88f6f207e24641038eb90be600c405a818d09d63c7a68fca9b15b63e6c58a49e193c2179c2ec87d51a3e35942f387d51a3e0f241f18d5f0ff535962ec86f90faa1fdc6afc9df0bed27762d585bb094d18564ee86149aaf339c4f04cfd8792069a4f0ca9b21862c5a4eec16902ca4aa4a00495787de2c5a30ac863061d02e65758a5919fa355c589900712323b943958a9b24f62b6c48e8ff90f72449c99e8b15160e02e451b8d6b078e2ada05cd00712363e5c3e894310262171c3f486d90fce19047b781f5040e033426f89191dca1cac54d89e113ba06b448e8ff9118e49ec2bc811b06c6042435683dd06f607343c4807512ae058c30a85090e0602e457e4d5794b22bac6a0d00b162d33f652c8aeb200e2464772900b0e562c5c7e78a9a912f07d444b83dc965707d480c490f8fa61f4459548978582243a384c709112d339e38f83c919a7069c56846ed8dca1bb22cbc50f0b2d33364ed8f0927c9332e11e8da896e7135400f490f9ede3e5c10387e9019a4df23d8c6e9059e0c420c0c6f30ec905ee0c0817a8b2f1bbc818876d20de12045b940b9883e23ac2e285db09864d142cf859d0b2e02e423c82070fd22414a1986db0f6a1ec44874cc381c642a265fd0190b4250c265ec495062932c6069820099331f449d14c839d02377c1738ce498cf45c42cb9174988f0fc45034c318af601fc8e547298e52102a611c021001e07740ce4c1fa66a307624a8f5498371c8408591be8a93011ca5744af8a9212bc5224c17991e379c1498e84982b33ac74482df1c45140e2818373249a059a608c47f020d302e98a833e980b37041c78d2697ff0e043eb906e97fb4dfc90987f897f7015c333923697f33c9496a4695805e1a52281c4010a052fb62d485ad01952f9e22088ca97c32e9c71c4bdf853a2f6a5d3cba71c452f6e33b93e097b303e442888b0977f388c9d58e38899b0ffc20084cd003d2ef6159932497771f143fc4bb981823d445dbc6d10ff91c6e38d869b0ed52ed62ad955e975f03041684bad97561d920f4c6bf03d1140e1ff8503003d2eae390801f263d2ea60f781ab1afa54d25d3c2d719d51c662dd871921812e9670a8ba5174e0b5c6734ba79c3e2e9617282d919a5140e28184ce9747003c01081a49743005400481a485ab0b540608b929737441c9284b999e164bc216ac02717320b546c84b99804e360216ac2d51ac92e4e5c98cb11aca0b846614b939aae502465b4b7b82164de22a0c5d70a812de679a8fdc96ef1f5c88886d096eb006c00680ee96e71a647ba4b7183ee43a43954b6b8f1e1e64358935a96d319748d34b65858250525b1c04104d52d862d285b10fed2d7e39091c496b70d2c0978123194d2d661a58ccd05c60b8467a4b579b7236c421e8db496a7) (q (ReplayFast.packedGroup 6 0x2ba20f9c79b034107260f98183035a48ac3d984bd15d6072481644bd9396174c2f1842783863ee20f9c1c315e606b40fa81f3162e35f484a41f393fa174c2f18fb88393174c43288671f4e3dbc83b8201100a033437e86f91eda2ba48a283650a161da2068d1411fa5001e4b78131000e2a7456e8b1b163a1f3c4808b1101a2452457640d1963a07cc58c8add163603440e48a388847136c4b841c995fe108c2bd81c91639108e20e841f1b722c22068caff15ba27944f480d1163507ce56e8b1b0f9e24045888ed10b0227ac4f381f30a721034357850713661e4423584811f5507ce3798add16361f3c4808b110baa2bfc2bd8423147203ac28790f703e5108e57f8add0306070c08d807b04820f9427f41f39612107c0e4c5df035a1ecc3344007800e2a845518a910392419c54b41c9a3922a7c2bd85df0f9e06b43d994790392166c4328fa7120a458c564841d0dfa41f454c40078b0e07cc0038a111455001e8e48adf15c62b843e785cd137a108c56d818512c21e0c25e8439000e47bc56c4007830a15d428e8705159245d44bd84271ede1a5c1008205000e49fa25ec11b03862b5c03d83e526f1108e83391c915be046c3e785cd03862b5c03d84e912e22b6427984231b06326a211c7cf1eee25a47d38f8b15a907ce21181f3162a15d428e84bd0bbe060c0d687b3039221944338fa7120a3dbc20e9077100a1bf483e91c9161a1c1458f41f3897a1f3c480922b15d503463d981ad0bbe060c2bd8fd328f2219443388330b3607c40f98fa71ede28c42aa916301a20802211c4bd08460e4227fcc4d1b06348a211c4bd0846173c27f89ab1476419c519857b0f9e17342e781c910ca219c7d38f97238a2b243f480cd24a628d227fc5df1fb226e481a84ff146606b43d98a350af6107c334c1c9246651e2211c4bd07ca419c211922b15cd108e08d81c30af601ec211877b26c63d4a211c1831462219c0e440d18cd2108c3bf878501a21bfa25ecb23097a2c5c2ba8f94897b12f4591459fa956497a25ec587097a284451f44bd830606b48e48b210b9e17348338b050af63f4c82c886510ce21ac2cf85a111d63e5c51891c511c61fa43bd80cd0dae37f47b68403097a2c3a9bccd4526c7360c647496f92de2b748d8cb1d1f5f48ac576496fa6a2284c9bc48bf8f0e439a1c8caf124562b820cacae316462bcc1bb8195162e46c44b788bf072106565718af3275227f44fd82310372173c9b1819507d63eba9bed22b15453ebe7d788c727dd4de65498aa324562a429b7cadf26b748ac577535194a629449158a60a69352c464753398506379a99bc1bd03f2089a98fceef279d478e23f84f7020e478a98bce2b0712374a0c0c36503014c0e637811d1a154c063799424a5ff113c2b748618072218296cc50f0dde1d9a96ac7cf2861494e36b8f6c8ddb1bb4252400783e2001a393c6350e4e494a700c22f1c011c36335870c9aa300e46a8478b80721e2a242c4cd090942d659e90b49df3038c77c4a278c72289a598c0eb16614b2e0179564952b02cc54a52c78e764c02346c6510d19438e14694a6967b0ffc871439f873e2cf248bc02d122d1de63db8778a52b04e4a99529185fe557293fc5cb2a8d3c5e0178f16a4bb18fca4a496b8b0625aa857c7170e221c7400f863496f71c745bd85bb215d496e77187110e2e527400f8f7488430fec21046738c2e19ca92cc50d269135661468d58992f0a0464b478b8c8e1e2a929c4cd26a1493e1b89336a49718fc965468d8ec21a32506c665141938f62e6955a9943328471e8123279948de1d2905a876341d41d88538a46751944325223896a4ffa61bc11f186d481680689a6a4030fd438551fd9f163e9c9f751e78746479a8f9c19b26dd47a69298c1f16ea06728f3c3a51ea5478e6618162a3af3aec62351c58b9a3dbc7cb95371eed424603d8b7096bf2d7c1929090a37f05dc25d4ef98a1e3be2460c48320ea1034283819124fd12ee0dc822f1f6212ea1e1c1ad0f661f4c46088c71f4e0f0c1ed91bf1019438e30e862f21c540f62498e888e171c2c81e506d8f3641b28dfc2750582507a8d9c7b923261e8c3c887b9034e4eba747c235275912f6274841f21f612f408e8735089138ee71d8ea71d1d204e3ea8812a06736b46ae838b1b31203e86b83fd212e1e6c2eb85810a3e179c3dc8ee30faa40cc40787cb0d863df47ed87790c6a50641e581d308a23ce2659c7b919a632cc54750fd8ef643f28d4c7b919a65154659d1931965468eaa08962a32716043cf86a50f950ebe28783ae92d7065c9b7483186fe3fb23a4c7491062253c2ce896aa3231e8c2c090fd1e4d3ee63cd8ed11f71462e0698b70a29b16043d195309f7345347dc51859fda3c1a7b3c5071ecd45c60c88197220d105620a853ea2bf04249d2515d8b5a07b49fb5041845e41028acc5ad24b9453e267801ea29b1f6484b879b0b02147c92e941902de43047fb920f0f95452683a8f8d0a7144ae126824f067d44a684b879b0bb21f5470f8fc10ff544860bc91178ef6512a889c50928cd1b1e36386faa1d3100c87451118f9e2402878c01f249d43a623b84a4a1c72eac20091d7003d437e1738cb8a1bb16e4116470989ba43ecaa584790e11431e2978e0ea17f1abc87985151a1e1dac3db86eb263d15b62df87d7044a25e42af856d0f95) (ReplayFast.packedGroup 6 0x43aea508da8a1d3101c01c8d4488cb076405484650fbd437e01e81512625429633386911226533a851c32d1c15426e1429059862e382a825c73525c540f61918e8aa06b492c705502d805203549d995709def02d435e8d450dbe00c477b4fb9825a00d47dc80df0c0e18f44208e851df634ec7cad2af1c453bce21c8643141e0b9477988db1f723eac08f89411cfe02d468d8f951c45406632c82ff18ad3ebe0598fae9fb33a2c1628e229f7300d4096919d01bd3ebe0908b269f5700d4a8184069f2b119c19a8e851eef289c74543d180ae0f4468d4ef3806a0b945078ef301bd3db619a8e8a9deb0c8468d4e338166182402d8e329c4305140544db9887a101a6c1ce23016a4b9a518cde704ba49745184d7d8ce20ad4875420b99d600a471c81291bce35cc147864b0416037a5fdc29502524aec7118029088218f49728bfb126e382c41e94a9183f0cb468d4b27887a2c9a605c3291a352fb606f8ef529b12c9e31e92c293fb02d405989fc959f284473f4a3185063a149848e0a945b055c6d44a1182ba36a24fed04b1a3527a622e8e76937b0bfc60b49b98642382a4d9c7c300dd0b1619a8d1a81ab02cc08e80d485873c2c77d91ff05860b1468d80050c1a1afc13b83d11d1525be4b78e8493572344647466f855a0abc45f405d8cde017413b496f8c12382a4b0c31b1a35255e95b8e0a921f506c53e490191c639c2472c2d306e9238e53783ef14f922fea5f8e8490eb0b345f64865850a382a42bc86510ad21a6145828305123a149a48de690cb0fdc9778e7090af2a8c1fb92f31ce120ce16d8cea8fdb0c8c70547e5943203d453947858546382a1f8ca9f16420fc457747839dfa4b9a3a4c7430cd318e4ab145a39bfa10342018b0309d203421efcb7527bd034603d857b11c23fe406843b78a3a49fc87485a2832b3e2c1f78b26808b3e2c1f783de800f06540e18045000e0edc0d0928915b90fa61698e891772539a1dbc04507820e440ca8d45039306143c24007808a0f041c881950386001c16983e903420edc8ad8ceb01a607245168f550926435a1f4cd45030a2b741f48ada8a17054c6d44045800e0e440ca81c3030635140d083c10a164a24a0c841305a627ac3348749008a330c5fe81730f36481a3a4c2d319d607249ca83671ae507261698e890ff20b9c0e4450b8386060c6a281a1076e0b4c8ad850b19d60b4c9028de705ce0b6c74493931c451b1e0138da48bfb361c65c82e11ab5151e6d290df1ab50fa616992051bce3d5499a83e9183e33aa1f4c2e720790f061e08391032a070c0038add07d24a240d094f315b50fa60e182d31456151c0698d4519d6061456d85d107d10f06003819503860e440c18d450bfa2c741e08aec8cd30b4c55c82552a3a379a2fec1a12512151e16981a1240a379c7aa84d70afa0edc8ad8ceb01a60b9c51f8a3d20ce40749468e890b9a360c5198a3b146a124ca5f8705083e1d22285c2d3147209040698d230a1632e2298c2891b95142e1db915a8723001c16983e2832b0e4456e8faf03290fa62be91e88723065400383e9072226ec7cc8587041a47246c884f3046e54bc2858adf14562b6407a909a8a17142c3348a368a1707bc8aa872510de23921c8cff507210fa60ca800726a20fa42858f99137654b411884d7143a2a4454d80d30b96062c100886f10e621d447588ff10b625448e48a9f06a204dc28284f3152e2a642b9841f0e0a14c42208ace8a170fa42858a9115422a6c3e791d3117e151c2b98969152e3e9c40286fd23922a7c38292731531142e95691c90462161c2e893c50bfa135c36343e9aa5e0b4c1f4878315421f3c7ce8235143a2a842e7851f0bc60b4c8e48ed10a162a7a3c1c5cf0c251b1e11881b90d8e0e449d4936f0fda1c1425e922b15b11b1e51e8a3514761f3c2fc89568a171b7448781ed0d8e3a22265cde319d20b6c7104195800e06542658b1c826707bc07a813310aa215c4348f6f0b224062265c1ef14c2162428584cb2a5e26eca968b1709ae28fc2e5820710ea216c3c18b21026603d49468b0e8f0754b451f89bb09ae424c1e58b0521462afa265c50b15c607bc59185cd09962c5c0c5820910f225d4a2f91c91641132e59185cf09963b72285c0d30a15132e11a8a3f1c7a21e44ba91c916421f943bd9518832b065458e41c9a42a379a0caca61154608c47cc8194800f001c0e484cb1fea1e0c0bc8183030a2b843c2d09715b5132e0e4800715c6132c579477f859a302c1a241c98392001c3bf8add1622062c3c2477f8efe425c0bc8785963a1e0e0f7872522aa21bc83b477f96363fd458e46ff86e203ac9e541c9800e1bfc0e4472587e651aa37fc6ff0e4a1dfc75e8ad48eff54b40f7877f22aa54bc4379095146d1dfe2c383f3203a4d6c817922b251a2ba2392cf9913760834852823714ba42a4280870514ad1bfe5308ae303de54bc58b909510de3b94a0e41c98392001a334c1ef24851556647812919d507260e4855395c23fd457141c98cd2161c8e485550aa60722334cb231f362bca2aacff5163e0fcc817928d1619154e7fa92ad1479142e9568a3e884f1304382820f0e4a154c478897f22c507267fa8a5e800f001c4b781c915ba2b8c2138adb0b9606148ec8ad4884f174c2f189c3084d0726003896f2362072409844ff80f601e455944bda28a)))) (q (q (ReplayFast.packedGroup 6 0x119c8e94f959c7223e4105932305e60ad40758e891d161ce47ca8769151201848754f9584164c3486f45f1825a00cc2f8925c9ddb346c19a8e2318c71af48fb94ce91f33a2471c88f91cfe1d146f382e30c8a318c70582831dda3a2c7818d1b066a388c35e86df127624fc77d888b260a000ca8a4f038e8a049c78183591e2a4ad2776c28305c61914a6c893b127e3c2c44592db00025452631ce891c7223e473f87451bce0b8c3228c6306760cbc68d8e231b071af477594d498c73a2471c88f91cfe1d146f382e30ed22a24196830d14d52a267458e7f126b346ca1b84b5151123e67448e391bce23e467589351c162fec742874305223bb435c86bd1d160cbc7114935806638e4171864505065454443888f11223bec42389430e1e24d25fdd309041524d679f94db1fb123e67448e391bce0b8c322820b092a39dc01d83bf1d0a1d0c14895151122250c489956e877f379c01d8e891c720b8c32286850472382c141951524761ca444388910ae63c2c4a194db1d160efc186844b857a2aaa1dfc4d700ea2fc45fa83351a364b7c02e866d0896237c48283bf07a30ccc738423980ca0aa486f420b9c72323c105823907a20b4c49a8e7f025e28a46758ba711f23a1414a84431486346c19688bb1c15290e01480b329524ecc06b48f9991e38e4105823907a20b4c49a8e7f145233ac0148ba7025e23e4705805705122fec7458751155e0cd468d81630166035c42288411076212cab380f909b613644dd8a4297f70a2402b8a2919d64fb444c883d2ace10fc73b82b31ddd28a625092931cee0a0421f8bbd1d0a1d1ca44493585a619641258493093639dc6758ba7005e04a436489351d161d4c19a8d1b00aa02cc06b884510823bc442594031d0a19c407c84b10666209a49ac49b19d604a42498e77005e2fec74288f91c164fb444a884301ae02c49c948f98cb20a7441cd4d127250f4611c820b191e38e447c8e7f025e20e4675802901be2114420882510763bec49a8a291d0a0a542219567205a0f42514c20b047238e464788f9107233ac0148e7f025e037c422882510823bec49a8a291c464abc3068c631c16015c144827698c71d4433886c30cb2092c19d829d1e722f7e7638a698672209a514c2390416285e17a8130926b33ac6478e391d164fb47058d831d1638e46478e7f025e0bd41968d1b02c650dc25a8a289073323c47c8e7f025e128418492931cee10fc41c846f14d120e60178281053a382c02b8837810a20dc41c8f0b11aa101c302827691f3124c24d8e7719d600bc09480df108a210442388251de23bec45894031d0a23e4705805705124fb474589351c464abc306827691f3126c67584931cee092c33b829d2ae610e42788407003e181c32392af1d1a388c3648fc318c508e61058c8f1c723a2411c8ceb00520b9409480df108a21044248847104a3bec4a188b10e1e388c47c84a9009e285c67582e5005204a406f8849128621044228825108e22c477d870f1c4623e473f8745256a0cbc705828914374b7c1624a179cfe3a2474594d9144e1904742951f1d1923e617288f91d1624d6094832f1c160a241aa48f9a9b64fb451386430c82382c7428e771d1a0a74027845b26f61e8c89c42399d12082c6478e3904720b4c4ff8a1b1cfe23e41978e0b177a3a1446892c921c523e66478a1b1cfe04bc7458a171dde0a045de8e850c72110c8258931126e3c2c47c93ed29be24d250dcc8f092a39dc50b8e8b065e382c65a8bbd1d09285e73b8643191e2ef4742829511fb52fca019429209508e67448e39047239fc3a288fd14d61db45de820a91fb38e464782391cfe04bc7448745041603ac1798a1b1c461da43b688fd1a36535477d88ab06b523f61058c8f1c720cec7058289142d08e6744820b191e38e424a8e770c8608e45de8e850e860a54a5f9585280508e624a8e770c86082c6478e3905e6388c35e82391d0a1d0c47e94028473082c0758e39191e2f7c74584951cee126411c8a18942f0acc50b42398ce21d5c1058653191e00bc321824b1c722fcc5fb81231b52346c19d84c91c16015c1448f950872419c20388dd107e021c0e182390446086c36588269f2b082c33887570ca60acc35b4bdf892a39dc32194db127624fc7858efb1de24fb4a018e0b1d0a0a7499282f31c4653545ef8d1a8417323c71c8de7005a0a3c90a90a319d635cc10581291cee037c24988451082211c73f888b104a3bec45892bf0c0a181c9198e8b1f2a0cd41978d1b25be382a919c1292ae9428e71c8de7051e00b424d84a11cfe39dc097864b087e48ec2038bbf11ba20fcab880851a36015c85152159d12323c90a8de71c720b8c09852159c723a246f3864505c600b414795151122250ca6d8e8b111222b41869209866a4ba468d5205a58e3bd28ffc845111628c28f4c1e3048115363f082af111a53fc1378eef08720e1c3ce804b1cee3a342a68d4497f71cf45fd51d9828e36a2790cf210159474e3ab8d7c9d6b05246d449478c821b7a49acc1f1c150a8631f8e7f1a363a2c39d84b50d7e3ad44a3893505420a0479094dc854319949ff86911c1610e41508d42a38b1d1c5fc51b18c7e199cabd893112663c2c4448277000231728ced209110e3c2c77d94cd113e382c68d82a9134545569118d1aa283323c73b94bf005e18f4ab8923525c9) (ReplayFast.packedGroup 6 0x9bc8078eef048a19ac0258e771a8a0fe432183a9072a3a34105ce6503a33c8c3b891d081bf3a2474580031bce037c64781d119d600cc10583d3aa0e388a154d00101b9082e6f380031d163a2406f8c8f03a233ac01982bb062e382c18d8d1b0166331406e8e7f108a056c233888b015a1f140ef8e8d1bca35120e8c2bb1bce19145f98bf7029e082c71182a91a36227c45389432916536473f846721be074405642a98c8a01844d190df0872118473f8e7729b200ec46b84068417379c32286b905da0c6c18b8d1b1c1619ac1058e7f0e6e536425a8c491275082e15d8caa81bf379c3228e8b000600b41058ceb01be382c19080051a36388c98880d48417191474580030552388c1058359805a19141908d1b113e2284453888b1de2250c13094d9100239fc24a8e7708161e1c3e28e8c85531914002820b9c16037e1429012800b0c5c001c20b0006037c02086590c760012000c6670e8e18f421e8000800b38e40028e7f05523a143a380df07a6000c10585f119d604b43c18e23016a036c42388b106b20a041458e0b00ca4c523c1c65900820bd419a826f1a360a6c4ab45f19c721d1c25092931cee0a0414d863d087a382c33380018d2224c44998f0b11aa09dc00084068553037c1e980051cfe000c1058e3926460ad416983091e7233ac21c84611f7239da06fc3d3000a39fc0018e391bce037c7428747055235cc5df832f066a12847058d1b1cee10f492542a99bce38e406f8e850522001473f85f10005037e6f380030e1a38e4105800307a60aa47058283000a39fc3c18e230f1a33ac019812d01be2114420888b1df6317430393408f1b38e41548e0b0506128473b923b08720af479c42a98ea219c432686c3049a0aa479c833b17bd1e0e1e980051cfe000c71c8f5119d600cc09680df108a222c41283351a360cbc705828327a10f4e0028e7f0006082c71c8e8b0e7e0f4c169870d0082196413782810536382c3c18e2317c21afc49a47838cb20104137829b1c164c8c7428f5119d604b43a98d1b096a38ca3a9c0c527251c366b98f51177d0f4e0028e7f1c723a2c39f800304160f4c3a98e850f06388c35f870d09424a4c73b8281053610f431e90a51c151e0e0028e8b07a61d4c3b580031cfe38e439f82f514d51d4e0028e7f0006082c71c8d3b2646388c184870d8d7e33ac957812d016a23e445243d3800a39fc0018e391bce0f4c74282910be317c467584a108971e3473b43d39bce001473f8e391d161cfc001820b17f6382c14183d319d612842258e771c4648ec21c919c87a700cc09683d301bd112e17c844a828b4b849db80d6800b082c00280030cb201040a2863b85a61e0a0a2c003000a196410580410496126c67584931cee00d424b8e390e1a3a2c3a986c31f863a1431e863b1c4602d406e8fab108a10e441288b31c16182468d8145099245a400f85190c26215c19e870a916701041258065053619f4054833909ee209a31dc20b000a1c347458fc31d0a000c32c8041093633ac2498e77006a38e417a833504de346c14d8f3f0c76382a386c003000a19641058041093633ac2498e77006a1c3471182f50f070ac4137470d816a1e0c06e40058006126c67584931cee082c71c8d7323fe00147458003093635cc67584931cee00d471c8f3f01ba346c05a8a88800b000c24d8d731bce33ac2498e77006a082c71c8a31110e223c78588471e7e037468d8005016a388c1968e0b05064b6a001ce391d123e5474287430c723bcc73f870d19d60b9409680031d1622cc705828b0cce4adc7764bed828236a2001c639144e2fb44a0800311f3211c06d470d9de639fc7448f951d0a18e471c874311f2082c38688b31c160a2c3338d8305a627fc19a8d1b0c12226c4898691087a39dc1588eee9b073c0c7764a89866a388a459ce891c720cec68d832f1c4627fc6c1470d9f2a3bcc3b68e7f1c723a24742874304163a2c35c870d05a627fc4598e0b051624d691192951a3522ce7458e7f065a24d2386ce891d161ae477984cd1f2a1db473f8e391d0a1d0c10588f90082092c5448a27017a04e4030893b1286009448888b3205a382c145870d141a13741ac502d80c201045f98bf7053602a49c3858d036e1f7a779ce891f2a3a1431c8e390e8623e4105805919d60b947798e8b205a382c145866718c6388c19a8d1b2147047c95b4ef39d12082c47c8f9500b233ac7798e3905ca3a143a18a271282250c42388b32146382c1458356a1470104032829b1c4202a468d811b0166036a779c20b1c723bcc4f440599d123a1424a8059214618e471c8743205a382c145866718c6388c17982b1155540b6032829b2629016673b8e891d0a38e4745902d1c16428c14586650c721d0c5138059127d40b60a880411d12019414d80a9014a10e481690a385a62f244ff502d8c72289c49f8ef103be43a27cac8f90416194c15a94b11f2a40b47e184a925524e64a9c502d9f2a23e410594b1056a194c0208bf317ee3a2c816876909524aa423086b70ce635bca9c502d9d1238e47ca8ceb041623e499182d3056a01042338e211a3602cc08f80db1092250c8ee8fd9a9b619047464e2180c238827cac20b11f24c8c16982b50ca63a2471c80eb05e6388c35e8f951f8639fc3a291dd2732522c7468fe91a8a190495486df1cee24fc7788f229f87)) (q (ReplayFast.packedGroup 6 0x250ca0186df1cee1d040e8c4951cfd0356744800500061d64338803f1c1603546758245111a07440018005063a388c16f80b500520aa2122c003000a00fc70580d519d63a246f382e704865424711424380060c7400241d1991e3f0c23084a882ff02d416f80dc82d710e4778883b141e559c73b845b1cfd036e17394f1111e211c1e9852c81ab19c43ac8e892676379c18e8e230d7a0b7406d8281050a323c1948d1b00b602dc49388a102d6035473b416b80760e6206dd33b1bce0c7471182dd0ce21d641948d1b2a4a221c9f3825d191e39dc15d80d588c23f2201fc0050646000a002c0031d16036c0029019191e00fc74280d51c160a340b58ceb13fa00a465a92f11cee225424988431cfe04ac06b416b8cca323c24d84a11cfe39dca5f873b0c7a560ca0140d5807e3a1400180db000a406464782ff052e4a4c7778ceb1cee52fc4fe863d2586047477a403f8006036c002865905fe3a2c157900f04de3bbc0258e771a8a0fe401f8e23048e1afc06a8e0b0cd64a441ca8e8d1cca191c0e840d5800a036c00182ff0cb20abc8cd403f800a036c00182ff0cb20abc41c400581b63a2c0018de701aa091474280051c1600fc68d831b1c460b6c675849b09421e0473f8e7711b61cec21e89372af500fe6f382451d0a001470582870c7e090c06d8e8b0006016c9708895108623543c08ceb13fa00cc22580d704be04841c38e7f1b52124c73b83f908162084293816b02fe351401f956c8f0318fc24d84a11cfe39dc01d8db8800b3a2c1228e851bce18fc06a80db0006001471182db19d6126c2508e7f1cee00ec21e840711a62444902444b9d0a323c60b811d1486110ca5f84931cfd091606a8de7048a036c74580030eba112c70587811c460b6c675849b094239fc73b8785191e0aec31d47858c9600ec1428057087e523496d47818006036c6f3824501aa112c7058e8b0636346c02d878119d627f4019878d01ae2114420882510964b8407c8285096a1e123c6c11d02421e16647931b1cfd1e067a880da889719343ae8e8b0642409468d8439062e388c16d80b719d6126c2508e7f1cee12d401d864b080e234c425814505434c24647414580aa049407c40d59bce036c06a8e850c7e1e0471181451c160a1c1508ceb07a6487c95e42a1893612842258e7e828b036c2f88c8f1d161afc1228003028a126c190803d029e0a8407745f1922e223c42388db07a6500c2f847819bce0354742863f01b63a2c001831b1a360014705828725c22254444825d257a17c673b83e9894233aa06acde7048a036c74580030eba035471186bf07d20a042f88e0b050a323c31d814599d627f40a2463b829e0dd22f8c0db0c9a000c3ae8e8b0642409468d8439113e22844528ef1108e0f4c67584a11cee00ec325840687d3388c7458aab05760a8c6478e0b118a4bc467588950942222412e8e7681ab000c06d8de71d160c6c68d80d5062e382c02d94d719d627f401980dd108a210442583991cee124c73f84b5024203e21cccef11116090c1fc864b0816208c130852702d605fc1c38d6d1a8903566f3824500060c6c68d8e8b191e00b41cc8ceb01aa2114412909b15564b843c243998006036c18d8d1b00aa126c25080051cfe39dc7058125087e20ba122c0db1d16000c169830305de33ac71189fd0d7e0516a8283d281b73a2c0018e890d72036c1698145048a388c12382df05ba33ac6f3933b27360ab493e8c571d0a3a3477786370cca0fa473b424585a63a2435c8399055a4c8c93e8c57062e3bbc74286370cba382c73b86651d1a09141f4c3f9041754741ca820b1a890e667448de705ce535c675414581b60b4c7458e890d72000c64783e9028a388c12382df19d6011c99d8e850c72199439a83991cee52fc06f802f23420a049c2826b1d1a0e543b88e6487334cec7428eef092a0a5c73f8e0b088635620a2cc8f1d121ae400183171c160e6474286390e6a0a3406f878119d600a431d8d1b023a02cc0a2439980060c5c7058057048a4cec32982af201e33ac1378eef0052012c73b8d4507f20c6c68d811d0166035c4228ef110463c8c0b68e8d073239921f4cc8f01b63a2c74486b90006379c32282e705ba33ac71185f11c160a141f48e850e6a1e0e06f8781892a0c6c8aa8e7e87d33a2c33582851d12036c16e8e2305ce33ac01686450d7218ec68d825f25c222541f48e77092a39fc39b922287d323541c38e8905ce33ac32282430d720fe4965840b121a39fc29387810ede126474683e91f7918ee18d80028be33a2406d8de705ba001471140df991e23f473b40db9d163a2400180db1d0a289c49d893f1df63bc406f85f1191e18ec711889f25ce346c05a8ceb05fa4a5231dc2ad27b20bac32e865f1d1a39dc791951d1a8917c606f8e8b144e2504423893f1de224ec78594031cee17c44688e0a8be3000c14b83171dde388c17e8ceb016a00a406e40df9d16289c49d8efb1e16000c6f380df1c46227c68d83211c160a1ca6643d380663d1206fca27127e222c6f38917191e24ec7858003000a382c14394f125c233ac68d82ed2529036e7448e8b0006037c99d8653055e33ac1e98c8f29624f6471180b525ce229442380dd01b600c401a811b1a8a39dc9cb92a908c2175482d80ac87a7000c99d8ceb1d1600a41e982af0ca61ae418b82eb1c16) (q (ReplayFast.packedGroup 6 0x538c68d8e211346010418a46d385a60b941718ceb264a379a31dc04126f5050e16980ee81bf28f403e8b02819f16b48d6405b81be382c675875911aa016c74480cf1bce2aec1b181310c761b7455e40cf806653c4447883d15762ae40678c8f0286056c68d8a951cfd033e08d8057010a1394567405b91aa1d6406f8ceb1c163a24001834b00b6289416982eb019e388c35e8c8f00062aec55c8a2112b213ac4928e7f10ba27a409a86d31d09235606f8ceb1d1223541b8813105ce4c7c6f348d58eb2037c46a4a2595563bbc0698a230dba24d48308a24819f000c1ba8a2105a60bac067811d1c46346c78083291d150fe602b83f880b7382c3ac80df19d63a246f382e715560c4ca7888871e160c6c513805b1a35289e18e92db1d15235667580031442034c1b28aaa8eb33a2470580df19d61d6446a8285051a00a46f38e850ca61f149cc8e8d1a8a36a4513811b02ba051c73f8d1b01663314745831d1c460b7c8c64a279b5209041ba83c905a60bac7848e232b0e39da3acc0df19d6382c7448a270eb223566478a2d12211d666758e89051a3a143b087591cfe3a2c6628d1b1b52051c12083c911aa12a2513ce0b1bce0a141438c8f1d0a1d843ac8e7f1d16331468d8143122127a60208fc308ce14640548e2126ed26ce49a87fc92af313465c812b1b4124de2c0858b10c520ae2d5882a8c571ee43158ad0926b16ac7d649278b5a45ca486c1b9045918ee3fc879d1a39037e06f863b05da142e28583748c77037c4868e231d12249c6f382fd0c75249e16e93dc921b037c744890d1c4518ee705933b1dde3a1473b8cb50c76323a486ce0b000603341a5837505a60bf46f3890d050a323c488d1e91b51243655d8ab91442171c27595291022549401b88872a2923f6771832722111d8e120822881bf1d8c705836b063a3a2c74480c105da47840778de7009200f43228e77191e0a1406f8e850ec21e1473f476391fa382c1b582fd1dde39dc99d8e851d1247841058cb50ec6323c2838d4291fb0d947448e231bce0b74098456996be447c2b491b891f30c8c18f8f5891af194c78d403b8c5e1004783803a91ab197c027827106de09ca45ac8b51cea110c64248b5887a10fc6444895912a3a02459cc5b19160b7463641a382de074c0d14821904239ea458c58f07992106333863f0d1e491495e427b908209ea451cd19194a0b9c68248959bbe0b7470e484190820a1c1468c5a908b341416e8d089083377c64482851c0d20be28f88b49043386c16e8ddc8f1b0ccc3854781a606335a0f2c1251a1507560f281d50add1afe397801f049e0ccc6bb46798026002c05544659146218a1cfc465073d19be58d8add23d62c422f8c5e92a991536896822c88cb04bc0948ce2889719e42b74005800a321c0938c348817011c02784ac87f300a404243d380a62d221cfcc2b025a326a1ccc2cb1856047c61a42cb824604a4652425f825e3682123c55b0f95090e78293ec83b319dc3e489b282ff0b8c74040d580ca00f40a88464807f00fc62d82951bbd00fe148828f191100ee1ff8b72800b04bc0918d148007000c00280d50eaa1b0c01d901905fe196464786fb02fe3a1401f828d0fd900fe001800501aa1d5401d82ff0cb21b0c37d817f1d0a4064647803f19d627f401483231c16015c0ec84931cfe04ac22180d7276602120ecc003000a035401d82ff2032323c3aa86590d861bec0bf8e8506460aa4705417f8ce2153201fd019191e128499d92931cee3a1414b866f0c7a500ca7b8e0a8077001400180d50eaa2fcc5fb8de7007e0a0406d8c8f0646382c1438e850c9a548c79c843908d211843e18e770ade090c01d864b080e388c46e884902fe33ac16d83d282ff00f40a781d881b7379c14287ec807f379c06a8005000600fc64782431c46036c675803305b60f4c422888b18ba097431f8e771d0a0aec2308f3881b70c8c7058de70606053c1948d1b01b63a14333878129463b9a06dc2bb263100fe6f38005000603543aa803f1c16015c06d8e7f0486388c0bf8ceb05b60f4c2f888451d0a20ec32686712ace10e46e3417f80ae00b42508e770c9610fc20388dd107e02140928c0a81b7379c06a8493093639dc675864b0486388c16d83d3243e4afa06ac00500063a2406a8e850c72082c67580db04be0a041238c8f02fe39fc25487410cbe3bbc9ec939905a63bdc711417f800a000c1238c8f04be0a0474480d51d0a082c675815b06520c7468d8e2301660b7c98288a5108e05fc01a89e91e41097e00180051d120354742820b19d60c8c70586670646382c1948d1b063a388c35e82df1e65091e06a8e85007e382c00180051d12082c6758029048e346c059811d01ae211441288d0848f000c194800481b7035474280050006379c06d82870fd9036e00180051d120354742820b01b633aa105c639063a388c12386bd04be379c02382fd05960a049c2826b1dde3a3473b83f90646382c333820a8597097c6f3831d1c461af41cc8c8f0646382c33382fd055a3bbc73b939b1d1a0c8c705831d1c4635541938d1b016e3b9c44a8eff11aa0b2c7918663073e35121ccc25f1bce0bf41918e0b073239fc871893311aa0aaca018eef1ced0e6624a82a9996a39da12fc3231c160a1c1918e0b0cce0c7471182dd0d7a3ccc60542458c72245c447889111b6) (ReplayFast.packedGroup 6 0x379c0448e38827300bc18b800080b30b9c675402f80063a240008e2300b21ccc09c816b1c721d143a187391cfe3a147458fc3053a235c19d8c8f0872116c68d80551cee02dca6a81230c8600bc45088a51de220ec4288a0f0812020c5d480f682d704e402c8e231d12000481e87330d7a1cd439b8e851cfe19dc190933b111a346c675843908b602dc16f8e77058e2274507413980b2388c74480011bce0b7409c8e39061a1d0c74282a715560a3c15041399c463a246f382dd02620c4c000903d1c463a246f382dd00b2000439a87371d0a39fc11c8359191d03ee457888b258103661ab88ad122a536a044c28f052205aa02cc00100b20a0406c8297053a0a6c4ff8c8f0112346c19d8e891d0a18e471c82811d16199407d835680b3388c744800101b204e471c89ff02620c440e8833b1a36535477d88ab06b6048c0938c8f1cfe3f0c02c41d1827227fc098831101d6000409c81d11c722fdc5f98a3b1b5209048f481d703ce323c7ae812327c2346a0e8cbf717e607643b2416b85423a1209cc0d91d12388c35e80010642346c09c816b19d60b7c40f92eb1cee229c0278943292e251c746416b85fa142a09cce231d120d941b5813105be33ac5e180ef0c2e09fa06cce891c4600046f382dd02620c341918e231d12379c16e8131061a3a2c74482dd0c8a3a2435e80010642346c775889e807f00fc6e78c6f052638c2002c00501b231ba077c009002603ba02dc2d305a100067058e8900020a040b58e8500b638e43a1813919d60b94098831506220ac48518d1b191e090c7b6413982d63a14744805b1c721d0c70580010502074409c820b05e6079494a811b17f2346a105ce891c721d0c31c86671c4627fc631413983a205ac7428e8900b638e43a18e0b00020a046f382e30eb2346c09c891083a305ac7428e8900b638e43a186391c1600041409569191d016e744816b1d0a382c333800105020744675805b055a379c17394f10262221c1898f0b04161cd450d8e8a84170b9c420405b8002323c15581d119d605ac7428e8900020a046f382e729e204c444883131286016c68d83351eed07460b58e89000207440a782ad007a3b646f38e2305ba4ec20e8ce850c72382c140824505fa011c7ab8d1b03a2082c3338cfb0d22388c498831d1e164b8474541d1991e52fc22181d0848b3a147058de7048a082e39a820b1d15091616582451c460c7474586b912c20a0491193ff249639fc258843906ce1462122cc8f05ba1af412242cb8c720a041b7813105ba082c7118e8b0d721e0a0b5ce8900020a041cc8e3902d61ce474583bf19d60b94098831506220ad419a8c8f1a360b2c014846786aa22b44219492877f3a241cc8e3902d61d1473f87391d16000435a86ab0d421ac414083bf056a323c23380891a3604fc8ea446783ca1b3c27b86bf0e61022671c8e891c4627fc35e808882d70e6471c80010d623a2458c816b19d60b9409882b3062905ae00186b1019a05aa1dfc4951cee38e474480010502379c171825d0262222418688ad066a346c1aa8123077e323a1fcc4e51471016ea78888f108e0b9c016805a87330ae4000435f87321e02162cf2527d90b0ea928f2c83cb030417991e082d70f2c1e38a5d15be53940c1928081b3079471740878882522202ece1b2532338a02dc0b3023a0362015c7d52471000602d8e891c1638e4162802b1d0a1d0c145805d010e01040008aab02d633ac18882c32146346c19a8e211d1610e450642c39c720a2c6758e890e8639fc09692b714462fb468d416b9c723a141458aab1d121d0c02e80870c7201641798e7f1c46289c35e84392149000602d8e0b00563a1402e8e3905163a2404382d305ca3bbc6758e7700b2000473f40879c720a2c74487431bce0b8c555831523620d5c21c88af134620943048d1a80bb38e4647828b00ae1d24744402b80b6382c1628e391d12119c0158c8f00ba2aec3a287391cfe3f0c745405d8056323c7448e390da6119c5558de7062a017473f8495077e39da02ec6d3144e10e4230923b1ced00ae16280031c72119c74486d30eae00ac73f870f1d16235c21c845b1cee0174675812907f24ac4507405d805639fc36984670e1e3a2c46b845b1cee00bc321843900ae2aac5f88bf50a92011c1798387292e388c74686bd080e234c46c88db11ba3c2c77d82c312b6250441f94cf00ba4c140fa86e1010e183c33681ad017617343f187890a52242a044c123257100ae02b84670da61d140978ac104860d7c74588af11ae20ec0b58439010a0224015916b200d1d5e7448e390da6119c5558de7061a4f9c44388891e1622b49f692091d151c3e39c824288cf0a0c14488691bce323c1c3865323ba4e641ca8e8d1a8a39943b88925087211846a88e76858b38e47448733058a3a143b687650cce18e414595210d1e346c4988f0b1df626ac42e833500b2388c3878cea858b38e474486af0da624945558a25191e119c3ab8e7f145a0c4478182c4945b39fc71c8e89144f268c7818d1a944b1abc49286d30e66090c74587571cfe04bc1af88af11163bc49f38f171bce39dc4318f090f460e9ca25492597ee2fcc141828910d2379c64783c900821f243e180ab11ab018c808485d9c720a2c7448de705c62aac18683351a361d66782860888cf3a2471c86d315561ccc3b48e8b08ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39fca43812b07d211ba001c02f0002000c04040b7857200ba001c003093633ac06993b0810b207c0004081805e02041908081005e382c05b8e7f01f63a2c0428de7055e3a1439d91d9147502166478281005e020418d8e0b01f63a2c9788899107a02dc73f80571c4600b407b808507f228ea07dc081065200ba07bc36d027a20cc09840b7991e015c017800101020c6c711849b029633ac51d80b71d0a1e0c46540b7800628e42e38001093633ac140834b191e1b5c34282af0f7e379c51982db08b64c7473b4081805e323c68d80811c160a8c74280b71d1603dc73f873b088612d407ccb011d8a2c2a07bc02f0102382c1518e85052e379c647802d0502183a05bc02f0fda020614080811d0a323c05b87571cfd02de3c28d1a8103323c68d8055050200bc1578de7005a03dc73f80b71d1612d49708899107a214404080fd038636a4106823a816f346c017852d01ee39fc647802f055e379c016800100aa0a0405b8ceb094239dc21f883681ef00bc1578de700020a04647849b0ee233ac745852d016f0b6c9d8402f991e000471c8839005e38e464780b701ee382c19d8e8b01f23a1414a873d157503e605b802f01ee2f6c70540f7805e323c71c828914422ae455d80b701ee39fc26f810d156903de75a8a20816f00bc71c8c8f0002346c02a80b701ee3a1414a8abb0e7a3a2c361832f0cfa03ec32c92930cda33ac5d3873109621e2207bc02f107e02de6478d1b00aa00bc71c80011c160a2455d80b71d0a18243a38667113239fc13b883d0eb102de6478e391c160a240178d1b136a26dc02a80010c9a03dc36186711e720b0c1998ec7104d00be71c8c8f000220e401780f9065a03e405b8e7f1c720974742874705021e34647425d805e0a0407c829d065a379c71c8bbf2a2e3c34000825d094239da07cc0b71cfe00bc1408e39191e382c3878e8b0dc204c4544805700020d5413b88af11561814306888b1df64b049a08de7061233aa05bc02f1c7202dc19d8e8b01f23a1439e8eb5147503e601780b7065a02dc14e80010936545a05bcc8f0002382c05b86d31d0902de6478e0b00ae000415f802f050238e405b8e8b0cd609dc169875305662efa05bc6c30ce2132419a8731067a190c2858985027e545a017ce39191e000468d8123005e3a1405b8e7f0e8e110c51d8b0102c6128423740b7805e3a1471c8d1b0502000405b87e31d1502de07c8c8f1a360cbc33e80010d8638e40918055050203ec32c80b7096219b439840f9805e3a1471c8c8f1a36048c14080011c1647143698e7e805f346c1408e39191e00bc74580f7053a03e473f873f096a50dc58540f98002126c6f3802d1c72048c6758d7308cd03de71c8d1b1d160004647812300aa000c5fb8bf31c164b84162866b11323c2c73f8277107a214445582d306ba21043648fe30bb2126c675834701664bf41f580f901ee422475b87050faa2c72017cc8f1a360a040178e0b053a0cbc07dcde71c72048c7118bbf25720d5430380fa805f19c400086c30c9a38e46478d1b02460154140802f06ae0b0c12782f50c6a036455742c38ce200043618e391c460b0c42382d3177e2abc1258408908f09dc30692b8805f38e433880010d861934647812300aa0a04423824f05ea2abc2ec849b092600bc00f8fe5130d0bd600082d305f20bd413b835519d6379c3029443115d211e71c82811083000424d82c2907f2fdc5f981d8903f049408e881e8c1f323c68d80550002124c73b94bf0c1d20e6094812f103f33ac24d8e7e8fc7124c8a04795835615e489b478d86ba22bc14c888b1bce2efc48b478981662f6479840b79c72000471180b701f2212c455835509362e9a154c28d13fa23147808de705a63bbc15447858002126c6758c8f023a0a3400088bb0f07124ca5f478180024a4c1818f571bce01243c28e768ee3000424d8ceb023a27f402b92f1113220f442894a901f210e42588da902ba146213bcf2f04ed1d6624d82d3191e33ac6b994a91dde52fa3abc44300ae00044688cb5113239dc41e84a12ace33aa387c12f05891b8671c800105a60cd45df8a29174d1b4e24982a8858b1cfc16242c39c462e9c16143d3916a0f4a35fcd0905b63412168c2d118551a4662d8c3b071231ea336c67d049a1cbc53444098cb2480c20486348c871cbc19e88268c1f4acca0145298e5e007c127878c8a171b0c1258659104d05d60ba837e88131e546c543d39cf2321c2208e7285a331b416d8c5a8597387416d8dde848b0b2c12282d0877f0104138439f815a43bc2c5806708d50e6616b8ce286b716043c887ca86b306f489a435787fe10048a742cb85963292168cd0b024238ba165ccd7024e338a006c00d06fd0a8617a8838848f118402186b7223635bc3394245825a047c68a4243973a2f1c1708b488473002c20d420b8bb2355c43d41e787a62f1a0e8c39f18de335c0958e2e82d7091c3414139978224245a440d98f1e362a044cddf19ca0b6c70e402f9eea44ea000c08900020a64000802f065e00040178c1f1d1200040178089062e38e4745873902720b4c1798ceb023e0d6c456891501b239dc02794971fb104e618b8e39065a3bbc68d8e7701b233ac0608bc30c320b4206cc6430e720b9408f94db1e2a0d6a044cde71d1204e40178001011238e41718645065e3a2c39c80d88113) (ReplayFast.packedGroup 6 0x419c2c4901d251a17ec26b813515462a4c38287d304ea54bc54d85cb25e61ecc464880d152225ec8478f6f165604c213aca9315462a5c55083e52a56181c54d413596422a7c4f689f116022c2c57783f103de107c07a87d3225e4d2c476887f11022154437903f11e21d5c1ec954b21f60b0437e87070b2211ec5958205040e0b1c018816d1142208c03b81b100be04d413a834b07ee0d02154cdd1164503e60228589251a007c2e894c720ce0aa41d18a19133a29c453987b914de07dc62c87db0fba069c07c952b0d0a2b1c53a81b314ca15cc03e8f8687470aa42e880450b1217ec26b928d203a531c8338a7114e61f9453e877f083e130c47a888507e61312154c0450ba2184c53142a3902601141e483e484ef2c142138b0284bb07dc53740459b62011207cc3a5285502063e78422808b17442c385ff20ce08dc0228081148a295452981f501f21f546c0880f07c6294452c89671c3d03e64c583e507ce1ee42c3928d003e0fd490088150f424a9c2df83a3072650ac0bb865101a3417c49a4081a24e0f948f38081146e286451e82a3145d02061f291e70ba2161c2fd84d7251a4724833808100f6034407c825d161a2ba458381ad0a15097603d85d10b0e17ec26b825d03ea06b4336857b078e21b455b425d835a15ec1e3886d156103e68e48b1f15de06b428587ec81a329e453981ad0af60f1c4368a6481030f945818a7115ce479c1518afc808b161c94691c9008a02045228a5714ba298452887051192294a040c045010217ac1c840818ba2161c2fd84d7251a472483380d0808b17442c385fb09ae4a348e49067008a423c0988081148a285452a8a5714ba29845298705083e0fe43e987b3101a25ec4bf8f6f11e2502c5954081808a17442c385fb09ae4a348e4906701a203e412e8a33146a28fc5208a2f0af61c1420f87d307de020212ed08f026217442c385fb09ae419c1a880d304ba2c14370909084bb419c2e885870bf6135c8478131035a034c1a8928d0f66097403d8781026e1c3c5838aeb10aa1c143e983ef1ff509763d98afb15ce1c140fa87d307de20344bd8f6f213e0804aa08afc81f3161c94691c920ce28ec3df87ec81a329e44718a7d121e29cc5388a6f0bbe107c2bd87d3010306b43d9880d12fa25fc47388f124cd01168e490670102291452f8a1514aa29745308a5301f2011452c40818ba2161c2fd84d7251a4724833825d010203445198a35147e319c51d40d18ba2161c2fd84d7251a472483387e301a2479c58b40d1a0ce161c94685d10bf6135c8e487e30fda1f3c154827701a225c458340d1aa721e8c0bc80d08fdb47248f38b128fc71efc3f18b0500f606b42858af28fc706143e78b2d05511efe0c285750a3a2c843c6cb0116161e262ef807b083e06b43d991508103419c04091e71629020651e8b0300f606b4040866c84bb419c2c3928d0ba229ec2fd84d70f1229f43e7825d14e11e268e48a788f0b46bc71e47838d1631023c0c3e127e204c40bc835123151dfe4878a788ee32b4c8a3475980ce3b6a3abc7d307b5018e03180671dbd164e2c987248ea71434254470f8aea06146c782008dc305e40c290bb162d1b4e2ba8185038d19b62ba909f030a363a321c0d313c1183e895877f004918362e7952a88af483c22b84368c133af45314607808a298a302c5df1415168e66184a881a337f420185eb000e0ec42d18b23160a42f427480d08b47149c2d184e904ee2c0a2d1cdfd0806149c30285a31f51181685e827701a30344439452d9f16294a285c575030a363c85e44c983de2a4a260cff5153d0f7e1a880d31a420f7c65b446789824202204cd89197604a462743f987de294a1f4ca1d146e285451593bf14790ede1f98aa086bb0ec452a4355a47a2e6a17ac1ab03de3f52162c5cb030a3d8a07bc5cb01ed0b0e26d886c857f475c8bb42a995ce25c457442a3835a07060c281c084ef47f457e425d92e229ca07bc0f720b907a68b8822481fb138c9a540fb90e621e447f89751e320eda07cd1fd14a503de439887911fe0eda06dcff5149102de093812d184902160958ca2810307d4578400380aa07a2000cc8f005e000c040831b1c4602dc74280851d1600041ba8321027a382c1548cea80030214745802f0002020418d8e23191e0c0c17f8ceb1bce23144dc40b7805e0004040831b1c46000c64783211c16021474580b71cfe1e0467588c51bce0bfc8ec9318816f0214745802f01020c8470580010636388c0018c8f0936052c6758375118a0bfc6f34085805e0ca4040c02f191e346c0408e7f010a3a1422180b71d1612d439d80f8816f0c8c705828d0ead02160408e7f191e346c04280b71d1612d406d8a39146a3b14a1f40db810239fc68d80b71d1612d4000864d191e00bc042805506c650ec5848ded01b6382c18b831f11f2388c7388b0f07de07a206dc003156a00bc6478001050a379c7779291273239dc74685391a8a14bc58340b7991e00bc68d80850006000405b82ff06c6036c51040b78ce23ce43618aaf284223f43984081991e00bc68d80850006000404080b706ea26f45104081991e00bc000849b19d600a468d80850006020474580b706ea0b4c1778e23113e3bf4a4940b7942200ba040c003005e323c000808106ea288417f80da8103142479c4003991e000404080b70006)) (q (ReplayFast.packedGroup 6 0x48a40fa80451ede42f484f81792a722c4206dc0d101b62c8c1ae80db15e10d7606d8a7b0792402c52f42f5830a0b22151c35d14b1036e15180d107262bcc06d8a9f1fea29e206dc2a314de03441518af30726036c89f8aeb0ae20bd206dc0d105462bcc1c980db200e246c7cb92d506c204c21c9caf315de29bc1e487cf0b8a1ecc1b0813125aa04d44b489731f4e248456488050bda401c52b86fd14aa457c50a43618f661f3c2e2804514a6401c1c9891912363e9c7cb8361159220146868ae90dfa1ce4a1d82411b29109e16f91fa86f305e4164ce0d27810a8e06882a305920e1c1bc8a7921862a7a1bcc18d0c110b269858aa303ee0b24530913f1f6a2c5a151c0d106f2109c1518f8b14ba260489f89211d5e2c4a213c3790fa2171421388e315961ecc4c08dc3124229c41d88a75236a13ac2bf4427870e06321d2c47914a906362e28f8b12f63e5c68683ef03ea40fc3ab86bd130224847b7819520161f442ed902b1326081c1028eaf0a86137c05a8031031a23a442f882c86f329f40c483c914c10bd6549934714dd0b1e1f9944c858708ec6d742a39642402c53c42758ae24bda068c3c901a1084e58880b914e907062e28f7a81a301140688b1b0382011454e8a5b14ee0bd45888aed0b9a011454e83ed2345070602280d115da3f3c02280d114b60f1c55c81ad13ce2c6c53b83e70b9a07d415181c11472090403c850b21b22c440bc87a304263d3a0e0c045054629dc52d81ad13d61ee41fa933706c6042405781c1162102be2c5851f0f4602bc13a860e85472c6452d8ab9035a1ee457f857b267a0b0c584427794be171452e86dd069e09dc151946306f22852068c0d1058e29145248a5303de06cc1f682111f6a05e4a9c8a58858f03441d28a7b1542401c48d8f6f058d0e962bc83c7278224747fc84b7084e131453281ad039a01fc1d28a8f14e1131626185792782246c7cb8f6f0b8a1ee485e8fbb18e205e43bd85ab259e0fea25bc0d1078e12dc53182c9072512de1e38393031315e49e0891b1ede42f4aa0842481a306240688a52888b139426f837986f22952068c18901a21ee42e484c4872717145378aef09860ec425e41898abe06247e78a5c8313157c5228a5f0b8a0f1c52583e701a21ee42138a590ae2111423c891b1f2e3eec3bd83931fda062223cc9590bde285426f8379a04e295a0c4c5710a3a29140fa87d10b8a26244c682d30bb64cf452b84df236a246448d891d123e231c4838f6f1f2e254423c847b1f761fa4320877d0b3a12dc3a68689125e229c98283db07ba0de41dd81b50312081225bc90708f611e446383f5008a1bf438184b7103624bc2df88a7044e4c140d483db07ba0eec482459d8dae262c3a183530e722854075850920e63c1c74b444583ea17145258a5509ca17b4345891b123a3dbc7cb88e11f764cf42228a568abf0f9c06887b9078e15e42ce85c50abe254c2e4842514ea299453881ad00fe3aac50c8b7b14e61364952841f123624747cb88e11ff23eec88084468b931e8c2c087ca8b3b15e41f389f713ea2af453d8f27035a171c0fa900702f2061448d891d162a3dbc7fc851f0f4616047f382071ad607340668a3d00fe0e4c5818177042602bc01280ff10e9157e213842514f2299453a87d10f720e4c1d28fed0abd15fe50c84df204e29ca2afc99d0b8a4cf41fa8a7309be46d48cb891b123a28647cb88e101d61fa461886d714e241cc2848f071056206a213d0d12a710346068842714a5131653784c39f3e2baa25ecab10c162b9a213c0d1078e43445378f27030a54e457540d1884e0f9c4c5898f0f7201141fa933701a111162b8844514a9109e1f383c7084e29ec1dccf2702f20ee2213cfcf0fa21ee4213842514f229942e28579267a29cc26f91970bde286448d891d02120d8c0758f9711c21fa461886d714e2142497d84a8884f17142bc87b9267a109c53c8a6514e606b426f85ef2a720ec448e817914e23fe49c54427a00e246c7b79541217903461fa9201102a193432885bf01a10ee60c283b8884b401c48d8f6f07f5105603f8a7087f702e41f8c1f51f1d0b1e0f790ed1f1e0b1a1dcd53916290b1eaa08b148457066482241b5918e241c23c81b511420b1c1ee83db077210944734229845208ac2af915c877b0b4c1f343a380f6431c7e942a98a3a172447442a38b8a51ec26f8e94826b173409a42778b8a2ceca3d42758336084e2bf841482db009c6de4133819a04ca09ac95912363dbc7cb8cbe8267473c10340fd8e562ba207cce631f1501de0bc9097095d017e61b8c2e808b174402294c70b124a3400f805f00ee2614151407780be01142c4928d003e01dc4eb82a280ef017c07c80450f7201dc0f780fd19fa316207ec05f008a1624946801f20ce273c151407780be01142c4928d003e174430989af0545017e07c80450b124a3480e85d10c26531c02f8a1d147628d451f8a2f0e0a1f4c968405f8ba201142c4928d0c26017c54c8ae91d7a2c3a02fd067008a17443098589203a4a342fd84d701f204d42f58275026604c402f83e10721017e09980f503de0f94a95930b01fa23b4109886f207e21fc44088f104ee107caa590fb055212f438087050b3a0fec23d90bd23f63ae44fc8b1707b600c40b681b30ae60b1c2f088a1077a208c03b805e84eb01142e8861301f2) (q (ReplayFast.packedGroup 6 0x1145768b1d0fa6177c06d8a5b03ea176437783b101ee2c4206dc045003a296c06d8a9d15da0fb4916839d1621036e068912701a200740228aed163a1f4c2ef8a5b03ea036c11d82410212064c1d88509162214742e5909f10de21cc48388ff08ee49fc201887b02a60fbc1e14193808a007458e8aff0bbe0114068801d14b62bb40fa83e10f6606b40c981951621064e2bd909f10de21cc7fc88ff0875036e068801d008a2c7458c8a5b07c204c406d83b1162206140c98a3907be0f1c1ba4193803a01141048a5a81b700740228b1d1632296c57681931472036c54e822b22ee22144c187d31012281c37e84b683270344022801d15fe2c6457683e10262034c1a8807b098a521c2e58b7121322c4206dc045003a2c7458c8045003a03440848a5b13ce27ac1048b11212e066c87080d1212e064c2eb8045003a296c57687d313ce27ac1d88aff01b6108c58440dba87613dc06d832726520592104c0d1003a011457681850aea172c28e83ef0fa6177c0fa89e51f1618144bd8f6f207e1a5c474820907b60f64299927f08ee1b0405d80cd06f6100c32385d9094e1084a08439d81a20f840cacfc1212d00761e4819501a20e7450c8a6f133a267c1f3801d0a82298c831871f20e2220c1f5872b1af63b9453a8919236a4e2426b856914e5150675680d0803b0f9c022839d04820654537801d0a82298a00ec3e701a201141ce8241032a291450c899d133e0f84098879d078e299403c834d1ad621ac2ec906f003a216c660856c87cf06545228579073a28645378a7907ce225c53143e781a206541f3912714f90f9e0ca855f14f10e760688195073a40a453a85c30ae229bc86d89191dca0f9c1ce8cf901a206541ce902914ea170c2b88a6f06c229f21f3c72b14c50e7606883e727e60654068857f14c629e41f387d5148a29bc4ce91091dc61e9c1f590cf1dca2464a2b8f0714e61de426f839d236a425c53a457f87ce449c06843e7832a29bc0228a7d0afe29e41f38a63047615060fb854087cf03440ca8a7d0afe29e44ce899f0f3a0f9a2bfc1950abf29bc2af8a75076229c486294068abf0654522857914de170c1b0454181a21bbc1f081310f3a41bc1fb930b0e561f346d5887d16ca009a151d029162506560ca83c9054506561e4819487e315c42e38360832b03440ca81f5072629248618a6122120facaab8179212e3ed452c4393a00e3b3c1c94195879206521f3c5d90dde143c77c906f0b7e20ac3eb80e912f244b48bc401d8bb21bbc99f906f0b7620ac252801d16ea0124883856c872707d42e3820521320fea0cac1950547294c0688229898642647934195832a171c06883e1026207d411482a3200e246c7b78b2b040e08141fd80cd02f21ea41c993eb147d0e4e06887a90a82100c2eb8fe70ab63c74756810906d624e4582857f23c90a8e114819501a23ab45304229a01603443ce8229032a171c2af4229a01603443ce81950b8e263c4c582a314aa15dc1b0419581a2065489383e6832b034402283f104821e742e383e1026206545778a53145e0d442758579200e034c3d9928f123620441c980f11ede06141f5822915d50fc6068912707ce04242e383f10aee436c48e8ff911c2246c34b89191f4e23ac21c80d10bb6065457789c71396294c27284bd22ae1ecc0d6836715d210ec57590972286064c03a91e2887714740c2927f120a10ec0e343f181a2449c1f883e787ce2bca1f8c0d107e20654529947309850656805819514b90fc62e38a5515ce15e41b043e783ea171c530900712363dbc1f8820521322c5a151c36b217d06563d98a530fa60fe42e38dc30a5a260449083a50ae20a8a06dc47f09ee4f1c0838cc281a3011406d8b1b032a036c0688b22832b0f240ca43939232246c7d38f6f245e201a0cac0db15e2036c0ca8a5e86c344c47c54195a01629ea06dc19501a2011406d8b1c858b1bcc075850f124d06561e4819501b60d82115caf7153906561de80db04560e4c0fa85cd070e0fbc7c5819512f60dec7b7903f1f2e47ec3ab90e71a1a02d48fa422b81b60e4c0fa8045058a296a06dc22b01b6167454983a39fea29ba06dc0db045716740688af281b70e8c3d1859d14de036c517822b14a615e4803891d1ff2359c113c3c71561036e1d180db0b3a0f9c53787a30b021f3c2e280450b920dc45298579200e246448d8fa71ede45743d9902b100a0fac37e8109266e089c1a28347037e0f1c16691f326ad0e8e1e485e10b3a036c02282410b8a1ccc52989c9138a2bac53783e7145e448c0c2900705a61df448c891b123a23ac7b786971f2e3fe4379909f040249fc68681ed019a100c25484f50a0e2ba457383a324de1c222f0c59d14de036c05c85c51d5e246c7cb8d0d0dae24647d387cf0a1e1ecc40286fd06d61da2214c18524fe080420184288b3b0f242ce45c9a16248da2cec0d10b3a298453e857905ea0b24aa08b168b3b0d741fc902b0ae215dc151457fa44e2c3a2afc52d142a2604918892114ae138495291b50a874a7c52c450b92d22a9c4b944279f1625ec7b7903f1f2e1d5c2138d0c86bb15e459442f58ae20bd206dc04501b62c6c068804501b60d7458e44c586a201ec2748642896f50ec584435d87920d7223cc5ad20990e4e0228aec86bb036c1ae8361808a29da1aec04501b62bb406d804514b6) (ReplayFast.packedGroup 6 0xe942c1836119a61ee499991930e2e1c7485791b3041220c21b0c5c706f215dc324891b1ede3f5c0bc90970b8e0d847f4877b26d648ac591437986f22b5a1d2ca2b24563c3c51f4393869e04d47878392840b145485a4195805e04d40ca8205013e3d9a102c02f032a04d4846851507922e8c85a4195805e04d410283c9183606e42f4828f03290de69158b04851f005c31389bf086e48ac41787b913f508161a78205026a00bc30a80b907be062c6a28ba3032908160178135069e306c2e38ad715b24a9448c8fa71f1633e45714135826a07d401781b90b8e0de43dc834f074a449c1dd83db02f20a3c1028f3d1ede246c2f9895907bb138458543db874a0f6c83a80b887b707d41a787b9074a0eec1ec81a7005e163c0dc85e90ae206d456f8ae108fa13ac3e8936b026217d483f877b0dae03341e58aad06a60f6c1fa8b3f10350f6e5e389a525fe38ba1ddca2b147a06d48a480b8874b0d3c0fa85c7287e17cc48d8f6f224e411c2e3943f0be6246c7cb8f6f1232231c01783a507960eec56f8b1f036a3eec88b80b88777171ca1f85f3123624744708f970776445c8568b03157a15dc8dd868b01be49821ddc5c70be6246c7b781f5040a24744708f9704ea02e40c58ae115ae2ab47dd868b00fa14f21d2ca2b147628f41bb86ac86f304d41a78379074a51cc1dcc1f50b8e0a3c05c857103160d821d2c5c7287e17cc48d8f6f07264ff484b43938b8e09d41b081b501710d861b08ae286f317ac1ec891100010d8e9158a3e869f0f24017428f8b8e08147c980b8826b00bc67c8134820700947a38102826b00bc09a89fb24560f244df4135869e00bc0dc822f1f62171c2c783cb079207f41bc90410b5a07e41bf9043097604d49158377157e0bd46408dd907be0a3c1b18e2a86f32b7c5718f8b0f660fbc3e989811b86248456b837915b2042c9ae437989be46d4a398ada869f3f7401742f5845e36a2114ce5d193e0a3c6fa40d183720342113c7351c9d04d69cb8f09009649e2068c22526aa11d2057c7bb220500be01785792a1e0342017c135005e02bc06885eb0482294c0da837714b2160440785d507b2167c6cb420189ce13845738f5f15d1073662a8d950252331a0e4c51f117106d60c58aa4826b03444b280af0f724cf44c7898b015e00bc09a81c9036a29720e4c581235106d601780af026a203c52f8a5301a20ddc52b811b09be51fc48c891b118e3dbc7cb86ac826b03440578a590ae2296452994bb224e297a068c02f14a204d456a81f5200e246c7b780d0826b2b54803891b1f2e3dbc57090ad217a448421240af805e04d44b280ae826b294409a8ae2831b1bc41b8850f01d620ac2cb41898d5e343a068c5c701a2081209ad00b15a903460bc81c8815f29849158a528063171c26f85f31232246c7d38f6f20ee2b22017c02f006202bc114801d0f3a449c06890970b8e401c855891a81a307d4803891b0d2e3dbc6a0953524fe03342019016815f00c43ce802f29da171c52e80af01a217b41a740af92323e9c296912714c100c601780310af202bc09a8af109861e8c2c08fcf15e640ac1f58227035a271c4e59007123a3fe42bc8f271ad605e40e68a2f1fce01d403f85ad15ce14542a541358af23f3c09a82f5059255046a040af806202bc57784c30f460f1c2e38539097902be018802f0b8e17ac0c48b1f20162c8c3dc83f5267a4cdc58684df1f3e2c540578a3d289e0f1c55e40af878e04241b189f7157a02bc87c8b028063297c52980311f9e29841fc85c706c2142c2b88577215a29643bd929e8063297c52987d103ea26344c4802f05a60e1c2e385db14ba063453087b9267a295c26f947f1232246c48e88c71ede3e5c1038205215a1fa401881790db61b64a9c8a590a3a15c4154817d0efa11ec0da87b51256228498283db07760f72068c5ed074900be0688fcf005d03461bc802f003a03444e38af3040235842614201a00e246c7cb86971ede24642bc802f0262171c5788d0d1ed21b5c3bd923115d2080457595390a7205e457382050b3606b43d9903a84030614214820101a628ba1bcc02f003a29841bc90b714bd0de61bc839314b10de652987a3253e54e42bb837887270fc452940d1a00e246c7b785c701a109de2d68ffe805f0f1c017827714ba294c2e391270f3a29841fc87d30a5a1ecc4c08dc312420e941a7c5710a8509de2e3839315de130ca3984bc826b402c591402f805e0ee452f402f826200bc1a5813523220d3a09ac5c714ba292c52986dd04ee518c2b88a590f464a7a017c1350bd60074803891d1ff215e40d681cd00ea00ba1a7c425098504d6098801d0b8e297c52e8a4b026a1b741a78a1528c6295428484451c5d035615280d483b30a9c0ec437588020dd2115c22b1f4910861c68860881f0d5c92a4003824a000a1c8c01d07210fee31c904a87cf007483c43e58b16444a077cc1101dd0f8e1c6878a86b71edc1ad43e1803a41421dac01d07690f7e00e83e287b300741f243c38c662cf21d8c7d70ef10e7634c8f2886f75164207437592d62302115d33f0e3108262928f108337175c8364195967a22da0c9c28b2a41041e0228e3881ef045c00f910681a307d4aa183fa803b011400e80d114ed036e23f84f7020e413c0fd81f915f20092068c3c901a2036c7c0819301b6141c0c980d1003a)))) (q (q (ReplayFast.packedGroup 6 0x664c3808b0786022c8f689d309ce072403d85eb0062004400c80a7003e08fc27a8c50839300c44c7408b8062263c4c3808b133e05e41fe81850306278c8b689c2811700c400f83fd0022008c312861d0032099c05281c91352266403c81c51ff224740459555276a067c4d086b70f05022e4f5808b0af213ac2f741c9803200440188267014a27cc4db80790391099e018801f002200641ff8075014e162c35a826709ae13e44f5808b1b6d0ffe1ff89f3132e072623189eb011600bc0e489b088c700c400f83fd0022008caaa93b5033e118c4e943ff8062007c1fe8011004626a41ff82412aaa4ed40cf89a100f6118e27484f3187d0ffe00f83ff0b0e4f121ffc9a913d6022c2bc8b7f23f10c465d28311026100c62c7801f0062144400880230c66553c07b823106ae022c4f584d7005e26b44c9899a806300442c7801f0bca1484011863307fe4f1404589eb006206e4aa780f7149a47bc017856f06ae1bf44d689a111c61ebc26b84628063163c00f93c513d618bc319861d0a5a4ccc78380310352133407884d7133e44cc4d8452d87ee4c2c6d74511a51a08f2231c57708c5142e24d8ac486270c4c9428130898b1f54a8844c38a2a512225ed4c31ad110ee68d82231ce1105e1a5843b08890f562eb87a507aa105c33044bb805e267225bc4e309ba2c0223ec0e3090622f223ace511cba3a943a38e9e844f089c7258e530e6e3952113c2270e821cec72c4227844e3932222cc690e7e1d14750443b8e7a1d1c74d442996a22ec2212ca011b09100603a81c887f305640a0835724990fc60138b5687b7403428793cf0eda1a9c8d343b39dde0eca1ddd00d16f1016674480591bcd0ee66b48dbd05ce331a1d2c5790aee291a1cec50f1ac9066e07585d503350e5e2bc926487271a2c80f8a0686f307bc288922486eb1bf485443618f462cd21a7c10d21e10ce6a55902107010bd62db85b1241e4302164c5831e1249ac9bd8692840715d4101405f99b6017c091812919510a3e3a08e3084cf0ffc1fe846a845308a42b584330d9908a676584d50b7a1532057c58b015d034627480d0841316dc860867b0be1081e6d087471b4500360069246840b00bc00342039f16357c4be42018b7a16b42538309094907f610081fd298a14c2100c1fd18c20a0c63541fd98f253146e941f9892632f20f6c775072d07a62bc81ab21ea49220e4c5790356517492441c18356347a0dad36b21fa0b220cdc40d0a720f942848791210d065e3e78579038104d618a831104ce3d6a081c0150ca903461a991b6807724747fc891b1ede246477281ef030a06ac89e950b2a6900c630e803a805f0344017858f006206e409a89c713962bcc3dc810315d6147c89f8201101e0f640cb91b31cfe53ac3e54197826a2bbc0188af3005e040c575913f034e034457883d912b2246c55489c7139617a43dc81b9105e25ac0cd851f040217ac0cb419b839210cc85941978236146473f4103826a00c45799127026a2bc44a4834f15a9036e03e91ca81a300bc0188135145e33e45794031826a271c40181e900622bac3cd80d10a722b9a068c135138e200c0f4803115d6425c0bc802f01a2171c496891b1ede32c409886f9036900c606d91ef0061036e0688eaf12363dbc48c8fa70062046c09a89c7100607a401781b90b8e17ac57384e7022e0d3c56a818b196243fc09884030df217647609441019a080c0f685a1045a0fac9a1403181a204d44e3880303d200bc2e38ae900622bac86b840328e62b9c707807d07962ac2018c5c701a204d457484e10be6246c34b8f6f12323e9c47589c7100607a4017834f15aa062c65890ff241a04c4201877b01b600c457786af06ca47c206dcae90b1e272c4e38ae70df2455c577906b20ca1fe48608935060a1a9433040d1826a271c40181e9139600bc0dc85c7145e036c1a7822f1f620f2c86b90970322065c70090411e1245c401290430b7a040c5748433273a0342081c803045e06e47d890410b7e1ecc4e389cb1c020fac84b81912086065c1e58ab10336040c1028339063e4514114419b90062b9c0cd857709b2451423140db805e163c1a781e9026a171c4e58a2f045e41042d685b90b7e07e425d81a524ea036c2de8ae903fa549c57341fda54a246481888eb1f4e455c57741e9826a2bcc103834f03d20f0c017858f026a06e42f48af115aa2524575851f041219240fe8ae6841304d44a48aeb005e163c0dc85c71232246c7d38f6f1f2e50f43bd915d15960fac11691711fd1081e0f4813515e604d401785c715e228bc3e7822f02120dac50490b5210a0fac26b87b315ce15dc4bb41fd815e08220f4c02f0b1e0d3c0f485eb026a00bc2e38af307b22bc45778ad50f9e25244ac8aeb123636a40008f970baa076c8a987e683d304d401783d905ea28ba0dac5d70372425c3cd90d70fee0ff42df81dd03d106562c7925b0f7252741ce87ca826b065401781b5026a0f244df922b13f6203c8a489f4826b081c0da8195026a00bc0dc85e90a3e163405781fd266632ca0fec1fd0413141c2ea840d0a720dd43c886ec840f06d40ca914b005d06d61a783b91e1e04d20cac195026a07d401781b90bd2171c1a78209130a26fc4e781b509ce19244ef9119123604c47b785d50de6081c066942d051d08262f4802f037204d40ca834f0726) (ReplayFast.packedGroup 6 0x140a2d1c24b107e1784287885510ba168c3b5485d8212143c1258839002a023c0398acd0a052156287829d0ed52146084850f02c60104379871f1e6a1d9c14d883e9097028443148478d061502420c02f163520fe32c826f0d8120f638c84a4907317a4764824b004a185402784a6906f0e9c1ca81768d23337c657838d19ed19b669c8e2b071a397a065c2cd01951306036802487e703ec53c83f3078229e41f98b1f164200bc26043f381f62b7c53c8b2105de00bc54f81ef21060fcc43e8f6f2ab2425458942ef81f61a42151c34706921e2417740fb94f22c843368a9f106e0a8c58c86ad01f50a8e0f7932f07e63ed41518a5c906f29e43368a9f164220dc92b8980906f2c8458f87cf0cda3e8454f466d94f22c840178b1901f61ab458f91fd15dd0b4e169866c8cab0b4c32a483585a62eba27cc2d309f120ce1698f3687870b4c1e1453985a614e21d0c2d3250504c61d0813087670b4c1d9439d873a04c21edc2d307b5066e0cd813087770b4c1dd4831a8d204c2100c201026118d631a8130875f0ebc09841f983f204c2162c2c5026106360c68130905b0b4c90c41cf85a6073a307c60f0261207e1699320805700ac098481b85a64fe240ac2d322b51bfe37f813090274c040984181830204c21f3c3e70261189e31381308c4b18940984811a11e04c2406cf1f0261201e70f8130900b48e409847f785a62d8a3f6c2d317f91ec63d881308fcf333409840ef85a603ba3f1c2d317791f761698bb88f9b0b4c5bb47bf85a6269a3dec2d316d11ed616991e08f5f0b4c94a47a7a7f604c23d2cb3102611e3659781308f170b4c5ba478985a63ada3c1c2d31fc51e0616993da8efb0b4c9c9477985a62f223bad24f02610eb616983ac8e9b276c098473d85a65542393c2d31b251c8e1698f568e3b0b4c6aa471985a64032387d01702611c2e16994fe8e130b4c8d34707993204c2368c2d30da1176e2ed81308e070b4c9b8470185a6484a37dc2d326fd1be616993828def0b4c9af46f385a64c8a378c2d326491bb616991828dd30b4c93b46e785a63bba064c2d301911b36374813086130c2409842ff85fe04c2132c265026109ce169827285f70bec0984305860a04c2179c2f302610bf617e813086030c040984303860604c217cc2f9026103b6076813085e30bc409842eb85d604c2177c2ef02610bb61768130859f0b3c09842cd859a04c2072c0e50261098e131813084db0b4c136426f85a609ba135c2d304d50dc61b8813086df0dbc098436586ca04c2360c6f302610c5618a8130861f0c3c09846a78dee04c21efc2d30df50db616983de858f0db409840e181c204c2073c0e7026103ee58c8b130d4e1b0407d8b21163e1f3c53c85d10c260b1c54f40fb96422c7c3e78a790b9617442ef8a5d030a1b3457781f501f642f2366c57514f2061428e84f30a0a1e32360cb1314f22c643538b210d9a1b0452e46db968204c236cc6f902611b064dd85050d822c02366ca7916322c845778f8b13023dcc84090a7153d1b062c386c1251a2c2a360c1850aea14743c446b78bbe1ecc0d68ff31fa51ab67aa80450f36544c86b46a7963236c451d40eb81d604c2349c8351302202a09ac13502611a460038a788d135404012466d829e073a330ccd1196a33ca32ad393176d13e67779277250613e2324ce7b1bba0b8c71742f59b4a356c1718d868023004417a419b8022066a09ac01102690446008811084530044114420980220822321c011237d18d60089004831b00440c6435580220d52307c0110c1d18ce00890b88be300442f8454d80221532318c0111da918be00887268c5b0044900462780223e42312c01120bd1876008914c8c2b0044661460b80222daa304c0111fed181e00887bc8c0b004438545f7802249322fac0111aed17be0088fc68bc3004489645db8022523a2e4c01128c1168e00893608b430044563459f802245922cec01124a1165e00885f68b1b0044391457f802243022b6c011208515ae0088f748ad3004482a455f80223fba2a5c0110d99150e00886e68a83004431a40258022009229ecc870e76322229cc61f27ad14ce0db856e8a6312b40aa84a48a43053c73045118ca200c227cc9351c6d05fe6ef817f1c6113d600885a2899b0c4c18e8d9a897710e435b44639bda2bfc58484db1631087e008856f0be2087c7694425a87e521c51c43ff884a36521fec2fd1ddd0f0e00892190df618b43618ed4869f30bc1728c78842301147e6419d802202bc7ba4027804e36d2045c21113ea26fc045819d135d022e25d808a842326fc045899d005e26bc0d9834f13be062c1e189fb22120fac10843c3933a15c40179347135d0d5e6c28d6905b6331a1a7c9bf0f36425c611824b04a207266b48d9d07163702045c34f13ce26fc022899d011626bc0e485d3138e07bc1f6911510fa3dbc262909513bd07264d789bf13ea06767cd89c6811726fc010800f039208c40ce80450496003c1288017046608c44c2898b20ce273c053808a83933e74022824b0042003c12881a5039234a21a7c00713390c366fb8d2c84cf093c1259391242e04c211fc30d1b9a04c20e4c6310c3e3e643d6408b80f61a42018c5ab2481008e008824f23bd007e9538f068033045c11b40118032007c27b86330022008c1a78356803300644f591c90115)) (q (ReplayFast.packedGroup 6 0x4c2c9dd439d861a07740e4430d861a37641ce8e6c87f34c2c1fb838b9d2237ac1c58e6887bb0f746f4838d1bad0f761c783891ccd0f4669e8d2b0716351a1d7ce911bd60e3c6a443a5980a35a21cec38f1a7d0e5e212839724e60d741ee8a3a872f2c64939835c86e71b641ec4371808a2ae21aec35d1612138c51c435d89d6137c51a4345897a09621a1c12919590c9e345874e83130dac2c586af0a2a062438d86eb0dc618ca12cc259008a007456e4259803a0964193834315c6430c5364343864e09640fb801d07b244241f5880f1f6a2b6a12cc259003a00bc5364327803a2b5212cc01d1521089e0168258837f2d6c653811d19b1042e367805a80ef19641ef401b8036280c1f98227005e0e441a2807709ee042c23f8feb0496000473f80411afa103c74283270e8e38e203bc345044e280c00d802f163a0e4403b83f304962c240848aed000201040df835d06e20d0c52d822f06b215b21b8c0010b3a152c0ac809108c639fa1a1c1091a362fc40fa8a0306861f3c2ef85cd07d620244bd842311d22bfc25985091cfd0d76084801301c607eca2383330a9506fe08481bf037a178430a81fb288e0fbc1e843459406006c1f98227005e2c741a183911d150d0e37e87051c2a2c22113c01b044e1bf470a877e867f0e9c0d2422780360fcc5018a77044e139426f8a71201229ca113c077140629dc2e28a7d00360fcc12587b322c6260449085ed072e46d45388a4500a229d20cec659106501de50180770263210453d4077940601da07cc36704dd02be6f080e301d2178203bc07714ee081403b8a770722006c3ce87f90cb21b6400083c7103d01de113819d0bb2006c057871909f201dc074836d0fd901de0178a6d07e63f943bf8a7309be0f2c86b8077034232bc6a58d3305be142416b81310e9502be113802f0036176436c80eb0f4e02bc78484ad08ee435c07c40af803606740178227067e201c3d380eb0db21764132879b015e03e44318fe0867f03ac36c824b0fae1f6449a865f1e120b1c18887f10b4224dc30487ca844f007411386d901d6201419f87f8844f00bc11342c59fca4a4c57a4227803a092c3ce83c901b21fe452285430cb20f1c3738a65103e0f9420a8c8e833b06741b6819d0bb2006c11382c50b761f6441a865500160cfc3fc865904de0d0c43d850d056200021a1c2c50bb204240ce82270fb220d419f87f90caa002c32c826f06ce006c07d849302c61bcc71c8e7f0e8e3a1219fc5bb0bb21fbc3d484ad1af2218a162c5d9033a17a43fe8bf30f11089e3f6800b0ca906762ec86d901d60bc43fc88050b7624d46bc865b212e218a098c13114ee2554490894d11d646d45458a8515021c142f68591268904c60988a8709b62a0a098c4e509be29fa057c5090bb2006c12585e90db21e9407587a7026211f432f882b07e616d424085e10c12067405784510db61cc417d808e81f30fcc07c8a6f14ee29f453985c3253903e653a802f1621033e21a8278811f089c20b87430889019e31084810b3d006e12585e90a1e042406783710d821d3416286ff01d61c5c32f816300ce006c1fc808f01420ad42f0852508ca218c1ce85d50d9612e413c40678212143c067837101d6058c37f822f0e9a197c38b824b0bd203e433c8863015617842ea8067075e120413cc609105d03e606786c101d60dc43a68f09003a0c4416681090a1e033c1b880eb0e9a10343ba86c1003a0c4438b82c504960ccc2a640cf8212143c06786ef01f209e40b193cf10561c6437383e1109509e606780f90496143c37781090e2e096c13c865f067e1f5c2bf869d17564b6219fc0cf04f21c6428786ef021203e438b825b091a092c23e85e10bb220e41f0901510c509e628780cf0dde1764018827906da1ffa13cc3a90f79096e2ec86e704de2b94018936481f31764377850f06e61b9c2548031270a2b943ff40cf86d6280c1a2802f019e2c6a00dc50f0496004c00d80e31df213d40b185d51095033e07c8721068a00bc2878109077a157c2e680cf05820ccc7e88b1d15da2c241f785df1a2239bc5ee84b304b5033e1a285cd0a1e092c01781090e2e157c1ae8a03163a2bb40fa80cf0a9a0fac21340cf8496143c084871706ba178406785ad0b7a16fc10e883904f20cfa067c50f02121c5c1258343044a1b9c41f80ce868b0d1453d427984f21b9c41f84a486bb038c0fd9446868b04241de80f90abe0d1407181fb288e0ccc48043458a1e092c85a81090e2e157c2f0834502ca0d0c11292930dce033a1a2c23314ee29bc53e835d14890d0e287816501c6140a07cc50f0496042438b85a30abe03e41a180e30a0608cc1178a7709063d44250921d068a0fac1d244838d621d9a1a1c50f02121c5c2d180f90abe058c0b286f30536028404e82330ece1b941a184831da61c0c1f58a77074b0e9453e902b14f50d0e14d877d06851c5e023804102c503e6017850f0212157c07c848301c63b4c0b1816505821bcc14d82330ece2c7458d8aed0dae1b943e785cd03ea1fa4381896907d64d4a2d1c83f04de194c3b340f98a1e092c084855f0a0608cc0178b1b0b9a2c743e78aed0d621d9c36b80f88a070d64281455f8a1e0424428855f0e3e1d9c7a186f08abf03a407181090a1e092c2f48659094620fc24785a30e2e42bc303855f0a4620e42e08015043a) (q (ReplayFast.packedGroup 6 0xe0c5e2405780ae166205ac035009e147c292833e80e714942b0856501ee01ca029c0350dce013c28f865f049616e429285610aae248c1fe819f05d620a422e805306460c8436a944704f9014e2dc80530652511c24b40538ac2158c05a4039806a00e400e8f09053200e400e80351e120f2c0298039006a007438c82f117820c141b988290b6a169c6bc8f09050201141208b8f17022e443a186390cce1632029c039003a00d438c82fb17a500e601c8035009e197c2db85610aae47741d4951f08e6153c2499060807300d401c845b05661b9c0cf8bc7006a00e415986e7009e197cac083a70b6e1b6c184805301d6128422d824b0a4609243388bab006a013cac0845b0cbe092c29185250aae2c7c1e4862f158a0d741208b8a84931b54124869b163d014e01a86e708b6067c0494039806a15842ab80390e321b9c1e282b1053a11cc5c28505048100e601a865f049616dc29186db007211740cf80531756204a029c0350b6e1b6c01c845d033e0ac4784957d163e11b45e68c0700a61d145a684a1181d11b601a82b108ba2c7c0cf8f092afa11b425287430e8e3022252cbcb0e822f3a0cfc51f0b6a15842d3855712460bf42554039806a16d42b085a70aae55fc23988310a12141401c8f090792067a01cc035163e15842ab84730a0a142424982ab079600e2236c4a101250c261798a1710510a762b085570a124e820f3d3b11e11049e14e86f0816b1a0c36a4093803a079a01cc24117222e0c3a18b8e806b15842ab846d0a12141401a803901260e84384865308e2028c120867c812700e401a85b50ac2169c2ab84ad0df61ba40209470807300745f94035807250342da85a7012612b436c851f0a4600e4a2d8127142e2f0423685050a3e2d1c5c48b9516ce02d401a40398b6a169c04984ad0496148c313846d0a0a141c28484390ac2155c1e4869f007211c2093c5b50b4e024c256824b0a46189c23685050a1215842ab8309024e1a7c238430988da1424282823d0b6a169c04984ad0a460dcc36c851f0a4a0c24a2d84a514da0e0c5b78bef071a2f5a252c02f16362b748c78b1086130f241204093849614942b08557008e18d4184809308e20f24ac04309860a11b42828509033f09045c2403984822e24125851f0a4a01042b6819f171e2d9c31e8039080e234c77d867d094a0c240f282fd27a62e445e08b8329aa2d52252c5b50b4e12b41b98b8488db16d42b085a70aae1294253846d08d61bcc184469d82522f9a33ec36d17090e6670d83991c5d0ed61da8d29031105d63e481750add19e637d883c88671d0439d8e86822b10cc08a84ce892f15942b08525092d19564228d188c671afc65246218cb2012c137461584d6503c13645538c2a2efa0e7c0c1039d145e078879484eb001c536418994da472456e802f0312046c11e82591b5106265158259011629b42a9851715ba00bc5488f0f1ac206245718275268d145e2a985171455154e53685530bd63c3c00345539e1e29b456e802f0aa62a4230ac9ff24062f82305c7bd29d1168e04585968b371074269455f8366157a2ccc28b0e91019e30c806682d71eec0b540db89b6036a1ddd0c92a2d0ece1d983ba87ab1bd41ea406b849a01aa262c5d7098916461e4808a832b1f5492d8ad10f721f2c3a887f9003a0654a29458d85b2318a2b6c2b513d1157e2af859b0b321c922afc5df0f66239c81b43159b360c52281cff5147913e60cf83b489eb0c443da823e83e711fc2e881f287830e1c1e044b3830a1ada24bc07300490d8e41a80c90c324cb216ecb9d17d20b8c5e341bf97822fa416e8b9c824328146c68d010246314205bc363143102160428c9b024202dc6194085837e0212232cc8b18de0b8c62d44518db212a221ac02f14c901ae05e806b00490e46232801d0f7a1cf4020872707220a6415984510e32395c21a8e4888cb00743de873d00821c9c1c88299056631e4228c451069e3272228c01d0e32114467a81291c263a8c5f38e9288a30b946798cef05ca111665a8cd0886b32d46ff442799aa0b6467a43d1998e36f41728d94816f2d6c05b43918fe60ef21b8c2b10fed0dbe51c802f1431091e328824683e707cc3b880a683e701843ac406f8b1e065c3bd801d01160f643c7879b0f321f143e0837122124c2c1b7806f03e6007469a82fb192d01be1b9801d011601142ed83f300de4f74845406f9c76300c600867d00dd0dbe1ec801d01160dc4884930b06dd0dc62cb83f686df078c0ef801d032e18eca5582591b3235741c48d2483e709645328371156237cc55b419787961dec12c801d008a065c0f98a9d14b64124588879b163653bc1f58b37072107ce0f9836f14ba1f141e883731b7636f43a193b11b2907ce0cb83d10ef6096400e8183084e07cc693419794c60dbc53c804514ee29143e283d10ef60dcc00e808b04b236ec6de8fa30e861cd453a8d951b7e1e443cd879f058e0ca40cb858d0fca340a213c25922fe060c80393e31541065e0228a4514ee29f40cb8a7a86df0dbc1b9801d0116182c1ec43dd8e723a7a1e8c045079608ea0edc8b10f9502ae21c80aa824f076c1204071802601c42f84121824e048461441bf824a06fa042cca7025e021206ec3dd07a100d601a8f230a5e237442480dd017302e45884425892e3efa20bc77311e5105698b8d38881f) (ReplayFast.packedGroup 6 0x2eb21afc0150a4a05bc3ef40579b2a36f46dd8d7500ae3152185c02d11c9094640286d91269003e128800f004213e2182c35301250a36125824f047d09a658684db160508ae25b8b0b09d22bea05bc0b704b208ac66540b7816e28f41158a1d1f3628ba05bc093002e442451c83eb225228dc50c822b0316555c50e4093845628740498a391432171c1348a37147e007c4c280b7238242a451e86fd1ac20e5a134c093147215c42e18a3f24d208ac50e4093947e28641158a1d0a06024c50c822b143a28fc8668a3504d228cc849855d147509a68668a350456287451f8573083e157a115ca19051a28fc11583c9145e0a34134836e851b005c1b74269851a09a47cc428d851a2852134ca15046e090450c828d04d235fc51b428d947e3e2c4bd8f6f1f4e28640fa8a3d27de427c51b42698d5a0dba115c803040904460888484821f1b443fe40a7996a35d2019c5bf0f1100b68e48269021e0c142f4830b014e08ac30c8365005a016441a94e8805b029c6f3838706d60d941b4875d0eaa1d7c7428e8b00660a34016430b84d20da41e64269821e0c14053836506d209241e493690311043e1b48365014e08ac32c865d04d2043a178c3190a9509a60e186e70792185440d82f0821f43541b48365014e08ac18286590c3e043c1e6826906aa0c64363410f86ca0dac053822b060a196430c81b90616043c02d8c14867f06e4112832522150c2e02387b50e463752184c3b716450c168e480a706d6332a178ce891cca3a3473b84211a890b7e7428e771c1632d4647403399d64a2c6f3831b062e00cc31f8d1b2436382a016c7330eba1d547458e850cca18fc16f868f191e24cc01693f485bf12841cf428d814e094c1b5836506d21ccc5f9828d015a10e43578e8505be0a1c82c928a85bf1c745f590351a350a361298c17191e0764432422ba39208ac053836b079240e212ac28d1aa508ae053836506d20624136822b1e1e4da41b491c9157e2ae453282490b8e4704546422b86d20d941368189011608ac26b8369079a3c3c12a94fb06d60dbc1028a7709c248c453942559e1e0da40c480a706d60d9412a91c9000e29da12ac5eb047a356c12a8abd151a2afc7fa8a648457029c1b28de704aa135c4dd80a71ac223f41b5836915722afc5108ab7200613841158ae8856708f42a3429d8482151a12dc04704b50a2637384a884fb08f4124c4351571084e6f88dcb051a31820ebc69105be3aa40d4ce6b071a353a081ce171a660e3471340b58b1e52f41bf83812956040c3db90f2814f0db41b2401f816a28fa00bc01f1b62029c00b862b0b56069c76e87a10c5a06a20bac3c7034d007e2e8801f014e005c0228175047e075c10987930f423c1a109c333166d075e76e8db10f72206456883f50353069c1e4823682eb029c1d48cd3014e0ea432e8edd003e36c400b804502ea0c449cf83cb035105d632e852881f7011407d401f8b0e433428581d7008a007c1858213079233f40ba8b368427161c2e880171dba1ee49538db1035318b411b401f8ba2029c1d481d7142e007c2c38db1008a3b742fd81a9098a1e44935837d20ce124c24483cb2376084c11b421f9c5a31bc7188cb51bf5084e76e80170f72161c2f3821f034e104c25c8acc83533b742c385fb014e47741d4801f03ae1ee49538db10ef6005c8e480450bce00aca2d90670d9a122431187db0b8218c4413821d067a0fac0d4843700124e341e5824904260d7c0d68a14849336c412441a99b62029c3bd87b90b0e01142f3856f29ea06a4109824987d22a445288ad71f962b62109c2490426017c50a424986be28da109cf89128a0d7c50f401f8c22161c00b85230f72007a0ebc5870f724a9c05380172392165c1e1417586662b4207dc5d326e9029e6d8942b002e1ee42c380450bce419c05380fb078e0acc35086ab0c62067c2d085231fda0dfc0ba8015251a10da0cfc6cf0d8608fa07dc0a720ce50ac07d8cfd033d03ee05390672856067c05390672856005c8e480450b5616dc2df8edd01f616ac28d8edc833f47240228f6b15a23ce446b8333047d03ee7ac8f3911ae0c5411f83350df20304076854d046d029ea1591c90f72161c15c80a7254e194431585ab0b7616fc67e8edd11ca08dc00b83f51eb20ca42568eb30c49029ea159067002e47243dc85870bea371c7be867507ea16aca528edd03ae08da00bd0670b0e03ec6c894fd008a003c00b80a7049e09444e389cf1316261403d83f5079d03ee2c38db1251a022c1e4898513ae26bc4c58fcb139d01860308024816f00bc7fa8a1c816b28bc12c8803016d024e3568a3680e71ef417e405384de00e6005877c806b00d41558052806b00d405a819f00721b9c15882b32afe024a01cc19f0752007401a804f0072092c2da85250b4e098c07d8733107e47244188bc705e618d45e08be90d7a2fbc32086df12763beca6a8b5d27a601ac59c8bb300e60a2459240fb806a067c00e83a9072a197c12585250426128424a82f301d618d45e38be9003a2f9400e874501f628ec0979185261a2ce2109c19f016a024a0cfc0b5006a013c32f80390fc2147c2da85230ac2169c2ab87191e121eb4ac082b1053a55fc2398831092614140cf821304921e1c60c8b4f1686304c09487431475092612c83d715bd067e291852516da2f445e38259071a))))) (q (q (q (ReplayFast.packedGroup 6 0x5b2064c2b1077d02d658c802f14f100460088ea51d461ce472b404b81921c6420584ad01821bda022c23b0036090200ec01d166e0032008cea71cb61cd43a18e5c801b003400f83d91da217542c0851f0bd2007404590970f360db40de88070fb215fc00882791eba19ec0b5400d803a007c102800d04b201141be8a75234a29da00fc00d04b20074022823b003e06842578d26803f02d400f804b212e0ef40cb944a803f0114006823b04b2007c84b84210749007e022800d047635a414085810a4e096400e801f1b66435c1de872880970114006823b060e0074155804b05320ac402b40b5808a003411d83d90b02003412c801d0f36175c86b925f1e120722037c5eb002e001a025c04b2b0100e636c87f88027022c02285d30d5a3e6406c89bb01ba004c3fe80b50ff21f6400580c10f3215ac3f68609062a104c0ae830b062e1684341842d00dd004e2c381031b2203747cc91c9008a05dc3cc8013079609b44728d72802708dc3f78045002600e43f640138ba6022c36480450bc6016c3c48013001603142b282f1048505de06e86ad002e01142f582110f9a1b4400587ed02ee4844694827482ef011406e82110da2002c3f687cd1f32005c2f5810f8d5209d2081c49b137503764dd80dd008a126c30587f881bb03747cc89bb02ba0c2c02282ab251503760228552816b01142e9810e80df0c4c3fe86d1047224d2036c6c907bd0186022805880bf06a471c401f8a6e14d492f81c8801b003420b801d001a0f2c037863b272e01b42c7804500c206e40f5827d016a00341e5806f272e163c00e863b00da01840dc81eb07b251bc572808b0b2e01141f9801f02ee0c1402f82231c8502d600683cb0f8a01bc1ec878f003a197413683730116176a037c0b500da00343e283cb020607740f183d90f321e3c022823d003a022c12c862d02ee03749dc82d7063e09641098c6500de0e241438d4c82070d14180800c81bb011411e8373003a022c2ed825907e6105418282d6816b01b400687c50796007404583bd0fe61e643c780dd03ba0d9405a40dd801a0ef43f983cb00da0c2c5c9800d077a1fcc1e5806d0616096416a8815097902d618582591c7e1052037cc65071234c41498c3880db0f6400683cb0b1e0074045806d272e190c030406d8b1e0034036806f04b22824180840e80df007404583f70602190a036c00d003a168a030c00d06da01ba006c3d900c2442400e83cb00da3c2486b80451e26003405a837305f62d8406e8103031a06560bb930a831b09647488e69071a3522081c3cb0b1e00740bc81dd03a650345d0910b0fbe4c2c64b839f14c9018600e83cb00da3c2457280610b1e0114789800d016a0dcc06e810303be0bdc02581db176a52d43dc83f720821e32081c3cb00da3c4c00e800d016a0dcc06e82fb00c20964022866d031a0fdc0818248831b007403683cb001a0ec42c7808b0f723b8c3e586531e0d040e1f983f720820c1205acae504b20074374881b020501b61b68259073a00741c08777100d01861e5858f003a022c12c906b032a02d41b6821706e601842f481b901ba01b4016822503ba078c18682d706fe07f400a827e816b0f2c572801d0116163c0ca906b06da0dcc0c680b500c20bec5b080dd003e06e4036822503c6017a10bc3f72616096400e83f91fb60eba036c02d003a022c198833d0eca41a43b487c30daa01b42b74061808a0074045858f032a02d40bb837301ba442c0ee806082ef238c0178b1d07de2bb206ec5ad042d01861e587e1003a022c2c78195031a007c05a806104b22ffc06e40618372070c00e808b04b22b94784800d05f610240bb834303c601047b080610b390d0e1a1842707c604a41cd43e3992232541f18c7c884f33b41c68cdc868730f41a18d36881307740ef8408816b0074045858f032a0f2c0c6801f04b2011411e930b07ee02d46d690331b322b9417d838d0812077c692418d803a022c0c64421877a065a209c835063a0c521feca5f15422c6c9978b2287d32a3455f932f15710a3e1f48745051d0fa673c87431c5d0f5e2b38470879f21c443143cd8b7e16cc2dc83c38b5a1e221dbc0410df50eb67fe94ce875315842918846874f4ea43e98af0873f0074003820504b24c2caab937d15250e6e720838d1c510e5e15b830a872347042ca859286fb29140178a5a84bb09740fa84c884bb0974531436f8a5e28da1b5c0470ca609ca036c06d08aa131c21b42e585ca3c220f6c1ed22f506f60de81b90fd50b9635a886285af0114124426b83122b7a0d4c34b16b206a42138ceb003a0e4438c836f06d633bc139865319e60dc414c8445185d06a61a582e505ae3a24712825907223aa4135804b073606a2135c2e51d12007438c8e9304e609ac3298ea306e20a6464e869d1c250dae12c804b06d50dbe12c801d04d60eb41b5c39b0d210da60bb854d098217c20ebcb1b163e13ac53d802f1542075c58680f52311075e58d8a7b0b8e075c581892d12323b94017833f95421cac57841d796362c7c2758a7b005e2a842e3941323822c8a081c1d702050c3e1c887bd06210c061d583d90f3606841b6806f0bd20f2c9cb81df0f8a022c2cb87c70fe60814471830114ca07f469a832b06be49d4187430187560f643cd81a106da01bc3f981dd0fea0c0419f85bd02e23cec2564365805a) (ReplayFast.packedGroup 6 0xb943b2873305ee0c4402382710eda3c2431b831104724bd418282b1019e084428186bd05160d7c06a833b060e09dc14a81230d290a2e333828b07590bde179832f066a0c14108837f06be428c13b42e586b6021c01686b129620b942a482f7061a140c21b87c506ae16ac1b7435b834a021c016808b0b020d6c35886a50d32165c78482f7059e14fc3c8854086b7022c0d2835b1da20d921b8c07d060d0696360808786e21c640d286e905021ac43998503060e021c10841a5805a069402f81e507b60e82094c30502520dfa316c503060e10fc111462b86fe041c09483068c53054c0de454d80820372293c54d0f8a1a7c2bf85268c4f0cf40dd4625a0f601b230cc61925f1185649e895c83770c140dd84728c2330743df400d801a26ca147c00d051d104e00684128a57003429544cb801a132a16fc00d05bd0a36006828c85bb003416e405d801a01721ccc00d0731087e006821e84a30034128419f801a067a14ec00d05390ace00682b28113003404445fd801a17f20dfc00d037d00ae006802a8c17003445945f5801a228a219c00d08650016006800485a300341684465801a11922f3c00d1129178e006882089eb003427a45db801a41822ebc00d0fb9170e00688be8b5b003432445ab801a1f9a2d1c00d0e1d133600684cc82ff00340bf453d801a14f2133c00d04cd10ee006843a8673003419c4135801a04d20fcc00d03f1074600681d0848b003412242cb801a0b2a01fc00d007d1676006895684170034105425f801a097a2ccc00d17c1165e006880c8b2b00346414593801a1ec21ddc00d077516360068662862300341884589801a35822b8c00d0e0d15b60068e828acf0034a604315801a0c522b1c00d0ca9155e0068b4a8aab00345cf4553801a358a2a7c00d2535153600691da8a8f0034a8b4535801a2f8a298c00d199d14be0068dc48a5b00346724529801a381a293c00d0ff5146e0068ce08a1700346894503801a39da27cc00d1c3113260068e2c898f00346cf44c5801a39d2260c00d1c0512e600687fe896f00343fc44af801a1ff2255c00d1a2912960068e7c892f003471a4489801a3232242c00d19d112060068e0888e700346f34471801a378a236c00d199111560068dda86270034189423f801a08fa225c00d1a4511160068e6e886f00346a24435801a2fc2213c00d170d10860068e30882f00346d34415801a37ea207c00d1c5d10260068e0487f3003467143e3801a30aa1ecc00d19710f560068ddc87a7003468343bf801a35c21dec00d1b0d0ed60068d2e875f003462643ab801a335a1cfc00d18dd0e760068d16873700346824397801a32921c9c00d1c350e360068df8871300346364385801a30d21c1c00d19fd0e060068d0a86ff0034675435f801a382a1abc00d1d1909de0068d1a83770b8c15841a5801a154a057c00d1c721a1c675401f801a15fc2a19060801f0034000879d034a007c2ec87fb04ee1f540dd84a121ae2efc00683c9032e003c0578856837700340dd4345801a39e2192caff005e29c213dc23b06ad09d60178b0884c3003431941bba516007a0c7c47f241505c6006827a82df06dc0124001801a000400f94e925162efc3778153129605ba000c00d037605c47d2818f003e00341cb80008377004c00f4171801a007c0b887d729d24a2c3f792070f160e0a0c4c00d1b4104e6006813882e3007c0c481710bd609d20c4c00d03120dcc665816f177d063e006818e834b0034a74801e831f2efc00f4171803e23f410b416f801a00040a7928a821f0034945406ba47a0934035859c806f29948548abe803f003436c801f1c4600343f087f91a8a0ac46f38645100200dc49f888b04c20e1ca5594c081f7003474540cf801a388a01cc00d199500860068b84803f003436c8313003e00e4006808b0c6a03b40d2879b00421b6a033c573072500e600683ab007100863ec85b1034a3d342c183d50376033c2bf401f801a1b6418980eb047e007c2f580fb004213cc869834502de05c4a10865b00ce415c08b957680cf00340b98237031e043a010c00d064a05c40108525003e178c03386d901f6472418980eb047e17649d8835f04621ab440881a086bf178c0b781710a4a005411b92d707ee16241af83490e623b5c2254325801a1b6400f80fb047e0c94296401f801a00ac00f437394da00bc56e401f801a1b6418980eb047e007c11e852c86db00345dd401f803e0c961ac832524790d16279847f269a4f141949404868754e4954433d801a1c34360430d801a155471c429b801a0a04a6a881d1142323c412829b056a25ba183c00d191d0c160068e388603003499c8e388507003494b8e310506377a17dc00d008e0cd411f42f5a33209ba178c0490dd9051625a814485af10e432d42d5887e52cca5442b1801a3a22103c00d040d09f68e48f2a84f3003481c426d801a4a1a12cc00d1ae5090e00683d2847300345f94225801a2f92111c00d1cfd085e0068bbe84270034a174211801a3a120edc00d1b45072600689fe837b00346d44177963628f42738b0280b3003402c802d02ed06a600694e8832f0f1c185418d801a0bd20bbc00d047e030440a878b076a0e14314805a82d7003402c4103801a305206ec00d0001017e006805e803f0774120401d890214c2006c01f003a0fd400640d982ba)) (q (ReplayFast.packedGroup 6 0x58a1c7d4cb01b90e2606982e302c61d6c1a7c50d01b90b8e062877c81a7024c09480d283a3176436884b881a707441cf83e3069e0d4406982b114f20796249875b0711048e08d827b0246126c158846505b207920bfc5070175048e08d827b071e037409180bd0936419c15880bb05c61ed40bf4123871e0374091850b073a11041d0d06701750e3e13d83898a0e170c05d4385892a0b7a1b7c8c3075d0a0e1cf8283084107960f2838886cb19a42964147828e06f20afc15f1942024a1adc35b0e8a1cdc24b435b87ba103a0bfc46502fe110422a4357870a0f4c142839a8507110426440d585060354294433b881e108421e84c8834b06942e1432f8a2a02ea194c3590d110c9677483ce861b0bfc25440b7885602ea049c0b7002e024a180c3c700310b962c280ba85bb532405d426b82ea28ea12ac3350652151a0dfc01707e505d61f9801715de29e405a8a9f02ea2c644f781bf00a246ac05c41bf94f202d454f81ef163229742bc927b1ee2461c1359541162505d658c80bb0aee0fcc0ba8a79153e520c48c8ee50e562bba05fd01b12f9021e11893c280b331fc1498254804300b401084a100b20962010c02d010e00848e480bf124e0c5428387190cbe013c20d8315227e01141e840bf804200b40df82dd017e08fa16ec02d092a1da205fc0bf021506fe3738495005a120c38a8835005a0722043c02d010d031e14684a104cd021e01085bf010e1c4456840878042021c2cc84a10391021e063805a80430084043802d0679021e04383c70e310086010802d00bd021e0168086812b162c75840878dce021c010c02100b31c641e386e680430084250802d047e030436840218942123424a8049093e156417285610a4a147c17b82dd037e008412780c100b20c2c0129161012a1aca010c2e500420bde28f803510c5008625082dd02a60082172c4a1091a127c2e08b970e3200b42aa429b94fa00bc58e428b813e02ea13dc24304e311bc05d41f783ee459a124c5a90b7612ba11cc0a30175083e43880ba839711fc8c080ba838f005c7e78174835b4fa4865417587ea05d41e48b3682eb0df40d68ac302ea118c8938131016a02ec74e83c700321a2c03f8c31039623840bc891d2a724a8c53b8185162105ee486876282eb09d4539413387ea05d440b40f3a762006205dc0bb026629c44dd80171f322c148e48b0101e608cc2808a970aba2bea079c133002e17ac5388a33000e04cc05d86ad15fa005c5828ae707920f1c52a8203003102ee538843515ce07d45818133002e2c143e785df0b0e083c5198239038e2a5c2e689d1139a0fbc7c5897b1ede40fc7cb88e90ba24a343ab87e90176184c2ff8afb260a295421d88a1217a03cc0bd4239960629c40998017160a1f3c8e48b01286225a47d38f8b15cd083e09981c714062a5a0e3cb030266005c5828ff514e104ce0998a5514e22bfc1928a9726622b9a099c1c71dca04ca0e3c91910de2bfc1928a71152e171c75781ef15fa44fc0e38b03208e425a0e3cad71f362b9a099c325152e1cac57340198266292c532801904922a340f78ab9136a071c6738abb041e2464772823924c6442211ccabd00320924592420f9d5e2564a038ab71442014455941c7957e299400c8249151a07bc55c932b1fea4d1c7da8abd0aee2adc86b840d156504ce532801915720924546908907d604cc1f4872f1eb104ce00c8ab9156a071c26f8abb09ae09245468a650b8e07bc01b8a21005a145c00c8249038608ec5328a8d03de2ae42e3813302c9071e00c8ab904922a3453285c703de2ad401b8a21038608ec0d58c5f123224747728ff9227a03c41078ab3047200b42879381038d08e655a820f1566299400c8249151a2ae462f891d1ff2246c7b785c703de00dc51081ab038e08e4969953502f2060c55b9539155908e603a801904922a345328ab918be2464772913d01e2246c7b781c3047607bc066815f02c24f7411c8f8f156d08e611d85810baa0ecc13d83b90926435c31241c78af2171c70786d3038e100c55b81792375083e00c8249151a299455c85c703de00dc510850900320924056c1c30476062201bc1ab09c23ecc1074019a39202b428282710472200c056858514ca17ac55e83c1155a2aec3e7803700322ad44c88ab70e0a2b244bd897d0d2e3fe413cc1ad0a3a15d493f86d321ca45d200cc0ad006e070c13c887100323b1a056c279006e070c0568a2109fe0c1a138ca6504f2288401b81c304720a2c55984ff015a15ec1388ab5083e1ab45a284b3156d09c613c828b04e200dc0e180ad144213fc2798c9a84e32acc51084e904e10a2e28289ba806f00dc138d1c9157500de525803713762af488e823914ca08c41384037949608e42798ab50e0a17444018613006e2a3213cd26d0472299455e85d10a1a180411982719fea2a3211cc017157d06963ad862c8327103c1cf843f099104fe01e8041062903561418415052214ba043c33d0629011e53984e314f100e6016804701aa021c8e486270b5600e409f8248819f033c21b413f84720c0497a81d906bd03563588087808e00b419e8086819f0e3c1ab4087842211cc31f802d060a1ccc11f8765065e0cd41af819304ed011e0168733010e06948e482e50eca1db417b8311008e0f2c18282b1019e09e414d813f04ed011e043802d034a) (q (ReplayFast.packedGroup 6 0x14c09281750dae0d2c16082e91152253c1b381030031049602986c906fe0c1c077800302460e6c08e809300021154004827b07aa1e0c21f81e5071e02ea091c12301de0dfc1838001017a0494049830b05f6047415c829f07a632d41ce4125843e048c077837f00120c1c0008003185a02f4140828504ae0c2c18b831d06ae130424080b3069e0694204412386fe000c18381390852048c149828505960764093412386fe0c1c077800304c2047404982db000213e43258c2d017a0b542a780f982ba5582077c003017a0c6c08740d3801e20ca029c3070002000c61680bd05620c4c02980f919e210fc077831b024a034a077c2b1062603bc0958f171de223dc21f94df04e503e60018307017a0dfc07c831301260474077c31b0be9034e2fa805508da0c4c1588317063a14c4077828511264bc2029c51b05ce1152004c00302d6000400480bc8007000405e80d3000600263af875d04f5000e1bf80bd00020c1c00480d30006014c0a382af0616162c09141478e160abc185861900ee1e74105814b02ba0e0a029c001017a09ec02980fb85560c2a053c4c7014e076a029c11b0296142c1ce8be707a5000e1838009000202f408e8093000609ec0ae8053077e047446581da80a702f4049800105e209ea001c307023a024c1a780d3060e047404980f102c2014c0048147044602f415786210dae094c000834b000603ea0a3c0bd01a61964157824b1066235c0f285268007047404980b300aa03c401486fd028a12d41a4943b109e213442983eb1de2210c46780d713b2275441181f1028e19ac0be8a99222a21f444288a913060ba40018f8b0d7505f61198274828f13041da843f02fa1012029c0d30cb202f41b380528207135c28483270175034e0048307000202f41588103028e09ec069828305a20bd4178827685eb0c1c0048001028e02f4158810304f6034c14182d10a360bc417d42d185a2146c26084c505f6046c46542d184ee046c0ae866103b62f9c1df427786160c7418d8277090a0e5c29685310e6a015416842778636024c13b811d05e90a0e000814704f6040c0048307017a0a0c05d851301260c6c1bf8277023a142c17accb507a50a0e0a38103017a0c1c00082830a360bd417dc093023a0c6c28542f5800209ec05e82f182ba0dba141c001028e040c18380bd088214b43a98276843f087c05e42778126047418d839c828f040c1588009017a0abc185831d05061d841bf835f01f6088c662814704ed0a0e05e82af061600043a980dc801302f414b83170616002406c80bd052e000413d865305e9069621f923f0289002605e82970cb209bc0048001034a02f414b802d0616057400c81750a1202ec3458fc503b50696987827a80030c1c000828306fd00060d28093023a000405e831b04ed0006000828302050b4635c828127fe12c428c86b506c90496092812b072d042e64d810b09550a0e14180bd034a125402480011db2024c30585e3024a1bb42b14283817a00b406e90670c22218a0d2c0bd005a000405e8175034a01240aa815301ba0c941418651091a4962141c2b10ada0c742f187410bcd09ce18e80ee84d30aac37341c781ba419c9448862834b02f4044817500020ac405e84cd01de1cdc67880f982ba0ee2077c48505ce11c2044c3670dcd00060448001034a03bc32b80bd083203e400740898002069407780d30942195c05e883307be124c2068419038e0d9c04441c7817a0b44244826f055e14f40ba408981761b9c30c854f08860222000c0ef01a6000420680bb0942024c249859d0cae0f7c3628419034a147c966895d038e0fcc13484e90436153c11b913f04e5071e250809309261674077840d038e005c11e42698926103413480ba800302f40d281970e3200020d2c65701a6124c14140ef81a6128432b80ef10c6124c0d28283850601b2134c4e904d2326a141c9bb01b909a608584e90955087e1b38018834b02ec05e854f001e0b44221882d1b8e0222093c38d05b614c2091cd9101b903be24980d3093a03ba085c125023a0fe2077d4c901b9034e01680bd81a603bc250810b01ba161c6c880bc821702f407781a5098602ea05ec0ef01a6024c0858005017a1ed419e80dd0216048c0c983a08247024c1a881be821703bc24d80d281df03bc09180d30376087c09382830176042c283850501b9048e085849501a503be06981bb043e049c08580ef01261254091421f81a6042c24a80ef012606ec3f180d30246087a085c0ef01260ac40698005017a042c3da86ed09ea119402482fb025e132424b8f17065a234c0fe8b990829067e2d78b970cf1042e085843901a603bc04980050562103c64d85ad069a0b641c98335094a0cb420493ed1136244c1fd87e30689042e06980ef0126001405e80bb02161ed42d6410b81de042c04980d3000a02f409787b508c9042e049800501a60bc40c940ef8562034c1c4839f075a05d41ad828f01d2038c1e7865129c2127c077836b047e067c20940ef85620a3c1ad86710dba0a3430e87a301de0ecc134840f05b2042c1c943cf87120eb431680ba876715fc83243ad873e419c06e439f8712034c010862d0c4e02ec13d921d0de10e26287834e85c71d0c18240d381a6017a0f2c5d301b9034e2cc80d305c607941a780d283cb0e2406981e502c60cd43b542e385c6) (ReplayFast.packedGroup 6 0x9e2b0803527a6133c11582248037312c4e0812b196d002e00580f90035000e23780bb004e012c0018c74809710f42218c72804f11bc02580ba803b146c22a82e10991006e00982590002006c00581591375006e00e800b0476449c00d401d804e196400e800080ab086402a404b9c9631dc21f8e468067040c18a40278026009c18883150016176401984b90b761f5449a882b009635e400d850d10c640a411d40338492004c18a85d9095a35e4091402781f2002e0008027002600cc0dd800b01d2038c0a8825b014205b42ec86d107c20d8a019c00b002603a401380e300ba00cc0e8405d8016009c00985d9047e0c3c38c84b901ae00c2019c7010319009e00580e30efa002c37a80e300021ebc092800f252600742fb8359129614aa005c01307a2004c00583fe803b027440f400b803a19643be82a100160f1c37d401d8bfa004e016801d0616004c155800e803b00cc009801d00ce009c02e40678066004c06c40338066018680c800080ab086c10e854a8067004c00e810f0936088a009c05501120c2c03086c906360c6418b831d049e019c00e80130066146437a860907524d9c12786f50926162c2bf83cd056e0f5c21240338bb2027c2f4817b0066034e2b290dc80ab022402a40a39bde0a147084089800200740448157031102260ad800080c3018407d8061063a05d41b380a30ada1764329826f00160222051c0df00c30c5c00e80d319e201841b3815b00320db40b84061803a034c67880670616018428c80a30539034e06082d30001027e11e81888027065c00940678bca1764092847f2842019c27984f7013e0c7418b8319063613542b0843101a63b64114811d024e09a4a204127824a1bd42bf82a2823b049415986f50afe0f0c2cf40d38bca176400586d126da0f0c257409f80ce037c007406788fe1764069800f00ce0d9c37382c480cf11fc06980fb001d007626b809f0176007404984e709d2137403391c916160bbc39794511dc214ea069c31d06361342033c09f0176007404984e909ce00b458c401d805a019c08e8127063a00740698595086605d200ec4d700ce11f409381d1013e176409184a9003a24a2093c11d09ae019c04f80bb001e049c156813102a609a41f84131801e02ec2ec82431056048c25c4127801e1b9c290827a823b135c033847d023a003c157933b051104762ec80898da212ba033c6f5024a00b404f84d70bb2019c2bf808902a604f4300818f08c50226033808909ae277401685bb013e118c08e9019038d048e43187a90e310476007831d0f2d022608e894a80cf019c000802d013e135c0a7815701123e6423140898bca18547f240678b7a00b404f84d700ce003c18e87971376118a033c0670b7a135c044887a813f048c1b3809f024e10b41f2869f0f761b9c007831d2379027ea39812308721764291876f0fae0ec43c784b90002026c0ab809f1d9a40642ec84b9001e0f341d2844b084e105c6a8895d098d049e26b8123024a17642a180d306f50496125824f001d048e26b802d284223f44dd835d07e504760ab800082071bcc00040f9829a000206fc00102b60ab418540d782a20002013c153004d034e0a780008147028c000406785564a4a028c0d7012629ec0338131154207bc58d80d3164627d41fe8309268e3ed42bb80511629035e03380d316462c6c0988aa10236075c184839128fa05dc27d8b0c80cf035c06f8aa123de472458f80d300cd037e06991c9163e037c033c0671619037e06b80d3164629ec1ba927281af02ec53d80f914be15ec06b8b0d01be1544550850101a62c8c08690a90abe1bf42cd40f981ae2c3406f855101a60c2406b8b0d01be140411a93c30b5202ec7478b150ae614742a88aa101a62c8c2ef810d0f2e133c37e841d0f6606cc34940df81a62c8c06f8aa11d7a2bc2077c60d000d037e8e48b1f0176024c27480d7161a024c05d85d109e6021c52f81f32045035e8e48b1f00ce034e00b80d701a6024c0eb80df19ce297a06fca7b002e04c455081ef1636171c3ca803701e23edc58640d3802e29ec0988aa11636034c52f908907da2bc2069c0d709fa2c3453d80171636171c0698ee5123217cc26f8ce702e9034e00b80d281af02ec53d80171636171c2bb90db12323b94069c131067d019e2f58a7b000e29ec59180d30126119c55084e315e20e9c7c583ef12f625f434b8ff90ba2035c89f8087078a2c5428280190176037c03340d796461c1453d8a5f084602ec2c2850504f2264458a40d396461c1453d80d30466035a069c0d3255a297a069c0d31645035e8548aa081a70e9c211820e80a3014405d40cf846a024a029c2cf00a502f60678472816702cc3ce803881671bbc25b4083879200e2029c23f042e1b32004c02113b9000e72284411c95000605e80030002002499d827b02aa0c2c14b82de8013014c05e83170011014e001800100a60e1413d405380a602f2004c001017a002413d805380a6015615c830a80a7000c31480bc801306a424d800380020c1c0018c2d0012014c1bf80ef024611541cd810301f209ec2a7864d01a6132c21f80b300aa047425a8145109e21344298ef11076210c47d8407080a020c06b84ed0c8e448a07cc1230006040c1bf830701de0e6c08e809301f202f2081c00906fe0c1c077800302460e6c08e8093017a)))) (q (q (ReplayFast.packedGroup 6 0xa45768a6f005e070c11d814509ca06220a2ca6f005200ec0438aed005e070c11d8ff114de02d401680290076021c576802f15261e54078900712363dbc12e81c30476171c7ef8164807729bc0a2803b030e075c05a4187810e2bb40149007123a23840e78ae9186200640d2818f030a061c575418f810e2bb40178a930b8e00a42bc81c30802067a0c3c02902f2060c0c3403b828a00a40438aed14de00bc54981ab200e24747fc8fd3007607040bc8aeb030f54e456a4145810e2bb45378029005e2a4c3ca812b01ea0514574415f801603ac0bd4087810e057c01481c314de061c02886ad1376063c575818500ba05dc10581a11885061e00b8af30f9e061c00b822915e600a402e84f303bd061e0438223045200a40e184e909c62ba488e847f016e3afc0f7413b83764472043c0870276074488e81bb1526005c02883a315e504ee7cc81591375021e0af80290386021c09d8aeb15aa06840c38c4282bf005c579802900ea057c575819702762b540d781d1137506be8888050832f00a403c801914de063e00b85eb078e001a0afc0750052021c03d805d1ea9021e00b86ad00a217ac09d8ad5032e29ba033c065015100a60af8aed046e294c0af8aed0052200c3d980672392174402e80b5010e2a4c985902f15d202dc83e8edb0dfa03c44058ebb0429019e529815f15da019ca7d806714a6057c576880300520fdc98591c9016a13a4222406782be2bb40c78ae909ae08a4529815f15da29bc401802908ce2a4c0dc823100ce3e6457580510ae6065c2fc8ad511be0f1406d8018831f057c2798aec82bf294c014815f035e2a4c57989c7261606cc1c891c30f6609743d584eb15d6063c2c480b482bf06bc5498a6f03660f242e3802919ce069c3dc80b50e26256457489190e5e3b948ca8816815f1b0c057413b8052000409d824115da2bac1218ae914de00bc11d81d9021a057a121c02914a60904576857906c2100c09a84d9083e090c470891d2249090e223807f0601090653781d1138e04ec57590bb047a1ab402885cd02f200040ec80170052294c774801303760334549930b06f108f608081050ad104ee0008a6f03b200a452981850aea067c09d8237802e2bca09dc02914a615d453781850002076409d819e8453472405a419f94a62bb4017819f152608ec06682290f2904ee11b8a9304ba08cc09d81d1029300040ec80eb002504ee0148a5314de177c078813b029244f44dd887d00a2063c34b82a924fe11dc201917c846f00040ec81bb0212057e075815e83bf108c574419f805e508c5494029846e29bc014819f15262bb40ef8af3032a3fd4a5c955700a2426457541df846e077c67380dc836302dc9b94029846e2bb40148a93035f00bc537402983be08dc57683af000207644e489c501d6057c0df809307b203c457484d7025600a49508577083e246425f88eb12da4aac0d781b108f6293a11bc0cf046d077e0ef80850032076c03a81d103ae073c57680b515d2501c34581ac82c7002c0758162846b1b0405a41df83c6180c1e48ad514de271c11a825d15da08f404281df1526473405c9045059252ac25e423d8bb217540288681017108de0e88602846b023404b81b902120ca2119c1d1223908be01680b4845702dc269422981e2057a112c0130126042411d41bf839e043400940b587e606fc00b80b4843f02dc26741bf837e09ac10ec1f30379086639583ed0f0a21f413193b11ede40fc2b8411b8236554a054c11b0151052e08d814a8287046c0a140a58236029208cc11b0231082e08d957883e7046c11e41f1823609020f7c11b046d05a608d830a812705a4049416582ca024a0b3c167012504ae09580928137026c04941e5865e024a050c0a101250246048809283b70a2c04940eb81d6024a0ecd3dd0125075e287809283a3143404941cf89ee024a0e3c501012505260a4809282bb0574049413b8276024a0abc157012505660ac8092829f053c04940998132024a086c10d012504260848092837708cc04941a9858e024a0d2c36701250416082809281ff03fc04940e181c2024a073c0e7012505360a68092811b0234049419f845e024a04bc09701250406080809282830504049405980ea01620cec5a5033d066e0a883b2803f049400f400d8bb200320cbc7e1078100ee2ba803a831f200c1d3406d801601b20bec00b04a105ee005845082ef002c40841758016067203bc00b00ed05b600585a282d7002c419416382a222f20b0c00b0f05056e0a885da82ab002c29c4153801620b20a8c00b0db102a621c80a8829710e428c41478872106a05dc46b0175051627880ba827b116c05d413988ba02ea09ac40d017504c620880ba8257142405d412788be02ea04dc09b0175048e22980ba823b113c05d40fb8d5e02ea050c0a1017503e635180ba81df11a405d40e988c202ea071c4590175024604880ba81bf10bc05d40d9885a02ea06bc58b017503161468134815f002c3c0409f88621cb204ec5c712b217b4049819b0175022635a80ba810b027404940678bd6005c077402b801600aa02ec5050175016e18e822880970a3c1584035810a004e0b180928017004c00585d9006a175c0e440358016004c02f400b8016024c009803500961b2402d80c5015d012e0098599006b000400581cf0002003c1db83c72525) (ReplayFast.packedGroup 6 0xd440d8810681030204070409985da0bf40074081800e02042be85cf00fe027404c819903de17fa04cc0fb0103027404c80810792292204cc007002e01fc05d80b509d202e458b85d102ee15cc02880c501fa13cc53380bf003201f464d80a901da026205fc17700a202fc03f40c580fe13a40d9841f01ea23bc47080db003202fe10c802881774724003408180fe02740e181ef000e161c05d91c9278a02d40dd800700fe02740e181ef1f32014400b80bf01022a8a05fc007002e01fc23386e11e9102ee04e800700fe070c0f7820e816f0d6c158408783b20c5203fc007002e00a400380e1016e03ac0e881bd019e07642c98267017e01fc2be91f32176021c11e8012810f18243d180630b9205b4055407f816e03ac0038087239202d40ec80bf0bba038426d80bb03a201fc0a38043002502fe30b861b0d4e031205dc1f5000e17440e8815f094e12a402884770dae17349d487e90a6a488203fc0b7013a06f400380cf010e472405a81d901c2136c0e8838701e2050405d8c9b017e01fc201801904c604ca05dca4914c202ec75d81f6817f001c8e480b5017e2a6c0c2927f120621e44dd90bd00a102fe15f913d1f06298493f8b16817729246238a60816f001c8e480b503a2021c0de800b000201440ab814d0dba0ac405b84db05ca028405d8018816f002c136827d0731026623f90f70d4e129c0218146810f001c0de80cf010e295c0e389bb000e06f406780870196298404e80bf1491021e00381bd019e027406580990b9e02dc0438145135e076408681c70b9e061c0758a67002618740b6813a810f001c0e38001028205340439436828b001c0e38007137601442e690bb02f202749858962816f001c0de80cf0375026600381bd019e06ec00381c7021a02640a4810d000e071c0a282e5016e471c2674145837a05341408007038e033c09dc5d114ce11fc88280aa8133043400381c7037a006409d8099029a02842e8943708fe43dc04384a70d4e051a09dc019034a001c08681c700260004075413380020f540c98f0d044d045e0ec8116813b027400381d1013a04ec00341178212059207dd0bb000d0276070809d078e039e00c820b06e103861d080068197005c003409d9426001a035c117030d001e03583c9013a001c1b9409d813a001c56e8a9129720fb40144007800e014404e818b1292001c028809d15ba1e1c6e48028814f14942da85b901960092017c3710031001e04e8007005e038456e9127153a00a43958f65213900be04e8eaf12363dbc014909d12323b9401780e1014d001e00380e1879201aa05ccebd0051001e04e85cb000e062c05c4007800e0274757891b1ede551401440b986e62b74548932715c501ae03580b8813b01ac04e80b986fa14aa04ec09d162202e489480b9227e2b740d380511da20384a25817913ce00a47ed8377230a13bc40b40e18b9a279c3bd85ef0052205c0fa88cc81732c7405c8a9d000e40a405fcff500a102e689f8204813b163c01480b9013a02cc05f8050813b164405a80bf00a2002c84b81792a8a3dbc48d809c817f00a40da8577026a2cd47c691ba80d7070c035802f0a55029e3958a9080d7070c0c180bf03e201ac0a2801880d7070c05f81f1030600040e78a9d276207341de83af24e2097c03d84950112029c076833700d502fe0c1800103b202fc00c80e1060e0c1414a821081c30c1c06e807f01f502fe05f8051030600040ec85cd039e2a74070826501ce0c5436b80290fa21fa44b9887720a60f1c1b940e1839e2a7405f81830002038408489e703860f1c3378581040a17841fa8133045a4cdc2f7915881c3042407081fb03d1051603c83ae81ab05340de40bb81760a2418a40bb838a151c3648145038a03544af9307017600840a941c58cb2207a0c1c075039e2a7410181c5030a060c588953906e5080e03a8179038b02fc02881c510ce3dbc85e802883d30b34a23416d859a0f9a05fc1cf153a449c0e78a9d00520a6c0b68075017e05e40c29097162105b60f481bd039e2a74102820303861e74005804501d605b40fc82248407070c0ef40bf817e3e2a0f4c1c3001607640efc1f10379073e0e1820d0a5506ee52b85eb002e001c00b8b0f039e2a640dd81df161a1ab41e38029160e080c55a41df8052005c5878f8b03ea25ec7d38f6f27de427c58341bb837608ca0e7c017161e3fd458686ad160e520491640fd802e2c3c07e820d03de3e640e740fd879201bc58482751532077c5878ce7016a256448c8ee501f9077e13a8a991612171c7c28028839f3fd458641c183ba07c20d8c2b702d104be2738b08825b13a4111401180221d9405a401b831204b400d812f012506be33884ba82c7058c2dd815a8357061c05b919e833f08fc2508546832f091c1a1418f8eda02d2060c0c10285059e98680aa825b309c6258093025a314200dc01b0125058646a80aa824304840b34145867a0582047c08f0ece02d2057cf4b005102b607d80b4810f13cc23f91c9015e3de2004c82b00121b0201dc05d05b900de04d80910a9500a60438aed0052070c53785c7005e2a4c11d825d0f2a03c401d8145015a02d401681b115d200dc0b3807503d102b605681450076021c5768a6f005200bc549879501e2137c574818788fe087a056c03b010e2bb45378029005e02b20a2c03b010e)) (q (ReplayFast.packedGroup 6 0x29c01c85b10b664bb45c64039808e019413f867f03aa0622011c3210216076200dc043000a00b405a93b103b200fc00c813109d22652002c03f013e00540188005007e013c00d802303fa00fc0278005003600c402980c70c12067c1668095050203a4954851f0072150434c804902c223540b786728093032c05a40398baa147c3118791097600e45cb905b02c1008e0188053018e18240cf82cd012a0a0401f867706560cb42a085230046019407492a9004a02ac0c887911fd1008e01a80eb03be02441aa807100aa243200dc005007e00c4021807903f900562c3803f1589001601f804f000a193c302803f009e006404780150f8a006c0268031078e02f404e401b828e022200ac08f0f8a016400c803f000a0d043278347011e0af400a801b1ea63fa4093858300460124037402381ee008c088823b015e041200dc04d01ee008c088810500363ba409a80af8022062200dc1dd03dd0056018803f00b200141a0864f068e006404782bd059a02bc7a980150baa3f9c822855b266e08ec88f801b023203aa057c0150ad205cc04e80870715027e3b580de811f00fc04786c101bd001601f80310032027c0cf83310009027e018809f062a00fc36080b5057a11d204fc03f09420af4047409183e6048203cc0490086016e2a3832d0069016601f8031003201640cf82f9054e023a02cc031007e151c19682a50069013e32b8651011d00fe027805d012203cc018804f027a04e40b8828100b6013c08e80e3049a00fc18b831f0192016403c81f10bd206e42b780291e82163203cc13106a9016601f8031009e038c09c813d00b60c7c18b805903e602bc04f80db01a601e462940db83e6311403cc07900ad034e14983ae813f07ac88783a5013d032601f804f0272016c02c80c926b207cc190831f01a5032602d804f027a04e401881f1171e2ccc1498b7c807f00c40278139027a00fa04fc3c90139016602d81c1009e00c40488139027a013402c811d01c60c5c18f80af013e04d4766409f83da0f240e994ad084e15ba02ccc7f00b22d4a02dc04f0272036a027c031037a013c0ae81f8809f06f4027803103e6038404f8493028e024424a861f00b60c4a04fc0c9037a013c0f980310092124c24381f9062600b418c831b276202d40a580191586027c345807d0d1a065464940e18832124c04881bd009e07cc01884950626093c02dc02d0636016a064c04f037a02ee0f181f080b7052c18c805a812300c40fc404f83a21244027801900fa0c1c031c20b03c64b14105404f80624ec40fc40318cbe013c0488f090176024c01880c9028e12540e8824b00ae01ec9d88593060e046c3048062819300c402e80928063024c32f804f00622b12037c06f0449024e048865f0192024a06fc4750169024e04880bb03be03ac78481a90cbe024c0eb80dc8127092c0498035008a07fc30380dc81b7079406e40cf85c60842065cc0d17aa1cfc6104005806a001407540bb81220f2c78440918122174432f804f04c600c405d80ce812324dc02782630122197c0654091879206f411d804501b603ac131804f0cbe0bdc125812b27320e5404a87b901ea024417f82eb124e511c2f080de8123092c17b804f0792036c0de865f04c64e641ca8095008a1ee407a823b106e04ac0758b970026024407280e081eb08ec0ff821b01fe0da2072c2210c1d038602782f70ade058409140df972e013c32f82f704964e6441b80952a7200942b7814701bd036e1e481de81b311242a2844c819f051c01d40cb8176051a062c335048902fe1a990a08177525c9cc8fe8817305640de40b38446029627584e31611011e03280a4800f001c023409d800e29b204cc0071f5d022e0038b26810f001c4714081800e29ca039c00714ed015e0038a4480630b942be8146805702d4006821300a1007e34584e91d31004626e812e801f002c04c400d801a26ec00781df02c5003e1e5800f001a0544005808b02b612dc3ec882b00621e6c3cc856b01da49d416b81a1012a18240db8080801f001c536800d02a2002c045909702b612dc3ec882b00621e649cf856b01da02543048567221a051c040400d8016003400880b3001e0bcc02b400f80e600ac007809d0f360ec43cc81a102b6007c2db85b10f76021c0f081dd01b23e640a5408788620782039c151001603ac043402b813a001c2b38a6c8023001c0078799013a0ec43cd802b00e629b400681510016007c35083cb0342238c9dc93b106660042039c00f001a002c179865d04ca01cc095879b028e05f2039c00b001a0bcc0be800b04ca0034179800f0cba0bac03980b9212e051a05cc05d02720f2c037407380160994007865d0a6e0b5c07180b880df07c40e6400d801a003e0a884b6801b003c006939f00af3c240be400d817e003c32e806f00ae002c1328147017602741d880070056002c132865d02a2022c0ad801f0796003435087bb01ca01cc00888e3041207bc1fb8f99058502fe05d85870b1e077a037c581001e0544005879b28da125403740bb82a2002c07581a9062102e60ad808b0afe03643dd81a32949015e02e812b001e17640a8815b096e09243eb865d0816007c9bd80f923ba0f2c155829903e2015a04ec5d90671020606c94a480ff02cc05a406f83ce0c42003c07f00de001a03fc00700fe020400091c9016a) (q (ReplayFast.packedGroup 6 0x160008303000a08a4008800105fa001400d801706464ec400c860303c6003c0b8401b8002005c00282290606003c2b6800105fa003c9d88323003205c400285d10012082c01d4011802e003c2b64005845e000418182fd01da003c00b80092762006400280a522de0c8c00a400580024ec400b800908fe045400184e901522652001c01703550006004801d0006000400b8021001e09c40de81e3000a000c114800903e20ef2002c01700060084007800104e208a4004834d003208e40ef4001800600840078017067600140018229001201cc273947712363e5c0148005000608a400480730b8a008400b87d100021fa400886d705b212a406083928023010401e826c800b00140284003802e003c0258011002e00241a8800f0942000c01e80c1042e004400b800906a2003c2508003007a123c251803f008a067401386c50186050a008c00f002e012c00b80090022011c06285468023003c00b8474801f00440078017001200e411185d109d200ea008c00f002e00240968009001e005c0778ac5001a01ac059400f8d0a003c01a80ad0032002403e800500a208a401b80110035003e114800d843a0022005c3a1014900160a88017001a003c0bd800b00260c4c18e8004801b054403f80170096003401286710f3a05442ec8125002e12e4288819a804b005c0a880b700fd005e0128019006200cc00b802509320024015805d258a00b400c402b805e005c007800900ea033426b834b026e216c015402f804a00240178039009100ce004803300ba077a019c02501ce0022012c01709360ac401293b1009a08a406780252762013402e82bd006501361e581df0011001e00380b4804f1ccc013404982fe02d2010c0210169011e3998174808b1ccc03b4043830202d201fc73302a900e639980dc806f48c405a40358d6202d2019c031003200241e5830700f6015a018c009006200cc1b8817e806700c406e80092392017405f80b48063002401982810012082c0418030806705fc018c0b506a60c12016c07d03c60c1a015c051123e51fc0394017837a00d400b8025001207cc01f86c1005a0c4423c817f03e200c44868113066a1d940948307005600ca018c02d03e60fac01840358012005c0f881e301b900ce09f80a8802f0094004801700664ec4315403380120174017801780ba17440048063079617442c385ff002e00949d8800903de021c018c30506fe047c21d402b856a0aec18a4025800200cc0188025078e0712012c02b004a0962019c0310056009400083b704b100c6012805f005700ac3bc80008057126c0e48025801200760b482b70001006e0408073035a4a8a004c00903ae074405c80dc800f1b04003401380620c32004c009004a00040ab81bc801300940158021006612a40098001006a02c40048019038a154c136801d01160eac148846c801300cc012802b2392008425480350202059400080091efe004c0508085008a006a01ac77d0b3100ae05a80250026012c23a816b02ea195c01580330aa6095400e8747075602641c0403380720092015c013004a0004207826d029a081a012c01303b2011c36080b500470c1410887470445004e0098ec3005603ac0ec83cb057a0892009c02b01d607640198547059a099c011864d0d9a182436080190086004c2c7804d03b6023425d81af004a19d402485250a65004e021802b01d607640198547059a3b0c13380230d821934112852b0bc2004c0848333035e00da009c02b01d607640198547059a099c0218ec30a5617842f48225004619343668609000a415c01a87c90026115c2f84043803200cc761802300561b040ec80eb0c9a013c112852b0086026c2f48109022e00d425d81af0cee0d1c11087c9241d013e0ec8097009b016c0fe40338056008c76186c10a9a00ac0758023142e3b0c0498201009e00cc36081d90c9a013406b858f035e059c112404f8202511a026c0eb04ce19343668609142e0eec5cb8093006a004c01283c9106e14aa01ac5a70b6a129a019c02b03b203ac13380230c9a1b343048ec30d8202d413282b501121a842d08035037e089429181050202163c012934f036e15bc96e80ca8057008c3268033005a01b4030802b021d00ce01181030c9a0cf403682168047011c01181a500660134000814d0319013608180468067011c01181a50065011e07581d9000f001c2544023804600e606a80008057053c000402389520084373802b0aae065c000401b84da007421e8552802723540348012800f00c418a4005803600140ec93b1005a001c1d080b501e2100c00c84e901a2216403e868b11c2036200dc005005a02d40ec803f003613a427184eb03962c2200dc03f044500566f78e11050e3a62003c015000a00b405a81d9007e006c01f800503b2005400380bb0311001e01f8023000e00149d880311936028c00c4023802a001401680b503b200fc00dc4e909c613ac1158b08800f0014190803f005a02d40ec801b09d208ac003401b800a006c01680b52762076401f8023060600e403380e90ad900e60028023060600b405a93b1007e15b43288677097600fc002802d016a008c181856d024e00fc0118005005a037424f85fa8047001400d93b103b200fc01c8067004500e60028321007e00c418b8313049a006c9d881d9093a122c01180650246) (ReplayFast.packedGroup 2 0x440068001000a000c00b8013002e003c00280010046001a001c001001e005c00480030086415c04f93b10032007c1d080b280070014000800f002e002412a801b045e4ec41918019003e0054001800a8037001400b82450011004600b8ec2800b0014000800f002e004411a818e8023001400780170045)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35619 : (runProg 6 (evenMask 217) (s35619,get4 s35619 0) p35619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h64 h78 h87 h91 h92 h93 h96 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35619 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3210 u128 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z692 u16 16) u30 30),Z4616,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6626 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2485 u128 128),Z7517,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z162,Z3464,Z162,Z162⟩,⟨Z989,(R Z5159 u78 78),Z989,Z989⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z6838 u64 64) u128 128),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u113 Z2617 113),(R Z7787 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3713,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1135,(R (R Z5757 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2084,(R Z7062 u16 16),Z2084,Z2084⟩,Z2790⟩,⟨⟨Z470,Z3885,Z470,Z470⟩,⟨(R (R Z1302 u91 91) u93 93),(R Z6238 u16 16),(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7328 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z2956⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3319,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z756,(R (R Z4789 u32 32) u96 96),Z756,Z756⟩,⟨(R u43 Z1792 43),(R (R Z6708 u64 64) u128 128),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2511 113),(R Z7602 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z186,Z3521,Z186,Z186⟩,⟨Z1021,(R (R Z5275 u32 32) u96 96),Z1021,Z1021⟩,⟨(R u102 Z1988 102),(R Z6885 u16 16),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u124 Z2663 124),Z7843,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z357,Z3762,Z357,Z357⟩,⟨(R u87 Z1180 87),(R (R Z5785 u32 32) u96 96),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7176 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u87 Z2823 87)⟩,⟨⟨(R Z508 u78 78),(R Z4156 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1344 92),Z6318,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u45 Z2311 45),(R (R Z7364 u16 16) u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u124 Z2987 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3372,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z829 u78 78) u96 96),Z4888,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1853,Z6759,Z1853,Z1853⟩,⟨(R u49 Z2527 49),Z7665,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3572,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1042,Z5408,Z1042,Z1042⟩,⟨Z2020,(R Z6927 u16 16),Z2020,Z2020⟩,(R u49 Z2700 49)⟩,⟨⟨Z384,Z3816,Z384,Z384⟩,⟨(R u87 Z1196 87),Z6018,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2206,(R Z7259 u30 30),Z2206,Z2206⟩,Z2852⟩,⟨⟨(R Z559 u91 91),(R (R Z4431 u32 32) u96 96),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R u27 Z1383 27) u28 28),(R (R Z6446 u64 64) u128 128),(R (R u27 Z1383 27) u28 28),(R (R u27 Z1383 27) u28 28)⟩,⟨(R u109 Z2328 109),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3417,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z908,(R (R Z5020 u32 32) u96 96),Z908,Z908⟩,⟨Z1879,(R (R Z6792 u64 64) u128 128),Z1879,Z1879⟩,⟨Z2574,(R Z7697 u30 30),Z2574,Z2574⟩⟩,⟨⟨Z276,Z3654,Z276,Z276⟩,⟨Z1107,(R (R Z5615 u32 32) u96 96),Z1107,Z1107⟩,⟨Z2058,(R Z7002 u30 30),Z2058,Z2058⟩,(R Z2759 u38 38)⟩,⟨⟨Z401,Z3854,Z401,Z401⟩,⟨(R u87 Z1228 87),Z6150,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u107 Z2232 107),(R Z7301 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2885⟩,⟨⟨(R u92 Z607 92),(R (R Z4567 u32 32) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1563,(R Z6574 u30 30),Z1563,Z1563⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7457 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3235 u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z696 u30 30),Z4680,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1755,Z6658,Z1755,Z1755⟩,⟨(R u49 Z2492 49),(R Z7536 u30 30),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z166,Z3489,Z166,Z166⟩,⟨Z995,(R Z5174 u78 78),Z995,Z995⟩,⟨(R u102 Z1972 102),(R Z6851 u30 30),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2635,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2635,Z2635⟩⟩,⟨⟨(R u87 Z334 87),Z3722,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1140,(R (R Z5769 u32 32) u96 96),Z1140,Z1140⟩,⟨(R u102 Z2088 102),(R Z7098 u30 30),(R u102 Z2088 102),(R u102 Z2088 102)⟩,Z2804⟩,⟨⟨Z477,(R (R Z4081 u32 32) u96 96),Z477,Z477⟩,⟨Z1315,(R Z6266 u16 16),Z1315,Z1315⟩,⟨(R u107 Z2275 107),(R Z7335 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z2970 u60 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3325,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z774,Z4806,Z774,Z774⟩,⟨(R u43 Z1804 43),Z6719,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2515 113),Z7635,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z190,Z3528,Z190,Z190⟩,⟨Z1025,Z5308,Z1025,Z1025⟩,⟨(R u102 Z1992 102),(R (R Z6900 u64 64) u128 128),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u124 Z2668 124),(R (R Z7851 u64 64) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z365,Z3767,Z365,Z365⟩,⟨(R u87 Z1184 87),Z5855,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2169,(R Z7193 u30 30),Z2169,Z2169⟩,Z2830⟩,⟨⟨Z512,(R Z4176 u78 78),Z512,Z512⟩,⟨(R u92 Z1348 92),Z6334,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 Z2315 109),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z2991⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3380,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4927 u32 32) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1860,(R Z6766 u16 16),Z1860,Z1860⟩,⟨(R u49 Z2531 49),(R (R Z7672 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3591,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1067,(R (R Z5466 u32 32) u96 96),Z1067,Z1067⟩,⟨Z2032,(R Z6937 u30 30),Z2032,Z2032⟩,(R u113 Z2714 113)⟩,⟨⟨Z388,Z3823,Z388,Z388⟩,⟨(R u87 Z1200 87),(R Z6066 u30 30),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2214 43),(R (R Z7271 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2861 u64 64)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (R Z4515 u32 32) u93 93) u96 96),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z6460 u30 30),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2335 45),Z7406,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3434,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z929,(R Z5093 u78 78),Z929,Z929⟩,⟨Z1883,Z6801,Z1883,Z1883⟩,⟨(R u49 Z2587 49),(R (R Z7711 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3668,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1117 u30 30),(R (R (R Z5710 u32 32) u93 93) u96 96),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z2068,(R Z7006 u30 30),Z2068,Z2068⟩,(R u102 Z2770 102)⟩,⟨⟨Z405,Z3873,Z405,Z405⟩,⟨(R u87 Z1234 87),Z6174,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2238 107),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z2890 u128 128)⟩,⟨⟨(R u92 Z611 92),(R (R Z4571 u32 32) u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z6586 u30 30),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7466,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3252,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z747 u16 16),Z4716,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u102 Z1770 102),Z6678,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2499 49),(R (R Z7556 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z174,Z3496,Z174,Z174⟩,⟨Z1002,(R (R Z5237 u32 32) u96 96),Z1002,Z1002⟩,⟨(R u102 Z1980 102),Z6856,(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨Z2651,(R (R Z7817 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨(R u87 Z342 87),Z3737,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1145,(R (R Z5774 u32 32) u96 96),Z1145,Z1145⟩,⟨Z2092,(R Z7137 u30 30),Z2092,Z2092⟩,Z2815⟩,⟨⟨Z489,Z4088,Z489,Z489⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z6278 u16 16),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u45 Z2299 45),(R Z7339 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z2975 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3337,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z810,(R Z4857 u93 93),Z810,Z810⟩,⟨(R u107 Z1827 107),(R Z6732 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2519 113),(R Z7655 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z194,Z3550,Z194,Z194⟩,⟨(R u92 Z1029 92),(R (R (R Z5363 u32 32) u93 93) u96 96),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1996,(R Z6917 u16 16),Z1996,Z1996⟩,(R u124 Z2672 124)⟩,⟨⟨(R Z374 u16 16),Z3793,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u87 Z1188 87),Z5962,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2177,Z7210,Z2177,Z2177⟩,Z2834⟩,⟨⟨(R u43 Z530 43),(R (R Z4216 u32 32) u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1352,(R (R Z6348 u64 64) u128 128),Z1352,Z1352⟩,⟨(R u109 Z2320 109),(R Z7379 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u43 (R u27 Z3015 27) 43)⟩⟩,⟨⟨⟨Z87,Z3388,Z87,Z87⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4981 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1866,(R Z6773 u16 16),Z1866,Z1866⟩,⟨(R u113 Z2551 113),(R (R Z7677 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z258,Z3620,Z258,Z258⟩,⟨(R Z1093 u93 93),(R (R Z5471 u32 32) u96 96),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2046,(R (R Z6958 u64 64) u128 128),Z2046,Z2046⟩,(R u113 Z2725 113)⟩,⟨⟨Z392,Z3829,Z392,Z392⟩,⟨Z1217,(R (R Z6100 u64 64) u128 128),Z1217,Z1217⟩,⟨(R u43 Z2223 43),(R (R Z7292 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2867⟩,⟨⟨Z593,(R (R Z4555 u32 32) u96 96),Z593,Z593⟩,⟨Z1478,Z6486,Z1478,Z1478⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7429,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3452,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z933,(R (R (R Z5148 u32 32) u78 78) u96 96),Z933,Z933⟩,⟨Z1887,Z6821,Z1887,Z1887⟩,⟨(R u113 Z2602 113),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z3684,Z300,Z300⟩,⟨Z1126,(R (R (R Z5715 u32 32) u93 93) u96 96),Z1126,Z1126⟩,⟨(R u102 Z2076 102),(R (R Z7026 u64 64) u128 128),(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z2775⟩,⟨⟨(R u65 Z437 65),Z3877,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1243,Z6202,Z1243,Z1243⟩,⟨(R u43 Z2243 43),(R (R Z7311 u16 16) u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u45 Z625 45),(R (R Z4575 u32 32) u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1588,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1588,Z1588⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7482 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3262 u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z751,(R (R (R Z4758 u32 32) u78 78) u96 96),Z751,Z751⟩,⟨(R u102 Z1775 102),Z6694,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2507 113),(R Z7598 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z179,Z3505,Z179,Z179⟩,⟨(R u92 Z1017 92),(R (R Z5270 u32 32) u96 96),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u102 Z1984 102),Z6869,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u124 Z2659 124),(R (R Z7836 u64 64) u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z348,Z3758,Z348,Z348⟩,⟨(R u87 Z1176 87),(R (R Z5779 u32 32) u96 96),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2100,(R Z7141 u30 30),Z2100,Z2100⟩,Z2819⟩,⟨⟨Z501,(R Z4128 u78 78),Z501,Z501⟩,⟨(R u92 Z1337 92),Z6294,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u45 Z2307 45),(R Z7345 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u124 Z2983 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3352,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z825 u78 78),(R (R Z4863 u32 32) u96 96),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1837,Z6750,Z1837,Z1837⟩,⟨(R u49 Z2523 49),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3559,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u92 Z1033 92),(R (R Z5377 u32 32) u96 96),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z2012,(R (R Z6923 u16 16) u30 30),Z2012,Z2012⟩,(R u49 Z2682 49)⟩,⟨⟨Z380,Z3800,Z380,Z380⟩,⟨(R u87 Z1192 87),(R Z5994 u30 30),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2202,(R (R Z7237 u64 64) u128 128),Z2202,Z2202⟩,Z2844⟩,⟨⟨(R u107 Z545 107),(R (R Z4330 u32 32) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1372 27),Z6386,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u109 Z2324 109),(R Z7388 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3394,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z904,(R (R Z5015 u32 32) u96 96),Z904,Z904⟩,⟨Z1874,Z6781,Z1874,Z1874⟩,⟨(R u113 Z2555 113),Z7682,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3637,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1099,(R (R Z5610 u32 32) u96 96),Z1099,Z1099⟩,⟨Z2054,Z6976,Z2054,Z2054⟩,Z2736⟩,⟨⟨Z397,Z3845,Z397,Z397⟩,⟨(R Z1224 u23 23),Z6114,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u107 Z2227 107),(R Z7296 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2873⟩,⟨⟨(R u92 Z599 92),(R (R Z4563 u32 32) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1489 u30 30),Z6514,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7443 u64 64) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨Z158,Z3458,Z158,Z158⟩,⟨(R u87 Z968 87),(R (R (R Z5153 u32 32) u78 78) u96 96),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u45 Z1904 45),(R (R Z6828 u64 64) u128 128),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2612 113),(R Z7782 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3694,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1131,(R Z5748 u93 93),Z1131,Z1131⟩,⟨Z2080,(R Z7053 u16 16),Z2080,Z2080⟩,(R u102 Z2780 102)⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨(R u27 Z1266 27),Z6226,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨(R u43 Z2249 43),(R Z7321 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2942⟩,⟨⟨(R u109 Z657 109),(R (R Z4585 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6610,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2479,(R Z7492 u30 30),Z2479,Z2479⟩,(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3211,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z693 u16 16),Z4620,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1731,(R (R Z6628 u64 64) u128 128),Z1731,Z1731⟩,⟨(R Z2486 u128 128),(R Z7532 u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z163,Z3465,Z163,Z163⟩,⟨Z990,(R Z5160 u78 78),Z990,Z990⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z6848 u30 30),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2626,(R Z7788 u30 30),Z2626,Z2626⟩⟩,⟨⟨Z331,Z3715,Z331,Z331⟩,⟨Z1137,(R (R Z5759 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2085,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2085,Z2085⟩,Z2793⟩,⟨⟨Z471,Z3886,Z471,Z471⟩,⟨(R Z1304 u91 91),(R Z6246 u16 16),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2272 107),(R Z7330 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z2963⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3321,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z758,Z4795,Z758,Z758⟩,⟨(R u43 Z1793 43),(R (R Z6710 u64 64) u128 128),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2512 113),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z187,Z3522,Z187,Z187⟩,⟨Z1022,(R (R Z5276 u32 32) u96 96),Z1022,Z1022⟩,⟨(R u102 Z1989 102),Z6889,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2664,(R (R Z7845 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨Z359,Z3763,Z359,Z359⟩,⟨(R u87 Z1181 87),(R (R Z5788 u32 32) u96 96),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7179 u16 16) u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2827⟩,⟨⟨Z509,(R Z4166 u78 78),Z509,Z509⟩,⟨(R u92 Z1345 92),Z6322,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u45 Z2312 45),(R (R Z7365 u16 16) u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z2988 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3373,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4894,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1856,(R (R Z6763 u64 64) u128 128),Z1856,Z1856⟩,⟨(R u49 Z2528 49),(R (R Z7666 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3574,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1063 u23 23),(R (R Z5433 u32 32) u96 96),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2021,(R Z6928 u16 16),Z2021,Z2021⟩,(R u113 Z2708 113)⟩,⟨⟨Z385,Z3817,Z385,Z385⟩,⟨(R u87 Z1197 87),Z6022,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u43 Z2210 43),(R Z7263 u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2853⟩,⟨⟨Z565,(R (R Z4432 u32 32) u96 96),Z565,Z565⟩,⟨(R (R u27 Z1385 27) u28 28),(R (R Z6448 u64 64) u128 128),(R (R u27 Z1385 27) u28 28),(R (R u27 Z1385 27) u28 28)⟩,⟨(R u45 Z2330 45),Z7399,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3418,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z920,(R (R (R Z5063 u32 32) u78 78) u96 96),Z920,Z920⟩,⟨Z1880,Z6794,Z1880,Z1880⟩,⟨Z2575,(R Z7703 u30 30),Z2575,Z2575⟩⟩,⟨⟨(R u102 Z277 102),Z3656,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1108,(R (R Z5616 u32 32) u96 96),Z1108,Z1108⟩,⟨Z2059,(R Z7003 u30 30),Z2059,Z2059⟩,Z2762⟩,⟨⟨Z402,Z3861,Z402,Z402⟩,⟨(R u87 Z1230 87),Z6158,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u107 Z2233 107),(R Z7302 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u92 Z608 92),(R (R Z4568 u32 32) u96 96),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R (R (R Z1566 u78 78) u93 93) u96 96),(R Z6577 u30 30),(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R (R Z1566 u78 78) u93 93) u96 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7458 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3236 u64 64),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z697 u16 16) u30 30),Z4692,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1756 u38 38),Z6662,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2493 49),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z167,Z3491,Z167,Z167⟩,⟨Z996,(R Z5182 u78 78),Z996,Z996⟩,⟨(R u102 Z1975 102),(R Z6852 u30 30),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2647,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨Z335,Z3724,Z335,Z335⟩,⟨Z1142,(R (R Z5770 u32 32) u96 96),Z1142,Z1142⟩,⟨(R u102 Z2089 102),(R Z7109 u30 30),(R u102 Z2089 102),(R u102 Z2089 102)⟩,(R Z2809 u23 23)⟩,⟨⟨Z478,(R (R Z4082 u32 32) u96 96),Z478,Z478⟩,⟨Z1316,(R Z6270 u16 16),Z1316,Z1316⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7336 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z2971⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3326,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z775,(R (R Z4828 u32 32) u96 96),Z775,Z775⟩,⟨(R u107 Z1815 107),(R Z6722 u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2516 113),(R (R Z7642 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z191,Z3545,Z191,Z191⟩,⟨(R u92 Z1026 92),(R (R Z5317 u32 32) u96 96),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u102 Z1993 102),(R Z6901 u16 16),(R u102 Z1993 102),(R u102 Z1993 102)⟩,(R u124 Z2669 124)⟩,⟨⟨Z366,Z3769,Z366,Z366⟩,⟨(R u87 Z1185 87),Z5862,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2171,Z7194,Z2171,Z2171⟩,(R u87 Z2831 87)⟩,⟨⟨(R u43 Z519 43),(R Z4184 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1349 92),Z6338,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 Z2316 109),(R Z7373 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z2992⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3382,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4942 u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1862,(R Z6767 u16 16),Z1862,Z1862⟩,⟨(R u49 Z2532 49),Z7673,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z244,Z3595,Z244,Z244⟩,⟨(R Z1068 u23 23),(R (R Z5467 u32 32) u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2041,Z6939,Z2041,Z2041⟩,(R u113 Z2718 113)⟩,⟨⟨Z389,Z3825,Z389,Z389⟩,⟨Z1201,(R Z6068 u30 30),Z1201,Z1201⟩,⟨(R u43 Z2216 43),(R (R Z7282 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z2864 u64 64)⟩,⟨⟨(R Z589 u28 28),(R (R (R Z4516 u32 32) u93 93) u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u124 (R u92 Z1459 92) 124),Z6470,(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u45 Z2336 45),(R (R Z7410 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3436,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z930,(R Z5098 u78 78),Z930,Z930⟩,⟨Z1884,(R (R Z6805 u64 64) u128 128),Z1884,Z1884⟩,⟨(R u49 Z2588 49),(R (R Z7729 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3680,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1122,(R (R (R Z5711 u32 32) u93 93) u96 96),Z1122,Z1122⟩,⟨Z2069,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2069,Z2069⟩,Z2771⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,⟨(R u87 Z1237 87),Z6178,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u107 Z2239 107),(R Z7307 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z2891 u128 128)⟩,⟨⟨Z613,(R (R Z4572 u32 32) u96 96),Z613,Z613⟩,⟨Z1572,(R Z6588 u30 30),Z1572,Z1572⟩,⟨Z2435,(R (R Z7467 u64 64) u128 128),Z2435,Z2435⟩,(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3258 u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z748 u16 16),Z4732,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1771,Z6682,Z1771,Z1771⟩,⟨(R u49 Z2500 49),(R (R Z7563 u64 64) u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z176,Z3498,Z176,Z176⟩,⟨Z1005,(R (R (R Z5258 u32 32) u93 93) u96 96),Z1005,Z1005⟩,⟨(R u102 Z1981 102),Z6858,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R Z2652 u60 60),(R (R Z7829 u64 64) u128 128),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u87 Z343 87),Z3739,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1146,(R (R Z5775 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2093,(R Z7138 u30 30),Z2093,Z2093⟩,Z2816⟩,⟨⟨Z495,Z4108,Z495,Z495⟩,⟨(R u92 Z1334 92),(R Z6282 u16 16),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u45 Z2300 45),(R Z7341 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u124 Z2976 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3339,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z812,(R (R Z4859 u32 32) u96 96),Z812,Z812⟩,⟨(R u107 Z1828 107),Z6736,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2520 113),(R Z7656 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3551,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 Z1030 92),(R (R Z5373 u32 32) u96 96),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2000,(R Z6918 u16 16),Z2000,Z2000⟩,Z2673⟩,⟨⟨(R Z377 u16 16),Z3794,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1189 87),(R Z5966 u16 16),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2178,(R (R Z7226 u64 64) u128 128),Z2178,Z2178⟩,Z2840⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4232,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1353,(R Z6366 u30 30),Z1353,Z1353⟩,⟨(R u109 Z2321 109),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨⟨Z88,Z3390,Z88,Z88⟩,⟨Z883,(R (R (R Z5002 u32 32) u93 93) u96 96),Z883,Z883⟩,⟨Z1867,(R Z6774 u16 16),Z1867,Z1867⟩,⟨(R u113 Z2552 113),Z7678,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z261,Z3632,Z261,Z261⟩,⟨Z1095,(R (R Z5472 u32 32) u96 96),Z1095,Z1095⟩,⟨Z2047,(R Z6962 u30 30),Z2047,Z2047⟩,(R u113 Z2726 113)⟩,⟨⟨Z393,Z3830,Z393,Z393⟩,⟨Z1220,Z6102,Z1220,Z1220⟩,⟨(R u43 Z2224 43),(R Z7293 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2869⟩,⟨⟨(R u92 Z594 92),(R (R Z4556 u32 32) u96 96),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1479,(R (R Z6490 u64 64) u128 128),Z1479,Z1479⟩,⟨(R u109 Z2358 109),(R (R Z7433 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨Z139,Z3454,Z139,Z139⟩,⟨Z934,(R (R (R Z5150 u32 32) u78 78) u96 96),Z934,Z934⟩,⟨Z1888,Z6822,Z1888,Z1888⟩,⟨(R u113 Z2603 113),(R Z7776 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z307,Z3686,Z307,Z307⟩,⟨Z1127,(R (R (R Z5716 u32 32) u93 93) u96 96),Z1127,Z1127⟩,⟨(R u102 Z2077 102),(R (R Z7030 u64 64) u128 128),(R u102 Z2077 102),(R u102 Z2077 102)⟩,(R u102 Z2776 102)⟩,⟨⟨(R u65 Z440 65),Z3878,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1246,Z6206,Z1246,Z1246⟩,⟨(R u43 Z2244 43),(R Z7315 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u45 Z627 45),(R (R Z4576 u32 32) u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u27 Z1591 27),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7485 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3263,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z752,(R Z4764 u78 78),Z752,Z752⟩,⟨Z1781,(R (R Z6698 u64 64) u128 128),Z1781,Z1781⟩,⟨(R u113 Z2508 113),(R Z7599 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z180,Z3506,Z180,Z180⟩,⟨Z1018,(R (R Z5271 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u102 Z1985 102),(R (R Z6873 u64 64) u128 128),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2660,Z7837,Z2660,Z2660⟩⟩,⟨⟨Z353,Z3759,Z353,Z353⟩,⟨(R u87 Z1177 87),(R (R Z5781 u32 32) u96 96),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2102,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2102,Z2102⟩,(R u87 Z2820 87)⟩,⟨⟨Z505,(R (R Z4148 u78 78) u93 93),Z505,Z505⟩,⟨Z1338,Z6306,Z1338,Z1338⟩,⟨(R u45 Z2308 45),(R Z7348 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u124 Z2984 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3353,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z826 u78 78) u96 96),(R (R Z4864 u32 32) u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1841,(R Z6755 u30 30),Z1841,Z1841⟩,⟨(R u49 Z2524 49),Z7662,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3560,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1034,(R (R Z5378 u32 32) u96 96),Z1034,Z1034⟩,⟨Z2015,(R Z6924 u16 16),Z2015,Z2015⟩,(R u49 Z2687 49)⟩,⟨⟨Z381,Z3810,Z381,Z381⟩,⟨(R u87 Z1193 87),Z6002,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2203,(R Z7239 u30 30),Z2203,Z2203⟩,Z2846⟩,⟨⟨(R u107 Z547 107),(R (R Z4332 u32 32) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u27 Z1373 27),Z6390,(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R u109 Z2325 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3395,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z905,(R (R Z5016 u32 32) u96 96),Z905,Z905⟩,⟨Z1875,(R Z6784 u30 30),Z1875,Z1875⟩,⟨(R u113 Z2556 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3639,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1101,(R (R Z5611 u32 32) u96 96),Z1101,Z1101⟩,⟨Z2055,(R (R Z6981 u64 64) u128 128),Z2055,Z2055⟩,Z2745⟩,⟨⟨Z398,Z3847,Z398,Z398⟩,⟨(R (R Z1225 u23 23) u32 32),Z6126,(R (R Z1225 u23 23) u32 32),(R (R Z1225 u23 23) u32 32)⟩,⟨(R u107 Z2228 107),(R (R Z7298 u16 16) u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2878⟩,⟨⟨Z602,(R (R Z4564 u32 32) u96 96),Z602,Z602⟩,⟨(R Z1490 u30 30),(R (R Z6530 u64 64) u128 128),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7454 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨Z159,Z3460,Z159,Z159⟩,⟨(R u87 Z969 87),(R (R (R Z5155 u32 32) u78 78) u96 96),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u45 Z1905 45),(R Z6830 u30 30),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2613 113),(R Z7783 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3696,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1132,(R (R Z5754 u32 32) u96 96),Z1132,Z1132⟩,⟨Z2081,(R Z7055 u16 16),Z2081,Z2081⟩,Z2782⟩,⟨⟨Z460,Z3882,Z460,Z460⟩,⟨(R u27 Z1267 27),(R (R Z6230 u64 64) u128 128),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u43 Z2251 43),(R (R Z7323 u16 16) u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z2946⟩,⟨⟨(R u109 Z659 109),(R (R Z4586 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6614,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2482 u128 128),(R Z7503 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3232 u64 64),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z694 u16 16) u30 30),Z4666,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1753 u38 38),(R (R Z6650 u64 64) u128 128),(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨(R u49 Z2490 49),(R Z7533 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z164,Z3467,Z164,Z164⟩,⟨Z992,(R Z5172 u78 78),Z992,Z992⟩,⟨(R u109 Z1931 109),(R Z6849 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2628,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z332 87),Z3716,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1138,(R (R Z5760 u32 32) u96 96),Z1138,Z1138⟩,⟨(R u102 Z2086 102),(R Z7073 u30 30),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z2795⟩,⟨⟨Z472,(R (R Z4010 u32 32) u96 96),Z472,Z472⟩,⟨(R (R Z1306 u91 91) u93 93),(R (R Z6258 u16 16) u30 30),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u107 Z2273 107),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2964⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3322,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z772,Z4797,Z772,Z772⟩,⟨(R u43 Z1801 43),Z6713,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2513 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z188,Z3524,Z188,Z188⟩,⟨(R u92 Z1023 92),Z5297,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u102 Z1990 102),(R Z6892 u30 30),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u124 Z2665 124),(R (R Z7847 u64 64) u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z360,Z3764,Z360,Z360⟩,⟨(R u87 Z1182 87),Z5800,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7180 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z510 u78 78),(R Z4168 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1346 92),Z6326,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u109 Z2313 109),(R (R Z7366 u16 16) u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2989⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3375,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4911 u32 32) u78 78) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1858,(R Z6764 u16 16),Z1858,Z1858⟩,⟨(R u49 Z2529 49),Z7667,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3578,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1064 u23 23),(R (R (R Z5454 u32 32) u93 93) u96 96),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2022,(R Z6930 u16 16),Z2022,Z2022⟩,(R u113 Z2712 113)⟩,⟨⟨Z386,Z3818,Z386,Z386⟩,⟨(R u87 Z1198 87),(R (R Z6025 u64 64) u128 128),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u43 Z2212 43),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2856⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (R Z4513 u32 32) u93 93) u96 96),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1453 92),Z6450,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u45 Z2332 45),(R Z7402 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3432,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z921,(R (R (R Z5078 u32 32) u78 78) u96 96),Z921,Z921⟩,⟨Z1881,Z6795,Z1881,Z1881⟩,⟨(R u49 Z2576 49),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3660,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1111,Z5619,Z1111,Z1111⟩,⟨Z2066,(R Z7004 u30 30),Z2066,Z2066⟩,(R u102 Z2763 102)⟩,⟨⟨Z403,Z3866,Z403,Z403⟩,⟨(R u87 Z1231 87),(R (R Z6166 u64 64) u128 128),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u107 Z2234 107),(R Z7303 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z2888 u128 128)⟩,⟨⟨Z609,(R (R Z4569 u32 32) u96 96),Z609,Z609⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),(R Z6578 u30 30),(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7459 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3237,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z724,Z4702,Z724,Z724⟩,⟨(R u102 Z1768 102),(R (R Z6672 u64 64) u128 128),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2495 49),(R (R Z7545 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z172,Z3493,Z172,Z172⟩,⟨Z999,(R (R Z5198 u32 32) u96 96),Z999,Z999⟩,⟨(R u102 Z1976 102),(R Z6853 u30 30),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R Z2649 u60 60),(R (R (R Z7796 u30 30) u64 64) u128 128),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u87 Z336 87),Z3733,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1143,(R (R Z5772 u32 32) u96 96),Z1143,Z1143⟩,⟨(R u102 Z2090 102),Z7112,(R u102 Z2090 102),(R u102 Z2090 102)⟩,(R Z2810 u23 23)⟩,⟨⟨Z483,(R (R Z4083 u32 32) u96 96),Z483,Z483⟩,⟨Z1317,(R Z6272 u16 16),Z1317,Z1317⟩,⟨(R u107 Z2277 107),(R Z7337 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z2972 u60 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3327,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z776,Z4833,Z776,Z776⟩,⟨(R u107 Z1818 107),Z6724,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2517 113),(R Z7653 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z192,Z3546,Z192,Z192⟩,⟨Z1027,(R (R Z5342 u32 32) u96 96),Z1027,Z1027⟩,⟨(R u102 Z1994 102),Z6909,(R u102 Z1994 102),(R u102 Z1994 102)⟩,Z2670⟩,⟨⟨Z369,Z3773,Z369,Z369⟩,⟨(R u87 Z1186 87),Z5895,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2174,(R (R Z7201 u64 64) u128 128),Z2174,Z2174⟩,(R u87 Z2832 87)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4188 u78 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1350,Z6342,Z1350,Z1350⟩,⟨(R u109 Z2317 109),(R Z7375 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z2997⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3384,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4956 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1863,(R (R Z6770 u16 16) u30 30),Z1863,Z1863⟩,⟨(R u113 Z2549 113),Z7674,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z3596,Z247,Z247⟩,⟨(R u87 Z1071 87),(R (R Z5468 u32 32) u96 96),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2043,(R (R Z6945 u64 64) u128 128),Z2043,Z2043⟩,(R u113 Z2719 113)⟩,⟨⟨Z390,Z3826,Z390,Z390⟩,⟨Z1213,Z6082,Z1213,Z1213⟩,⟨(R u43 Z2219 43),(R (R Z7286 u64 64) u128 128),(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R Z2865 u64 64)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4553 u32 32) u96 96),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R u92 (R Z1460 u91 91) 92) u96 96),Z6474,(R (R u92 (R Z1460 u91 91) 92) u96 96),(R (R u92 (R Z1460 u91 91) 92) u96 96)⟩,⟨(R u45 Z2339 45),(R Z7414 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3439,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z931,(R (R (R Z5117 u32 32) u78 78) u96 96),Z931,Z931⟩,⟨Z1885,(R Z6809 u30 30),Z1885,Z1885⟩,⟨(R u49 Z2590 49),(R (R Z7732 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3682,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1124,(R (R (R Z5712 u32 32) u93 93) u96 96),Z1124,Z1124⟩,⟨(R Z2071 u38 38),Z7014,(R Z2071 u38 38),(R Z2071 u38 38)⟩,(R u102 Z2772 102)⟩,⟨⟨(R u1 Z414 1),Z3875,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1239,Z6186,Z1239,Z1239⟩,⟨(R u107 Z2240 107),(R Z7308 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z2892 u128 128)⟩,⟨⟨Z618,(R (R Z4573 u32 32) u96 96),Z618,Z618⟩,⟨(R u27 Z1584 27),(R Z6590 u30 30),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R Z2456 u64 64),Z7474,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3260 u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z749 u16 16),(R (R Z4741 u32 32) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1772,(R (R Z6686 u64 64) u128 128),Z1772,Z1772⟩,⟨(R u49 Z2505 49),(R Z7569 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z177,Z3500,Z177,Z177⟩,⟨Z1008,(R Z5266 u93 93),Z1008,Z1008⟩,⟨(R u102 Z1982 102),Z6861,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R Z2653 u60 60),Z7833,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u87 Z345 87),Z3741,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1147,(R (R Z5777 u32 32) u96 96),Z1147,Z1147⟩,⟨Z2094,(R Z7139 u30 30),Z2094,Z2094⟩,(R u87 Z2817 87)⟩,⟨⟨Z499,Z4120,Z499,Z499⟩,⟨(R u92 Z1335 92),(R Z6286 u16 16),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 Z2301 45),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z2979⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3343,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z821,(R (R Z4861 u32 32) u96 96),Z821,Z821⟩,⟨(R u107 Z1830 107),(R Z6739 u30 30),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2521 113),(R Z7657 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3553,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1031,(R (R Z5375 u32 32) u96 96),Z1031,Z1031⟩,⟨Z2006,(R Z6919 u16 16),Z2006,Z2006⟩,(R u124 Z2674 124)⟩,⟨⟨(R Z378 u16 16),Z3795,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1190 87),Z5970,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2199,(R Z7229 u30 30),Z2199,Z2199⟩,Z2841⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z4274 u32 32) u96 96),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1358,Z6374,Z1358,Z1358⟩,⟨(R u109 Z2322 109),(R Z7384 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u43 (R u27 Z3019 27) 43)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3392,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z894,(R (R Z5012 u32 32) u96 96),Z894,Z894⟩,⟨Z1869,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1869,Z1869⟩,⟨(R u113 Z2553 113),Z7679,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z268,Z3633,Z268,Z268⟩,⟨Z1096,(R (R (R Z5598 u32 32) u93 93) u96 96),Z1096,Z1096⟩,⟨Z2048,(R (R Z6970 u64 64) u128 128),Z2048,Z2048⟩,Z2731⟩,⟨⟨Z395,Z3831,Z395,Z395⟩,⟨(R (R Z1222 u23 23) u32 32),(R Z6106 u16 16),(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,⟨(R u43 Z2225 43),(R Z7294 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2870⟩,⟨⟨Z596,(R (R Z4561 u32 32) u96 96),Z596,Z596⟩,⟨Z1483,(R (R Z6492 u64 64) u128 128),Z1483,Z1483⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z7435 u30 30),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨Z141,Z3455,Z141,Z141⟩,⟨Z936,(R (R (R Z5151 u32 32) u78 78) u96 96),Z936,Z936⟩,⟨Z1889,Z6823,Z1889,Z1889⟩,⟨(R u113 Z2604 113),(R Z7777 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z309,Z3688,Z309,Z309⟩,⟨Z1128,(R Z5736 u93 93),Z1128,Z1128⟩,⟨(R u102 Z2078 102),(R (R Z7033 u64 64) u128 128),(R u102 Z2078 102),(R u102 Z2078 102)⟩,(R u102 Z2777 102)⟩,⟨⟨(R u65 Z446 65),Z3879,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1253 u96 96),Z6214,(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨(R u43 Z2246 43),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u45 Z628 45),(R (R Z4582 u32 32) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u87 Z1618 87),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7487 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3317,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z753,(R (R Z4774 u32 32) u96 96),Z753,Z753⟩,⟨Z1784,Z6702,Z1784,Z1784⟩,⟨(R u113 Z2509 113),(R Z7600 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z184,Z3517,Z184,Z184⟩,⟨Z1019,(R (R Z5272 u32 32) u96 96),Z1019,Z1019⟩,⟨(R u102 Z1986 102),(R (R Z6880 u64 64) u128 128),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2661,(R (R Z7839 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨Z354,Z3760,Z354,Z354⟩,⟨(R u87 Z1178 87),(R (R Z5782 u32 32) u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7173 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2821⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4150 u32 32) u78 78) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1339,(R Z6314 u30 30),Z1339,Z1339⟩,⟨(R u45 Z2309 45),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u124 Z2985 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3357,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R (R Z4866 u32 32) u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1849,Z6756,Z1849,Z1849⟩,⟨(R u49 Z2525 49),Z7663,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3561,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1035 92),(R (R Z5380 u32 32) u96 96),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2017,(R Z6925 u16 16),Z2017,Z2017⟩,(R u49 Z2688 49)⟩,⟨⟨Z382,Z3811,Z382,Z382⟩,⟨(R u87 Z1194 87),Z6010,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2204,Z7240,Z2204,Z2204⟩,Z2847⟩,⟨⟨(R u107 Z551 107),(R (R Z4429 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1375 27),Z6394,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u109 Z2326 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3399,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z906,(R (R Z5017 u32 32) u96 96),Z906,Z906⟩,⟨Z1876,Z6786,Z1876,Z1876⟩,⟨(R u113 Z2557 113),(R (R Z7686 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3641,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1102,(R (R Z5612 u32 32) u96 96),Z1102,Z1102⟩,⟨Z2056,Z6984,Z2056,Z2056⟩,Z2749⟩,⟨⟨Z399,Z3848,Z399,Z399⟩,⟨(R (R Z1226 u23 23) u32 32),(R Z6134 u30 30),(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,⟨(R u107 Z2229 107),(R Z7299 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2879⟩,⟨⟨(R u92 Z603 92),(R (R Z4565 u32 32) u96 96),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R Z1491 u30 30),(R Z6569 u30 30),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7455 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨Z160,Z3462,Z160,Z160⟩,⟨(R u87 Z981 87),(R (R (R Z5156 u32 32) u78 78) u96 96),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1913 u38 38),Z6831,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R u113 Z2614 113),(R Z7784 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3708,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1133,(R (R Z5755 u32 32) u96 96),Z1133,Z1133⟩,⟨Z2082,(R Z7056 u16 16),Z2082,Z2082⟩,Z2787⟩,⟨⟨Z466,Z3883,Z466,Z466⟩,⟨Z1279,(R Z6234 u16 16),Z1279,Z1279⟩,⟨(R u107 Z2269 107),(R Z7325 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2952⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4588 u32 32) u96 96),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6618,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2483,Z7507,Z2483,Z2483⟩,(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3234 u64 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z695 u16 16) u30 30),Z4676,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1754 u38 38),Z6654,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2491 49),(R Z7534 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z165,Z3488,Z165,Z165⟩,⟨Z993,(R Z5173 u78 78),Z993,Z993⟩,⟨(R u102 Z1970 102),(R Z6850 u30 30),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2634,(R Z7791 u30 30),Z2634,Z2634⟩⟩,⟨⟨Z333,Z3719,Z333,Z333⟩,⟨Z1139,(R (R Z5768 u32 32) u96 96),Z1139,Z1139⟩,⟨(R u102 Z2087 102),(R Z7086 u30 30),(R u102 Z2087 102),(R u102 Z2087 102)⟩,Z2801⟩,⟨⟨Z475,(R (R Z4012 u32 32) u96 96),Z475,Z475⟩,⟨Z1307,(R (R Z6260 u16 16) u30 30),Z1307,Z1307⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z7334 u16 16) u30 30),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z2965⟩⟩,⟨⟨⟨Z35,Z3324,Z35,Z35⟩,⟨Z773,(R (R Z4803 u32 32) u96 96),Z773,Z773⟩,⟨(R u43 Z1802 43),(R Z6715 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2514 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z189,Z3525,Z189,Z189⟩,⟨(R u92 Z1024 92),Z5302,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u102 Z1991 102),Z6895,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2667,(R (R Z7850 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨Z363,Z3765,Z363,Z363⟩,⟨(R u87 Z1183 87),Z5848,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2155,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2155,Z2155⟩,(R u87 Z2829 87)⟩,⟨⟨(R Z511 u78 78),(R Z4172 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1347 92),Z6330,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 Z2314 109),(R (R Z7368 u16 16) u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2990⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3378,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4912 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1859,(R Z6765 u16 16),Z1859,Z1859⟩,⟨(R u49 Z2530 49),Z7668,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3589,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1065 u23 23),(R (R Z5464 u32 32) u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2029,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2029,Z2029⟩,(R u113 Z2713 113)⟩,⟨⟨Z387,Z3821,Z387,Z387⟩,⟨(R u87 Z1199 87),(R Z6038 u16 16),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2213 43),Z7270,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2859⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4514 u32 32) u93 93) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u124 (R u92 Z1454 92) 124),(R Z6458 u30 30),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u45 Z2333 45),Z7405,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3433,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z927,(R (R (R Z5092 u32 32) u78 78) u96 96),Z927,Z927⟩,⟨Z1882,(R Z6797 u30 30),Z1882,Z1882⟩,⟨(R u49 Z2579 49),Z7710,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z285,Z3665,Z285,Z285⟩,⟨Z1114,(R (R (R Z5708 u32 32) u93 93) u96 96),Z1114,Z1114⟩,⟨Z2067,(R Z7005 u30 30),Z2067,Z2067⟩,(R u102 Z2768 102)⟩,⟨⟨Z404,Z3868,Z404,Z404⟩,⟨(R u87 Z1233 87),(R Z6170 u16 16),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u107 Z2235 107),(R Z7304 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2889⟩,⟨⟨(R u92 Z610 92),(R (R Z4570 u32 32) u96 96),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),(R Z6582 u30 30),(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3248,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z746 u16 16),Z4704,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u102 Z1769 102),Z6674,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2496 49),Z7552,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z173,Z3495,Z173,Z173⟩,⟨Z1001,(R (R Z5212 u32 32) u96 96),Z1001,Z1001⟩,⟨(R u102 Z1979 102),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R Z2650 u60 60),(R (R Z7811 u64 64) u128 128),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u87 Z340 87),Z3735,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1144,(R (R Z5773 u32 32) u96 96),Z1144,Z1144⟩,⟨(R u102 Z2091 102),(R (R Z7117 u64 64) u128 128),(R u102 Z2091 102),(R u102 Z2091 102)⟩,(R Z2813 u23 23)⟩,⟨⟨Z488,(R (R Z4084 u32 32) u96 96),Z488,Z488⟩,⟨Z1327,(R Z6274 u16 16),Z1327,Z1327⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7338 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u124 Z2973 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3328,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z808,(R (R (R Z4849 u32 32) u93 93) u96 96),Z808,Z808⟩,⟨(R u107 Z1819 107),(R (R Z6730 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2518 113),(R Z7654 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z193,Z3547,Z193,Z193⟩,⟨Z1028,Z5346,Z1028,Z1028⟩,⟨(R u102 Z1995 102),(R (R Z6916 u64 64) u128 128),(R u102 Z1995 102),(R u102 Z1995 102)⟩,(R u124 Z2671 124)⟩,⟨⟨Z372,Z3774,Z372,Z372⟩,⟨(R u87 Z1187 87),Z5958,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2175,(R Z7206 u30 30),Z2175,Z2175⟩,(R u87 Z2833 87)⟩,⟨⟨(R u43 Z525 43),(R (R Z4214 u32 32) u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1351,(R (R Z6346 u64 64) u128 128),Z1351,Z1351⟩,⟨(R u109 Z2319 109),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3385,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4957,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1864,(R Z6771 u16 16),Z1864,Z1864⟩,⟨(R u113 Z2550 113),Z7675,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z249,Z3613,Z249,Z249⟩,⟨(R u87 Z1072 87),(R (R Z5469 u32 32) u96 96),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2044,(R Z6950 u30 30),Z2044,Z2044⟩,(R u113 Z2720 113)⟩,⟨⟨Z391,Z3827,Z391,Z391⟩,⟨Z1214,Z6094,Z1214,Z1214⟩,⟨(R u43 Z2222 43),(R (R Z7289 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2866 u64 64)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4554 u32 32) u96 96),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1477,Z6478,Z1477,Z1477⟩,⟨(R u109 Z2356 109),(R Z7425 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3451,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z932,(R (R (R (R Z5138 u32 32) u78 78) u93 93) u96 96),Z932,Z932⟩,⟨Z1886,(R Z6820 u30 30),Z1886,Z1886⟩,⟨(R u49 Z2591 49),(R Z7770 u30 30),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3683,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1125,(R (R (R Z5713 u32 32) u93 93) u96 96),Z1125,Z1125⟩,⟨(R Z2072 u38 38),(R (R Z7021 u64 64) u128 128),(R Z2072 u38 38),(R Z2072 u38 38)⟩,(R u102 Z2774 102)⟩,⟨⟨(R u65 Z434 65),Z3876,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1240,(R Z6198 u30 30),Z1240,Z1240⟩,⟨(R u107 Z2241 107),(R Z7309 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2893⟩,⟨⟨(R u45 Z622 45),(R (R Z4574 u32 32) u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u27 Z1585 27),(R Z6594 u30 30),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R Z2457 u16 16),(R (R Z7478 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3261 u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z750,(R Z4752 u78 78),Z750,Z750⟩,⟨(R u102 Z1774 102),Z6690,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2506 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z178,Z3501,Z178,Z178⟩,⟨Z1016,(R (R Z5268 u32 32) u96 96),Z1016,Z1016⟩,⟨(R u102 Z1983 102),(R (R Z6862 u64 64) u128 128),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R Z2654 u60 60),Z7834,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u87 Z346 87),Z3756,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1175 87),(R (R Z5778 u32 32) u96 96),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2095,(R Z7140 u30 30),Z2095,Z2095⟩,Z2818⟩,⟨⟨Z500,(R Z4124 u78 78),Z500,Z500⟩,⟨(R u92 Z1336 92),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u45 Z2306 45),(R (R Z7344 u16 16) u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2982⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3351,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z4862 u32 32) u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1833,(R (R Z6747 u64 64) u128 128),Z1833,Z1833⟩,⟨Z2522,(R Z7658 u30 30),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z206 1),Z3557,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u92 Z1032 92),(R (R Z5376 u32 32) u96 96),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z2008,(R Z6920 u16 16),Z2008,Z2008⟩,Z2677⟩,⟨⟨(R Z379 u16 16),Z3799,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1191 87),Z5974,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2201,Z7230,Z2201,Z2201⟩,Z2843⟩,⟨⟨(R u107 Z542 107),(R (R Z4276 u32 32) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1371 27),Z6382,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2323 109),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3393,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z896,(R (R Z5014 u32 32) u96 96),Z896,Z896⟩,⟨Z1873,Z6779,Z1873,Z1873⟩,⟨(R u113 Z2554 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3635,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1098,(R (R Z5608 u32 32) u96 96),Z1098,Z1098⟩,⟨Z2049,(R Z6973 u30 30),Z2049,Z2049⟩,Z2734⟩,⟨⟨Z396,Z3842,Z396,Z396⟩,⟨(R (R Z1223 u23 23) u32 32),Z6110,(R (R Z1223 u23 23) u32 32),(R (R Z1223 u23 23) u32 32)⟩,⟨(R u107 Z2226 107),(R Z7295 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2872⟩,⟨⟨(R u92 Z597 92),(R (R Z4562 u32 32) u96 96),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1484,(R Z6498 u30 30),Z1484,Z1484⟩,⟨(R u109 Z2361 109),Z7436,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨Z148,Z3456,Z148,Z148⟩,⟨(R Z959 u23 23),(R (R (R Z5152 u32 32) u78 78) u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1890,Z6824,Z1890,Z1890⟩,⟨(R u113 Z2605 113),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3691,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1130,(R Z5746 u93 93),Z1130,Z1130⟩,⟨(R u102 Z2079 102),(R (R Z7036 u64 64) u128 128),(R u102 Z2079 102),(R u102 Z2079 102)⟩,(R u102 Z2779 102)⟩,⟨⟨Z455,Z3880,Z455,Z455⟩,⟨(R u27 Z1255 27),Z6222,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u43 Z2247 43),(R Z7320 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u45 Z634 45),(R (R Z4584 u32 32) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1621 u91 91) u93 93) u96 96),(R (R (R Z6600 u30 30) u64 64) u128 128),(R (R (R Z1621 u91 91) u93 93) u96 96),(R (R (R Z1621 u91 91) u93 93) u96 96)⟩,⟨Z2476,(R (R Z7488 u64 64) u128 128),Z2476,Z2476⟩,(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3318,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z755,Z4782,Z755,Z755⟩,⟨(R u43 Z1789 43),(R (R Z6706 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2510 113),(R Z7601 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z185,Z3519,Z185,Z185⟩,⟨(R u92 Z1020 92),(R (R Z5273 u32 32) u96 96),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u102 Z1987 102),(R (R Z6882 u64 64) u128 128),(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u124 Z2662 124),(R (R Z7841 u64 64) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z356,Z3761,Z356,Z356⟩,⟨(R u87 Z1179 87),(R (R Z5784 u32 32) u96 96),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7175 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u87 Z2822 87)⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4152 u32 32) u78 78) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1341,(R Z6316 u30 30),Z1341,Z1341⟩,⟨(R u45 Z2310 45),(R (R Z7363 u16 16) u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u124 Z2986 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3359,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z828 u96 96),(R (R Z4867 u32 32) u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1850,Z6758,Z1850,Z1850⟩,⟨(R u49 Z2526 49),Z7664,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3566,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1038,(R (R Z5381 u32 32) u96 96),Z1038,Z1038⟩,⟨Z2018,(R Z6926 u16 16),Z2018,Z2018⟩,(R u49 Z2694 49)⟩,⟨⟨Z383,Z3813,Z383,Z383⟩,⟨(R u87 Z1195 87),Z6014,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2205,(R (R Z7247 u64 64) u128 128),Z2205,Z2205⟩,Z2850⟩,⟨⟨(R u107 Z556 107),(R (R Z4430 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1377 27),(R (R Z6398 u64 64) u128 128),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u109 Z2327 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨Z113,Z3415,Z113,Z113⟩,⟨Z907,(R (R Z5019 u32 32) u96 96),Z907,Z907⟩,⟨Z1877,Z6788,Z1877,Z1877⟩,⟨(R u113 Z2558 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3652,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1105,(R (R Z5613 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2057,(R (R Z6991 u64 64) u128 128),Z2057,Z2057⟩,(R Z2757 u38 38)⟩,⟨⟨Z400,Z3849,Z400,Z400⟩,⟨(R Z1227 u32 32),Z6138,(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R u107 Z2230 107),(R Z7300 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2882⟩,⟨⟨(R u92 Z605 92),(R (R Z4566 u32 32) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1492,(R Z6570 u30 30),Z1492,Z1492⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7456 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3153 u93 93)⟩⟩,⟨⟨⟨Z161,Z3463,Z161,Z161⟩,⟨(R Z986 u91 91),(R Z5158 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6834,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u113 Z2616 113),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z328,Z3710,Z328,Z328⟩,⟨Z1134,(R (R Z5756 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2083,(R (R Z7059 u16 16) u30 30),Z2083,Z2083⟩,Z2789⟩,⟨⟨Z469,Z3884,Z469,Z469⟩,⟨(R (R Z1301 u91 91) u93 93),(R Z6236 u16 16),(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u107 Z2270 107),(R Z7327 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2953⟩,⟨⟨Z689,Z4608,Z689,Z689⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6622,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2484 u128 128),(R (R Z7511 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3209⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35619 ok35619)
