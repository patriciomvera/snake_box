import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s41816 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 1098992669026058320) (lf 57349)) (node (lf 127554691580040) (lf 1135023667417153620) (lf 127554691580040) (lf 127554691580040)) (node (lf 114912455598217) (lf 7084387492795500675124) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 950367284655325222) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490266249) (lf 3391821) (lf 936853181466918968) (lf 13490266249)) (node (lf 925741) (lf 1144016568389681180) (lf 925741) (lf 925741)) (node (lf 114912858267791) (lf 7822347334334842257472) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091565) (lf 134154580099188) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46731190509587) (lf 3506559) (lf 46731190509587) (lf 46731190509587)) (node (lf 1531963) (lf 7822257243650597011486) (lf 1531963) (lf 1531963)) (node (lf 729159) (lf 950352988990685192) (lf 729159) (lf 729159)) (node (lf 68727329415221) (lf 8560226073697495678984) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1351717) (lf 878307492533633076) (lf 1351717) (lf 1351717)) (node (lf 1564831) (lf 8265006128515753967656) (lf 1564831) (lf 1564831)) (node (lf 2089183) (lf 116008409301012) (lf 2089183) (lf 2089183)) (node (lf 139104127525053) (lf 87970862792724) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1597575) (lf 3162411) (lf 7674647265562168016932) (lf 1597575)) (node (lf 8633913990596238000266) (lf 900806791724777500) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772278987) (lf 7600977391653600460852) (lf 15772278987) (lf 15772278987)) (node (lf 15638257865) (lf 950367284923760682) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476885643) (lf 3318163) (lf 1071984267280367720) (lf 11476885643)) (node (lf 133603213615283) (lf 954875276826345500) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436465225) (lf 8855355999663247949896) (lf 5436465225) (lf 5436465225)) (node (lf 13503584177088541573222) (lf 1062965524495695952) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10738630792) (lf 116561319460892) (lf 10738630792) (lf 10738630792)) (node (lf 105015911276715) (lf 9371846796239801221150) (lf 105015911276715) (lf 105015911276715)) (node (lf 761931) (lf 1004380791624548364) (lf 761931) (lf 761931)) (node (lf 16980549813) (lf 103364831576076) (lf 16980549813) (lf 16980549813))) (node (node (lf 6641602578041397330052) (lf 1080966172666970147) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630403) (lf 9371900844932887904296) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 122606956314666) (lf 942183) (lf 942183)) (node (lf 2089201) (lf 1098959680723943444) (lf 2089201) (lf 2089201)))) (node (node (node (lf 9463472261) (lf 3506485) (lf 8560226089090658467876) (lf 9463472261)) (node (lf 130304812884139) (lf 1080956277062172700) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827939109294114897932) (lf 9298023806540972556346) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742795) (lf 950373882530496562) (lf 7315742795) (lf 7315742795))) (node (node (lf 112161729912970) (lf 3342697) (lf 112161729912970) (lf 112161729912970)) (node (lf 64325255864341) (lf 1144046255204073500) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178595533) (lf 9298167931624653324364) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372026984762366017742) (lf 846753704886501384) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1279038238836817932) (lf 878307491057238046) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 103916399665325) (lf 9372080983420424912926) (lf 103916399665325) (lf 103916399665325)) (node (lf 1728715) (lf 1071979316256817164) (lf 1728715) (lf 1728715)) (node (lf 8523833403) (lf 8707628891700623392780) (lf 8523833403) (lf 8523833403))) (node (node (lf 1892519) (lf 1080969474624847936) (lf 1892519) (lf 1892519)) (node (lf 8412634141899923931268) (lf 7084387488397454164012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1597603) (lf 134155385176180) (lf 1597603) (lf 1597603)) (node (lf 1144052859925168320) (lf 91270202982438) (lf 1144052859925168320) (lf 1144052859925168320)))) (node (node (node (lf 9597689991) (lf 3522881) (lf 1062952877561839658) (lf 9597689991)) (node (lf 16040583339) (lf 900818886352863260) (lf 16040583339) (lf 16040583339)) (node (lf 130306960629901) (lf 9298239979323086733370) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930637) (lf 130856044576824) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5435940877) (lf 3252619) (lf 5435940877) (lf 5435940877)) (node (lf 1098981675319574692) (lf 7822194193255813709854) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728659) (lf 9372026969911710318676) (lf 1728659) (lf 1728659)) (node (lf 16175194345) (lf 846767998537875464) (lf 16175194345) (lf 16175194345))) (node (node (lf 999887088878043278) (lf 1080971124227833896) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 69823216705567) (lf 8264952085320225423400) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241755165) (lf 950367283044712462) (lf 6241755165) (lf 6241755165)) (node (lf 1711436585663037532) (lf 765699907113009166) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 7046766629) (lf 1135019269370642508) (lf 7046766629) (lf 7046766629)) (node (lf 44535120437257) (lf 8855355984270085161004) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 1004417077119418404) (lf 15638241445) (lf 15638241445)) (node (lf 3244301) (lf 12617777208) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155655) (lf 3178789) (lf 6567788577942053109796) (lf 155655)) (node (lf 10994520700901422022666) (lf 1135030264486920288) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 936859236700815496) (lf 8855274923874838855732) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071984270166769830) (lf 1062965521677123622) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 2885787659) (lf 3408207) (lf 1099008059235991608) (lf 2885787659)) (node (lf 925761) (lf 954868679756480540) (lf 925761) (lf 925761)) (node (lf 8781650092566125297862) (lf 9371873836529263165504) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127393965) (lf 950373883335802942) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10182836931262867980292) (lf 86865915133980) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11585104751532957909034) (lf 9371783745845017919518) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 974931) (lf 122604673761288) (lf 974931) (lf 974931)) (node (lf 68727329169461) (lf 720654015100207116) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88255274414894044227608610) (lf 1008913530995081268) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581121) (lf 7527172394363048755240) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 950363984912433172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902398014) (lf 738671706507608084) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597587) (lf 3309867) (lf 103365099323428) (lf 1597587)) (node (lf 7315234859) (lf 1080950779503951900) (lf 7315234859) (lf 7315234859)) (node (lf 1679437) (lf 8855446060660679245876) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 1044951123436044330) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1946263563) (lf 3473761) (lf 8781695128555888640080) (lf 1946263563)) (node (lf 16308920467) (lf 1144026463994478620) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395977) (lf 9371900862525073948744) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058063) (lf 1062977069569114216) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10738630792) (lf 131954482479132) (lf 10738630792) (lf 10738630792)) (node (lf 138001528610987) (lf 9298077834343338311710) (lf 138001528610987) (lf 138001528610987)) (node (lf 614427) (lf 1004392886252634124) (lf 614427) (lf 614427)) (node (lf 139104664461525) (lf 1062937482385784844) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8412526040113556504708) (lf 1144021520219095098) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 9298239969427482083368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 14161510560) (lf 1925349) (lf 1925349)) (node (lf 17114734785) (lf 1062952876085444628) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 10000375941) (lf 3277113) (lf 1044926379994841126) (lf 10000375941)) (node (lf 130303739076749) (lf 837764092583575580) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 7822338323837052616762) (lf 130305886871749) (lf 130305886871749)) (node (lf 7181262891) (lf 1098994319501459506) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301723143) (lf 3309933) (lf 5301723143) (lf 5301723143)) (node (lf 11363716796102272647188) (lf 6862945487022662680606) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 132505178579145) (lf 9372081008709192351820) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211053) (lf 7674485120582419595272) (lf 7584211053) (lf 7584211053))) (node (node (lf 10478164980977407000588) (lf 954870333990141982) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 139101174472885) (lf 7379472340983537303592) (lf 139101174472885) (lf 139101174472885)) (node (lf 1663131) (lf 122606285078542) (lf 1663131) (lf 1663131)) (node (lf 16980598971) (lf 103363488710668) (lf 16980598971) (lf 16980598971))) (node (node (lf 2751782949) (lf 1135014321366990912) (lf 2751782949) (lf 2751782949)) (node (lf 5302198343) (lf 9371783753541599313964) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 1004396186398179364) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 93469226237994) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 1062947375842525234) (lf 13355835527)) (node (lf 16040386703) (lf 1008905279020367900) (lf 16040386703) (lf 16040386703)) (node (lf 8707854109071898132620) (lf 7600959383852160712768) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824881924623630630956) (lf 116011228954686) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 106505) (lf 3375485) (lf 106505) (lf 106505)) (node (lf 12819259559) (lf 9371720695450234617886) (lf 12819259559) (lf 12819259559)) (node (lf 102762089264516544363790356) (lf 9372081019704308629600) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 7674611221371986198536) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12953329823) (lf 878307491996762156) (lf 12953329823) (lf 12953329823)) (node (lf 106115691405471) (lf 7084387486198430908456) (lf 106115691405471) (lf 106115691405471)) (node (lf 16980386013) (lf 1044957718626762766) (lf 16980386013) (lf 16980386013)) (node (lf 139105067245805) (lf 846766899428884494) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3825541129) (lf 1080977173353726030) (lf 3825541129) (lf 3825541129)) (node (lf 99135164195684672269221896) (lf 8265069181109560524844) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547845) (lf 1062972118612672548) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 134151156957240) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 6567806592340562624548) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 1144046257687216240) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 7527136372163099492404) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040680) (lf 1099000915765919782) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5033517067) (lf 3391829) (lf 936856487249707076) (lf 5033517067)) (node (lf 11289668610479358230546) (lf 1144019866924613660) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 8781650092016033906830) (lf 9371900858127027437632) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368015970476) (lf 1062972120357503038) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14295408787) (lf 102258473984028) (lf 14295408787) (lf 14295408787)) (node (lf 105016045559987) (lf 7822284265248361283614) (lf 105016045559987) (lf 105016045559987)) (node (lf 581655) (lf 950367282642059272) (lf 581655) (lf 581655)) (node (lf 13724936101521842143284) (lf 8781289767206029213708) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 99517413531813) (lf 1144021519816441908) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575613) (lf 9371864816135868874792) (lf 12953575613) (lf 12953575613)) (node (lf 15101304993) (lf 1062965520469164052) (lf 15101304993) (lf 15101304993)) (node (lf 17114816751) (lf 765693304271880212) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 1098968476816965668) (lf 2483101701)) (node (lf 3020201997) (lf 810740295393411100) (lf 3020201997) (lf 3020201997)) (node (lf 59928820162629) (lf 9372026952319524274228) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108474212521) (lf 1071972721200316458) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5167751181) (lf 3162467) (lf 5167751181) (lf 5167751181)) (node (lf 31339638579237) (lf 1008922871206674460) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223437) (lf 8265069198701746569292) (lf 6510223437) (lf 6510223437)) (node (lf 16175194319) (lf 1099005867393450088) (lf 16175194319) (lf 16175194319))) (node (node (lf 3959676955) (lf 756691601501478942) (lf 3959676955) (lf 3959676955)) (node (lf 9224227824150620029098) (lf 8855392005370522796062) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810643) (lf 1004400582834143244) (lf 1810643) (lf 1810643)) (node (lf 8523800691) (lf 738667308461096972) (lf 8523800691) (lf 8523800691))) (node (node (lf 10847144904496058220550) (lf 918839882200670272) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125907840344261) (lf 7084360466799689891884) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 116012436684880) (lf 1925351) (lf 1925351)) (node (lf 2072769) (lf 801730904363253796) (lf 2072769) (lf 2072769)))) (node (node (node (lf 13221666949) (lf 3440955) (lf 801734195918815274) (lf 13221666949)) (node (lf 1062944631225090188) (lf 927836086473162780) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323589) (lf 9298086856935755857978) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 116011227922488) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892706443) (lf 3342703) (lf 13892706443) (lf 13892706443)) (node (lf 99517816152213) (lf 8264898036627138740254) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080978823360118984) (lf 8855446074954330406990) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129722695761) (lf 103364831543304) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10551960982613777399830) (lf 1135014319085289502) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1135012671898730676) (lf 8264916056523206393896) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 6510321749) (lf 1004393985898496014) (lf 6510321749) (lf 6510321749)) (node (lf 16846315707) (lf 936852085981970444) (lf 16846315707) (lf 16846315707))) (node (node (lf 3825541159) (lf 1144021520621748288) (lf 3825541159) (lf 3825541159)) (node (lf 15503794375) (lf 7822284272944942678060) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 122606552809508) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 1044928582776586282) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899282953) (lf 3408201) (lf 1098981675117740082) (lf 4899282953)) (node (lf 130853293572238) (lf 864793387331960860) (lf 130853293572238) (lf 130853293572238)) (node (lf 61028331806735) (lf 9298059838636526469184) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057873101) (lf 116012436914256) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1225023080049508360) (lf 3473789) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1556646) (lf 8264952079822667284510) (lf 1556646) (lf 1556646)) (node (lf 134705007206549) (lf 950340894362599432) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852679219) (lf 936823494652919816) (lf 7852679219) (lf 7852679219))) (node (node (lf 303139) (lf 954857684640227372) (lf 303139) (lf 303139)) (node (lf 12953575583) (lf 8264979106917989695528) (lf 12953575583) (lf 12953575583)) (node (lf 1135030266232471756) (lf 1071979316391034894) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 16980549853) (lf 1062952875682791438) (lf 16980549853) (lf 16980549853))) (node (node (lf 92919941079177) (lf 1008922875703066708) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485861384) (lf 9298113870836938735660) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892455) (lf 1099000915631702052) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 127555966599272) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 9002776810074652622884) (lf 1335429)) (node (lf 129205167038635) (lf 774706000279355420) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291179273090748661770) (lf 8855301945472603127860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282160193960214593576) (lf 116011094589482) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 13624254603) (lf 3359067) (lf 1062963873886077008) (lf 13624254603)) (node (lf 12550840499) (lf 1080973869248479260) (lf 12550840499) (lf 12550840499)) (node (lf 62127843434573) (lf 9298239982621621616704) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856897103) (lf 1062972120760156228) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 954862087049461892) (lf 105564055535644) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916399648923) (lf 9371810767442782191646) (lf 103916399648923) (lf 103916399648923)) (node (lf 14899888326) (lf 1062965519663857672) (lf 14899888326) (lf 14899888326)) (node (lf 139104664576213) (lf 738678309214519308) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 125906229469349) (lf 927848738104918074) (lf 125906229469349) (lf 125906229469349)) (node (lf 1597507) (lf 9371873823335123632168) (lf 1597507) (lf 1597507)) (node (lf 876645) (lf 116009483894820) (lf 876645) (lf 876645)) (node (lf 2089213) (lf 846774596413046804) (lf 2089213) (lf 2089213)))) (node (node (node (lf 4630618117) (lf 3227955) (lf 1044938478649671716) (lf 4630618117)) (node (lf 103915460059301) (lf 918826688060915740) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947140) (lf 7600923351756606799930) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638012073) (lf 122607492333618) (lf 15638012073) (lf 15638012073))) (node (node (lf 112711552835717) (lf 3211625) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987412517) (lf 1080987063388209180) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965257) (lf 8855392030659290234956) (lf 7583965257) (lf 7583965257)) (node (lf 140203773452495) (lf 1099009165123027054) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12550660251) (lf 878300893987373086) (lf 12550660251) (lf 12550660251)) (node (lf 9224227823600260169882) (lf 9298167906335885885470) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827027) (lf 950363984375562252) (lf 1827027) (lf 1827027)) (node (lf 2056315) (lf 846767998806310924) (lf 2056315) (lf 2056315))) (node (node (lf 15503532199) (lf 954868685058244672) (lf 15503532199) (lf 15503532199)) (node (lf 125908377247941) (lf 8264952087519248678956) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 129757338665068) (lf 1990891) (lf 1990891)) (node (lf 1974497) (lf 936838893184614436) (lf 1974497) (lf 1974497)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 1098971775351849002) (lf 1006706695)) (node (lf 12819194023) (lf 1135001672419213340) (lf 12819194023) (lf 12819194023)) (node (lf 130306155323533) (lf 9371900854828492554298) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846250155) (lf 127557509644344) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892837519) (lf 3195253) (lf 13892837519) (lf 13892837519)) (node (lf 134702859460773) (lf 6641602572536254922782) (lf 134702859460773) (lf 134702859460773)) (node (lf 696403) (lf 8855446078252865290324) (lf 696403) (lf 696403)) (node (lf 13577312605488510992464) (lf 6567779555349635563528) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 88521357615247) (lf 878304193193394216) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564735) (lf 6862999535715749363752) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 122605076414478) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050675347548) (lf 1098981672567603212) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57728185999399) (lf 927853686511222860) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503777927) (lf 9371810775139363586092) (lf 15503777927) (lf 15503777927)) (node (lf 6778560549) (lf 1004407181514620964) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 97867272749106) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110512261111943) (lf 3244363) (lf 127555966140472) (lf 110512261111943)) (node (lf 368681) (lf 954865381221548060) (lf 368681) (lf 368681)) (node (lf 100949364644900102929465358) (lf 8265060184905422045248) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091621) (lf 129756533588076) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 171528109367348) (lf 7084387480700872769566) (lf 171528109367348) (lf 171528109367348)) (node (lf 1098999269653364884) (lf 950349690455752712) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846315699) (lf 1044938476770623496) (lf 16846315699) (lf 16846315699))) (node (node (lf 1351843) (lf 1135001675037114412) (lf 1351843) (lf 1351843)) (node (lf 17114325179) (lf 7379562412976084877352) (lf 17114325179) (lf 17114325179)) (node (lf 1040479) (lf 950350790772703252) (lf 1040479) (lf 1040479)) (node (lf 16980353213) (lf 8781587005880947834894) (lf 16980353213) (lf 16980353213))) (node (node (lf 92919873962120) (lf 1080980469741125716) (lf 92919873962120) (lf 92919873962120)) (node (lf 128107132035271) (lf 9371954890327439704108) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 122606687027238) (lf 7449927751) (lf 7449927751)) (node (lf 3473693) (lf 1098982773421408318) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90117) (lf 3473695) (lf 1062977066146562152) (lf 90117)) (node (lf 127554691563656) (lf 1144030866671910996) (lf 127554691563656) (lf 127554691563656)) (node (lf 128106595131529) (lf 7379535397975390371892) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 950373881725190182) (lf 16040911047) (lf 16040911047))) (node (node (lf 900812293645844612) (lf 3457357) (lf 1044949469739221048) (lf 900812293645844612)) (node (lf 532521) (lf 900825483422728220) (lf 532521) (lf 532521)) (node (lf 131405666967695) (lf 8265069192104676802624) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057627309) (lf 134155385405556) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 29139004465157) (lf 3539327) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638576115755) (lf 8264979101420431556638) (lf 34638576115755) (lf 34638576115755)) (node (lf 974937) (lf 1004396184519131144) (lf 974937) (lf 974937)) (node (lf 64329148440629) (lf 8707800026287440527368) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 29140078370853) (lf 927848737702264884) (lf 29140078370853) (lf 29140078370853)) (node (lf 2089151) (lf 8855301938875533361192) (lf 2089151) (lf 2089151)) (node (lf 1826975) (lf 122605479067668) (lf 1826975) (lf 1826975)) (node (lf 9335178535360133824700) (lf 103364831641620) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1204363) (lf 3195179) (lf 8707664933691781955620) (lf 1204363)) (node (lf 1417261) (lf 918821190502694940) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 8855355988668131672116) (lf 13893197963) (lf 13893197963)) (node (lf 15638257833) (lf 1004410480452206634) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624500363) (lf 3375457) (lf 1071986466303623276) (lf 13624500363)) (node (lf 133602810945683) (lf 1008918473160097820) (lf 133602810945683) (lf 133602810945683)) (node (lf 62128917192783) (lf 7822347338732888768584) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503521126143666995278) (lf 1062972121565462608) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1310868) (lf 123156241842204) (lf 1310868) (lf 1310868)) (node (lf 105015911276699) (lf 7822338308443889827870) (lf 105015911276699) (lf 105015911276699)) (node (lf 1007709) (lf 1004384090159480844) (lf 1007709) (lf 1007709)) (node (lf 16443547861) (lf 882793497290637324) (lf 16443547861) (lf 16443547861))) (node (node (lf 8412526040113757855906) (lf 1080966172667043898) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663171) (lf 8855446054063609479208) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 116010423418930) (lf 942187) (lf 942187)) (node (lf 2089185) (lf 855787293226024980) (lf 2089185) (lf 2089185)))) (node (node (node (lf 10000343173) (lf 3178809) (lf 9002947946860493013028) (lf 10000343173)) (node (lf 130303739125901) (lf 1134999473395925020) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 9371810782835944980538) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742763) (lf 1044951123972915250) (lf 7315742763) (lf 7315742763))) (node (node (lf 918828891447050372) (lf 3178861) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987297813) (lf 1144052852273938460) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085573321) (lf 9371954907919625748556) (lf 123709085573321) (lf 123709085573321)) (node (lf 1974385) (lf 7674476113383164837896) (lf 1974385) (lf 1974385))) (node (node (lf 10478164980977407000588) (lf 900827138461597726) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 139100906021045) (lf 6641602578033813061672) (lf 139100906021045) (lf 139100906021045)) (node (lf 2056403) (lf 1099000914021089292) (lf 2056403) (lf 2056403)) (node (lf 17114833147) (lf 9002776796880513089548) (lf 17114833147) (lf 17114833147))) (node (node (lf 15503515783) (lf 1135012667535654947) (lf 15503515783) (lf 15503515783)) (node (lf 8412670170696942895236) (lf 8264979109117012951084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 950350791846445092) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 103365234393126) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 1098981674580869162) (lf 11208302727)) (node (lf 16040419471) (lf 918833285130780700) (lf 16040419471) (lf 16040419471)) (node (lf 8707854109071898132676) (lf 9372026955618059157562) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930605) (lf 130856849883192) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 122889) (lf 3449251) (lf 122889) (lf 122889)) (node (lf 1098981675319574676) (lf 8264916051025648255006) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1744981) (lf 9372081013107238862932) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 7674593206973476683784) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 999903581619609754) (lf 1144021519011135528) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1432213955031851066) (lf 8855247895680004816936) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 8389369885) (lf 936826793389326350) (lf 8389369885) (lf 8389369885)) (node (lf 16980599029) (lf 103364831592462) (lf 16980599029) (lf 16980599029))) (node (node (lf 31338833158153) (lf 1144026468625399884) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 9298077842039919706156) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 1044951123033391140) (lf 16443613413) (lf 16443613413)) (node (lf 3293453) (lf 104464342564920) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 747687701855387684) (lf 155659)) (node (lf 10994736881380184383522) (lf 1144037461594194016) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1044945627757707400) (lf 9297996781644673400884) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1908841) (lf 1062972118746890278) (lf 1908841) (lf 1908841))) (node (node (lf 5033271307) (lf 3457359) (lf 936853188714823742) (lf 5033271307)) (node (lf 1369155863667114024) (lf 1008911876090232860) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 8191291231262545068174) (lf 8265096213702441074752) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368016167116) (lf 1044951124778221630) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10182981059645083369476) (lf 92361661374492) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11585104751532957909018) (lf 7379562407478526738462) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778311) (lf 116011094310920) (lf 778311) (lf 778311)) (node (lf 64328208916533) (lf 846754804666581004) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 88255274378863047984037892) (lf 1080962877555081268) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592313) (lf 9371846801737359360040) (lf 4362592313) (lf 4362592313)) (node (lf 1585320401457348696) (lf 950373880517230612) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544365527102) (lf 846766899831537684) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 7158066364012550996100) (lf 3326251) (lf 936838887815708708) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 1134993975837704220) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 9298167918430513791028) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789388457) (lf 1044957720505810986) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1946263557) (lf 3490145) (lf 8781713142954398154832) (lf 1946263557)) (node (lf 133603213598867) (lf 1008919572671741980) (lf 133603213598867) (lf 133603213598867)) (node (lf 62127843418185) (lf 8855446071655795523656) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194343) (lf 1062977070374420584) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269787) (lf 138549404860444) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 9371864810638310735902) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007643) (lf 1004393985764278284) (lf 1007643) (lf 1007643)) (node (lf 139104664461493) (lf 1098966279404814348) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1368103) (lf 900825489529700416) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 9372026945722454507560) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 14966816928) (lf 1990885) (lf 1990885)) (node (lf 17114603713) (lf 1098981673104474132) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 11074117765) (lf 3326265) (lf 1044938478783889446) (lf 11074117765)) (node (lf 130304812884109) (lf 864785690750451740) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 8855355991966666555450) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 1099000916571226162) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301854223) (lf 3342701) (lf 5301854223) (lf 5301854223)) (node (lf 103915996995749) (lf 7084306415907579953182) (lf 103915996995749) (lf 103915996995749)) (node (lf 132506252353741) (lf 8265096221399022469198) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 7674512142180183867400) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1279072873654419468) (lf 1008913529518686238) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 139100905971885) (lf 7527046293573482151976) (lf 139100905971885) (lf 139100905971885)) (node (lf 2056347) (lf 950349690858405902) (lf 2056347) (lf 2056347)) (node (lf 17114816755) (lf 1062926485121597452) (lf 17114816755) (lf 17114816755))) (node (node (lf 31338833174565) (lf 1144019866924613667) (lf 31338833174565) (lf 31338833174565)) (node (lf 6912811079) (lf 7379562415175108132908) (lf 6912811079) (lf 6912811079)) (node (lf 7047258181) (lf 950357388916310052) (lf 7047258181) (lf 7047258181)) (node (lf 3252619) (lf 103365502828586) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 1098976173398360114) (lf 13356032135)) (node (lf 16040583311) (lf 1080962874132037660) (lf 16040583311) (lf 16040583311)) (node (lf 8707854107422429315212) (lf 7822320312737077985344) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016382146554406048989228) (lf 122608298721342) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5435924489) (lf 3391869) (lf 5435924489) (lf 5435924489)) (node (lf 12752142502) (lf 6862999530218191224862) (lf 12752142502) (lf 12752142502)) (node (lf 102762974726248130400632852) (lf 9372081028500401651824) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175177937) (lf 7674647250169005228040) (lf 16175177937) (lf 16175177937))) (node (node (lf 15100813471) (lf 918841537910636588) (lf 15100813471) (lf 15100813471)) (node (lf 1581247) (lf 7527109343968265453608) (lf 1581247) (lf 1581247)) (node (lf 14832804045) (lf 1062965520066510862) (lf 14832804045) (lf 14832804045)) (node (lf 139105067245757) (lf 846770197963816974) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7046897705) (lf 1135020368882270286) (lf 7046897705) (lf 7046897705)) (node (lf 99135754491495030974873608) (lf 9298086849239174463532) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16443547813) (lf 1071972720797663268) (lf 16443547813) (lf 16443547813)) (node (lf 3227925) (lf 104466222415934) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 765702100364902436) (lf 1106053)) (node (lf 11611234443) (lf 1144046259834699888) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 7600923348458071916596) (lf 5302231115) (lf 5302231115)) (node (lf 108807456308923179341512744) (lf 950357389318963242) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9597722763) (lf 3424597) (lf 1044942878306795588) (lf 9597722763)) (node (lf 11289920815357093109794) (lf 927851479636181020) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 1712209) (lf 8855446067257749012544) (lf 1712209) (lf 1712209)) (node (lf 9298226494919463764140) (lf 1071972722542493758) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12147925125) (lf 102265520603164) (lf 12147925125) (lf 12147925125)) (node (lf 105016045559979) (lf 8265006123018195828766) (lf 105016045559979) (lf 105016045559979)) (node (lf 974871) (lf 950373879711924232) (lf 974871) (lf 974871)) (node (lf 16980549875) (lf 720657313635139596) (lf 16980549875) (lf 16980549875))) (node (node (lf 95119098552453) (lf 864793393975787578) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575585) (lf 7822347321140702724136) (lf 12953575585) (lf 12953575585)) (node (lf 15101206689) (lf 1062972117538930708) (lf 15101206689) (lf 15101206689)) (node (lf 17114816703) (lf 846770198366470164) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 4630585349) (lf 3326257) (lf 855787294299766820) (lf 4630585349)) (node (lf 7315234853) (lf 837761893560287260) (lf 7315234853) (lf 7315234853)) (node (lf 44535388872717) (lf 9372080995515052818484) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145161) (lf 1098994318964588586) (lf 16175145161) (lf 16175145161))) (node (node (lf 42334217805837) (lf 3228003) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638579221) (lf 1080980466318344220) (lf 31339638579221) (lf 31339638579221)) (node (lf 7583965261) (lf 8855365009061525962828) (lf 7583965261) (lf 7583965261)) (node (lf 140203773485263) (lf 1071986467847127148) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3959644171) (lf 756691603313459230) (lf 3959644171) (lf 3959644171)) (node (lf 9224227824150620029082) (lf 9298113863140357341214) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810635) (lf 122604942196748) (lf 1810635) (lf 1810635)) (node (lf 8523800679) (lf 846766899294666764) (lf 8523800679) (lf 8523800679))) (node (node (lf 10847144904496058220550) (lf 918841539252813888) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112713432342661) (lf 7527082324569524437036) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 122609506451536) (lf 1990887) (lf 1990887)) (node (lf 16980517089) (lf 90170691354660) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 9002812842170206535722) (lf 13221798021)) (node (lf 1062952877763674252) (lf 954857684640038940) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912724033677) (lf 8265096210403906191418) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846282987) (lf 122608297689144) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671480967) (lf 3457393) (lf 10671480967) (lf 10671480967)) (node (lf 134702322573477) (lf 8855193846986918133790) (lf 134702322573477) (lf 134702322573477)) (node (lf 1080987069898670284) (lf 9371954909019137376334) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 7584194665) (lf 936836692550746120) (lf 7584194665) (lf 7584194665))) (node (node (lf 10551960982613777399822) (lf 1144021518340046878) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1135012671898730668) (lf 8855211866882985787432) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 6510321741) (lf 950352989393338382) (lf 6510321741) (lf 6510321741)) (node (lf 16846250171) (lf 1044938477039058956) (lf 16846250171) (lf 16846250171))) (node (node (lf 2751782921) (lf 918844288233209928) (lf 2751782921) (lf 2751782921)) (node (lf 13490512007) (lf 8265006130714777223212) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 116011094540324) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 1062942981286101034) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740205152082650513412) (lf 3424585) (lf 9003074055346641010738) (lf 9740205152082650513412)) (node (lf 130854635782286) (lf 900822184887795740) (lf 130854635782286) (lf 130854635782286)) (node (lf 61028197556295) (lf 9371846814931498893376) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057873069) (lf 122609506680912) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (node (lf 12752142502) (lf 8855247890182446678046) (lf 12752142502) (lf 12752142502)) (node (lf 134704470204565) (lf 1004384089891045384) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986896947) (lf 1044909887320424456) (lf 7986896947) (lf 7986896947))) (node (node (lf 319523) (lf 1008900885470511148) (lf 319523) (lf 319523)) (node (lf 140200686117023) (lf 8855274917277769089064) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826911) (lf 116009215361044) (lf 1826911) (lf 1826911)) (node (lf 16980549821) (lf 7674728318260832927758) (lf 16980549821) (lf 16980549821))) (node (node (lf 128104447402149) (lf 1008922871206674499) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614661) (lf 9371900847131911159852) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 950352991003951142) (lf 7449944167) (lf 7449944167)) (node (lf 3375389) (lf 129754989854828) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3260711) (lf 801730897383931940) (lf 1597573)) (node (lf 12550758539) (lf 810734797835190300) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 9298023803242437673012) (lf 13893214411) (lf 13893214411)) (node (lf 16175145191) (lf 122608164356138) (lf 16175145191) (lf 16175145191))) (node (node (lf 10403045515) (lf 3391835) (lf 1071971073140834384) (lf 10403045515)) (node (lf 12148170899) (lf 1135017065582231580) (lf 12148170899) (lf 12148170899)) (node (lf 5436465229) (lf 9372026958916594040896) (lf 5436465229) (lf 5436465229)) (node (lf 69826572574799) (lf 1071972722945146948) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2080563219) (lf 107215269134364) (lf 2080563219) (lf 2080563219)) (node (lf 138001394393267) (lf 8265042151815214858270) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510288981) (lf 1062972116733624328) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576181) (lf 765699906978791436) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99517413499013) (lf 954865386523361338) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 8265096200508301541416) (lf 565315) (lf 565315)) (node (lf 942181) (lf 122606553661476) (lf 942181) (lf 942181)) (node (lf 17114833137) (lf 9002812830075578630164) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 2483200005) (lf 3277107) (lf 1062952877159186468) (lf 2483200005)) (node (lf 95119232770189) (lf 927833887449874460) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 7822284280641524072506) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855486620552901755048) (lf 116011094655026) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 94567463469188) (lf 3228009) (lf 94567463469188) (lf 94567463469188)) (node (lf 64324987412501) (lf 1135030259721961500) (lf 64324987412501) (lf 64324987412501)) (node (lf 7584096337) (lf 9298113888429124780108) (lf 7584096337) (lf 7584096337)) (node (lf 17114718439) (lf 1099009165928333422) (lf 17114718439) (lf 17114718439))) (node (node (lf 12550627475) (lf 837759151492251678) (lf 12550627475) (lf 12550627475)) (node (lf 106115557187765) (lf 9371954882630858309662) (lf 106115557187765) (lf 106115557187765)) (node (lf 1827019) (lf 1004407179904008204) (lf 1827019) (lf 1827019)) (node (lf 8523849851) (lf 6567806579146423091212) (lf 8523849851) (lf 8523849851))) (node (node (lf 11342766215) (lf 954870336271843392) (lf 11342766215) (lf 11342766215)) (node (lf 117111747289221) (lf 8855247897879028072492) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 130856044986478) (lf 1925315) (lf 1925315)) (node (lf 1974465) (lf 1044925284241702948) (lf 1974465) (lf 1974465)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 882808892466692138) (lf 2617319431)) (node (lf 11476983951) (lf 1144008871808172060) (lf 11476983951) (lf 11476983951)) (node (lf 130306960629957) (lf 8855446063959214129210) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 127558314950712) (lf 15772246187) (lf 15772246187))) (node (node (lf 927828394254614662) (lf 3228021) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702859460757) (lf 6862963501421172195358) (lf 134702859460757) (lf 134702859460757)) (node (lf 1745107) (lf 9298167936022699835476) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 846766899026231304) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 105014166282395) (lf 864783498371137576) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356244511) (lf 7084360464600666636328) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369941) (lf 116011094360078) (lf 8389369941) (lf 8389369941)) (node (lf 1711436586065756268) (lf 7231979437793722482700) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 57727112241161) (lf 954875282128011340) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486430125394151096454) (lf 9298059827641410191404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 950367284521107492) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 103366039699506) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11342520453) (lf 3293515) (lf 129754989428792) (lf 11342520453)) (node (lf 7583670313) (lf 1008908577555300380) (lf 7583670313) (lf 7583670313)) (node (lf 100949364644900102929432590) (lf 8855355995265201438784) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823949) (lf 129757338894444) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013756563) (lf 3408255) (lf 12013756563) (lf 12013756563)) (node (lf 171527639564328) (lf 7379535385880762466334) (lf 171527639564328) (lf 171527639564328)) (node (lf 1098995421161226388) (lf 1004392885984198664) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1126034063570387122) (lf 1062952875280138248) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 1368227) (lf 1135014320024813612) (lf 1368227) (lf 1368227)) (node (lf 12819325087) (lf 7527136365566029725736) (lf 12819325087) (lf 12819325087)) (node (lf 778271) (lf 950352989795991572) (lf 778271) (lf 778271)) (node (lf 139104664527069) (lf 738678309751390228) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 127554691580068) (lf 1080980466318344259) (lf 127554691580068) (lf 127554691580068)) (node (lf 114912455614601) (lf 9298239971626505338924) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 116011094556710) (lf 7449927719) (lf 7449927719)) (node (lf 3490077) (lf 1062957274937262148) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 1071984265401319528) (lf 155653)) (node (lf 1400875) (lf 1080987068958376032) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 7600896326860307644468) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 1004417077253636134) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3490125) (lf 1062963868517138488) (lf 1138699)) (node (lf 7583834153) (lf 918839882200645660) (lf 7583834153) (lf 7583834153)) (node (lf 131405532717255) (lf 8855365002464456196160) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127590573) (lf 950367286265937982) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46731190509573) (lf 139651063988259) (lf 46731190509573) (lf 46731190509573)) (node (lf 67624193450027) (lf 8855274911780210950174) (lf 67624193450027) (lf 67624193450027)) (node (lf 729111) (lf 950357387037261832) (lf 729111) (lf 729111)) (node (lf 68727329300565) (lf 8781587002582412951560) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 29139809902597) (lf 1008905279020367907) (lf 29139809902597) (lf 29139809902597)) (node (lf 17114325151) (lf 9298023796645367906344) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 116011094409236) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 6272631656766815633428) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335435) (lf 3244331) (lf 8781451909986754379812) (lf 1335435)) (node (lf 3020251173) (lf 954849988058529820) (lf 3020251173) (lf 3020251173)) (node (lf 15772246155) (lf 9298086853637220974644) (lf 15772246155) (lf 15772246155)) (node (lf 128108608430249) (lf 950373881993625642) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 1099008064067895404) (lf 7453250302387237781643)) (node (lf 12550824083) (lf 1080976068271767580) (lf 12550824083) (lf 12550824083)) (node (lf 6510223439) (lf 8265069196502723313736) (lf 6510223439) (lf 6510223439)) (node (lf 13503584177088541573198) (lf 1071972723750453328) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1212552) (lf 123158389325852) (lf 1212552) (lf 1212552)) (node (lf 138001528610995) (lf 8265060166213724373022) (lf 138001528610995) (lf 138001528610995)) (node (lf 761883) (lf 116009215295500) (lf 761883) (lf 761883)) (node (lf 16443547829) (lf 936836692819181580) (lf 16443547829) (lf 16443547829))) (node (node (lf 8412490009117514285188) (lf 1080971125435793466) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 9298167911833444024360) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 122607493185586) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2089153) (lf 936852086518841364) (lf 2089153) (lf 2089153)))) (node (node (node (lf 11074084997) (lf 3211577) (lf 9003074047650059616292) (lf 11074084997)) (node (lf 103915460010125) (lf 1144006672784883740) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 9371846811632964010042) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960523) (lf 1062965522482430002) (lf 7449960523) (lf 7449960523))) (node (node (lf 112161729912964) (lf 3195245) (lf 112161729912964) (lf 112161729912964)) (node (lf 11363446580124630417428) (lf 6346436652957855711262) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 132505178595529) (lf 9298239989218691383372) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946281) (lf 720654014831771656) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1279072873654468628) (lf 918841536971112478) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 139100906021037) (lf 6862963506918730334248) (lf 139100906021037) (lf 139100906021037)) (node (lf 1728667) (lf 950340894765252622) (lf 1728667) (lf 1728667)) (node (lf 16980599027) (lf 801717703244398604) (lf 16980599027) (lf 16980599027))) (node (node (lf 15503515783) (lf 1135012670153392192) (lf 15503515783) (lf 15503515783)) (node (lf 8412670172895966150788) (lf 8855274919476792344620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 1004393987374891044) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 1044926383753330726) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 9003074050948594499626) (lf 13355786375)) (node (lf 12819161231) (lf 927840484519739420) (lf 12819161231) (lf 12819161231)) (node (lf 8117504253868195217548) (lf 9372080998813587701818) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722466349) (lf 134154579509304) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5435940873) (lf 3187075) (lf 5435940873) (lf 5435940873)) (node (lf 1098977826827436180) (lf 8855211861385427648542) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 64327135043605) (lf 9298240000213807661152) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194321) (lf 8560036922513145774088) (lf 16175194321) (lf 16175194321))) (node (node (lf 999903581619609742) (lf 864785690750451747) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12953575611) (lf 9297969753449839362088) (lf 12953575611) (lf 12953575611)) (node (lf 15101305045) (lf 950373880114577422) (lf 15101305045) (lf 15101305045)) (node (lf 16980599021) (lf 936836692953399310) (lf 16980599021) (lf 16980599021))) (node (node (lf 57728185999397) (lf 954876383787122766) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 9371864818334892130348) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 1044957720103157796) (lf 15906676933) (lf 15906676933)) (node (lf 3326221) (lf 114359947362360) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548875) (lf 3227941) (lf 846768000416923684) (lf 548875)) (node (lf 10994736873683535806474) (lf 1144037463741677664) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1044949476249747592) (lf 9371783757939645825076) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129453998121) (lf 1071972720931880998) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2885804043) (lf 3539279) (lf 1062953978281427006) (lf 2885804043)) (node (lf 1466419) (lf 1080969471201902620) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 8855392024062220468288) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298240007368016167084) (lf 1044957721847988286) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 83418980840616371454885892) (lf 92369915805724) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11585104751532957843482) (lf 7527136360068471586846) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 778263) (lf 122608164077576) (lf 778263) (lf 778263)) (node (lf 13724904574675183108148) (lf 7674485122781442850828) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 88255274414891845003001860) (lf 1080971125033140276) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223028280) (lf 7822338313941447966760) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348688) (lf 1044951121959649300) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884494345342271550) (lf 8707601874500905631764) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1089541) (lf 3178801) (lf 1044925280483213348) (lf 1089541)) (node (lf 59926403964965) (lf 1144001175226662940) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710789) (lf 9371954894725486215220) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638241481) (lf 1062965521945559082) (lf 15638241481) (lf 15638241481))) (node (node (lf 3020136461) (lf 3514795) (lf 8781713156148537688168) (lf 3020136461)) (node (lf 8929061900174174208146) (lf 1080977167783411740) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436448841) (lf 9371954905720602493000) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735759) (lf 1071984268823871592) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080612379) (lf 138551552344092) (lf 2080612379) (lf 2080612379)) (node (lf 138001260109995) (lf 8265069173412979130398) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608356753915930) (lf 950352989259120652) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664330421) (lf 6272631652368769122316) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1324080283297005574) (lf 918839882200645667) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 97926681115943859833552900) (lf 9372080988917983051816) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 122608298491966) (lf 1876163) (lf 1876163)) (node (lf 2072817) (lf 747687708834709540) (lf 2072817) (lf 2072817)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 1062952877293404198) (lf 13221601413)) (node (lf 846771849111306380) (lf 900814488306286620) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871693) (lf 9298077849736501100602) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846266603) (lf 14161510456) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671480971) (lf 3162479) (lf 10671480971) (lf 10671480971)) (node (lf 103915996995733) (lf 7600815249972386922526) (lf 103915996995733) (lf 103915996995733)) (node (lf 8855446076609906966728) (lf 8855392031758801862734) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7584211049) (lf 738678308946083848) (lf 7584211049) (lf 7584211049))) (node (node (lf 1302559) (lf 1080953531370700830) (lf 1302559) (lf 1302559)) (node (lf 864795044787683500) (lf 7600833269868454576168) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 9224371956932425629850) (lf 1004392886386851854) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114816747) (lf 1098955282677432332) (lf 17114816747) (lf 17114816747))) (node (node (lf 22542605918217) (lf 1144019869408149568) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899528711) (lf 7527136367765052981292) (lf 4899528711) (lf 4899528711)) (node (lf 7047258149) (lf 1004400584444756004) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 882798996190953514) (lf 3285391) (lf 3285391)))) (node (node (node (lf 891803995215036551) (lf 3342661) (lf 1062952878098710578) (lf 891803995215036551)) (node (lf 104465014505614) (lf 1135006070465789980) (lf 104465014505614) (lf 104465014505614)) (node (lf 8707854109071898083468) (lf 8265042170506912530496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016824868412175078228012) (lf 116011631607876) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 663565) (lf 3416479) (lf 663565) (lf 663565)) (node (lf 1556658) (lf 7084360459103108497438) (lf 1556658) (lf 1556658)) (node (lf 102762974726246480931749908) (lf 950337595827666952) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175145169) (lf 9002812823478508863496) (lf 16175145169) (lf 16175145169))) (node (node (lf 15101075617) (lf 927848737165393964) (lf 15101075617) (lf 15101075617)) (node (lf 12953575583) (lf 7600896320263237877800) (lf 12953575583) (lf 12953575583)) (node (lf 16980353237) (lf 1062972117136277518) (lf 16980353237) (lf 16980353237)) (node (lf 139105067180221) (lf 9002812826777043746830) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7046766601) (lf 1144027568137027662) (lf 7046766601) (lf 7046766601)) (node (lf 99135754527523827993837576) (lf 8265096202707324796972) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15369543845) (lf 1071979317867429924) (lf 15369543845) (lf 15369543845)) (node (lf 3277077) (lf 107764757299268) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 846770199440212004) (lf 1138821)) (node (lf 15772000427) (lf 1144052856904466556) (lf 15772000427) (lf 15772000427)) (node (lf 7181295691) (lf 7822284277342989189172) (lf 7181295691) (lf 7181295691)) (node (lf 13282128667113555558440) (lf 116009885696042) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10403029131) (lf 3473749) (lf 1062957276816310340) (lf 10403029131)) (node (lf 11289920812058490978322) (lf 954873077803057180) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 44535523156041) (lf 9298167925027583557696) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007367613317292) (lf 1099000917376532542) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14295408773) (lf 102259078152220) (lf 14295408773) (lf 14295408773)) (node (lf 105016045559963) (lf 8855301933377975222302) (lf 105016045559963) (lf 105016045559963)) (node (lf 1728711) (lf 1004417075240370184) (lf 1728711) (lf 1728711)) (node (lf 16443662549) (lf 6051198665889813790732) (lf 16443662549) (lf 16443662549))) (node (node (lf 125905692598437) (lf 878307492936286266) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559201) (lf 8265069178910537269288) (lf 12953559201) (lf 12953559201)) (node (lf 1013431976714698912) (lf 1071972719723921428) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17114718399) (lf 8707628896098669903892) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1409392645) (lf 3162419) (lf 882808892064038948) (lf 1409392645)) (node (lf 7315234829) (lf 864783491727163420) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162573) (lf 7379562422871689527354) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145129) (lf 1099000916034355242) (lf 16175145129) (lf 16175145129))) (node (node (lf 81000834017453136196747268) (lf 3342691) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64325255864371) (lf 1135023662652096540) (lf 64325255864371) (lf 64325255864371)) (node (lf 62128917192777) (lf 9371873843126332932172) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718443) (lf 1071986468652433516) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671579283) (lf 878294296917508126) (lf 10671579283) (lf 10671579283)) (node (lf 9224227824150619963546) (lf 9371900839435329765406) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056413) (lf 116011094343692) (lf 2056413) (lf 2056413)) (node (lf 2007273) (lf 8707601870102859120652) (lf 2007273) (lf 2007273))) (node (node (lf 1384615) (lf 927847087293972544) (lf 1384615) (lf 1384615)) (node (lf 125908377215173) (lf 7600869300864496861228) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 127558315409512) (lf 1892547) (lf 1892547)) (node (lf 16980517057) (lf 103365100175396) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 7231862348606289805445) (lf 3522875) (lf 103365501976618) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 1008900880973791260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960662733) (lf 8855392020763685584954) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943819) (lf 116011630624824) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124955783) (lf 3482023) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702322573461) (lf 9297915704756752678942) (lf 134702322573461) (lf 134702322573461)) (node (lf 1080987069898670280) (lf 9372026966613175435342) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7584194641) (lf 1044923083607834632) (lf 7584194641) (lf 7584194641))) (node (node (lf 10551960982613777367054) (lf 774711505823563816) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1135011022429913260) (lf 9297933724652820332584) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8389402717) (lf 950357387439915022) (lf 8389402717) (lf 8389402717)) (node (lf 9372081034555501134010) (lf 1062952875548573708) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 7046766631) (lf 927851487487967304) (lf 7046766631) (lf 7046766631)) (node (lf 15503843527) (lf 8855301941074556616748) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 122608164306980) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 1071950180540858410) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11342520455) (lf 3457353) (lf 104466221613112) (lf 11342520455)) (node (lf 130854635749518) (lf 918836583665713180) (lf 130854635749518) (lf 130854635749518)) (node (lf 100949364644900102929465414) (lf 7600977398250670227520) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639725) (lf 127557510332520) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3422724115) (lf 3539325) (lf 3422724115) (lf 3422724115)) (node (lf 35737953542185) (lf 9297969747952281223198) (lf 35737953542185) (lf 35737953542185)) (node (lf 1098999269653364932) (lf 116009215262728) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846332147) (lf 882808890184990728) (lf 16846332147) (lf 16846332147))) (node (node (lf 352291) (lf 1008913530458210348) (lf 352291) (lf 352291)) (node (lf 1564859) (lf 9297996775047603634216) (lf 1564859) (lf 1564859)) (node (lf 794719) (lf 950349691261059092) (lf 794719) (lf 794719)) (node (lf 16980484317) (lf 8560226076996030562318) (lf 16980484317) (lf 16980484317))) (node (node (lf 128104447402121) (lf 1008922877850550356) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 8855446056262632734764) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 950357389050527782) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 130854501482606) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 846774597486788644) (lf 1138823)) (node (lf 15772115115) (lf 837756396002066460) (lf 15772115115) (lf 15772115115)) (node (lf 15772262603) (lf 9371810779537410097204) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404873) (lf 950363986388828202) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476787339) (lf 3473755) (lf 1098992670905106512) (lf 11476787339)) (node (lf 16308936883) (lf 1144024264971190300) (lf 16308936883) (lf 16308936883)) (node (lf 53331750412361) (lf 9372081002112122585152) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438324303) (lf 1099000917779185732) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2080563207) (lf 113262784528412) (lf 2080563207) (lf 2080563207)) (node (lf 103916399583387) (lf 8855337962174994251806) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973385289) (lf 1098994316682887176) (lf 5973385289) (lf 5973385289)) (node (lf 16980549861) (lf 801728703997820940) (lf 16980549861) (lf 16980549861))) (node (node (lf 125906229502117) (lf 954870335869190202) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 8855392010868080934952) (lf 614467) (lf 614467)) (node (lf 827459) (lf 122606687879206) (lf 827459) (lf 827459)) (node (lf 17114833121) (lf 103364025581588) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 4630683653) (lf 3309875) (lf 1071960076413943844) (lf 4630683653)) (node (lf 130303739125925) (lf 954855485616750620) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827885064449117683724) (lf 8265006138411358617658) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1925227) (lf 122608164421682) (lf 1925227) (lf 1925227))) (node (node (lf 112159649513604) (lf 3260777) (lf 112159649513604) (lf 112159649513604)) (node (lf 31339638464533) (lf 1144037459110920220) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858317001) (lf 9371900864724097204300) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040911055) (lf 5239505895649074839560) (lf 16040911055) (lf 16040911055))) (node (node (lf 12550627467) (lf 878304192522305566) (lf 12550627467) (lf 12550627467)) (node (lf 106115557187757) (lf 9298239963929923944478) (lf 106115557187757) (lf 106115557187757)) (node (lf 2056415) (lf 1044957718492545036) (lf 2056415) (lf 2056415)) (node (lf 8389615723) (lf 765688906225369100) (lf 8389615723) (lf 8389615723))) (node (node (lf 15503532199) (lf 1008911880586788928) (lf 15503532199) (lf 15503532199)) (node (lf 8412670172896167502018) (lf 9297969755648862617644) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 130856850292846) (lf 1925283) (lf 1925283)) (node (lf 1843393) (lf 1062939682751217700) (lf 1843393) (lf 1843393)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 936852087995236394) (lf 4764803079)) (node (lf 16040419495) (lf 837768490630152220) (lf 16040419495) (lf 16040419495)) (node (lf 121509793800333) (lf 9298167921729048674362) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 129756532932664) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739465) (lf 3309941) (lf 1006739465) (lf 1006739465)) (node (lf 134702322458773) (lf 7084324430306089467934) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728707) (lf 9371954912317672259668) (lf 1728707) (lf 1728707)) (node (lf 16175194349) (lf 7674584199774221926408) (lf 16175194349) (lf 16175194349))) (node (node (lf 105014166282383) (lf 927848736896958504) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956091) (lf 7527082322370501181480) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820701) (lf 122608164126734) (lf 6241820701) (lf 6241820701)) (node (lf 1711436586065756252) (lf 8707800028486463782924) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 3825541157) (lf 954875284275494988) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 7822338316140471222316) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 1004410480049553444) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 936846589766008882) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13490004101) (lf 3342667) (lf 130854501072952) (lf 13490004101)) (node (lf 532525) (lf 1080966172666970140) (lf 532525) (lf 532525)) (node (lf 100949364644899552838074382) (lf 9298077853035035983936) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057823917) (lf 130856045215854) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 945853788618653843) (lf 3441023) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 171528109367336) (lf 7527109338470707314718) (lf 171528109367336) (lf 171528109367336)) (node (lf 9003002017000365523092) (lf 950350789967396872) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 7674701293364533772296) (lf 2007157) (lf 2007157))) (node (node (lf 1400995) (lf 1144021519279570988) (lf 1400995) (lf 1400995)) (node (lf 17114325179) (lf 7600923341861002149928) (lf 17114325179) (lf 17114325179)) (node (lf 1843423) (lf 1004396185324437524) (lf 1843423) (lf 1843423)) (node (lf 139104664527037) (lf 765699907515662356) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1044928033423917192) (lf 1080980471888609364) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147913) (lf 9372026947921477763116) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 122608164323366) (lf 16040927463) (lf 16040927463)) (node (lf 3522845) (lf 1062963872007028816) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90119) (lf 3522847) (lf 1071986464424575084) (lf 90119)) (node (lf 58827831861259) (lf 1135030262339436640) (lf 58827831861259) (lf 58827831861259)) (node (lf 1044949476249747652) (lf 8264979113515059462196) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15503777959) (lf 1044951123167608870) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 3359055) (lf 1062977062656868408) (lf 1006739467)) (node (lf 925737) (lf 927847081589604380) (lf 925737) (lf 925737)) (node (lf 131405532684431) (lf 9298086860234290741312) (lf 131405532684431) (lf 131405532684431)) (node (lf 130307497500845) (lf 1004410481794383934) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46732801187861) (lf 86863767650332) (lf 46732801187861) (lf 46732801187861)) (node (lf 11584834533905444192282) (lf 9297996769550045495326) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 680007) (lf 116007603994632) (lf 680007) (lf 680007)) (node (lf 68727329300533) (lf 9002947931467330224136) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 88253503491431971867082756) (lf 1008905279020490804) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325151) (lf 9371810772940340330536) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 122608164175892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902529118) (lf 6567779561946705330196) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597579) (lf 3260715) (lf 9002812838871671652388) (lf 1597579)) (node (lf 3020251149) (lf 1008893184392282140) (lf 3020251149) (lf 3020251149)) (node (lf 8634004080183119200394) (lf 8855392017465150701620) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175145189) (lf 1004417077522071594) (lf 16175145189) (lf 16175145189))) (node (node (lf 1155085) (lf 3440993) (lf 8707908152260916215888) (lf 1155085)) (node (lf 16308986035) (lf 1135019264605519900) (lf 16308986035) (lf 16308986035)) (node (lf 7583965263) (lf 8855392028460266979400) (lf 7583965263) (lf 7583965263)) (node (lf 16175194347) (lf 1071979320820219984) (lf 16175194347) (lf 16175194347))) (node (node (lf 1310856) (lf 131952334995484) (lf 1310856) (lf 1310856)) (node (lf 105015911211163) (lf 8855355976573503766558) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007691) (lf 122606285062156) (lf 1007691) (lf 1007691)) (node (lf 16443416757) (lf 1044923083876270092) (lf 16443416757) (lf 16443416757))) (node (node (lf 8412526037914533249156) (lf 1135014320964337722) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734412161093) (lf 9371954888128416448552) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 14966587448) (lf 1892581) (lf 1892581)) (node (lf 17114734817) (lf 1044938477575929876) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 13221568645) (lf 3227961) (lf 103365233541158) (lf 13221568645)) (node (lf 130304812884133) (lf 810742494416699420) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 7600977394952135344186) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960491) (lf 1071972721737187378) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 3244397) (lf 1171471) (lf 1171471)) (node (lf 11363716797751741530132) (lf 6641584558137745408030) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709085556937) (lf 9372026965513663807564) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946257) (lf 846754804398145544) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1279072873654468620) (lf 927848736225869854) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115557138605) (lf 7084324435803647606824) (lf 106115557138605) (lf 106115557138605)) (node (lf 2056395) (lf 116009215311886) (lf 2056395) (lf 2056395)) (node (lf 16980599019) (lf 9002812825677532119052) (lf 16980599019) (lf 16980599019))) (node (node (lf 1384489) (lf 1135012667535679552) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 9297996777246626889772) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 950352990869733412) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 801734202898137130) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 103366038847538) (lf 11208351879)) (node (lf 16040583335) (lf 954862082686615580) (lf 16040583335) (lf 16040583335)) (node (lf 8707800064226900869260) (lf 7527172407557188288576) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792233005) (lf 134155384815672) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 663567) (lf 3219847) (lf 663567) (lf 663567)) (node (lf 1098981675319459988) (lf 9297933719155262193694) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 102762974726248130400632900) (lf 9372026976508780085344) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175177961) (lf 846770197561163784) (lf 16175177961) (lf 16175177961))) (node (node (lf 999903581552459918) (lf 864785697394393132) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575611) (lf 9371756729744811786280) (lf 12953575611) (lf 12953575611)) (node (lf 15101305037) (lf 1004417075643023374) (lf 15101305037) (lf 15101305037)) (node (lf 16980598973) (lf 6567779558648170446862) (lf 16980598973) (lf 16980598973))) (node (node (lf 57727112224777) (lf 1008919579315667022) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 7822347323339725979692) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 1062965521542905892) (lf 15906676901) (lf 15906676901)) (node (lf 3522833) (lf 127554087092280) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 548883) (lf 3260709) (lf 8560036937906308562980) (lf 548883)) (node (lf 90068884532266470469812234) (lf 1135039060579942512) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1044949476249731208) (lf 7379562419573154644020) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13282160193960349040712) (lf 1098994318696153126) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 2885902347) (lf 3375445) (lf 1098982775300456510) (lf 2885902347)) (node (lf 32439150206995) (lf 1135012667535654940) (lf 32439150206995) (lf 32439150206995)) (node (lf 8781650092566125265038) (lf 9298113881832055013440) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855504637150434525356) (lf 1062965523287736382) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12147925139) (lf 92363473354780) (lf 12147925139) (lf 12147925139)) (node (lf 11585104749883086422042) (lf 7600923336363444011038) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 974919) (lf 1004407179635572744) (lf 974919) (lf 974919)) (node (lf 112434676543674628493180980) (lf 8707502790911056789516) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 88255274414894044026257412) (lf 1144013269854748707) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115691421857) (lf 8265060171711282511912) (lf 106115691421857) (lf 106115691421857)) (node (lf 1585320401457315920) (lf 1044957719029415956) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 115457101795695841518534718) (lf 9002749779680795328532) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 1062939679261130788) (lf 1409359877)) (node (lf 59926403964941) (lf 774711497837576220) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710733) (lf 9298239976024551850036) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638241449) (lf 1062972119015325738) (lf 15638241449) (lf 15638241449))) (node (node (lf 5167620109) (lf 3539297) (lf 5167620109) (lf 5167620109)) (node (lf 1482805) (lf 1135020364117164060) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 9372026963314640552008) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114734831) (lf 1099005866588143720) (lf 17114734831) (lf 17114734831))) (node (node (lf 3959660571) (lf 139651063988252) (lf 3959660571) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 8265096195010743402526) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827037) (lf 1004396184787566604) (lf 1827037) (lf 1827037)) (node (lf 9298262528114529304756) (lf 6567779557548658819084) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1324114368224616482) (lf 918839888039215168) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 117111747322053) (lf 6862999537914772619308) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 116011631378500) (lf 1876131) (lf 1876131)) (node (lf 2072801) (lf 765702107344224292) (lf 2072801) (lf 2072801)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 8560226090190170095654) (lf 11074183301)) (node (lf 1062952877763674276) (lf 918828887084204060) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121510062301381) (lf 9371864826031473524794) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726091) (lf 14966816824) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124955787) (lf 3285391) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702859460787) (lf 7822176178857304195102) (lf 134702859460787) (lf 134702859460787)) (node (lf 1008921229322191048) (lf 9371900865823608832078) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7584211025) (lf 765699906710355976) (lf 7584211025) (lf 7584211025))) (node (node (lf 10551960965571011592206) (lf 1080971123556745246) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9298023808194401697964) (lf 7822194198753371848744) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1810525) (lf 950350790370050062) (lf 1810525) (lf 1810525)) (node (lf 17114816699) (lf 882808890453426188) (lf 17114816699) (lf 17114816699))) (node (node (lf 57727112241189) (lf 1144019866924638272) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893181639) (lf 7600923344060025405484) (lf 13893181639) (lf 13893181639)) (node (lf 7852630117) (lf 116009483042852) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 936842191719497770) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3375433) (lf 1071960077353467954) (lf 1122313)) (node (lf 130854635782310) (lf 1144013269854748700) (lf 130854635782310) (lf 130854635782310)) (node (lf 1695823) (lf 8855337980866691924032) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 122608701374532) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 663561) (lf 3441021) (lf 663561) (lf 663561)) (node (lf 1458342) (lf 7527082316872943042590) (lf 1458342) (lf 1458342)) (node (lf 134705007206597) (lf 1004380791356112904) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367919587536) (lf 103363220275208) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 123158188531870) (lf 954857684640038947) (lf 123158188531870) (lf 123158188531870)) (node (lf 17114341567) (lf 7822257249148155150376) (lf 17114341567) (lf 17114341567)) (node (lf 16980353229) (lf 1071972719321268238) (lf 16980353229) (lf 16980353229)) (node (lf 16980549869) (lf 936852086116188174) (lf 16980549869) (lf 16980549869))) (node (node (lf 57728185999369) (lf 1008922871206674467) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877768) (lf 8855392013067104190508) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9003074085041038983332) (lf 1098994318561935396) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293461) (lf 114361827065936) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 8707628904894762926116) (lf 1204357)) (node (lf 102815948431499) (lf 756691601501437980) (lf 102815948431499) (lf 102815948431499)) (node (lf 5302214667) (lf 8265006135112823734324) (lf 5302214667) (lf 5302214667)) (node (lf 13282160193960348811304) (lf 122606955462698) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11476770955) (lf 3490133) (lf 1044949475376562256) (lf 11476770955)) (node (lf 92487031319405306755432466) (lf 1008916274136809500) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750412365) (lf 9371954901322555981888) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 1044951125180874820) (lf 1957999) (lf 1957999))) (node (node (lf 14295670933) (lf 107214866432028) (lf 14295670933) (lf 14295670933)) (node (lf 103916399648939) (lf 9298023791147809767454) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827015) (lf 1044951121154342920) (lf 1827015) (lf 1827015)) (node (lf 16443662517) (lf 846758103201513484) (lf 16443662517) (lf 16443662517))) (node (node (lf 99517145063557) (lf 918841538850160698) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115624304800) (lf 8855364989270316662824) (lf 106115624304800) (lf 106115624304800)) (node (lf 843877) (lf 1098994317488193556) (lf 843877) (lf 843877)) (node (lf 1148555359906676926) (lf 801722101290909716) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 2483134469) (lf 3195187) (lf 936852087592583204) (lf 2483134469)) (node (lf 59926403915789) (lf 900812289282998300) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 7527136375461634375738) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789159081) (lf 116010422566962) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112711552835723) (lf 3178857) (lf 112711552835723) (lf 112711552835723)) (node (lf 29140480991253) (lf 1144030862041055260) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223433) (lf 8265096220299510841420) (lf 6510223433) (lf 6510223433)) (node (lf 16040943823) (lf 1099008066416705644) (lf 16040943823) (lf 16040943823))) (node (node (lf 10671579275) (lf 878296495940796446) (lf 10671579275) (lf 10671579275)) (node (lf 9224218816401005428890) (lf 8855446048566051340318) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810587) (lf 122608164110348) (lf 1810587) (lf 1810587)) (node (lf 1999080) (lf 9002749775282748817420) (lf 1999080) (lf 1999080))) (node (node (lf 11342766215) (lf 927848738507571264) (lf 11342766215) (lf 11342766215)) (node (lf 117111478853765) (lf 7822230229749414133804) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 129756533358700) (lf 1892515) (lf 1892515)) (node (lf 16980385985) (lf 855774099891798052) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 1105927) (lf 3244351) (lf 1062942977796014122) (lf 1105927)) (node (lf 1062952877763625100) (lf 1080958476085461020) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510062301325) (lf 9298113878533520130106) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943787) (lf 116012436029496) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 3178869) (lf 13892706439) (lf 13892706439)) (node (lf 103915996881045) (lf 9371702681051725103134) (lf 103915996881045) (lf 103915996881045)) (node (lf 1080987069898653896) (lf 9372081009808703979598) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7584161873) (lf 6125057697579801018376) (lf 7584161873) (lf 7584161873))) (node (node (lf 86441664369572064459407374) (lf 878296496611885096) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1135012671898681516) (lf 9371720700947792756776) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510321693) (lf 116008006647822) (lf 6510321693) (lf 6510321693)) (node (lf 2072701) (lf 1071960074803331084) (lf 2072701) (lf 2072701))) (node (node (lf 31338833174537) (lf 1135017070347386952) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893165191) (lf 9298023798844391161900) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 950363985986175012) (lf 7852564517) (lf 7852564517)) (node (lf 3178761) (lf 1098971778305130538) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13490004103) (lf 3490121) (lf 114361826410552) (lf 13490004103)) (node (lf 4362444841) (lf 927843783054671900) (lf 4362444841) (lf 4362444841)) (node (lf 100948774286038799349235726) (lf 7822338327135587500096) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307900154029) (lf 127558315638888) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (node (lf 1405158271937314856) (lf 9371756724247253647390) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 990909030104334484) (lf 122606285029384) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662515) (lf 936852085713534984) (lf 16443662515) (lf 16443662515))) (node (node (lf 417827) (lf 1080971124496269356) (lf 417827) (lf 417827)) (node (lf 12819325087) (lf 9371783751342576058408) (lf 12819325087) (lf 12819325087)) (node (lf 778319) (lf 1004392886789505044) (lf 778319) (lf 778319)) (node (lf 16980484285) (lf 8707800029585975410702) (lf 16980484285) (lf 16980484285))) (node (node (lf 128104447385737) (lf 1080980466318344227) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 9298167914032467279916) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986864231) (lf 116009617260582) (lf 7986864231) (lf 7986864231)) (node (lf 3440925) (lf 134153036365940) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 7010564478907416199204) (lf 1204359)) (node (lf 15771984011) (lf 864777994168942620) (lf 15771984011) (lf 15771984011)) (node (lf 13758980235) (lf 8265042163909842763828) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404841) (lf 1004407181917274154) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624270987) (lf 3490139) (lf 1062977068025610344) (lf 13624270987)) (node (lf 102816485367955) (lf 927853678659469340) (lf 102816485367955) (lf 102816485367955)) (node (lf 62127843434569) (lf 8265060189303468556360) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438291535) (lf 1044951125986181200) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805747849) (lf 116559171977244) (lf 10805747849) (lf 10805747849)) (node (lf 138001394393259) (lf 9298059819944828796958) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510288969) (lf 1099000913752653832) (lf 6510288969) (lf 6510288969)) (node (lf 16980549845) (lf 87970325921804) (lf 16980549845) (lf 16980549845))) (node (node (lf 125905692565637) (lf 1008913531397734458) (lf 125905692565637) (lf 125905692565637)) (node (lf 1614019) (lf 9298113868637915480104) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 116009886548010) (lf 876647) (lf 876647)) (node (lf 17114833089) (lf 1062930883168108564) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 1098981674178215972) (lf 4630814725)) (node (lf 103915460059277) (lf 1008898681950502940) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947084) (lf 8855301948771138011194) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 950367285460631602) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891447050372) (lf 3309929) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864357) (lf 1135039055815114780) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085573325) (lf 8855446073854818779212) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718415) (lf 720652915320127496) (lf 17114718415) (lf 17114718415))) (node (node (lf 837756402512576650) (lf 864780749256523806) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139101174472891) (lf 9372026940224896368670) (lf 139101174472891) (lf 139101174472891)) (node (lf 1826971) (lf 1062972117002059788) (lf 1826971) (lf 1826971)) (node (lf 8389615675) (lf 846770197829599244) (lf 8389615675) (lf 8389615675))) (node (node (lf 1368199) (lf 1008913531800387648) (lf 1368199) (lf 1368199)) (node (lf 7822338331541218279556) (lf 9371756731943835041836) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 134154579869812) (lf 1990851) (lf 1990851)) (node (lf 16175079617) (lf 765703206855852070) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 2617368583) (lf 3506497) (lf 1044938479052324906) (lf 2617368583)) (node (lf 12819193999) (lf 864790088797028380) (lf 12819193999) (lf 12819193999)) (node (lf 130305886822541) (lf 9371954898024021098554) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 129757338239032) (lf 1941613) (lf 1941613))) (node (node (lf 122893) (lf 3342709) (lf 122893) (lf 122893)) (node (lf 846776247694688404) (lf 7527046288075924013086) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1990867) (lf 9298239993616737894484) (lf 1990867) (lf 1990867)) (node (lf 132507192107217) (lf 8560027915313891016712) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 105014032031887) (lf 1008913530189774888) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823350956063) (lf 7822230227550390878248) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369933) (lf 950363984509779982) (lf 8389369933) (lf 8389369933)) (node (lf 1711436586065690716) (lf 8781587004781436207116) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 2751766537) (lf 1080976073842098252) (lf 2751766537) (lf 2751766537)) (node (lf 57729796874309) (lf 8265060173910305767468) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 950373881590972452) (lf 15638241477) (lf 15638241477)) (node (lf 3195149) (lf 1098976176351641650) (lf 3195149) (lf 3195149)))) (node (node (node (lf 110512261111941) (lf 3375437) (lf 134153036005432) (lf 110512261111941)) (node (lf 7583834157) (lf 1135009369000722460) (lf 7583834157) (lf 7583834157)) (node (lf 131405666967751) (lf 9371864829330008408128) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091597) (lf 130856850522222) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (node (lf 1405158271937314856) (lf 7600896314765679738910) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 729171) (lf 1004393985495842824) (lf 729171) (lf 729171)) (node (lf 68727329415253) (lf 7674728314962298044424) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1466531) (lf 864790095440904244) (lf 1466531) (lf 1466531)) (node (lf 140200551866527) (lf 7822284270745919422504) (lf 140200551866527) (lf 140200551866527)) (node (lf 1827023) (lf 950357387842568212) (lf 1827023) (lf 1827023)) (node (lf 139104664395965) (lf 801728704534691860) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1044928033423917192) (lf 1135023665269669972) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035269) (lf 9372080991117006307372) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 950363986120392742) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 1071971071261786192) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p41816 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45b477591591dd2088c8ab82fd06020abc3218ef7048a3b0c044914f1e0e0b04765809f0419453e8ac8ee9044645b47758ef7048a3b0c0448643038e455c10688210f8620b48af914ea2db3bc415a8f0705663b2c8ab822322b20bf47748ef7048a3b0c04482471e06190c1818efd032645b48c281f31e02171c36991878cd6230c3e18821041946167748643038e3b8c10688230f8e205c0d781ad0bf6017c782918384d63b22465c7d5119546064728814a2af05d4774915902ee3bac0ba91571dd145ee8ac910e85fb0abc0bc82fd22f6088c0d181a10bce012c781917f846a3b0a8bdc2af05fa05e48bd85e722a2068a8bdc2af05fa45a477f839b02f23c0c3e88f070b9e232488791591dd245ec0d3802d0096013c7618ecb011210dc3ee912d041d45ee17e87d11e0e443c8ac8ee911923c0c2e782af22d23bfc2f08f010da645ec8becec3048a3bda8bdc089086e442c107516982f2014c2f681a6a21f3c0c1578179223a068c0d08eff0bc2012c7808ec308ce1b4c21b8be1220e443c13486ee91933c0c15781790c7e190c7828ee922b206840258263220d1f4678182af02f217ac0d181a7005a012c029804f1d863bfc76587e30fa2190c8b447e3a2f63c0a3e8cf030ba210dc1cd866b118e23243e587d110d21f8c1d68107016a02248b4d1591dd10bf60e382fd1dd63bc415982b522d2459477b8ecb1e0e3ba41118193048a091c8a98ec31e06208441186430f861f1c461881722da45ec33585970b8e06bc78081f31dc545ee36987351e0145e6461866aa2ef20543e19175916e184240cc7cb103145ce41588b58b4a1f5445a5171809606a28b7c22302f2005404b81a91d86179c11a8f02a2cb0abc0bc82b3056a3b2c8b28f06a2db10a421b90e91dfd45a6157817905660ad477b8ecb1e0e08e48b2c04f0bd606a28a4c3a100d2121c30183da85fb0abc0bc91491d96013c07c82fd035216ac2f085e7055a3c0478186d322ca45a48b5c229222545a60e3828b105a1f0c41091672227444c77451678c86082a8b2d1491d9605e4157804f05fa06a42d580f9055a3bdc1888efd07163bc217ec2fd1de1458e34591618c9a193c2a642fda2b23ba48a988210f86210c8b081c71dee0c4477e838b05f9454e1119152a2c34564774822322923b2c1578ef7048a091c7618f030112190c107809f9042208c3e187c7105a205c77880f902f20ab437c85bf009e071c04f915f83e60ba47808efd0da645761c5828a813f344c68a8ee3035a015c02f802b1d92027c04d854d023215b41788127071e0d428adc81511ca20b20e2c5c3005607141785149a2923ba48ab915984723bda8abc2af02f2455c2d485ab1dee0c5c15680230441455e15781790352005400b9113055a16e4110515580963b0c00a8179046a3bdc7819135862e44d28a8c2471ded45268a491511de1454e8a6820b1d86190c1248f02a2a3088c0e382c11dee3c1c12282471d863c0c0448643041e20843e188b71186453c0f98f010b8e1b4c3358429086e3bfc89d83dd0c2d453e39a8200a2933bc416091491e0d45360448227041145260e382af02f217ac37b81a9003600b402580531d863bfc04482270412208441187c30f8e205c8a4914b836a3b8a8a4c39b035e165c2f885fb0fba170c78284370c963c0a8a3c81711ce208a897c303225e3baa8a2c7c311ae1c3241dc1a305b23bda148c0f505211f363e6883aa2870a4441b87c7102e06ba8a0c2f7227f20d489ec8e5108544ee1cf80530bda0f0289cc4e309ca3bfc89bc39f00a617b41e151358ca20882899c173035d44c608587ef8fa21fba897c2cb1ded44b64728820a25719443475129902e449e4738836a1d705dc004446d82ee0764875800980120a52233c46d0a66119a892c41f08d1448e45087e28fc31f84890c8e110d1447e37b82aca23b05e402985ed0349446e463911991c2203288bc5d30076063a88ac65b01460882889c3171ded44462f586f7055a005c0d4510f9dc6182c0ea820116951f763ee8865016a041c1d648b38f9622cc2d2510d8bce1bba885c66b10422394461510983e60b647808f070d9a17242f98610a20f3b0c882c0df1d91440e2b285948d231a442d48694a20305d402f81b0a1ff23e43ff4fa7a0720b0c7d350fd80b643aa87dc0a30a9921d646a8874a1f315f487bc4db0a3143d62be84bf0836122a879c57f219934ee1fa85189a7334e469d8518a10f1b5c36a9086a1e3195436050ef8ea61d442e150eda172059c09b802aa1d717d40d950e9873e13cc2f483c48cab1954329854ca1cf229430cc8ed1121185e30c85970c2d43962ae84e90286224c47187f6a1c7155c0a1858921c31fd486fc8ed11494376209843aa1b7108c24850d98b02146286bc16d143d435608b81248a1b144c2868788a1a715fc1e7841b097a122a868c74904220d1419a50cf8afa130c866c3cf091d432e3a48782a193106c23150c784c60cd2862c74f0df20ab2861c57b02621d040a990c18f1242fe40288ad120142f6097830a86630c74110831f0a990c7618e80a104410cbe198854b065d42ee32186688d4717cc32386a2a17304d40b346758cea1a142e146cb8272058a363c6cb0d8e427a85bc5750a3615442c550b58aa612c421d50b39e0a1b247814099812a02642a650b182e2062a857c0490179) (q (ReplayFast.packedGroup 6 0x205c3e3882322fa0832103c33f1dd205d48809153229e081c3e5514f867e3ba40ba9101229d1f7e47387dea2030bf4004833f1dc63ba40e388230f8e205c88091828f970cfc774817506621f2a004c009067e3ba48c4917d811245f28c4c2fd1dc617ec782859f067e3ba40ba8331038e083441187c7102e06b402f8ec904d63bf419f8ee902ea0bf40e383310b3e083441087c310863bc404f9158a2f71adc2e140099dc617ec782859f05fa3bc419f8ee902ea0cc40e3809f0012012c7619107011209ac1068efd10420e2c894c7c310860bda004c5a105fa08042f0833f1dc63ba40ba81c7013e05e40d48ef7059620ec7758ecb001203d400391288f970834046918280130cfc7718ee902ea0cc417e81c7013e167c2d0820d104620943e387cb102e20e400481aca2b70cfc7748175229f0cc41068643229d45661c582f6a2970e547695129852a44a40d6433f85fa071c04f8ef122b2456c0cc833f07163bdc77e883b05b20b2c7658f071dd603d4378817722963b8c14a88370f8e205c8bd81aea2973bc419f838b04b23bf219fc33f1dfa46248ca833f1dfa0cc417e81c704c2463c40a87c3105a0a2c361919721650cfe19f87c3102a0bf40e3918f229546660b985fb035d0cfe19882fd038e20b419f86c305150cfe8ca82fd22b606648ac833102f20cfc5ea8969232e3c0c85986d30cae3c0411085fd0b860a840f9835905d5465e17e915b033245640bc865104421a341a18ef6a32b025c04e9106867f0cfc41682fd22b6065c8ac8331038e0a2c85982630176441a8b5c0df1d850cfe17e915b033245640bc865104420cfc346515ba2b23bc4198809f02f246542f081a90096441c131825f1dfa0e2c8ad8bb10d8642cc328868d22d60cfe19f8ef6a2b70bf48ca81f31dc63bc419881c70716456a8cac2fd036a08028c9c13b066546460b98292a2b70a2c8ad918ea2d7005411051418bce1a32198cef10662179c7818ef704523ba42d4822302f208d4761809704420c4c77e916b1dd60c042f58f0705fa071c04f869507164502198c3311ded45ee2fd917aa31f05cc0d781ad0bf6017c78282631d9146362f9918b8d9a184234ac1770de20a4a198c22310763b2c198802d006a00f47618eff0d2a3c0c114916f1dd11a5622f8694a3130964771433184460cc4781823504523b0c774804b22df025c05d515591b6442647088c68663088c41d8ecb013e05e41988ec3009606a416c82cb1e0e3bac34a842908be3bfc8a891048d2b20ec765804b02f206a416c8f0722aa344c68a80c30d2a1e043b680988d2b0b6478382cb1dd61bc417e81c7013e1a54349864b1e0a1b9c78082010b921c3488488d911ce22e28aac4e309ca3bfc8a1c39f078b117c1e251058736175427283ac8663088c41d8ecb05fa071c04f8179044e3ba432883311e0e0b640d4916f22aa0884775830102ee03d406f8ec904c6096c7828ee30bf6450a41dc179009e0b5c0d443318dfa088c1138ee902f2194404f8d131a2a03fc41d81a905963bac46e8eff2312116c2248331013a44128c4c39f078a1a4c8c3c56d09f1461622d84490a99237607a86f104460e6c2ea84e522a20eb421480b30d261d5c46e483b844e3ba4111809f02f20054029915504423bfc77583010736175427281770de203d414b88350f861fa4432810d01660eb217ec09f02f20bf4111911d1dfe0e6c41d81a503460054016804b009e3b0c7658227046a3ba47818ef722aa194411082d91dd60d0c78386930baa13948c2483b85fa088c88e8eff0736027c2e285e70bd63c0c783823504523b0c7748ef7009620ec04b82d705963b2c77580c309ca00f48c2c42922a20eb217ec2fd1ded45fe4728834a2f70984782516d8a8e11a246ec70f021a1fbe3f788dca2cb20e44708824a2bf0994764515780d214628a2c39f0789443e0358518919317f431d47dd84ce3bf217ec2fd1e0e05e468987dd05ae3b2c77888c9009609140d2911d0bc23bfc78084e503d613ec5a748c99d86232488e8eff05fa3c1c2ea87dd05ae3b2c272809f05963bac37891450fba0b5c76582cb1dd603d417e8f070de205dc04f910ea2a303d4378817710ca44463e1910f906a0a52464c7dd05ae3b2c1658eeb01ea0bf478386f102ee027c11c82471dd23c0c3218089041a20943e5883905291f7617e8f07013e45a477f85d50fba17842f38f011e061b4c41d8ec308ce10dc5d982390fc63ba241dc179009609140d047e38c8605d488747dd85fa3c1c8b48eff0baa0e6c0bc81a3034e08e41228247005a013c7748ec31e063b2c0ba80890c8610dc272820d075a2084472886485fb05e42f582fd1dee0b6411c81a28fa3239c41742fd8bd605e441d8ef71dd2454478186430fc605d416c824522d23b0c77f8089086e17448c3409f813e0bf411187dd1e0e45443e847dd855e027c0bc9111034e013c765804b1d8600b417e822322d23bfc1cd91570baa3bdc11c82471dd23c0c4648089086e083489687dca2230bf48be82fd0446027c2f3917b1dd217847808f030da623242e282af22d23bfc8ab910f811210dc8c342fd813e0abc0bc81a30342179c0258f0322fe443a04fd15705fa0c041578179013e3bc48b28eeb22223c1c160915ea22305e4888515f9d96013c07c81a90b560ab204fcef1013e453e8a88f02813f) (ReplayFast.packedGroup 6 0x3bc40ee838b05ee20da17ec0091dba1f4417e8eea851f45fc40441af8fba3bf43e88eeb06063ba40d7825b1d9245ac3ee8efd0fa23bac1818ee9035e09740be8ef70602002476e914d047e43a478190b30c7a174c119828f1016203447388e1105e231c334875711760a2c1c48352851f002476e87c300123b743ee8efd0fa23bac1818ee902fa0c048a68f030466174c77b90e90c7a06bc12e90b3047e05c41e28189118a0abc473882f05160e241a641af8fba3bf43e88eeb06063ba40be8ef70602002476e81711dc607241478ec904c63c142fd81af102a239446188090b3a3b0c8a690e91e0618f42e98233078916760048edd04623bfc778428f80123b7477181c90fa23bac3ee8efd1dee0c0c774830102e2031c02f8275035a195c40a881711ca239c40487c50faa20dc14790e91d8600dc043818b0b3a0042874c17d012e08fc11047d582fa002476e82310faa025c7614eff8fa23bac0048edd0562072c41b47dd8fba22ee00487c31db91f763e88eeb00123b740b887dd1dc6096413382651dd23c14764822510462094470880d11750f163e88eeb00123b7441b82b91e0e0adc7658171031600b401f83c51dfe3c0c85990e9085219aa3eec7d11dd6002476e914f05fa440477480091dba20dc0d888091d92239413587dca29f44047748009044a3b72889c77d1e0d44060048edd02fa098478285fb226620544728809220208c41198ec31dee3c0c189914ca2031f4477580091dba22ee17e883780123b740b88187031200b401f803b006e174c2eb8eff1d963b0c7818f0708be43a23e8c7d11dc620dc8af88bb230620244728821102a3bc40048edd03ba05c48c781af035a3ba42cf91008fa31f4477e883722be22ec8c1880911ca20840048edd02e209641338265229e3ba245dc8bb1ded1f46778838b106e457c0048edd03ba05fc0b891131dd2096c12e8ec901be3b0c8a68f032166174c119828b0fa206228a6c651012e090c11051139de20e2c41b915f00123b740ee822523060bde40588e7108a0bda3e8c7d1101520de41b9112a27317ec89c48379dee002476e8225060205c46898d1506360c6441b918310122394410914d22ce3b0c78191110496030241bc0091dba089477881dd02e2344c68a82af057a0afc7658f07106e46240c5880911ca20848a6916704163b0c781863d2222092c8cac77d0bc61a4a8c4c0091dba344c68a9194a3073bdc77880091dba07748c19188818b02842a640c18182005406251958bb2174c77f8f0300a24614874518980123b740b88189030e175c41b8f06a307002476e8171059e0b347838ecb0bae00ec0c6517d8eee0d4a8b8c80b11ce211417d515f9de2002476e82bd057e3b2c8a98f06a2b70144092515382fe454a8a7cf051d92208e323914e8363017c0b888230362165c2cf8189225e453a411c171102a205c47288e71012208c0c48599229d454e07c82d5223d453e046820ca297159427c513d8c721cda89cc171039606ba1d6c39b086e0eb289ac54d0132112c061512fa25a2022435c8a110d544a68c08808a2231134230854ca21b0f44206510788ba1532336c6430cd93c061e9802a91bf0e6c27283aa91af202c3e8828a917705fc0048edd044608c411282331d863ba47818097226920de0048edd005a00fc01d8eff1d9613cc07c8118878b178c0048edd005a00fc01d80371dfe3b2c761839f09e60f123eecf050bf6191c8a747d580123b74111822504423ba23e1c1dd1de10cfe02884f302310cc669d863a85fb0ac4778400d80a243a2004cef705fa003400481f31e023bc419f8ee902ea0cc40e38247048a3c0c76186430da6022410688210f8620b4145838b01be457c77e400d80120cfc7748179001a190c3238f031e0a179c3ea81a9009609a488347d5801a167c77b82cb106e3baa04fc7d511bd003617e800903e63c0400685f31e0a3bc419f8ee902ea0cc40e38179013e099c1348efd1d92441c1c5808d009608340d488210bce1f0c781882d0da60a2a04fc2fd001207cc780800d0be63c143ee82fd1de20cfc77481750662071c04f838b225e082c17b913d1041003677b88bb0596003477548bb9de222ec77e838b1dee0cc404f914b176120de19f8ee902ea027c16b82d91d963c1c07a86f1222220da45dc0091dee0ba477582fd03e63c04198809f02f200341328267220e3c1402586cd035244345dd400d85fa00240f98f01067e3ba40ba833105ae0b647658f070de2172441b87c3104222c4106800d0b4920de17e800903e63c042e481c7013e22dc46b86150e1a0f7489c47cb91c222ea3e3c64b0d190d3e09e813b0055081e1b3832e80130cfc7718ee902ea0bf40e382010bc200241038eeb035e205c3e38823106e3bdc1a7833f1dd205d4198809f02f220ec76580f5052a168c378820d1e0e022416c91711d850d3e19f8ee922fa456a103c2fd038e3bc477182071dfa027c1c5833f1dd205d400481af22522052103c2fd040217840bc8207069e3bdc16581a904d6012c883434f840e0bf410085e10662027c1a787cb1ded453e0ba8815104206c4880c00704191f2e165836b17610d3e19f8ee9066205e41c48ef705960c440d4834f0096014c3bb8ec31dfe3c0c85985d10fc5081e004833f1dc63ba40ba82fd038e081c0d7833f1dd23c1432381750662))) (q (ReplayFast.packedGroup 6 0x2d1c1ae914f169e13642ae8107232e2d443d78b551dba459c4798503115a225c275514f8a9e2d141ae812f0e821bf438f8b550ac63b7447488f9109a42f414682ed22260e0456251138ac6453a86fc54f168a28bc09787410af21bf486f8b4f0e3e2d542b1916b158a0d84889516b8ac605a409180ff2341457e45687fb0289437e2a78b45145e3edc5a187410dfa1574083915f115a23cc86f87b116a9437e517855d0eb93ede2a78b45145e1d042bc86fd0e421c9c5aa8b4f0ab63edc5a387bd21be2d428afc4d9112e13ac28d91a49f6f1c9c5a784d90a9e2d143908b550ab61c9409787411f6e1bf44aa835d1dba459c47488f30a0623e4456884d112e0c2c275828d01fe049416f80450349153e8c78ac522d62d1c2a78b4f22be28ba8e7d0b7236b0e3445588ad10bd45ae51791a5236a45ac8e6c0ff0245472e45191c991f223da8b5c54f22d62d3a8dac54f169e1bf40b68b510a36157426c90b7114a23b444884eb020e0d948df8b42a2d7157426c86fd22d5463e5a6918f0a9e2d3c37e91b5168647161bb91bf85320bb28daca2f020e465a5a6c3770b061b2a5a5c8a3216d153e2bc86fd0e3e2d5439d8b4d0a9e15ac2b28b4b16a21d7447588ed114a12c42c64b4d8e3e2d5439d85790dfa46d40958139158a28bc2b18b4d229e2d1c3de91c516a146d68df8b4d8e3e2d548da8b510aaa1cec7db86fd145e1d7447588ed1002229447d8dab169946fe8df871f16aa46d45a8873b0af21bf48e251c7843a170a8e2c55509b61d7447588f311da22b445287fb0b1a162c28f8b4902d228bc56284b1025a2d2c0a280ff0fa946fe38f8b55236a2d442aa87230e2a136c2bc8fb70dfa25544ab8b471dba46cc4758ac511da160c1bb88a50a32162c28f8b4907a243bc2e1854d0cb60cd28dac71f16aa1bf42be8a2f0f7a2d1c8df91b5158a470e1bb86caa37f158c0b58ac5025a453e1af914ea37b070417951a1828a46843fd4fb7a37a3edc5a7871f0e4e0e541ab51bd9f6e2d3c38f8b550dfa46f42c1857d0b022b145a88b570aaa1cec8d9875d168e23ac47988ed115a22943fd91bf145d47061b582eca37f15f45a88583158a15cc29791b90f762d4a8decfb7169e1c7c5aa87270dfa28bc1ab83550ac61e945ab873b0f7a2d443ae88eb237723b440088a511f62d362bc858d0b16124c28285030a3e1e243c38b4906b21a5c3658ac5025a053c063847121e62d328dcc4db025a05142c680ff096a12bc27b8b49075e2d2a8dbc78911ee23e442d838ca36b2d1c8d98b510f722d4c1448b46a3670d7c2bd91b18aaa3b748b388eb0a0623b4452858aa35f0e0417651ad879e10328d5c8ed11d546a62bd835b026205428d3c8ef112613aa8c1c8a5216d3ede8c18fb7234b1ef45a851a3912e468645688f30eb9467e1f8889110e323b44384fb7a30628bc2ae84d90dfa146c7db84eb020e2d0c390833b16aa2d1439f919d8eba3fe485b4fb78a363edc5ab8a2f0aba224447688a50af2162a8cdc0ff21d1224e4718892a32b0e5409151839f6e2d5c5178b4722be2b142c18a2f1f6e2d5c5a3915f158a460c1bb86cb232a0d5c16782eca32b28bc7db8b5722be2b1437e8721232a2d0a8afc35f22bd465e2ae9188a32b041c2ae9189231f05ac5a8518989b245aa8c1c3530e420d328b5c51b09d6439c85b51678af21cec76e878911d623b447d515f8af2157426c86fd025a453c5aa87211686041c0a287f50fee23b447188011126054428284eaa29f15e439d91139dba23ac476880111f6440e0a885130f113ede7db87a316a13ede3d287731f6e2d52880c4eb1126238c3fb8144a1d305a409150df8a3642ce3ae858b1ff3437c4754fb78aaa1bf43ab8fb711da23ac76e875d16ae1cfc5a2837905da0a641ab4fe989b61c8c32a85c29f6f229485b8b4f0e4e0d5a783c6fd0eb93c16389871d0b85205640a8a2e900b22b440248158af604b42ab812301fe05143fa88ed1002229485b858b169e141440a8f0386b2054277fc12301fe045c5a7855d0f5e2d4485b8efda1c20512778c8ed0fe93ba61be82ec9dc70e343ff88f910b53b7639d875c9d970b9439b8ec3808a17840d24d13828a22ee3ff883591f21fca40ac117168e04544aa81a1102a20d46cd8fb506ae0d343658799158a0d7c5ab4835822e04544aa81a1145e2d1c40a8b430aae136c2ba80ff106a3f846d38357069a15b43a487731fd20ae47ec83190a9a10443658ac5025a0d7c0a28b570fea1e6c3cb86bf11da2d4c28c8697169a22241e384a308e920d608b8b43022a044426d895512ae0afc09382ed05e2018c01588351b563fdc3e2911f0dee1c8c27885c321de20de09e84250a9920d603184db06ae0d3418c856d0e3e1d2427a8dc10e6e153428c87c50806108c1ed481596863f8c7f58fb7057e0d5c38f8ff8901b15f488147dd826e058a0c5c03f03151f562b583af09ed1f163038518878b16e42de80fb055906be3e88eeb00123b740b88d131a2a06bc1e28223044a08cc1188ee91e063b0c77b817d0ca2453404b831d063e44443e18ecb00760adc07a88bb0f8a063440488e5106a0a5c37891951e0d1f1668a8d1300123b741e282331e0608947748ef7044605f4328831d04623b0c8a6831f222217142eb91130d251f0e02480c28b3b08542e143c585fa1f7477e80091dba) (q (ReplayFast.packedGroup 6 0x158c5e5851d17a649a445288ed11d63b745ec482197a615d45e5851d09b249445eb856312ca1b0c2c588a3114a23e4476884d11321fd4475926d06a62f04097873f0a5a05143ae875f028e03fc08386fd0e0a1904045842f176219ac46182e311ca0a34410820d061d49b693692738f422f62938c73b24df158c3ae526da4a22f5c5e5926d0e1248445d8526da4a22f5c39d8bd30a3a158c859c5752165469e3ae8107234d49ae2b18ac4a4d315d42c552678afa16542658bcd018202bc79052658836159c25f8462a1bf136439d85790f12437c47d88f911da223c474889b09ce1d6429683a5085a197c20884631799498e47688eb0eb9498608b8122a4bf127491f4b4f82f22d3a92ec0ff23e9496e3a387450b85496629b854b0f05495e4718872a4a313d41419250a4ab22bc8f287fd90c61ff2929c6b1219923de47c857911ee1e2241cc8e1107149463d69232a49f04948a98736a49b155c3a0924b825e0d84881d103249314142818fa2a48b160c9225247814e10fa922c38702c5490e443886ea48307a407850cd8b06036486644e989b213a22ffc5190bfe18ea91fc3c907dd46c62b091b0a47b03fc91dc16f024548e62ff8518a46f0e9c1f35235820e0512919cbd524630a1c27a51019dfe0492562c10722011f3e00888a10f9d1cb63968ac4a45f0bd41c6522d8bb6170a781c57b1e0548ae1af838ca45304f420f854ca44f0dd47f14f038a263c0c176522589b203fc2755223914a23b43fa8146a44301240904897915a225a3f3c8630fcd221e47c8886a43f010405d51c38afa05ac8e1521d8a56148c0a2521b857605128c3c4db230d47ce26d91f28fab136c3ea5219850e2f52469c8d511a5485e057814a89f3136c2b6872d09f148560958144a3bf136c38f856d23e5461e38f9186958b136c2b68ac4a3bb096c17851d3898a43ca8e5c67f0ade1e0a771c57b1dc5471e26d8ac4a3770d847d1c5791f4546de2bc91b6a373160c09c8166a36302bc0a150c18836153285ac54908d5423e1fd8518968715d42aa873b168540ce3fd88ad11e53e8e86081509dff03fc0a24ecb8a6e14bc0b1484f91da213a761c4d9074e139a5abc09300552186431886096ab23fc445c8d511152d4e85a8b518a52051a5a2c0af1e512d0e3c491cb0b151b2e2c1837f0d952b1608b84f892af43bc4ab45878a3e12d42c34a2f89be15324abc37506660cd415391c692ab180431d454f878e0fba27ac4f5145e46c45ab85790a9e25543de87bb0f622d445a98b550aae1cec4ab8393072a05a4562812d0976163445188a511f223b486f87f511d60d845a282ed0e6e0a645a181450eba0b041619029169f17840d1495789ea1ec45aa87bd16a228bc4ab8ac5025a155c8d88b570a9e25540938123008603fc41a8b45241e2d3c14c8dc11b4e2d0c0d082bf1b3520d6096873b06c2051441a90de969f46c45ab873b0aae05148dd87f492af13d44aa89570246049c5a4c0430fb92d1e0a2883511ed0da62c183688fbb160c1b687dd00c205923eec58306da453c3ee81350055205628f84b70b110da61b486ca8fff0a3417644f5968e28bc8d88b570a9e255439b8815158a0d7c09684f516aa1cec2b1911321be23e442d87f3071a051407f82c1024a2d0c765829906a63b0c17344f5825a46c45ab835f0af21ebc3d68b5116a6155c27a8b450e82437c88188f90a361fcc4518b4f0ada46e227ad1b116ae15e41af812d0f5e2d442ab87ad16a6153c4aa837505da0a645a18eff0eee1de418b84f5114623e43ff88f702a2054c28980c70f1a1a5c13944f58a9e1cdc8d88b570af242dc2c68b4f096a1b5426d84f516923a4469d48ab90b6217c47c88ad0ffe22ac8ee81509dff423c83a82c1057e3e8c8ef9032902b153c39b8815168e46c45ab895512ae05ac5a88eff0f821bb431986270c362d2425b91d3168a0d4c1ae83812115474e2c18377027243bc17682f102ce0a641ab825b06693bfe5a387ad23a520565a38a2f23622d5c40a8b550e76158c77f8ac506be04b486f88f90fe6484e8e68144a297136c8a54eff968e20548d88b570b06470c5a2835306ba0e047f548158f5e2d4477f88151589201e4318806a4230a64907c37505d9483647c884d0616482e14691ae9dff28bc2c191c3168a04bc2a78955024e048c77f804316860d340d092099fc23fdc15f8fb4a40f0e343a0813110b623e486f520590b6217c47c88ad0ffe22ac0a885250b15477e02781a09dc73b8c0a848db91c2236a8d8d1df236145ae8b587fea4071d343a585c2a403137c3a586faa3ff136c27d51fd8b021d3c1bf8796a3f3136c8fc51fb878e14628fcc56b09f147de83b82bd206d47d626d84f8a3e70ebc27a51f18aaa15d445188e90b1a1b543af51ef8bb61a328f6c0a7028d47ae3308760a3d3136c27a51e7915a22aa8f2c12f0289478e3058736a3c30f4c28c51d385122d4a2a7d1d3168e153c5ab91df85121e845a951dd8a0a162a8edc38305d93ba614c8ee8a3b31c5439191d78d6a1aec2e151d58e2e1c942e1510189b244028e9c54f0f4a2d5a8e8c299065d46c63d28b46a34b0e2c7f051a18e7e1d728c7c2990665440e2bc9102a2d723e445150df8af2437a8a7c58306da058a881c58b114623e486fc7ff11ee440a7dbc5792361153e517854f168a1bf47db8b4321be) (ReplayFast.packedGroup 6 0x44f2980d25707d14bfe38f91e8a5fb0e1417652fb8a8e11aa97cc1bd0c114bde39183b523d14bd61c28796a5e7031c0b352f1887e22043fc52ef8c7218bc1e052ed9116200a975c459017d489637e9224a5d31cec3c352e7808e010423346318c624512972c04901754b8e20e85c2a5c30e0495352df853a1bea96ec5270f0d4b6e2958788a5b3086c19a4f5d97aa2f342598a4b17aa2f5c5e680c10d2202bc3308f5ca4bb1bf492e52d7883e119296ac3c908ed4b4e02383bea5a3178c34652cf883a1532966c09301854b2e480880502a94b26358848ca1cf439c273476d8eda1532963c8a321fe053a962c4e90c32229493452c3874e13a421c889591022252960c69b0f322f6295fc8a50b114af639d8788a57718d439b52b9a43a1d7295bc29b01f94ad620d8488a567104c23b52b18a5211da957c5cd21614a661ac836125314ab62ef83c0a5334a645e052ab8ac64682954c1b504e94a9e0da82f0a54b06ec17852a3812e030a950c6610db14a7e02985ed03514a762098474a5370b440f982eea53306d4175c29905d547ae2ab86fd0e3e47ac5eb52058e6e0e9430583e6a3c347a48cec0510781462638f8736a2a31fcc0a251178e4606a410150e5875e439287ec1b505d543b6222854c8a5b104420d852d179e222c34d8474a1cb18e420750e3879e101a86bc043008e13da861c0650a313fa61dc91e8958b259c4b4878b06b2234247cc65f0eb123b639a840323d1239e2b583af23e6119c23285e3083a1a322c5c7570b15237615a88dc91cb1c547f448e38aba2b12470c555233920d62b1883491b315d490248ab8aea22aa46ac2b522a123462c190ec919f136487248cd8aea438a462c55123111f8e11787e291830d8486148158aea20520c5c5d9031522c62c191e0875b17441d6429182ee0a42456c1db21f9218e0b891168b1f05ac86b41538af6054a0d6c173035915de2ba858e852b05dc14a429382ee0a4a14bc177052d08360ba820c841305d4104420f82ea083a105c17504150ea61cd83a887570e6c1d5418982e206220c7c171031d11de2bb847689d7136427544e789b2139a276c4d909d916362ba858c8f1315e43c441578af6055a0a7c57b029d05562bd81548f1715e43c547878af21e1a3c7c5790f1d11f62bb847c88f715dc23d44758aee11d223cc57708f106360b8818c830f05c40c3485590c6215244cc8ad11311fee45687fa90ef22b443b47c991c21f223f5c8e10fd5211e47088469143239c46c486791ce219a405c8e71015220e47388c491032354441483f91c620fa43dc8ed10f521f6476888090b323e443e484d91f221323e9c8590fa5227e42c88d0913b2164460486d90b221b220cc8a108311f6645087d89093233c42447ed919e1fb22d2c8e50b49226e47288cc8b4b22c42d2452d913a14b244cc89f0a5921f644c852c90f7226c296441990f6106243cc87908311f4e43e841880231f4c00847c98f9200428ddc741026246ea929c5f5036705cc0d945878aea161a0a8c57b02a116262ba8588a3e715ac8f9478d8af21e3288fc4c524a5441601e9104904705d441150db82fe447a862c57f21b53bae0bf90c4835305e40d441a782f2069a1dec39f07790f0e1cf83c28df7137c37d431d82fa0c7207ec4e101f9068e0bc81a2834b05e40d241a182f206822cac57d0b2913f626d84fc89ef136c27b44278746109a1dfc39f077d0f061cf83c0891715fc24543db87420f6a110c17d044112362bf848c891315fc244448f8afe123a248c57f09211e5e2c087968fa31f4477542ad82fe0ab20b2c58302c905862c1816082c7160c0b1529786ee46e28a6c17d229944560be9114a173160c85c52958c661cda949c38102cf160c0b3529187a21462947c41308714a3620d846891d7070430444fb89f61fd426d923311d62f3a919c57f079e1462475cbd309f649445eb85750ac612942c688a511da23ac2c58bd90f4248ca2c5c7850e761f043ae863324d513ee3fa84db24a2162c5d88727022e13ec88e928b85ca0b9c14c8352a51301bc943c7372507182c1f8458ba4a22f5c5e98bcb0ac61fd426d84f52506162c0b752858c1a0fba439c2c1058640a22c5c51f0aea162c45388e310e6229447688eb0b060a1c28c8bd5078e12dc03887a107de2f64305927b8e7649ea941d251055e0d5c3fa84db1b56048c0938519022a019404152818e762f6293fc3fd0a3149f61bb82eca4f73c1c39b5279a4222f02438c70910e11fd63fa87b92465468e39d857909b2158c3ac88eb234623b427588fb0a061e1a93bc57d0ace131c2ca51a38e76158c8d1526f8afa1a5c34d8bcf079e130c24485330b291fd63fa9232a213158c4b247f597a649445eb8bd10fea146c2b185750b16229447688eb0c661e845ec873b24d649ba434d10910d149ae37e8736a433158c8f251a78e1249aa3facbd109ea1fd43dc9218912323cc442c8ad110921c626c8563234d20861e490dd07d221c444047f597a62f2c28e925117ae158c27a882117aa183493484b5114a229c47688e30fea23ac4398891178204bc39f81450eba139403883f0912349445eb882111221c245d88ee90f811b2e2b186cb02462b7493ac0ff12cb04b40a24891a4a22f5c5e58bd30ac6147493488a511da224426c84eb020e2ec47748964a4db178431d496597ae)))) (q (q (ReplayFast.packedGroup 6 0x2f5c86f8a4b0fea03fc27d81130af62f3c3188bcb077e2f345eb852d09f6223c3dc8bd4911f0e9c36186610d223fea318c4c301020f3c2048631081915ee525812d179a14b4209888f0af64a0628e92751795223e24d8bcc8af715ec2ac84d909f64c645e583a7258613a4330888f17aa21643d39280a63314b493a529989ce225422050df9eba14b45e68bd114961fd4094808100f603045e583bf015e0e9c7914f5d89f61ebc29684fb24ee2f2c5e8851d17ae23e47ae8add21be4a2c5d88709149621c429588e2a517259c4b4810f0226292c01587f524f301d409350df8a5a3e8e09b80cd02c13d765e88bd70a5a13ec93b8bcb0a3a292c3fa812d234e2ec47ae87a317b13d7627d852d0ace165425f8bcf019649dc5e583c909962f54249869b08f64a64446880702a53c0e38481071f5523e6296812291cf1fcc87f888710ef4c640a746cb87ae035c87a452d89f61ebc27d87b909f605ac56e8a4b025a2f5c93c8bd90e762f54296856509b6158c2be85931eba43e41e386cb1e0e23cc43b87fb028e051405380ff11ce13dc0928bcb074a0eec03790c309720fa447c80828d9713ec2b291f523d247cc08b811507722f2c5d88357035212e481b909d057e41da296c4fb0f721b2c37e8bd709f6292c3fa8bd10ac605ac56e812d24f22f6439d852d024a03fc47c91a709d62ec444782d5253243fc8e48f030f1123e627d8a4b02d62b7409685050a063e8c1ac92a68a5b13ec0b58add149604b45eb8bd10fea1b2c93c8bd917aa020403d8bcb0a3a12e48d38bb10e4a0f0c2c985910a592156185885511e914b627d8a4b0fea05ac56e812d17ae2f448d38bb125321cec5ea86cb0dfa13642b1857b1eba437c289850f02a214b44008463235623e293cc7a309f51b2e36580ff17ae13ec52587f517a205ac56e812d0e6e18e45e5851d234e2ec43d18bd9106a49e2365cbd709f6292c3fa8bd102d62b74096812501022f2c28e91a717621cdc0fb928a89f713ec3d686caa573259493dd0e124d149d60408126a4e7479c934521781963d92872c5df04052f4e04980ba8d971b2c5eb47d38e9e1e5a365cbd30aaa1b2c5e5851f24d222948d587d309f618d43d0927b17b11b2e3e9808109f62f4c2aa86cb21ca292c5e6812501fe485c3fd88f324e507fe0da81fea3f70f3c24444fb8d964ae427d9251022a15b438f91e923f64bbc39b51fb97aa2f4c3658a4b0aae4cac5e58587114e495c25a851f09f615b438f91e9074a136c93a8add265a47ea93acbd517a64ae4525855726562f2c2c388a51de249d28fdc583024e01bc8fd83e8a65b1b2c95c811509f61cb42b6871f23d20ee40d48bd517a6292c2ab932b1796161c4539257114a3bc425a851f074a494407f84db023e259456e85830406182c8fd83e6a6571b2c27d871f227a494295cc6cb230e13ea8f5c0810249445e77891ab25712f06293843e89f72f4c5ea8bd70aaa1b2c3e091eb022e292c1ab84fb222e2f2c2c388a51de2292c07f8145243204ac0968bc115ba1d3c1bf91fd218e059a88bc115022e18e40409117227947ae0918bd517a62f5c2aa8a4b26562f2c2c388a5235621f425a86cb265a2f3433091eb23fe0e940578440a65b2f545e98bd70aaa292c9958bcb0b0e22948d587c10b021b2c26d896712d215ac8fc86fd25562f040b791fd0272146430188e4a65713ec5e98bd517ae155436587d5227a2f3425791eb11e6479c2c6532980ea0492993c04d077d4c962a48468a6470f2494e532187861794234530382ce4b2606680d300554856260841b25911b2e36587ad24294b0697d8782a4d71d241a18782a19313048645215a42a2f5a8bcc5a522f1498e3208858a42b2f4c3658bd10fa618d43d08bd90e7642dc452855124d6498a562c1b700d91f4e27d8a4a8d971b2c5628bd326062f2c5ea8bd10aa2259c4b48587114a3bc409180ff14961fd44b28add024e01d402187d301b2058409b80f700551b2e5e9930317962f545628bd717a215442c388a51de2292c09180ff24322f0436587c0958b2f449818bcb17a6146c5ea84b50aa21624452932101fe047c5258ef11146221c562896515ba4b0407f838101b248540b352c197a62f2c5ea84b509aa2f3c0d783c92582038c23d5109854e1bea562cbd117a615449818bcb17aa12d428d8589114a186499080ff09d6292c7788bd724321c245e08bb10f82044c8848add02720dfc0b3814b01b2034c0748ac5179d4c8652587f5024a05bc03a807b2646259c4b493210fa72f4c9818bcb17aa12d45e8851b0aa21624451888712ce25a45e783c9258211ec06387d2a647292c3fa896712d20494037807b00ea05bc5628bcf264303643e9c38111a100463e98010958b2f4c5ea8bd714964c0c5e584b517a2146c2a88589114e495c45291ab11464724443896712d20f241f7860b24d64aac5e0932117b21cec986869b018e2b12990c37f23fa234434b80c708f54c7e31785c2a63b17b48a2531b911622a298cc51108ed4c5e24b929ca62b0e94205530397a62f4452587f50102154428d9269114a186409280ff260613aa989c69b262311ec23c8511261f14a40a7530da392221c39d869b0f0e143c23d530b8c961a3a984c8b711361a82983c3a523d14c162a38782a33f0e9c2ac919f09d149ce2c59272a1cb132487253038dfa) (q (ReplayFast.packedGroup 6 0x228c45790ff0fce054c078830300de38f49f8c2d102494efe2c0857d174e2db45d08bd78e4e4efa5b6c51b17ad23de12281910a7e14f42c088f727e22dda47bc245032214fc29e857d11ee4fc45b848f7848a09240c8819d033605e42bf853f0a7a14ec2be88f706b20cd45b68959094a0bb4178829b053a07040df85c30056197404980b70d4e134c6b348f78afe14fc29e88f70a26055487f88a327e64fc45b653f38a0612942bb48f78afe4fcc5b684a527ea2dd42aa873b11ee16329fac53d0a5e1c843c153f38a7e14f49f853eb848a064429f853d0b064fac56493f185320cda9f6c50f0f114fae2c181910afa2b442bf8acd094a4fc251dc245032214fc29e858301ce4fb499a93eb14764fc650b85830afa2b44097855727df488c2c64a3b8afe16042be80cb17322e549268a3aa7db4fa49ef53eb8afe160c56480cb16d94fa62be858302dd4f9e1228e1aa7cb018406d53e3886244129f0ceb504ce382a9efcd27048a36aa9eec647055e088c2be8583011208340b7882522324f6c6cd82d702454f6e01b8186a7b316042be93d78d861f029ead12f041936f62be858302de36f272dcde51cb607846e853d3857a40fa6f2c1dd03d6379288dc5d327a2446c33553d1806e42c22cbc5970b3e19aa9e7c08904194f361e4849d08ed4f2e4ee89db00554f260b68122a78f036494b538980824e229e2c64b0d154bfe2b692fe8d531aa41ea8488a78715ac20d84c10cf60ee423153c18806177c02383c2a77f045c8fc93afa75e47fa94cc51d25314ef628f849d0b114eee07b809b00554e0628f9380a773147c2bb53b78a0214442c4916b02a14ed6251869b27661e1c281850f0b124c6c23a53b391fe240444591e708ea14042c451b58aae46d493453b18c5e1cda8c8c6f123214ebe39b8125275b011c2ef84030781421684286d32105401632885e7047a1a3a779d0070da64012772c23b0096030a76fcee5205a403c0eb8ede9dcb3bcc0e581e31dc93bce77981cd20914eae46988a8a75315b42b79144a74f006401280ba9daf07840ea81ed1dad4e9600b80bca747417c1129038a74340e41188f52a72b4e849ca8f3f045a3cca9cac22f27294e867aa903b045641829cfc0270036030a9cec5e703494e6e0b48162a73317ac0d15397a06e08c47a85395846e405295fc04b0341457e04c92e4a0d73bc495f5045a03208a48224f9b9e6e08d48224841858e457c4204f97804604627c3cf971f36409c1608f869f370afc15e8f9a9f2f41ac7cb82c320354e4e11382251e5d3cee79d823120214e462f381a28297012408c4141828214940a5538f88f214842c4538d8aa612bc2c4538b809a4e2604980bc96a7229443e8ef10aae2d4a9c3c25b03f94e1604b80bca707013c02984f6a70315542c4537f8a4e11d29bec5350a6e0cd2211c42300554dee246854902cd4de6024804d09ed4dde2ed81fca677012c99d53758c264dce44e8812a6e321f495f533d8e824cf29b7c54708c54db609a8162a6d71c2446246b38d660ea29b4c13501f94d9e24184d2a6cb010405e5363892e104c23c4b5196a210fa9b0c211065d4d7e1b88164a6bb0cf499a53598cc24d629adc0af0ac2051a9acc73f0ebd4d5e213854ca53315641d392989133226447953558442098c9a9c74d0f2d4d46333875ea69f1a0412b534ba69608941188f3ea6974d2c80a534d844a08cc830534b844e3cca7a1c22504623d0a9a4c04f268f17ac0d4534580a245129a1c52324d14d061fc8518a67f4cfc245519f8956467a99fc26b09114cf647b8588a677179c12481a8a6730e9c2745337a3ce162299ac3672667084419a53318432170a997c12f0ac6051a996cf0901d23b12995c4bb0b1925962ab8964a63304bc0a348f791ee228a987c7fb10a54c367789182a60f15bc33f8462919b12c405788cca58718cc2034f5d8aba3d7485b528b854e0a64397528190ce2112937c04b0175499e04e802a90f322cc43c51a381b212428a0c73b10e1437e32891409ebb2294778896497b30e8c2a64bd78aa216225eac70923412f461b291be979f06fc0154bcd82620d843a091029797179c5d8c04b03512b760da81fa9497178c4b4c64b0b85259e0b388f984d20bc2467c0cb261e11e2447c21d06691fd6065814e8d7344841d446b390da204a296c6b90d66170a27dc5e5078113ae1d38107119d132e27d87af0995033e09b80cf02c1132e27588f91496045c29684fb0aca0d5c265926717a9132e27588f9022e2f5c1ab84cb179a14b436186610d223fca265c4fb0f5e2f5c27588f91496158c27d852d101a12fc5e784cb17aa49dc5e58115022203fc2b2849312ce25a43d18bd90e761fd456e8127111e21bc4748bb11e0e4c1a5d8c06f0d360f241f583e90c1a140c27a878700ea23fc015888b026e11ec0638160911f1a6c39d91c9261a1e2c063835902c91fd62b1812d01964c348a84631825a05422bdc3db0a3113ae27d87af1eba2f345e8852d17ae15ec56e8a4b0fea048c07f863117624a0427546318fea2f442ac928b024e04dc037808102c22f2c05784ad019e14741d38821179d15ee5eb8f5d179a2f4429684fb21be03fc525857b17621c24275851d17961e8c3dc8bd917aa49bc33091a289d71c242ac84fb10e213ac39d889317b223bc3d387610cc22f522bdcbd11eba) (ReplayFast.packedGroup 6 0x349e1ac82130322349c2bf858304b64f940fc4d278016023c0c880a704ae06d46934d2b8d9a0a2a693c1fb0db609d268fc1b503f1346e0dc81fa9a2b147c6354d038aaa2f3267bc5810afa1dbc3e04cf38e76440a677c08f19a315f42c1816f1b5528ee2a88bcc91830d845c3408f9182023c16582ed10630994177408f9182023c1a3800b10623764135825f1bda4f746e44831811e20c41c58dd090630d1c1a0834b011e230400580a7147620c46e4825127ba37b436d8adc9063088c12d82631b8a37b49ec85fb051620c4658c81922653296378883905292e5e1ac82ec947716042be8583170a2b2c5c38b8116d228d42b1873f249523061a386a500150c1602d93be811f023c074800a811f0d1c047857d0b0605bc67b408f8016029c0c0808f0cbe0d1c128821306091a962be858301be05bc6a443058afe15f42c180df02de4f946a4429386060a4a047c3470afa160c047830502de36e2182c2411949023e005818106960d1c05385810afa160c102825127ba03b46de816f1b661b7c3e0400b84460abc5cb800b068e0d2c182808f049608fc3528809225a28ec4608d1b1c5e3a442b98d6d0362208c9f048c18446092c352881311962024896823f194a190c106808d27b202142e9866b085202f40098041118233ba652c57d0b06329251dc57d0b0628ec652c16f1b4128ee15786a5101620bc404912d0b0215f451d8573194a342251dca3b0b0215f46ac8ca587164f5c14546a582e2062c0c38189007617342eb86a494770abc0d8857f0b02226c411863d0b32190c0c48eb51c16202c302882f0d82397c361915c918315fc2c1808501b5226e046820c860b2e5c111800b068e0c1404745c58afa160c0b78dac860b0abc0188187101246042bf857d0b06038c0b78d490126036c02b8067035a3672047c57d0b0605bc693400b91822e5c005808f055e088c0188187101246042e283048bf3016c0d945c581c635741318e7e860b05c4127824d060a39fc36d85c501c635a44568d508b8b03bc2e286df1ce517162c1857f0126036c02b864b0b0215f436085f10366381422c9366860b0c141348e7e860b39fc2bf85810c96181436086df01c603bc6b3408f80162304047824f049a0c1473f45738afe160c2b943059a1a15fc2c183050b8a15ce04993e4860b15fc2be84590dbe134a047c00b172e088c157808f0486350436d8d3d0b9a06244049181060a097469543058bea06cc02f82631a41023e0058b9704460abc182880b105e023a182c1890ba639ea047c223011e0a2c361857f0b0239ec73f86d30cae1b042fe8e76811f15cc73f82611cd5002e5cb857f0b0634dc0058097011e0c1406d80611a190c161578b971a6e4d14111800b0486023c182828b0bf215cc44d43058d920c1468d489b9bfa096473546a58ba6364a2fcce7b1aba174c9fa9129031117166ae80e71ce50c162bf857d0d861b24366830509aa101475545738716393a182c6cf0d923a8a047c223012e0abc0188187101246042bf858301c6357406d825b00ae4faa005cb971a6e2304111824f0b8a20244089181225a226c435800b011e0c142bf85830bf2038c0778d670126036c02b8067277e3812266c64704190c16037857f0a2e15f4204840b08b21ba4269408f844639bc01f85d90cbe023c111857307521a9436784cd08b20c12352c2230ae615fc2be85f9060a128425b8cd10d0632c22fcc57f0afa116426743058afe160c18245738afe15f42c18429099e0c142bf857d0962126c2568ca4899b15fc2be85830d861b3c26683059c4e34543238823041a359c04293e4811f39bc1ee83ab075213642ac84290ae6386c3238823041608340038091011e4efc2fc86cf087e21fc42c83051cd635741328dfc8bf315cc28b85f9092628ec20345f9887e21fc44388590e821a9435085f908ed28ee2bf857d0962126c51d863719a1002e2e282af009a117c2f283c107ba347c9ba800a8b8b0abc0c385c50311002e2f2804d08be0f04681864722860abc404880f225a1fb410680030016045c6794d1f855e0f749ba8d030c8e00c468f912f030d340e7158d8f1a054dd62e686cd0be64dd40c44d1f87ba0abc01881871026227468f85cd1d631b342f986129a3f347c7158d8f87fe03bc7134d1f809a083404280bc8017013422f91430782138c0058d039a06100c715400b841a002c08545c58bae17342ec85c5005a00c401d8e6f08be0f04679800d1d624eb468f4cf399e6100c6c7534582e2088c418882d223244b40c581870312000c018803b0b8a16642e685d70ba6364c121820d1c4635f471a845f09e64d126c9cd931d554fd602f93bea7e7018c0154e99852e003c45a4d939a36364c75b8e9909e64f029f5d3bf1bf94f9e02f81b2a7bf16042be87c08db717f42bf85810c961b6c36053bf8bf606ca5cbc8c10afa160c5cb83471ba938f633b85c29733024c06d4b9782de366a47bc05f24a523064608239047634da460c8c111ee34da5cac12d0aae050a51dc57f0afa2e5424d8b8e91ef4f7c2be8583068e05ba460ca3b27ce09149ef81910afe15f42c193eb11ee04c45cc83610e82054c403890311822e543c5869b1c7a2e8a460c13106c2054c87f88a30afe15f42c188c10a064fcc2bb84bb172e38f63dd816e973304c42bf85810afa2e9c5cc84a5277e))) (q (ReplayFast.packedGroup 6 0xe0c95350c581a2431295bc38102c94a062ac9338a23707849ba5087846e446a842d0872109492e2af9358a40302749aa519f8a3a467a8c8c70911c1463e1b592a69a1f05ec687516b844e4f3a8b2c2b52321444e16093d288330e7420c4ee5825a444a184c5e90611062e04b8ee482e305c40c543ad80720eb28aec2dd2691450e1509200a1770a34187820504a60b2c12850a98d364dfc3c54f5d820e3d72853c73b06be440a743c30b10a6213c40288fb1d0d108e247848d07ae108a1b4c16906d141f624e83c908e941be03283f707b539ae25884411cd62db27d0d1a70a5621c27c7c1390b061d242b7854c9dbf04e40b04ed78e824ed275dd07b214a0afc81d4eb586ce0e5a4b5c96b12f627843328a0e92ef4cdc479496b92d61984333897692d7277c331896a9d5715948f44ea392da25f434d89769d3b429c36490a89d2b3e1c7d082b11f1d3a4676b8ede9d1b0e7c1d0840a9d0f04c4741c3611cff1e2473bc51302a139ce25692989cdf0894119905693b3160472749d38926398c73789d3092e12a44ea49d393b212744e94e6f873e0e8c9834e6b910222a2731c39f07424b0a72dc55124462db2727c4dd07421462717d06f20fa0ac481e4e2b83220b82713c4c521c5388e2b284f69c3f06d470bc37505e10c2627983c2860f0c2429583068ec3188c98f475b8eb6148c3b04e11824a382e6be87369c0b16348b581529b8b371470d4dfd809a17948a14df98d561a9c2e14ded836a0bba6f0c5eb0bc21cda6b8c0cb1ae1377632e85c2915b05cc456428f851e0a5a6ecc17d044216ec0154dc5844a37522e2c3890b8a33426d0ce7b04663752411c04b2739171641185c5071234fc16b8da119f6047c6d381dd1b3536862c183891a7e0b3417781b504b20b5c002857d09ea05bc6cd82251b4136f62f0804b0349208e1c488229a7f15f42c1923a8b8b0e242e24d2f9b7a34bc1168d3e9b7b08ac11b8e2e9a5334a46e4822f1bd132c665888249b731bc414b4dad9a6e08c46ea4d9d9afa04926c9c2d90e6d363e2c0857d1b0f18d43e04d7d8bc235f26c1c2dd0e6d35f60fb8d77808a06926b4c5b10d1d348e16682ec908b14fc29e93329063084c0154005906235a4002873705a64702002c83106d6001417846db88261cec9da4005800a35a49f882ec801702dc01540058016071c41880050f7635a40ce86010c761cd40cd81790f6214f41c48223055e14ec297806311da101420182ed25be0a6c1688d230db6118c12980bd004e02142e1863d1c9e0be44218845225a219c1068e2f1c6a389c71193e31af91b6e111857f0a76160c29782490db61194139868b01b618f40428d7705f2393a6bbc843108a44b4433820d1a5e38d47138e231afa10cc8824d6da78a09ca6b4c831000a002c72d8cfb06d60e5c39a811f05cd33ee6b481e903ba33ea6b4cdd103be34226b3c4050105350e29e853b0d4e1972691c179042a084c11d823d038a0e7c297853b08d6361c69b8e831cf6348c7374d3385a20bba687c5b5038600aa67fc06300c209c25e7c213179d20c66688005868e0014411c35927d21bce17682cd02451a960658d48800b343c352800b04460abc37981dd000a33fc132825904ce385c7338d331ab2398c16d824b1046360c72f88252232218a002c00b03ba20c411182af1a42175c132825904ce0ba470b8e391ab2398c3788823104a446441c818f000a0a52379cd0f0d4a20c41a3834b0016088c694824b047e37a46e493df0c861b0c37985cf1a4209941338d4d1bda396c6e8882303d220ac67d88cb0cd610a49d686ed1bba10c46f046f39a1e20c41a583470d4a34a41258de927be1b0c11f8dc90c86002c11182af19fe37c4132826705d20b6c6a68ded1b9a35dc41180f5104a20ac41c88cb113e0a542cd85a10de642ec33586a10abe459a6a0d1191072063c698c59b05291a9641883470016348413286a49a4334846e281dd1bf134860e881c91ba133fe17782cf19fd20c61a38223055e14fc29d8179033608e412382cb05b20b5c12282ef106203f413381bf014a00ac1cf852f23ea34846a18e351d6e3aec74e86c90fc717443f14d218a5e14ec235853f014a03f46908d7d1c5e34bc7118d2389ca10dc9e54d218d4a34c46918d411a421bc407a88231abb459414a4d398de203d414a4d0f86960d1c00585170a5e35746ec8239048e0b6416b82451c3e3a447298e9523ea34e40f581e927b2173c7468d0f0fc64f047434d5d801607747294d3da2fe0a52693c6430419343608792b699ff399c0e88e1099df33bc0e481d319f533be67f81df1b89256629f853d231d023e02180828017349c047800b014e33bc4ac824d0322066c1298389055e15fc2be8e4f072e037c07480ed1aba343473980610dd6047c04184d31b0e0f742028401085200d473b8e6f0b960ea494082fe9a4f023c67783931b5525664ac808f19de002c735825f0726037c6a449598426085429e853f011e33bc99a800b014e349c4ac8d3d04ad25661ac8d27042a05f42c18959126a359a4acc95906b2349c10a817d0b020d844b18d6692b333bc1ac808f0a7a14fc99a8d27042a05f44ac8d6785da0bc414e81c10b86178c6a8c5db0e6d34f60be819b033a0d642c18d511ace24d469e4d6786b216041b089631a7935461ac89591a7b0bb414d829d0389) (q (ReplayFast.packedGroup 6 0x1e342958e76aa871bdc9a1c5eb0e5d23661af885b10be23648e491e726861432aa0c253284a0932799c2351e6554fe384949681c303842c6553d91461632a9dc31105e154e62f1872e87734d1c1dc81a8aa6f0a9417655358ec21cdaa99c3a3073e11aa0e2c2a7038954c639d875e9e1b03a478650a98f1a143c854552f8c6a2b72a79c41b2805539ea7994e718dd53ce25a94f2aa5b18b439b52b1910e43fc065815502a61444958552b8706533ca4855298bce064434755278c52549a935c6eb24d5549e30e85c297b313745ec55258aaa1d7aa91c11f0401548690a8cd6aa3f12ec2bb551d894a31a2a8dc4b7097631baa8cc46b08ce106c26a55178aaa3b72a8ac2a501f9544e8618082a7af05fc9eb551180ee0492a87c41b091954363448782a60b119c23484f32609542e7fc875e89cf154427355098e7e541e331875eaa0b01bc0925503838209ba9e1c4c90ddd1aa626d857f0836130435493c2a18315fc8605501877613daa7fc57f0836130435490c90cf619c451754fd81964c4aa7dc7d522a647caa7bc459089a12229fbc0d127ed45ee1368273038245ea467d4f7119d53e643388b8919f1294467531181964c42a7bc51108f553d603883eea8cb106c25e91faa7874f0ca324a2f8b8643bc5174877819621da9c7c80321fe222c451938ea603127498093bca9cf12d4a73527b8aae49ec5ca54f3894631a28cfc127024601bc07f919ea9e306ac34b8270a9df0f5428c52b98aae4ae2a76cf5d19194b661a792d9005553ae34d8a86a37b0dd48de54e98132030aa73c49d190953962f29144a99b46dca66838ca9c7013c08c54e1868a4d82184c0510611537e14682eea9bb12d42bb54db8bda0f0aa6cc89f103d4946a009250a62f0f249dc88a3110e4c5aa00c3752801535e1ad835f150141960879064a9ab08441365493822a524aa69ceff23e953460968146a99f05fc0bd82f2a99b2174778921ca99722ac1c654c586be5312a4ac2992929532637e914a8e331c6488454c783360932a62c3751fd5530e0e98304a98343fc8d454bf82fe05f4197487590ea22a2a5ec0ff243152ee1e4849507d152e62f285e323d152de07f8964a96b2234403814ea967179434654b18ac6199ca5194afa0661d7aa56c6fd23fd52ae2d8868c863b194418e54a98b7a1a329f8d3f11145529e030802aa0cb04ec8325321a6421192a52c07b022604a2993c453264d528e2b080b3028d5286146830a907b04c474344fd81ea20f21dcc3b909f923ae47585c2a93f104483e549d8b9a063aa4dc285147944c614b859b031d20f6898883ca93302b40a3549586ea5252a4bc6630eb552561a09360a9270edc86b9379270601529e5c6610ac602bc25981470ff31fe43fe888111ea4f2a991c495264552468eb9452a91f0ebc2074c258d7e3092a46c4bf0b29522e093812305e252260df808ea6034c044535487883a087432e54858aaa49a2a41c6af28a511fe23f8518a9031afca29547f8cce02c45e09350a8fb40cc0a348e78196104c4738146a62b0f1c98a547b84220942978c0af25e24d6aa3cc661157151de24b92b2a8eb1b743e9547384b60942a11c3792845517e209945ea5530dd4954547189be1462a37c283174551b686b8124a8d70de43e953518abe4d42395c72b0e36170aa34c0a70499491e25592368cb7093c126865f248d109e19a865b084d519e24d90dca8cb43bc2a65463840a0c32a30c6970fa5517e24d8476a8bb0f3c2618408a8b706741274f0187423c02a2cc1b505d5515e34b929ca8ab0a245d4545387061e5a862c3cf2189514635886eea89f12cc0588665087d51363308758a8971cec39f8c42903b06d49aa47298f9e20721ecc3d90c1119e639486790f055126a248c3d06be317aa24c35b06c2325aa23c04b280951168149067056e3e7242ac8552341510e2a28518a83f169ca0f544189221b94245543f88020ffc101943d80a64c72872c3bf077a44ec02390e4a877013c0d3543983220b9aa1bc5db040550d607c82aca867035c03654318ca20882220c17902fa09320e2c17f054a071221ec43d0a421102a17c191049950b6102828d061d4ab61ff92aca85706fc1795429850e2e82a13c0f905d950962f381a6a8471afc3e954218ca21a2aa0fc5b10d15507637a8754a8370f4c03c840aa833032c23b5417837e0bc2a0ac73f0e76318aa09c1b504d950462d585b90d15503e14381b516c150361e9840ca817179c0d454098cbe094aa03c1bd040150162f581a6a8070f5c2485401842209ca9ffc5f311654ff62bf83cf21ed4fee108826ea7f3027413a50c5a18a123c9fbc0d700554fd67fc91a0a7e3213418653eb8336095a9f4c6730b854f8e1b58396979f09d45e78272a7c3064456e53df8cce02c421f53dd80c6020a873c4a9074e439c2c453538bc64f149a9868aa7b3199c3ad53d782f20b7a99ec361267946b686b8120a103130c8d64fe39fc6164c84053d3850609f427a53cf850a09fc27a5359a6b23f829e5cbc10ebd4e769ba8ff29783148c5e0537f87aa43e29bac59321310bae1ba82eaa6b3164c83b5355832207e29a4c2210b5206a2832c29f01f941168228233044a41929a2c3d315894ce60bf817b05dd4cde26f82ad05dd4cd60308041010535666ac8d570a314c7e427830aa60f247c490802aa587) (ReplayFast.packedGroup 6 0x4792448c8910ebd58ce34b937aac631c9c8fc562f825a4d6ab16c0ff0281519e2b080af28cd58ae2b6854cac5304b48535627a06649c2689c56306be04b4afa8ee52c3e037c1608d1302a5589687f8630ac471fcc77891c9114a1e242819268ac4308341418825108e0bea8f6c55d23d9587e096835f028e1fcc87f91c90c62144c95e561da8fa3b72b0dc07b0249586639391c691cf04b4057849b11cd52de4528ef1296d1ade37e951689a31adc2685617a34223a447990ff23ce46a42829484a58315bc34492c0ac2b114c9c5543b8bd650ec197937d05a61bdc8b4955aac2717aca1d55a18a320ff409355718b9655c28bbc5fb0c8e56827bac3fd0c753dce8bb81b29d933dd476483e31ee558462b583af08c5583e1c380d92b3d44fe15a913e9b0f361c39b560d821e048ab05d34b049a132ab04d2c904be4db2062d1150ca2031411041b7840608040cb81b725b1581e04a80bcac0b0ac4839560382fe05f419c560189be0ab221cc4390d8a0f9aaffd3d3099657f613c828117051f863f080b4abf7190c9ea95b6a957169ca5555f987f601941ed55f782f605f413855f586be04b439d91b7269b144c77146c7a69a1b1c84b86c521314d3684d90a10da2428a80ad34d207608a480a4f9d826e05820ebc1e303ae4032439c8731f39419e83382b5057e4072833d0290572419a83fd11310e721cc83f54c1825a469c91a850529821fca91ac55d246957ce2e190ef0e2e0a8437d513f85f644fcad64b518ac602bca9888f30ff622145a8529d910e472494e95f18a1e1e1aa46c567291957be2b19506abdb12bc2c655eb81fe3bf2af4c123024e010c08c55e78b4e1804af2c72f0e6d578e1b6914eabc30dac0b48396ab07197c85d514f82d2453cac181649d0f1d0409883611d0d577e39f90bcaba704e4ae955dd82de576ea5b8122a4e7140c93955d98dfa49c2aebd2450a96520aaeac1910ec207ea967d2cf0b85574e1bd90d0aba312fca87557584a60b5c12852db82d655d4ac1816290ab1cfc42a48d990b6236445591c90a064b6aae7c077024d15de2bb8e8311455736270854102ce118c234804d2591572e33d85c2a603147c1e49300ab93067434382512b8f02dc05c802aa34b46947f555c580c610140478122851f16642d1828f031d377626e84df0a82150c6ee55c39f063fdc1608fe0ab8349243cb55bf8bbe0f0a44dc643113556f61ff83bcab77088c34755b99fd60c0c7e55131904a446441c9130ab6f08b443155b5817602540b055b398da128464155b1803a005404155af847a35f2ad6c6f1052956ae2eb82c300760632ad4c01504260692ad3c5cd031956960e5818cab47207c41595a18366001c106559f8f2e152c0b3559d81b24dea780cf01005601dc20447ef8b660ab2336c22d0cd91c3e07a84e50de2042c3f7870eab3703d4084405d80ba01caaccc0f7027d565e34d9576ab2b15442a9855715414b1e09692c70b19564e8b4824eab2305e40bd81f8ab1f15842b18cc0972b155c5ca8ef12b1b22942c6558ba2d2069c2f0840a9c0b04b470255899e0e452a2fcd18122fe17e42d08294a84b509412981a0ab0f438490c558591e6479c5b65583824e048c030804327755606022957f8bc2069a3c0c4e109b604623b6c7810ed94d7e0b4935ea35b04548d6506b8abe02bc835932ea8770b74a1d48ad8b9622b41d48867102d4b7625295629e674b7479953f9a7f20882863c1390e9e431c8fe557d83a244caabdc659044141c6838903f056241faabcc8a3109a1ffe3ff830aaaef221c8e48510a9931fcc4749219255603fca645573a16e3fe4955555b89ee1cba9a4c2cb04720c5cab982ad00464d229e8c1e127a140b681681d520153e267c482bb20614b7611982311ea93cce799903aa1c71f142bd4877910e43fc43b5081897a438a5aac55309621632290c4db0a411e3e91993fd0a43137c39745078c72020484044738a0e11cc43d451188f611e428792dc88fb129498888a32ab614820aac15502a6144428985290a5611f45aa878eaaeb05ac0b25573802e005418b8239044216e4156557187c60ea2ab7d51b18da12e464951678a06459aab6c169024e01f43ee556b8aae49a25a2c0c1168955a6098835b02a552d61af94b4a50b01c49425567aaae04922a7c0710c1a153aab2d0d328ca09a413582f0aaa7480ca4852498c5a1884901457782621d049248576a96b472487f9552a623221c87f9310a71f200c9c7888b0a0211ea290c58d0aee1484a5a55638aaa1632a8ac4a525db4ac445192ecaa131554a844fe98e463fa29a2c079268904ee09d951489cf146c27352818a3a4a0246ec03911b93a660bb8e98a14f155485344eb8a3a13aa410c4951041239647291f2a96752cc23255618aaa2052aafc41d0cb94fd62aa93f52909557631c840aaa9f0b4ca0cc6f70e5d3a0e09891c921fe1d0474152ed81961294aa785770a4a1484280815325da5062a5ac5052969556e292858ca96b032ca5a8478919f032c252954f0b1a0d64451879721fe221c34b88ceaab3189c39b5557a782011c1e185e90e6d555625292b0aaa7054c0aa852b0a19554625b93b8aa9f12942c692b11145553639b954b8dda1b9c233554986ea387c9ee82f09947147c28d8ca2aa8f0f4420355458d7a124266ac4a519a91e3687f91c90f16))))) (q (q (q (ReplayFast.packedGroup 6 0x4f4a7f466997e23c745ed897b12f255b43344fd79e562d52388cfc517ee155c78e8bdb0faa0ebc07f92550e2119a67e28bf717e229642ab8f1d17b6136c4bd89790cd203fc08a811110d22f8c1d7856b0e22228c45288871de205040a2921d014e037c2948fc90926132425e8bfb17d64ed423b8bff078e43627e4d2d71e011c467e28bf70aae3c745ed858d265612943888bfa90d302bc5aa90e1028119a65f884cb10d22ef41ab82890cd121a678e8bdb022e47ac9e9466997f63f145fb8a5917e23c745ed87d517c6030425880af16aa3d4478b88a5098a1bac37286ed020621f45f58f551eae3d4ca33863f0b8e19a443483aa9e3b3f145fb95511e3a13d47eb8fc89e3b3f145fb88a724ae12dc28f84db00e242a478e5135822e47fa854c60d17f61eec14184ca9faf3f145fb8a590aae229c92b84b70a3e136c0a68fd702de1e945ff8bcd178e387c27a80711e3a1834824c7bb17f53c761f7923f078e3c745f54fd782463f14a5b8bf69fab54dcaf44fd181fe4ae25a5c78d16951c4631987109f9f045cb184fcda4d214148d44fc9a5c22b9a7e2cfc51f8f1ef42654fc585121ee45fd4fbf870256727d7d1c9110e1a6c25390a89f5b0a2452b4f7d8932198439d95310d364a7447441558d36144406581549ee71afc922489991321d7a75ac33b1d690efe1df92d302513d869c19346917705ec0bc81fa82a304b44b288bb02a13cae870935a9e4f3f140f28fac9e3b15fc28c4ecf843a0ce246fc5b3055a0bb245fc093215d20860f090488fe3075c77047db829e228c28285888fb30e9c41043bf80a20efa388ce2717d51aa62b586a88e1f04b48d345f98ac2239a236c2b52b5900be114802e8773114c956409f809a44d202cc7570e2100be0178fcd0ba2027c1ee82331f5e088c1dc8fcb00b20684022812687733f2c1198faf005e3f342e8809f07ba01640e3865f04465914b21804b2c923f5c5d885e11fa21b4c30b88b910ce01cc7be83b901023b3a039c03d11bd016638782d7007a3df2017c09f07ba08cc7d782230bda014c88e81a9038e0abc7e4802f1d9e35f40f88fd11f7e171c36985f50c263f2c45b9649059646048bf8fd71f8e1bc4236402f84663ebc02982230bda44740e3809f07ba197c0398fbf03e659147e896430da63f2c30b883b117e3df43ec802f00b101ce1198faf00a6088c2f681a9055e44740e3809f07ba016c3ed8f7d005e01cc3eb85f91f8e0b2c7e545f981ea17e23edc2331f5e088c2f6883b1f951c3e16b82d91efa3f5c46f82d91fae0b2c7e388d51f91027e78e82331f5e197c11196452c86012c7e5809f03420b5c094409f844608cc7d7865f2c8a590c0258fcb2c923f5c2e78f1d1d9e071c04f883b05ae17842f68fd11f9a0f8c36994f9077300cc1f183ab2ae2138c214811900461f0a04fc22304663ebc32f96452c86012c7e596491fae173c78e8ecf1efa00bc3878fcd2276536c22e84e307720abc1658fc701ea1bc408587f1013e1c32387c02f038e088c1198faf0cbe5914b21804b1f9659247eb870f10da1f6c7e488d500b23f1c1f182cb1fa217845d8470f805e088c1198faf0cbe5914b21804b1f9659247eb85cf11be44141f186671fa217840d482af05961c3c7e34f1d84663ebc32f8223008a35f47e885c72c8a590c3698fcb1e4e071c0f88fbf0bea184445b918127ce3c72793c223008a59247eb911d03423f3416582d71f8e3df47e488d5220a10a4b254f1f8bea017c7b94db981ea36e202cc07300b23c765e98f609e3717d47b94f1389ca23541d648a186320f12337cfcb04563ed2086c5b90e5d00b6b2784f90fd20434022802d044e03a4767402dac9e1fa427c810d008a014c016964b0bce088c7918ebf0cde3cac16c877d27321a4434981c70d8616e4397863509c65944793466fac9e1fa427c810d008a3afc0298f230446592c2f3883b1e261bf4272866f11420a040778f250dd6309c1608f1e91431bf42f3883b00a647fa3f4c7e91e36089478c47e98462089c7d744f99e42089c7e5410d8446592c2f381a5038e502c157964f2c9220ec165810d1e563c74378866f22764c741ee84e309f21a4436186371e4e172445086168cdf3cac1658f1d0bce088c41d8f131e3e3c8c01e85d511aa441446f866f0eee1a4a337cf2b1e463c4c27291ff044609f414084ad1e4a19bc37586908cdf0d243378c8c821b592c111940b0596179c41d9649034a089c7eb8f7d1f8e3f243f4864b1faa043427184e52c8d1fa67be82232816179c34988dd1f9a13e498e410d844e3f241658fc72c96179c111883b1efa3f5c157877701ea1bc40bb80350bce088c34886930c7a594c89d8fcd0736175446a9105016610cc0868fcf0fd21ba42d285f31fa1594e36181c707ba18dc7e885c90be6184c450c8b911421c32b28c5cb07c60eaca7cd4f90c2d593e11180c0ac9b1f2c412564b844659140609642ac930b649a35647a63a3f32b22c235044e3f4ab21cf2904523c6a871c1bf21c5590696488d0a7df44748ff490387023b2a3c6c35f0f19201e2ab812f100702b49f74511900e240c401888b01961a6c288450d91f620043a0850d235155e60979578a36b0d748da5245a48a152c97a563fa37205bab1ec3c9094211eab1dc7410f154f7e20993deac731b243698eacac6f1d1496f56358aae) (q (ReplayFast.packedGroup 6 0x1d3c4828f77125e253c4ef8553119d24be252892f25da11f41ac9460925f25143308950920b032c4a782891281215e2c287c0830b16142698021004e036c47684a5005216ec2da87b10db61e943608857019625144a78953030a254242bc5ad0b761a2c2528f77280225aa36dc5ad0b761a2c4cb89a7127a269406586611eed0e66b1f8ede830b154c36d401b91da12946a4858500520e6400d80270b5a00844f480db1292250c49a80cb128e05bc1c48939120a24bc09687db0f764bb42c692c706ce228c08d811d10ee0d8c20b8e4f237e387c42b899112c6069c3e481851a9924e64a4858513d2352449a816f1286008401380db0f7616144a388ed019612941d0847d0d3624a42c688af0fce393c70f925f1ab214fc4b0935d248202b475149358b0a35244f48949128623b425285bb0b6a254c49c894f0d821a6c49a84d51d4e393a49ac9d3050e24d24a1c7a502dd24e66f289430036393c70f83752a921eec49a91bf128201c449c82f51a1125264f488ed094a35244a480cb003616b472781271c3e0dd4a458da71b66101449a91bf1b6a069c0f28d9a9293008401389e901b625226eac0ff2a09352647680291baa26942528e631146221c87f89d9135253f46a44e63873e2db44ce92ff2ac6269a6eac0291baa245a6f2c4c91cc537563dd89950f421eb44d489a72c5235264f4893c97c7183491f4bd98ad613da3edc557025a1294065938f26221f6a507c0ff10d1280e07f86fd13d50dce1b9939a93db126c90b4991931a1a6c4c849eb8ac648643fe88f52341279e9c6931b264510e62518b6d114e495c452887d0aa2147c1e48413074e10e498b49e5870a567a4ebc26902cd2756056922292db146c873470d92da3e1c15a82b91f111a96833907080534bcc38688ed004e00840148e4f13d2250406d816f0d49274e04086391d1900a63dd830106d616ec2df84dd00520e8401385b50042436472789e905da1b0406d82ad000a2f8a4c1c2bd1fb1251e4a389250ac615744c149478aaa251a4ccd4bd02451c3697989e90e1a0e244768027004205bc06d80cb12933524727470d8e1a4bcc4a5470d91da27a4386839f09ba0e844cc895125fe252485b88a323921eb44a789d321b2254a4e9c35d136d266647689e90e1a274c4ec899893a70d6c47689e90e1a15dc5e684a313a615444ea499986b60c042df80291332393c2e282ad132237b44b182f5239d1c3639f855513b2275c1ad8131220622ac386838d0a0a521445188a51c9e21348d585c50616468415a899093af276439f839f12a60d747db86fd1c9e14bc2e291e9127246444a4470d8aaa1cfc1ad81311dc646a440090ff109e46ac45191f106160c343af91a1216e163437882b50c8608a42e784970e1a455433549478aae15444a349d391da127424989d31cc6275a4eac39f13fa4bfc50749b78e821a6c3c54999873e280c97f8a1493070e7c50492ff13e9251e1cf801b0052009c010930725fe24b248ec749133123b6989891d11da26dc1cf84dd0742436472789e913da17144a389832c523d744f592ff13c926662c1813917b125b67c38e9505660adc81848ed8f6223b24acc1f72b0123b647689e512b2260c4f587bd13ce146c7d0891c92b325644cc89e9128e25b44f593131a0627644f6496d93d2251c48e8959133223b44f2855d0f3e1ef44f68bcd13cd256619d836512b2393a476c39f11da2576393913491db27544cc88ed06ca260c00d85ad1c9e387c422895d034e25b40c18dd493ab1ef44f3839f25fe27ac3d289ed1a0627a44a348ed93d2251c476839f25fe27ac48e812d0f762752476c39511d927a62c18e4e91db16b400d8e4f24ea049c2978da712ba069c4768de493ab158c4f489d5072a1ef44f3858727cf22947789212a63b14748d3531393ce4bce2be8e4ea55b3bc4b17525f8a8614f428c52458a5e14c491c4f4b8a3e497a79ecf311e7a08b47a55243828e03c409592f2a42b1f2442b50a98ada47a2824c67d27d13f262f5954e9f8b190c8b54f1d88a602f25eac5552b0a2f5243cc4bb100d0f2e1e483cb10f13afe3f9935a97ff037c75f4bfb9e62089479e4bf787920e9c20994bb248611da5f8d1e72ac52fae4528ef1265d22d6a428503257905ce0b985fb11692f8e110827297b748e439b4bbd8ade4302573c7af097925ee06c92148e371c6cb1b49798e8220f2334c54908c512f625e8ae70cd2132c388d2e127a519a625e8ae712f625e4af144bd9f8a2fdc25e90b7114643fc443866917d6129423e95550d2e1c442658bbd17fe53f48244bc7854e0bb25dec4bd1f8a2fdc85b88a30cd22facaaa847d0d2e1c4452cc7a509951c461ad835f248a2f1a334c4bd1f8a2fdc85b8a590aa219a45e38bcd17fe1afc1c194530e721c44265835b2af11c467e28bf7097a19a45e38551179a1e945ff46698cd212f47e28bf714b22f447ae8bbc8cd312f47e28bf7216e228c265942317fe52d43c680c70d2e4aa49e944bd9f8a2fdc25e8be316aa2294778866926b62962334c66915ce04b452c44bd97e2296425e8711178d12f63348ae717e23c745ed8a591f8a2fdc2ab87d50222045407f856b075e25ec4bc90a90b1a2e5445180a721fe221c7e484c9097a2fec5f5847d01964c4c34b9245a8d62ffa854cfc517ee25ec4bc8493097612947808bfb17d6) (ReplayFast.packedGroup 6 0x204c44e85971a0238a40fa93c109ea020c710824b080a1acc71684311c4934066a981dd1a02039c7124d019c3a38b436986168b2f047c6bd803b067e07740c38813113a232c4ef8df302f6018c0208e5307ba020c0fa8e290b9a3a9c71083df1c4a38747518e2d0852165a1d5cdb903ba0cfc26d8d011a9a0eac7148e3107ba0f8c1f28e21264e3892718c33f13be37cc88d8e309a9b00c426d8223046638b46fe8e1d1c4238942ec83e1031a204443583a9085203021d5cd010062077419f89df1be6061c408886b1a9a038c6a98e8d09ba13840bd8067012600ac0248d7b0c02387471685d32c2a09a47108ddd075617742728e329a9b3404018833f03ba061c40988cb1a9a277c6f984db07ba3a546bd82db009238ccadf8e2107c2389470e8e2d1d8638c6718826901c6354a761c5d70d9218fc3358429017a024c7514e9581fe049270ec24b08b203026dcc1dd13be37cc6968db91c3a1804696823102f6060426f84dd09b607d49e084f51c4209442ed90490c760f7420286b3086638926dccd2d006e0cfc0ee8231030e20444358d4d13be37cc0bd81810a8a150c2a085311c520e5474a811f1af636e47108ec31dbe44143598e3307be0b3c3b98e250b2605bc296825108d60d4c751815d067114b62c985430a82137c26e85150dd6178c26a87c10a5a12440ae87969dbf10a421984371c4a38b42c986eb09ad3b0e7108e29006e08c40c3881110d614541ee840722361acc0398e31085210dc71986e51c5a1df42f193c49b73277c6f980630b9a34b401b833f03ba08c40c38813113a232c0bd85450a8213742708047005602946dc8ea7808e136c96983c30852179471685978da6165c3084e959a5a38760748d009b730f7488d82691c61353674a8d011a9a35ec01d833f09b607746dc93c11c4217648b8818c9b7335340ee8d7b00760cfc4ef8df31c521734ad3880f1026212444e87371c5236e471686d305fe18441c585f31c3a099c7184ea38a8214542c984cf2882135a74acd4d2a093a360778e249a9b136c27081190086340473180e91a590cfe15782bd057e0ac470c8d7b1c66384c39a8e2903ca398c69684e1067e39ac7108d4d1a01398e02487809a9b36e471687351c520f8c11b8d4c9b731df46dc49df83563a3473182af0562277c70c83111c25398e731880923023a340e59133035a17ec02f8e3104d6354a735c4db09c2010c16a81189cc739ac7314e8d83560bc2735c5d70b9a38cc39a8e289cc75694018803b1a0235ec08f8d9e9ca7010426e84e10126529a702ce05046208d411390169c0b381479a82251e81381611482331e59379611882351bcd376615f96048fbf22dc45c91810fbe494c00080b49b73178c2904db5896e12ec6504db38a3a3b0a64fc4b30976327a439c87322263e2c15f8faa9ae331c41d38c8e9ab312fc0b74d4d886e1aca182c647060a451c1064d498f821cd43c14bfb97f608c411390129a130f441fb95f908c5236661481831745142e1af88d888e7142c2394bcf86fe431a456c03311592816258906a8aef0d6c2bb46b3807e1aca4a1c55f128527b62b1953093c701d4562466d8ba619b24f0c23127a125b62a9896c93bf138499b489b8452226a4e9c23d21bd26ce15d8db880e7175403947518aae563a38cc7510e310c76120831c9047092441149a98ad63fa22c5c7bb0b152696afb8bce933f15b49824997894e53f24c8c5531cd52626a1f90e491e3147ca6e46798ada19e2440c561110214a429394af26b522062b080af087e4bc4440852b11e21d7a4c1c12d293125f633a896b83820bc24b1c04117a525863a8910892bf01048b746b38bb21acc0b849538ba642c2450c8a10ca9254611982351e3125262b59500904320840e481d1205920864a481dd1041252680581eb201d251e9b689471bb2034c0b2410d8b5204324a3c09d02c9251625288069287126c9ef49399de61b243669002876711a426a83b308d524de40c81ac926b0adc4c1491d87ba0f6a476c5571c0916ee35f960e8b6b05a409341558d7e1e5a0a9c7f3246904162ae80ab020a050a014c56d1239006e979801a804f129c0aa4021825a054a00dc01b004227645064021803600a44df878511da16ec2da87bb140a1b0434d801b13d2252c47680270042393c06d8d7091cf3bc491a4511894e1442014c01b13d2252c1af8029133e0dd47278e1f0b8a394c4af82f513111b6e2af8f7c830b55dca9e401b803600a44768027004227a406d81850db6239c3d0869711da129423e894512a2254c39d892e91cf24d44a889e10aa6239c4964935926a24e42aa84a52ac6229443e893692731e844f14937a7be24dc3d089a8926f1e84a00897c926b155449a84a5126e4bb4ab1835906be229443e8939128609cc10887bb1329250e9ef87bb099524e625292ed06be1eec4d949378b7616b44a2893d28024e7c49b86930cce02c47874935894a032c4a2893d12a21e842a989530e7624bc34b9401126e4f7c44088f126a124be2a9841327664a743c388a30a061622482d1e725b91b6e3d681848d1722bc3f380f0830b23b40c289050d1606142c284d30042009c06d88ed094a16ec2da892f0f321b047bc869b12a61b6c4f1492f8b0a253c4ef86db82de27b2345c1850b0a134c010802701b623b425280290b7616b434586db10ae))) (q (ReplayFast.packedGroup 6 0x5ec113808909be13747308deb1d5a20ec3008809225a083431e86430b86176c75943038dfa478a148c5c91cfa3934266964d05210a5e1138089040a0abc7238e3b099a209488c87cb1c6e20ec6e582d91c920a5c721828f8be61724147429785b239240bd860103e6178402c8ddd1c7e091c88e42918be60a3e0f5918a8413175c0c741b1833a25a4129400f8362003c0c0828d044e02241578d8105ca20ec4049181225a13346ca828f1af205ec30283ad1a4e36420d8c00f006e089c04482af01ea06c42668d41104906c614b800f04120a447308303036239441358d56836306c41c7c1c91bed06c611382af036237da148c291052f003c0c0820906060a341138089055e137c26e81dd10760b7c172880910264604896889d099a0a5c0bd8d27041a18f42cc859f08da099c6dd8eb3071e178c3be85c30c023ab430886150dae0f7475285930a5a05ba236c17b1d263a3c30283ad89be137452542978112089c266820d0b3e55f47068dff01be09ac6a7400f855e0eb40078d7501ea11b46e182970f9a0a542d185a122d6451cabe446d801e08241818dd704ca0a4e06f8d4a801f0824181800f29be0a4c00794df04120a3415782d91a5a0c0c1808227011236547498eb901ea11b41068ca5104911b63218eb3048e0e448be42979036209c147d57d0b3e45aa007c3ad044e022415784cd104a20e440c800f051e35e469c8694851f07448cc400f8112089c26688290d2e0824181828d001e06740cd82970c02364c0448227099a44b44168205014e0b8c73a82530baa0a3c6d483890f0a03b4738876f0b261bac3e0429782f202241028175014e15142a084df09ba136c27085c31bba19dc12394e51b0a39a4736803501ea0e6c3e780571c4200aa007c00f0112089c2668829104a081427a911d03d607a414b8d7d1a16344416c80591a390a5e0448175055e363473a8e97006a03d416c82971d5d003e0f981f1001e0b6446d400f844e022426688250c8e05d400780e91a39003e41c86f108da003c07a8d8d0b924ffa1d6c22701120abca6f8dcf0522133441288391b02393407a82d92b5a399214bc6f110720e6c87587ce852739a41338e7c852308241818e5104ce3982147c647099a1b342f9882b113e1a82104c227011208241478dcf1b02393416c89371cc90a3e104822701120abc01b828f01ea3602147c28f2262083a104c22701120abc10488d505210826157822701120a5c1048809107636146ba82d911aa365c37882af22ca0a4c6bc82671b1108268968208852f0eb41138089055e365473e80f5136637ac41d8809225a45fc10785a3052d26ce113808905b23ae449bc9b311ab1f344138208907700dc0ee81868d2b37ec70782d91b8517560f58d2a875b022411384cd104a20e488c882b0c8e0abc1d68d850baa36340f585f327b635d416c8d970b921bc474c45d590720abc39a86951b2d0eb60448227099a209441c82af05210b5e0d28173809e049202cc059074a029c2f0833f0a82136c298822705ae11ac0b983ad1a3210dc2ea81a517ba013c2728cf08bab346421b80a7067e02241299575059633c446a8d04875b029c19f8227075a55d409243ad814e14c41d2854108d6136c0d284f5009e07a46c089df1cb905ce02c82d71d2a0cfc2f081f303220eb40e385d5073605e426f84dd02e617f42e1863d126e35e441d8dfa926f016c8b5893710490eb60538531074a1504235822709b6346421b8bdd09ca33c441d8d0a85af01642ea839b02f2165c1d68e9502e707cc0e3833f044e02240b982d71b2a33c41828d7882e707cc0e3833f044e022473e8647099a20ac6808cf119fa0b440b986f11a0934061138089060a37ea1d6c059067e3a5411383ad11b703a468543ad85ae091c6c08cf103d213d202cc5d5067e022415781791afa07dc1118dc7075a165c6bd84e51c3210a42198e7d1ce2133420286e91a022094a0f88db00b13866044910510ca44b42668e7c9af70eb46e385d5073635ec2198d7d044607dc19f808902ea386432384cd104a361473882d1080a38ec68086f10be222ca710c265014938660bc85971cf935ee1d68d7d1b8e07dc01c833f011235ea6a3c0df1a8d35ee0bc8597044617541cd85e102ea137c26e8d851cfa0b443238e3b041a1bc4412912111660ea42f883dd209218ea1d6cdc71afa088c19f83ad1b0a0b446bd4e15823e36a21d6ce7909ca02241d688651c2744b46934dc79afa0b2c1238d7b85de17840bc86011bba34b613382ec91ab441443288d5225a349c72e433f89b60cfc6e38e191c623a8c6be89592782091412382d905ae0b2c7108d2d1c5a38cc70a8d7b1e26384a751c33f1b8e386439b8e8d89be136c2f582d90ee61cba718ce19067e371c09284db09c2013c16b81189c530b2c1774e2584ce377270ec429287937ce26d84e11b7304640924d9f89b61454205840d08a650f26a9c4db09c2538a6a6c04729c934062ed86e90c75165e2fe8596867f0cfc70a49df89ca10dc5ee48ad87c622b219fc33f1c31165e26f84dd0bb625a21d5c7210e6d0cfe6cf81dd067e277c6f984db1b720eac031811f008235ec01d8597044608cc0608e2d085211646fe8e251c4217640c6881110d60ea41ee83df010607d47144597823e35ec01d89df1be605ec729804100c6077419f84db030e) (q (ReplayFast.packedGroup 6 0x13d411e869589b639e473e8e752c7218fc2f985c70c2222e4441838f0cd63874736468f844618542f381a5008a236a30ac2351cf110ce97c84d0875b364c149c00f067e0a4c11c8d9c8527029c29882930a821664235818109b6236c0fb8e791b0a39b421b8b8d09ca1cd474042938bc20604007833f02fa029c2a084df09ba14c432884d1047a56bc149861f2a4e1ba488e81a508ca005434994310686342c7368e7107c210cc5c44293801e0cfc4e995af0eee236a0c0c181039207446e7818103aa074c0e8800f067e341c72682391afa39620c0c293038e003c19f84df1af20eb40c08615044608d488e8dfb0d2a382470093490ca2179c6fa88dd1bed18561d68293014e150426d85310c2a1a3ca1e91370b3211a4703840103da33f2347c2930c2a38241d681811af2063c7068e010ba210dc1c788c72242441434a4615875a0a4c0e3818f001e0cfc28a8651047a179c26881a50c120054373822113a60d0c6fd43ad8526370c0ee8df6871f1b2431f84370cd50a4e0c7800f067e0e3c1d6861504b618041488de5052607740ef8d071cba1a3c06f8d6e8d1f136c9e082af0ba6218c364863f1026232c33584371ca90a4e12d8292852305f426f84dd052118561d685d78bae378c0f58dce8baf07740f08e588b3f292452d8a190e7e0d7441e43ad871e071c007833f02fa029c2a084db0a620eb426881250b3e096410995a9223a17ac23585d71cf23a04736823513bd175e26f934905d9167e26e84e1008a4fca2ccc54109b614c4a1e913707fe11a2268c17d09be137432885e70b850eb630083ad03d207b472c43ad8c020eb468b81eb1a0d0eb62d381c7001e0cfc0be84dd09c20114031883103490e3e007833f04b6037c6a242918ca248b2104c1d511ed063e007818f067d06c61188dd2831f097402cc26105e1003e148817f04120164302818f001e06c417383ad044e0abc6e985d71cf106c610480590c0a003c148817f040a029c26f84dd05a606c47084059814e003c148817f0412081402c82d31c2216641294059814e003c113820505ce093439a868e801f01640c7859f052205fc104800f044e029c15782cb09a214b430a868f0b2e1b8c1c783110f2a2f145fe83810e8220f4572468f83f6208427a4615859e0b2c0bf82050b320942296c35905e1134611384d10716037c296883b03ba235a296c2691a95134606f861480b30a4410480590a5a134230ac26905d2357a296c2cf02fe1662268c2af04120a440c780590596167c1138205014e0944268838f071614b411386151076366230ac227011220248968d271b6d0e3e11380891bae3a3c1c7883a89a3081405382510d8605fc113854109be137426d853105d20e4426593cf03f607e49e084050ec211ac26845d7907644bc7e24059814e1b0c0c78209044e0814157805905ce09346e9883b101244b47e28e790b43192c2f1876f0d19016614882d30b3e081474085a100b239b22d0c4db287a44dc22883ff1cf21b4c73a418f8522063c72682cb1b9d063e148817f0412063c72682cf0b3239720c7c037044e022415785d3071e063a2cfc2910412089c10280a7055e1504298829705960b3c2cf846904a217242d0868f0bae0c1472b86151cb91a3e29880a70a8211a46f38ddf086a185636a86e117c1175e113883b101244b47e280ed1d41168e9e081248b4316847548de31cb23a7c32184350daa077484345a1840a029c128817f044e022426f84dd0b4607ac2d084f50bde07ec30285c30c7a17549ea949c8bab03b46ef45c9806e00d46ba45a3860a421472e8dcf0c86078484345a182fe089c10280a70a8a150426e84e103d613d40fd820300c6011c01582690149167e1488297059e05fc10485998b2e1cda182ce5d086a395a14bc0ed1ce10a46104800f1afe38ec01a8227011208141488dcb060a2044891829701be02d46d18d55085203b472086e50b264d9a14bc29701da3902182c2af107638da14bc2971b460814044822705220abc37283050b32192c2f293c506961a3a2cccdcb2bf639121c7ce1310110c166e58227040a029c214845104a239142e986432b6e204c1ca88cb09960a2433542979b46081411382911b9600d41578e3f0bb2063c408886b052e392471b81dd060a1acc1ee80ed01be39046aa84830dca164c26a4305885210cc21b8e451c82178c3be86df27890a5e057910485230b6472482911c7e016602c87368523136c89b80ed01d239042008d048413003c113808904120a5c14882cb1c8e37d41c78e368523003c71d829704120b4c1138089040a136c6fd8e7d1d0239340e88291060a39d46858059278239b2236ce6509ca395214bc209044e022415782971bd6373c6e1838f899a07442fd8cb0852f089c01b8297101220ec1c78186852f089c0449181225a13347308e0d03ba45ac2cf91328413003c1138089055e08246c28d7f1b2a360416584cd0b3235d2104c00f052e089c04482af041211b42d182cf1d7239942d08dee8b47089c0448e7d1c9a374c2d0c4cd0b3344bc41d446d85a60b2c7404209801e0a5c0bd820509be137426d830304120b2c73a860103e6178402c8ddd0b8639b4a1e8677223908260078303006a0a5c1138089055e11b426688252232211c2cc82091b9d16661748227055e20ec6eb838b05f114b61ca84ca88db) (ReplayFast.packedGroup 6 0x1f3e3d288110f9e297c48d89190f221e4c3d08a8d05da1d0c3a783510e961d342a185811dd650d417890d9003e005c09287c501060ff42e183fb0baa1b1a3e7c81112361d3c538891906e61d2c3a687a10ec22a3439b86fd0f261e8c5458555234223cc8f38587150602041769435024919161d7908086e71d0c1b988110f4a2a3a1b9c54b0f9e0dcc3e7864510221d2c3a687430e9e152c2a18581188227144e4812f0f26058c0b58c950aae1e8464c84bb0b1a2294778923526b6323c63e89a90b861f1417848d78bbe17748f447cf8f4a1f3a46ac1bd24051bc687084fc8d33005c04146458e8620443d28c1a89fb155c40a417782ee04bc2aa85751de2213c8d5887b29324d6c186875d0ebe0e743228091041a1bc42e78825105220ac459841911961a64335403581ea00d427e95ac90231e4c3c883890e961d343a785430b02204499c8e4f106243644f282ed05e2049477587c50046005c2e187430e9e0e241a885470a6a4b0c2dd825b27a641bcafc9541017a1a1c23148838b8e18fc984861090d747945824863a4324c3caef483990721cda41dc737024a20e64ac8872902320441764831a86a0bb2413c16b02c5206e2b187390a6a3bc48d5814524ba1d723e7c7cf10231d2c3a794350f4648ea3e7c79305d91f368b485eb2ab51a56126934b097919ee2f393768be348e41ed45d58bce178c43945c985062e9227ad4b30d210a4e2709600836306c43d182890f722ff20d8c28309ea06c437e8ae70f72172477292e1052517263dc8fac836306c49e945a386ae167e908835288670e0496d438f86be0c1673b92bc85270a2457241b183621ee457387570712049470f873706a607dc173887305122eea148d30f061506c607f92e10f4606c457381b51c3e0bbc146859e83634b843d187b915ce0a245728bfd1c3e20d45e2418f86f64c0a0c0c74106ba0e348db927310bd003e2ea85a305220c141c885f1055e060414985c9036210cc0c388131196063c26d800f0b261a3c07480df19da35ac6b785d30c7e0e3c8438d61085219ea347c15d02dd003e0c781b103020abc14985c90866061c007833f1026232c2f886948b47063c2f88305001e0cfc1578181052617240d88433030e20248c085a31d6609648cc8e088b47063c2f887cb055e060414985c9036210cc0c3881110d6136cb1c86c90e6a365475c868f220a168c74d47cb8f961b2436a8ea48f973acc3678ea08d2b05f426e84e101d2351c67a8db71b76027403085d300560e3c0238dae8bab003c19f830504be03b406f8d64860b17c41578181052617240d88433030e204c44e88cb031e136c1828e8f1d261a542e9863f0d92421c21484351d1217548c68e8a860b1f2c0c785f1055e060414985c9036210cc0c3880b105e204c465880f1092003c19f91590f9a150c3cb83051cba398431f86c9210e02bc519835d14891f368ee828b01be35ac3648d6e860b136c72e8e610ba618fc1c786c9210e3954214898906091f2e148800f067e1ca618b82ec8d2b3a3c7498e850ba60e3a2f8c291055e060414985c9036210cc0c388092302063c007833f0ca21ddc12084f50be2096c394869527621a32394c6eb01da3a948cc8e028be3003c19f8291048206c43948317052606042f884f50ca2063c0be84df09ba09d40dc85c30bc60b92394c18f001e0cfc0d88181052217c412084f50ca206d49fc45f184821ddc189839106a50a4614881c105261ca4007833f0ca205f426f84dd0b86178c17342919bf60a441578181052617240d88433030e20248c0818f233244cc2fa8eac8523003c19f82930e520a4430085f1055e06042e481b10866061c4049181226637ea394c1810866063c3948e790f961f3c3e68819886e39b23e7c4db0f9a10a421a85d51ce11f36843863f1cf91f2e3648e7c8e5339e40c081b10526029c12b82af0b9210cc0c388131196063c007833f01be0abcb1c85d309ea136c73e8e751ab618fc1c7911b210e39b41ee842925a64e1a34ac77d25a11a3e26d8429086e3a6c2eac5df2b7910ce149818f0866378c0d88181001e0cfc2ea8dd31bd61b342f984db0482379c2e3863f231622e4441838f0cd6376c214843501d2377c67c867b88024b4a2eac18103620a4c2198add09e910ce14984330dda1752219c2931aea06c4219818f1bd6379c3648dd309b61cd46f7868f069619ec5f7468f852610cc0c78deb1bce1b246e987351bde36641ca8181001e0cfc1728695062e1a3c1a946959aea136c33d8b9c8d1f003c19f817d09be137410a87608cf713942d18dda88670a4c0d88181001e0cfc6e982910bb61944120867b09e906c6149800f067e088c6f281b10d1e10ca33dc61f0cf51a3e2ed86510dce19ee3bb868c8867003c19f82931bca19440c782311aea06040be84df09ba1454219867b0b861a54304467b84620a4c007833f031e06046f284330d1e376c6f58de30d9a35d426d85e31bde13945ce867b171a02cc51e46958d1e376c6f58de30d9a19440be854109be137426d851504b612446a581c10b86178c6f784e5173a2e4c23886eb1bbd1a3e328817d09be137428a85e511d510ce1498adc875b017c3944293831e003c19f851505260eb434786950866185234ac68f075a0a4c0c0818f001e0cfc28a84330d291a3e1d682930302063c007833f0d1e)))) (q (q (ReplayFast.packedGroup 6 0xdd42c28e1f05e209a4a3587c12ba657fa02ece43238a390c3d687a10d864f1c00d9297018e04e41ba89db26720bc417681c104d2096c15282a717121f5c722835700ba255c6f0901480bb12f45db896f12e22f9c02e8bf29c8b02e4129825106363784a4385c29c871614720c16f1c7f48441ba8e318246509caf447d78ce2572a081c0b927d501762529563114655dc34f869d115e1f9c45291ab1de2221c39d85572a2e1d7c38087071a021694a4c80ad0fae14a40a0924325aa11dc081827900b938b629494989a830d146a04e1d97420a146704cf9a37e0bb4666c2a502de57a241dcef1235620ea5cfc6330ddd2d7e5af89da8923124400d48038976200a5afc36506d246fc17682a52bd21eec5af8b311c3e0a1c5674b5f8f761e945af8ce11c3e50a25afc12d0f760d948df85571c3e1ec41ca8ccd097616344528ef123562e7c41d828716bd2e7e1438b9e999b04b42ab8cdf0e7633344528ef113062fbc1088cba999b558caa88cbd894a329cab28ccc99773bc48d581470ebe029ca04483b828a3b7407f86fd107532e62e1868728b532de05c94c697e32fc44794c778cee08541294c49914a55aa5eed4990a5657ba5c6c45304ad2c8e06c82729543574c5f949dd815a05024edcb8d15422c8c4ee89db2bc52a867168cb71c6232f45ee8c49249a2a825eecbdd171b31dc5c68e1c97bb2f7419e87bb1c7d2f767188cbd0f6232ec39d83651c5a32dcaca8aa113ba276c3dd8cb90976558c4528ef123561d7c67c865f17ba08441978253049e0a94053804b028e581c0968b89164538c671887a518ed23e61bf91b911f251aa71fccb905022f72716ce2d0f7a31da5c6caa11c5a32dc7188cbd171a32e4b148e3e971b38b465b8e31197a49346248e1f050a2e32718c7a119720a147184e3f8f5a32ea719d0bf071d38c69618b8c9c5b1ee41448cb89c4305ac09387dd00864f2201ac12f2bbe158c9559219265e486c01a4e1d85062c8c9708b8c9c373404a984e19a8be384c28093709c27517c98a90dc9c23095c12694b9284106b600381ac840f05f40bf82069c1f012cabf4e0d89524ee2117c37b0d624dea115c22f20ae3cf4115902e8187030c0a54df99bf240da704ce091c0e08cc6ec4e0985620ad47cd4d6b9ad63c52703cf2f046a408a701d3931e7538065fd82b1056a365a6ffcde704dd37e6112905c9bef3ed41128fca9beb0e841d1848900350a7e14f91929b6715646d94deba052089482a4de78d62006c6fc4d379c36089c69b4d939b26379c1138f549bcf41846c9c23504523cfa061c023002e030a6afcd5f044a364a6f2c4db2c550bce15482f2975f2ee45df8a47175e493456c4de38f0214626efc01f002604626edd01b046641a26ebd2c902c9372e024804b0e19371e6bd9598895712ac1d3843c9b8700bc6e1802f1fa5370e1128fbc92a325447de82311e5136ee02089632b6936762b6929f1ec242a26cace6f1b29365e79b8227203136568098229205d364e6af82291f1936460408639040536363e29239104135d60118d749b13051c6bfce830fe535ee00a8f969af30ad46e54d75802e02ea6b7c235205d35ae1138f849ad30b0c1128f909acb06d46b0c0450341357e7ca82331f09355e51392e1147d355607780e31e1915ee00f857a9a9f1aeca3541cf839e3c9c7e041cf839e3f9c0e58fba839f073c0ec8fb29a97159c2ca4d4780464e9268ccd471a3248248a98d449a3334646a3cfe11fb60ac415a82b31fee3ed4b098f829a8b3f847da82bd1f0535063a48d398ade5432695c8f30ff6050268ecfb91fca0ac47ee4d199a2e570c86d80171365345e02794350b56069a4bbc4bb12ed344614c942a9a0f15ac8f44d058d1215bca8c4d018b9e45e21c7c35f257a1cc439985090e7615e42b1812d1dca0e3cb0f8801235621ec4f686410b9e08d42179178871f04b41c7443f8966198421f4cfd895e4a8267cc5552a0d1cf639e92630ebd2db68f987d50dfa03fc573468b8d162db23acc4e50eb133d63a7833899e347248f388b499db158c25980af0cc210fc9ad4cb18aae495485b422f9e7a08bc11b90128f8702643e14ca584d247f25c9c13106b6532a5c4c38126052b9e2b1911694973aac8ce914a93bf05ac09149b385a650124c4c0e701de3b124b4c5cd03ce42c249bc5a71ad1237638986fa912315bc23448318ad6430221fc5290a56224421f4811825e4f2a318c12f0c62054440082b3263d1f3e097856328fa4aaa3c9c873286a1a923a1d5b91fb51ce60bd817d04dd181e3f985052c490dce3d287a10f261e8c39c87430e9e0d443e7837311ba04bc2b188110e96150c2c093391c9e436441882f1024a181c41c92030dfa1c8c8d088f323ce1fec91a8c8d2656322a3e6d6130f991ce63d18811182e20441b988dd0f9e1d0c3a7835112fe260409785630e72150c86c87930f420bb41788c19051a181c90184bb100e23acab184cb1822228c4528687109a3bc41878147040a029c129491b8a36469a47bc661192506f60de82f091d7158c9ad8661015e1fe246ec8110e9e1e9446e87a1187d237646e874f10221e9460048dd8f4a2374408874f0f4630f246ec3730f9e158c408874b0e9a1d3c39c85430b021e944c989950976163445291ab0eba1d7c37e87090cc230ec61b89a917b6170a46dd50b0b11) (q (ReplayFast.packedGroup 6 0x438a2f8c79724be150c2c0873713f217c25f9c28d05ea0b1a558c54502c128061a98d7d05cd27fe9a98d5093fb041c9b549f9ab821cda46ac7250e2e475c3cb88d504e927d61ad812d028a27ac43187f31de243fc42e91a9071a046c142913e81ab033c06a802a933b0dfc1cc49218422132a48fc8e92a6105b64278e7680bb0174490891f02da578c51245b5884219720b6c7bb00ba2acc0b6805d1c3e0a1c51e416d80ba29e455987bd0f4a2ac44b88ab680bb1eec0b685b506d201744ed899d0e9227d45988879114a3bc443e89f915c24d74095935a93f31584a4c8529289d27d602e816d1336276a4f8c4af0952329a4cec16d0b6a0da402e89db0ac202bc5aa88a51de253445988ced1665266e5aa92ad114905b63dd87b10b6a0da402e89db06ca46fc0b68fd491d74e1412747f98cca12f20b6c16d19b22cbc4f88cda8fbb43bc76785c28f3f393c8a745b58f7616d43cf87dd13fa27e471047dd8b6a33643cf805d13b6466c43445b58f3e16d44cd899d2bc516d63d8879f00ba276c25980af02d243a42da80ff00861fe450089ff0fb91fe609785610cc21ede3fc81488f3f01744ed879f11d631545988bf30f6e27d25f9cc55015e337c4f4cd7f265d23ae02e89db13ca27a447587b71fae314a475c4b311d6315a4f4c05d13b627944f4881116661edc7eb8b2e93d31e7c4f2805d13d2276a4fad24d19b11e7e4fa879f00ba276c4f28ce117e632a405787b719ba2cd42578b9501fe47aca144bf38f6e1e7c66e8f2b09f927d64fa8bf30f56338a5f9c9f51c8a2fcc3d58ce097e7017440889da93eb01744fa89db13ca2fcc6298c55095e23aa5f9c0af265e3bc4452881116aa33624fac7a519c527c6259812d11d527a67418ebe93cb04b40978b0091031984259888080bb1ef402e49458e7626ea02ec7bb085201744a28c5319b2387c1438b9a806b1fcc474884f006925163de89449377158caf7903329312516214805d156227d44f887a519ba251409181270f6203fc0218cdb0fba20d459749458e8205a4597836106d60bb4146883c91b70814a0446318aaa1cfc46d405d80ba023c4dd8a890c622acc4a292c3293526ee3d289458c6225145448289156525164a2863115662adc51289719d06228ca8f85050a0646ea318c7a10c622a2455b835d0f5a2ad47db86fd050625c2318c631144a25161b68921123e453a318c6310f6a340c55a46318f522ada047c05d13b627a4047863113762514961828905062e724ddc8570f32251438885570702160c99c8e4f25c20bc40e08e5513760a2467049bb83020a244dd4945991a4b841438b7e8c63023c4f4805d13b62794318894525864f4a4a2c7ad0c6239bc4bd83811d322fcc4a28cce93cb023c4ed86831d2a0e14a67948312f61abc2a58373003627946868b8905e202e40cd94729d2b017474a808f0f5a0e047378e9925c20a0c5d04e99825e155c1ae96231d1e051c076858c9d2f12942c64e9593b6017404789e90f421a0c097855719221d043d68c8f1d2a3bc442791ab265e00d476e80a706b23a5c60a90bb05d93a5e7789219109e0c0415782bb06a2398274ac8a50b1a12944bd8c809ab34db46eb4bef8172066c9a748798aae4caa318c4cb12f62514640408f93d201744ed808f1d2a18c45f78c8d10f2132a318c9db00ba27a474b86311d2a35645988b331d320d6417881b5050a2b3a6acc9db00ba27a474b86310aae328c72c49bb984e0bd45ce46319d2a32346478b11137626e404785810c623a641ac82ed05e20a6c14e81b503823a6c29a85430a8e1d3490191d50d0e1cdc31685df21c6118c6ac948a9d3706fc3cb952b04ba572274cc5571cfa4caa318cc8f0e7e3234097855706020dcc1a88c150c620d643cb82f10d7e09746408cbb09465632318c73f0aae39f4934858d0b0e14142518c6b0c623204726923297df2fbc96193ce97df2fbc13b92c317393a5e4ed805d13d21e640474e958f42023a65ec5350a8e1192476c12f0aae0d6c651814701da037c4764ca38fe63bc487f88a51f99023e2c2808f02de04bc2ab812301fe051477888a50b1a4cac27e8cbc9693037cab4408f8b0a05bc0978557024e048c07f87ad1692051477887fd114a23d4934858d2556129437e87370c6a18cc370808f19460184a794b4999c6493459949e98f4a01743dd87b126723a540b490e90b6a27a45a44e959d2e39bc097855716662cc425d88790b1a3a545704e979cde04bc2ab924d19c2338c25d88790b1a2fcc74ac8a3114a213477891ab24324cbc01a875f0eba03fc05383590cbe1bf4091812505da1cdc1ca90bb1d27256412b4e8f8e820d74abc4e61825e39841874e8b825e5262742d4a105c539f645188a5109a3bc473bd1ab006939be3a0873f19c539861028cba9c8f12942c4405d80ba29e47238e1f147a0a0c5444e4780ba29e470f87bb1c8728f41438ab292e34aec51e405d80ba25c47218e4685ab0b5439b4e598b0a0534aee4e57a1fa207414d807b00ea59025b7c28516dd39562b7868906961c843c1854b24b6059c6f0825b049d391e61d828918a939163d28c589c8731541b582f1036a0a1c5b74be7914a3bc4aed49718f4201744b88c5896bf1a7c680497192e22d7c5808bb7a5c20a0c5b74b5f92e258a43d68c5692e31eec61d405d96be390c02e896fa52e) (ReplayFast.packedGroup 6 0x1c140808e610cd634f446142c7858e33a462e88d918550b1e4f682c706ba3aa414192e116c1213e097884f28c632ea163c9ed180e482c16349ed8aba30b462f81070e1247943fb883f17e505de39d817681ab10bc1e581e907d9033e2c180cf01aa2ac401542919d1e15e415786b3058a157426c82910a3642dc45188a5109a3bc44f68a01025e1d041ae91b526323a2c43d830d01521924b104a01a5c20a0c5ba49ed852242dc45291ab071249c44f686fd0cbe28020bbc12f06ba0c2c0bb878a9403160c99c8e4f1e4e0e0439b811305da189c30d8125053a170c020804514020854128429189c62e3c62e812f0e820d741c08b7305da3304146829126b52e3e2c1855d09c63c9c1c092e116e6044c1768125051a01040238f19025e0d744318855050613945c780af1eb53c661418b709d1f1acc16285f109c63a3c6748c65025e39dc6648b738b06393c99c8f270702044c17682f1024a0a740e0807d2aae01045b94e8f858a17c42c18e4f26721574793838125c2044c17682f1024a0a740e0804100fa011c5b98e850a36521445188a5109a3bc48d58e8f025e1cfc5028e8b0ebe560c5f24e8f85062dda742c283174d2dce2c1897b21c61f5c5b3c5310a8211aa5afc54502cd1ace16285f10aba138c99c91c506ee49f417882a72bce2d7c35990b7114a46ac5b391c509c60ddc93e82a705e2579c94b93390b06387c9e3825b04d2389c37e88c5020e2dca713d2950e6e438c31386e71bb92dce1418b6496cf0ddc17892970b06545c4f6858b0dfa197c39b862704b61b846ee93c721c51ace3598e1f0b911ace93e828d238a0b1c70f8b62858f15740838fa10e12147493888f311de1fec44b883f028213b416382c9015a02bc17a86b296c70a0c5b04b5fa38a160c72793390aba2d7c28d90b7114a3bc430c8b631866041c43488c509d2050466486fd074a029caa64b6393fa471470f828316cd2d7e93e82a5252e031c1bb91c50272138c6748c2d1f423a7c280851d111232b43199295251617a42f18e2719a6517c66184c908ce103c7678962882b12841e492d52c7a517c20a8b5e92df0d7475448e78b3a0942435c35d10c52146097874106ba3a148f248058c0643c2162c8050f5e0a2440285f110a20b144358b6310d60e2447390b7114a3bc472c8f1890d7339c59f8f5d18610b16428886b058a25bc85b838125c23a3c1418b7292df316c61488d9825e1d041ae9235241a1fca162d5d3071225bc6148bf5020e02b40a092e10fee49f45d188d9107e0a3417a82c490d715746738c31216e041c4528ef123ca050463180ad2ba62ff2428cf2d1e7648441c4816f0aba214485b88a51de221ac091485187122cdc62d94490e820a0c41e885117453cee1c48ce7167e3cd685b88a51de23962796c3890b8a1c8479392e11d5e57fa78cc55d160a3c6457948e787122cdc62d9449185204b4473850c96c70e2479690b71146229477883751c3e3cd45a58f5d296a1a5c5b180c704ee494279acaf315a648d409590d104ee2b92796cb37185204b41af92351de2387c42e922f17453cae5fe827717552fce1c092e105da2fcc5d34f2981f20bba793d3391c9e3c52742c0ff1d093c6608391e49e2b0e0417682f105363c4e0df96409d5f044c7574ee3850a2b22480c74112013b0e1428ad09d5f0d2c0cd82e69c570d2c71548058512201477185f118c233ac1ae8f0d16933184675874125c22cf4480c83d10a30a346f64805851217c47718ec31202201413e81b11e1e0d7475485f1282a0a0c509885115e5284e1ae8eae90a304bc2ae8ad31bda207404093e1051a01bc58e860b2bbe218c42a851d10a2214c27292570ff60fc4076932e900b24045088a1305062eac2198ded167e0a341ad95df10a61fec4028b49265d24062ae8c63134626841418b7325c206d41788b0506b2587c1c780df120220140104eaf9dca57d4757883495632ac48614f0f8afa4ce472784328763119c23483b125c53b8e77182891c3e3c361418ba89de7489416f4eeb897e4ad2771cec30be20a2477192112386387c7758d1305062d8a775c28315a53b8e9088c310e12470c59f812d0c0e48d41ac87f7107e0bb470f828d17560bd41634edf850a2b5a767c0b9260534ae0568d2b2bdd3b1606c950e9d3f041c74f4ec38be23afe1c487c09d7304e41bd93329d674b2494b4d27a2e6349a757c83d020244fa756c3811d1d3aa62ae870922ce4502753d1bf1fa93a9683d838b21193a8e1b994829d430f2424a888725653a7e3848ae69d3719241864e958c1a0fc271ec6871c7939de25880af1cb539be037868a9cab044cb0d4e45897e4a32718c05108cd38861c282f09baf0e1c7b9936d0036375a6bfcf831fda13947fb433986fe04e419c4ccf888e115c2a64ca9849e383c12948e3849e511c12945f18f4217c2303c12d0c0d17c63d185f08c0f48d430388e293f31afc00d91d68be3333c14489f9071217c40b784e3195133b6af480f923b521ae72c80ff10d517c62f8851b0f324b8414194551f422d8a667c28905064b0c5d146d19ce239d43688e7899530e0c7184ca7820e1c244f542c7820e1c2416349f9871217c40b7838302460bb416691a48be30e14176829d05e24ce44ec85bb037e07044fc92f50be21c9490149f98b021ad413491d723aa059c39b85450c5a))) (q (q (ReplayFast.packedGroup 6 0x4ce4091812721f2044406783fb21c657e43f782ee9423045c4ef4673898e0ebc8f987150e6a551c669418f81aa063c508867296ef4ce450046738ce6155c04780af09622d5445288af1de21f9c43480ff07022e3a5b9d18716c3044408a8a0187023c4c1784673a5c21eb45f9418f96ee063c06a8b610ce628043a083811d3119ce3398b7307121e1462c8ad707024b8417882ed037e329437e90db22a649c400b90b9024a23cc06c808323ce1f5496e8c46994b0e0417887c109b6160c39b92950dc21bb4ace90e296e72f5c3394b6196ee03540c7867317ae0e0497082ed051a0e241a88f19025e0d7483a8283174a2d842b18b72976f0bd483a46738ce6023c7eb812f176d31665aa8b5310d222941d280ff235657648ff4b7781aa2ddc62bd33917d74f1c00d8bea97e70a24a374beb86ee0bb415282f109b6160c94b8139278e2e2465d90e3175b01f4092488d82720dec4464b778ce6155c5f9808e8ce74b841418b9a858b160c39b86e104b64f1c713418f81aa063c33982c514234bfc38f84db0b0614643d687372472177c1fa92e10c750b163cc82c519ba3164378c12f1fad19ce3398a1117d62ddc0978fd705061bc49708b908de34b845d686f10dfa27ac9fa80ff0a3e1f545c546f18aae47e48f980ff17161bc48f24b77831e19cc508828325c22dda5fbcb5510d23f5c5a988a501fe14ac1d291ab295a1d725a9c0af16a62d525f5c67314224b847424b7390c60b0442a4aa1878a1952508cbd706e6136c2c1851913b216ec1c38797299e4764710873700d609a487183fd11a204540924673831e035433982c519ba338c62c80af09622facab1467381aa19cc3d0808f015e155c5aa88a51de24c640a38c57087e3152339c0d50f420a2466c418f81aa2a84339918702221e6401492ff230e01443d68289031d2236b019302831f04e4508818e8ce70354550888d17ee32b494b8b7309b604e42c183771c9e533c93e82f1054e1f146698cc9278e136c3e28cd30a320f1c0638cb521c6129494a827d194a1c8c5f285330a6a170c339821904d21972505c7c519a522365508cad09b604e42c18a0d14160ddc94b927d05e20a9c3e28cd3111a330a669c4db135215ac666d0ef259d32b68fe8389133a09a4710488d818e282c5068aa1278e32ec669888d195a47ac742488d8826126c05792d51112223477887e70282375407848438992210a65dc111022a4b22652c5570b1a228c4528887103611da4b7c49712de4d8a40dc4db0a52104440d854c98bf180c28c4c1fa18253bc8774c07876e47fa472c56b11c92a86603879904fa2a82603cb730f420b1466e8bf78ac22fce05784b110d22d541bb80ff114a22bc77887e7171f54149214b7387124a5c3e08ca51c412cee057843f27952cae1ae94c9109a537caef4af786ba155c3a0962323c92b5e39d855706ba05b673e9623116a05b447d4ab18a6e04aca694a1391ae1cda4c3c4db2972458a4c2c6210e6d25be98d858c9267044407e43b5876a47fa498c7d5140647ca421c633291d09b60bd817d04d9181e07f86fd23f117c68f9863a85ab458434642c5811e3372148c51d092a2fda010c35f2c3e037c1448e33004105de77982e081ab0b143dc82d50be20a44162860702ee1eb42ae80d52c522f347ae8c0a8c0f0a4416a84e30712210a274d33912c21cdc313861b0dce170c10c8ca881ab0d7c09680d50c0e48d475486fd1de21cdc42e8635071a0bd45d240d5825a15e4361855d09b230ac4c289871dca1cecafa961f071e1bf437f870511f623f494a87371de246ac43d9257183e182c31a81452a621904045851d16c2139406a417789d21eb42ae8931216e22947788177020e27f48f28b0682ef42dc45288a32392213426c8aeb02ee2bd2498caf1160625bc59c48d98c6a37b439b86f7286a48ea421cccd241d0b5616287b924220a44162838905aa1eb442182830be2157446c8b75179a2e9246cc5f12c521cec5098b7090870a0c16282910be248441c482d511b20abc2bc855d09b22b24498893315aa2b4409787410a3646d485b8fb716860bec45186ff0e0a1ccc421884d10b23a6c2d248d98aba0e241ac835d16062c1c85b88a52356162c427c16f29151ace25492368be30a4416285f111b21ee43598ab10f5a2b5c57b835b07120d44096855d1eba42dc6518c33114622940a3873f109a213c1868227175d2bde67494c118592b5e6328c5f13fa3032558caf7167627f43d68b4091b30b143d682c50f7223624f6c28315ad23662f882c5052223644f683891e6927b61c48e8505ab18d46f682d5247523662f882c505221acc2ae84e309b22c245a08b3b025e1cfc2ba90b71146229442c8ef12356486499791a10ebe03fc05386fd085e2cacaa692952acd1ca618987288d671ee4274c4e307123902246c0c709190a4616287ad05210b1e6f383a32346006a11bc2371e410a4616287b9058a17c41c486b305220d4416388d913da42dc75690b7114a1864778851b0aba302c0839197028221a427486fd014e31341d2954c93db146c2ae8c3318ca041c09788cd23ca3324778897b114a391c66b48d98a36521445288a3239221344fe84d911b205dc970828316b1236628d9485114a46ac77888a3109a27f42ba86c30aba1364606812f0e7e281474591a124321cf43af8bbf0dfe) (ReplayFast.packedGroup 6 0x279e136917a87970e741e549e588522d124d1c5b32bcd2686a5f92d8930716bcae4494f83ea57124a6cdf5218923c628f89e691db05f4b0448d78ac6260a435c6032bf1218e99680e317fd21564b08b8e8277044409d48418ac63bc48d5962d2b1116fe0238124892b13241639610892315fca77438fa3ce3a5a163c41f0faa0ebc26481111e01063e209849480ab16b42df82c6806b0e841d18490804300843dc8021006a0e3c38a871f0dfa063c02a812d051221541af8ee510823c343d1871f169121065eb8c2f21f215f4727933906ea387c17882ed175207040df828d05ea0edc4288cc501fe158442048558f461c7c37e8bd700aa04b46758c310ac6218c631835b10aa0a0c5d548558dfa37b4146885490c743e41ba8e1f05e20bb45d581bf051a0bd442880ff108121462b28e23024a435c3e6c3f701050ede2be87dc871f008401a87a30afa1cdc2b288d71d5643e41fa84db247218ec8a5811507820edc0c78ded051a2f5c3d780ff00aa06d4178835905122d244318c631342268c1c78c08837706ec177450d86ea533c2864055851201543d78b3c80ab0a245eb88510e2a1c8c3d18b3f0dfa49c447987fb21f2159426d857d00aa03fc711812521ae430c1fb954901062c140da8b2a80ab1bf42b18757129e25344f58141028a2c14053812b1c3e1f3402a48518512159426d857d22963aac3d1873701fe045459f88d7247234ec1e0863b076e37b4582828d10d51f766698949069d0ede727933912c2334c1a792a503760c8c177405589b60dd417682f1054a07040df85c321de153421284210056438c08a90d7076e01522e4c593212d14364b0837505d634440e0834f0fb90f9e1a78cd281ab12e41e492d508ea037436283ea806b00843d780d5006a0a2466f403581aa00840c783e70a1a17241448c550f4600d467045c98f460a244fd89f719c20e3c9088c268a1b0d641af87a305e233840da88ec87cf0a2459842d984ca57420a8c25305b20942010c0210f5a00840c780d502a214348c380ff0f3221441f385c911e22d1c1af8c63107a387c79548f1a30e03fc38f85c90e6e155c4b28b471de20d7c45282850b1a23c425789e50c72387c62249e59722477c5c543e78ada1c7c39b88d70f32461c97f80ff09b60f9c59f8af315ee2c1441e8d9d15ca387c56982f503063744480cd3b0bfd0f9e38f8737230e1e6497f83a501fe240457b89e51dc6182c31c81b515f60bc428f84b511e20d6445188a5114e47247789257243a4fb41f349e58ada1c7c39b88d725fe387c4f2863b0c02385a4f2c389080624160b7812692031c7c39b8557230e03fc4808b0923ca3bc44528edf11e218e45904901907a09fc574485182a214343cc918701fe32941448ce718520d7c42882f51746387c4808c5a907b15b438f873711ae4ce497f839f230e1c641a28d412196467431086748a1b143441e812d1ba920f62868b31050a2b3c70f89e51ba9143666c8b2f0f3233741af850d18a61d0441e828d050a37b45cd4851825a4d34a66415197ae05422e4c557194647920a8c1510f32155c39088510b92484470e8bcd16de3152476c28517411726047855716622cd456784af0b1a228c452884d1de209ec570834b24221722428c1510712023c2ab8721227a27c42c688a51de248ec07f945913ca46c22e4c851160105465eb87990e4233645978cdd14220d7ca2c8c530e8220f413f828d1c562fb2010c18f01aa0e240b788ed0b921e840108905024603fc096855707123f5c72c87f31de243fc452858d24d212942828151029e0d7c06395211991241609683891cb21fcc77890ff114a5214ab1850501ce053a010c0d5031e23b40108905195a0a0c56a4905831e035447680210b9227bc3d08557071205bc0918127022a32b44f68ad705062b24aa4858b27fa23cc4828acc93df17241c4816f011e473443445c9804227bc3d089f3195a17224f9ccad1d0a344c5b149ef804232b41418ad080430e240b780211c8e00841c4816f0f4249844f747dd85320bac1ba817b0fb927be0478b33166a12c45a886671baa2b84a4a89e480430e240b789f50042498466d40218f4249842b189f313de008466e49f5a4c22cba476c18f01aa27d45db83890f820e240b78e33025a23b46ea4c25919e3092476c38911da31641a8828919da3022719ce33071205bc62c835105122bcc676d2c31a312ede1c48bb70f8132961448b36976f063c4fa8ca519da0e2462c83510512316c5db8c2899db0e240b7812319da3afa4fac18f01aa27d41c4816f1c82391e09692611ba939065eb8e339666155c0478b3b166127d61c487c11c66063c1c4816f01aa2f5c0918ee919b2336c07f8c530ac627d2719c18f01aa2f5c5974e278e2a2e3a6eacfd7011d32d665a89610e6e4a5430d86e10dce43bc2e182191a7b1974aaf853319c747848fa4cd7803615fc7274cb58e465562656c3891c3e236224ac49525a9252608a8948976f0d6c9618383176e2e8a62cc9d926723162652cb3725863b0a62cc37928d60bb417882a70b02136c35f91d913f254b48714c498706514ca6789f8988f450c5c7c9f928d52d1e4b281511de21414624438f8ac604b4afa8ee5071e0b045a3450d9c3e284201ace83006a1432508c2851735063e787818e8fdf05ac2b291ad101a284426d858325e6)) (q (ReplayFast.packedGroup 6 0x461c07f871f25fe008464b812d107a30f4a2487ad0e6e3a0c4bc85df0fe60a340a28ded05de15843008c7923be18ea210c021192e305c0968c95084217263e78c8a8b7f30f4a248485906a3a0c4bc88e9057649c2210c021182e325464b89bf137a05343e0842106a223640b78d188843158c0968cb50dfa49c447987fb242605340b743b78f5e0eda0a9ce8302a50ede04887bd0042132c2428c1d0042306c1db8563025a1ee460c85111676304c60884bf083655942b38c0f0972108460089e9106a029c07f93210b7e1192210cc0f12fe26041ba8e1f05da0bc45ad828d054e268c03887d11c7a1c3a1dbc0210fee30041db87b908410ede010897f13020eda242c021099612142e4802105b2323c3dc8c99025a20ac91a42d9825a00843dc8c9905b231f49ad882b8fe63a0c6208e1f0eff0a1c5c242d98a5a31041b08979004e0a3464382ed05de099c16c45c98f7217243bf8563025a1b2c3e78b3b13b51dfe2be8e4f025a008436585110f9e320425f956518d612e43bf835118764d641b08835056625e23bfcc6b26720dd470f82ed05e22dfc15381c100e238f40d7870fa5ce5522365c021191a2d143bf45c98b9210842b180210fee30fc2fccb3b186d108687c856509b6158c99c857d1c9e04b42fc86cb27fa4dfc1eb870f0dfa1c8c38a927121de170c47984210ff615340a2834f01fe51b2387c5651426292a365c5630042321459d8c748bf304b401085f90a2231ea2e4c52d1292159439d8563267215f4727812d00421fdc61f851118721b2c9bf85c90ffa23d4ac4875f0222197c01580b71c8917262b28145028e03fc053914b1c8a1c5471e452d8afa393c99c83b6862b0c5418c82ec890b008464e85630afa1ee464d8b3b0e1e31fc1a88c432896121464884db13525324498884d18e612e4296937f0b9237b40da828d05e20d6485e45c998e6326c5c3863b0b9114b664490e30a5a4ac2387c563004227444e68b3b18fe121464883b786ea0eda242c12d00421c3c74f931d0a0a12123fbce832991172625c860d0b911f3e384877fac4e48d2288c5110d361fd44cb8513111623fc9744485900231cc0a787f5018e434c644443f8d2e4fea216d2e117010da687789f68663029c46d40d589b6282a048c0d50f6203543d780210996305c4de8b13137e325c2c185790662322c26c855d020e574c61e812f0e821eb4970838117020bb4178828d0526070428c83c723ca1fcc3fb884d10b20da441f925711260c3c0488649041a20ac465842d0e6e182c242862d2466496c6418d39087d1216636956f0a3a53d2216c2ed051a1d5c37e871322a613b4164897d1f5210b433643698b060a4c28c828d187a26fc4de884d10b20c3c208820506d21cdc3bc87770ece153409a82ad0b5618ec9198d3b07f2320c231843f882631e21b4cf050efa1dac3bf88a10cb90cc64df89bd16e5081e242851881ab008406a84cb040e2b8c1b483552bc1081e06a80211f8d035606a8207087e0db45788b3916060dac17682f1036a06fc0e08331194e2cba198cb03066215ac59288110f762cda198c2930662049c09187bb22a650d48f487370b56100c31d433195a22c0c3e786fd23ea47a439b87bb13e2047c2ef8cfb06611f3e4f587cf01fe02bc0928b2521ae1f54041443f8042325460b89bd162626fc61e8351087e329c645443f87020bc40e082ed25c22d8409288390dfa1c8c38a90db0f9e170c00b80a7042a5502162c3811d962842103c0d504220dd4162833d040e0cbc153843f1672252c2b18e1f0f760bc459b81c116762c9440dce3d11c61ede6548736887f03541b482c586ea008464a8c17137a2c4c64b9297278e031c6418beb19160bc48a08e9f0f82070413482c50a021474444873528be31b45808c7881ab03543de80211e1e2be45768b17087e329c588443f80422c6487c802115f210fc1ac82f105da06d40df81c10f7221448a994351d561cdc2d583f50c7510fea6491c9109a00842bc85630e7e04bc3c4878b061a1424323885901221ee41068b15105220444db841881ab1ef41ba802123862bb458b8b191c3e158c39d82f1037e10fc3dc8b11162a4504281851d01aa1e1c5858b3b0d2e1a6c5869465161d10fe2b18021127e25041db90f9161a214405780ff0f722c5433084b3087e1eda0b2c37101b205923cfc70924e1035639d8563004223ec47e88ff2356495c4458edd0dfa1c2458880210ac646ac3af87b9162a198458691f3161626a475583a50aca136c778893f128215f44208ab11036307c06a436d86da533c2c1879e876f43e426d857d05da0bc415387c500d60eda5a2cc190e12323206ac0d5161d2cd60578b7a96673d24118902896630dd41a2821129c24344153867511c64962595c10f05364da2590c26900fa2342580c68327852bde1c08e5695c3191c02d86a18bf606cca6c86a095af088c11282271f6a2f2c79044fb89f6095a566c01515992b3e0dc8dfe959b107c9904a898fae118a246c411091928468d683811ab127ee9a296408b9317247f849f7a6620cd2497c497125d27d61e78d0893e7013478e44239bea108a3f7d1c30fdd08be06c822e8743097c90040558742015219cc74f067127c61688d1692d300c44b445a18dba16824f0c5cd13c127be02e8a88877301341dc41b7ab2206da4f6c5312b99) (ReplayFast.packedGroup 6 0x2ee009801d01752cbe31f86a0964b3dc41148f6a9607025c11d926e94970f7426b4a13808a5012508c223017519a629b8668941b011447b840509aa020c47e94f2941714d48b64a098a6a4bea503c53726491fc65c1802114811846649802115710f96225910687c30afc84e41d78972327a0e6c1cd0fe2411a0e6c3e1039a075c81443e19db6072c77741ef83de424c1f28ef483df0f7c1f08ef883cf079c80e82b31f15079e15882bd1f31078e0f190391db607bc81441e383ce078c0f28ef883cf41e40f38eee8beb17d430849b785062a3a4bcc9b712f127de0bc91d5288d27962c18518936f03bc0748f5090cf219c77b80e71d8d252e4a58f6286531bd419486589347012c029846a9303455c06d400f801e34d24bccec101da00224bac9751d82037c763497581c603a478549739d0239b42728d8492ab44b48bb494b81c63b424a2c9451df207a483c494583da07ac77749418466427a1e0c3dd0781219e07780e31edd06ce0be90ef2af500062fa8613116e22e48c08867036600041d4493f80c607c447fd08f010523f6030808291ef101447b48fb80c649fc04141f580c607d446c48f78dc6222a46dc4b114711b7e36f930a91b301046b34897896236d2449c5f50c262274ad147e180721f841d4488b8bfa07dc9364889812602f4024812490f702c455244cf87ba133a428cbf319260a1c5c040bf844602fa420d4eb15210d86a6b8a7106c22a42400c801192920ee2af95308ff30d841af8c40885b10b467287f91981206e55d94791545200647b8c788fef1b4c2e38f1a885b10b45fa866117bd1fbe05689e88d3716ac2dc868c8cb319643aa4499804215842b18c7c88eb104c34d849908e91f3e9258e8311d11d462b385950e6e253c177466580422c544088b0c88eb15e443d888911f657c423a45c980422be461f8c41187204b428845bf8ac65872296c02f1fe5121679082311f6908de7f982371f6910b63318667197d0ede1188d6e85b3088c3d883548277088c24240b380920104092409181221ec4059409181660b641db8091085a02b42e4813a885b10b405982d9076e0244111852d1856282450380ad0b7e2ce4093812301fe010c0a0878106d61fcc17682f11d0603e40318d65038206d462e95e9069e2e94153856b135233340c18d9a8b7f281c50495e28a5b04ec09683b70e7602cc16c8091015a13b446b89e91376199437e87f3135214b209dc0b305b202441b6813a885b02cc16c83b7012210b42df80ad0b931d4409681470fe63a0c2e48c5d1c3e09e45d245c9825a1cec4dd94b10f7632fa2dfc09105b202cc21685bf0b9219961db8091025a02cc02e82d90e7626ec3e787bb185116fe04880b305b216fc2e4c7bb050233922dfc9a9012202b405983b705b210b4096873b09da235c4f489bb0dfa1fcc296d1f321fe472418283590f76316c70f82f112aa1cda216c16902771eec1408b368167024416c8021027631e40598223018210b40b78f2106ae1ddc4f286650f5a324a24ac3171c0904ee09d82d9012200843d68281192504ee16c8021182e0edc64a842d162604b42e482d9004226f44a4842d162604b464a85630122088c1ab8c17137e0edc4d4883b100223ec24a813b060a0d6417881c1037e43bc4d04495804216fa216c2d90122008413c842c85b31ef41db8091092a1ebc111835705b214b23cfd03b056241b23c3c2bd20f514b611180210f721fba16cc7b905b204b4010852d1832251460d452d825a0084296828119311b2e07c814a8a5b1cec4dd86ca85b30b643dc812d00421cec4dd87f70a5a30fa276d62711ad12561db80910f5e1254111802106ae3c3c5768b171622158c39d91410e121e7c08385030a3a23a44798b0b2392225c3c384ed0d2e0e943dc8b150d362c3ca2e8507219e519403e8d61259a1a4479947ef818202b43488f550fde198c3328c7c8fdf32643338c7a892b1ebc2b284db0afa088c01083570fde2c5c2b1873b092a20343dc8b152bde23cc3fd8127024646b486190f901fe0fec0568083029204bc70f8af8892b008458b8563092a2c3459d87b9162912560108b170aca136c2be82230f7226a458a86631a5626ec07f812b0faa0b5458584b926e91216799934b297244aa1dbc091076e02440108c970f760a046734421929212521dbc7bd00421ee41408c9a82a708441ba94d528260704598409181220edc0a9842117f22ee440d8bc306c21ec424284bc90571ec425e481b97721ec425e836505e207040df82ed054e25cc4ba812d0f9e01743dd8bf5279614445ef8be90fa315fc3ee470f92921f54aa4442182a60edc04884210e1e0dac176828d1d0e0dac17881b516e21eec1438c5a8e1f0dac3dd82f119ce06d41438ba68843054c1db8091067a0d94a5f87bb0e1e1ec417682f1054e387c1088845037e07049be8e4f0842503c6144421825a1f4419e842100ba1f3c40d4421825a108440dc287174910862b1842111e61fec0a2814701fe029c09290d72a811f4619e8ce50f9e017421088f30ff64d6c3ee8cbe8e1f0cf41b287bb297e04b45068ce705da0bc415387b119d24f2c70f82110382206c66144218ac61cec938875f0dfa197cac991e882a70edc04880210996305c64b870f1916108461e812d02a510862108021137e26f41ba82f10382387c598470f8842)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x132c1a08c3c8a47216c28590ff239214942918e7e99473274379c02115850e4600589d70f820e544eb800b0de60e443e04c9f868e0d046214c639caa223262ec34114e13156ac3948498a7002c53d834114a9311e13b8a4093af1e944eb4c45960a27d458349d793ae002c1c18c3182de1bca613c51b1a292f7e5c78717188d275e2c083851c424bf41678e4f0e6e16ec0df81c117be0f6c871925f0a8a275c97a4bff82fe05f419c899297eb1cdc37e93f497db05f493388d097d7137c4fc4be98aaa42ca5efc383299e18b49248bde85cb05fc0bc82e497bf312438b92de97bb48146834bad822e44d48fc83a516a630da5a2cc9500422aea59dcb551ff22d5425888a510fa51fa557c4b70962319a4fac56313e925de2aa89772a1127d643c88a51de246ac5ee49df82262eb24a7cea110fd24a639f812f10b11f6628e87d8924f0a2453e4861a5c228c2420c28115191f3e0988a708ea32abc0108c868ce732640108abe8bf32c5c0108a2a8b231614048456590822a320a4d33927e60bba07ec6630cce2c9a06ac6bd25f1002e3dc800a819f043c07e400b819e0524010800b0f5e2afa005c00b0eae052401080cf0f7a0ff41a88be9019e0524010800b07fa29ac3ab87bd06a2159406a90d7062a008449489270afa2f7c55286732a91002e78780cf029200845598a2900162a942c880cf029200845ef921114d5164606781490f46008453e8a2915823a1c141828d02a337b4520400b819e052401087a3158228a41af855b0eae002c9088a6b0e123b7470f88f514822184917400b8f7a002c1a841498f7a033c0a487b90f5e32620a4cf0f019e1ef42c287a302a2052404841518f722a320a4c7b90f7a033c3d18757162a326c5f68c7b2422002e3de800a819f0a243d780cf0f7a0d446158bfe819f0a243de8151184e16448e181510f7a309c2c8816b0bf215743d180d50f5e277cb068c9d188227244e292db01fe010c09783590ea231f405781490fe63ebc0678c868ea31ef464e948d190e3ebc8a845918f7a17e42ae859106860d042cf45f98f5e0ff464745918f7a1e8c2c887af193a310463e8b17025e02bc6c445918f7a1ebc005c00b06a5108e1428a4482a348443de875706a605443d1800b05122a444408c7e80170ff406a85670846164c08f800a8847035409182cd05b61d420a8c15107fb1594b0c4151a4221ef43ab80d506a6253c2c9859102d6047c005815107fa05ac21182890bf119961468e868bf3163c3e78a8488471b0c3328e87051a0bbc6f6826504ce0964097856300421e143ab86c30cca2cec28889e9084631d4053865f21e62d1412841518f7a0bb414692a702a20ff6125828914e1092e01085630bf105463de86c31d0e199450b828517d5002e2be8e4f01aa002c0a882cf0e6e4f04125854108361464861923907fa0f6a125c24b08c505462be8e4f267203541778ded04ca070413382592ba2054402292e705ca1c5c71e415180c6393c99c93dd02a2138468685190a9241bc4fa824b849611920a8cbf500561cdc05b87171c7a0542005d33905da0bc414d82cf053a018c39b81c1278238f423392e70015253e06a857d0246010c16682db05de37b439b93dd129e56842988594944b2c440108a2497e7008450e491f96160084510442398fe30dc5868c7d123e276a06acba50f7a03545f98423184f1ebc547442381aa1ef45f984230eae0d443dc8a8d17ff387c5e54bf39856108e06a87bd0846287c3dc8bf3151917260968af88847309c3ab87bd024e16442c980d50f7215f43d185c919362c545f684230b3d17262b1857d167630c421189d1139a31fc09282cd05b6044c0878d2305de1cdc1328bfe88470d043ab8e4f024a4ce407f82cd05b6044c0878d2305de1cdc13382650846172441a8b0d17ff2fd45ff4c318eae167a460cacb11822da248fce830ab6247a3fccc9d0ff22c5a615c5850f460242613c7af0f7a03543d18c9d151e2e9458b812d024e1644b0c8c8f0aba167c1a08c411d061fcc8804bff8c0237b431d81bf04b2260a5fac1bf04b200ac05b841f08ca02942a28d3a97e748440938a710f460d8454889190b263a1c013828d150e0bb409282ef0226043c132826708452fb639d812d015e52c44f484cb068230fa5f5c7bd143e4b845e5c28714690d5e3de8b1481ab0e245e5875717da0d5c1a88beb0afa4ce47278127024a0c542c9837505da0bc415282a70382035471e8119029638c25f6cbcb0f720a245f64beb85122fac5e587b917db1d5c010838924220d4c40e828314812fae144838917961d5c1a880210f7229ac5528bdf17d3470c5144bdf8f460084560857d06be387c1ba8a4105ea3f8c728849b095a146455683cf153120ee330883a97971ebc01087b905122afa5dcc4a72b2d2e960b581268fb315643ec4ba181a20292151ce1b1db903ae07380ed1d79039615180fc81bb037478880eb1ef1037607280dd1ebd07be0f78ba492472e844914bb7a7ae47525d5d05b1f2613948314ba5a12e3bdc1f190909737496c37d867497232e445cd4ba3844e3d425d0c02113792e6e78580e71ea12e4607680df1edd2e2e6e982311a692dce124809325d52dbe78b8f4f09ca3d625b1c1d103aa41e2337c66f1e412d4693f863a85af17840f982d6969307cc2028b45808a4f7259ccddf2651) (q (ReplayFast.packedGroup 6 0x23ac12b49018aae05149868dd491cf0db42c185851c9e4ce43e087210e6e0e0478a82f102263abc16b82e691bb160c7278b7691ab277426548a1896e129461a92331871223e9708b68910714ac19d420f8c86442c107483189b620c2420cbf1107520e60838cb090530a34064416d8e82155c0b644fba27613ea401c5df12011fa614e82ec8ea71d4c95547c98dfa1d123a9c3310dfa03fc3a2c28d05c50cc6097932f0e7e1d7c198830e8d2b029c34a43a38a3a491a163c3a3058d0e462f983908e7b0044450473380164e72382c00b26e90b5e6be82d685b3004416c46ff80220242379c01128711926008942e8c83004465b46318e5a36722e0c01123a10b8e00882e285cf004417342e180220b8216fc01105bd0d560088354869b00441a6435180220d4202ac5c100a917163a288dc8b5b0044731459f80224f5a2c5c01119a115ee2a98e188ac715fc60f45258936384a0dbc011036d09b613688d48a47533c4be450b8f72162a26ec5a91a790ec6a9983b0885f0abc41c441989ba27b201ac03513490b1e4a482c682ef00440bb43cb8086378a1d9c4e10af50e5e15f8d6887231b1444143718b5a260a1a9c29315410d2e2a9896e869300445f743479e86365a1a1c2af1a310d060ea8f1e8677158ca4c42e581b2006c96442cf8ea6223a0b2cb891d9e0eca080d34b28623cca064c879114615d42ab8741025e136442c839d114a3bc4082884d1fae0c3c0a3814502ea02243248101041a209441487c9083203245dc412986e20e5c008c0110f5a002c0088349025218440b28a8b069609fc52a416582ca002c094801106920084308834b0502132a094c165002204a4010834b059e09f452b42cf851204a60b2801102520d241a5884109950b2e8f5810f02264b244fd412982ca04a42ab801106920d2c265834305962be461f82cd825a200a165c12f0aae00441a4834b099602b40a38ef1114a42dc3b98779238e37520b2c7ad002104a600887ad00220d241a584cb25c257f2008c00b002204a46568b44825300444eb81290de6275c0948011195a3272094c011025205941a0827d09790a8e1af852282cb04a40108389002229fc0b285f9179a15445eb8ab482cb04a41c4835307220084008892d12560b2a094d211002232b454781291882493458b4129802204a41a0833b027241949e3929706f612f45478751018e02b425289c9138a4c0c08982e5024a39bc6474129802204a41a989c513920b2c1c8412980220e441a3935f02d20dc40b284bd019a006c6538947022604a402287e8802300446568525195a002c00882a3059e05bc16642db9bba438a166c3912c1a048c093811305b60b340a4859f252a56c2167c301195a00441c8800b06a60a8c49182cb87020bb469182f11e2a0b3c165829d024a0704020873720920944313859c8547249401089be802348444eb801107960c344eb801105460f2c2178c9f195a2a44265800b02de235c9308ef123063242217cb0906760fb6516802116310f2e90882a3002215541c883cb0042254450e835f0a1646cc652838d2a6200841af891512221bf4361873717ae4a54305863514f229cc519851b216e2d2c37f81e91686229c31f850f0e66495c68084a907dd0f2e39d82a3002215541c8895107da0f2c096910306b21eec0058c3087db2b6c1a38af887970f2c62e84ca87970d1c52442a3a38a0a8c00889d7061a0a8c4eb801107221eec621430d80422a02151d1c505450b96393811712ba0494172804726050a8e151838900220d4c0108913122e2bdc1418a328547471400882a307221eec538872717590a8e8e283910f761cec0088c3b0a3652145f488a5114e1bf48d592570a36155400587370b16182c31a86e10dda30d45b484b700e20fc491f83ef074e30e41e392b5186d02ae1ad81310e7e155428d90b727ea228c45286ff21fe21348d591a92ad20c34185875f0236357444d401185460e444eb801100422f5c55b851b17ea18d4054c283148900464eb8cad05460e44548812f1396273c2aa857517ae324426c851b1cee2fd430586350c662e1c6398815096e01c445188a5114e396c4948ef124ae02a405581450c623d2c1f781010c820f3400842a397ae10bc2aa83cb179a0d740108cad19821cfc1c886c30016241c4848a250a3606046528fb717ea42dc5a195310b161bfc30586351146229c28787331442285c8e4925703d21e2c1f683ef0c7e10c4151442f87960d7465683010aaa0e441a98ca51f6e54c437e865f0b8a4ce45958e4f0e6e186c3138a010702044c0cd82ed024a0a7402088e6879732b466084cb079600141c8842f17ae27bc28d90b727ea2fd4453860b0c6a18cc92b8a3515061bb403884b7035e0fc41f7811f09ca0f1c6c58518885f0e44093812305b60b3466143cb995a0e44045c12f0aaa15d45eb8dd509b2146c85b93f518aa2fd445188a5114e1bf437f870501fe1394305863312523bc48d59257024a555c0a395310e7a01bc053808b085e553463389ad07960fb2661c737252a0bbc31a948899830c044a8c223195a0d4a3f4c2230fd250c44a84cad8f760e424a3c2231ab2251c0bc87390dba3812653cdbb25ca04a22cfc59f072132964748cf111e5167e0da86351c522b72292c5250446167a629cb130042289a42dc537216914960058c530042) (ReplayFast.packedGroup 6 0x580c08887d518f612ec21f43b584161e141b6802100aa270425d93c7076903c610593c708ee1054105836d0aae00842938c81011e12942098b55015e574c94b88a3114a22bc26580c7110e21f43f3944f01e2323413c806f16fe18dc292452788ee1eb485b88a510fa228c44384770a4e1054105836d0aae0084ae992970996031c05685a509620a0434595fd190a01bc31c85248b4b31d45dc8c7a88ef1e141b6802100aa26e485b88a50c3211da293c20b278e10a404790b7114a186423b820b082a0db401085272ba64a5c26580c7015a1a2c03784cb0f5a57f431c8d91024a457439b457b820e2772293c36d0042129425d87ad190911de28d878506da155c0108055138a05fc0bc873b10e205dc4bf441584164f1c010836d122e0ed43d68414887f082c1da801b252e32ec8c3441586da008448b83b50aae16344528ef11146221c10595d3252e132c0638281190a31bc71693cc876b155c2c688a304161e141b6802100aa05ec4da929706f6031ca5f9577087e168a1c7c3d713c50e160388e9486773784173420b81160db401089930f0a015497087ad16d20a1c61f4055870a215c045836d0b06155c01080551886274464e8c1d027227f4648818518fe1aa464484a521ee16341e388a3114a4a5c44391ab018e32ec23b91f90a4e3c1a0c2c55717ed01561c2885706da155c0108055071e4a5c9e380c7041632ec19d8c87094a06142c686971146229445788871de21f9c1da86330faa15ec63e43b586da4f1c0108c8709b64a5c063837b0b06155c63893cd0a525264381433b80aa0e3c94b820b1976031c9e386c306da155c010833b082a0f7431987d50e1631d44d689b1094a06142c6869f0d3a22948d595312a2e1bf43838701180e0ed42d28d01116e088c30785a303523e9a385cb5511622d4a20ac5570042245c2c688a3114a221c77891ab2a62545c37e870123fe47e41d28b5318ea26b44d8841518cd0cee02a92971976031c9e3836d0aae008460984a50b1a061445188a5115e1a5c4438ef10fce0cec31987d5182215ee05780f100de15ea19dc36d278e008460984db252e031c1bd8583181e4f34294833b0e07132c87193fa84174a5c06393c706f6022c1b685830aae00843f18c1b191e270c4e38c87020e42dc25288c5114a061437e870b0e063bc434b869f0d3a22cc4ee88250996082c10893fb067e4a5487147e3a52e031c9e3837b06da155c01087e31902023c2528b55015e228c45288af110e3bc443e87e7031e490c635806f0c6614923f1d0b7114a46ac4fe9297018e4f1c1bd86c306da160c2ab80211c3e0bc45ad825b0a16304c25290b7114a46ac8718c0f067e01c4980868b0fc654c21c7c05501160db42c1802106a2310460089fd1876136c4038b5509fa30dc1c78c34900f0db4045802113fa30ec45291ab2a2e1bf45b0880691630e9445291ff23561ada20ad3cd082a14a419d459f982627f464344a989524e021c7d29102d90e1642b8bd700220db42ab8021070a419494b8055278e3acc0638113024a01bc03e80450082309c48b9269115e1f9c07880ad1242582a1c2c08b06da00844ca801116564b841c0896b16ee2da43f4811304f2049426580450082412412b42c7991a30644fe8c9881174ce4045416d899215ac1d791f3058e1c54544408b870a1eb4097836d1fae022c2c1816d09b64a440108e4f070a4ff494a86fd0e2a0e3c63e87d708410e3e0978fd70aae008449891a118ea0e3c479416da6720e140b687ad01160e14097836d004224046ea81070a36306c3198bf482db022c2c18e4f120d022e2cf8385025e1eb47eb808b0f4205b2045c12f01163f5c2ab84b709fa57ac458416d89b6138c1c2836d0b0600846398c7118ce05b41ac82f112f6438a403c42f0249167e0978dd500420db4045812f1072167c7eb8c108b3f0db404580211072303c25b838508521eb4045812f122222c2045c36d0aae0084045817f02f226ac28f84fd114a18642cf8177022e26e2045c08b09cf045c393895d1f9e44ec173408b870a1e840978dd500420db4613855724d2229445392570c32201c1c2836d0042309c09787ad011628144668d7118e203fc27384b1024a1bf4944408b8f5a0db40108c7f011631f2403c8e70042160c1b68e4f16560e1448b838112d61fa43eb880709962ddc081c0110205245e25b951c91cf25ec1c2c38511cd24562528c8491630c041b683510aae16344539257114a46ac2c18021024a01bc45890f7078e245437e92ab18e231f428f83e9074a2f6248ad1f9085e3042458c5570b1a2294778812f06da051445392570042309c6ea81071836303c9fa8bf509ca4a0a1c2c9d9025e0c041c282ed26723884458837305261e5c86c806b122a245c07f8b611201245e590812491634ce41c28b2b122a277c458491586da1614010951b06021e641a88e210b0616ec26a8e7121c5239e4738857025e160c48a891701fe2404491c4db0e3e4bfc69d8736922f24548f58857230e04bc1b68021120237540838c19050e2d6a48ac12f06da155c010951b0b1a22947788eff06da215c8c381252aae155c010951b0b1a2294778812f0b0a24040a38dd5014e041c7458fd709963414608485786da215a488c0ff120122c62c18e4f05ca59040b38545116124260bf817905c1241e4ef8f1491d7))) (q (ReplayFast.packedGroup 6 0xe9407f81110a3e0e140a28141159214a405393b515fe106c0e7802b04262e82163c2c700520b2c3dd8b3c859700a416380550aae12ec43c88a5114e3bc492b91e501fe2f643ea83a5163e147c1c2918f15a90b1e02a80291262059428f82c7114a21e43dd8b1c858f3bc48d592190c0e4aaa14fc96b2aa5059662a860727e9046e12b8253033a1672082c01f0d3103c625d8b2680ab1ec400dc7bb00ba006c7ae805481930d9c4b0896b1c79015602e801b13fa20e4157802901e22cf470f828715a9006e3dd80c9003601546178e1f050e2d9200dc7a500ba146c2ab8055019249a44528ef1053e235c1b3802900362eec4c6898b067a0844422832f054e387c4b5820b0e6e32a42ed8e3d12ae18ec9e28545027a500491989808037006c2bf805d025a059428d855724d2229477888d700aa0d9c0648e3f1c3e533c72791c112d60e5491882a70422082c39b8ca91c7a0a1c5ae401b80ba04b40b284bb0a36155c93488a51de2041446b805506ce228c0648301004238fc70f94cf238225ac1ca801b10ee14441ce898f0235006e153801b176a30841088e3d04161eda14fc0c900522bcc064802900aa387c1438ac682cb12ec28d855724d2229443e8164823b004465c411ba1fe555443b87f5082e0d8c08e811b2429059605786611782146c2ab9269114a46ac057866113221d6446640c997a20156014855700aa03246058af5249a30cc1b9836f184a1e5a064c165019201542ab836b053e0dcc3cb88cf0d7e301214fc05502ca03241b5805d0a36155c93488a724ae228c44390ff181a470417882930f7606d46048b590976265c602857f246614642a78c0282cb1e9402a80c900ba146c2ab92691146315407f88a51de2235c8d5884d005216145d7812323820e5414683308193015402e851b0aae49a445291ab1de200a40788c550e7e3a2c99780ff0ebe2b64053865f024604941ca8e9317e901563dd82c70192318402a81650f0a0a0414f416586d61fa44b582c7019231844d38055025a155c02e851b24d2229430c81651146221c87f802118ca265c62882cb097a470404582f1053602140df80ff0056233410980d1189a0dc44f342cb825a017428d855713aa49a2163c0c900ba146c2ab9269114a3bc47458055249a0a7e3d2836b12d6004425e855700ba146c93488a50c3205940108a152382022c178829b010a06fc07f82d1005649ec109869481931eec064424ba09200440ce819b1bce170c01a82151bfe094c0df8b568193015402e851b0aae49a44528ef111ae18640b2801100421e94064824b000a393c1b591c112d6022c178829b037e00ac109808501fe0b44a34927a810b0014727896b01160a6c17881bf0056084c04287e9254e004409293dd053e0b9c127824d23aa192c0498272853f378416985c30e6e18f49e0927f067e0834412884705f211b46c0424b8a36155c93488a51de2235c09688a3239243fc5e28bc9060a0d6495392308193004402e851b0aae49a445291ab1de2228c426957318aa1bf407f8bf505c60b9c092828d066235f202ac7bb00aa00a459e8029160e017428d855724d222947788e8b00521e945a08829238101563d287bb0aae017428d9269114a46ac77888a3109a00a4125836b254e470414680c900aa2c141438ac8819300a45728ae901922b6a125c0290aae3a2c622420ba516178c47141cf81ae0e3a0bbc011053d05960bf817902ed03c60148aeb13fa2c1a045c0110226066c09282e70082475410a824c80ab00442ab875318a900a6014836d0042022c3d089cd0f5a0152045c20b0272022c1b685830b0a0084078816513b21e644ce8bff23fa43dc0638697078e4524243860311ca073c64c818518f5073e01084bb10f2228c443847b190e220463a416581e2136c105813900520db42c180211936215c2b6871f230e1d242a680ff082221e421d88a518fe3bc46a088d481e3082c1b685850042073c3cc899d01e20b1c0e785bb00420db40e7879902ca023c4408c8e82cb082c1bf813900420db42c2899d018e12ec43c82810996353c4528ef11146221c0458bff01e247f434b879913b2160c125834b08f211ec2948411078e48d428c8c110a62138426f8e3d02c9092e010859e839f082c014836d0aae00846488c9b10ae146c25d8589114a3bc40e78c1d0af6574c26541cf86da00a401089cd10ae27440e7820b06da574c1bd82cb2bfd073e014836d0042215c1058c9b0976155c28d8589114e495c3a48c73039e4f1c64441cfa0ca27440e78c63170d082e014808b06da008462187990f42022c1b68021187e00a4621820b18762f5c1b98c4110f2092c45288a724ae2db426d88a1186a147c61a858321ee0f1c4ca8993070e2f748ec87968417022c1b680290042310c3cc808b06da00a40108c430f42022c1b68021188200a46218c3f13fa3004105899513260e1c165828716d1082e010836d011630fc43c88a724ae12ec28d8029188616ec61a8c3f1872223c0e7c07117c503c60088bce805300a43d6802901e210543c2836d004201544e281cf030a26ba0e7c17902f61f544218633023e02040e7895a805303c410581390b060ed43a48de5082200a421dc56d0aae2d5425880af114a21f421d83a5141e13da014c41501e20ed42b69493041600a43a4813906da00841bd93c7111a) (q (ReplayFast.packedGroup 6 0x1b5485641838d9a1b5c85540c1822a461a045cd2f1a51006e3d8808b0282006c53f801b0f4a0db43dd8ac3145625c455f408b8f62387c0458005003612f413c8a4281171eec3d880050036387c25e80290aae09e45d482cd15a9006e1b687570182006c002808b1432060c3d28a5a8307030402e90b7114a46ac3ab801b0aaa00145e68a4917a2291c384951681171e943dd80c103061d5c00d855517a20a0404541838f76060c9618184830703040c2805d0eae006c28d90b7114a46ac0c18a6b12ee387c52e4185818201743ab801b216e22948d587a506d2060e384953f0829053e39d892e820b3ccc8b7901481fb03e487e40c18f760db43ab8bd70f4a03040a0836509b6155400291c11c3e25ac1468105029e2cfc5798ae515a6060c0c286fd0e6e2d3c21a869101fa2c9c75d8de92a620e54ad088f3058e2c720c2c55524e223cc47791e7107e0b2407f92692ac6147c07887d51639053e3d280c1020a1d5c0a0836512d6387c002814f15d221e445291ab1076545c56f86fd086a1cda0a7c7a513ea0302082c75702820d944b58e1f17ae1e940028105029e2ff407086fd0e6e10d40c28be0829f0414096875702820d944b58e1f000a105c39b8b4f086a053c4b294a305ae308a0a7c12d0aaa1fcc77887fd21fe472445288f52ad6558c1da95310a0a140c28f8667029e4ba4650847127fa32ca20bc6fd09da0ed44528ef111ad0ed6ab595630a3e32bc9fe8cd4820b1d5c0a0836512d6387c00289f5020a2efc1da8737086a0b2c5d943b58dfa0382082c7570282387c4fa8005020a1cdc5a782d712ca0dae77888a510f10b5e07f919520fd04163ab8141000a1bf40708879114a46ac573875b01fe1984092870f17c90306002836b05e206d420b8bd705ae1c5437e836b05e206fc0da896b19ae4704a678005076a030408287dd0afe10ac5568ac12a2e12945f8442ba92e23cc8f384bb2ac50416a7d8104818300145eb836b299e335c4b582f1037e0b5c37e8715076a1c8c2e181b52732001406087570d2210ac10e8e048857001434883551e650ed652b8a5b097625c4ab18a491146229487f88872356265c1da87d114a1105e50c8a2904f6285a16bc36b12d60bc40da8737086a001416b91c117ae1d5c20b83690856198c3338aa4886b26a42f8442b800a1a440608ebb092a0d521b4c3691461105e9188a56882b545c56043b58aaa0ed49ec951715510ed652b8a5b149e1ceca26439f812229a21cec71512c10e4e3119406800b1ec400243718a8614f491c925a86df29bc0148c2c86cf45a49c1940523d1075e44b81d7195612b465f433d856a4682150c5850f560242105c5b30c4657920e7cf8b206a139481f413d80f25032064c2e701f20b82002d18f0009022e5608a29179a29f2002c7bb0f7a0db406480050f4a4704146808b02822dc45688e87174d03260e78169000a1e941c9808b867a04f2002c1cf072a0012042c7c925550016042808b0f4a1eec00280908117050402a836705421eec06440858f7a1eec0e7816906de470409e8005010a082c1ce4085850e2ae2002c13d06d60bc40df91c112d6533c1118389055e00145eb829b1c9e01740458085005627c48a98213049a093c39b95c70126176c6b6420b8aaa0a4c1058bcd06e1082e53e8a1d0976558c45188a721fe221c92b899714ee15fc919851914e60f1c28f9284827b0dac17881bf238225ac0e78169299e525410882a7108a03241058e4f0e6e32a42ed8e3d12ae18ec9e28545027a48cc06d940086df1eec3d2836e873b2afc53f897114550e4e51f8a43146629146818a16839f048c9f18011067a1eec1b591c1291603e48a995e923e6073a1c7d27f0bfd0c161828ab881e312c40784385805202421b8c28714510dbe1438ac086d30a1c53543318a9214dc232824908c507b61988ecd03da3eea1b1c45117190cc60f081df1da90c16556847d1451032619e94bf108a08444b5937d065e0a9c064943b11c609342f193791c9e38f4b0389568193084419e91e923ea0e7c8b48051049a093c0649607130d045e08b872709ce44f4173830505c50a8608b80110e4e4984b0c82e705c60e4c9be832b05421c9c484801105a2066c0ce823b23f247fc27d839f130a0da2182c2d127dd0be621a842b113105063d28140856712bc67e93ab2ac505063dd82b3028231841b582f1036a0a1c5ba42c7a3ce12a20a0c7bb028104168a990db020a04920a0c14105660b1c02a82f9030a313a17cc055028206142ab873b025a440c1ac82f1189606d41438b6a859712bc42042c780aa00a40c28afc8567050415982c7249a1bc466442c7856604bc0a080291fae2ca2159c141058e1eec0978fd7249a01546638879114a3bc48d582b312c90b1e0a087bb025e3f5c02a8029164e21e44528ef123564864159d2ab01fe1bf49d741cf824e048c26d836b12d647049539153286a1cdc2d593ad0c76568429791e882831eec0a040e1825a155c39d95170b7e2fa447488f30a0a43fc8f380e1029d05060a08055039e1f548f980ff22a62e5c5a341cf80aa25244d4836b238225ac17881b5037e18ec041924e828b3ec41598fb282831eec01482c7160e01545828c4515b605043d28b088283252443c88a724ae22948d58ef1097600a449e893b0aae1ceca8b86fd23e6341c8fc8ab115f6) (ReplayFast.packedGroup 6 0x239c04885c10ce62a341ab8085242230fa042c8351d063a1c07f88e9010923b669c80548d131a2402a48e78f5e0db209dc13b1c220152308cab30042323208dc11b00a9170664d802115810d961b285c086db18443d28ce710a63394308800500aa239c62d8ab906da02b44f48b3691cf18445e8861105421e944734869a7f209ba429c7b10c2120f6a4a80548fdf0dd43e4843f86ea505a0a8c7bd06ae05442c287a301222a34151cac10506290470f8ded0cca29f20a8c7bd06ae05443cc81530042184433982a1025a246c64684db0aaa0dcc151851f18de48cc4678c84854700843088673025a246c646956b114a3bc44b280ff024a316461f835127ea1bf421741538c2219cc2aa82a1151a054c5598c5914fa04c41ad843f17261cfc37e82b505ea0c2c5208853227a479cab08a9882a71844150814d247a4daa0a8c7bd0c224ce41ab87c10fde01544348a8d15820a8c0a8883d156642dc45194b5018e054a0a8ca8d15820d7c1508a7d1d0e0e3414682f502a121a63de83570042155c64d8bcd187e21a441e8c8c90d33d7415047ef8c220a8443491870fde0084a764869854203fc30887ef004202b44348f5d172a31ec64691df2a351fbe13e8a8c8f7b0d5c3de87a50f6223b4002805500362ae46738c5b0fde3392476c7bd0f4a2f44150801b11cf1a7455c435791a2239c1ab88ed166e006c58a48ed80520db4308435791a23c3c1ab48e791a22396546801b0f7a2ae2471ce55024649e408782e51f3a00aa46ac0cd014923460108a2907124b8414187f0919b1d6c39b48b3867e08946e94347868e404480c82b5202522c68c08954915f00140108b81005205ba450cb6f046a3ea484a84e52149226684c8233206d225e7f982331f690e561ca8dc2911f195c2e141b199ae06c20b4ccd702d1223666b888c86e3335c1b842cd99ae0b3208dccd70235220666b93f690f7335cae3411d99ae047214fccd7053d21de66b955290e3335c472416d99ae05b2125ccd70495215e66b8bec8293335c0a4484799ae3562422ccd71735210e66b8bb69083335c4fb41b399ae06ca0a9ccd702a520fe66b8b308843335c21042c599ae0b1241cccd719990f9e66b83e69057335c65a482999ae2d8240dccd72c81201e66b8e3c9003335c78a44e999ae13a2219ccd708651fd666b8cd28ac7335c2b1426d99ae09b23ebccd70fad1f9e66b8b888a47335c29147e399ae41223eeccd723b106de66b81b68e57335c39547d599ae23b23e8ccd72ba91f2666b89a08f6f335caf947ab99ae52423b0ccd7145d1aa666b86a8838b335c0e2475b99ae1d823a9ccd727750d3e66b834e8e23335c92d470f99ae4752385ccd71e091c1e66b92028e07335c877470199ae234233accd70ce9170e66b85c28057335c01546f194c600a457745af8b5e52a235ec5df09951a7e4a0903888f3002c3bb87c084af095c23c42118422015234ec2af01210f861f090368d332c340108a22885b10b440d80050042200234ac3dd0c751a2ea738c6d1906127c64946818f8a0bba0a2c681126a0512340cf7f1f020ac47bd45ff8bc650622f8c0110d0217fc1cb85f10e6e178ca0c82ed06fa0d42340c5ff072e0d4499c800b0f821cdc2f18e268bff335c2ff85fd2672176c32585c3072e0d4439a89608c7b002c50b8a35148a290c8d98a3e8c1f181c6e78e65057238da303c6071af237ba303c2b1057e39222ffc39706a251ac2f845f580161f022f8c00b072e1f022dfc5bf1e9a0ae47a245bf85620afc7a34397800a0154008800b0f4a006c048828115710d1e1a390590562414a1a3c2bf05724142160ce0517f61df41a38397058235aa2b8c4f10ae1169616090448b3f0afc1618f9e876f38246ed83b71e9a0ae4798459da042410c15a902a8af700143d886908a9f38047014529815a21ea293d36905c9149634080548a1b0084489444182fa05e4220934b00a9093e127901500a90a861508a6a8a07350402a42a18042306428182a11851140e281801b1831140e0108a6a89f73f240fd44cb8a6a4dba25eccd702fa499a254d153286a1be43c14495982e0084534447ba8461f0223ccf3300a9094e6c9825300a911de12192a288e300bc7f98ad71f95095612a939500a911b620e916108c510fe2aa961686771c9419d442b86ea170220bc2a3245506c614c82e11bc214320b4c9612a69050635e8eea8253382c173405580aa10ac0108a5880ab10ac01084cb087e015404881b108560084265843f00aa2fe420b855d025205a4571842b0042132c0d88bd10f622f0c25e8e83106a23a407f8e870f924682094c42b0042132c0d8843f00aa2fe4094842b0042132c41581b115c610ac01084cb08da3ad40a0446d8856473441a443f822e10ac21f8091085510fe010843e82831d5c01084cb02822f0a215c1b114aa10fc23b83890b4610ac524846d036205bc2388a5b298a286223bc7ad1f5910ae2388a5b08da28640d88a5502622f342bb90a70aa6154425b842a88e31e9426582890f42295a236c1b114aa1c4421f41b183623f1a21fc01b099510ee39d91908857105c25e8a4d23be293a20bc05d099600845294183830606120ecc1d90be9105663c802115450ed60108a9e86d3129c2508c6e85af256c010890c859b05f499842c99596008450b42c783820bba0c2ce9d0d9e)))) (q (q (ReplayFast.packedGroup 6 0x384008800b14d21e9404840e1803605a4008836f003600440b48a5f029a006c0088169028e306c2aa82d9183a002c070812d02de1bf47eb837f182230548f991f9181e03fc77e84fc828f00440b4801b0596002c4df83450052155c05689b902de04b41bf8fd7028e30546088ef123be229427e8c0e85b300440b4801b06de0b2c0088169003651aca11869718261f6c16c437f805226e45f390b685b300440b489c0859705a416c801106fe0b2c25a8c1d249a297a25ac79907930b641a8437f90c226e21b7c9b905b700a452f42cb802205a416c8c0082d300841c48011001605a40a684b506a229b416d83c90542161c530837f06de1aa41658a628d53136c09c8583267247cc38a92910fe90dfe01080110b0e29840b4814d096a0b6c26d838906a204e42c1933906fe1f4c35486f1252221c2354c011004205a41c484b506a216ec532837f0fa61a5c94b80c70695161e00883c9054200840b4814d096a29b416d855507120d4409c85830b0e228c44386a914de0dcc1bf87d30d2e1e3c53188f10b7629923c7c4db0ad620c42a6949f14c91aa61e484b509f70e2400587850f810f26008802102d212d4536838900161e841b783c914c613ec5308e0d114a46aca8b86fd1b0e15de1418a3089f74a5400880210792298c25a8a6d001605a41c483510f420dbc39d814d05b615542c186fd0e461d744748887252e1e3c87b80c714ca0f1ca3b43c9802212d4005816907120d443d0836f029a0b6c09c85a326721a0c3548421002200845328169029a12d453682db0aaa298428f93bd0792127445288a72356495ca8b86fd17b912d600887ad138d05a60088021071226e40b48a5d06a213ec15084b50f3229ba25ac0210aee2f3425784b50aa2298c53091df14cd13ee1c481690f5a0d420b4c01109f60a84010816913931eb453649c384ee28c20b4c011071213ec150802102d229bc4dc835f0eae155439d8ca50b461d7c32f89c30d2e272445194b5018e24924e4d4852ac6147c2498b9f14c1270e010801102d229bc4dc91b30dfa13ec150878d1146521428f929514c113ee008802102d229bc4dc835f04fe0d1453685550e7632943af91f10d921e320b4c011004205a43cc8a6c82d3004401093390eae3a8c1be946b05421ad41428a3102d206d487e87dd0e6a13ea16dc9b905b6218616c80110052297c141886085b30b6400242db937200a40088a6713724a5c1bb80290b06004499c800b0aa242dc45291ab138600141a28a6d13920dbc76e95310dfa197c39b872905e21f0430086270dc218cc06c82da939300444dc802914be1e844e3c2890541270e4dc8029002209f44e0c01b14bd26fe00887b114bd26e600889b90022002c00d8af093732bb40108a1a936b29740108c009363195c11049af987a008453d49ad8bce1a324d5c2a500551f1e0bc85eb0e6a1c3c10080450351128e2f387c6893f0ddc19a4185830a2aac24f8a96830b12d42518a928307060c3698184934f18d437748af8c12170a434c0210052325241ac5e7034a1a0a3dec94708c517162e282ef0382170a2e0c7bd02a20a8c54685c110d22c544578835249a06c461f48af8f820a8c2c2883490d30a8c5468029106906c6390829905c60b8402781b08447088c4344055915e0152094c22302511f1e11187c68b5f088c2d749a584464afa080c22302010b361668054820b088c0824331866201524d0d36100a9045e111811690f721ec02a41038206015208ec11d00a923ae475805486c70d8c02a424b84960152002c00500a9265e11192cc932b088ca5549918446487a422c84500a9263e11193a6931b088c6bb469b84461a6a318c2230c61262e11192e48dbf088c36f41b3844606ca41fc83f00a9261e58080548de71bcc02a4985a8f60152415c82b00a919263248054900f201c02a42d584460b524c1ceaf00a925fe75c805489d313a402a497d844653a2061c223018525de63b80548177088c05d46418c8201521a4c34900a924de11189368f87088c3e149718446457a4b7c22324dd25961118d6492c7088c4b1495f9a0a01524aec2231ae9031611180c492b7088c8f745a18446168227ac22309e9255e11195fe92ab088c4af4951a6aa0152291c52300a91f8e3f18054813f088c04f494784464a7a32dc65b00a925069608054927b088c5d847d18fa2015249dd57500a924d6111957a92634fec02a492d84464d1a494c22325a12496a008054903b207402a49218446502a489c223254500d601a80549223088c6be490d844636f2484c22317a5241e11193908743088c1d0490184464572477d34f00a9239e111911c91a3088c88a46758cea015233bc67700a9091e12380548493092402a4193832601520cdc19b00a906a611181a8848b091402a4345868a015211dc23b00a908fe11f80548487090c02a40b981720152120c24100a908f611e8054847308e402a4215842a015210cc21900a9084e1098054816f02dc02a4191832201520d1c2230345069611181a48343088c0d046838d060152348c2230d211a4e11186928443088c110425184a20152343c68700a91a163428054832b065402a467d8cfa01520cfc19f00a906760ce8054849b093402a468d84461a321aac22306a9168e11185a2869b088c1a64217842e0152151c8d100420a8a41ac7bd151a) (q (ReplayFast.packedGroup 6 0x19fc0b4831f06a9083615786a50c0e1c3402a81ad041e153c703831d088a1db42f841ad9316593c6bd84531a0d015610786a500161c340789023035a0ce476c81e90d9240947d8805504d2038c7b34055800a07e41448055146906b615884250e1a083c0d681e9046106b6352823f068e409c07890230b9e1c340d6900901e2408c23b88c3119644b4419889b05163d9c1c58265203d06b607890230c8611dc4619181225a06b4106447781e2408c321866b085222fc7b380e304610ce608f8fb0862b19542e142b1841e1c3407482319f62047c76c420f841e109415882bf0e1a03a418a8fde841f1a94118800505620afc005870d1b96083c45f960708ee3db40718161062b047c776420f8d4a08c40788dd9047e0d1c32181dd0ba60014214820f06a21d5c18a866c841f1a9400582bf0562001423b842901e2376411f83470c8607742e98301068a0ce43e086c30cd6083c46380032232254a23bc16f1fbd08c615882bf0c0e1a941188dcb04660894839905308ee0c748a6831f2221030e2b680c288f711ec15f82b11c9511ee6f882b51b9910962df849486f3399c15c8dd0846308c42df43159186231c89691192162000c1064145800a002c0a2801106f20c541a887130e3e1dac38e816f000a0d4407880112672048ca1a8d7b05de0bb412c85c504ce557c8578250862b139418a920e86f3584c5098124862b0c6c15286f7062a09dc394800506f2004499c8127024657a4031804309e239ac391802b084a070437b834501e24ce400580050b86350c3e044258a9a1f1421285c2828b03c4008933900160014272847b24f205143b9835106220c5c18d812702460a941788ea70a4a01ec27887c1005607c42c0809904a114ae6cd8da70562369223dc0050f5a387c1a841458e6a13940788011028a08e40c9927908f624e40a8447b800a11ec295877306a114ae0058005068a1f0223dd3390f320d443ca834f19e9051607084e5028a004499c800b000a49e493a80a91a3a135c26a847b0afe106c2d6887b08ae03dc2a683730ed61f0223dc4e501c20514078800b000a0c244af846706a211ec26a45258a72145427dc1230796049a272c00b000a05ba252c6f90ea9125679782b51e6d11fe38387968847276c258849b199501ae03589e4829f2a445478a851516053c54340a9801655bc054858718a50e7650b80a9146902d6149860e807300e4002910509ca21b43f280b5011f00840478c8a848f15fc23f4241a0023f9415f8fb882d3115487640f184821b9c07882410a4a001436e87370dee0d4412080f1062205a2078c2410dd60e74005800502de091c0788d1d01c1105e44e918c848309041a285f0876b1ac4591439d8eee4ce41c0896b04822f1c3f185f084831ddc002835083af3c9406f8f6481e3002c00284fb01e2105407884950152108c249800b000a1a0c1b684b9094e075c20b94651635075e010800b1d8a2aaa078c4fb092a03c401084bb094a075c3418aac83af12941da40f18846124c120800b000a03c486680d904e6543c1bd81d70a4a0d42078c4950152108c1ce858728ca03c21cec4fb084614941ce44fb896213ec24a80a90042002c259849b06da2aac88f8a2689f71254010800b096212b454b449589f600140058423092a1494258800b15160d44a3586fe89f700140058423092a1a0c2928c79155e129463a911f0739125624c84952add1266258855a892b125424c9465097631ea24cc479122912561b68c7928ca11e21cec683000a0d44a3580e10d3202a45428c7d093204b448d89db18fe33cc1ac839d02d1108e211852b092a12ec27d45f5804200a461b8c7f249a1a6224ac4950d6217c22c3c4bb096e2c72295c52b000a108c24a80110b0e02440058351151602a49e38c528b0f002c0028689082914ae24a86b1001614ac2adc4b306d914ae24a86b1084612bc2e0449588461254008800b000a14ac20a809109362aaa295c4a5000a12c41da8c7489f714942e0449588461a0c34480050be9108e357842288f312ec2538c82882f129c20b41858d1600840c244238eee17c220bc00b165a02a4641438d9b3235cc15b8da2815302a4180838906a20dfe3d6879905121702159c6e708f102a605480210016125451f82b30f420a141b642b381c20084054800b092a28fc17a837f029a0e2455e835f02de489a13bd53b05dd054e0228de1035102a61bf80210712004400580a904ee1e643d0815300420a1470f8a4284ef0dfc70f827706fe02a40108a43068a09fc3d685c084ef0dfc054802101c20bd420b8ac304ee0d12054c0a907121d5c1bf814d004213ec1c684950566108c1bcc37928d64ce400587dd19f10ace3ab85f10e52168c99c800b12c21cdc3e0860b06f251ac1768697054a0acc29584e319f114ae1bc82f10e9e16046249423087e3784316825121c621ec26d89da89f71d5c27d44959c3e0dfa1c6c021071200440058153158102a61bf8e1f071a0d7c01087a101510e361c487570b460dfc0a6802101c24ce41c682f50f42291431e843b0dfa20ac51e438d8aaa008420b838d10ba217c45591ab23ce14aca42875d0a3e1bf43d0929515390dfe1c4835100421eb4493436fa8d61f7442a435b822200aa16cc5a704150b2e1ad920682d34ce412095030fc5051e2ad8edc81c303840058011092a) (ReplayFast.packedGroup 6 0xe421b800e857701cc28a8735081501ce039803900223a02039c039002239b411c803900220f746c2897300e621948968039002205e428a82bb081239c472980e71ab50aee21b803900220aec2e991eb10450aee19f8039002205e426d8515000a09240c8819d1cf20b0c44d82bb1ab6394c20544378066062a161c2c305060a1c64642c396fe0a245ce42398072003e008800e834f206469a40398586054c0bc81a70586011421b8239067e3a3400580051aa615142a084e100ee00ac05280390d1e206c0b74039801603c401c44378586256402281a702f2138421b85eb0a42284ca0d876f0056084c12944378586256439b43a9842600aa1c6c5450a86127a161cd5302490aee371861d1bb900e66928db71b5e10dc01c41a7809614540d3840b0c72562a0d3c081009637840d340338a2a00cc15d82c3134a24f42f0808108150b0e15d80330a821454298846b1242241c022955c857700cc2a085150a620aec23585e70586102c040898c85870044044833f0c42134215dc2c308b200440198b030ba5089e19f8089844e34d2019c38d1aa61504298803308d61a2426d84df071a54e415d823d067e0b0c26384290073136c6928daf1b7e35cc0448038871b0aec16184c70992048c16e81270c7a1cda15dc5410a6200cc235817909be201c28a82bb023e188420542bb85860014263816f0a8214c4019846b09be08f407886890a86136c270838d2a720ea4210897f055a361474082bb1c750ea60108029192a305c7818c8a871b00140b781790a8a150427086412a22235401540338586131c264842907ba05e4270887b00ee573c092800502de08ec19f82450492136c270814b032239e473685d1071a231c89083a90066342a1c6c643000a19ac144885100522f2a161c5410a2a14c423184650812101c4888248805f00bc2df933b002236a2017cd991b5203842d6834d0b460e346b98317058600bc6df877d1b6d16fe581802f1b6d109621285bf1e6115863b680c901f21a9400d4055a036373402a435597464172171c0fb01ee0b8a09fc34f01361d4c1aa813e8abf07c413843958ac2157c55d436592421ef2112c7bb072a0e5c0e783330ede001434884591bf21e9439a93a30dae17020e7c395000a0e5c4598dc506ca0ccc0e78d5105a9073e0028333044a01240e74365872a0e5c19980052c9e19c422f84610f6a1ea44598dc50f1e0b9c170897106ca12923c7d64f003621cc6838d7b13151db61738873003508963ba84610d21073e8fa8333000a01746fe8bab044a073a1cbc7bb072d0e560028395049d1c6604083c28d5b12ec2538aaa8cf30b44a1a40d787ae035c24542d5ac9e2844230809501321d9416a455b8bce141602781a489fb19442f38692884305b452f439f88b2593a16dc0412441006e16d87bf05b6006c3d4839e87131ba412b42db8f5a05b43d08c1d05b630443dc8c1714be00a4576933918361cec1c488d71de21ff445288f509fa42dca928c0f182a197c210438982da0b6c6088505136a0384341821104a602e405b83888a0b05b43dc8c1714be00a42828aec85b705b416d8c170f4e156a2bbc16d0ab7024452f42db82da156c16d8aec8ab705b44cd8a5e8a0b49347518c1c892f125c94744aba5022254255416d938e3a8c0b643898422156a0b6c9c7004229bc2bb8a1b071205b44da81310f7229a485389c882db0084356802114de15dc0108a1b06be1e3c451816d0eda031c4e49485116a1414965416da16e299c34b86b10d56299433c8a6d0aaa1cec9de892f14c205b45314679a67203843a486790e32379a3b6c0210ed91e3e0108577143652d43c680c70d2e1db695489c3124915de4e380210aee3a8c5374577804215dc356c7b914d115de01086ad0702160c3b68e1f0aed1db60108389136a0d7417687ad05260bc453690e30aaa329428546ad80421ab453787b90eda29a2356c3730d5a4bd23b6c0210eda0d749e38a5c8edb008488f8a6107025544451884d07124f1c06c89b525261d0409587fe8ed7154caf6449581921252394c1d50fed1ace28f86b282db4ce40b64723a84a0cca37fc6231a35153e37c854e863f05ec18f420d82fa0832378c04b16e51abe702825086674d2c12642cf86ea52fc3818333059e0a9c2e1417f82fe1bdc2e141b782ee06da354c1d511251a1699c883e8cdb1a14422463d83ee283220cc5450831126e00888428523126c1d3829101d2038c4a790dc85230a4406f87d88b0f06d42c38dff0fc60654127433d8fc6046a165c2cb1d063a1c474833c8c0f013450845d3867e17161148e78876305f42d885b90ca20ec22cec8e7106a119a2bdc04b0af5161e2d985a7159d15ee02289788ab70dd4a67843f13560cba2a7c32d0cb114e66e982331cf1149603084bc83af075c07380ed1e1113964c48f6501c63b4a075cd5501d606ba24ac79305521a9223bcefb04663b6a179c2f309790d5607d82e2868f1a242334339805228d218fc09300ce00aa18ec34f066d00260758d5500110ac61c9870a81d7355407542318d362f64a9c420f82720d32106c5fd111d06b614c82de8187030c3e14055841e015419c870c80ab083c02a859d01de3b6202ac20f055e1c3402a81ad041a380c70386510dd615ecadd943712ad083615786a50c0e1c3402a81ad041e153c703820d063a))) (q (ReplayFast.packedGroup 6 0x1b042bf82070a990ece26e85b5076604621dbc639226d0de62d28d5e863711ec1bc41cf81c217842ed85dd063600143d883c9039e0c5c1db8dcb073b025c508431b8bbe17742ed85e10c5e189c3168431073a102c18d85e10bb617742ef862f0c4e18b4218839d241e102e213802101fe00441e492ff0f3202442e08c2725720a1c164439d8b56002c205839d087e0f2497f87991c8617041428a8b143e2a4451d8a70887f483c18dc01100160c4418b831b05e21abc36585ad25fe47a43e0852f2902438a205c011001611e43e092ff081646ba218c431086e11e42e08289087d11e63cc88f906a110fe5e58a8c886f002c91d4431801648ec213c011070a23e425a440ba86a1b2c18b86ae86f30de471c42a180360a82182c36d060a0084642847d16290ec61d88a8f192a00a40b787c107064b0ca4543b1992a19cc547802902de49d43bf43ad86e652021cdc6ad004211e21c6c76f0bfd0da699c843f00550cfe8518233207909fe010827f188d0cee04b898a856b0a042e04055857e0ad402a433986221f4a19bc09d01261aba15cc0a121f508ae5c08021147d030e3a480e10022397c72e902f0ee61de4844859f057241a418b80f9063208ac04f80c31a0e052a18fd0cb09510b1e0bc817d049d0b0e213854c8577116434842b186d2321425c8c6885332204a01802a852f1c6c33a413b82761dbc12b40b1815a02c2122c04b132d04f609e82df003508e63a48934846f0e34149420b8ec61d520f9c54b018902c60588a8483cf1ac406c848e83a705bc11b41bb85c2006a0d6c16f034f0ce45c04175922e56ca0a4d09f115a425209ec1e72889022632b864b049d021e4958021138901ce030802a80db0cec0928299035a0bbc0f8898d1079017603a802a8073017461d4033807200cc03684db287a11446fe9169002205d2036c13d0066136c04393c10072239c039823b287a05e4270887b000a014c2f68545024e05bc04484e10a2a0b94036413d8066136c04393c10072239c039823b287a05e4270887b08a645a400880050bda15142a184df0a2a1ee40928ba505a20cdc73c8d0b037e01b46fd81d30fe21f2c36a828913f209ac4608e8881130c7c3008e2502cd021e019803911ce01cc26d943d02f2138443d80771b3d01ce019803909b650f42a085310b3211a4200804f824a584c39b4039810e136c019943d02f200e40088947048a03c409e8599040100e6043803300a6136ca1e81790a82138429880730072013c0448201080201e4234809700550226019803909b64f040448124807300e43ab803309b617b426f81910e5e44f209ec54109c214c4200807910f611a2039c08700721d5c01984db287a17b40bc84df00e60644105880680e700cc01c87570a2a013c03989d309a21b7430440898066251c6998087806607cc0f88053024a360c3c040398066014c26d943d0a82138429880390022251c12280f108d210046dc403980721cd401c803300a6136ca1e81790a82138428a8089081a021c0d38689112221ec05b813d136605220d3c515081a00cc04088e6810f1454044840d007200cc26d943d0bda05e42a084df0a62021c47381f1009e2c0c1d884690b8616843044087806617b426f84db011250f40bc8005034e37f436880870ce5069e01c80330bda137c26d872f05ba003a044c03909b600cc2f684df0112069c39740898112069e16e803309b650f4229800e8113136c019943d0802114c0bc894722d225dc15840879bce261a01cc0390e6d01ce01988e7009e18942684039806600e426f807309b64f0433c812480e700cc14c913d22d1013e26d833f0ba637f4044403989b600cca1e8039009e05e426f82c7100d013e26d8033287a00e40bc82ed05de013c12c8252809f0bbc270803d837e21ea01cc03300a605e427088e7007a174c30a80391a6900f601988e709b650f428a8dfd08a2022419f84d10c4a02042064039812e06ec01540338072004401e82d100e6013c726865f033a05e426f803303d6074473a8dfb0c02170c69682151bb900ce14b804f007201cc0c88005007a0b74019808716f6198494a8b82810f0f740198039002200f4039804f1c9a197c010838b1cda39a42e882391276069c69a87e1010e097c6ad4239857622fc11c42978072004401e807303220a5c726800505862e140108a42858707a415dce151a150a5e01c803d05a20bbc2a18039007a004403982dd0a621e0c0bc84df0cea145430082ba809f00e401e82d105da0bbc0278259067d013e01c803d05a20044039804f1cf2092414b42bb9c2a102a14bc20505de0bb42a2854109c2099405281491a1608e60718d5a82eb0a5c69a407380e600f401c801102ea156c30a8d3482eb00e401e81750a2a102c16881f105dd05d601c803d009e178494d81a480e700e4008803300e6062c2e94073807a00cc28a80730816047c0c5802c80e700f42ad803302f2145448885970c6e07cc20490050de209c201ec03900e60b4c00882af07ba05e415d82c3067e08e47298175073610146c28e6d1ab639e4738803d0ba2226c21886b910490e6e0ba81791ca617146c28e6d1cea393471d8d5b1cf200f436981eb1136209489687eb105a0a2c010959a82eb05e472981750492208c48881f11b0a39b473a8e3b1ab637ec01e839b01ea02341d682088587) (q (ReplayFast.packedGroup 6 0x1dbc19d8dc511660ecc0e1808a87671dbc32686710f861ee42b8408b80161dbc19d89010bc61a4c22688b308c2371437380490f76073c2e1870f0dea1c540458118839f05ec45d882105ad070e2d8800b0b6e16cc2f1869308c21134480833b1166371402487a10386073c10580990a9a03dc01541cf8b6e16cc0e187bb0f720cec0248901039e024c94b8378839f16dc01580f92379070e0e181ce872f002c738437982de051a1adc00b16490d460058ff0869b002c2964147801637da058d0c3024901b639386fd0f761ee43d087ad016201b41a8837880db002c3dc87bb02de1e8401080ad1e42593c214808f0aba01b40a38b1309da325a0a3d0b70a3622945f48ef1110501b63dd87b90f421eb465185f9192a2f344628c4101fe01b2058c00b069a593c39386fd0f761ee43d087ad01620084056802910d234d46458c79192e051c33388f31ce6221463689432466320a058c00b2c9e1eec3dc87ad06f209f40588a8b150a199c2588f550dd63d421a6c7bb0f5a0d341ad837984fa2a3a1adc34d0e4e1bf43dd87b90f420d4613e8a8b152227bc39d88e0869b10a439387b90f761eb43d086fd004200a40478869192e051c47987fb0f7602b43dc80290f5a21a499791c5135d0d16005816f112d06ee00586a503750c6e005831b06310ce6005889686371db402481048633002c12b43178702211a18ad18529c90c4e98d8e0c80e70104049807286230db40148a8c85fb059c12d81fa85c316cc2d5871111d90b6e387829d05c10b56229804d12250b3631785ee85931ee44e942c18ca20afc4ad8736857f178c13f42b3820a4de412b427f8ca21a320dbc2010372080c0cc8703036d09de005876c84a310744d14241846a3d6211fc6d50da6425a116d09f0d9a428a107c04b0bce0b520a5c0a1002a15340a5803309aa0512106cff3046a3c82103d43d24ee44da0e7c6e70dba0f643eb414b889211448c28de500664c820a2c09725ad03c63a7893480170e5c00540e1a4f202a206ec0451241030e28a84df115d0046a2587411881002e061800b0b46004406e4067948628f421d8a448023030c2d180f10792004499c800b0e6e4a5c93e8277054a019c62b8fc9019a2614365887b26ca049206ec1450e6d030e3b9800b0e6d02d605a812f0b9102d63e78a1e815304541ad409f876e45a202ac0f70295002e2058397039e004499c80e10e6a015437086e70c66186c3d683510b461c0c005870d06361bec2e182cd07660124357400b872e01543d683510c3618cc31a86e70dc21cd420581cf26720c5c6ee87ad06a20c5c35783112672002c2c191b90a324cd419b8069024a03e4024802a8017002c0b78207024e0b6ca8940558186015431c873508160e5c0e793390016027c1a88d8f0f820c4419c80a92372452428c84df171d02a61a883390be218e421b80b506a214c421b80dd06a20c5c2f880110d5e1b2c2b580a881bb508c87140a981c2002c0fc811f0152135c12040b5862e4ce44b0875b041e1cf204fc0c300aa1cd42058397039e1ddc3bc8767013e0d14970843701f202d4acc80950142094205ac0b50c72188c008800b02de081c93c95e90a320f6c4188ce2813f0d3418b831101ba46e404f812501c2258c160409f869a160c04f40dd886e081c1a6809f86320c5c04f40c39bda0152045c0f70a990156205873500aa02d41cb81cf01c2002c04580c306360e3c48240c38116102c39a8055016a030c1e487670ef20e5c1a680f1039e004406e820781c2002c0b78dc11b360afc6d340dda86a16cc31d85b9071e248c69d93411af6371c36584268117102c39a8055016a030c0e7839707921de43b38799011617041a680f101c200440058583070a081c31d89231af60e3cad092331a764d041cd82fd041a50d436585b9084e056406e82890ac9083607893390df6170c106823f2abe42ba106c0e101d2109205ac0e1002202d2103c0e1002216cc91c94350c1d030e0e7840b0e6a015407080110e1a0a4c0618583071e0492061c397086d022e07080110bfa2324045870d0526030c10380e10e1a00441a98583086d030e00880e10e1a0a4c061408b919217f41e480110116151429f820d05da248cad0815b1b8d08362a2801101870f1491986c081170044045933901c2183c37d831b0629022e14994350b72081a02ac73508160e5c0e7800b08620acc3e087790ece0d140618055062e0c64188808b0b06083404fc09f0d5d08360b3812512c61aba045c055062e0d14106808b1a7e17f400886cb086a593a106c055062e083421b820f8b5a1aba106c0550bfa4ce439e89610b8501561a286fb041a0152061c397001610c43e083450ef20acc39a840b039e030c10785832672258493e8377062e0bc43008ddd1072593c35740c3872e002c21887c10ece1de4159873508160c4c06182ed068a08b418b83190d5e03841bc809f802216b4365809f25fd08b6070847b062e08b46f482bf1d6d08b611682291b9108b615f822d1c69030e1cb840b0e6a10c4159800b0f820d142e080c3068a09fc18b8d9484ff0d14070800b0e1a03fc13d827f046a1b541158a35172a0b22189c34506220c4c02acd9501c201548224431839e1cd499c8854881700444ac840b02e705ccabf442788ce102428b83cf26ad102e0088959072e4b840058904840f) (ReplayFast.packedGroup 6 0x1a5c01d906104a6023404980f5209a17ec08581f7213e08b44f990950b9604a445891748253002c018803b04a6023402289088217002c07a904d011a018401d90610c8e094c018804500be1a5c47e88d907ba100484f822d212a172c00086a90852091207ac00b0062011473c8e7b127d0236005803b20c200c4022805f1ee20234a78904d03e24f745a483dd0802427c83d90950b963ac445b88bd225a21242668965055e0bea01dc00b01ea042c01d904c8217002c018823b1eaa037c12d8f708077002c01880f504763d5401d80df1ee100ee005803101ea00ec8c0882d20f6011402f869700c2097c846838b051608b40fb8d668077002c2fd803a81eb002c01886971222427c11685f3021607c483d904d01ea429414788b7230255f207ac00b00620114488909f20f607c482680f51ee224b4169825f21f903d600580310412205c40f9127113a0a3c8528901125a3ea415782d320da03d414a859b0681042e1938031008a06942f581a1023e04a2082c4290291017e005907b001600c402f804b038e39e473d81eb03d2074484f8efb11f6413202fc00b006205e4129837d1df641ec0f581d1213e41344ac89110c0209643f4811a806f002c018804500c2020c73c8e7b24fd00c6005903b00be00dc01881df1df6018412b800b038e236484f81e520f500c6005803700be40ec1278257021641342fd80311df62554b0a909502e220248c0803baafa41ea018c00b02164134193805f066e095c1278037207639e473d80312986041440b803b1316202c84a8fa92b561764852818d055e0adc83680bb03920564b27895d199e0cb486d41c98016095c5cc8305068a12fcb27410b8016017c12d824e820b002c12b80372076530c894810481e7124c399403b88a601344cb4037801640ec83d81dd0016017c0e48efb20f6095481d80371f5200ec0c480f3021656ac1ed818d214a176484a93c109de0aca085c00b00be096c1dc904c81e7002c0c4903b006e3ea401d805f03923bec83d825500c2426434b909f0d8e17342f995a70542203c40982e70fda227430983dd07be425402385e9078612f427180f3021500de005907b08162024127800b03923bec021805f04aa018412d84bd209a03cc07c906d2332205c01b91271a61102e005805f20f640ec8c0818904b644e482641898016093a01bc00b207606240c6803712c63d5212ac00b00c240ec3cf82bd26723ea402180f9097a01cc12a43db801641ec81d8171255e061c84a909f1d760af420183da877340ec404918122710726005810981de426202fc00b1ee2017c0718efa820b002c4b48171213e0ee484a405f801640ec02f8063209a072402b93bf102e202c08283190082093c04b842680bf002c082805f0d860c64020824f012e0b1c81d802b01e61bb484f81e113e642544ae8171101620bc14580211fe6042408f8fa88213002c01d880f0fda1e1c0844105801604147b8405f80163dc402f810581ce426202fc00b063201041278097058e124c02f806300561094002800b04b242e47f9873302dd017e005840b038e0c640208f712076413402f93bf102e202c082800b092605c484a845308021ccc26b440b80160c64020824f012e3dc481d840b209a017c0e493bf102e202c213c42502e227cc84a442580160412205c00b0632010434b8e7903ea4f7411683fb21b21702184c3dd06110f6e1848fa887b3243411d43c980422ab21e2c5dd02fd0df600581e920f50c9e0058ff2860b1e9400287bb056909060da904c8133002c12090a4805f1e8c47c874f0b0205bc1e2964f005e0c141be846122220264a3a896f064e0de21bec00b078a02ec4ae88f90e9e0df43e4804b06890c161e280bb12ba23e40b7830500161d3c1be87c90096225a182c00b078a593c21488f902de00bc4c783050e9e160434d846112e2117c27b808f171e178c6bf43c591f205bc18287a1001608341e2866f094651aa1e2c00b041a274c242420d80160832182c79d0f360f14a3594230d2e0a0418243c580162f3c4ce438d801646920a2c00b272d022e005890101160ccc328876f12521eec005814507ba0c24480808b066619443b789290dce1bac1c641ef801607ba1c6c00b078a07ba0a2c00b1202022c19986510ede24a437585e30d260e34080814500da35ea0a2c4f309e205121c6c00b1202022c19986510ede24a437585e30d2636b422083c906120e3427884650a921c543fa81c11c2d0e3600583c90116240419986510ede24a437393a116660e341ec820303d628dc0108b7887b3002c480808b06662e2c6d684410086086c861906500550e361c6920e8793002c1e4808b12020ccc328876f12521b9c9d08b3303d60f621e4c00b1202022c19986510ede24a437386eb09e60f2420743d98016240404583330ca21dbc49486e70f721bf407f833b0792080c1158029118a28f21e4c00b1202022c1e2c11f09090cee005816f0909022e00589010bc60124045833b0ed21dec1e289372b76070c3288dc512f90f1619d876912020ecc4c543b78016371445989708767002c04b80951b8a22cc888433b8016022c024890106761a442d78929057637144598df908be1184326846d013203dc015800b1166371411287351bd6430c9d181eb04061b5c3f841c38016137c459817d0ca2170a045c00b1202))))) (q (q (q (ReplayFast.packedGroup 6 0xc957425184260cca0a0c3d5028106ae1828a85005210520d1c10f02490616182868b030a008454c8aad093a0db20c6c2f50355043611885eb021a094c3b783050f82094c4d6874d0d363122086c231021a17ac0d18721046217ac086898d13a61cd4182859b031a1fc2118c33306321dbc15f410d860a0434129876f1252128c3e0874d0f2e0e1c0cbc30502de13e2086c305021a17ac0e38441032e1dc43e089d30e6a1c5c3c289f9000202ec1c882e0832f0c140868727032e17ac22082310f82274c39a8bdf07422344136846b08d209641e18401040108c6390810d9202251c5ec8901128e08c4086856f125a01142f584410ede094438983930b850436182892d002a17ac397810d0b6608843e387c104ba51aa118c2530ede08c20ddc13d0117022c0dd4187830e0ee22ecc7c52a450b8611a838a8017002c170423f801608fa27cc00b09f108de0058236844f002c11342c780160b1a2b0c00b0ac104f6005813c8a73002c29c433f80160cfa1aac00b06a90c7e005831e8587002c161413b801604ea2eac00b1a6d0226005808883a7002c0e94485801612121c4c00b07110b3e00582ce8ba7002c4334477801611da24ac00b0929161e0058586867b002c19e431d80160c722e8c00b0fdd172600588988b8b002c45045bf801623ba2dbc00b128116d600588ec8b5f002c34f44a9801612a21f0c00b07c1110600584408203002c08045ad8016472a08dc00b023516ae00589a08b4b002c475436380160d8a2d1c00b16c516860058b908b3f002c5c5459b801625120f1c00b03c5166600589748b2f002c4a5457b80164962274c00b09d115de00589768ae3002c904434380160d0a2adc00b0e4514be00586a48a5b002c2ea42538016094a217c00b085d14860058d4889e3002c6fc44ef80161d0a276c00b28751376005865a896b002c439449f8016267a247c00b297d120e0058dac88fb002c6e2447b801638ba23cc00b1b4111c600593a28667002c199446d80163ce2230c00b201910fe0058d34886f002c73a44318016412a213c00b20b5102e0058fec87b7002c3c143b9801642621dbc00b21350ece00590a08717002c7ab437d80163fd21a0c00b20690cde0058fb4866b002c76d432f801640a2196c00b21150c9e0058fea85f7002c7d242f7801636aa126c00b04990af60058334856f002c77c42b3801641e2151c00b1ea10a560058ec0851f002c790428b80163f0a12bc00b208d09560058ee0849f002c7684247801641da120c00b1ed108b6005832e844b002c82e420980163f2a0f2c00b20bd07460058ee6839b002c7b141c980163bba0d5c00b20e9068600589ad13a619343278d37044e15320c6c0010da602ea0c3c00b046a3d420bac663000102ee00582351ea500ee08587210192002c19993390076042c0c487650e420b9c02483b3017600aa0b8c00b212d05b66368029150505260058fee8217002c0c487650ede042c01d856f10e6002c1db83328253002c1998459049d03561ea80d48217002c08582a1044a00ec199824f08b237e40b684bb182d042e11287990b0a15da084c00b08e104165b48021146500f6178829b007903d600582e9027903ce0058d448187002c7f0408d801636a202fc00b23ed00fe210816d0052305a01dc00b0d12093a01bc0c30a9900c600581cc800b419402e4001801600148518e79060a00c401b86e500023dc40718efb1fe600ec47b909f02de41ec0a681eb06ae0a240d68081048e135201dc00b00023dc406f8f5501c63bec12780971322002c0008f7101be3d5412780972076038c77d9365001600047b880df1eaa038c77d8ff3000a428c01880370dca0c14229909502de047c01f907b029a3ea415e81dd06ae061c14482f68003002c00290a304c6002c0188005214600dc372936704a6114c84a8269209a024c135848309aa0f742148305058e00ec84f81490b96075477d800100e64f94144936d010206b201dc00b0062001485180370dca4d9c22b848309aa0c1473c8e7b0bfa0fe47f9816f02b24364878403781e600c60058031000a428c84c80ed1eaa039c7b880ef1df63fcc135938900761b5c84f803700161ee404993e504c649941278403111500ee00587b90126001485185c100761afc9f2403b80160014851826b006f0564413403180160014851909901ce3dc40778efb1fe609ac846830502de41ec0a6838b00620d5c370909f03d6069c040914903ce05d2018c0d90735001600580050076426401880ed01ce15ec7aa89091ee10016005803b213200140768f54800b002c01d9099000a039c7b84005801600c411d90610c8e00ec84c86cf00be1a5c0468efb006e427c37785f3000a07c482688b12b4622dc44f86a30942185a002c0050fe100de01881f7006d023600581090077002c0468241001600ec77d80e91eaa038c7b8803100962424005803b1df6038c7b8832701ea0c1424987050d1d03d6005803b1df606ac34b803101d2042c7aa408d801600ec77d80e31ee203a47aa80310d2e0234826810501ea042e11d826e81eb042c07a41058016239c48681050489042e005803b1df6038c7b8825f20c20c9c046904d060a017c1448ae10f0a0a8c3dc868e811b023407ac327060a124c02f870503590236005803b1df6038c7b882651d4900ee005803100be) (q (ReplayFast.packedGroup 6 0x281c18c84c9128e17b40298117078506ee03680950c0d06ce163845f088101b603686e703660e444a341b3837601b43738adc80db06cc4a381bb00da4aea0d9c1b3063106ee0d988e70376114418c41bb8366239c0dd84830632167c8c241bb8366239c1998a0b0cfe1e842a781ba86231aac1c241b38622117c229845d036605e42f688e7071a1c4438187070a7a150c4d38655283a4aea1c6c6ab07190e460368736871b06cc473861f08a6117c37741b38622117c229831b0bd20c6c37a82c70312025c0d98de7070b186c377431188be0c4429c835f89b600cc89b431188be112c22e854d060a162c4a384788213042419c818b04190c2e1098252860f1c3c39b41ef83de0bae207808485830c1453b802118710a36040808484f7516441e827b00cd0a1625c81ad883647ec04241a79042019a0b7c60d06a105b643a8f4a810b05b4042802115321e840b781a701090636961806682df0214010828d14e605bc3d68a991c3e0a14033416f82de0214010828d14e60c141ba80211c3e4844033818d084105be182808500420a3453981ad02de0d7c787891e835b0c1404287850b0a06b43e0428d810a0084146816d15310a36042828d02de0d7401087ad15363edc37e87370c6a0a961418066851b021401082890f722a620b6c289010903064038a08810b03043d78305010a2c2c78780c0810b0c1463880c10b0a2a0c3d18c730d3a303c0b687b9010a31bc1608c3482db0c1406087a318e62a0c182883d010a30d2060c30505d631cc0b6891f02de2a0c14687c1249a30d490781b1054a303c0608f5d18d50a36182816f150605b448f812d0aae1eb43d08c7118e633cc9268359186a387c14642fd9c3e0bf2175c305150605b40b78799070631c41758c6b184e42dc7d088a5181e46fc1c88c3485d70e0c178858109b6139c1d690e2851b0c1442741ada42206b2115c375071906b618280210f422a7421087ad153605bc39d9191152a387c62b8375109d069e0108a9c82df0c146368021152d04ce9708066820b0c140a6816f0f0a008408281332aa2228c74194b50f1a031c34b81a71b0e0d7c37e8fb6834f4aa453f4133860a05340b7810506be1e1401081331146361c37e8fb7153654545aa86390ea219145534133860a1e3434b94b5018e05340b7810506be1e140108d870dfa3edc54d95150ea2474c3e04105860a1c7c010872d0842049c39b81f70ae1019e18281a7004206b452282eb1216243c1158067020a1d041ae83851146229442691c91d0646ac3c4878b142e17dc398838105da0a3413e8311148615547db953106160c1c2e7863f0266349a188c305034e1eb41884385860a0e140d3802105d608ac5aa9551216e28e451b91df14790e1618281a7004206b45228067020a0d74175822b148615543e09551194a142c51b42d78226048a033c06704fa069a033c305034e00840d682eb04560b5c1c2883d1462019c62b816f05f90e161ba883d12d61a120d6c3050f421fc414481a7870a1e64182838505d608ac51a8557034e2b2c0d6874f2846233c5be41ad860a0bac0d68b85045628d41c287a10fe221e44528ef1133204121c8c3051de248f490c40c18e9203042e84385860a0bac0d38acb045628d42ab8b87179a2da416b81ad05fb048c1ba8e3f12d6044408a948b0ba214d497b870285d70c1417e802105d61ee45c142eb860a0bf4010839107720bac93b87af077e2e12175c30505fa00845bd82eb020a204424e42eb860a0bf401083b916f60e145be84a705ae41944ef842b05d609744a644a7860a0bf401084c3098e2df45bd8385860a0bf401083850db612763d78b8487730e143c2859105f90e461c8830505fa00845bc84b9070a1e142c287af170a1a745ad83bf0b2a159c59a83b8877f0c141c2873b05fa00840b58acb025a02144dd883d16d10e4618282fd00422de425c838507222cd42c983b9860a00845bd8b790f0a16143d78b850cc21a745ad83fd16fe0efc1d3929909563fec79186fd01fe208c1734391860a0bf401083850f0a161434e8b5b0b2612fc5be857d060a049c091948b02260d64a8988fd004e15140b08aca858310ac33182c100010e1618282fd00421e8c5c3431185121fc217ec7b9060a1fc41448a3485770adc0ea825484db01040228318849b0c144348a8e82db0c140b64209860a0c420f0c5370272031207ac305150e129c54640b38dd60aea045c0f505d2022a001c0570006084412681890dba02cc9c48924826b0c140b740b3800608440c486dd049a015c4448924800754bc00183430035000e18280030f7205ba001c057000604d418c80b30b4904d61828ea30f720e1437586e7026a0ccc2d0825f04b6056417e8821146a291408281e106ba0cb20f0c30511b608aa09ac6eb1a8e04d444485d2826b010446e400380ae0cdc09a826d04861b9c36e820906a20df40f0800284db3e8c18c92b7271242bc0904135866e0c6414786e70dba0d441be85cd03c227849b9918c80af1a0c0c4821100ae09b409a83908743096417e439187020b868ee929284db0c143dc801b02de54bc1a1405780361a0c18c80b90312084413680010f724ce443d8057057f0c1446e816e80af015c046835105ee1ca4887828a84db0c143dc86350e6a158446e816f0685000e2e6918d116e22e4896880b099a) (ReplayFast.packedGroup 6 0x842fc864b004d05760438432827b09ec2c88105820a12ac09e822a820b0ad42fc815d027a12ac53f87a10cd61ee455d8a3b156a4984210810506850ad609e8b4d14fe057425595d70cd60d741c08326852b06d40c880a90fa21bfc16d42578986021212ad2e1054904f609e87b902bb193c14484aa827b04f49708134827b191c03340fda5860a92054c215011501a668f81910152034c0348ddf21f204d2054c8bf1a3e064499d80932b2203f4135815d026a036c0549465226e499207ed591117e03f443d4073858e07dc18c818900e6097c09e80fd024504f60fb83190ae609b4292840509c2084c10a811f24720954315813d0ac109564f9806126ca0954932816b1731095626a80d9026907560ea81eb04ad04163d687b91d4618d401085f90cd62aec39b8add020a550c6f6424187ae50ca0edc1790bc2186c3db41c38e6a076a045c5b90b6216a42de8877048202240c4833304aa09c40da827301161f8c2e080b3850e019a045c1890b6216a40e1847d011614642e08f750666062439b84710ede02cc36b84f084ab4e244b186768483347c0ee8066846706240f7821484133ff43648ffe834f07ec0d341ef863206240f7895508ed07be037802e83cb01b465e400580f600120e8c551258902ee236800080b70ccc18c80c511a219443b284f4805f02ec02d802f08be593a077c5ff00422aaa017c05b01de07bc37380bb01de174c049896f00b6074413e828111ca1704104802f229a0de20e8c2810c2503be02d839f0175016e05d805b00962c0c484800103a2038c1ad405b81de000405d847703120b5414082790466038c0f2824104c60cfc31f825b08c2016c35087850dda1702122c53b0b160d92077c0bb0ba6024c077896f0b9103be05d85d3012603bc4b7847684731c4411c41d18452074211cc56f07b508d62f386510442031400a858b0351076e0f181bb01e306d403340bb81da076c05d86eb046a0d042cc823901e2175427c82450eca0f8c0b44245846a02ec07686eb0472166407883330bce13e422084a308f2265438386430f2d03c6328809d04c603c411042398b2603a6074828e81e351ac15a40bb83b616640768253013a08342c980bb021a08e423c825f0b32094c131809d01e21e5a11cc56f04720f6a05dc253017616620edc2950b32091412980bb84b60954000823501da1bb434c81db01750a562cc824504a6098c000823504b6095402d82810a5217041c5878504f22cba122c59901da0914199865104b600c403381bb0cf60e24add4245846a0d0412282950d210d06074843e848b03b42f382350b3209142ea82952b761dd41a0916087c705640cb434181d20a3c0ac8593032d0a5637580ec848b03b43759004846b03b414a823504fa0a0405680010dd623920f2c1ef03ca0914b278459000211dc114842683cb07bcb27839f099200040428233045207941a0434589920212122c0e303de593c22c8001046609141ad8b03048109160f7827d05021954122964f08b2024c4b78209068909160f785930b2e0f8c04284c7048a4e1c016446d8d921b4c1d943e3849e0d441f1840a83cb0794213cb0303a1079658181e507c6109a11ac2350529095612a80e908d90a8e241854c81db03b407780e9054503b60d780ed05291a6610080668b9f0a8414382890b9d1a3e37584788b5f097c19943358f2e11e2197c25b10c5077e36a86c9076d07760ef81e903ba0cd20efc1c903be0cba2d1c35103d6030a19bc33703ba030a218c1e901850d0623b85af07c60d0212bc5a30861075615981d504ad10de369843687bf052420583df06a1081e406820682e725640b9468b86325084199407980f20212339c3cf0109138e0368682857b138c71f421782721d2494b837705e2096c15e41c58432085c0e2467184c60cca309c7a30b810f261e486128c2f2a9401086168397420c0e5904e8cdf05ac2ca430584c6094a0e7c305039d00be182802e868b0c141a2403f860a00fa19dc30506750de6182837887630c141d84011860a004205ac3050169023e182808e85630c14158439b860a0e6a0e9c30503a5021e182808688430c14210466b860a328a0a7c305029d199e18289ae8cc70c1434c465b860a314a308c3050c2117d618285f48caf0c144da4655860a255a20ac30508290fb618283ec8c9f0c143394565860a1592326c3050ea117e618285f88c970c143fc4647860a26da1b0c30506c119161828d868c870c143474521860a14821ccc3050731190618294488b170c142c5463d860a33da31dc3051b1d189e18289188c4b0c144de461f860a31fa30bc30518f518561828a868c270c14642460f860a3222303c305161d17fe1828c828bf70c1464845f7860a322a2f9c305193117c61828c948bc70c1464745d1860a31f22e7c30516b517361828b688a730c145384535860a30da285c3051325139e1828a8a899b0c1454244ab860a2a3a253c305152112761828c1688f30c143e0442b860a287a207c30516210efe1828af887730c1457643ad860a30721c8c305192d0e361828c42870b0c14620413d82fe04f20ddce9103fa019a08bc1110ad602a443d912480db0c143dc806d0a8a14fc2a5811708be06ec19981e1067506ee08b867108a206cc4a388e70c6a4aec36e87270e1e44dc1e8910d03e2182208bc06d0376))) (q (ReplayFast.packedGroup 6 0x14e40148135050e048c2e68295095237b2206c289015510263d680ab080f0a3405943a78a3e25b41d386fd250d101686187cd0a31100e12a8021051202ac3d0836103e510063738959063100e653c802100710ffe3d181e087fb1ac405543fba5fe002c97743f98d0602aa1fbc91d0a310fd62f4833e87e708bc28c41d1918a074437e83a507310f8e113833a87bb19cc04243d781b24a4a190c673091502ae30980aa838b0c840e241a1806606821e9c51710090f4676482ea879f4ce446641cb8706072a14bc033052d074628d81d084730d6c11c420b8dea082a1e4c553092d0a462ac8290869300cc1a443c38066260a1dec35b093d0576014815c876313f411e41cf82f2073a005c033001500463c2801084ff00cc13f43958aa60e521a3c033068d0ebe01984a2873f00cc2df4399806616da1c6c35b11210e2e019895a870b00cc494437b80661a4a1bcc0330d190db6019850286cf00cc3484365806616d21adc0330d11020e1ee808286af0f7426a434187ba0ef219fc3dd0785021620680848677101c042431d8812021218dc4c501090c361ff808485fb100404242fb875e0212171c3fb01090b561fb808485a30fd404242c387e60212158c63701090abe319808480ff01fc04242a38c3a021214fc629010909363108084848b18b4042423f87f2021211ac403010908c6202808480ef01dc042407d80fa0212117c3d30109089e1e8808484374ce42e1420f8a6a008453a41f397e60efa0f6c61f00422aa20f0c30d0719074e286850a82370b1c08d41cba99e0a7a0d5c0330d0906960198522832f0f54aa241858dda07b20aec58506ea123c0ae4177a76e1aca0a8c6390109052e01081ab0cc504f64038468825b16143d1833e81ab131c04240ab82a202ac1ab85c10f320db42f98555029a04d44729261025a18449f390b681570d5c0a685c106da00843cc8151055e04d404392610aaa184406a80ab14f903563a788cf28460f22051c0330e2219d41ed40a1847e0002040d43d0e3e0204050805325de45a2050d43d00a617b49d491f5010244ec0bc803305a202841ed86210cd9028689d80810bda05e417e4081a31250f202fc253097a218a006c00d0e6d00ee023803b0bda50f489d93a90e5a02041b3405b80be0bea01dd3ad007646246a6403b808e00cc2d2403783964102019c02f006609b4212802f12221cdc017803304da1c8449640338f5e028c02d86510442028400a88d1007600cc220802f027a1d940bb80dd0bce069411a858b006e134433f80d5029505de2cf82a2806f028400a80dd034a07c42c58036814700cc05183550666179c0178045034a05dc33f87b303a60a320bbc76f0eca00cc05183550666179c0178045034a037411385d5027a05dc17191610a9a54a420d87af010206120bbc7af0066028c1aa83330bce00bc02281a5088204f40bb802b049a18c40408acc82ef00cc19985e7005e04de02280750349028e01983330bce00bc02281a501ba089c2ea8441027a028c3b2876f0dd604dc171805c826f45840b4952881471d9401982270baa028c0b481370f5e065a051c6eb00660ccc2f3802f008a06940f880dd044e175409e86df2a52458404d827080b700cc220802f027a1d2402d80dd008a179c2c580a302ee007410d8227063a48a441b82d524d656ea0bbc02f00b6037402280330882179c00281a481471eb4017805b0bce01140d2828d0f5e00cc1408853096e0d541ee805b0bce00bc02281a501ba00cc220813d200a18c4566800480b700cc02d803b04621cda02dc03300b60ccc09e821b0906167c3a4867f0f6605dc0f0837b045e0b0a02dc6eb00660ccc09e805b0146134c0bb837b01b207ca0bbc0330675028e019817680b700cc2cf8445014500ee019802f0bb624442cf83330ca200ec37495bb088a016c051cf8f0f5e0cea02dc02f0066244419984830b3e04f4051403b8dce00ec3a48033005e244419986510bb656ec0a284830b3e1ebc19d814d03c22ef41cd8356807700cc01789110906167c09e805a806700bc4aa802f008204f4b27817d0cfe00ec22c844d048a083c28a80331ca6122c13e82b1072d05de2c98484818b1d9450540a38eca031204ec651013a12f412f8177044100de2f38651200a028c36e803685fb188438842db865e06ea0adc15902b61c020f9c5830732059c5af81f285ab0b4c496417d82f205f401d427b899a12c4273424d8932105425d861683172444017413d8eea15b42b7818b287a04f424985692c9e074c04287710e6e24442f08409079e108c31c85050b89074e25b84ad0829062e3ba813d0ad215bc3b8964f03a60c6c24c814d06ae12ec20a415783160d3209ec56f2c9e15a42b78775030e1eb426b8655010200ba082d0ff23921e2c3c486970a2614240ab848d10b1021e0828021027a09ec33585f1049a17e42ab8bcd070a021c0aec13505f904f613d87b90c9e04f40ae87b90c9e141c059413d827a19320aec2d50c9a161413d866b020a05742fc812d06823a0c3f982db0ace106c25f835b067e041401085e323da4c821adc0211292178c2ae8e8b01721194aab915a8683041401083850b0a09ec9088090867f0ff404842db820a04bc010935b0ba10b563dc864f04f604f215ac16b120619ba13dc7a1020a00843d183b0827b04f40ae866b020a) (q (ReplayFast.packedGroup 6 0x17d2047c08f0f5a02ac013801b216e157401f93390e42228c014857509b2008400880b50e361cdc30580d7179a1d0423a860710b210440488297034a09340cb8643233d024601f87210e6e0f0c00d8027216e229499c8ef1005215ec686809081af00fc39080270f5a02ac25787370e36008401480b50786006c85b88a50aba4ce445392571de2228c443858b07da035c2bd8d0d0122183c0978439048904be053803306e20f6c29892450a32170c1e3821528ae197206bc60b0e360a5c0d2824d06b205da013c03f0e420f0c01083910c4a484440080110cb6190401381c10cca0bba013d21100221c841e180210c4a200432d8e830fe602d439b87ad01560a5c2bd8d0d0122009c2ff4091814e15ec0198090814f14cc2a383da812322040488299005606fc06b82f1048223dc052c2610311024600d855d042602940538143026a4732047c1b1007f006c2ae80210122041c01f849d07720eb45e6808e8123024400d90b7114a3bc4b1a808f811e004200dc021003617dc097814b0f32052c5eb8373004218940aa89a902ba47e408889a925860e0c1b7873711be10d20aec0210c4a1c543d54155885a0004a088373070627fc624414b81221cb423c4147842e0042097c021003617dc3d0869d17ae127200dc01b028d023e70f837512d606aa00dc0290042006c047840f249a17ec3d080ab0ed622948d5924b0f32021a00dc12f0aae05543d087ad010e1cfc0ae816524324cbc07f80a70296066445188a5109a46ac95595250dfa197c129801b040a486c18741998aea52142c684ff05f1052e0a5924d03d905963d680871de21ff445288f5290a4aac28f86fd055e1cda0aac0ab02aa021c8c380ff06d658d20aac0ab06d61cfc0558557243203fc0aa91ff0dfa05943ae415582ba1cfc055855702aa1d7c0b2c8f323ce21e20aac0ab09b60c0433085f5070643645eb812512d641bc1b981548037006c12982050e8a0c3a0aec15d0022059428f82fb1a0e280c5ec418ba16e229477885570286029c0e841578bce26320a3c15d0021046e90880108213180c48e40ef896e03ba074c2270109039e25c8396817f11441e0409d84b6094a03fc0e9049d01e60c4845f0665012e0f98109005a012c0a384850672025c04e8263017e00bc03c807f023502fe33994f6813b012c0a38485021207cc272807f0739012e016810903e6012c04e84f9005e258c0a480e70399027601989d3056201b41758079008a03741ce81d703ca0272025c20d069a012c1ce402d817e00b40ab820c805b02fc01983b1005902fe0a38485012e00bc02080be821307cc0fa8109028e0ce4328836706f618ac0f4410983ea07cc103820d0212062c02581990781081e0fa80330762179c27c804b0782062a0fac149006607d40bc820f041a0d3404b818b00da251c10385ed015608244d88bdf08f1062e0c583de841f07d4125806d041d092e05583af0d9e0df2107c6e707bd07d60a384850672194422f82c507bd07ce01a806683d317941ef4035841e00d419b411b8faa036a01ac5a312b200d46998122806b168c01a820f038e07a44ac89110c020f64ad782590fd2046a0f4c1c70b4600d4107808d03d225642c589110c0217840bd829d05360ba41258b5083bb20f400840358b46180401a81890bb605ec0e3808b0b8607a41e2829d0ae2173a0c2c287015500d62d18601038e096c01a886303ae07cc118403583ba096c01a818509c900d6183825d04b2096c02080350b461cd42b041dd860e097412185a3015607740fa820984121b543679006860f168c19c8651058b1b9c1c542c1830608b212ac3750021083e218824e83d3083c13280c3039a168c0f4824f04aa095e06f828e84ab07d40738148845b1bbc055420f89de08b400841f386320e242ed869483a7455c5624141855e02aa09ec3450dde138c175412d88360c8207ec5a9060d02be1138518807b018c041401181fa199c00883fe80731ee405540118022103407e87b90ccd004607e86670afa14e478781f3016a0954160812d007200f4107801104ae19cc09e851906b21504178848904d2122a008c0fd0cce14e401e820f015e1ee4055812d00723c3c05a81d3050e13ac03386570f5e0a540438011137504f63dc80ab096602bc2ae85790f5e021c0088661020a1fcc43f88e923621d6421e403d81fa199c29c825505821ee4055812d007215743c28f0f016a07cc2bc81d30ace106c0a084bf0f5e021c008869d1376195c14a8067007a0d6499f8105078e19cc43780710972183428e83ee807b0bb401e87e90279095607e86671e1e02d40f987b9015614443d7808683c301c425c8593035d03f62c280fd03c204d409341e18052095429c411580ee206a07ec1d30b0a0cf401c8bd70cae03f409a81230686044408a92c31bda436c156864507f61cda07ec33d00722f5c32b80290a720b1408f9187085e021c37e80fd005214e40f084031f6d0b1619e803903a60b1219ec3a7081a0efc1bf808703a61e840f0843b0cae20041c08015008a01043f4896b02020cf21dfc37f010e0e9c2c28135024603fc021936b118a195c37e858b0e6e103415786350dda12dc0418db121850e9e28d85850a7200a41df81351fa2048a1bfc5510a3601bc0e9858500661eb405584bb0b12229c92b8409074e083c2b7835b06fe) (ReplayFast.packedGroup 6 0xcfa056c54b0322014c41a80ad0bda20f42c5835f02f2194c3c884a5283a033c8e3833f068a0fcc43d8a0a815f08ec0574171a1aa0cfa09ec2af027902b622d845d061617b4029856b067e162c1af817902e2043c05641718bda014c2b5833f0a6e05e40928021019e014c2c5835f02f20a6c058802a82c7097c0b1400f801e09ea07ac00f01e905960078420829f003c0a7415d801e0d820aac00f1aad052e00787de8287003c2c7412f801e189a08ac00f0c29044e00784e68217003c2664107801e27ba07fc00f094d03f60078abc81df003c21540df82e21b341db40c1a1b211e204ec0ed0b3602742698017018211e43c8826302d2094a060c0c101d90276375809d0d310306017933909a60d5c00b84790f2e497c3a582c3044e030206bc195063103162f08388815f098c00440a7862202ac05385fd0141029e1888059804a02aa014c1350291007e25080ee802f1eb402c8029003e1c7400b87af0f3215bc1ad80a70a8214ec2a38549083614842b7835b0189029e8c3856f06b600cc1c6846301720cfc02ac28d024900a602c9339005200cc05380b90f02016400b87990ade0d6c38f87630e6a015486080af08c614ec062c51907a60b02057c44b0612153414685170109029e00b835b26720d1c1c685410a761074053870b061202ba02cc00f0842005c3d787990ade0d6c99c806700b2037c1de8347018a4a346bd8ddf22d20144290802b021603e406b800081bf003c02c8421002e15bc1ad80df06ca0c7c26591690a5d037e0078059006602e43c0806708421e642b7835b0e3e1d8c39a94470d960154000810b2182035a02cc0170f5e1e64055856f06b64ce406f8347071a03148b4841d014e1484085870b00b2060a06fc01706b6037ca23916909960d9206fc00f0842005c1ad810b096a1cd4160825d034d005e3d680170145035e06b847b04ba208206bc00f0156159436282f50565034688783f304021bb41ab40bd868a0612051c0b3015500a600583650e8e0f3a00fc3650e8e4ce400588cc802f37b400f8763002e1ebc01980bd0216034401480a3199e084414940d186b615bc068846b083a14ec2a0801f002e4ce428c82270e15034605e801705fa00cc08582110ade0d6c2548124817b005c00f856f06b64ce405e80d101be268c23580d7280a0b0c17e853f01f6436c0e9834e81bf02f4068801f0bd6005c37b93390a76107405785c281af034400f8763002e1ebc2b7835b134611ac2a69405061a0bf42c1835b04a6080412d813510c503462b7835b0a820d7c23540bd803e1d8c00b87af006602dc05c80290146333c2708369052500a699c85450a7e03ec1f9887a802f007c2b7835b2672005c2a480fb21b60cac191810b13465014952834e802f007c3d79339002e150c3a387ad06ae12443854017803e02f438f801f0bd200cc19f801700a600a486d40bd803e1ebc2b7835b00661c7405e8541052611ac05c81c5046e04d404640bd8f5a1ebc5de835680b3181402c40a38b0604d417b401f86da0d9429e8293003e146411f8736803f15bc1ad831f23ea4ce4005836d055a005c00f83650a7a0a4c3d78033017a028c19f83710f8a0e6428c860301a208ec17881230c8609c2068c1bb03f6020a05ec00f0842005c00f836d017a178424a40bd806602f40ca8067010601c415b860d01971eb405540bd86b600cc1b185ee80530844085400f805230ac0074029801e00a43dc82810155008603e8020815b0fcc015408f832202a4379871709361d6c68d4029a6720a54033800f004f1ee40c2402583be0002010c0770055006e10980bc8033009400c80bd088100561088010801f00840079339011e00a400d849d002a200200dc08f0052009c043801b020e1c2434e89eb012723e4008409182a21cda047c00f026a049c025c28d03e50056089812516560e0403e8114801f003c014801b0a3a009c0438fa1004212dc09a8149006a019c00a863506a2030c37586e505fe00041be884b0b8e105a01fc87b04a1005600a8027010e003c0148135003642dc4528ef1007e012c00880df265d012e15e801a807f00a409a81cc802b003c0148135096e05241ab857f006a019c99c927901a2120427d960d007d004e8618082801f0054010801b0a3a009c0438fa1093a162c312804b00ce023c08f800f0026169c2d8898d03de363416285d68027004c48880fd1319004e17381ef0e1e1944045400f802a023c009804b0042006c28e8027010e3e8424e800f0336020a007c11f00ce162c17382df01521c940bf8d8d0106047c020800e811f008400d851d004e021c7d0849d005e023c089819b03860b9a047c0210036147401380871f4212740d18013002a1894047802a8027005400f8013057d012e010801b0a3a009c0438fa1093a3954025408f80460afa025c0150042006c28e8027010e3e8424e8625100204d200ac0210036147401380871f421274312960d002a00d403394a524f200aa01fc2d70055005600e8015007e019c0418071049d00fe010801b0a3a009c0438fa1093a1894471865b009602b401f8093051d012e0108625052900fe01080ad039a0a3c02582810196593c229845908ae02ac86485fe804f1e6400d8027005200fc2c5803300421c8499c808f01220db41b280b50a86062c07f82e7033a2f6c11c4091907a)))) (q (q (ReplayFast.packedGroup 6 0xb0400380510076015c2be85810b16000c23c4057803600c400388210382015406f801b038e014400380a902f6017428a840480a300c400d800703c500ee1ad803a8063029c003801b00aa037c02880af00c600c402a80df0036029c02880af00c6001c05481b3038e08d49e084db00ae170c690923880af15ac2d987150d2a471c02b4063800e02a40d9807904260154300825904b6170c26f806b00c64f0401581110e2a47e2035c119108e01ac0ad8166815f014402a80df0036001c05493ad228a0f0426d824d015e05ec2e18715000e33ec06740af80a2015406f83c1228a136c9d6801b000e33bc0574051800e014439a80c2814f006c02a8007014e011c08b8030814f015406f801b038e15f4053833f0f72136c91c8694814f015400380a901be4ce42be82d1049a0176a3885c2809b0a8c055401b803603c44988067009a001c137827503f2011c2928735019212540b2404d81e2006c13782750e72015406f800701520b040dd804700c2013434183c105aa182417985c2809b0154026405985821a0c026c0530155006e02a80df0036019c02680470e31013600380c104be01542e9401b81e2015400380670036013403c825f0ba50136003801b0376015406f80a704be0174075804d07820ac402c40a786664e2c138405d8486097c075401b80aa037c023801b07820a3200dc00700360ccc109844100aa037c0548047014e3ca402e40a78ad647d417786ff02fd006e02a80df000e02a400d845f0366015417780a700ea21ea053c2a9014e170a00dc0472712006c1384119826a139208bc04d008e03de199825b01d50386066821304e5037e2f285df058102b65a6801080ab015417e830d000e07fc0568066818306246fe8332815b001c02a82fd061a078a042c32f066501560038363015a015452583410cfa0212056c055015a04d400380c1009a0eec52584cf0b760c641cf868e818712d41738164815b001c06180ad009a0cca056c0ad0311030e00380c1009a011c061838905b5030e02a800706c6292a060c0ad010b001c1b18084817f001c18c40ad8bca02fa02ac00706c60154042409f82ba03ba02ac055000e0d8c3dc85690bca0f041a0804d00a204ec8a5405580aa00e2042c319031201349c2406f8e4e0fd202ac6c3010e001c14483630216198402a800080bf09740dd40558bca0f04026868a80a7037c36b86cf0765003612480a08017164c34c82690b2d001e005800d00be0154042809f00a6017c003812680a745a4221844f08a611442f6805300de0d7c056830905860302056c13502f24ca4092809102b60a341b986f504a60d5c2b18658813f02140059169001a0154221844f08a6114402f85ed00a601bc1af8179068a1e84129833f06124ca404f81350122056c2a783291266215a04fc08500aa00341a2830900be001c0904091826a160c0ad854c810b002c8b492bb001645a400680550886113c229845100be01bc1af81790e6e027c4ac825323f211e431d8373057215340708081826a05642cc405580aa002c8b48091001645a4006808500aa017c2f6805302f20cfc8fc811700ea49e404080c2810b015402f800d001617b4029806f22d20d7c0bc82490d06116c2248091067e47e439b89590c7611e4004915706e61d4c2a640558bda014c005806f22d20d7c0bc8055049202b419f809f16724d0c14680850dea002428b81250ea60c52056c00d00aa112422d86770d06017c2f68053001601bc8b4835f02f213cc38a9329043611e431e83730a9a0e4c05680068103160c09a405580160034053805f22d2014c2f6817901020cfc184856b0e2a4ca402a821b10f6048c092813503ee160c9b482c107ce0d4a040c00b22d20034029806f06be0bec14681512686021437a8517024e049408c80f707ca548c16082690011017e0068053001601bc8b4835f0afa1ee42b380ab0f46017c17d828d01aa05441ee8085024a046406780f726860f4c37a91850305017e00685ed00a60cfc02f8d4b010247e408f811d049203b208ec00d00be352c2f68053067e02048fc811f0afa05e408b80c386be455c2e94081801a17b4029805f067e1ee4055800b00de45a41af84f30e6a028499485670e2a19bc2be81790592201c040802b0d0206f415683252451020601190f70f8a180c1ea80db04e10156053805508d1017e00685ed00a60cfc005916908a2114c02f84f30b26048a02fd1f90222164c93c805f03ee1cda02ac41d04350036005916900a64bbc00591690bda014c1e0800d00a901be00b8080809f0c6c0554007801617b40299169038e0e9403781f703e20a341e08429023a124c2288453000e554428f88a724ae013c1f483cd00021ca4145400782260004061828f05160d4414487290b8e0764003814a823b0a340fb81490972007c055868328a1002e005943d0e4e17b402983c10b160d7c06740e9ac260b4c9b440cf8e6e02be1688518809f0fac28083f0801717b402980cf0016162c1af82d50a31002e0c8800b009e1ee42c5835f1005028e23c8737049a1c1a005c00b0322028a005c5ed00a605c4005819100a620d42c5835f02f20d1409e86e1015e0214129822f07ca049c056c15b0269002e02985ed21aa0cfc09e819100a620d41a28a0b047620f40bc87910dc2194c05680e90416002c08e40cf9f9e) (q (ReplayFast.packedGroup 6 0x1c841ad856f02fa00041ed86bd0471002e000835b004a032a000c0010046019a000c0370072035425f857d0026007402b8459017202dc02193390002018403a802b09c200ea000d3390afa071c00084370176164c005927900d600aa021c0370b26004c22c801d017202dcb069279058e00aa01bc03700ae4b0c03f40378122049c00e8013017204d42c18091006e05a40628df3013a010a048c013003a00dc22c82c700ae111c22b80b9016e02ac03a802b09c202c409a811f012213dc9b48373013a153c37c818926861cda058c013003a02dc22c80b9006e031402b82c700ea00ac0b280b103e20b1c0158f29024502c627080f301f214ac0354037803a0644094801308b20b1c05c80b1026a00dc03a815b013a0e840d34037803a06440b48037040502c600e81910162007400980b70172116416380752c1a00aa058c0b10405015e0098459003a005c0c8823302fa015c2d981b90fa102ae00e805480a30144055409f8602027a0b8c6c3149505be361833482db0a7c0554169868a02aa0b1c4010155004605581db0021057ea2880aa800b0014008406d80da02aa07ac6c301e9057611580108007000c05540b5860202d20acc1b70021055e2b080aa829709dc055413f83ce02aa09ec59d015504ee16780108273161c0554137934e02aa090c3b5015504765e380108233223400841018602040208bc5ab00210446180815c821b4f1c00841039c3e004207dc0ab09d20042078c7d7015503a64bd80aa81bf552c05540db89da004206bc7b7002103463b08010819f4a5c00840c5898202aa060c2ab002102fe10e8010817b1e8405540b18dda02aa057c6e10155028e35380aa813b18d4055409b8272004204ac6ab0155023630d80aa81171b0c36040858dce02aa040c2a7002101fe361847880e70ddc0084061806e164c0934037804600dc00e801300ce116416380b9088e02dc1ab857f00c218bc31184790e0e1afc14c84e1199e03ec6f64061803a008c033881d002d015e00e80170322004c22c80550e560b3411c40378c6a019a011c023006e0eac00b40238046009c043818509820d14038805703d6072202bc07109260a0c053403d826a00d2011c0bd003a008c00981c7017200f441080378dda0612011c1c70046007400980b9047602f401e82710dca0612011c01308b20b1c00e80b90ae6394c03088fe8027007400986870046015c1a280c501ae019c038831904a6067c12d80370575015e011801d00261a1c05583050d0e0c642f080ba8047007400986870632008c2c9801d00aa004c343885b252604d2011c013003a065403385e10b45004e00e805500ae008c0428013003a015403f807309820252039c073010101fe040808b00e7008c009801d00fe00d4118806706ae1a0c039408b8882008c35f807f006a019c0fb85af0c4611fa040c0230026020403f803500ce027403082f7011a028c04d80db09821afc04580aa81370074109809b0c92094c1b981688147007423c868f0982094c10980da813b008c042c2570399020622080230026007404e808506321a0c051835700fa0202051c5bb08f102760118013003a015404e868310b6094c051804502c61662051c7d502c10276220803500ce064c040cdd708f1008e04080130dda00743418253042615dc220831900aa282409a80230b5a005c1a4872b032203a4687809983aa019a011c08100261bb400e8683063201545b38345098204d42c180990c86166408f85192bf2008c5ec87370b664d0a04cc01d00aa004c040868304a604d442d82e08103004c09a8583003a015404a83870b760d5c04c933906e61e5c4fc84df0a320b8c11f81350b0616ec1c38081013a166204cc013026a007402a80950b760d5c1c385830f32026499c8737014608fc3cb8beb0a31026638b801d002601540e5809588f2015e05780168087146409280d10bb22472011c1030e6e064416e81250162020a009c59300fe008c1ad801d00ae004c220807b0afa430c2c984bf0ace0154021806b005657a410981231c3e37b48f487150cf204a2035c1230222146416c95f880871104b0683a90c91004e2be859301aa048c021801280af164c04640238afa1ee406a8567003a0154235854100460e3c2c980ab02de019a011c023003a1ee405584bf0afa164c18c8191024602ec43583ca804707dc18c401d805e01ac00e84550046110402b85e7008a055c0f886eb034209fc1d7827104de33fc04d815f01b604fc25f810c80af015c00e406b803a00bc06e80578252015c32886eb070a1cda00ec033010e008c18c802f04da00740b281a9125a026438489a904fa041a00ec02f004600cc0438493012a05d4055834500da1b9442d831904da02fc019808704a608142208d0d0a4a030400e821f010607c4111835904fa4a4c03540c1844200ac2d48136817f11041068135252e419417240958066021c3dc81750155008e017845904da0b1c05f8a11012a008c2c987e7026902fe508809708b20d32057c7210731029e08a811302da4e02042c0850375022e1a886cd06f901ae008873f022602d49f8938080a31a0c02840638432004202ec5310a82119202bc5db0dce0de413f808a80a302fc233403b8c460fdc0a8403780c2020a018c60d006d006e02a8007003600c401d8047022e3a4201dc0550062) (ReplayFast.packedGroup 6 0x228c4438011022a104c83e8013001100461fe8fbe80130004001810b0072044c014812f00220a44063810710524a4c29b84f6800b0004b2780048007002401c8019003a000c05e80fd06ba0c9c09a8283029a055200cc03900320e0409a4019800200e43ab8003082a0e5405e80fd003a00d400c82a10596055200cc001006a019c13e80190529007613e82a500020064003c01504aa047409c40038002007c1508007003a000cb27802f0666005c18c80bf023e14b41bd4007800e16140658087003e0a842aa80bd06ba06047db82f50dfa1914033401d803e008c99c80cb002a007412a80810272036c07d402382a600ba00fc02304fa007a011c001000e032c043855502360d746528fb72a6209f414186fd0cbe0c640c480670de6025c857401f83220a92003c0010b0a032c04380bd03da2cec00f800716aa228c87f828300ce02740da92e1026a0fb4205835102ba0a2cab485cb1e3d007e152809d15b9007612a8116802f000401640138d2e006a008c313031d00364b681068017229443e88a3110e0d2ca3b8697078e08b419d865f074a0f22004c0cb010d0016000803306aa05141d88186800300040088005001a002c2b38d4b0012004c0bc8007003a0cc4233846505d60f8c20f8045023e0a34403802101ca156a009c0110002009400680130666097402940138012005c1468012802f0024006800500220004175801b0ce203aa004c00b0002352c012800d0022002400b81e100ce03dc0fe40178012009425c800b0002352c08f80c300b6059400b804700dd005e004800b0002352c08f80c3004a12e402d816505be1bdc99c857d001a0014233805d100e023c3e2802b00cd002600580010ace15f400f800d000a001c00e8331197a017423290c1083e260400480450046005c2af80828047002c2be90c28017007c012800b000200c40118029050a009a018c00b004a01fc018800d000a000400d8cbd0f2d00c635f80268057009425c8011000200c2013c01f004a00041cd8028803f0034002801f0036001c33880010b41009600680050002014200fc00b000a0004006846707f2007c03f8cbd070e05bc35d85bb00ba160c28c8025123a034c03280ea804b0034000800508ce0fe4008840705d5007e000816b1a95005e0848518801b0044000801f0072003422f80a0801b007c3d1802b003e003401c801100021454073833a801b0014121802700ce005c0068089004a00dc01d8487282500ee006801f002e004487a8269034d00de00f80390afa005c62f808a804f009c00f402b803e00e400880010141009600b82670022069c006c01f0072001400880010019007e002802b004a005c1fe801f00220fe40518095006e0a3401d82630312210439b403b800a00941fc82c70056005c1fe801f006e0a34033803d00ee004405c870104ce075201bc011000a005c01b800700be01e201bc02b000a00941fc801100020bac0af801e805700040028011004a0fe40058017005600a413580a5000e0cc40b08037023e2f6401d93691f921cda01dc005002200941fc82c7002e00ac13580a5000e00dc133887b00ea026201bc011000206bc07183d08057000400280290b06004401283f9058e02e44238419005619a40ad8007221e069a015c0010052259c00b4025802e002c0438011000201fc0128029051204bc08980930d6a1aec39b87dd0e1e041c5ea8164804b002c03f80170d7e0e6a011c79500fd005e0088001000a0162009c06700222082002c28100720014000806d00220bac03e8013026a01dc0e7815b25260044000828100da00141758013039e047c01c813507c60a3403e89630a4e03341728467027a040406080f080270014000828100da004402582ea800b004c140803900da0004002802f02ca09f408984b72ac200a445291ab002e02b4067811f12c6016c06e8466800b004c14080390022000413c827d00ce04bc08984b72ac200a445291ab002e01cc06780cd000a056200bc013050200e413e81130aaa01b4000873f005e1d7c00b865f0452119c1ce8224802f011402081448027002c0434011802e008c008811309760004009802b00ce0524017812501da01a42e940118046004c01780170002004425c80f5035a04b43398263063a001c03c4011804600440098017004a00da015c287002d00962b380010b2a050c01780ed0ba6009419692c302210096132826b12a207e499d802480470a2400b4013806e07dc00b828101520a24097800b007612e40098165004601ec03a802b09c203240879239078a0b7a015c03f005500ee0a880378166005a011c57d0b0201fa00bc60b002e02740a0806700e2002c0438039050603a400f80a6802f00e40114011802e00e40088023826a00d404e80668023005c07493390022005c01b803b004600e400080850086007c2e440438086037c0428001026e2432008c017006e00ec021800107f2014426580490476557c09b80111c1d01260118017007200ec00f83f90312004c03182a1011a035a021c09b0b060004036800700a201e4225845d00c60234068403b802e00042f085dd0bb6177c0ab814b0996119c0248118806f005c0574023802e05b4026809b027500760008007047a119a009c0010025005e143810300cd004e39a83e1048d002e1ad80cb0002028400b800b0bfa))) (q (q (ReplayFast.packedGroup 4 0x4c03340078006044c0078007001a0d640b3857b0cbe04cc004800a801b58ec067400780061bf438f800c800700440034001800205c400140199076000a00bc3a30005005676b800280270a1c00140118512000a007c4af0005002e36c80028013183400140078002042a002c07f0007002400280070006164c09a4003800202f400180090016003c085811316aa22948d58005099e03fc0658141010e1adc39b400f82d6001e01c8001000604bc00383170016002400284cf00fa049a003c039000d002e0008009000a013c001810b0072044c70688a3109a02f407f80cb010e1cec003810d07020f5c1768121025650b2003c0010006042c0898553017a03fc09780ef026a2f3400b8035000e019a004c001000600e40074005800600240028115007219cc09f8028800b001401c8028800b0ad400180bd0016228c008869700090046000846f01fe042c0a7929d0e82051a005c0010006044c5aa810a800b0004452887d000a006c001810b0226154c2098009025e0e040708011019e077400a8007018e13740b9800a8023000444380030216044c2a98413001202f407f8579025e1d0400880c728ee0f1c239831d067604ac01093891a1a058a008c381252642e4095802110b206bc0718d62801300040028003021600e408980291c1a) (ReplayFast.packedGroup 2 0x34077838101b2001c0009632801b000c00480150226154c40a88a3114e495c45286190a3e002c08a800f000a00cc3a087850af20444098933d020a143c02a92ff001a041a00ac7af000b00243c28005002a3c3c74180ee802b000c04388e9003100360018db30606005a005c0030aa6104c00a40098206)) (q (ReplayFast.packedGroup 1 0x44c2a9800101de027c05a91028003002400a81130016045400086730afe510c1eb40018006002400a8113001604542a98005102a228c45491c911a6) (ReplayFast.packedGroup 0 0x8800101fe004c0c6400180061e140048741002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41816 : (runProg 6 (evenMask 217) (s41816,get4 s41816 0) p41816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h24 h30 h64 h76 h78 h87 h88 h91 h92 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have u75 := (R u107 (R u91 (R u76 Z548 76) 91) 107)
  have good : Claims4 f s41816 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,(R Z7386 u16 16),(R u1 Z3 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4688,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1876,Z5598,Z1876,Z1876⟩,⟨(R u113 Z2605 113),Z6374,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3672,(R Z7742 u92 92),(R u76 Z187 76)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R Z5147 u78 78),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2029,Z5768,Z2029,Z2029⟩,⟨Z2775,(R Z6594 u30 30),Z2775,Z2775⟩⟩,⟨⟨Z466,Z3885,Z466,Z466⟩,⟨Z1466,Z5262,Z1466,Z1466⟩,⟨(R u43 Z2212 43),Z5978,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2953,Z6869,Z2953,Z2953⟩⟩,⟨⟨Z883,Z4432,Z883,Z883⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5377,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6194 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3204,(R (R Z7178 u16 16) u92 92),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3517,Z7438,(R u65 Z27 65)⟩,⟨Z1093,(R Z5064 u78 78),Z1093,Z1093⟩,⟨(R u109 Z1930 109),Z5625,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2662 124),Z6422,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z237 65),Z3756,(R Z7788 u30 30),(R u65 Z237 65)⟩,⟨Z1287,(R Z5166 u78 78),Z1287,Z1287⟩,⟨(R u8 Z2056 8),Z5792,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2809 u23 23),Z6658,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R Z4168 u78 78),(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,⟨Z1503,Z5284,Z1503,Z1503⟩,⟨(R u45 Z2299 45),Z6032,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2985 124),(R (R Z6923 u16 16) u30 30),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z930,Z4537,Z930,Z930⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5407,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2496 49),(R Z6244 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R Z7255 u92 92),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3569,Z7474,(R u65 Z62 65)⟩,⟨Z1130,(R Z5084 u78 78),Z1130,Z1130⟩,⟨Z1969,Z5715,Z1969,Z1969⟩,⟨(R u49 Z2687 49),Z6510,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3800,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1323,(R Z5189 u78 78),Z1323,Z1323⟩,⟨Z2078,Z5830,Z2078,Z2078⟩,⟨Z2834,(R Z6722 u30 30),Z2834,Z2834⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4216,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1550,Z5312,Z1550,Z1550⟩,⟨(R u109 Z2322 109),Z6092,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3121 45),Z6967,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u91 (R u87 Z980 87) 91),Z4574,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1780,Z5454,Z1780,Z1780⟩,⟨(R u113 Z2520 113),(R Z6288 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u128 Z3314 128),(R (R Z7310 u16 16) u92 92),(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,(R Z7601 u30 30),(R u65 Z115 65)⟩,⟨(R u87 Z1189 87),(R Z5118 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1989,Z5748,Z1989,Z1989⟩,⟨Z2748,(R Z6558 u92 92),Z2748,Z2748⟩⟩,⟨⟨(R u8 Z357 8),Z3854,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1355 u92 92),Z5216,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5859,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 Z2871 128),(R Z6797 u30 30),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z772 u75 75),Z4300,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1588,Z5347,Z1588,Z1588⟩,⟨(R u45 Z2338 45),Z6142,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7055 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u24 Z1002 24),Z4644,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1850,Z5484,Z1850,Z1850⟩,⟨(R u113 Z2552 113),Z6328,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3375,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3488,Z7400,(R u1 Z9 1)⟩,⟨(R Z1063 u23 23),Z4704,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z1885 u108 108),Z5604,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R Z2626 u123 123),Z6386,(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨(R u1 Z200 1),Z3682,(R Z7764 u92 92),(R u1 Z200 1)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R Z5151 u78 78),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2043,Z5773,Z2043,Z2043⟩,⟨Z2780,Z6606,Z2780,Z2780⟩⟩,⟨⟨(R Z480 u12 12),(R Z4123 u78 78),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1488 u30 30),Z5267,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u43 Z2217 43),(R Z5992 u92 92),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2965,(R Z6885 u16 16),Z2965,Z2965⟩⟩,⟨⟨Z905,Z4452,Z905,Z905⟩,⟨Z1625,Z5382,Z1625,Z1625⟩,⟨(R Z2457 u16 16),Z6202,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3234 u64 64),(R Z7192 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,(R (R Z7444 u30 30) u92 92),(R u65 Z32 65)⟩,⟨(R u24 Z1099 24),(R Z5069 u78 78),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1943,Z5643,Z1943,Z1943⟩,⟨Z2666,Z6430,Z2666,Z2666⟩⟩,⟨⟨(R u8 Z249 8),Z3761,Z7834,(R u8 Z249 8)⟩,⟨(R u91 Z1296 91),(R Z5171 u78 78),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2060,Z5806,Z2060,Z2060⟩,⟨Z2819,Z6674,Z2819,Z2819⟩⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R Z4176 u78 78),(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z1507,Z5290,Z1507,Z1507⟩,⟨(R u45 Z2310 45),Z6044,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2989,(R Z6928 u16 16),Z2989,Z2989⟩⟩,⟨⟨Z934,Z4552,Z934,Z934⟩,⟨Z1754,Z5413,Z1754,Z1754⟩,⟨(R u113 Z2507 113),(R (R Z6258 u16 16) u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 Z3299 128),(R Z7261 u30 30),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3585,(R Z7526 u92 92),(R u65 Z66 65)⟩,⟨Z1140,(R Z5091 u78 78),Z1140,Z1140⟩,⟨Z1975,Z5726,Z1975,Z1975⟩,⟨(R u49 Z2700 49),Z6526,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u8 Z307 8),Z3816,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R Z1332 u30 30),Z5197,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨Z2087,Z5837,Z2087,Z2087⟩,⟨(R u24 Z2844 24),Z6742,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z696 u30 30),Z4232,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1558,Z5318,Z1558,Z1558⟩,⟨(R u109 Z2326 109),(R Z6108 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3141 109),(R (R Z6992 u30 30) u92 92),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u24 Z990 24),Z4584,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u43 Z1789 43),Z5463,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),Z6300,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,(R (R Z7322 u16 16) u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R Z7693 u92 92),(R u65 Z127 65)⟩,⟨(R u87 Z1193 87),(R Z5122 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1993,Z5754,Z1993,Z1993⟩,⟨Z2756,(R Z6570 u30 30),Z2756,Z2756⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3873,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u91 Z1397 91),Z5221,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨Z2177,Z5868,Z2177,Z2177⟩,⟨Z2878,Z6812,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z809 76),Z4332,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1601,Z5363,Z1601,Z1601⟩,⟨(R u109 Z2358 109),Z6152,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3189,(R Z7073 u30 30),Z3189,Z3189⟩⟩,⟨⟨(R u24 Z1006 24),Z4660,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1859,Z5489,Z1859,Z1859⟩,⟨(R u113 Z2556 113),Z6336,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3412,(R (R Z7360 u16 16) u92 92),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,Z7412,(R u1 Z18 1)⟩,⟨(R u87 Z1070 87),Z4718,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1890,Z5609,Z1890,Z1890⟩,⟨(R Z2650 u60 60),Z6396,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u1 Z213 1),Z3708,(R Z7776 u30 30),(R u1 Z213 1)⟩,⟨(R Z1275 u27 27),(R Z5156 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2048,Z5778,Z2048,Z2048⟩,⟨Z2784,Z6616,Z2784,Z2784⟩⟩,⟨⟨(R u76 Z489 76),(R Z4145 u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1493,Z5271,Z1493,Z1493⟩,⟨(R u43 Z2223 43),Z6002,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2972 u60 60),Z6898,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z920,Z4468,Z920,Z920⟩,⟨(R u128 Z1655 128),Z5396,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u128 Z2477 128),Z6218,(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨(R u128 Z3239 128),(R Z7217 u92 92),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,(R Z7451 u92 92),(R u1 Z38 1)⟩,⟨(R u24 Z1107 24),(R Z5075 u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1955,Z5649,Z1955,Z1955⟩,⟨Z2670,Z6438,Z2670,Z2670⟩⟩,⟨⟨(R u8 Z263 8),Z3765,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1309,(R Z5178 u78 78),Z1309,Z1309⟩,⟨(R u8 Z2064 8),Z5818,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u87 Z2823 87),Z6684,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u45 Z634 45),Z4189,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1514,Z5299,Z1514,Z1514⟩,⟨(R u109 Z2314 109),Z6060,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3011 43),(R Z6936 u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z959 u23 23),Z4559,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1769,Z5433,Z1769,Z1769⟩,⟨(R u113 Z2511 113),(R Z6270 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z7296 u16 16),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,(R Z7578 u92 92),(R u65 Z70 65)⟩,⟨(R Z1144 u88 88),(R Z5095 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1981,Z5736,Z1981,Z1981⟩,⟨(R u113 Z2714 113),(R Z6538 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3825,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1341,Z5203,Z1341,Z1341⟩,⟨(R Z2098 u72 72),Z5843,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2852,(R (R Z6770 u16 16) u30 30),Z2852,Z2852⟩⟩,⟨⟨(R Z747 u16 16),Z4248,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1568 u78 78),Z5322,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u45 Z2330 45),Z6116,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3150 109),(R Z7003 u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u24 Z994 24),Z4588,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u107 Z1818 107),Z5467,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),(R Z6312 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3326,(R Z7327 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3653,(R Z7703 u30 30),(R u8 Z160 8)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5138 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2006,Z5759,Z2006,Z2006⟩,⟨Z2763,(R Z6578 u30 30),Z2763,Z2763⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3877,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123),Z5242,(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123)⟩,⟨Z2200,Z5962,Z2200,Z2200⟩,⟨(R u49 Z2902 49),(R Z6842 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4347,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1606 87),Z5368,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2381 u78 78),Z6160,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u128 Z3196 128),(R Z7141 u30 30),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z1018,Z4674,Z1018,Z1018⟩,⟨Z1863,Z5497,Z1863,Z1863⟩,⟨Z2575,Z6344,Z2575,Z2575⟩,⟨Z3420,(R (R Z7365 u16 16) u30 30),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,Z7421,(R u65 Z22 65)⟩,⟨Z1077,(R Z5058 u78 78),Z1077,Z1077⟩,⟨Z1913,Z5613,Z1913,Z1913⟩,⟨(R Z2654 u60 60),(R Z6414 u30 30),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R Z7783 u30 30),(R u65 Z227 65)⟩,⟨(R u91 Z1281 91),(R Z5161 u78 78),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2052,Z5784,Z2052,Z2052⟩,⟨Z2793,Z6640,Z2793,Z2793⟩⟩,⟨⟨(R Z510 u78 78),(R Z4150 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1498,Z5276,Z1498,Z1498⟩,⟨(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123),Z6014,(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123)⟩,⟨Z2978,(R Z6917 u16 16),Z2978,Z2978⟩⟩,⟨⟨Z924,Z4528,Z924,Z924⟩,⟨Z1678,Z5402,Z1678,Z1678⟩,⟨(R u49 Z2491 49),(R Z6234 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7239 u30 30),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3557,(R Z7456 u30 30),(R u1 Z42 1)⟩,⟨Z1126,(R Z5080 u78 78),Z1126,Z1126⟩,⟨Z1964,Z5710,Z1964,Z1964⟩,⟨(R u124 Z2674 124),(R Z6496 u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z292,Z3794,Z292,Z292⟩,⟨Z1316,(R Z5183 u78 78),Z1316,Z1316⟩,⟨(R u8 Z2068 8),Z5824,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2830,Z6702,Z2830,Z2830⟩⟩,⟨⟨(R u109 Z660 109),Z4204,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1518,Z5305,Z1518,Z1518⟩,⟨(R u109 Z2318 109),Z6070,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3105,(R Z6950 u30 30),Z3105,Z3105⟩⟩,⟨⟨(R u87 Z969 87),Z4566,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1774,Z5438,Z1774,Z1774⟩,⟨(R u113 Z2515 113),(R Z6280 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R Z7301 u16 16),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R Z7595 u92 92),(R u1 Z89 1)⟩,⟨(R u87 Z1185 87),(R Z5100 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1985,Z5742,Z1985,Z1985⟩,⟨(R u113 Z2725 113),(R Z6550 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3843,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1351,Z5209,Z1351,Z1351⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5853,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2861 u64 64),Z6782,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z752,Z4272,Z752,Z752⟩,⟨Z1572,Z5341,Z1572,Z1572⟩,⟨(R u45 Z2334 45),(R Z6132 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3179 u64 64),(R Z7007 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z998,Z4624,Z998,Z998⟩,⟨(R u107 Z1830 107),Z5472,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2532 49),Z6320,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3357,(R (R Z7343 u16 16) u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z177,Z3665,(R (R Z7736 u30 30) u92 92),Z177⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z5142 u78 78),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2020,Z5763,Z2020,Z2020⟩,⟨Z2771,(R Z6586 u30 30),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1436 u12 12) u27 27) u60 60),Z5258,(R (R (R Z1436 u12 12) u27 27) u60 60),(R (R (R Z1436 u12 12) u27 27) u60 60)⟩,⟨(R Z2204 u108 108),Z5970,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R u113 Z2937 113),(R Z6851 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4362,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u91 Z1611 91),Z5373,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6178,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u128 Z3200 128),Z7160,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z4678,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1869,Z5502,Z1869,Z1869⟩,⟨(R u49 Z2587 49),(R Z6364 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3455,(R Z7375 u16 16),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3464,(R Z7388 u16 16),(R u1 Z4 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4692,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1879,Z5599,Z1879,Z1879⟩,⟨(R u113 Z2613 113),Z6378,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3675,(R Z7754 u92 92),(R Z190 u72 72)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z5148 u78 78),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2032,Z5769,Z2032,Z2032⟩,⟨Z2776,(R Z6596 u30 30),Z2776,Z2776⟩⟩,⟨⟨Z476,Z3886,Z476,Z476⟩,⟨Z1477,Z5263,Z1477,Z1477⟩,⟨(R u43 Z2213 43),Z5980,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2956,Z6870,Z2956,Z2956⟩⟩,⟨⟨Z894,Z4444,Z894,Z894⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5378,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6196 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3209,(R (R Z7179 u16 16) u30 30),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3519,Z7440,(R u65 Z28 65)⟩,⟨Z1095,(R Z5065 u78 78),Z1095,Z1095⟩,⟨(R u109 Z1931 109),Z5628,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2663 124),Z6424,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3758,(R Z7791 u30 30),(R u65 Z239 65)⟩,⟨Z1290,(R Z5167 u78 78),Z1290,Z1290⟩,⟨Z2057,Z5796,Z2057,Z2057⟩,⟨(R Z2810 u23 23),Z6660,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R Z4170 u78 78),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108)⟩,⟨Z1504,Z5286,Z1504,Z1504⟩,⟨(R u45 Z2300 45),Z6036,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z2986 124),(R Z6925 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z931,Z4539,Z931,Z931⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5408,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2499 49),(R Z6250 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7257 u30 30),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3581,Z7477,(R u65 Z63 65)⟩,⟨Z1131,(R Z5086 u78 78),Z1131,Z1131⟩,⟨Z1970,Z5716,Z1970,Z1970⟩,⟨(R u49 Z2688 49),Z6514,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3810,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1327,(R Z5192 u78 78),Z1327,Z1327⟩,⟨Z2080,Z5831,Z2080,Z2080⟩,⟨Z2840,Z6725,Z2840,Z2840⟩⟩,⟨⟨(R Z693 u16 16),Z4220,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1552,Z5314,Z1552,Z1552⟩,⟨(R u109 Z2323 109),Z6096,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3134 109),Z6969,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u87 Z981 87),Z4581,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1781,Z5459,Z1781,Z1781⟩,⟨(R u113 Z2521 113),Z6294,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3318,(R (R Z7311 u16 16) u30 30),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R Z7603 u30 30),(R u65 Z117 65)⟩,⟨(R u87 Z1190 87),(R Z5119 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1990,Z5749,Z1990,Z1990⟩,⟨Z2749,(R Z6560 u92 92),Z2749,Z2749⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3861,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R Z1356 u92 92),Z5217,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2155,Z5862,Z2155,Z2155⟩,⟨Z2872,Z6800,Z2872,Z2872⟩⟩,⟨⟨(R Z773 u75 75),Z4312,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R Z1594 u23 23) u27 27),Z5348,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u45 Z2339 45),Z6145,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 Z3185 128),(R (R Z7059 u16 16) u30 30),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨Z1003,Z4648,Z1003,Z1003⟩,⟨Z1853,Z5486,Z1853,Z1853⟩,⟨(R u113 Z2553 113),Z6330,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3378,(R (R Z7354 u16 16) u92 92),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,(R Z7401 u92 92),(R u1 Z12 1)⟩,⟨(R Z1064 u23 23),Z4706,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z1887 u108 108),Z5606,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2628,Z6388,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z201 1),Z3684,(R Z7770 u30 30),(R u1 Z201 1)⟩,⟨(R u24 (R Z1223 u23 23) 24),(R Z5152 u78 78),(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,⟨Z2044,Z5774,Z2044,Z2044⟩,⟨Z2781,Z6610,Z2781,Z2781⟩⟩,⟨⟨(R Z483 u12 12),(R Z4125 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1489 u30 30),Z5268,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2219 43),(R Z5994 u30 30),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2966,(R Z6892 u30 30),Z2966,Z2966⟩⟩,⟨⟨Z906,Z4454,Z906,Z906⟩,⟨(R u24 Z1630 24),Z5389,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6210,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),(R Z7193 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3525,(R Z7447 u92 92),(R u65 Z34 65)⟩,⟨Z1101,(R Z5071 u78 78),Z1101,Z1101⟩,⟨Z1947,Z5645,Z1947,Z1947⟩,⟨Z2667,Z6432,Z2667,Z2667⟩⟩,⟨⟨(R u8 Z258 8),Z3762,Z7837,(R u8 Z258 8)⟩,⟨Z1299,(R Z5173 u78 78),Z1299,Z1299⟩,⟨Z2061,Z5807,Z2061,Z2061⟩,⟨(R u87 Z2820 87),Z6676,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z618,(R Z4182 u78 78),Z618,Z618⟩,⟨Z1509,Z5291,Z1509,Z1509⟩,⟨(R u45 Z2311 45),Z6048,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2990,(R Z6930 u16 16),Z2990,Z2990⟩⟩,⟨⟨Z936,Z4554,Z936,Z936⟩,⟨Z1755,Z5414,Z1755,Z1755⟩,⟨(R u113 Z2508 113),(R (R Z6260 u16 16) u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 Z3300 128),(R Z7263 u30 30),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3587,(R Z7534 u30 30),(R u65 Z67 65)⟩,⟨Z1141,(R Z5092 u78 78),Z1141,Z1141⟩,⟨Z1976,Z5728,Z1976,Z1976⟩,⟨(R u113 Z2708 113),Z6528,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3817,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1338,Z5198,Z1338,Z1338⟩,⟨Z2089,Z5838,Z2089,Z2089⟩,⟨Z2846,Z6758,Z2846,Z2846⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4236,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1563,Z5319,Z1563,Z1563⟩,⟨(R u109 Z2327 109),Z6110,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3143 109),(R Z6997 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z991,Z4585,Z991,Z991⟩,⟨(R u43 Z1792 43),Z5464,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2525 49),Z6306,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3322,(R (R Z7323 u16 16) u30 30),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R Z7695 u92 92),(R u65 Z130 65)⟩,⟨(R u87 Z1194 87),(R Z5123 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1994,Z5755,Z1994,Z1994⟩,⟨Z2757,(R Z6572 u30 30),Z2757,Z2757⟩⟩,⟨⟨(R u8 Z366 8),Z3874,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),Z5236,(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨Z2178,Z5871,Z2178,Z2178⟩,⟨(R u128 Z2880 128),Z6833,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u76 Z810 76),Z4340,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5365,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u109 Z2360 109),Z6154,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3191,(R Z7098 u30 30),Z3191,Z3191⟩⟩,⟨⟨(R u24 Z1007 24),Z4668,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1860,Z5492,Z1860,Z1860⟩,⟨(R u113 Z2557 113),Z6338,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3415,(R (R Z7362 u16 16) u30 30),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R Z7413 u92 92),(R u65 Z19 65)⟩,⟨(R u87 Z1071 87),Z4720,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u45 Z1892 45),Z5610,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2651,Z6406,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z221 65),Z3710,(R Z7777 u30 30),(R u65 Z221 65)⟩,⟨(R Z1276 u27 27),(R Z5158 u78 78),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2049,Z5779,Z2049,Z2049⟩,⟨Z2785,Z6618,Z2785,Z2785⟩⟩,⟨⟨(R u76 Z499 76),(R Z4146 u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1494,Z5272,Z1494,Z1494⟩,⟨(R u43 Z2224 43),Z6006,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z2973 124),(R Z6901 u16 16),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z921,Z4514,Z921,Z921⟩,⟨(R u128 Z1661 128),Z5397,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u128 Z2481 128),Z6220,(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨(R u128 Z3241 128),(R Z7218 u30 30),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3551,(R Z7453 u30 30),(R u1 Z39 1)⟩,⟨(R u24 Z1108 24),(R Z5077 u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1956,Z5652,Z1956,Z1956⟩,⟨(R u124 Z2671 124),Z6442,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z267,Z3769,Z267,Z267⟩,⟨Z1310,(R Z5179 u78 78),Z1310,Z1310⟩,⟨(R u8 Z2065 8),Z5819,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2827,Z6690,Z2827,Z2827⟩⟩,⟨⟨(R u45 Z638 45),Z4191,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1515,Z5301,Z1515,Z1515⟩,⟨(R u109 Z2315 109),(R Z6064 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3016 43),(R Z6937 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z960 u27 27),Z4560,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1770,Z5435,Z1770,Z1770⟩,⟨(R u113 Z2512 113),(R Z6272 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u128 Z3304 128),(R (R Z7297 u16 16) u92 92),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,Z7586,(R u65 Z71 65)⟩,⟨(R Z1145 u88 88),(R Z5096 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1982,Z5738,Z1982,Z1982⟩,⟨(R u113 Z2718 113),(R Z6540 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3829,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1342,Z5204,Z1342,Z1342⟩,⟨(R Z2099 u72 72),Z5846,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u24 Z2853 24),(R Z6773 u16 16),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z748 u16 16),Z4252,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1569 u78 78),Z5323,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u45 Z2331 45),Z6118,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3151 109),(R Z7004 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u24 Z995 24),Z4592,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u107 Z1819 107),Z5468,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),(R Z6314 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3327,(R Z7328 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3654,Z7728,(R Z165 u12 12)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5139 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2008,Z5760,Z2008,Z2008⟩,⟨Z2764,(R Z6580 u30 30),Z2764,Z2764⟩⟩,⟨⟨Z406,Z3878,Z406,Z406⟩,⟨(R (R u91 (R Z1412 u75 75) 91) u123 123),Z5243,(R (R u91 (R Z1412 u75 75) 91) u123 123),(R (R u91 (R Z1412 u75 75) 91) u123 123)⟩,⟨Z2201,Z5964,Z2201,Z2201⟩,⟨(R u49 Z2908 49),(R Z6843 u92 92),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4350,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1608,Z5369,Z1608,Z1608⟩,⟨Z2382,(R Z6170 u16 16),Z2382,Z2382⟩,⟨(R u128 Z3197 128),Z7152,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z1019,Z4675,Z1019,Z1019⟩,⟨Z1864,Z5498,Z1864,Z1864⟩,⟨(R u49 Z2576 49),Z6350,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3451,(R (R Z7366 u16 16) u30 30),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3503,(R Z7434 u92 92),(R u65 Z23 65)⟩,⟨(R u87 Z1082 87),(R Z5060 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 Z1918 109),Z5615,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2659 124),(R Z6416 u30 30),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z231 65),Z3735,(R Z7784 u30 30),(R u65 Z231 65)⟩,⟨(R u91 Z1283 91),(R Z5163 u78 78),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u8 Z2053 8),Z5785,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2795,Z6642,Z2795,Z2795⟩⟩,⟨⟨(R u43 Z525 43),(R Z4152 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1499,Z5280,Z1499,Z1499⟩,⟨(R u43 Z2243 43),Z6016,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2979,(R Z6919 u16 16),Z2979,Z2979⟩⟩,⟨⟨Z926,Z4530,Z926,Z926⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5403,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2492 49),(R Z6236 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u128 Z3292 128),Z7246,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3559,(R Z7457 u30 30),(R u1 Z43 1)⟩,⟨Z1127,(R Z5081 u78 78),Z1127,Z1127⟩,⟨Z1965,Z5711,Z1965,Z1965⟩,⟨Z2677,(R Z6498 u30 30),Z2677,Z2677⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3795,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1317,(R Z5185 u78 78),Z1317,Z1317⟩,⟨(R u8 Z2069 8),Z5826,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u87 Z2831 87),Z6704,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u109 Z663 109),Z4210,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1546,Z5306,Z1546,Z1546⟩,⟨(R u109 Z2319 109),Z6072,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 Z3108 45),Z6960,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u91 Z970 91),Z4568,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1775,Z5439,Z1775,Z1775⟩,⟨(R u113 Z2516 113),(R Z6282 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u128 (R u124 Z3308 124) 128),(R Z7302 u16 16),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R Z7598 u30 30),(R u1 Z91 1)⟩,⟨(R u87 Z1186 87),(R Z5101 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1986,Z5743,Z1986,Z1986⟩,⟨(R u113 Z2726 113),(R Z6552 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3845,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1352,Z5211,Z1352,Z1352⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5855,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,(R Z6784 u30 30),Z2867,Z2867⟩⟩,⟨⟨Z753,Z4274,Z753,Z753⟩,⟨Z1575,Z5342,Z1575,Z1575⟩,⟨(R u45 Z2335 45),(R Z6134 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7009,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z999,Z4626,Z999,Z999⟩,⟨Z1833,Z5479,Z1833,Z1833⟩,⟨(R u113 Z2549 113),Z6322,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3359,(R (R Z7344 u16 16) u30 30),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3668,(R (R Z7737 u30 30) u92 92),(R u76 Z181 76)⟩,⟨(R u24 Z1214 24),(R Z5143 u78 78),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2021,Z5764,Z2021,Z2021⟩,⟨Z2772,(R Z6588 u30 30),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z449 65),Z3882,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1437 u12 12) u27 27) u60 60),Z5259,(R (R (R Z1437 u12 12) u27 27) u60 60),(R (R (R Z1437 u12 12) u27 27) u60 60)⟩,⟨(R Z2205 u108 108),Z5972,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R Z2942 u123 123),(R Z6852 u30 30),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4364,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1612 87),Z5374,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6182,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3201,(R Z7173 u16 16),Z3201,Z3201⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z4679,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1870,Z5504,Z1870,Z1870⟩,⟨(R u49 Z2588 49),(R Z6366 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3456,(R Z7379 u16 16),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,(R Z7389 u16 16),(R u1 Z5 1)⟩,⟨Z1042,Z4696,Z1042,Z1042⟩,⟨Z1882,Z5601,Z1882,Z1882⟩,⟨(R u113 Z2614 113),Z6380,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z194,Z3677,(R Z7755 u92 92),Z194⟩,⟨(R u24 Z1219 24),(R Z5149 u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2034,Z5770,Z2034,Z2034⟩,⟨Z2778,Z6602,Z2778,Z2778⟩⟩,⟨⟨Z477,Z3970,Z477,Z477⟩,⟨Z1481,Z5264,Z1481,Z1481⟩,⟨(R u43 Z2214 43),Z5986,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2963,Z6871,Z2963,Z2963⟩⟩,⟨⟨Z897,Z4449,Z897,Z897⟩,⟨(R u91 Z1617 91),Z5380,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨Z2435,(R Z6198 u30 30),Z2435,Z2435⟩,⟨Z3211,Z7189,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,Z7441,(R u65 Z29 65)⟩,⟨(R u24 Z1096 24),(R Z5067 u78 78),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 Z1936 109),Z5636,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2664,Z6426,Z2664,Z2664⟩⟩,⟨⟨Z244,Z3759,(R Z7792 u30 30),Z244⟩,⟨(R u91 Z1292 91),(R Z5168 u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u8 Z2058 8),Z5797,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2811 u23 23),Z6662,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R Z4172 u78 78),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108)⟩,⟨Z1505,Z5287,Z1505,Z1505⟩,⟨(R u45 Z2301 45),(R Z6038 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z2987 124),(R Z6926 u16 16),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z932,Z4540,Z932,Z932⟩,⟨Z1731,Z5410,Z1731,Z1731⟩,⟨(R u49 Z2505 49),(R Z6252 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R Z7259 u30 30),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3582,Z7484,(R u65 Z64 65)⟩,⟨Z1138,(R Z5087 u78 78),Z1138,Z1138⟩,⟨Z1972,Z5724,Z1972,Z1972⟩,⟨(R u49 Z2693 49),Z6518,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3811,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1328 u30 30),Z5193,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2081,Z5833,Z2081,Z2081⟩,⟨Z2841,(R Z6732 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4224,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1554,Z5316,Z1554,Z1554⟩,⟨(R u109 Z2324 109),Z6102,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3137 109),(R Z6982 u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u91 Z982 91),Z4582,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1782,Z5460,Z1782,Z1782⟩,⟨Z2522,Z6296,Z2522,Z2522⟩,⟨Z3319,(R Z7315 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,Z7628,(R u65 Z118 65)⟩,⟨(R u87 Z1191 87),(R Z5120 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1991,Z5752,Z1991,Z1991⟩,⟨Z2750,(R Z6562 u92 92),Z2750,Z2750⟩⟩,⟨⟨(R u8 Z360 8),Z3866,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1357 u92 92),Z5218,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2175,Z5864,Z2175,Z2175⟩,⟨(R u128 Z2874 128),Z6801,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z775 u75 75),Z4329,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u91 Z1599 91),Z5350,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u109 Z2356 109),Z6146,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 Z3186 128),(R Z7062 u16 16),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z1004,Z4652,Z1004,Z1004⟩,⟨Z1856,Z5487,Z1856,Z1856⟩,⟨(R u113 Z2554 113),Z6332,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3380,(R (R Z7356 u16 16) u92 92),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3491,(R Z7402 u30 30),(R u1 Z14 1)⟩,⟨(R Z1065 u23 23),Z4708,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z1888 u108 108),Z5607,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2647,Z6390,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z206 1),Z3688,(R Z7772 u30 30),(R u1 Z206 1)⟩,⟨Z1254,(R Z5153 u78 78),Z1254,Z1254⟩,⟨Z2046,Z5775,Z2046,Z2046⟩,⟨Z2782,Z6612,Z2782,Z2782⟩⟩,⟨⟨Z484,(R Z4126 u78 78),Z484,Z484⟩,⟨(R Z1490 u30 30),Z5269,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2221 43),(R Z5996 u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2970 u60 60),Z6895,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z907,Z4456,Z907,Z907⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5391,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6214,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3236 u64 64),Z7198,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3545,(R Z7448 u92 92),Z35⟩,⟨Z1102,(R Z5072 u78 78),Z1102,Z1102⟩,⟨Z1949,Z5646,Z1949,Z1949⟩,⟨(R u124 Z2668 124),Z6434,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u8 Z261 8),Z3763,Z7843,(R u8 Z261 8)⟩,⟨Z1305,(R Z5174 u78 78),Z1305,Z1305⟩,⟨(R u8 Z2062 8),Z5810,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2821,Z6678,Z2821,Z2821⟩⟩,⟨⟨(R u45 Z622 45),(R Z4184 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1510,Z5293,Z1510,Z1510⟩,⟨(R u45 Z2312 45),Z6050,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2991,Z6933,Z2991,Z2991⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z4557,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1756,Z5417,Z1756,Z1756⟩,⟨(R u113 Z2509 113),(R Z6264 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u128 (R u124 Z3301 124) 128),(R Z7293 u16 16),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R Z7535 u30 30),(R u65 Z68 65)⟩,⟨(R Z1142 u88 88),(R Z5093 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1979,Z5730,Z1979,Z1979⟩,⟨(R u113 Z2712 113),(R (R Z6534 u30 30) u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3818,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1339,Z5201,Z1339,Z1339⟩,⟨Z2096,Z5839,Z2096,Z2096⟩,⟨(R u24 Z2847 24),(R Z6764 u16 16),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z724,Z4238,Z724,Z724⟩,⟨(R Z1566 u78 78),Z5320,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u109 Z2328 109),Z6112,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3145 109),(R Z6999 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z992,Z4586,Z992,Z992⟩,⟨(R u43 Z1793 43),Z5465,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2526 49),Z6308,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3324,(R Z7325 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3641,(R Z7701 u30 30),(R Z139 u75 75)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5125 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z1995,Z5756,Z1995,Z1995⟩,⟨Z2759,(R Z6574 u30 30),Z2759,Z2759⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3875,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123),Z5237,(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123)⟩,⟨Z2180,Z5958,Z2180,Z2180⟩,⟨(R u128 Z2883 128),Z6837,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u76 Z822 76),Z4344,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u91 Z1604 91),Z5366,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 Z2361 109),Z6156,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3193,Z7126,Z3193,Z3193⟩⟩,⟨⟨(R u24 Z1008 24),Z4672,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1861,Z5494,Z1861,Z1861⟩,⟨(R u113 Z2558 113),Z6340,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3417,(R (R Z7363 u16 16) u30 30),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R Z7414 u30 30),(R u65 Z20 65)⟩,⟨(R u87 Z1072 87),Z4732,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u45 Z1904 45),Z5611,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2652 u60 60),(R Z6410 u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z225 65),Z3712,(R Z7778 u30 30),(R u65 Z225 65)⟩,⟨(R Z1278 u27 27),(R Z5159 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2050,Z5781,Z2050,Z2050⟩,⟨Z2786,Z6624,Z2786,Z2786⟩⟩,⟨⟨(R u76 Z500 76),(R Z4147 u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1495,Z5273,Z1495,Z1495⟩,⟨(R u107 Z2232 107),Z6008,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z2975 124),Z6902,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z922,Z4516,Z922,Z922⟩,⟨(R u128 Z1667 128),Z5398,(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R Z2483 u108 108),Z6222,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨(R u128 Z3246 128),Z7223,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3553,(R Z7454 u30 30),(R u1 Z40 1)⟩,⟨(R u24 Z1111 24),(R Z5078 u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1959,Z5708,Z1959,Z1959⟩,⟨(R u124 Z2672 124),Z6444,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z272,Z3774,Z272,Z272⟩,⟨Z1311,(R Z5181 u78 78),Z1311,Z1311⟩,⟨Z2066,Z5822,Z2066,Z2066⟩,⟨(R u87 Z2828 87),Z6692,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u109 Z657 109),Z4192,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1516,Z5302,Z1516,Z1516⟩,⟨(R u109 Z2316 109),(R Z6066 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6942,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u91 (R u87 Z967 87) 91),Z4562,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1771,Z5436,Z1771,Z1771⟩,⟨(R u113 Z2513 113),(R Z6276 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u128 Z3305 128),(R (R Z7298 u16 16) u30 30),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨Z87,Z3596,(R (R Z7588 u30 30) u92 92),Z87⟩,⟨Z1146,(R Z5097 u78 78),Z1146,Z1146⟩,⟨Z1983,Z5739,Z1983,Z1983⟩,⟨(R u113 Z2719 113),(R Z6542 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z344,Z3830,Z344,Z344⟩,⟨Z1343,Z5206,Z1343,Z1343⟩,⟨(R Z2100 u72 72),Z5849,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u24 Z2856 24),(R Z6774 u16 16),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z749 u16 16),Z4254,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1570 u78 78),Z5325,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u45 Z2332 45),Z6126,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3153,(R Z7005 u30 30),Z3153,Z3153⟩⟩,⟨⟨(R u24 Z996 24),Z4596,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u107 Z1827 107),Z5469,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2530 49),(R Z6316 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3328,(R Z7329 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3656,(R (R Z7733 u30 30) u92 92),(R u76 Z175 76)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5140 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2017,Z5761,Z2017,Z2017⟩,⟨Z2769,(R Z6582 u30 30),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z414 1),Z3879,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1424,Z5245,Z1424,Z1424⟩,⟨(R Z2202 u108 108),(R Z5966 u16 16),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u113 Z2924 113),(R Z6849 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4352,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5371,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6174,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u128 Z3198 128),Z7158,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z1025,Z4676,Z1025,Z1025⟩,⟨Z1866,Z5499,Z1866,Z1866⟩,⟨(R u49 Z2579 49),Z6358,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3452,(R (R Z7367 u16 16) u30 30),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,(R Z7435 u30 30),(R u65 Z24 65)⟩,⟨(R u87 Z1083 87),(R Z5062 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 Z1924 109),Z5616,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2660,Z6418,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z232 65),Z3738,(R Z7785 u30 30),(R u65 Z232 65)⟩,⟨(R u91 Z1284 91),(R Z5164 u78 78),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2054,Z5788,Z2054,Z2054⟩,⟨Z2801,Z6648,Z2801,Z2801⟩⟩,⟨⟨(R u43 Z530 43),(R Z4164 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1500,Z5281,Z1500,Z1500⟩,⟨(R u43 Z2244 43),Z6022,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2983 124),(R Z6921 u16 16),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z927,Z4532,Z927,Z927⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5404,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2493 49),(R Z6240 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u128 Z3293 128),(R (R Z7248 u30 30) u92 92),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3560,(R Z7458 u30 30),(R u1 Z44 1)⟩,⟨Z1128,(R Z5082 u78 78),Z1128,Z1128⟩,⟨Z1966,Z5712,Z1966,Z1966⟩,⟨Z2681,(R Z6500 u30 30),Z2681,Z2681⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3797,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1321,(R Z5186 u78 78),Z1321,Z1321⟩,⟨Z2076,Z5827,Z2076,Z2076⟩,⟨(R u87 Z2832 87),Z6713,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u109 Z664 109),Z4212,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1547,Z5308,Z1547,Z1547⟩,⟨(R u109 Z2320 109),Z6084,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3113 45),(R Z6961 u92 92),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u91 Z971 91),Z4570,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1778,Z5441,Z1778,Z1778⟩,⟨(R u113 Z2517 113),(R Z6284 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R Z7303 u16 16),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R Z7599 u30 30),(R u1 Z92 1)⟩,⟨(R u87 Z1187 87),(R Z5116 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1987,Z5745,Z1987,Z1987⟩,⟨Z2731,(R Z6554 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z354 8),Z3848,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1353,Z5212,Z1353,Z1353⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5856,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 Z2868 128),Z6787,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z758,Z4288,Z758,Z758⟩,⟨Z1576,Z5344,Z1576,Z1576⟩,⟨(R u45 Z2336 45),(R Z6136 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7023,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u24 Z1000 24),Z4628,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1837,Z5482,Z1837,Z1837⟩,⟨(R u113 Z2550 113),Z6324,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3372,(R Z7347 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3670,(R (R Z7738 u30 30) u92 92),(R u76 Z182 76)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5144 u78 78),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2022,Z5766,Z2022,Z2022⟩,⟨Z2773,(R Z6590 u30 30),Z2773,Z2773⟩⟩,⟨⟨(R Z455 u75 75),Z3883,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R (R (R Z1438 u12 12) u27 27) u60 60),Z5260,(R (R (R Z1438 u12 12) u27 27) u60 60),(R (R (R Z1438 u12 12) u27 27) u60 60)⟩,⟨Z2206,Z5974,Z2206,Z2206⟩,⟨Z2946,Z6857,Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4368,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1613 87),Z5375,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6184,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3202,(R Z7175 u16 16),Z3202,Z3202⟩⟩,⟨⟨(R Z1038 u88 88),Z4680,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1873,Z5505,Z1873,Z1873⟩,⟨(R u113 Z2602 113),(R Z6368 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3458,(R Z7384 u16 16),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3467,(R Z7392 u16 16),(R u1 Z8 1)⟩,⟨Z1062,Z4702,Z1062,Z1062⟩,⟨(R Z1884 u108 108),Z5603,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u113 Z2617 113),Z6382,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3680,(R Z7759 u92 92),(R u1 Z195 1)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R Z5150 u78 78),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2041,Z5772,Z2041,Z2041⟩,⟨Z2779,Z6604,Z2779,Z2779⟩⟩,⟨⟨Z478,(R Z4121 u78 78),Z478,Z478⟩,⟨(R Z1487 u30 30),Z5266,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u43 Z2216 43),(R Z5990 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2964,Z6872,Z2964,Z2964⟩⟩,⟨⟨Z904,Z4451,Z904,Z904⟩,⟨(R u87 Z1618 87),Z5381,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2456 u64 64),(R Z6200 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3232 u64 64),Z7191,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3522,Z7442,(R u65 Z30 65)⟩,⟨(R u24 Z1098 24),(R Z5068 u78 78),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1939,Z5639,Z1939,Z1939⟩,⟨(R u124 Z2665 124),Z6428,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z247,Z3760,Z7833,Z247⟩,⟨(R u91 Z1293 91),(R Z5170 u78 78),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u8 Z2059 8),Z5803,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u87 Z2817 87),Z6664,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R Z4174 u78 78),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108)⟩,⟨Z1506,Z5288,Z1506,Z1506⟩,⟨(R u45 Z2309 45),(R Z6040 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z2988 124),(R Z6927 u16 16),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z933,Z4548,Z933,Z933⟩,⟨Z1742,Z5411,Z1742,Z1742⟩,⟨(R u113 Z2506 113),(R (R Z6256 u16 16) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u128 Z3298 128),(R Z7260 u30 30),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3583,(R (R Z7522 u30 30) u92 92),(R u65 Z65 65)⟩,⟨Z1139,(R Z5089 u78 78),Z1139,Z1139⟩,⟨Z1973,Z5725,Z1973,Z1973⟩,⟨(R u49 Z2694 49),Z6522,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z300,Z3813,Z300,Z300⟩,⟨(R Z1330 u30 30),Z5195,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2086,Z5834,Z2086,Z2086⟩,⟨Z2843,(R Z6739 u30 30),Z2843,Z2843⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4228,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1556,Z5317,Z1556,Z1556⟩,⟨(R u109 Z2325 109),(R Z6106 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3139 109),Z6990,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z989,Z4583,Z989,Z989⟩,⟨Z1784,Z5462,Z1784,Z1784⟩,⟨(R u49 Z2523 49),Z6298,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3320,(R Z7321 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R (R Z7688 u30 30) u92 92),(R u65 Z126 65)⟩,⟨(R u87 Z1192 87),(R Z5121 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1992,Z5753,Z1992,Z1992⟩,⟨Z2754,(R Z6564 u92 92),Z2754,Z2754⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3868,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R Z1359 u92 92),Z5220,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2176,Z5865,Z2176,Z2176⟩,⟨(R u128 Z2877 128),(R Z6809 u30 30),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z776 u75 75),Z4330,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u87 Z1600 87),Z5351,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2357 109),Z6148,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3188 128),Z7071,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨Z1005,Z4656,Z1005,Z1005⟩,⟨Z1858,Z5488,Z1858,Z1858⟩,⟨(R u113 Z2555 113),Z6334,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3399,(R (R Z7357 u16 16) u92 92),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3493,Z7406,(R u1 Z16 1)⟩,⟨Z1067,Z4716,Z1067,Z1067⟩,⟨(R Z1889 u108 108),Z5608,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R Z2649 u60 60),Z6394,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u1 Z211 1),Z3707,(R Z7774 u30 30),(R u1 Z211 1)⟩,⟨Z1260,(R Z5155 u78 78),Z1260,Z1260⟩,⟨Z2047,Z5777,Z2047,Z2047⟩,⟨Z2783,Z6614,Z2783,Z2783⟩⟩,⟨⟨(R u76 Z488 76),(R Z4127 u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1491 u30 30),Z5270,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u43 Z2222 43),Z6000,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2971,Z6897,Z2971,Z2971⟩⟩,⟨⟨Z908,Z4465,Z908,Z908⟩,⟨Z1654,Z5392,Z1654,Z1654⟩,⟨(R (R Z2460 u16 16) u64 64),Z6216,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3237,Z7200,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R Z7449 u92 92),(R u1 Z37 1)⟩,⟨Z1105,(R Z5073 u78 78),Z1105,Z1105⟩,⟨Z1953,Z5648,Z1953,Z1953⟩,⟨(R u124 Z2669 124),Z6436,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u8 Z262 8),Z3764,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1307,(R Z5176 u78 78),Z1307,Z1307⟩,⟨Z2063,Z5813,Z2063,Z2063⟩,⟨(R u87 Z2822 87),Z6682,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4188 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1513,Z5298,Z1513,Z1513⟩,⟨(R u109 Z2313 109),Z6052,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2997,Z6935,Z2997,Z2997⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z4558,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1768,Z5432,Z1768,Z1768⟩,⟨(R u113 Z2510 113),(R Z6266 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7294 u16 16),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,Z7552,(R u65 Z69 65)⟩,⟨(R Z1143 u88 88),(R Z5094 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1980,Z5731,Z1980,Z1980⟩,⟨(R u113 Z2713 113),(R (R Z6536 u30 30) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z341,Z3823,Z341,Z341⟩,⟨Z1340,Z5202,Z1340,Z1340⟩,⟨(R Z2097 u72 72),Z5842,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u24 Z2850 24),(R Z6766 u16 16),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z746 u16 16),Z4240,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1567,Z5321,Z1567,Z1567⟩,⟨Z2329,Z6114,Z2329,Z2329⟩,⟨(R u109 Z3147 109),(R Z7002 u30 30),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z993,Z4587,Z993,Z993⟩,⟨(R u107 Z1815 107),Z5466,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2527 49),(R Z6310 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3325,(R Z7326 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3652,(R Z7702 u30 30),Z141⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5126 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z1996,Z5757,Z1996,Z1996⟩,⟨Z2762,(R Z6576 u30 30),Z2762,Z2762⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3876,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123),Z5239,(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123)⟩,⟨Z2198,Z5960,Z2198,Z2198⟩,⟨(R Z2889 u88 88),(R (R Z6839 u30 30) u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4345,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u91 Z1605 91),Z5367,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 Z2363 109),Z6158,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 Z3195 128),(R Z7139 u30 30),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z1009,Z4673,Z1009,Z1009⟩,⟨Z1862,Z5495,Z1862,Z1862⟩,⟨Z2574,Z6342,Z2574,Z2574⟩,⟨Z3418,(R (R Z7364 u16 16) u30 30),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,Z7419,(R u65 Z21 65)⟩,⟨Z1076,(R Z5057 u78 78),Z1076,Z1076⟩,⟨(R u45 Z1905 45),Z5612,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2653 u60 60),(R Z6412 u92 92),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3713,(R Z7782 u30 30),(R u65 Z226 65)⟩,⟨Z1279,(R Z5160 u78 78),Z1279,Z1279⟩,⟨Z2051,Z5782,Z2051,Z2051⟩,⟨Z2787,Z6634,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z501 76),(R Z4148 u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1497,Z5275,Z1497,Z1497⟩,⟨(R u107 Z2235 107),Z6010,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2976 124),(R Z6908 u30 30),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z923,Z4524,Z923,Z923⟩,⟨(R (R Z1672 u88 88) u92 92),Z5399,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u49 Z2490 49),Z6226,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3263 u123 123),(R Z7238 u92 92),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3555,(R Z7455 u30 30),(R u1 Z41 1)⟩,⟨Z1114,(R Z5079 u78 78),Z1114,Z1114⟩,⟨Z1962,Z5709,Z1962,Z1962⟩,⟨Z2673,(R Z6494 u92 92),Z2673,Z2673⟩⟩,⟨⟨Z283,Z3793,Z283,Z283⟩,⟨Z1315,(R Z5182 u78 78),Z1315,Z1315⟩,⟨(R u8 Z2067 8),Z5823,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u87 Z2829 87),Z6696,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u109 Z659 109),Z4196,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1517,Z5303,Z1517,Z1517⟩,⟨(R u109 Z2317 109),(R Z6068 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),Z6944,(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124)⟩⟩,⟨⟨(R u87 Z968 87),Z4564,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1772,Z5437,Z1772,Z1772⟩,⟨(R u113 Z2514 113),(R Z6278 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u128 Z3306 128),(R Z7299 u16 16),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨Z88,Z3609,(R Z7593 u92 92),Z88⟩,⟨(R Z1147 u88 88),(R Z5098 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1984,Z5741,Z1984,Z1984⟩,⟨(R u113 Z2720 113),(R Z6546 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3842,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1350,Z5207,Z1350,Z1350⟩,⟨(R Z2101 u72 72),Z5852,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u24 Z2859 24),Z6779,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z750,Z4256,Z750,Z750⟩,⟨(R Z1571 u78 78),Z5326,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2333 45),(R Z6130 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3158,(R Z7006 u30 30),Z3158,Z3158⟩⟩,⟨⟨Z997,Z4616,Z997,Z997⟩,⟨(R u107 Z1828 107),Z5471,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),Z6318,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3351,(R Z7330 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3658,(R (R Z7735 u30 30) u92 92),(R u76 Z176 76)⟩,⟨(R u24 Z1212 24),(R Z5141 u78 78),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2018,Z5762,Z2018,Z2018⟩,⟨Z2770,(R Z6584 u30 30),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z437 65),Z3880,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1435 u27 27) u60 60),Z5246,(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R Z2203 u108 108),(R Z5968 u16 16),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u113 Z2928 113),(R Z6850 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4356,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u91 Z1610 91),Z5372,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6176,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u128 Z3199 128),Z7159,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z1031,Z4677,Z1031,Z1031⟩,⟨Z1867,Z5501,Z1867,Z1867⟩,⟨(R u49 Z2586 49),(R Z6362 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3454,(R (R Z7368 u16 16) u30 30),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,Z7436,(R u65 Z25 65)⟩,⟨(R u87 Z1084 87),(R Z5063 u78 78),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u109 Z1925 109),Z5620,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2661,Z6420,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z233 65),Z3739,(R Z7787 u30 30),(R u65 Z233 65)⟩,⟨Z1286,(R Z5165 u78 78),Z1286,Z1286⟩,⟨Z2055,Z5791,Z2055,Z2055⟩,⟨Z2804,Z6654,Z2804,Z2804⟩⟩,⟨⟨(R u76 Z602 76),(R Z4166 u78 78),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1501,Z5283,Z1501,Z1501⟩,⟨(R u43 Z2247 43),Z6024,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z2984 124),(R (R Z6922 u16 16) u92 92),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z928,Z4536,Z928,Z928⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5406,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2495 49),(R Z6242 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u128 Z3294 128),(R Z7253 u92 92),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,(R Z7459 u30 30),(R u1 Z45 1)⟩,⟨Z1129,(R Z5083 u78 78),Z1129,Z1129⟩,⟨Z1967,Z5713,Z1967,Z1967⟩,⟨(R u49 Z2682 49),Z6506,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3799,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1322,(R Z5188 u78 78),Z1322,Z1322⟩,⟨Z2077,Z5828,Z2077,Z2077⟩,⟨(R u87 Z2833 87),(R Z6715 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z665 u78 78),Z4214,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1549,Z5309,Z1549,Z1549⟩,⟨(R u109 Z2321 109),Z6088,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3115 45),(R Z6962 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u91 (R u87 Z979 87) 91),Z4572,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1779,Z5442,Z1779,Z1779⟩,⟨(R u113 Z2518 113),(R Z6286 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u128 Z3310 128),(R Z7307 u16 16),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,(R Z7600 u30 30),(R u1 Z100 1)⟩,⟨(R u87 Z1188 87),(R Z5117 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1988,Z5746,Z1988,Z1988⟩,⟨Z2734,(R Z6556 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3849,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R Z1354 u92 92),Z5214,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5858,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2869,Z6788,Z2869,Z2869⟩⟩,⟨⟨Z764,Z4296,Z764,Z764⟩,⟨Z1582,Z5346,Z1582,Z1582⟩,⟨(R u45 Z2337 45),Z6138,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7024,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u24 Z1001 24),Z4636,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1849,Z5483,Z1849,Z1849⟩,⟨(R u113 Z2551 113),Z6326,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3373,(R Z7351 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z183,Z3671,(R (R Z7739 u30 30) u92 92),Z183⟩,⟨(R u24 Z1216 24),(R Z5146 u78 78),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2028,Z5767,Z2028,Z2028⟩,⟨Z2774,(R Z6592 u30 30),Z2774,Z2774⟩⟩,⟨⟨Z459,Z3884,Z459,Z459⟩,⟨(R (R Z1439 u12 12) u60 60),Z5261,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u43 Z2210 43),Z5976,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2952,Z6863,Z2952,Z2952⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4430,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1614,Z5376,Z1614,Z1614⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6190,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3203,(R Z7177 u16 16),Z3203,Z3203⟩⟩,⟨⟨(R Z1039 u92 92),Z4686,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1875,Z5508,Z1875,Z1875⟩,⟨(R u113 Z2604 113),Z6370,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3460,(R Z7385 u16 16),Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41816 ok41816)
