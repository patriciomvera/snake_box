import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s42255 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408201) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 7822194189957278826520) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 9298059832039456702516) (lf 1581121) (lf 1581121)) (node (lf 128108407095464) (lf 8781415869095107444750) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 110511187370117) (lf 3441021) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403964941) (lf 810742494416699420) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147973) (lf 7600977402648716738632) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443662515) (lf 8707664933691781955620) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 774708756708950046) (lf 10403094675) (lf 10403094675)) (node (lf 8929061900174174208146) (lf 9371702681051725103134) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728707) (lf 116011228069950) (lf 1728707) (lf 1728707)) (node (lf 14020088513050675347548) (lf 134153036497012) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12416393353) (lf 900825483422752832) (lf 12416393353) (lf 12416393353)) (node (lf 864792845495992472) (lf 7822230227550390878248) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 106994141370981130044981282) (lf 882780299124572168) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 1071984262045827152) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 7379535382582227583000) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581241) (lf 7600923349557583544374) (lf 1581241) (lf 1581241)) (node (lf 7315742765) (lf 1044938477173276686) (lf 7315742765) (lf 7315742765))) (node (node (lf 10403045515) (lf 878301993096364056) (lf 10403045515) (lf 10403045515)) (node (lf 130304812916909) (lf 954862082686615580) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197963) (lf 116010825875464) (lf 13893197963) (lf 13893197963)) (node (lf 139104664576213) (lf 96768163971110) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46731190509573) (lf 1144003926154002462) (lf 46731190509573) (lf 46731190509573)) (node (lf 99517816152213) (lf 7600869293167915466782) (lf 99517816152213) (lf 99517816152213)) (node (lf 680007) (lf 8707493781512778776584) (lf 680007) (lf 680007)) (node (lf 14093884496544365527102) (lf 1099008063262589036) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1279072873654468628) (lf 954873077803057219) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 9224227824150620029082) (lf 7822338313941447966760) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 666609716033650700) (lf 1876069) (lf 1876069)) (lf 3309861))) (node (node (node (lf 11074117765) (lf 3309923) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289445) (lf 7822338305145354944536) (lf 128104984289445) (lf 128104984289445)) (node (lf 112713432342661) (lf 7600923351756606799930) (lf 112713432342661) (lf 112713432342661)) (node (lf 1135037413930598572) (lf 101166882127892) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112711552835717) (lf 92369915805724) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228177935) (lf 1135009369000722460) (lf 4228177935) (lf 4228177935)) (node (lf 130305886822541) (lf 116011094409236) (lf 130305886822541) (lf 130305886822541)) (node (lf 974903) (lf 96768432406570) (lf 974903) (lf 974903))) (node (node (lf 954862087049461892) (lf 878304194132918326) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002839869819446395028) (lf 7822257243650597011486) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 729161) (lf 828752500516749320) (lf 729161) (lf 729161)) (node (lf 3162371) (lf 104465953325118) (lf 3162371) (lf 3162371))) (node (node (lf 855771350710796430) (lf 1135023665269669972) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1135012671898681516) (lf 7379562415175108132908) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16443547813) (lf 882802293383659532) (lf 16443547813) (lf 16443547813)) (lf 3195187))) (node (node (node (lf 11208417415) (lf 3277173) (lf 11208417415) (lf 11208417415)) (node (lf 3959775243) (lf 918821190502694940) (lf 3959775243) (lf 3959775243)) (node (lf 15503794375) (lf 9371900854828492554298) (lf 15503794375) (lf 15503794375)) (node (lf 131407344877774) (lf 1071938082557263892) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 86871016292486) (lf 109964249595932) (lf 86871016292486) (lf 86871016292486)) (node (lf 92484965266054652776169490) (lf 1144026463994478620) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131405532684431) (lf 130856045117550) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389615731) (lf 855781797546934322) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282159239) (lf 878307492936286266) (lf 12282159239) (lf 12282159239)) (node (lf 105015642841255) (lf 7822347315643144585246) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056395) (lf 882802293115224072) (lf 2056395) (lf 2056395)) (node (lf 3244301) (lf 127555966140496) (lf 3244301) (lf 3244301))) (node (node (lf 88255274378863047984037892) (lf 1134990677302804504) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341883) (lf 7822239241346715402292) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266164902) (lf 1062926485121794060) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506491)))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 7084360455804573614104) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 21475369022) (lf 9371864822732938641460) (lf 21475369022) (lf 21475369022)) (node (lf 16040960235) (lf 96766553358350) (lf 16040960235) (lf 16040960235))) (node (node (lf 900803497552822404) (lf 3359103) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390292621) (lf 900814488306286620) (lf 97318390292621) (lf 97318390292621)) (node (lf 127556839325892) (lf 9371873840927309676616) (lf 127556839325892) (lf 127556839325892)) (node (lf 2007157) (lf 1062950678135930916) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 864780749256523806) (lf 12013756563) (lf 12013756563)) (node (lf 64324987412517) (lf 7084324430306089467934) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 116011630723140) (lf 64327135043605) (lf 64327135043605)) (node (lf 1711436585663037532) (lf 1071961176730878014) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1946378251) (lf 918839882200670272) (lf 1946378251) (lf 1946378251)) (node (lf 11584834533905444192282) (lf 7379535391378320605224) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1876163) (lf 1098953083654373384) (lf 1876163) (lf 1876163)) (lf 3490077))) (node (node (node (lf 2483101701) (lf 3539285) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824421) (lf 9297996766251510611992) (lf 97318121824421) (lf 97318121824421)) (node (lf 614467) (lf 7822320307239519846454) (lf 614467) (lf 614467)) (node (lf 7315497005) (lf 8781505941087655018510) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624500363) (lf 878307490654584856) (lf 13624500363) (lf 13624500363)) (node (lf 130304812884109) (lf 864791188308672540) (lf 130304812884109) (lf 130304812884109)) (node (lf 42336231399437) (lf 950352989259120652) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104664461493) (lf 1098975077242667046) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 83418980840616371454885892) (lf 878307491728326696) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916265447573) (lf 6863008537417445982238) (lf 103916265447573) (lf 103916265447573)) (node (lf 974871) (lf 792711608869699592) (lf 974871) (lf 974871)) (node (lf 17114816751) (lf 855787295239290930) (lf 17114816751) (lf 17114816751))) (node (node (lf 1302559) (lf 954875276826345507) (lf 1302559) (lf 1302559)) (node (lf 106115557187765) (lf 9297969755648862617644) (lf 106115557187765) (lf 106115557187765)) (node (lf 7315693605) (lf 738667310071709708) (lf 7315693605) (lf 7315693605)) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3195245) (lf 13221798021) (lf 13221798021)) (node (lf 101716705222793) (lf 9298086838244058185752) (lf 101716705222793) (lf 101716705222793)) (node (lf 117111747289221) (lf 7527172404258653405242) (lf 117111747289221) (lf 117111747289221)) (node (lf 1135037413527748780) (lf 846774596413046804) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 918828891447050372) (lf 107214463729692) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1360147563424301070) (lf 927847081589604380) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 1062962225558880396) (lf 116010289283114) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114783975) (lf 103366442434602) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080579607) (lf 918841538581725238) (lf 2080579607) (lf 2080579607)) (node (lf 34638307680295) (lf 7527136360068471586846) (lf 34638307680295) (lf 34638307680295)) (node (lf 1007709) (lf 792724803009429512) (lf 1007709) (lf 1007709)) (node (lf 3293443) (lf 129754720993360) (lf 3293443) (lf 3293443))) (node (node (lf 12886196376) (lf 1144052856904466556) (lf 12886196376) (lf 12886196376)) (node (lf 35738356244511) (lf 9298023798844391161900) (lf 35738356244511) (lf 35738356244511)) (node (lf 7047274535) (lf 1071953477733564428) (lf 7047274535) (lf 7047274535)) (lf 3326259))) (node (node (node (lf 1677795335) (lf 3375481) (lf 1677795335) (lf 1677795335)) (node (lf 102815948431499) (lf 1144001175226662940) (lf 102815948431499) (lf 102815948431499)) (node (lf 15503777927) (lf 9298059838636526469184) (lf 15503777927) (lf 15503777927)) (node (lf 7449976937) (lf 6567788577942053109796) (lf 7449976937) (lf 7449976937))) (node (node (lf 113260302033030) (lf 112163272884252) (lf 113260302033030) (lf 113260302033030)) (node (lf 102816619602099) (lf 1135023662652096540) (lf 102816619602099) (lf 102816619602099)) (node (lf 130855776862350) (lf 116011228921918) (lf 130855776862350) (lf 130855776862350)) (node (lf 8523833403) (lf 107764488994884) (lf 8523833403) (lf 8523833403))) (node (node (lf 10330573011789929414664) (lf 954865381221548067) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651925158) (lf 9371900839435329765406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820749) (lf 1071953477465128968) (lf 6241820749) (lf 6241820749)) (node (lf 3457297) (lf 1062977068025610344) (lf 3457297) (lf 3457297))) (node (node (lf 95119098552453) (lf 7084261376612771282968) (lf 95119098552453) (lf 95119098552453)) (node (lf 69823216672799) (lf 7600896326860307644468) (lf 69823216672799) (lf 69823216672799)) (node (lf 7047258185) (lf 8781713105571002810380) (lf 7047258185) (lf 7047258185)) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 1597573) (lf 1597573)) (node (lf 127005875298439) (lf 6863008534118911098904) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953575601) (lf 7084387493895012302902) (lf 12953575601) (lf 12953575601)) (node (lf 16846282987) (lf 1098975075632054286) (lf 16846282987) (lf 16846282987))) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 130303739125925) (lf 1135001672419213340) (lf 130303739125925) (lf 130303739125925)) (node (lf 127556839309448) (lf 9371873843126332932172) (lf 127556839309448) (lf 127556839309448)) (node (lf 8389566565) (lf 1062952877159186468) (lf 8389566565) (lf 8389566565))) (node (node (lf 46730922074131) (lf 927848736225869854) (lf 46730922074131) (lf 46730922074131)) (node (lf 1387172460461588500) (lf 7822194193255813709854) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 134704470204565) (lf 130856044576848) (lf 134704470204565) (lf 134704470204565)) (node (lf 139105067245805) (lf 1071964475265761348) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10671579283) (lf 954868679756480547) (lf 10671579283) (lf 10671579283)) (node (lf 105016045559987) (lf 7379562412976084877352) (lf 105016045559987) (lf 105016045559987)) (node (lf 1892547) (lf 6272532573176966791180) (lf 1892547) (lf 1892547)) (lf 3440927))) (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (node (lf 101716705222823) (lf 7600923333064909127704) (lf 101716705222823) (lf 101716705222823)) (node (lf 1613893) (lf 9298077847537477845046) (lf 1613893) (lf 1613893)) (node (lf 139104127639757) (lf 1071934784022380558) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5167489035) (lf 954852741401444376) (lf 5167489035) (lf 5167489035)) (node (lf 8707709974640019669132) (lf 954863182198259740) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 1062926485121818636) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135041812513980596) (lf 1098981674312433702) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 99516071190661) (lf 1135014320024813612) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025301) (lf 7600878300367170224158) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728663) (lf 8707502788712033533960) (lf 1728663) (lf 1728663)) (node (lf 17114718399) (lf 1044932977064804402) (lf 17114718399) (lf 17114718399))) (node (node (lf 10551960982613777367054) (lf 1135019269370642508) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 139100906021045) (lf 7527091331768779194412) (lf 139100906021045) (lf 139100906021045)) (node (lf 15906709733) (lf 8781397853597086302220) (lf 15906709733) (lf 15906709733)) (lf 3162411))) (node (node (node (lf 2617319431) (lf 3375473) (lf 2617319431) (lf 2617319431)) (node (lf 6789194545579406164104) (lf 9372080980121890029592) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412634141899923931268) (lf 9371846811632964010042) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523735119) (lf 1098979474081218580) (lf 8523735119) (lf 8523735119))) (node (node (lf 122887) (lf 102258473984028) (lf 122887) (lf 122887)) (node (lf 105564995944616) (lf 918844280247222300) (lf 105564995944616) (lf 105564995944616)) (node (lf 100949364644900102929465414) (lf 1062965521945559082) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1693418338862825560) (lf 1062952877561839658) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10268893331) (lf 954863182198366262) (lf 10268893331) (lf 10268893331)) (node (lf 105015777091763) (lf 9371810767442782191646) (lf 105015777091763) (lf 105015777091763)) (node (lf 679963) (lf 8707610875103090622472) (lf 679963) (lf 679963)) (node (lf 3482023) (lf 1071986466035187820) (lf 3482023) (lf 3482023))) (node (node (lf 417827) (lf 810731499300290584) (lf 417827) (lf 417827)) (node (lf 69823350956087) (lf 9371864818334892130348) (lf 69823350956087) (lf 69823350956087)) (node (lf 16577798375) (lf 1062950676525318156) (lf 16577798375) (lf 16577798375)) (lf 3359031))) (node (node (node (lf 4899151881) (lf 3473785) (lf 4899151881) (lf 4899151881)) (node (lf 837764100167843978) (lf 837761893560287260) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535120437257) (lf 9298077853035035983936) (lf 44535120437257) (lf 44535120437257)) (node (lf 1657385143260479568) (lf 101166882258980) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 5435924489) (lf 116553870237724) (lf 5435924489) (lf 5435924489)) (node (lf 133603213615283) (lf 6641584558137745408030) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436465225) (lf 116011631607876) (lf 5436465225) (lf 5436465225)) (node (lf 16980598971) (lf 130854233178222) (lf 16980598971) (lf 16980598971))) (node (node (lf 1261056275853246472) (lf 1135009369000722467) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 9076653868811560468630) (lf 7084324435803647606824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241755165) (lf 101164197216264) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 1099009163579523182) (lf 3277077) (lf 3277077))) (node (node (lf 99517413499013) (lf 6346436649659320827928) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200551866551) (lf 7379562419573154644020) (lf 140200551866551) (lf 140200551866551)) (node (lf 7047028777) (lf 792724803412082702) (lf 7047028777) (lf 7047028777)) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 7822239225953552613400) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953559225) (lf 9297996782744185028662) (lf 12953559225) (lf 12953559225)) (node (lf 15772246187) (lf 1062950676659535886) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 107212584484888) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511141) (lf 864790088797028380) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893214411) (lf 9298113889528636407886) (lf 13893214411) (lf 13893214411)) (node (lf 7852564533) (lf 1071946878650286116) (lf 7852564533) (lf 7852564533))) (node (node (lf 46731190542357) (lf 954870333990141982) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025331) (lf 6862999530218191224862) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098995421161226388) (lf 792710509358055432) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1139548161054703804) (lf 134152230699088) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12550627467) (lf 1135012670153392192) (lf 12550627467) (lf 12550627467)) (node (lf 105015911276715) (lf 9298023796645367906344) (lf 105015911276715) (lf 105015911276715)) (node (lf 1925283) (lf 8707502790911056789516) (lf 1925283) (lf 1925283)) (lf 3178789))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160359) (lf 7600959361861928157208) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681115941660810297348) (lf 9298113876334496874550) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104127590573) (lf 8781713106670514438158) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5167751181) (lf 1144021517937393688) (lf 5167751181) (lf 5167751181)) (node (lf 7449436199) (lf 900822184887795740) (lf 7449436199) (lf 7449436199)) (node (lf 100344827939109294114897932) (lf 116011094360078) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023543) (lf 8781695105466144456742) (lf 2023543) (lf 2023543))) (node (node (lf 810731505810817156) (lf 878307492533633076) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322458773) (lf 7084387480700872769566) (lf 134702322458773) (lf 134702322458773)) (node (lf 135254024700054) (lf 9002677715489687502856) (lf 135254024700054) (lf 135254024700054)) (node (lf 17114833089) (lf 127555966795880) (lf 17114833089) (lf 17114833089))) (node (node (lf 12819095707) (lf 954876383787122766) (lf 12819095707) (lf 12819095707)) (node (lf 864795044787683500) (lf 7084387488397454164012) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 16443613413) (lf 8560054939110678544396) (lf 16443613413) (lf 16443613413)) (lf 3359023))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (node (lf 8560118009301034123400) (lf 819741997224149020) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5302198343) (lf 9371864826031473524794) (lf 5302198343) (lf 5302198343)) (node (lf 140203773485263) (lf 1062952876085444628) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5301723147) (lf 105564055535644) (lf 5301723147) (lf 5301723147)) (node (lf 1466419) (lf 1144024264971190300) (lf 1466419) (lf 1466419)) (node (lf 100949364644899552838074382) (lf 116011631509572) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 206716105719896) (lf 8707908131370195288106) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 10671546515) (lf 1144014369366392867) (lf 10671546515) (lf 10671546515)) (node (lf 105015777091735) (lf 7600977379558972555294) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608356753915930) (lf 8781415865796572561416) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3211529) (lf 1071961177536184382) (lf 3211529) (lf 3211529))) (node (node (lf 1466531) (lf 900803493189877784) (lf 1466531) (lf 1466531)) (node (lf 4228341815) (lf 9372080991117006307372) (lf 4228341815) (lf 4228341815)) (node (lf 16040911047) (lf 1062952875548573708) (lf 16040911047) (lf 16040911047)) (lf 3522871))) (node (node (node (lf 92919001325703) (lf 3219847) (lf 92919001325703) (lf 92919001325703)) (node (lf 1053944578863022218) (lf 927833887449874460) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135164195684672269221896) (lf 9371873836529263165504) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990771) (lf 1044931881579905060) (lf 1990771) (lf 1990771))) (node (node (lf 149538950184968) (lf 139646432731164) (lf 149538950184968) (lf 149538950184968)) (node (lf 133603213598867) (lf 7379454321087469649950) (lf 133603213598867) (lf 133603213598867)) (node (lf 663629) (lf 134153036005459) (lf 663629) (lf 663629)) (node (lf 16846315707) (lf 12617908304) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416393367) (lf 1144016570873266234) (lf 12416393367) (lf 12416393367)) (node (lf 106115288719513) (lf 7822194198753371848744) (lf 106115288719513) (lf 106115288719513)) (node (lf 778271) (lf 103363220471816) (lf 778271) (lf 778271)) (node (lf 3424537) (lf 8781695118660283990078) (lf 3424537) (lf 3424537))) (node (node (lf 8412526040113757855906) (lf 6641602569237720039448) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1144019871287689398) (lf 9298023803242437673012) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 128108541542568) (lf 8781397854696597929998) (lf 128108541542568) (lf 128108541542568)) (lf 3293509))))) (node (node (node (node (node (lf 155653) (lf 3424585) (lf 155653) (lf 155653)) (node (lf 3691323431) (lf 9297933715856727310360) (lf 3691323431) (lf 3691323431)) (node (lf 21475369022) (lf 9371846808334429126708) (lf 21475369022) (lf 21475369022)) (node (lf 1925227) (lf 101166882078734) (lf 1925227) (lf 1925227))) (node (node (lf 110512261111941) (lf 3473789) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926403915789) (lf 819749693805658140) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 7822338331533634011208) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577880243) (lf 103366442385444) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 878296495940796446) (lf 12013707411) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 6641602572536254922782) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990867) (lf 1044951124778221630) (lf 1990867) (lf 1990867)) (node (lf 1711436586065756268) (lf 104465416454206) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 828746454143238280) (lf 900827140743299136) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845495894168) (lf 7084369471799921393704) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1892581) (lf 1044909887320621064) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 1099005860212703312) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 7527109335172172431384) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581233) (lf 7822284278442500816950) (lf 1581233) (lf 1581233)) (node (lf 8389501029) (lf 1062952875682791438) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476787339) (lf 837759151089598488) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577741) (lf 1135006070465789980) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772246155) (lf 116011094310920) (lf 15772246155) (lf 15772246155)) (node (lf 139104664576181) (lf 1044931881714122790) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46732801187861) (lf 1144021518340046878) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573477) (lf 7822230222052832739358) (lf 134702322573477) (lf 134702322573477)) (node (lf 679959) (lf 8781280757807751200776) (lf 679959) (lf 679959)) (node (lf 14093884494345342271550) (lf 103366442500146) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1279072873654468620) (lf 954873085252239432) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 9224227824150619963546) (lf 9298113868637915480104) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258181) (lf 792723703766220812) (lf 7047258181) (lf 7047258181)) (lf 3326245))) (node (node (node (lf 13221601413) (lf 3342691) (lf 13221601413) (lf 13221601413)) (node (lf 101716168319113) (lf 9298077831044803428376) (lf 101716168319113) (lf 101716168319113)) (node (lf 125908377215173) (lf 7822284280641524072506) (lf 125908377215173) (lf 125908377215173)) (node (lf 1067481769849749676) (lf 103365905383444) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 94567463469188) (lf 94568939094044) (lf 94567463469188) (lf 94567463469188)) (node (lf 7449600039) (lf 1144016568389681180) (lf 7449600039) (lf 7449600039)) (node (lf 129756131049668) (lf 116008409497620) (lf 129756131049668) (lf 129756131049668)) (node (lf 8523800631) (lf 1044931881982558250) (lf 8523800631) (lf 8523800631))) (node (node (lf 954862087250813060) (lf 864791194952532022) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857884217955877012) (lf 9297996769550045495326) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973286937) (lf 738665111048454152) (lf 5973286937) (lf 5973286937)) (node (lf 3187075) (lf 1071961177267748926) (lf 3187075) (lf 3187075))) (node (node (lf 1302681) (lf 1135023662652096579) (lf 1302681) (lf 1302681)) (node (lf 1564735) (lf 7527136367765052981292) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 96766419140620) (lf 15369543845) (lf 15369543845)) (lf 3227955))) (node (node (node (lf 13356032135) (lf 3309941) (lf 13356032135) (lf 13356032135)) (node (lf 7181131819) (lf 927828389891653660) (lf 7181131819) (lf 7181131819)) (node (lf 13490512007) (lf 7527172407557188288576) (lf 13490512007) (lf 13490512007)) (node (lf 139654017663182) (lf 1098959680724140052) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 927828394254614662) (lf 112155286593564) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 92487031319406406334308386) (lf 954876376337989660) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 130855776895174) (lf 134154580000884) (lf 130855776895174) (lf 130855776895174)) (node (lf 8389615723) (lf 1062947380406353970) (lf 8389615723) (lf 8389615723))) (node (node (lf 6715326495144419672198) (lf 900822190994817082) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322675) (lf 9298086841542593069086) (lf 135802505322675) (lf 135802505322675)) (node (lf 1663131) (lf 96766150705160) (lf 1663131) (lf 1663131)) (node (lf 3375377) (lf 129754989428816) (lf 3375377) (lf 3375377))) (node (node (lf 88255274414891845003001860) (lf 1143997876691763224) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216705567) (lf 9371765743541136310324) (lf 69823216705567) (lf 69823216705567)) (node (lf 1908841) (lf 1071933684510752780) (lf 1908841) (lf 1908841)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1138821) (lf 1138821)) (node (lf 100616656707719) (lf 7822230218754297856024) (lf 100616656707719) (lf 100616656707719)) (node (lf 21475369022) (lf 7822347327737772490804) (lf 21475369022) (lf 21475369022)) (node (lf 16846266603) (lf 1044931880103510030) (lf 16846266603) (lf 16846266603))) (node (node (lf 900812293645844612) (lf 3383707) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130304007577771) (lf 918828887084204060) (lf 130304007577771) (lf 130304007577771)) (node (lf 110514207752328) (lf 9298113886230101524552) (lf 110514207752328) (lf 110514207752328)) (node (lf 8389566579) (lf 855787294299766820) (lf 8389566579) (lf 8389566579))) (node (node (lf 7748434236364146507923) (lf 878307491057238046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412501) (lf 7379472335485979164702) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632900) (lf 1062965523690389572) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980599029) (lf 1098982774495150142) (lf 16980599029) (lf 16980599029))) (node (node (lf 3959660571) (lf 918841539252813888) (lf 3959660571) (lf 3959660571)) (node (lf 11585104751532957909034) (lf 7822257249148155150376) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876131) (lf 8781695088973470040072) (lf 1876131) (lf 1876131)) (lf 3522845))) (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335525) (lf 9371783742546483036184) (lf 101716168335525) (lf 101716168335525)) (node (lf 1614019) (lf 9298059833138968330294) (lf 1614019) (lf 1614019)) (node (lf 68726792429613) (lf 9002866869972572291086) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7453250302387237781643) (lf 900827138058944536) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 900819985864507420) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 116010289037324) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104664330421) (lf 1044936279760633894) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99516071190675) (lf 864785697394393132) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859493557) (lf 7084369466302363254814) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038938879508502) (lf 7010402333927667777544) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816703) (lf 103366039044146) (lf 17114816703) (lf 17114816703))) (node (node (lf 10551960965571011592206) (lf 954875282128011340) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115557187757) (lf 9371756731943835041836) (lf 106115557187757) (lf 106115557187757)) (node (lf 7852564549) (lf 792724803277864972) (lf 7852564549) (lf 7852564549)) (lf 3424553))) (node (node (node (lf 7231862348606289805445) (lf 3244397) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128105521225897) (lf 9371873814539030609944) (lf 128105521225897) (lf 128105521225897)) (node (lf 125907840311429) (lf 7600959380553625829434) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 103366442254356) (lf 1957999) (lf 1957999))) (node (node (lf 112161729912964) (lf 100059182293020) (lf 112161729912964) (lf 112161729912964)) (node (lf 1360147564766511118) (lf 954868679756480540) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 129756131000460) (lf 116010826154026) (lf 129756131000460) (lf 129756131000460)) (node (lf 17114783927) (lf 1062950678538584106) (lf 17114783927) (lf 17114783927))) (node (node (lf 1677910023) (lf 927848737836482614) (lf 1677910023) (lf 1677910023)) (node (lf 11437512784544503578646) (lf 7600923336363444011038) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761883) (lf 6567788562548890320904) (lf 761883) (lf 761883)) (node (lf 3318163) (lf 130854232637520) (lf 3318163) (lf 3318163))) (node (node (lf 303139) (lf 711652306021744664) (lf 303139) (lf 303139)) (node (lf 69823350956091) (lf 9371810775139363586092) (lf 69823350956091) (lf 69823350956091)) (node (lf 6912794663) (lf 801717704855011340) (lf 6912794663) (lf 6912794663)) (lf 3391797))) (node (node (node (lf 40134925950983) (lf 3408249) (lf 40134925950983) (lf 40134925950983)) (node (lf 129205167038635) (lf 774711497837576220) (lf 129205167038635) (lf 129205167038635)) (node (lf 8486430125394151096454) (lf 9371846814931498893376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976913) (lf 828753601907441700) (lf 7449976913) (lf 7449976913))) (node (node (lf 1006739465) (lf 113260637044764) (lf 1006739465) (lf 1006739465)) (node (lf 100617462112403) (lf 1144030862041055260) (lf 100617462112403) (lf 100617462112403)) (node (lf 5436465229) (lf 14161477712) (lf 5436465229) (lf 5436465229)) (node (lf 17114833147) (lf 12349472848) (lf 17114833147) (lf 17114833147))) (node (node (lf 1261056275853262868) (lf 954865386523361338) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9076653869361651925142) (lf 6641602578033813061672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369941) (lf 1098975075229401096) (lf 8389369941) (lf 8389369941)) (node (lf 3490065) (lf 1071984267280367720) (lf 3490065) (lf 3490065))) (node (node (lf 125905692598437) (lf 7822131139562495524888) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341855) (lf 7822257255745224917044) (lf 8523341855) (lf 8523341855)) (node (lf 860233) (lf 792714907807285262) (lf 860233) (lf 860233)) (lf 3473729)))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 1138823) (lf 1138823)) (node (lf 819747502366670982) (lf 7084369463003828371480) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12953575601) (lf 7379535399074901999670) (lf 12953575601) (lf 12953575601)) (node (lf 16040943819) (lf 846774596010393614) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 3506559) (lf 2885787659) (lf 2885787659)) (node (lf 103915460059277) (lf 1144008871808172060) (lf 103915460059277) (lf 103915460059277)) (node (lf 1663051) (lf 9298113888429124780108) (lf 1663051) (lf 1663051)) (node (lf 8389566549) (lf 1098981674178215972) (lf 8389566549) (lf 8389566549))) (node (node (lf 29139004465171) (lf 954849988058570782) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916265447603) (lf 9297933719155262193694) (lf 103916265447603) (lf 103916265447603)) (node (lf 134154714497220) (lf 134154579509328) (lf 134154714497220) (lf 134154714497220)) (node (lf 16980549869) (lf 127555160834128) (lf 16980549869) (lf 16980549869))) (node (node (lf 10671579275) (lf 954868685058244672) (lf 10671579275) (lf 10671579275)) (node (lf 105016045559963) (lf 7527136365566029725736) (lf 105016045559963) (lf 105016045559963)) (node (lf 1892515) (lf 792711609138135052) (lf 1892515) (lf 1892515)) (lf 3473695))) (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (node (lf 97318121824393) (lf 7822284261949826400280) (lf 97318121824393) (lf 97318121824393)) (node (lf 46734412161093) (lf 9371864823832450269238) (lf 46734412161093) (lf 46734412161093)) (node (lf 139104127639725) (lf 1098956382189256718) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1946263557) (lf 954870333587488792) (lf 1946263557) (lf 1946263557)) (node (lf 8707709976289488437388) (lf 1135007169977434140) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344237589254090412032012) (lf 1062965519932293132) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135041812513849524) (lf 855775194034716710) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 117108257235077) (lf 1144008874291871788) (lf 117108257235077) (lf 117108257235077)) (node (lf 103915996881045) (lf 7822239229252087496734) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023623) (lf 8781289765007005958152) (lf 2023623) (lf 2023623)) (node (lf 140204578824383) (lf 104466222612542) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 86441664369572064459407374) (lf 1144026468625399884) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139100906021037) (lf 7600878308063751618604) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443580645) (lf 828755799320117260) (lf 16443580645) (lf 16443580645)) (lf 3244331))) (node (node (node (lf 9597689991) (lf 3408241) (lf 9597689991) (lf 9597689991)) (node (lf 8560118009301034123428) (lf 756691601501437980) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8412670170696942895236) (lf 7600977394952135344186) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1040495) (lf 855787293226024980) (lf 1040495) (lf 1040495))) (node (node (lf 253967) (lf 102265520603164) (lf 253967) (lf 253967)) (node (lf 12886352044) (lf 927851479636181020) (lf 12886352044) (lf 12886352044)) (node (lf 100948774286038799349235726) (lf 14161477808) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 206716105818216) (lf 1098981674580869162) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 10671562903) (lf 954870335600754742) (lf 10671562903) (lf 10671562903)) (node (lf 101717107957927) (lf 7822320294045380313118) (lf 101717107957927) (lf 101717107957927)) (node (lf 1007691) (lf 8781397851398063046664) (lf 1007691) (lf 1007691)) (node (lf 3514795) (lf 104466221760574) (lf 3514795) (lf 3514795))) (node (node (lf 1351843) (lf 819738698689249304) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 9371873825534146887724) (lf 4362592287) (lf 4362592287)) (node (lf 15638257863) (lf 1071957875780075532) (lf 15638257863) (lf 15638257863)) (lf 3408183))) (node (node (node (lf 4899282953) (lf 3506553) (lf 4899282953) (lf 4899282953)) (node (lf 1053944578930204834) (lf 864783491727163420) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729259970569) (lf 9371864829330008408128) (lf 57729259970569) (lf 57729259970569)) (node (lf 202317522370640) (lf 103365905514532) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 149534520999944) (lf 116561319460892) (lf 149534520999944) (lf 149534520999944)) (node (lf 102816619585683) (lf 6715371534432717832222) (lf 102816619585683) (lf 102816619585683)) (node (lf 663631) (lf 14161510480) (lf 663631) (lf 663631)) (node (lf 17114816755) (lf 134152768061556) (lf 17114816755) (lf 17114816755))) (node (node (lf 10268893333) (lf 1135009371618508858) (lf 10268893333) (lf 10268893333)) (node (lf 106115288719541) (lf 7379472340983537303592) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369885) (lf 1044936277747367944) (lf 8389369885) (lf 8389369885)) (node (lf 3293461) (lf 1044939574134571070) (lf 3293461) (lf 3293461))) (node (node (lf 125906229502117) (lf 6862945483724127797272) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551866527) (lf 7527136372163099492404) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108608430249) (lf 747675608838094862) (lf 128108608430249) (lf 128108608430249)) (lf 3178821)))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 9297978751853001097240) (lf 1384489) (lf 1384489)) (node (lf 1581245) (lf 9371783759039157452854) (lf 1581245) (lf 1581245)) (node (lf 9224444023324234301610) (lf 1071957875914293262) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403029131) (lf 878288798956634136) (lf 10403029131) (lf 10403029131)) (node (lf 97318390243469) (lf 900818886352863260) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772262603) (lf 9371900865823608832078) (lf 15772262603) (lf 15772262603)) (node (lf 7852433461) (lf 792727004045983782) (lf 7852433461) (lf 7852433461))) (node (node (lf 46730922074117) (lf 1134993975837745182) (lf 46730922074117) (lf 46730922074117)) (node (lf 103915996995749) (lf 7084360459103108497438) (lf 103915996995749) (lf 103915996995749)) (node (lf 729159) (lf 7010393326728413020168) (lf 729159) (lf 729159)) (node (lf 2089087) (lf 1062977067220303976) (lf 2089087) (lf 2089087))) (node (node (lf 837756402512576650) (lf 1135014321366990912) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276699) (lf 9371810772940340330536) (lf 105015911276699) (lf 105015911276699)) (node (lf 1990851) (lf 8781289767206029213708) (lf 1990851) (lf 1990851)) (lf 3195173))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 7822320290746845429784) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681115943859833552900) (lf 9371900852629469298742) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307497500845) (lf 846766899831537684) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 42334217805837) (lf 89620801110044) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228210703) (lf 918836583665713180) (lf 4228210703) (lf 4228210703)) (node (lf 130305886871749) (lf 950363984509779982) (lf 130305886871749) (lf 130305886871749)) (node (lf 974963) (lf 8781713119864653971494) (lf 974963) (lf 974963))) (node (node (lf 954846693886673028) (lf 1135006070465789987) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 6936804533563976614036) (lf 7379535385880762466334) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973385289) (lf 6125057697579801018376) (lf 5973385289) (lf 5973385289)) (node (lf 2089153) (lf 129754990051436) (lf 2089153) (lf 2089153))) (node (node (lf 10671546511) (lf 1135020368882270286) (lf 10671546511) (lf 10671546511)) (node (lf 1135012671898730676) (lf 7822257251347178405932) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15906676933) (lf 8781415867995595816972) (lf 15906676933) (lf 15906676933)) (lf 3440943))) (node (node (node (lf 10134610055) (lf 3506545) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034107016) (lf 837756396002066460) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 6912860231) (lf 7822347331036307374138) (lf 6912860231) (lf 6912860231)) (node (lf 140203773452495) (lf 1071960075340202004) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5301854223) (lf 105557613084700) (lf 5301854223) (lf 5301854223)) (node (lf 32439284441139) (lf 927853678659469340) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717255) (lf 14161412176) (lf 131405532717255) (lf 131405532717255)) (node (lf 206715971502168) (lf 8781695107665167712298) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 12282159251) (lf 1144021519950659638) (lf 12282159251) (lf 12282159251)) (node (lf 135802505339063) (lf 7822338308443889827870) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728715) (lf 101166882029576) (lf 1728715) (lf 1728715)) (node (lf 3227913) (lf 1098982775300456510) (lf 3227913) (lf 3227913))) (node (node (lf 1351717) (lf 918817891967795224) (lf 1351717) (lf 1351717)) (node (lf 34638576148511) (lf 6863008549512073887796) (lf 34638576148511) (lf 34638576148511)) (node (lf 16040911015) (lf 855760900383555596) (lf 16040911015) (lf 16040911015)) (lf 3359035))) (node (node (node (lf 110511187370119) (lf 3375485) (lf 110511187370119) (lf 110511187370119)) (node (lf 1417261) (lf 954855485616750620) (lf 1417261) (lf 1417261)) (node (lf 99135754527523827993837576) (lf 9298113881832055013440) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7852679219) (lf 1071953479344177188) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 139648916504604) (lf 1204243) (lf 1204243)) (node (lf 6863008549520194945170) (lf 7527028273677414498334) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 663625) (lf 134154580099188) (lf 663625) (lf 663625)) (node (lf 16846250171) (lf 127555966730344) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268876937) (lf 1144021520219095098) (lf 10268876937) (lf 10268876937)) (node (lf 101717107875993) (lf 9297933724652820332584) (lf 101717107875993) (lf 101717107875993)) (node (lf 843877) (lf 1044938476770623496) (lf 843877) (lf 843877)) (node (lf 3473689) (lf 8781713133058793504830) (lf 3473689) (lf 3473689))) (node (node (lf 8412490009117514285188) (lf 6715389545532692463640) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9371810785588751548574) (lf 9371810779537410097204) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1049465172316979368) (lf 765690007347609614) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342661))))) (node (node (node (node (node (lf 155659) (lf 3457353) (lf 155659) (lf 155659)) (node (lf 3691307015) (lf 9371720692151699734552) (lf 3691307015) (lf 3691307015)) (node (lf 21475369022) (lf 7822338320538517733428) (lf 21475369022) (lf 21475369022)) (node (lf 7315742763) (lf 103365905334286) (lf 7315742763) (lf 7315742763))) (node (node (lf 110512261243017) (lf 3506557) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390292645) (lf 837764092583575580) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147913) (lf 9298077857433082495048) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846315699) (lf 101166076264484) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403111059) (lf 819744752982736926) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 6715389548831227346974) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 1062965523287736382) (lf 1728659) (lf 1728659)) (node (lf 1711436586065756252) (lf 1044939578966605886) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1269787) (lf 918839882200645667) (lf 1269787) (lf 1269787)) (node (lf 864792845361676440) (lf 7822239234749645635624) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1925349) (lf 1062924286098538504) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 1099008059235991632) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3473749) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333122667058085896) (lf 7600896311467144855576) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 565315) (lf 9298023804341949300790) (lf 565315) (lf 565315)) (node (lf 8389501005) (lf 1071960074937548814) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624270987) (lf 878304192119652376) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 1144013269854748700) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634004080183119200394) (lf 950363984107126792) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 134706483601589) (lf 1062946280223637542) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 83418980732527781374738436) (lf 774711505823563816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702322573461) (lf 9297969747952281223198) (lf 134702322573461) (lf 134702322573461)) (node (lf 974919) (lf 6124958618387998687240) (lf 974919) (lf 974919)) (node (lf 115457101795695841518534718) (lf 855785096216035378) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10478164980977407000588) (lf 1135017070347386952) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224218816401005428890) (lf 9371900844932887904296) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7047258149) (lf 828752500785184780) (lf 7047258149) (lf 7047258149)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3424615) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160357) (lf 9371864807339775852568) (lf 128105521160357) (lf 128105521160357)) (node (lf 117111478853765) (lf 9298023806540972556346) (lf 117111478853765) (lf 117111478853765)) (node (lf 1135037413930401964) (lf 855780696156258324) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 112159649513604) (lf 98959536447516) (lf 112159649513604) (lf 112159649513604)) (node (lf 7449403407) (lf 900825483422728220) (lf 7449403407) (lf 7449403407)) (node (lf 112713499443340) (lf 116011094540324) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114783987) (lf 1062946280492073002) (lf 17114783987) (lf 17114783987))) (node (node (lf 1237015) (lf 878307492667850806) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 9371783745845017919518) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 729113) (lf 8707601867903835865096) (lf 729113) (lf 729113)) (node (lf 3252619) (lf 107764488208452) (lf 3252619) (lf 3252619))) (node (node (lf 1581215) (lf 1135023667417153620) (lf 1581215) (lf 1581215)) (node (lf 35738356244535) (lf 7600923344060025405484) (lf 35738356244535) (lf 35738356244535)) (node (lf 9003074085041038983332) (lf 1044931879969292300) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3277107))) (node (node (node (lf 7305658333200028598407) (lf 3342709) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7181000715) (lf 954849988058529820) (lf 7181000715) (lf 7181000715)) (node (lf 15503843527) (lf 7600959383852160712768) (lf 15503843527) (lf 15503843527)) (node (lf 139654017630414) (lf 9003074038853966594068) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 113259295359110) (lf 112161125400604) (lf 113259295359110) (lf 113259295359110)) (node (lf 92487031301390908245950482) (lf 1135020364117164060) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 113813011087502) (lf 116011094655026) (lf 113813011087502) (lf 113813011087502)) (node (lf 8389615675) (lf 12617973936) (lf 8389615675) (lf 8389615675))) (node (node (lf 1253401) (lf 900827140340645946) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 9371873817837565493278) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056347) (lf 1044931879700856840) (lf 2056347) (lf 2056347)) (node (lf 3408145) (lf 130854501072976) (lf 3408145) (lf 3408145))) (node (node (lf 88255274414894044026257412) (lf 6346391613663047041048) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309023) (lf 7084387492795500675124) (lf 4228309023) (lf 4228309023)) (node (lf 860263) (lf 8707908114877520871436) (lf 860263) (lf 860263)) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 9297969744653746339864) (lf 127005875314855) (lf 127005875314855)) (node (lf 2621505) (lf 9298113875234985246772) (lf 2621505) (lf 2621505)) (node (lf 15906726091) (lf 1062946278613024782) (lf 15906726091) (lf 15906726091))) (node (node (lf 900812294652502150) (lf 3408255) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 103915460059301) (lf 927836086473162780) (lf 103915460059301) (lf 103915460059301)) (node (lf 1044945627757707400) (lf 9371900862525073948744) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7852679253) (lf 103365099520036) (lf 7852679253) (lf 7852679253))) (node (node (lf 1220629) (lf 900806791725080606) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 7527046288075924013086) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 127557509644368) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980599021) (lf 107763951337540) (lf 16980599021) (lf 16980599021))) (node (node (lf 2080595987) (lf 927847087293972544) (lf 2080595987) (lf 2080595987)) (node (lf 11585104751532957909018) (lf 9297996775047603634216) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925351) (lf 8781713103371979554824) (lf 1925351) (lf 1925351)) (lf 3359007))) (node (node (node (lf 1409392645) (lf 3424599) (lf 1409392645) (lf 1409392645)) (node (lf 92919941079177) (lf 7379562404179991855128) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 9371846809433940754486) (lf 1630403) (lf 1630403)) (node (lf 68726792233005) (lf 1044913185855504398) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1155085) (lf 918841536568459288) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 918834384642424860) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162573) (lf 116011094343692) (lf 59928820162573) (lf 59928820162573)) (node (lf 134705544077493) (lf 855787294433984550) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117108257235091) (lf 878307491996762156) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973625493) (lf 7379517371482252951582) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728711) (lf 639585919246123016) (lf 1728711) (lf 1728711)) (node (lf 17114783983) (lf 1071960077353467954) (lf 17114783983) (lf 17114783983))) (node (node (lf 10551960982613777399830) (lf 954875276826345539) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139101174472891) (lf 7084369473998944649260) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852564517) (lf 747674509326467084) (lf 7852564517) (lf 7852564517)) (lf 3457321))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (node (lf 128104984289417) (lf 9298113859841822457880) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412670172896167502018) (lf 7822320309438543102010) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 909419) (lf 101165002522644) (lf 909419) (lf 909419))) (node (node (lf 1171471) (lf 100066497314844) (lf 1171471) (lf 1171471)) (node (lf 1360147564766478350) (lf 1135012667535654940) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 1695823) (lf 116009885892650) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 855787294702420010) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 954863182198259747) (lf 3691192343) (lf 3691192343)) (node (lf 11437512780695877238806) (lf 7822284265248361283614) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 680011) (lf 828753600028393480) (lf 680011) (lf 680011)) (node (lf 3326211) (lf 134152767570000) (lf 3326211) (lf 3326211))) (node (node (lf 319523) (lf 756688302966538264) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 7822320301741961707564) (lf 4362592311) (lf 4362592311)) (node (lf 108203214782563847118569510) (lf 103366442188812) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3424565))) (node (node (node (lf 1677795333) (lf 3424633) (lf 1677795333) (lf 1677795333)) (node (lf 129204227498123) (lf 810740295393411100) (lf 129204227498123) (lf 129204227498123)) (node (lf 1646665) (lf 7600977398250670227520) (lf 1646665) (lf 1646665)) (node (lf 7449944145) (lf 828755800930730020) (lf 7449944145) (lf 7449944145))) (node (node (lf 5435940877) (lf 113262784528412) (lf 5435940877) (lf 5435940877)) (node (lf 133602945179827) (lf 1144052852273938460) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436465229) (lf 134154580066420) (lf 5436465229) (lf 5436465229)) (node (lf 16980599027) (lf 127555698294888) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330573011789929414664) (lf 954865381221621818) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076626847213796245654) (lf 6715389554328785485864) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820701) (lf 8707664918298619166728) (lf 6241820701) (lf 6241820701)) (node (lf 3522833) (lf 1099005865044639848) (lf 3522833) (lf 3522833))) (node (node (lf 99517145063557) (lf 9297870665461944008728) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115691405495) (lf 9297996781644673400884) (lf 106115691405495) (lf 106115691405495)) (node (lf 860201) (lf 792723703900438542) (lf 860201) (lf 860201)) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 1204359) (lf 1204359)) (node (lf 1035927981128999074) (lf 7379517368183718068248) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1581247) (lf 7527109351664846848054) (lf 1581247) (lf 1581247)) (node (lf 16040943787) (lf 103366442205198) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885804043) (lf 3539327) (lf 2885804043) (lf 2885804043)) (node (lf 130304812884139) (lf 819754091852234780) (lf 130304812884139) (lf 130304812884139)) (node (lf 5302231115) (lf 9371900864724097204300) (lf 5302231115) (lf 5302231115)) (node (lf 8389566517) (lf 855774094523088932) (lf 8389566517) (lf 8389566517))) (node (node (lf 15944596496389) (lf 954852741804097566) (lf 15944596496389) (lf 15944596496389)) (node (lf 101716973740197) (lf 9371720695450234617886) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112082825364) (lf 6124949611188743929864) (lf 117112082825364) (lf 117112082825364)) (node (lf 16980549821) (lf 129754184122448) (lf 16980549821) (lf 16980549821))) (node (node (lf 12550660251) (lf 954868679756505152) (lf 12550660251) (lf 12550660251)) (node (lf 138001528627387) (lf 7600923341861002149928) (lf 138001528627387) (lf 138001528627387)) (node (lf 1990891) (lf 7010402336126691033100) (lf 1990891) (lf 1990891)) (lf 3490079))) (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289447) (lf 9298023787849274884120) (lf 128104984289447) (lf 128104984289447)) (node (lf 46734412128261) (lf 7822347328837284118582) (lf 46734412128261) (lf 46734412128261)) (node (lf 130307900154029) (lf 8707908115977032499214) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3020136461) (lf 1134996726496591896) (lf 3020136461) (lf 3020136461)) (node (lf 4228210727) (lf 1144014369366392860) (lf 4228210727) (lf 4228210727)) (node (lf 100344827885064449117683724) (lf 1071933684510777356) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1103514964915290292) (lf 1071947978161913894) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136316053) (lf 1144021519279570988) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460773) (lf 9297978755151535980574) (lf 134702859460773) (lf 134702859460773)) (node (lf 1630359) (lf 828743704423596040) (lf 1630359) (lf 1630359)) (node (lf 1148555360443678910) (lf 107764757495876) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10671579287) (lf 954876376337989667) (lf 10671579287) (lf 10671579287)) (node (lf 139101174472885) (lf 9297978762848117375020) (lf 139101174472885) (lf 139101174472885)) (node (lf 15638241477) (lf 846770197829599244) (lf 15638241477) (lf 15638241477)) (lf 3260715))) (node (node (node (lf 10134560903) (lf 3441009) (lf 10134560903) (lf 10134560903)) (node (lf 8560081976655523119240) (lf 774706000279355420) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412670172895966150788) (lf 7822338323837052616762) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 909391) (lf 103364025778196) (lf 909391) (lf 909391))) (node (node (lf 5301854223) (lf 107214866432028) (lf 5301854223) (lf 5301854223)) (node (lf 12886352040) (lf 954873077803057180) (lf 12886352040) (lf 12886352040)) (node (lf 100949364644900102929465358) (lf 14161510576) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 206716105818200) (lf 855777393057972266) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 10268893319) (lf 1135007169977434147) (lf 10268893319) (lf 10268893319)) (node (lf 101717107957911) (lf 9298059819944828796958) (lf 101717107957911) (lf 101717107957911)) (node (lf 614427) (lf 792727002032717832) (lf 614427) (lf 614427)) (node (lf 3547567) (lf 1044939579771912254) (lf 3547567) (lf 3547567))) (node (node (lf 1368227) (lf 837753097467166744) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 9298113870836938735660) (lf 8523358271) (lf 8523358271)) (node (lf 15638257831) (lf 1098979473544347660) (lf 15638257831) (lf 15638257831)) (lf 3424567))) (node (node (node (lf 40134926082057) (lf 3539321) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053936882281627786) (lf 900812289282998300) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 57729796874249) (lf 7822347334334842257472) (lf 57729796874249) (lf 57729796874249)) (node (lf 202317522337872) (lf 855780697230000164) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 149538950201356) (lf 138549404860444) (lf 149538950201356) (lf 149538950201356)) (node (lf 133603213631667) (lf 6862945487022662680606) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436448841) (lf 127557510332520) (lf 5436448841) (lf 5436448841)) (node (lf 17114816747) (lf 104466222547006) (lf 17114816747) (lf 17114816747))) (node (node (lf 101715094462613) (lf 1135014320964337722) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974313) (lf 7527046293573482151976) (lf 101717107974313) (lf 101717107974313)) (node (lf 778319) (lf 1098979473275912200) (lf 778319) (lf 778319)) (node (lf 3375385) (lf 1062953972912488510) (lf 3375385) (lf 3375385))) (node (node (lf 125906229436549) (lf 7084306412609045069848) (lf 125906229436549) (lf 125906229436549)) (node (lf 140200551833759) (lf 7600923348458071916596) (lf 140200551833759) (lf 140200551833759)) (node (lf 128108474212521) (lf 8560036925811680657422) (lf 128108474212521) (lf 128108474212521)) (lf 3227973)))) (node (node (node (node (lf 1335435) (lf 3539279) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 9371765728147973521432) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953526449) (lf 7379562420672666271798) (lf 12953526449) (lf 12953526449)) (node (lf 1941613) (lf 855787292823371790) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 810731499300347928) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577765) (lf 918833285130780700) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 9372081013107238862932) (lf 13758980235) (lf 13758980235)) (node (lf 68727329169461) (lf 101166882275366) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801155093) (lf 1135014319085289502) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996995733) (lf 7379508364282998194206) (lf 103915996995733) (lf 103915996995733)) (node (lf 974937) (lf 630578719991365640) (lf 974937) (lf 974937)) (node (lf 14093884496544902529118) (lf 1071984266475061352) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1279038238836817932) (lf 1144019869408149568) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7010609527555859234970) (lf 9298059825442386935848) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990819) (lf 792714907673067532) (lf 1990819) (lf 1990819)) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3162467) (lf 13221568645) (lf 13221568645)) (node (lf 101716705222821) (lf 9298059816646293913624) (lf 101716705222821) (lf 101716705222821)) (node (lf 117111747322053) (lf 7379562422871689527354) (lf 117111747322053) (lf 117111747322053)) (node (lf 139104127393965) (lf 846767999343181844) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 81000834017453136196747268) (lf 107212987154460) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7449600043) (lf 927843783054671900) (lf 7449600043) (lf 7449600043)) (node (lf 112713566560397) (lf 116010289102868) (lf 112713566560397) (lf 112713566560397)) (node (lf 1040503) (lf 101166882308138) (lf 1040503) (lf 1040503))) (node (node (lf 954862087250813074) (lf 1144013269854748707) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9002857885867424759972) (lf 7527109338470707314718) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 729173) (lf 792723703497785352) (lf 729173) (lf 729173)) (node (lf 2072769) (lf 130854501679214) (lf 2072769) (lf 2072769))) (node (node (lf 12819095695) (lf 1144027568137027662) (lf 12819095695) (lf 12819095695)) (node (lf 1135012671898730668) (lf 9297996777246626889772) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15906676901) (lf 101166882062348) (lf 15906676901) (lf 15906676901)) (lf 3457327))) (node (node (node (lf 11208351879) (lf 3539313) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 864777994168942620) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 9298086856935755857978) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144045712696983758) (lf 1098981673104474132) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 113810124955787) (lf 107215269134364) (lf 113810124955787) (lf 113810124955787)) (node (lf 32439284424723) (lf 954875276826345500) (lf 32439284424723) (lf 32439284424723)) (node (lf 113813078204559) (lf 127557510234216) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056315) (lf 8781713122063677227050) (lf 2056315) (lf 2056315))) (node (node (lf 10671546503) (lf 864793387331960867) (lf 10671546503) (lf 10671546503)) (node (lf 101717107859607) (lf 9298077834343338311710) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056403) (lf 103365905285128) (lf 2056403) (lf 2056403)) (node (lf 3293449) (lf 107764756643908) (lf 3293449) (lf 3293449))) (node (node (lf 88253503491431971867082756) (lf 927825091356753944) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705591) (lf 7084369478396991160372) (lf 69823216705591) (lf 69823216705591)) (node (lf 16577781927) (lf 882782498147827724) (lf 16577781927) (lf 16577781927)) (lf 3391803))) (node (node (node (lf 110512261111943) (lf 3391869) (lf 110512261111943) (lf 110512261111943)) (node (lf 24741897609229) (lf 1134999473395925020) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485877768) (lf 9371900858127027437632) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577896691) (lf 1098975077108449316) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 139646432993308) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273753084066) (lf 7822176178857304195102) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 696403) (lf 134153036005471) (lf 696403) (lf 696403)) (node (lf 9372081034555501134010) (lf 129754989985900) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 12416393365) (lf 900825483422728227) (lf 12416393365) (lf 12416393365)) (node (lf 101716973658265) (lf 9371720700947792756776) (lf 101716973658265) (lf 101716973658265)) (node (lf 942181) (lf 1062952875280138248) (lf 942181) (lf 942181)) (node (lf 3490073) (lf 1062957271447371844) (lf 3490073) (lf 3490073))) (node (node (lf 8412526037914533249156) (lf 6862963498122637312024) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1144019871287689374) (lf 7527172400960118521908) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1049465172316979368) (lf 8560054940210190172174) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3162439))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490121) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912663591) (lf 6862999526919656341528) (lf 6912663591) (lf 6912663591)) (node (lf 21475369022) (lf 9298077846437966217268) (lf 21475369022) (lf 21475369022)) (node (lf 109412288176133265261412394) (lf 882802293517877262) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 756688309476966532) (lf 3539325) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 103915728511147) (lf 864785690750451740) (lf 103915728511147) (lf 103915728511147)) (node (lf 128106595131529) (lf 9371864833728054919240) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224480056519836713138) (lf 1044936279626416164) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 878301993499017246) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 6862963501421172195358) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 1098994320306765886) (lf 1744981) (lf 1744981)) (node (lf 1711436586065690716) (lf 1062953977476120638) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 2080612379) (lf 918839888039215168) (lf 2080612379) (lf 2080612379)) (node (lf 1531963) (lf 7084387486198430908456) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 1071931485487497224) (lf 1990885) (lf 1990885)) (lf 3473693))) (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (node (lf 1333122667058069512) (lf 7822257240352062128152) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 581699) (lf 9371810780636921724982) (lf 581699) (lf 581699)) (node (lf 8389500973) (lf 855761999895183374) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476885643) (lf 864780748853870616) (lf 11476885643) (lf 11476885643)) (node (lf 130303739076749) (lf 837769590141796380) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 116007604191240) (lf 1679437) (lf 1679437)) (node (lf 139104664461525) (lf 1071953479478394918) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 83418980840614172431630340) (lf 864783498371137576) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 9371756724247253647390) (lf 103916265447589) (lf 103916265447589)) (node (lf 581655) (lf 6272532570977943535624) (lf 581655) (lf 581655)) (node (lf 17114816759) (lf 101167015788594) (lf 17114816759) (lf 17114816759))) (node (node (lf 1279072873654419468) (lf 1144024269602144328) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 9224227823600260169882) (lf 7084360466799689891884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 846766899294666764) (lf 7315693637) (lf 7315693637)) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3359083) (lf 13221666949) (lf 13221666949)) (node (lf 128104447385737) (lf 7822347312344609701912) (lf 128104447385737) (lf 128104447385737)) (node (lf 125908377247941) (lf 9371810782835944980538) (lf 125908377247941) (lf 125908377247941)) (node (lf 9298226494919463764140) (lf 96766956011540) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112161729912970) (lf 98966985670684) (lf 112161729912970) (lf 112161729912970)) (node (lf 7449600015) (lf 918839882200645660) (lf 7449600015) (lf 7449600015)) (node (lf 129756131049612) (lf 950363985986175012) (lf 129756131049612) (lf 129756131049612)) (node (lf 16577880247) (lf 1071953479746830378) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910035) (lf 900827140072210486) (lf 1677910035) (lf 1677910035)) (node (lf 1499191) (lf 7379562407478526738462) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 6272640657369000624136) (lf 761931) (lf 761931)) (node (lf 3285391) (lf 127555697705040) (lf 3285391) (lf 3285391))) (node (node (lf 1581209) (lf 1144030866671910996) (lf 1581209) (lf 1581209)) (node (lf 4362592315) (lf 7822284272944942678060) (lf 4362592315) (lf 4362592315)) (node (lf 1892455) (lf 1062946278478807052) (lf 1892455) (lf 1892455)) (lf 3309875))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 1134993975837704220) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893165191) (lf 7822320312737077985344) (lf 13893165191) (lf 13893165191)) (node (lf 1144045712696983758) (lf 792724804888477732) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 113260302033034) (lf 112155286855708) (lf 113260302033034) (lf 113260302033034)) (node (lf 92487031319405306755432466) (lf 1144027563506122780) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 130855776895118) (lf 14161510584) (lf 130855776895118) (lf 130855776895118)) (node (lf 8523833451) (lf 104465954111550) (lf 8523833451) (lf 8523833451))) (node (node (lf 1261021641035644936) (lf 927848738104918074) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 7010591510958326464662) (lf 9298113863140357341214) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 137453047988378) (lf 1062946278210371592) (lf 137453047988378) (lf 137453047988378)) (node (lf 3440913) (lf 134153036005456) (lf 3440913) (lf 3440913))) (node (node (lf 99517413531813) (lf 6641539518842936737816) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341879) (lf 7379535397975390371892) (lf 8523341879) (lf 8523341879)) (node (lf 860261) (lf 8781695091172493295628) (lf 860261) (lf 860261)) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1335429) (lf 1335429)) (node (lf 127004935774343) (lf 9371756720948718764056) (lf 127004935774343) (lf 127004935774343)) (node (lf 106115691389105) (lf 9371900851529957670964) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906726059) (lf 1071953477867782158) (lf 15906726059) (lf 15906726059))) (node (node (lf 900812294652502148) (lf 3441023) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 95119232770189) (lf 954857684640038940) (lf 95119232770189) (lf 95119232770189)) (node (lf 127556839325832) (lf 9298086866831360507980) (lf 127556839325832) (lf 127556839325832)) (node (lf 7852679221) (lf 1044938478649671716) (lf 7852679221) (lf 7852679221))) (node (node (lf 15944596496403) (lf 918841536971112478) (lf 15944596496403) (lf 15944596496403)) (node (lf 1387172460461703188) (lf 7600833264370896437278) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 102762974726248130400632852) (lf 129756532932688) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980598973) (lf 1044942877501489220) (lf 16980598973) (lf 16980598973))) (node (node (lf 3959676955) (lf 927848738507571264) (lf 3959676955) (lf 3959676955)) (node (lf 11585104751532957843482) (lf 9371783751342576058408) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990887) (lf 6124958620587021942796) (lf 1990887) (lf 1990887)) (lf 3408159))) (node (node (node (lf 2483134469) (lf 3473751) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402149) (lf 7527136356769936703512) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663171) (lf 7822338321638029361206) (lf 1663171) (lf 1663171)) (node (lf 110016824868412175078228012) (lf 1062927584633421838) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1946263563) (lf 927848735823216664) (lf 1946263563) (lf 1946263563)) (node (lf 8707709976289488486540) (lf 927841584031383580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551661581) (lf 116007872626700) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135041812513980628) (lf 1062952877293404198) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117110136283283) (lf 1135001675037114412) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025317) (lf 7527091324072197799966) (lf 134702591025317) (lf 134702591025317)) (node (lf 2023635) (lf 8559928836122088685576) (lf 2023635) (lf 2023635)) (node (lf 17114783935) (lf 1098981675117740082) (lf 17114783935) (lf 17114783935))) (node (node (lf 10551960982613777399822) (lf 954875284275494988) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 103916399665325) (lf 7379517379178834346028) (lf 103916399665325) (lf 103916399665325)) (node (lf 6778560549) (lf 8560036924712169029644) (lf 6778560549) (lf 6778560549)) (lf 3522857))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160329) (lf 9371900836136794882072) (lf 128105521160329) (lf 128105521160329)) (node (lf 7822338331541218279556) (lf 9298059835337991585850) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 909415) (lf 1062950677062189076) (lf 909415) (lf 909415))) (node (node (lf 5301723147) (lf 107214597963804) (lf 5301723147) (lf 5301723147)) (node (lf 105564995944616) (lf 1144019866924613660) (lf 105564995944616) (lf 105564995944616)) (node (lf 61028331806795) (lf 1044951123436044330) (lf 61028331806795) (lf 61028331806795)) (node (lf 1144050111280365750) (lf 103365502173226) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 3691241495) (lf 954863187500105782) (lf 3691241495) (lf 3691241495)) (node (lf 11437512784544503480342) (lf 9298023791147809767454) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1007699) (lf 747672310303211528) (lf 1007699) (lf 1007699)) (node (lf 3350935) (lf 1071984267011932264) (lf 3350935) (lf 3350935))) (node (node (lf 352291) (lf 774702701744455704) (lf 352291) (lf 352291)) (node (lf 35738356211743) (lf 9371846803936382615596) (lf 35738356211743) (lf 35738356211743)) (node (lf 16040927463) (lf 101164465651724) (lf 16040927463) (lf 16040927463)) (lf 3506485))) (node (node (node (lf 2751668233) (lf 3449251) (lf 2751668233) (lf 2751668233)) (node (lf 129205167022219) (lf 819747494782369820) (lf 129205167022219) (lf 129205167022219)) (node (lf 57729796874309) (lf 7822338327135587500096) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726417) (lf 846770199440212004) (lf 7315726417) (lf 7315726417))) (node (node (lf 5435940873) (lf 116559171977244) (lf 5435940873) (lf 5435940873)) (node (lf 102816485367955) (lf 6346436652957855711262) (lf 102816485367955) (lf 102816485367955)) (node (lf 5436465225) (lf 116011228954686) (lf 5436465225) (lf 5436465225)) (node (lf 16980599019) (lf 129754721550444) (lf 16980599019) (lf 16980599019))) (node (node (lf 1261056275853262856) (lf 954870335869190202) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 9076653869361651826838) (lf 6862963506918730334248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369933) (lf 103366442156040) (lf 8389369933) (lf 8389369933)) (node (lf 3178773) (lf 1071986466303623276) (lf 3178773) (lf 3178773))) (node (node (lf 125906229469349) (lf 9371657641756916432920) (lf 125906229469349) (lf 125906229469349)) (node (lf 105015911309471) (lf 9371783757939645825076) (lf 105015911309471) (lf 105015911309471)) (node (lf 7047028777) (lf 8781388847497343172622) (lf 7047028777) (lf 7047028777)) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3440975) (lf 1335431) (lf 1335431)) (node (lf 1035920284480454790) (lf 7527091320773662916632) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115557171377) (lf 7822257256844736544822) (lf 106115557171377) (lf 106115557171377)) (node (lf 16846250155) (lf 101164599869454) (lf 16846250155) (lf 16846250155))) (node (node (lf 80396297311661228071944203) (lf 89620398440472) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 130303739125901) (lf 837768490630152220) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214667) (lf 9372081008709192351820) (lf 5302214667) (lf 5302214667)) (node (lf 7852564565) (lf 1044925280483409956) (lf 7852564565) (lf 7852564565))) (node (node (lf 29139004497941) (lf 954849988058832926) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740181) (lf 6715425577628246376478) (lf 101716973740181) (lf 101716973740181)) (node (lf 134154714497172) (lf 6272523563778688778248) (lf 134154714497172) (lf 134154714497172)) (node (lf 16980484285) (lf 130853695766608) (lf 16980484285) (lf 16980484285))) (node (node (lf 12550627475) (lf 954870336271843392) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648939) (lf 7822284270745919422504) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925315) (lf 8559928838321111941132) (lf 1925315) (lf 1925315)) (lf 3522847))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 9371810764144247308312) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926681079912863791333380) (lf 9371873831031705026614) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104127590605) (lf 8781695092272004923406) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5167620109) (lf 1135014318682636312) (lf 5167620109) (lf 5167620109)) (node (lf 2886000655) (lf 864793387331960860) (lf 2886000655) (lf 2886000655)) (node (lf 100344827939109294114947084) (lf 116010289053710) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135041811574325428) (lf 8707908129171172032550) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117110136283269) (lf 864790095440904244) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859460757) (lf 9371765731446508404766) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023575) (lf 666607517010395144) (lf 2023575) (lf 2023575)) (node (lf 2089213) (lf 12617973840) (lf 2089213) (lf 2089213))) (node (node (lf 10671579279) (lf 954876376337989699) (lf 10671579279) (lf 10671579279)) (node (lf 139100905971885) (lf 9371765739143089799212) (lf 139100905971885) (lf 139100905971885)) (node (lf 15638241445) (lf 765688907835981836) (lf 15638241445) (lf 15638241445)) (lf 3326251))) (node (node (node (lf 11208302727) (lf 3457393) (lf 11208302727) (lf 11208302727)) (node (lf 8560118005452542083208) (lf 810734797835190300) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1630279) (lf 9298077849736501100602) (lf 1630279) (lf 1630279)) (node (lf 8523735119) (lf 1044938477575929876) (lf 8523735119) (lf 8523735119))) (node (node (lf 647183) (lf 105557411520540) (lf 647183) (lf 647183)) (node (lf 105564995944616) (lf 1135017065582231580) (lf 105564995944616) (lf 105564995944616)) (node (lf 100949364644900102929432590) (lf 116011228856382) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1693418338862825560) (lf 1071950177185169450) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 12282175639) (lf 1135014320695902262) (lf 12282175639) (lf 12282175639)) (node (lf 135802102669491) (lf 9371846796239801221150) (lf 135802102669491) (lf 135802102669491)) (node (lf 1007643) (lf 765686708812726280) (lf 1007643) (lf 1007643)) (node (lf 3178761) (lf 1062953978281427006) (lf 3178761) (lf 3178761))) (node (node (lf 1400995) (lf 864774695634042904) (lf 1400995) (lf 1400995)) (node (lf 69823350956063) (lf 9371900847131911159852) (lf 69823350956063) (lf 69823350956063)) (node (lf 16577847527) (lf 103363488907276) (lf 16577847527) (lf 16577847527)) (lf 3506487))) (node (node (node (lf 79791760605869319544422404) (lf 3187075) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8633913990596238000266) (lf 918826688060915740) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485877828) (lf 9298086860234290741312) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 202317388120144) (lf 96768029753380) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 149538950201352) (lf 138551552344092) (lf 149538950201352) (lf 149538950201352)) (node (lf 133602945163411) (lf 7084306415907579953182) (lf 133602945163411) (lf 133602945163411)) (node (lf 5436448841) (lf 129756533588076) (lf 5436448841) (lf 5436448841)) (node (lf 17114816699) (lf 107764757430340) (lf 17114816699) (lf 17114816699))) (node (node (lf 10268893321) (lf 1144016568389681187) (lf 10268893321) (lf 10268893321)) (node (lf 101717107974297) (lf 7600833269868454576168) (lf 101717107974297) (lf 101717107974297)) (node (lf 1040479) (lf 882808890184990728) (lf 1040479) (lf 1040479)) (node (lf 3408153) (lf 1071961172301447230) (lf 3408153) (lf 3408153))) (node (node (lf 6641602578041397330052) (lf 9297915701458217795608) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 864796144299327646) (lf 7822284277342989189172) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 128108541542600) (lf 8707610878401625505806) (lf 128108541542600) (lf 128108541542600)) (lf 3260741)))) (node (node (node (node (lf 1597579) (lf 3375445) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 7084387477402337886232) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953526449) (lf 7527136373262611120182) (lf 12953526449) (lf 12953526449)) (node (lf 8389501035) (lf 103363623125006) (lf 8389501035) (lf 8389501035))) (node (node (lf 13624254603) (lf 819738698689306648) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511117) (lf 927840484519739420) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772278987) (lf 950352988990685192) (lf 15772278987) (lf 15772278987)) (node (lf 112434676543674628493180980) (lf 855780697364217894) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 29139004465157) (lf 1144001175226703902) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702859460787) (lf 7527082316872943042590) (lf 134702859460787) (lf 134702859460787)) (node (lf 729111) (lf 8559919828922833928200) (lf 729111) (lf 729111)) (node (lf 14093884496544902398014) (lf 1071986465498316908) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10478164980977407000588) (lf 1144021520621748288) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227824150620029098) (lf 9371846801737359360040) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8929278100447367282850) (lf 846758103201513484) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260709))) (node (node (node (lf 10000375941) (lf 3260771) (lf 10000375941) (lf 10000375941)) (node (lf 97318121808009) (lf 9371846792941266337816) (lf 97318121808009) (lf 97318121808009)) (node (lf 125907840344261) (lf 7527136375461634375738) (lf 125907840344261) (lf 125907840344261)) (node (lf 1135037413930598604) (lf 846770198366470164) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112711552835723) (lf 92361661374492) (lf 112711552835723) (lf 112711552835723)) (node (lf 7449436175) (lf 954865381221548060) (lf 7449436175) (lf 7449436175)) (node (lf 130305886871693) (lf 116010825973780) (lf 130305886871693) (lf 130305886871693)) (node (lf 974951) (lf 103365905563690) (lf 974951) (lf 974951))) (node (node (lf 7822230218758660702340) (lf 1144021519816441908) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759956) (lf 7600896314765679738910) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973385241) (lf 6567779555349635563528) (lf 5973385241) (lf 5973385241)) (node (lf 17047716032) (lf 134153036562548) (lf 17047716032) (lf 17047716032))) (node (node (lf 105014032031887) (lf 1135023662652096547) (lf 105014032031887) (lf 105014032031887)) (node (lf 1135011022429913260) (lf 9371783753541599313964) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16443547845) (lf 103365905317900) (lf 16443547845) (lf 16443547845)) (lf 3162419))) (node (node (node (lf 13355835527) (lf 3178869) (lf 13355835527) (lf 13355835527)) (node (lf 3959791659) (lf 900806791724777500) (lf 3959791659) (lf 3959791659)) (node (lf 13893181639) (lf 9298113878533520130106) (lf 13893181639) (lf 13893181639)) (node (lf 139654017663206) (lf 1044916484390387732) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 113810124955783) (lf 109962102112284) (lf 113810124955783) (lf 113810124955783)) (node (lf 63225878470707) (lf 1135019264605519900) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405532717199) (lf 129756533489772) (lf 131405532717199) (lf 131405532717199)) (node (lf 8523849851) (lf 103366039830578) (lf 8523849851) (lf 8523849851))) (node (node (lf 12282224791) (lf 864793393975787578) (lf 12282224791) (lf 12282224791)) (node (lf 135802102669479) (lf 9371864810638310735902) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728667) (lf 855780695350951944) (lf 1728667) (lf 1728667)) (node (lf 3391755) (lf 1044942878306795588) (lf 3391755) (lf 3391755))) (node (node (lf 88255274414894044227608610) (lf 954846689523630104) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228341791) (lf 7527091336166825705524) (lf 4228341791) (lf 4228341791)) (node (lf 15503777959) (lf 1044912086343876620) (lf 15503777959) (lf 15503777959)) (lf 3440955))) (node (node (node (lf 92919001325701) (lf 3416479) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403964965) (lf 1144006672784883740) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527527676485861384) (lf 9372081002112122585152) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846332147) (lf 846774597486788644) (lf 16846332147) (lf 16846332147))) (node (node (lf 10134659219) (lf 139651063988252) (lf 10134659219) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 9297915704756752678942) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1745107) (lf 104459175329854) (lf 1745107) (lf 1745107)) (node (lf 2072701) (lf 130854501613678) (lf 2072701) (lf 2072701))) (node (node (lf 101715094446217) (lf 900825489529700416) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495992488) (lf 7084360464600666636328) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 942183) (lf 855758701360300040) (lf 942183) (lf 942183)) (node (lf 3522841) (lf 1062977062656868432) (lf 3522841) (lf 3522841))) (node (node (lf 8412526040113556504708) (lf 7084324427007554584600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1144019871287656606) (lf 7822320306140008218676) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 128108541313192) (lf 8707628892800135020558) (lf 128108541313192) (lf 128108541313192)) (lf 3375433))))))
set_option maxRecDepth 524288 in
private def p42255 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfa438f50a587ae4292859d0b30f11431e38f90c59112430e44590c18fca101a85fc6530e4142f63728579029e0b6c1ed838d0fba21fc3c781aca177117c24750b990fe21f285bc5790792063c0d650b59102208c28750b39076221438250b188fe42be410887f1001208e4378822a15b15dc36f908b0e3e21f4855c87f111942a6287816b214f208443f8776a14b15dc36f908b10fa21fc3c7888d035a14a438f50a38a1e208c43787850341428617483c0a13f035407b509d8d121c1284dc83b0f2942661e181aca12f21fc3c1509580ce03da7c9c3cf1f26424e20390918f1a423e44587e4a11b055c365836aa1171b7c38250898342421e3c6888b0f01128e0cc84a30acd078601a81e0a10b10f428a50838a8a05ba840c4a11f7541fe04e86488bbb177c2ee85389a87185432f435f83aa0dfc1af85390bbe350a83ec5950b320424180507b90e641e641d877ca0ef027406150758efe1e62820c329208141ce2df85110d6d41c62d885f8a0df16cc2fc45fb8b6a17ea836c1cb05c2000c0f242bb857635c2835c5db0cbd032e0538566818f031c00580caa0d3183c1394d378b6a34da833c5d10d060d8c39786ce9aaf07646ab50618b7e1ac282fc609056141762ea82352071362605284dd1b0b03846c0c05b0a71355e0818325077d353e20982d49a87018c10b4d379fde17da696c0a304e90aee15d8d78872f086c16a42fb8bfe174c24542bb85760d4c6a783511afe0bec1cb906085770bec6b181d91af20e5c1c882ba90c3159c7c684bd01910aee6ab82bb1afd105e0ec83190d020bfa15dc2bb056a105c696805d1a9d1fe641c87f88f3f16c43d4479d8f4a1e62302c4bf0acd1156230848e882f0ad46a7823104250bee6b181d903ea350c0e5905d20be419c17e82fb0b0e166c33c8681001a040c6c48d370b5a00c418681e50f3a1e7c433884f109621846bc841707720eec14382a10dfe355c6c2869f0c0a141c284862f08aa3602833d05d1ac60d441a98d7f1a9e35e420b83b9050e4182832c03f0271418e25e8566a0c30ad46ab505f9ac6417413d8d79082e0ee282ec3131af1416e302862e88ab129c22a440f881e0b5282cc28904ed415e2318024817b024c05e50558b1e161c2fc4fdd808e14440a045fb9fde17ea432c0471fb91d3e3a78864a0a7182432050518332065c012504f8e66197a826c5950cbd1d063a08006a097065c1d050318b9e40c2824c4010701411e30b8566a08b10ac26084548f7f12ec2b3477f90ee1efa3aac7550efd410e2b084c690c71a7c094874b8e96218a820c17d070940fe2158454a07b018c29c503b8b9e17ea81cc05d042d40de2708538909b1d3c42647a590ee1e9281ac1d30092170c0fe47a98b9e17e23a2c7450f51210e2c0874f108540ce216805f09c2176423550318e62197a817c63f0c17182c3068566a05b182432f502b8b3e0094108859f004a1b34814c16106dd409e00d8269060107d60fa8d628feb1a0435847b18e2a1ac20fac7b103ea35c2114c22903a6409c0fd85830b0a1fd2813c0090016085c2c68274a04b17542fc47c58c1e09d23a3c7470f89408e21580490b861142810c42b0092170c2294773824e1d2e3a58772a03f183c32147c190f21f023fac217002609d23d8c2991af11d0e24e84c68b43118c24743bf8d020c020fac23d03a640746c0902103ea407c0fc41f5808a34dc0208d1d004e002c21281d30b0a16842de85c103ea36146c484af0a1210ec3f987f50e861d143d8884b04ea355c0e7860501260a04133862f070e1bfc1df8d78a04308f40e981f7203f0c9c6bc501d83a601242e181faa037212c80cc8670f39405e30c80a904ed405605186498c2a09d2322c6450b0a1922809c7632023222c3c6500f8b9e3e82806c5cf0bed03a62da85f681cf039c00980e8a0171a0419186b4a0130c641a88380990313ec27c84f319013a3e27a85eb1efd395e747830d1cad401e0548566a00b1a042d986aea00702942b350018146183c13c46678c12199a7ffc6bd0db23ff6205875390da21bc3f4475190e221cc3a88753100a1df423e852702d93fee27f85170a2a1a242188ff98db611fc7fbc8711feb21644024ff38bd62c72300c019001216fc22945ff8c02160c2ff4ff189fe14e27f7c4810a713fb630a86609fd70e64181859504f13fa630b82749fcf3bb43378eee9fcb3f6c32e4fe38df61be42cf4fe19f4607047efc19300493f7621585110b7e11527edc6130c22159a7ecc87f10413f5e0c980aa9fab15b42868fd3833e3f46411886f0f093f3e0e981d504ad3f3629c87270acd206e3a9881a9f97071c52e4fc98e623ef27e3c45f1f763ef4247849f1f8b173c32f4fc386fa04d40c14fc188be3efe24c84e49f7b117c2744fbb88be13927dcc6f10e313ede24c84c29f6b1bdc34283008ccb185413c46638cca16343314fb382de3ec63c6888b0ee93ebe36583fc9f5b15e40c786e9035e3eae38f8fa98f2a20ec4494fa78a721b342cf4fa583160e321cfc6190acd0e761cf856507393e8e0ac819103813e862d985f69f3f18c431b859e9f3b13e47cdc0b701e93e4e2bc81871f253e6631986390b3d3e5e16d834a9f2b151436a4f93879e3e3a7b4c66d0cd63da27c8c37d03053e3e0a781ac9f1b026c04f85669f17040c17f4f89839607827c3c03f0189) (q (ReplayFast.packedGroup 6 0x69a5bcce9b1be20afc7534b7585d244625b9c4430a252dc6354871896df17b436c4b6d82d6043408b8119174e459c5e34b6b8d9644cc87f4aef87aa102a535cd5f1d3e087473a49f18a7e44f2492c3cd176d1ef6033848e8e73080c1a743b590b21ef21d6c925038e071453589f115de05240c383ad16de0ed45bd85730e7242dc5be47398dca1af48ce43b5875a2dbc4928a6b038a2bbc0c38579038e27c40a4854516e60ed439c8b6b16fa045c1f19106875b249453581c515de061c0e389f1029215145b983ad07522dec5bb8b6a924b29ac5b8892515de061c5b6911b16dd2db64928aef030e2dc45b98b6d16ea2dec1e082e9202a2de45be911913e244b60a4911d87a644362bc910ca2330ddc8464b79830e447485289f10d121a4c5bc911789fe44b280ac187078643da5bacb71124a2bbc2bc8b7316ea1cdc38b8b7d0d7a0f5c20387e50fd2222c437888922f621b4391851f0db219a43368f7496eb2db41f8911916f924965b88b73124a2dbc1de916122bd24965b68b7116e624941f7819523222dd45bd83c105d244045be86cb0dee43fc80a83a6a2031af436f83d5218d437636a836986d221f25bac19503862dcc37883b1070a2dd25b9d11716fa1cec5b950b7a1ba1e34445878110f644025b9ca6b16e62dbc5b8918d13e2465c5779091879205242039091216d465e5b88b7316de0f1c88b8b7d16da0fd48cb518d96e22dcc5b7818b03862bbc88dc3c921ef15e406990f70811437e85c87e696e729ac4928b6d222e2df436583f10dee1cd48998aef0e6e2dec0c38b7313e215140a490df16ef15cc08b911b21d605aa5b9d11716fa2db4365815705ae3be466a84f309f614e45bb845f16e544ce37b83f1032a44cc8c851178d7a445c0e381c514d627c45778149030e46345b791a18dd246761f18faaa31b445c53581c515de061c0e389f102921af45b6919d16f61b7c8cf8b6b05d246347d5c5771f55467e08b869522ed467639e9116a2ef15148bb511796e2445c5b791618aee1ba48b05117a22e29aa8cdc5450ae613f408c86930a1e46668ab86d4a18f15dc863511996da0f0c1f78aef030e1af43cac57701a606bc3ca883b1126446288bcb71222e2dc41ea919785a23bd288bcb6d07de2bbc0c39116a32b222c444918aa2d313f408c9168a32704dc0978024a323057c8c7c195038146361e1839d16da24941f58aef02be06541d081c101463fa28c5c3e10e3d46262f5847ca30f062c88d51858a6a14cc1b55183816e067a8c0c8891026194406a871d0aa613528bfc4990acd45f6350859ea2f71e3444481ad0aae1c7a8bcc56b22b145de0b5907b0da945d6091856d0d36428a1b4c87f10d50d9e1b3853706d145ce3c4883b1109456636f86bd09fa14f43499158a2e315b408c8149215145be372916d8d2a1c1288fd11f0da13eae7d581aca2d713f48b4c6930a1d459e27f86ab0a2d459639b83fca23b05242bc86bd07ae1b7c38f911d10de223a8b1c5730a8a1a4c86d51618d7a0f2c863515f8e6e2df28aec3c7080d456e1d8915b05d200ec19d515b87620ba419f833b0d5207ea866c3f1219945662878821104e21fc41d886b111a2214368871d0cd21c028abcfd910d5455634d86d4a15b1af485647d386960e343e9915390fe1f728a8c4fd0866142a8a7c88b0fa1453643586d49e4b0b6c792514ba19e21a2415c88b105614aa8a4c6c50d92167a5bac2d71dd6334c27984f90ace2ddc24c8b74a1f30f3c84990f8a28f155c864513b8d121b523f7c7f10fdd4426448881990b220625b6cb6d14d644240e28aef030e44ea8a2c1190d2642a28a1c07102dd44265b68b7114d644247c98aeea2132db45b88a6b0d82070c4f88383029a44245bd911d10de45063f4840ca23b151443687790daa05ac3448693223a13fc5bc5109838627c42a28b710d821cdc5be82d70aee0f442058fff1dd61f94336888b221144fe1e68406a27b04640b5513b8e7a2dec887873b16f9443e2bc83e9221d44e61f28f8ea26f1a5436a51358d823e5a880c18b0e722dec372870522020682899d015074544c61e28406a20304343448693220144be16d8fa4a25b04d428b512b8a8217ac36c51298aee0fac85f512785d20cfa892c2e906d9448e2818566a2433e34012511f8a4a11f288ec10d0232145c5bc511b822e0682887c6df221e3e3a88cc6530e45445e1eb85770ca610243f2888b0f1a22240d685290e45445632986748f2f1fc43cb511390de1f52888c86f0ef1443e7d490c8a21b424c0d6510b90fe21f438350cb87a24314865508fa11e2222884c8890e45441e87381aca20b1bd4379859ea207140c3798686a20343f45bc50ff8dee0fcc39a50fd89fe145a87dc43d0a2543e60a790b6a1ef1fb484d81aea1eb16c432050f3815a068a878c4ff0a2543be0c581a0a1db0684875d0970eed43a60c38149211206b2873cfb102d543960ae808f88c614e2046c08d0012023a871c57901a606c2870c64b0ce9437e5b582e907420e740cc8648a1bb063c2bc83df0359436e08c90a389fa428a86cc2e90739435e3728704a1ab0b6c79450d385d20e82852c573214942a629f84fd21511f663f887d8a1a313f429f8149023a05ac3ba8777111621fc3c68821035a152c28750cf91162222866c2e906d5432e2bb86c307a21c7a864c5770d86) (ReplayFast.packedGroup 6 0x48062b991caa3ff2dd45d651fd830e2dc28fdc6c10da947e68768166a35b13fc2a285f1235a1b64293887110e6216441d88050efa11ec0b38431021a14528fbc3eb1f5546b62a280750be205bc83d86d891130b3c39f487d8d7a1b7c2bb84fd0a7a1a4c368886910d6222c43f8889104221f438e850b0e021944218861d0c4a2f147db8bc2a27b1af436f85730d2a43743824bbb90d61b42480c579029206b23bcc56d023243ba167c737235a0b3c1d68bbb1202458450285ed0a8a10343f4886f10da1de436c86db0a521a2489e816b17ae47d608690fc92032efc4fe85ed12012eee8d68bbb03160eb48b085ed03862c548f9c3c9221a147c8eb4bbba35a0b3c1d68bbf0bda15dc16b8bbb07723b9420687e5038606044458b071df235743c6818707ae03bc0d74bbba3862eec29e8fff07ae070c58351f18dde1bb42cf51ef8aca1c628f6c2031d39200e4378802a3d7446c0b7478b8fe21e2a8f4d1b302dd479e36c886923cb222c2bb88890e3d1f0e43387c2a3c71e148f0d11102cd477e37483e1217f15dc85f50ab8dd215dc1ee86c30e3d1f7636191df218642ac3ee51df8dd20f7489751dd8a0a14e27efc1911fbd46b61678bb9075a46b44ff85450bda46948cac5770dd21af436c919510d146b61678bb903160eb40e18b090af217b439b8bcb0dd20f8c35e871f1112222c4348fab0a3e1b628c5c6c10db1430e37485772315143627e850c8a2f02dc0d142cfa1860b3c28b8187075a1cdc8d68a050a8a17b41e991d6a3b7144c85b84430c85476608b9133a26610328d6c3d7221a147c8d651d58d3642a28c0c1192151430e1678517030e15e41d68737218617b416b918123b2147c28e853d17ae13fc88683cf176e10343f287e9111621bc3c6886d03561b4c06a868917a6144c22f844323a947661d685ed030e475c1e78bb723b2222c3c68157230215e420687e910de21b436c86b90a5206ac06680d517a6117c272855b0a7147663f2840ca3af15e420587e50fd2222c437878d10da06b48d9c5290db146061d685ed0bfe46045e7517ba12e1f9a861c2cf0a2e15e41eb91b30a3e1474861917aa36746cc1d651d190a219d28d9c3d723591f563c8886f0faa1ce28c0c07322b73bb40c08d6496db03dc401886f0ecd145e16783ad0a2e27fc2f6854516da1df441d88730e6e1b6435e8bca9ff7116423e478390261d8a28bd1a5059e145c2a08bc10a7a2f1c28e851f030e0b5c3c190b71786031c587c0b709f2370a3c1c3ad05ae13fc2f685790d121a9c369886911161e347c781ab175a03548ea845f1789145e8d283ad059e17b449581870de21af48e88bad02ae145c5d383b106ee0ba43c186890d561b445e3886b09fa15b443f88210a1e04348ad81828f071c6419e833f008a46ca28bc6bd075a0b3c2f6818723021b64435887f0f0620845878bc71ff613fc28b810d216e2f0c8c1c5712305474e33b886d10de21528c0c3ad059e061c8e88bad0d7a17b42bc86890dae21a4435888b10fe20845878bc709fe1a9c8e982d723aa117c5e284f3230147560ab85390d9a17e47768181091d474e5e085ff05ae46ba7fdc3ad178217fc16b84fb00e63bb40be8ffa961f15b458751d18d7a17b47c791cf8f1a222c43486d8a14715b485151cd8e26132a8e5c1232145472609181a0a38f3f045e251c5861606823a4c00710721d225bac3f116e9470e35591168c93075c32451c1829205aa8dfc6a70b3d42662bc9098a37b052408b816aa37706648dcc49d0acd426635c852921320daa8dbc06f02dd46d608681a09f1f15e41f48f8ea36716f40fd513989fa04342874b6d82922db25bdc6b90d8214e40ab8bac96e315e489c4b0f89fa048c34d850e9207425c3b2437f9fea1dea167c2cf16120eb439b8b150bda0dfc4f289018a8a0f547ff437f859e0eb42f68b090e6e2c5435e890312021bc416b837f02ae46cc5bd8b0307620ddc6698eed1dd613cc27c8b0f161a117c29c86c70d9a3e7c5b885f896f710343f387e910fe21bc3c1886d0da61a2434d8b1109fe42dc28b8b0d021a15c45bd51b3875a17b458591b18bfe46be27d8f1286ff0eb42f68b090d7a2c141e8840b1ffe1fa42a0853d10de2c2c588886d0da61a2488b90b706fe2c3427c8eeaa3571b6432891a996fa21c2413c83b104d1db63f8876c924b44443b348139116204a3e8c5cf0cb90b3e0e1819523521bc43e8892521a60e141678cd31dce159c39b8eeb07aa46aa869c6f10762434a8d6c5ed1ffd46ae27984f917a612645e8492587060b3c773873707aa24928d4c1c30de20fbc1c181bd059e380c6698eeb01da03bc6de8d5b1f1a469e01b80c2a34715dc35e91a28f8b075c3e241718ece03da0b3c1710a3e059a3e8c3ad0fa2469639b8bca8fa317b40e189ff0a8a1af43e883b1174e045c36c887310761df403781708fa31f440e189ff0a8a065437883a1234a21cc41d877d16da05345d682e9174e01bc08b8170a34b1af45b747d1838627fc2a283c307e60fbc5e58bad0d7a0534101834f0fa2222c3ba8b6ca347194c33a8723232f433c428518da29e1f928afc5570a920682899c16b223744443f451078a3e14741a750fb89fa14f4091869b0ada143a85bc4ff21f5405605b84ed01e93a6e27f90849be3010c0614d5f8fde10325bec67510af216442b4b7b816e))) (q (ReplayFast.packedGroup 6 0x4a6600d8138a4ef2eb4365887924ed4a5e3aa8894a52b00dc26252938b1e1aba948c47f215f42bc285524f82b6493a947c81309ad19260518648a51b1e4440b8866a51749ec83d9224a19315e486486c324d6223c06a875f178a115c7df526b87d249ac86452898a4e05ba943c61d0ce54a1637490bea507195c39152818862132a93fc68923e949f67ed84df094949ee0a6816ea4f31164269444f807a113a93bc87f011149d6349911f8bd6447a939c5250da149c61698d62a4df16e4320526d8936159a437c16110dd49ae4499269a13606c2930d261103d473685b843d2399499e3449176a4cb15cc08c8fd322d1498e0a481870355498680881aaa4bf421c0d5525da29e44d292dc4d10ce2206e40d885aa4b311648c4415982b2009292bc6bd0dbe1c7a92ad15f0e09494e3128672a4a32204382524f85d6042a926c5bf08a1492e8ab850aa493192c923c49909c51ade32a84d68d671adc2c386b2a29b14fc349856b0a1e42a47ec85292299491637483db1f55490e2f58f46a4831554269523f82b2042a91ec5db043148ee7ed8660a473043408b90fd0d562e9a91bc749105d48d6480909b112648ce3298722a4171e3c3c88fd90ebe143422b920aa34b0fac8d251b3a22220b42a291b313e148c62f185eb09222f02917c57321ad48b62a2811922d2429c0b45029841640a28e5d1cb0da147de35e86df23ed48763a0876ea3b701242e181fea397149423b50e9892a134286dc5e304b543461748366a0d3154c3835059808e1142820c6530e39409e32983e70e453fae2498fd58c3a131a7e5c49d00493eb60b68a869117117c244487f807200f428a487982c221de02c853890df056c012486d887a42dc26584c50b72126c32048678aea487242cc4ff23b5213e2b691ca909315e487448478ada436a3a8c5430ea1211627e8fd4908315e4868483f83b23faa41ec3e31f5907862d781e0907715cc845483983ae41a241bc1d720b1106620c9040906b007481347f183863f2a0d7c579035d0b960e882e485c7074417142e783a20b9a170c1d105c1099e0e78266886f109421b4439884a10e221dc4250875077e0e581de83cb072c0f244d38aea134a287c4fd0a1d142e27e850a8e3f15dc38f41b38af206ca0d5c579035506c62bc81b08e4315dc390471d8aee1c72392c5770e4913662ba84d889af15d426b44d18aea134226ac57509a9078e0e581e283bb072c0ee47af8fe21eba2acc83b0ab11d3641d874c8ed720ec3b5478990761e22403c83b100d1d6e433875a8f3721e43cd483390f22122407c859101d1da642c87688f5b21643d645cd90de17323afc86f0ebd1eae43787aa905b21bc43647cd90de1f323fec87f0ff9025e43f8096901721fc40547cb90fe1f2a303c88b0c0d1fee445882c8fb7222c3ed47b991161ee23f1c7e30ff51d7641c875c8ee3213c3b8483190ee20c222ec87708b91d0643b87408c0f211c30345cd908a17322c0c83f0b0120c641e8580905f21042c04559906e1562416c8330ab11ff641a85588a5720bc295475f905a14aa3a6c8310a5511763fe845c812f1d7c04b40078e9a001a915c6bd233b1ba40c7919c8413073410447b18b661ec2914c14f035b15e40d6522780360c02391c5770e4548963608f949a5b075c696503983aa40e283fc1d720fd40060eb9000a017170480543bf83b20efa911c5db1fd93fa60eb8fe89f6b07647da466583ae19920ffc1d303fd07f60e981fc889b10ac22644538856114a343c5030d0d042e282810a83f3074c0fc41fb83a607ea0fbc1d303ed08660ea821884e3075c138421783aa085a10ac1d50429084e0ea82128a2b13fc28a451989fe1462252c42f0949113e215844e88a310ac228446b885a11aa13cc1d704f109ce0eb827284ef075c13b427583ae09d2180c1d906010c0e0ec830285ff076417f42fd83b20bf27c5c1d91f1546461f79190a2071b14881505d83aa417280bc1d7202d08a61428228a44300f4043521f88c214e290ec1ab0aaa134a90dc499098d48668a586d4a42f00dc04352158b661abc2c785f8a42705341a74b7389fe1a9c5b951d5823a4752289c5f10a25484622f8538a41f0c34741520da2a61e3a905c431091548261f7815f06d5481e24980ad098d480e30e84ca8efb1a743be52018bc612228f4c57321dd46b6400877702d2149c27d847ca16b1a749005085830e443a410c885102320ec408477d89fa15cc3be4805904e22123bec705024642d20b6c78d13fe15141d682cf179217b40b6877d178e13fc16b806f2406421485b810d0d12059c83d86da8efb1514349916922ae1b6a0b6c3ad0bda0b3c5e4878d13fe2f0403a816d178e144e27f80750a8a46b4294852502de1dec3be885910762014439847b0db610c4344851282db151408c916923d22084294887f0eee05b28f4c5450d2645a436bd1570dad45a62a2857322d122262a280750be247a23c6c889059e0eb42f6878d077a0b5c66a8efb240617fc77c81c309e62f1422f8fbf0932138c394872d0ace14e408291b18142066a3c6c2cf05ae1e345e384ff2362480c84290b7087a05ec902c491091616cc2e985f8a4072f245e18645018e189405b8dc6a3630eb42f691b117811e360e18b09030e0eb42f682cf1792222429e869324022e9c5ba8bad231621a4445878d16e1) (q (ReplayFast.packedGroup 6 0x24b494d878d16f621b45e084fb0bd621f428a813507823d848ffc5b31f422f262c786b090fb24b449589ff02da4a6c543878d10da2f042a085eb09f62dec34481c31612034c5e484310b7e4cd443e83c10d62163c7d08f6090db13fc0428e9b087a21b4099848b0922030c23085f5220a3e325bdcbc913fe43f485b813517822e9c1e084fb0d2a3d9a43ec9ff150e070c58481870f2222040d5922f029e47fc5dc416d978e05b408689ff150e2f240e18b09030e14f434990a282db27fc5438bc903862c240c38bc70a7a42d45d3869309fa05b42b9857916f6019c0428bc109f617ac93a887d25221e444408bcb086648bc5e18bb926462dd43688bad10d2053c992882a96f72f245e3935113fe060c98e81450a622dec5e486930a7a27fc543857303862c240c380d303561e3c3c88fd9105a142c368843124614d464ff8a8702da2f1c0e18b09030e0df45d3853d21694d3e3cb8874a69b19fc358534b88ee4c9622b9324a693026406153478dee1cd29a2c533091d4c6e4ff837b26361b529a1c5d31f414d062308f9ea67f117c271533d8bda1b6a92ac68924a94cee84b90b924a94ce687e85150d1210c48e553378aa612da99ac82d1006472a975c62525d612c2999c563098d4cc6021932f8b7e114a996c4530b76131a995c05d04314ca62f8918aa64f1bc41d88718a64b149c22c81ab178a03347df532393fe1af436091ff17954c8630e8676a63f0bd4343531d8a6a060a98dc6c1175949d6401882d24e91ade06984590d6d4c662e1903ea00b0cec8028344a62f149c269522987b6063c91453158ca24c4e26b84d50a4e15540d5531188ae117c5e2865109ad4c3e218930d8d1243c2985c777261302dc9655307813211040615305815a019c0795303829a27c2980c5610e314bfe21884b2a5fb20644488722a16310cc2b490b10a194bee06a883ca5f3466428752f78086114297ac4691fe14bce2bb814d0d861d34449871ca5e31344884871ca5df200c23e52ed896e4bae2a98700a5d315ac08e869d0a1d4b9e0af86cb07ea0daa972c431021a1452944c5430d1214642188479a51211e2971c03d01114b8605684c8a5bf1b2c1fa8734a5bb034c0d5513ba27643f296dc4b725b3203c3c352d7903e20a4867878b0e3a155c0cf5245831e491296ac05301114b4e36f8fad8d7a3eb2433c0d510cd4b4604492cd802a04e2964c8190f25023e02d808ea56347c42b352778d1244e291cc16b235b14a436a4fad8ca21c7272fc03d006e132a6f8c4c30086114a675c4c3013237c24ffc9ff19d62f0403885eb09f649c45438fad1cbe2f0c06380b72592377a72fd27713fe33ac5e080710a8a17ac9528bad09f649c40e4873717961af472f887f0112016402991911f7e2ee45e286e908b2194423e871d219e1ffa72fc9ff19d62f0403892770a8a17ac9528bad09f649c45438fad178e15b408c91ad1fb243ec286850f174e10c434483752472022400a813b1cbe09347235239807200ec01b83450e2e132a675d27703921cdc5e586bd150e27fc495892d19d62f0c06380b709f232bc958923916e64b345d6815f259e3fc436386cd0b3e47c49688bc50ca2198c6f152d1893e159c0db84e4a59715c484b880b25954b3e65785711796115c22f8461178a125432884d11bc6205432e90971fb606140cf52cd8ae215140a6917702d61a243bb90f1212e202c21892cb833e4b1e2aa84b2a5632f0c27c8a87016e031c5e586bd0aee3eb44ff8bc702324ac46d08bad258e49c4041814306ea373a964c24d1b854b1e5e184f9016e27fc5e381191b423eb403392c70916123c02385f5207d4b1e27c80b71f5a115c22f8bc5092a19446e784d106ea20545d38fd921f533ae93b81c90e6e3eb4495892d258a33ac2798bc50932117c7e081b701ba037c96380830882122a963c0c3004a131c26285050e1a1efa962ce9b216e10f438992c38986132c24e92bb807e030a675ca8713fe2f1c08c92bb19d62e9c87d92c1a14e059a675cfad150e2f1c95d927101062f2c4ff85770d7a4ac45d6815f023215b42a2892b125a0dd49608ceaa503126c2cf4ceb82ce39346758777027614e47ec801b0d8e1b3428680c31f3e4a02960cfad01062a1c4ff8bc702322f2c296845f08c22f143288e4d1e9604ec32e81911fb54aee5e589ff0aee1af49588bad023215147d6806725764afe5d392bda1f61a6c8cc52bb97961af4495892d06ea4adc22f8bc50ca2198c7a552b98936130a95bc56d0916123c218843f0bc617cc28691f110523f643c5886b0da21a2495a859f1f3e126c26380ad034d4ad636382ed0d0d4ace2a9871ca56304642b684fd0a8a05344f887750eee41e44158fd910e6115c286918b240310c490052af8aae1c7a956d011219e451e8a38f8ea38f033406a91c6a5571a6c08e9176a27b151489e52a985d246441d0839d0df634b2953c6df25471af438e529f81a60fac0d88fa90e3d49ae7ec850aa19349ac06690c8a4ef2f244ff8a8725364a7c5e080710a8613ec93885eb25462f1c27f873f24ee4a9693d907b23154a8e2f58543023245a47ec91aca54300e4044529b978613e494d529f950e2f244ff873f253a2f1c27f886d1d3642dc21e803f0186006c24e8f8d0272130c37a86ad0c814a7608c914ca5372a1c5e48bc3018e191405b86251bc1) (ReplayFast.packedGroup 6 0x4d9c0d9513587b644d29cbc55911094e5637a87348ec340643b053938c5a1c1a9c8c2ab20020aca967c695259d4e3e7398ebf04fa36fa9c6c27f1df9058e07f8162a717163c35a53898b8207fa9c3c5eb2345439e0a490e712014e168a586d8a707174c2e88538a70305340b5537f98722d9c1f48c9ca6fb1a6c2b492f8a6f710cc28653798bd6462a9bbc6bd0d8230ea9bac6bd0d8228729b5c545105a444436c852902d54da600582748f8b0a5c3e2535f84d6167a3ecc7d9112945de0a69176a6b71a6c34a8a4ca6834894991d14b21554b3e86e916ea43314f4360921921554afe0c58573034548d69af8488a45b053c95f414380de059a09ec143001a04f28d0c6930da928060a4818723ed08a60b682290e7a28028acc6bd16230fac91a4a0194020714588814917aa1cec9918bd693fb48bc85c878e93f7002c044422982da1cf411449f981a620f2114c16d268227ec2b681c50452280c4f28579030e1cec502853d22b242d408689f9038a279420d8423082a46844fe83e31de946861b982e926b60e7419f833b014e4daa114c16d2682071408c922d0aee08a48bc8b12845315dc08c89fb0ada061c0a491590d7a24bc49892ab234245c45d48bbd0d120dcc17483a907da0d9c1ce833d067e0114114813b002a1414080815b0bba0e847f181ef0b6e0eb404385ed00de3592916c16d245a1cec58a522d82da1cec9168bd8a4c32e9c84d889307d21b0c91949fb8e7a071493089fb13ca061c501910f0e762812932d0b90e09498608c81c524c245345895261829248b45da9369260548b60a4818724ca45a491680eb24c11f8e9678780800f02dc05784370fc6001a9b9c04101854dc60518024a6df01f4012536d908601a4003536b8b821abc2ca8274a6d31dd480892bea6cf4b2426b5365905a48929b1c09d04e94d8602b9216a6bf00f481f535d885e159a9adc3ed06e60ba41d0833f06761be49acc5c10d5d4d5e03980f6a6ab142c9a9c4310989438e1f590e2a6a3035c26b534182da1cf49a0534b8caa13529a0c16d139e071452a8a91264a1cec549532582924c8e36f86bd253d4c6e349928aa62f034c07b53118d3a435a967d01124514b1603885eb25494afe1f290e2a56f17b40378224a53718640548274a4e3063c935c3df035d49263eb91132136451e4479146a1a706548695245808207fa918c6bd0da9482e03e8083004920be2f985f50b3d1fe641787f9086d473e2fa843f0911471e17491a58dee0e82893c06f267a21cc864d07902dd3e3e2aa84b6979703540d54bc7831e0f7c4804bc58c4a2a2a5e1c65121d12f0634a92248f471f8c3d14bb98cb619642cf4bad8b7611425d3c1871f1d2dee0c381ac961311dc7fb86d0950f11ac29c49ff829e4912496c87b0e0124ae06a927890fb1b5c28548458dca1fea31bc7812022204c23fd317035505b64ff816d08fe2a1c31b8bc3018e02dc27c884502fa373a422d0fd0e2a375a31bc47f09fe05b44ff8845026618dc878870b0e26132c7c680c28c6f05b44ff847f258a2f0427d884502f649c40b98133025a17ac2a0873717961af427f81c3161224ac4968431088e21f441e8bb90de218dc5e284990ace06640618025098e119c3188ff109c6175c32f463789f6116431b87ff08ed21f65e085eb09f624ac49680cd01aa03ac5e28fbf08ce119401285f723e23e346ef484582da27fc23f92c5178217ac2a084fb0e6e2f2c35e8a8703862c240c3851521fa10c434486d1266a21c43c88ff5269518de4ff81c31612204c35b447f978e05b44ff8a8703862c240c387370a7a11fc5e180c7016e13e431b810d02f62114218843317824b3c245478d8866377231bc9ff018e2a1c5e180b702da0b3c5e38da102462e9c1be8dce88ff05b439b8bcb0d7a2f1c29e89ff150e15b40e18b09030e11fc34487130c6e04340bd850f103e20a47ec88130f1621ac0cf86d1015a178c2f584c7178212648e3848f178a13cc98846378d1205b439b8bcb0d7a2f1c29e89ff150e15b416781c31612061c3c68ba721f63f6443586d1263617ac31b8bc08f1b05b438986890e6e2f2c35e8bc70a7a27fc543856d09fa0b3c0e18b09030e0df4354863717821e3403f84530986132c24e80c28c6f27fc04291c703064c740a2848b035610c4935878e88ff05b439b8bcb0d7a2f1c29e8a87257e27fc23f817b021a05b439b8bcb0d7a14f454381c31612061c31b8bc10bd646948e7886d81a606ba31bc16d0e6e2f2c35e853d13fe2a1c2b684fd059e070c58481870af224ac49691c7107a2ee437893270c6e2eb40a7920b1f1d18de29e92b7256a4d0223fca870c6e2f0427d85eb08fe2e9c091869b1cc511fe31b8bc102da1cdc5e586bd0a7a13f44ff8a87059e070c584818706fa1e34033886d175a3e3c3c8882d08fe1b42436c9ff150e05b4167837d03862c240c391a510da1ba45dc83b1224d21b67d5871f0a4e4bbc447447f82da14f439b8bcb09fa27fc54381c31612061c0a78f8f21921e3c3c890971006457c284847e8f1b27fc54381c31612061c2bc8183263a05140ab8bad1f1e0fa43c8909b0ebe224c22c872324922f1231bc16d0e6e2f2c35e853d13fe2a1c16781c3161224ac49691c7107a2ee495f808506fa0ec4993931d067e18c431b848f05e217cc2cf416d8e7e05b44ff8a871256)))) (q (q (ReplayFast.packedGroup 6 0x13f42b487fca9bf23bc4798024a357233c46680249a9317ac6a450af8d7a46aa369c5410ade10cc34990af08ed16063a385808a3b1b4c28e86daa16313d42f590b0a9bb1af432894db8e46442495e524ba4961b6a422c18f108953661a2833b0d020c0aa6bc905120e0092a6ac6bd0dd2194497854d38c4a17ac27a849508b2496aa68c56f086646629bec545023a4df2a67c3cb078a2ad2a66c8050a15532e36d8ff708ed4dee2b4937aa9930f141e58b369fcf3f9c77553cd8d7a4f329d0c56f2741145e2b88516a36f15148db528b8a8a4a2a99ec54526794a962a292a4a16314ec85854c787a643daa2cc3d128b153162d987a8a04f1b0c813542587e250928e3c3f1238d530e2a2918aa4f7151493d445d884e1172852c18721490e2e2df838aa6c308cc9b05431894250c29d4c54527514ba60518270a1a70fbc86941e18a7e4ba20e5c1cb03c145e62bb9178a9831ba41e590bea97f0bc488151458ae64512a5ec53d0ef952ee32893dd0e414f1684981ae89d313a42738467278952e642b8676a9230ba40f781ed2921136e26d8660a96f159c93ec0a524f9433636590cca96b0164241846aa90f521c1a2477da16a155c3be54b3832a39e2a58c07101ed52be2c885890bf152b685c8700a957223485c908aa9530354719549f885e165c2168591293d529e215842f09855296215859b0b12145487881350d61528e4028702a9431bf42b3448d810a1232a4fc65f09c5527611f81faa93717ac455448d885610b4246549987c61c7c0d6c5290359525e280842d29271b2ca494e798de2159a69ecd3d1aca39e410e8ea2a92b0904a3c549382ae14e2764c15f06dd26ce4d989a70866271a41bc27f05063b947648dcd013a20daa48c367041608348288fe30741523e1d7948d83ce0cf2929c4f924a5522e05a80b716190e2e288845287130e2c2ab8388908f14fc42347098b9e18442cf47038e06152438453238a8a4c8c8c55489868a16e4a43c33b0d021aba822c0430b764112a42cb970d262e62a41c1d903ae0e923e2c09d0f89520630d859ea8ff015c043508f8816423c391547d801e0322a06c041281951ee2c281faa8f316dca3bc04103f551d633d82e6a8e71d6c3d945fd8b6617f2a38c18f120151be2db824728db00ec0fd546b85d20ffa3d0c75d0f4151a62c68642a8cf02fc0125457a8ae2d42a32c3e318210796170907503c9518e18a83a0a8c30174109545f87d6311a2eac0570baa085a4ffc6c313fd51761ba836aa8b70f5c1e883cb16510846108836ca8b30fa41ee8b38a8af0f6c623545587be0f845a854538466015ca28c5db042d513e0288208a89b0e1ca24544b8c6a167aa24c41507f9511e0518664a88b10541ff54438d7a20f2a20c05301c550fe2ed9038a87b00a47c4543b80c601742724d2d8c1e0a2c6965439805e3e22793c6570e410bfe34082fe9d0b393474283071e4d50de01b93eca86b182431f5433888e130aa18c0dd1fad50be24385b5007a114aa16c50f1fa2460aa15c10101420092a14ca2d216e28baa13c05d22ed50961d791c6a84715042f59334a84336fc73982831df9507e1398279013a0acaa0ec03d0b6a121c228514b8c1e16f414886429d5717ac4704e918d7a452a6b9ce871ae608747554e6788da17da6a4c5ed14e934f669e8223043e352269ece671a7939be00680c49b6b0d1408183029b4f3a447378db504fe369a737c2811cdd3a466ec8e9104fa3b42a0dc00b003604eaa0cc009002a04eaa0bc1b701420382a0ac01f00220322a09c1ef0d520cf2a08c01700324522a07c03b281b16f40fd540b8002099aa04c0b701f139be1418e6ea80f01040fb54059f1a4aeaa01c777212e0672a00c0790049399e1108e66a7ff006c0a053fd9f1a4f0c061532b8a7a45d20fcc5bd03f1069e2ed932a833b06742a581a6a7f7174436753f98e364dd29fbc489049e122a9fac10d1d354fce3858566a7e3037c06e8024a7df010c9f6c09901894fae34490b6a7d3027406253e78d822c5a9f2c045009214529f1c5910b2e19829f0c58b001e167409c86b121f94f662c28660a2ef086436485db0e690d36416911127b1074685b8e9b0d1204348bb41cd839a07441a6454d8f2620643c8857901aa11643af854d09a54f7e2a2816aa58b151496253d98a8a4f6491253dd8aa613429edc82d22554f6693f816aa7ab4f4c3408f8b27a945de3609176a7af16e435853cfa1e24f3c87e53d58d6216fc28a53d3a1fa4f468788103279f011c09c513b821a44ea9e6c6df22971b548a5871ca79747c49a653c98bba08629e3cfa3278e07047f0856308ce13929e3c53502ba13949e2c4a100494f0e01f80430a294de62a29378a783026407253bf8f2248a29dec56109854eee2df859ea77340448fe53b78b7e12329dac5950d694ece8558b68886f1e8c21b523f832248fa85ec18f21794ec636a83690e11001e0598006a75f286c16d8a28a75b00dc06252bd892a135289ac53d25791f5e89a87d724514eae06980f482b305740ac53a98a7a150451d53a78d821af455a50418daa21a48679040a74b195464d51998d26466236bc53d0dae143a8c0c56d029a46029d1c61d0e0d4e8631286e50e0d4e7e2a2807124f54e762a2806724f5466e35e919aa33346642855135829e44d29cdc4a50acd1f5e84d87d6a733) (q (ReplayFast.packedGroup 6 0x209c2499354ac6f10f42484ffd9ffa1472b1ac56b21ad58ce37295130e0958c606a93c4a37341448dc562f8ea644aab16c44721e14d363598561269a111c2dc84c2ac57154c2a3916cac531fa4416851c903719d440d84d6ac4f092c2ff5625830a4472b11c3d32a395886af0961f9abe21d2b0ec11d2299586e3f78828947313cc27d8a38aa3b1a5420387e9105a46b4a8e854b221946b628f91aca727582c8a050618a2a418487e53378c5a02e499b9392a61f575454a44b1901642e4258930f0e0512c62b787070aa612c2b0cd1730345585e42b88828c6f035424a863703455856aac8660aba7147cae95613a06614e2b08c571016e068cb07d17b08195836200873eac1717ac2a0882d0db614948955609830e531aafdc4f52bf5581629e869b2c0944b60c3912ca5b702dc96d8516ac0f10c42485605830e213ab01c3c9080d580633b876d10b951961f49464abff17b42f58b90abef10ccafb55fd8eda20a28f2c3d723c957ee2b484330bd6472aae7c4952b9d57e61be9578abef14f42b4850aaad30554ab455ddabba159a8f2c6bd23ca147caef521f8d9a487aa43c0d307d653f29dbc08506fa079c98e9487068a40149db55f590fe060aaf9c6cb07e24d1a8f9c5ed23e557c60ab86cb06ee3fc42418182a39715048e555eb82ae57aaaf7c6c1276157b60ab80852bd70dec0c153938ade4e4aaf4c6a90d46167aaf3c45f246a12242df95bd0e3121f629e887cab8b408cae28450abcb0f5c069840b29fa1f92af1c85b100e11da8e5c50b104a3f647fa886b239557862f6851cabbf3ff436a55dd8dee54dcaedc3a32bb3186425255d781ce387aaeac14f2125495e1eb9256aba720b48d655d190a6494a84acfbd2176033484a55cf89da134a1aac3550a71573622f848aab97052484955c983ce0e0a82bc42d20ad571e27b80f8ab8b16ec15652ed901642e497655c38ec603daa8ac4f92a291ef622b85e30f7957061ba9028ab7f4f0cab8523588be48d485d55bd8b7616c424455bb8bd62fc2adcc24b070956de8088bc68db720b440186db261e11daadac7e9081556ce411850aab63178c85d49018a8a1af41eb8900ab5f178c12b55ad89f202e431484b6ab57404c07a45218a421ff283dc0cd1f7505be2a280710bd605bc83d851cab532f949158bfaab4f16c42fb55a5829e4432ad1c10d27bd56863498704ab3f101c886910b8fce155c885546b874a51ac1d1559d8d4e18e438c5501a022433ca80416b8d8215143f287e9229e20b4888834b244a0c2c0b5559b8bd613d433a55998b1616743584bc98b062f22acbce831e460c1c72555958b12166c358555b8b06556aac9c5910b361b3ca7754a18b36165c21794a0ab2316242c885f6ab1f4e0c2fb558d8b16164c2fc558b8b16164c0ea81d30bee094a97cc53d25f1562604c9582ab0f055c1b7558585161912ac1c05301c14c660249318ab031af437483e323cd55fe49280f6aafb16142c685f8aaf70cb402281fca55f18a433b5249a4920fa41a549018daa21a480890cf255e2402abcc1e7068936d66da833caaef0264070557582060c02ab9c6cd0d8e3e629c2c6bd217e17b49c2529f82924a7a10ac213042a01842ee5571a1fa493428a556f8172371aab6c869219e409aab5c0a904f155a62318ff0a0831af43748545208112e60e981d7055512d625a85470971559e912934f2451559635e89f8aac701bc2f692a4a97352e444146fb8c1a16ec2b386fb0c7d45ae29e916aaac3040c1b5460d8b76183431f555f8b7a07f2aaec60f0c7d556e2c6863eaab316142ca86b0a7af55249eb555780a6021aaaac5eb1441554e2c285950d5d51de2e0829b28ed554632b93ccaa67094ca99825aaa9f05245e5554d8dca2114496554b85461912aa4c5870b2a18fa422c579108907fe2de81feaa8f09a41d153658b8207f22e5d36511011606808922c85cf0d2c1a782e70b9616028a3c791228d5516360882d222648941a5868905b20cfaaa1c791222246daaa0c6bd2a4154fe22f8ff0aa7b0f8c942553b88be538aa9cc5c10d6154de37b9007074554d63168702aa67015c10c5531a19e430a9dac585276954be0e9833aaa5b178c247552b8bc61242a94c25f071d549e2ab81aeaa4b0da428e5523878e1954202867510ae1faaa90c149233953261e783c91835516ea2d94c91689547e0c794c6aa3b101c88687e70aae42e48b6551ba18a495aa8ac6552a2a206c33951d5a6fa14a48ea55198d7a423e32983d5211d545e27c86552a2a206c92955158caa4af2a89d0df08115446004800b01c1424e06983d3212606c27ffc3d723ca147c7ff51f3831e47ca8c6c40b231a0d2aa87d0df0819540e1eb90c12022433ca81550d8e0e4cde2a49336a3ab15a48ea550b8d9a11947f851e58d7a0f5c205910d0fca155c8f25509905e4dbe22f8489091e00f49b755078d2a54163128702aa070f5ca80d0bf0aae2402a7fd0c5298153f680890cf035e155c85f54fb8a8a1b62a7cc18f07924f12a7bc4f9017218a425c86771022216aa7ac3690e0153ce36086bd184d53c6a7886950d262fdaa78cbf90d3631eaa77c42d0a0214e2925c53d249553b6177810b82a2042aa75c15500c953a60ec81d506d9539e77b8f010a12390aa72c46300c953261e494c8a9c7123c24585b5207d455629e9154a9c3) (ReplayFast.packedGroup 6 0x1a7a3b8c1270ee210eabc0c3251f155dfe00a801b01c94bf627592fca9bb13aca6e577d8202066abbdd55b20e15de63289752aeef1b043ea5775855a1c647dc86ef04f15a2e34a968aaee7427487e477f8f4a1dfca27857f05c95dc635e86c117c55dbe01d976d8b6e07f2bb5c50509fe0502bb4c68105f906ce0c7814f07b606cabb3c2492ecb06040435763814609e2bb0d19321f95d7e87d812310521e2c0ce575d80a60224badc00b01c95d661f981952bbb1bdcaee447d8a3e149c23e5427832a1bdc87f8649074545de8bb942702ba0702a48c1c7045109be1f6949105d20e741b3833b067a083410591930d5a1a94137859ea9230fb4a4857578c2e09dabaacb7503915d4e40990cf22115d462b99097217247a493f90d6ae9f1e0443d91e924fe48baba6c4e309ce5b9e23380e0a43b0cbc9b24a878bba2a1a092d21d02494a1e40990112dcd40567e080cd250d1e0e24a84ed01ae13543c19014ae97040409c574987aa48caa58c4fb29615d1e04290baa5671b2c39a510989ae135429292b28e4b06c40d785270a5215542ab84d922121c92ba2c0d5030e06ac3c987692029213e0c5884ea6b34d6419f574382322122ba0c3d729f94c4e409901126255cfe00b801d01c153262108380a8b75324a2d527d8ac649f2b89c1972e254c7e363931e8c1b12ec306537b8a764deaab5c6192ad54ce62a09338a923074ca48542d8ada50b29fec4ff27f94f8601093e0a24f151489352758a7649d291cc54524711536278854ca63714f498d53358a824cd2948c53b25215cf624d861aa933063c86790110dd252627bacf771eea19a47b9528781ea02b4943573b8bb6350ab96c14f2e595ce60519640aa4f0fac89480d32a4d32ee1e980d319755a0e06a968309a95cde11a82d496db2db423e5265a4ca1f9a0d6d011219e1c8439185570359557e157955f05555cd63078640ae671b7c38357318dee4d7426384c50b76448aa5dc7230a4a52ea934cf271126036c934572f9fb6197ab96c6c31f555cae1f58f26ae53006400f842d01c21392920c813202203540d881af0a4e4902b93d01124d55bfe1be96fe8d9f175c367571b8c965c6a870c5ed21c15c961e7840aae47127405556b5ad6a1a8c2cf86a92d694d76280935cae433a6c627571fa03a170caf68452a6b34d6419d571d8bb21982b8dc5eb0ce15c66012971780f257aab8ac5030d695c4e179810aaa5f0764a97571180f6060ab87c44100495c3624c84e6ae1718f438c57098d3647ea980c4cb098e1444980570782924f7ab82d42318391fde28280248ee31dc43fb57038c4e1c1ab80c6dd0e315bfe042818288ff204c80885570aa611fab7ec4490a294c5606a9314adf70434933531381aa4c4ab7cc691246d5bde038911ea50f1264b7884c70c964a1ab7ac0d329615bce34986d0a4d7063c93556f189324cfab77c4990cb6448ab76c0672bd55bae0d782cb076a1e4a891c59f1fc6448ab74c4952dcf035423f526b81a649aab72c4470995455e34d90fb22ae1472b63d6c711195b8e298815522415b862328538a5fb194497e90e8adbf4e0c2fc56dd808e122ab6dc5ed23155b663608738adaf1944564450f8232143ab6ac0ad03395b4e1ef8c10ada3310c1ed8c22ad9f003c0108138ad9b0d348a35579876e55e2b65c6892461538625494e0ad93425c8c356c7a2a60e3ab62c5bb207d5aae86396ab080d5b0e08196c1808a0502b5fc5a903bd0e2e023838aad7b082c03248418d362102b5dd34f2255479e35e91e6ad730f241eb8ac2ad6f18f490d56b5a56a3e7c38c54ed825653b2b59c13300955ac68da90fcad5f07640ea8370ad5b0df412b56ab8fce5aa684b915ea9930f5ca6456a78bda3ffab52c68921f95a8e0c3811721cd5a86350931ead3f07c4155569d84165392b4dcaa5023a2baab4cc1d903ae0e72b4bc6ab0e3144760c3911cad2b0f4c2045693875e189c0b6569187d606bab47c5ed0d82462c434914f0e715a2eb4595e0ad1b1b2c1f8934706e2488c1d3568b90d642e4a834739829e0f9439c56898b7616e48784b718d2a47ea3eac14f07ca1f545b8568787be439ab42c03f02755a0e40e879703555a0687591c0a3ef05248fb567f9d360cc485b567da2e61c1ab3dc3eb18d54bfe24a92feacf316343205677a29214e29ccc655273159d632a82ca9f6705247d981aa9b03017c6c056738d4a4ad2b38c493098d533621894cca41b48341c756078bc6581c286566f80a600928d0c53d234159b634995faa5d715bc97554d18a825342b35d4b90e0559a629e856b0d2647ec1b490d6a653150499456678a7a1a4c8fd56658bd62762b31c40922f6068ab30c149029e286aa76c19729d94cb699684c4acbf1a242f1851cacbb0f3cad2474f8f921d3c34f565b8ae202ec0d1547b80820274147947b04e956aead581aeacb315acb2bc69321ad595634491ac8ee703f43b956538862178c925559f879e053c2b786252b3d594613483a48ee71dcc3e3564f8e361cfab26c1a30e06480e0569202ac97195440d50cd86ea4332b24c0b50345591e06a94f8ac8b3e3425256438c4e1c0ab20c05d01c158fe9e180c48097111443f93c327ca012ab1ec6250ae602dc27c81a32a1b1e1c3c5880f110e543296cc49509674b64259563b8fce10228b5c56b22d558e62f8851ca6ab))) (q (ReplayFast.packedGroup 6 0x42841d3583d87ae4422290c6df0d7a13ac24a92d30ca214849785397a72e4e82c1dd4d50a43148444651098ca24424c1cc0d50e493e3e31284f91f1d60de29e86932bdd60d6a5b93468e4343143905833aa322a4ac18c653254d60be3cb8895204d5d160c39158a6cf0524ba2455188b2194406a9367179515362a6875f0aa22f2abf0c1872fc2460a9c4c0b71b9d40f69f29388950f40f4543537b823201c49bd95fdabfa5022c16c18701a660b21cfc39f074d5e06340978082d343ac0b452d180724b42c16c0b72b5505d60ba8538b057426c9145829803e008c0cd935caa87061c85a50e3aa86438a7d9c06f031e3ecaba1c56d2e85609e2b88636a1ab0f1486a4b77830e05245bb581b830e439aabfc0712afe450a430cbd907ea2c4a3b8c6570f0506fe0df80a10e975d34073409580862182027c1cf012a013c3a0462d8a12169c07e874b0c5a1dc2c0cc3870605605e00980c2a8eb03f4a3a549d807652728aac03d1759325e05c80b513b5324613d8644990f09ec0634c5988da0222431c509006603f433d830b10c530ce5708c09981258245af4c0998122f44c0d8c97038629145708c91016a5ff2604d81b192e2b8464383c3038629142a283cd078e30cc62c86f1032a434c1d983a11812587c8ec8529235a455434493d31929324608c9816990f2b8420587e7212e070c522982718b21de464a981b192e1fa488898190a52149c41687e510261514aef94fb0d12178c87e810d02ce43bc0ce806700e2151c07580f1190e134c85d8c90b04f070c5228ae13036325c20587e9222260640a68c330fce425c1f790d31812045c0b3819d016a03c45e883b31ea5609603884fb0bd6102cc11c7e91006444423ec47d228505ae0a6816ab0431fa489f509d875e079c174837507420cf436e909cb03f0f1c773581da2e647a2c0dc6ff2c1960664f893df302f3254086811722ce3022c0ac14d0699604eba887e6a2131e5c44a8793103203543289108a2535a447d49128aa4f22343c79526b02316bc21c87a38f46072ac07c06d26d95b5608696d4b01b056429c580b89f64c5c06987630ece4044401847d03616026a438763262d601e22c84f109ad60163748720b007444c883471fa2be1c7ac00c6ed25695ffe08c850c90432084383450f8ada143a928c8230aae4942bfcc1172ff25ff6b07819caff71f9c20657f981e25fde206911b02cd5fd608b91e3a3c60672bf9c13700955fc635086f11f160e82bf7c0af0e821fcc21d57ed806e0224bf5c01301895fa62b68119033d5f9ea0c92a0a4f313c493c5289a51204340b3407f80fe060ab48c0d32d215f961ce83a3032e0bfabf1c6e921860f8444691530e9918de0c380b709da18dabf0d6e90f015f7e9359087257d21b61e9886cafbb20b48d055b5a22256d2bedc76b0fd95f6639b90bb0cc55f5e2db96deafab07640ea8366afa7065437b83f307455f4676b82b71d695f3e35e8722af9b16c431f57cb887a130abe4c3eb22523ea45bd57c78d364be2be2c5ed0ce95f0e34a9238a15f13cc85757c181360312bdfc0b909695ef600b801d01c95ecebdc97b2ac9707640eb83a6aba72c742198b22a59f140c180525d81ae592a3efc6e50d2a0b6c36087df0a9645b4967887b0a3e49723efc6c1071a1f4cae987deaf675ecc59257bb814a0392bdcc6950d362d9abdbc3d3079a0f1c59457b59e0a3c243348f06af671a4c59157b182aa21dab22d6450acd5ebe3978538acf3160cb3c57adaaa649bab8ec5391fb65c72bd5c15702a60fdab71c1512dc55ea635e9154addb02dc8c180f3021a5bb2bd3c4fb0bd63c4abd2c4f31c11431e36f90c69ed73dac7b4cf691ec219a47b14f6b9eca3dac3378f6ea71b39cc9c68ebe900b1a4c917880522d55e8e84391c8af33483c72557919d060c24791520fa41e3cfaaa3c02520a2551a8e4c56d23915cce2799312ae071384073506d837a039a7c4c1790a7107967c487b304ce000400281e49f1340643e1906c8f3b00a4a27879d1f110d761ae82149f1f15cc05b9733110a1e244088f8f034554a640990cf21d2149438e4fa58ae65c0a3a6c18b2a51181e3728fa485cf1b7c1eb9798831b05242a28579079e1b04b92965d2a3a577c3f287ed0aa215542ab818d0d221a2c808914f0e9a0b9c0d8834f0c9a187c15b8606a1971b7c865526da4da167a866d0cd2f215aae36183d12d555e860318216af3f1fbc89f579d8a0614e2bcdd2112de2140c5dc57998d7a431a09fc17301fe04fabcbc73119ad06b61eb81ad21813e462988f90af2b21fcab85793817e03040125791a5661b2ca1f8370af1f5a6437b86cb074640a482847f9884a1fe2bc6c7310cc5520628085030ab61574a40435f84f6190a1aec35d06bd0b4613d82d09e5f055c90f4e938b6e409273fc41f05a91f560c387d49c93392471d8e93061639fa724cf2f1c920c2472e4f2f861a0c1c797578b8026002c04345ad80661dc2172c67d0d060d0a093c0fd024d078e33d82e4806316b4186803103c55e269f7943709155e1e0af92b30aca0702bc2c0db029e06c28a1c54322855e0e82b802500f6122a960c053278140e60af86cb25be0dbc32d903883c3047496081e0add3204c80881872dd14b662b890fd21e2043421892d9033949263619248a0b709fc82d474b81fa142433d81270e96) (q (ReplayFast.packedGroup 6 0x26e645789b90856166c2c4851521e2259c35849bdb03a48ba4dcc153115e00442158515004643c43558139127f458439b81c3127d26ce4dc8c08934b140421689c9292622da4d1c6e90796194439048ab81aa38b2246c153115e10ac0088023091a26f4455851521e204e44b3c331066e13cc79b48ab8e6e56442cd85890d5e3aac4d188ab293622cc45b84ef12cd268e4d985eb134a4a744d149b3936627143bc91b30f0926ce94e89b313453aae75588f711e61a4ca9296349f6710ac00880230a2a43c46eec6ab027126f639b94a5137932d63728575092a4e5a4dec42d0a02524c39b89bd134a251cb3489a2937b17ac4d9c4ef2a45259e3498f82927f259c49183c92c6112360a9873f22c210bc28095910b2e164432e848d0ace06144d385eb0a8222bc27788ff0dfe56442158011085e007c7b087170e2a43c44e39175127e0edc061834d099202d44d98ddc891b1c3c3868f6a836701cc6c14153836626f4246815329de1cdc46e86b9133652944cb89298d2646841b4922e891b32d44de41b3891a24a4457890b01aa3ecc45481b32886267a0d9c501085a524c39b89451336529436081b3132e5f743c84fb38a8a3eca859c693132d422e06d92709e4f04644024df38dd23eb26d9c3f52f0d12364de848d196b22a439b899b11ba1b94215818b0ae6458c4cb851521e2043434490b323d11236280842d292623744a286c1091a1cdc4cd94a50dca265c34985730a7a2eee38290b9177512362f185eb091a260a501c6551c6126f6457899f0ca21ba4951888d0b2e164432e85750022007c46e818b1372262c0628495016e15c465a87fc937310ac008842f003e1cfc26284c30c7a030a4c7cdfb1be60ae47184967831e062c45e494ba12e43ba476c6e91e4d22be476898f137a22bcbad49118a8a44c488d9380915f252c4578db31222259c21591e9253a1e144dc882d222243c44ddc689247124464dd8911131e26f4500c6f726b926ee4a588af0a8a28044dd88ed1b6615cc0c390ed238128064c787371379263e4a588af131e1dd450089112e0e36cc4764a01a11626ecc198967131e1e04434894b115e10ac35e85450daa1a248788a02931f422c4dd8a01131e433cc168911306653044b358338de24d72c16d011129622bc500898f02920f5c5bd88eca11760cc4dc908b110220b4c16508bb06626e42b58693211560ce21590f10d12252c45788ed10761af42a290dcb05b1af48d058018dbe0f5485f57f78fde4572501c9b90ef223b24a5c8ed129626f435e81c31222061c5008a03131d252e0e1894aaedf4684349886b217258d24a5c42d0a02524c4a58a01131e23b47c98910aeb71cdc4dd535d832a4d72500ca012eb54f8e9f195f2940323b40e388af038a1cec4888a0113795d6e39e89baae93091cbb7572782be53ba6d9c42b021a046428a89b89b4b157429c427f9b4a36cc13f8dd0ade7195463c4b778a8a2ddab40d681033954a60de9582aa03090c90e4f9b819a3e6aa7ec53b0bd65bcaa5dc14123cf0024bad513b911e409a5d8d56d2db524be32895288fb30f7436187d921550d364978bb104520d3489d4bd78bd6479a1a6c1c502da070c39b9519140a60840a69111069a27c45eb513b84521cf439b983302d924be4978229297605b4a8c8737176d2ec6114873d2a0224bc1148bb12baa05b25d8c16d17622a0a5d9c4f930592ec60c3840d0fca1f9c84b851717621cdc5db913b307a06b4a7e8bb32a43192c066970ca9771cf411450c187a252ec860550184521cf40b695190e6e2c529eec6c122561d4cb92513b879e0f5c5db492f845224bc39b913b0e7a2a4c0b681c32c122c528dec1172fed44ee39e816d140a2a4c16782d322762f3c8de95cb162a13e42798c0917a63f040de97f91756434c1ba981f177d46f6549873d02da0b3c50282d322762f3c77583751756045c7238ef9027a1c3c38a93fd216e370c05b8c08a277151427d8ba91dd614a41ba91d917553fd624784910882415a5ecc52727bd2f5643c887f010d2ef622c84ef0ca24f749514ba980e217ac27d912b10e221cc7fa907908f92c4e08b856d2f8d2a46351980094075a443cb88952e91218627d8860925f546449782289263151489d91c0925f1cf40b6486187aa4e1a114c931140621845ec86bd125e05b41148bbd2a4207145894229925e05b44308bd9038a2c4c1f58931140608a45d4892f02da0714589886117b21514a808775237a2a42114c92f02da07144988228976b0434b83492f90c254645ec486197aa2ed4497871b30821004b938b1310c242845de83bd308f0f1cc21c2d31de942868c881952be61bdc85057279262280cc20912d15214aae2b184c29f2f0e14a1f836e97ab5c9c5898931140605345ea8ba904522ef4915984317b12f563609727162624c4501814d25562f54c2496cd17b11f663ec8f96ae4f07140b68a91304224c4501814d222227c41a68bd49f2f05347cb54c78d8e0bd41b552e18c3a4b82871d7270f0124c654881c703862c4c0c394c702d908a6c23816d075261245ec8a0316260524498892f04525b345da837304de438c1d656cd82925b32c24d841308f280cae58b1284532c4caf28228b08b5264860583d89e660f2a5dd0cf1026194427994bab08705940d4983f30831cec0b6583f88020722850cb6b0c92) (ReplayFast.packedGroup 6 0x5196051952890c716ac4315443806a604282dc53f2ffd16be2d4905a887716bc21d540d861651d29f1c60921e9143e29f850e9b5710bc6d54c838df2320a604c16118114f36a4f8152a4fb156c93e531f8076540298ac29b29294c46153940ca61b02a4aec46db8a821b6a96dc6592ddd4abe2a096f6a4d30534aa2502bafaa40aa003c425000d49262a290e6a3371bdcb46519981ae545a8a2c53d2331431e024971ea14b13e49575087829e4922755c0d72a293a1e09a95f09cf30664a9b4e6b8a7a5c226d5d72902a532c62b5931099071b1cb504c0980fa5a72500c3d728c910ee01a843a9393421c28b49af93fa48a24d3c571134e15542a9967d0a2d269e2b880b7096e4b6c407855711061c1a4bdc10d2ee5259e0c3964892b700dc9a449578df24c7a21bc2452439072e2d7843703952526210835c808b011419681f684433a1c1108e6a928f3a746ad82211dd9251674e8e71043e3bb248ecc8300e22902479cdab1b920b146c948af9d4a3c7c1628e0c915711b42354369969e1a4c5a641218ada02cc090819e82a70da448e81530c6f06a40e44153915e0da44558153123a06a42cd801f0b120064a5286af01c618dc4cd89970d2603542798e328c6f52944a28f930ae618dc47989af12921a4ca4b90a5181123ce4a28f930b361624a5286af09e63aacac888f3292e1cfa479c953128e1a4c47949458a0210b4c1e89c91f26524c4ab494187d649a2498c1e7200924761b481a9115e165c00f85910032038c39d865d01aa13cc50148f38bd63e0a0a9c8ab02a623dc1b488af0e7623fc36f8fad1122224c40c909b119f13cc98a415391ba22ac1b488f702a623fc35e925711e6223a0a9c36902a622ac45793e3119e1b041e788f30f225e12479c8f7105a44448d088f3294a24c444c48ab8e6e22bc1b4873d128a165c2c8865d123a19440d489412b22269c27785eb06d206a4457801f0032038c455491d8352256c48e8941134d256e35e83d72506224c84d9838928b1cf41b481a9115e165c2c88737133e1974328891d1306250624681c8923b11b427785eb2b223e0237ec0b501e9054e0a9873d06d224740d485970b361bf4c14491d8e76054e0a98369115e25840d481c90a0210b446a983d12f6524c7c9894086d3510c0a98369114a23544a28fb312de04640088023027622bc48e897b0b2e164432e865109e639824a2c36902a622bca21891d12f623544528975128a466c4b7494582a60da44579443123a25ec4528545085643c43449550923b2354452842b0e6e25d494e896f0a2a43c44b38518913721ac91c436986d2007c00c889b01ca464245cc6932799226e45783692886226ca4d48a18a2a0cc4878489b828a065473c89451402226c45b88a111724dd41e890c6913710ac658889b123a256c28a90f10d825bea44dc54508560044011801f0032432c8d5929d11364c344a94cb1996227224a2c1c5032a39e421588a91336251446e86c1228a265c28a96fb21e1526e1b4801f0032564c1f980e5231d510e0e18368a2f3205c4478bbca1bb04348bc49c78d82053441545198856004401181392b2a146248ec9c7139223fc94e88b8921f1a4c381436986d2248c487951912150da61b4873712390da648786ff06d252940e4489b8d7a437441d4369921e242c48c88bd253a226c349853d0022008c00f801906d2248ca4b94d7272f587c8fd43698d261af41b4883a921f4e5ca218919117a15cc45785970b221cec491865d0ca2243c21590f10d1210bc36f92d3111a42e4380861d0985510e45e873d123a1cec491919b038e226a9cbc73d1239243e48788bd0022007c27580c5016e378a73cc42f0a0239e2884c4f3221106be0c381aea5c302e46f04cb1a182255a4dcc73b131526ce215842f098926c60a489a5830e2f2a49fc06f01ed1236215842d0912122c04294ae82a7054c1c380110046007c00c893f038e1234a6f8fb30e761404011801f136112360a9893f091a269439e89c4934b26940a981c7070e1404011801f1f6626c6a5081c503351236457893f091a269639d8152891b1b940c5842b091a14548788521821a1a244de448d8ae615d44e392d30a42223424689ae927f054c457893f134a1b9434989b1113248bc43d90cf1f5a1cec45c49b1934a1a4c372853d02a622bc793873b11fe194474849a58022141c011893f0276054c4d289b1116e046445784f30e7622bc2cb85910cba27243288e6093631cf40a949a58e7a23da49fc1c702a522b605697e8891b15cc215842f212e42e40d192e10e0d054e2468153115e22b44dc436986d24682456d397031615b40088597003e16242798eab0ef224fc45689a5016e32c4b3183c512ad269629e89b112921a4c36083c52bbd22b68b080110b2e007c2c489a5196226cca4b88ac927f458449f873711711de6b078778a72f13cc2cb85891d5623a4a21939711ee18fc34986251f09510e283859b0b121abc9cbd1610e6e23fa4dcc48d02a622bc4dc88f309e63aac47484a7085643c428a85970b3616249cb88f70c7e1ac43128331066e3cea9cbc737134623fa4dcc48d02a622bc0088597003e16244dc84f322c2271c75589af19621cdc4e24eab88560044217842d003e1314244848b0986030ca57824d05523be2658c5730dfe062c25380b70c4a32d4062863f1961))))) (q (q (q (ReplayFast.packedGroup 6 0x18bc1ff8347000200a613d82d2800306f4208862f07fa0e1c01484ff037a104431783ff07fa41b400081c90eb20b4c16a81e509321cfc37883b30c7a45fc7dc84c3282e0e2cb8b41e5837a104431783ff03920b541bd800120da1d64a88957102f63f3c08682d302ae542c27f83fd0afe0f0c066873f0de2320c7cc83b31f721a24353859f093e06fc3ab864b0d72079426e84090fca1f9c86790970e46067405b839689bb43143918ad90a82577a0f2c3c30af607945638acf09ea4e1a0f2c3c303ca1c8c448889310ae426c0d7959b169107961fe838707861d1c3cd4029837a1044317906d000207240f280290e7d0e560f9833c80530ff41ff89570eb215fc13395110786033437f86f1069a0b541d9837b0eba3ee400e80a30142029431c863d053a3e64a358567037e40fc2ed814104ae5e640338029072e2fcc4308bfc805300a41ca8aa509f260221cac187035e1e3c3c990970ed25bb20f2c1bd082218bc1ff83fd039200040f286ff0de21c54389834d05aa0dec3ae80990146028426e900b074907960de906d000210440e487590c5e0ffc1e181e52a224cbc34480cd05a60b543ae809901420e5429d856915d229942b786df0f4115a62b4878d14ce2b5ca938fd90af91e362b486df0f1a15f452f87a1a90e1894496478d8dbe208c44086250e0114ee2538ad915d62bb427c84330c4a34247be85b9205d0e562b8853b0e8e0e545ab8b690812586c2be474797662d4229dc571094e14ec2bd87470afa2ecc5a64747903e20948088857035e2d3c32992528a7714ec3a3951310751d1e3a381af16aa02dc27c878c8e8f1e4c3b48f9c8a773e3c5d98b6683cb06f4a88906d000210440e487590c5e0ffc06681e505a60b543ae8099014a4cb41e1853b07861e6c1ca8b5e8c5f06f4836872f0e8e18ba3cdcc1f187e0fc4639453b8a762d24638877f830e1d6e36f91288a77546cb048b5c872f30cc63941e588220e5c83681bd2a22104400081c90eb21dfc99786890eb6079430e82d51f6e2aec5308add155a2b7c1f8853b0ad613ec57098092a4e019c7ec91392bd5079620881e505a91dfe9a48a8b09324cb20f2c411037a0724000906d03ca03843ae805f07fe2ab4398924683cb06f48368001082207243ac951101320284052932d03ca2b845308add15be549c36f856b29591d761bd82672a22560cb2095eb04ae079c0a0475baa222b445558a7515121264996837b0132562414d964104ad1d66ba38d4e8eaf14e42b3805f282d1d1e2ad8d888e8b12bc68441bf89c606fc1c9462f8e6206fc0f2d06d0e560e4c39881bd03ca138a2e6c5830b0a197a256c4ad1a1516a604c96408aff006400f80e08afb14ec8a844dd88220b4c0de82b12e7213722bdcc63158a2ecc5a344dd88220b5416980010562519412b4395830e4f121c9c52d09ba159a171c55b09c50b8641691111111082603982ba83bf5e4479f400188220b4c0008209072a0ecc1c981de84cf005400d80e083bf104439f81bd20da54040ef8566841310440de906d07fa0824133852d29dd099e0de841120ba0b54126824b000208247d783fd07ee0724bd5836d0a7257ac081805f063a3ed4a0b8566841306f420883fd20da07962ad81df8942038402d805f2f5d01de32f8d4320bd00a627f95d3163a13dc68440058b661ad2000c41105aa0904125824d05a641b40de81c90002060c298805b282e038404c80a3014a0ac42d890311b550006a6b8411037a0b5412082d32a2241b400080990146028405282b10b6240c46d5855d2a0251acbb54001882206f40e4817329ae0b54125905d20da545c09a80010a5e540489283fe800306f4070805f29ae10440e4816520da14e49c186b9060a038402f804d0032005c1c382d50482092c126821b05a609ec82e85e32a220f0c066872f0e7e419c1ff86ff2ae6504c9938a91068e54542fb859f0d12413c271846d29c6180c0c2864b094e077c0009522800700a40ee87a100ed00060f2820900060b8400287b304ce000403b87570eb21e943cd944f03ba39a2002c7450eb6513c03b80291cd1000e001800500ee51cc13342098f8e1d1c3ae87b5281601da0f2c57b0afe35146a881e5041215f43d387c105c515fea4f87a7041234ec2d481e48af735b46a58d3f0b5218bc10487451095077e2bd857f0b9a548c3bf8d6d1a7e18bc80d81de8eff07941718d450f92213431745cdaa461edc2bd82670efe0b343dd882d0b9a146c36847b78afe15ec3d987b720321f0c426943d05c63a023bfc001000a01dc3ab87590efe1e6c419943d1d0318bc7405523add60b2c3dd83b5105a22443918b690a7a1b42a8bc0e100be006400b801505aa0934169951102825dac7f893832a2e1cbc39f8fb92ae60ffaa8bcfa11fba5732a8ac019002e158424f859f0b661c62a80c55b0a5a53bc83654d7882206f40e482d504820b4c83683f707fa5eaca6b852d0ab653be39884e2a9af1b2ca4992112706017cad380e10132028c1584daba9ae18d46d584e32e9a159c3958465003a448c1fe54d78ace40bc37886eb07f940c63049030a94311b45d64faf9f5e0fdaa4fc7c110660b8c2be862ea09f5d342e785671fb6413aa4dc1030275525615082d2a34b06548d254278d2657da21cc473087145161f99426839715ac8a24035806a072aa3ac5452701) (q (ReplayFast.packedGroup 6 0xf6c79448c981ae3812449c6b3077653c472e469d87be2eca1aec6eb03c61cec5fc41e38e560d7437581e30dee2fb41e3840107763bd416a86eb0dee2fb41e386f50e521a72425d5130e0d1a7634e8ca883c7224c0f186f706ba1bac20083bb10962a5c0e1951f14ad212e2b986f710961ca420086dd080e070c3f383f721723d64383866b1ea5224e0f186f706ba1bac20083bb070232a4425c3c7079a2f6a0f1c1e303861ca437b86eb08020eec425838505aa3b92425c55d0d96078c0af85392e4e212c2b983f50dee0d74375840107761bcc2b086dd081a2ff411c87e70d26418484b90b917d64afc9d08707015a3f54602484b83c6057c36583f52d5e1bdc1ae8a9703860f1c1ae88c90dd61bdc20083bb0de61bd43948ca91eb23d4c1c2866d09f63d544178a9a8ee71a4c55041e386ba212c44981e314ae063c87b41e3912615cc425834706ba1b74496909722a642e430396570e0a32840b290ef257e00b607e802d0ee6078a650c5732172595c6509751164532862b990b92cae4244ba88a0a925b212cb1d48938dee0d7454b8861ac122c62425c6f706ba1f861e983c716311a767ac886111263ab21aec6eb0dee10041dd835d0d3a101c3f390b90d2a1c0c3f4882d0e521cac34a851d0cd23d62399c69522da22144409079105a48e234ec84b0e66057c34e8ca10d960f0c37586f708020eec2b285610aba1ca47e697270fc208e636596af0de61bdcaba813d06e20dac2ef8239220a5a247b547e18dee212c399815f078615940e0869d08021bac1dd835d0e521b2cb9385610aba3f34b5786f320c21acc3f08fb52efe1194882892d0d2a3c02496c40105a607acbcc824b081a3dac3f3861d21721a5438147e186e21f841b54733994260fa34ecca106ba1bac37b87330a0e1a744964ccb8bb211aa496c40107760e143598f3e906f15740af892c8e671bcc37b8733199655d4650884b0d960f0c37586f70de61bd409e840107760e141b5815b02724f3c01c8689106d332e2008ca10dd61bdc1dd83851c9524b6365892c8e670434650835d0dd61bdc20083bb0de60e1483086b30e65328642586cb07860d7437586f708020eec3798ca107a61a5483086b31cba3cfc1bd8ccb03860f1c5a04ccb82465884664c1c314a532860ab957502fa0daa41bcd6f1e7e41cc35895390b6616e479a8e831e723cec2398223106e510a425c3c71095327e02e93c897fb4994206484b879a1bdc1e98b290dee1bac20083bb10961bcc37586b10b7216cc3948f6a90971bdc375840107760d740e183810e671a5479f43898ae61b7484b90b912f606821aec72b0dee1bac42586f307121ccc5af835d1686061cb028bfd18be2524514435d8dee1bac42586f308020eec1c4873306ba0bf486a840107022cd4b02894918710d761c4818b10961004399835d06f61bdc37583bb07122d7c64f89ed022e1ca47a984071eb21fa4336936a993f1bdc3758b5f221a1ca47a9851f1eb219b48eb4bfd822e4922399c6f70dd6212c20083bb0e660e225afc3d3078e2d0a399c6eb0dee1584399818707a64f146508b5e8e671bac37b86dd0e650d7642583890dee1bac20083bb0dba0d745fe87339686062c1e38f330e663cf477283c71e66100c00087e5193e38525fec18717f932a63958f3297fb2ff4650c3c90dba3ccc9e284030e661f9479e8c9f8fb60afc1c74bfd8dd61bdc2b083d3278a2d7e79980cd01b61ccc2738c5c86bb0e24b04884b0dee1bac20083bb0dea15745a183c70e521cac1ae8f5910c23ab24a5c94b0fcd25260be9060925b0dac4a48370909724b442583f50aca057c0e086cb07121bdc375840107761bcc37a83c72ec6070c514811716be0dac1b8838504623afc15e87291dfd2d7eaba8e3f1c960ad41a98e3c925b212c1fa856502be070436596af07121bdc375840107761bcc37a81c3125a3ed4aba80231ca6045c0918a4d1fe2145487e977f08ca4eea496c6eb0dee10041dd884b03860fd40af86cb06d60dc41c2889384623bd2444c37b06b9212e39586f70dd610041dd884b03860e041e38f329097070c37586f7183210041dd9049079a3cca3f0c22b1c910e2637b86eb08020eec3798ac110960bf455983c505b63ca43998f2d0fc2299c1e282db1e5206f470982bf08060e243ed87e48fc31bac37b8ac105b60f1436e818f071a60ac3f0484b8dd61bdc20083bb1095218616282b91c3a5d8c766484b8dd61bdc56083c7080a1fac3b486eb0dee2b041e386cb0aca1574394872b1eb21954572884b109b547c533484b82be07040e180cd13c252c49088ad6907714149674833893237c490d48258c4a52e49d0474585b63c8a255c4ab0e8a343a3e1c37703051f06297853128b91ece28184ff0f651eee210873e8f6f140c27f86ae8f6b0e1c80047b38e261aba3d0d40f0f4112b61298945075912ae25584ac8f4f06f40e447a5837a0ff23d0cca1064e328a3cdc46d0bfd1e3621182d48ebb00ec12197648eb30914bb6441d883a332c6648757849239fa3a3c03d2d89107e236808c883b332464f841d1996107c16a824b199e333433780f119a20a8c654441d883a0b4c664441d99921074665462f8c1219822bec047027515ee1d782d28ad31cc439f453b806e140428280992cdd137627f85052d09079677e8dbf05023afa000c1bd0822) (ReplayFast.packedGroup 6 0x2b748808c95259a3154967933b0bc626ac033848f123926ae94c8b5b038a31bc9638c930386290456e9101192a4cec2f68ba1081a1fa488887e7217226b44d492cd18aa0fcc0ca8573135649ec8de8c2f180a4274850533ba5322d6c56e81c31482071463792c71926440464a840d0fd220b44d689a9259a31541f9819513564daca618117185e3014a1290a0a59f0fcc37b81950a6a14cc2969835231d4b3620687e9222220b43f390b9212e15cc3728bfd0d1643bc95f8707022a043c057861f259a1a44a7d85290d7e603c84152cd8bce179491b980f0296420a949c40d0fd61da43f4911100e24a4c8a1816701f211e42f4814702960454bf75299a53231bc96681c714814b360a4929918de4b1c649873b192a1b7cbe48adca58f1cdc64a873d2a3231ba94cd299148244b456e5299aa3232549638c2f25322dd439b8c052c46324a963cf9315b94a6662a83c7068e059420487e50fce1f6c867909721722b740168c930e6e530464a402d8316181c2b9922f23d24afc8e2802ca52701c4c11840ca02713ec06996f51a9b404c931421f843e3532932c6531d2149268ff8ccf1c25489e6f984953075483e9eb96891c253a2632a94d28f47017c296856707265eea21dc7a3087524b69c782ab07590e26020976c85030e2449689d684ff0a04765827f04fa3a22906c6f10749138e216842f09c6054a8ebc24528f146d6177904aa34b027413b518d886254aa8bad36903f50b9637882f10d460b94343516d8a8a5a8a8b1c01b279d454634d8aeaa273003c010813b2a5d449600e947ca1ef13fc2b350d58b3a1b1c01282f70d0d431600a800902813f4e7e990fa9e4b0f6479250bd89ea10cc25a509b83161af4374825f07c25b1c861503da3b640f487850898212066a7e2c6091f8941ce00d800d018541b687181a2a0cf52643c0505f80164ffa827d22704ed41360c7920d245107de01d81f6a09302d4baf5031822e1514b4050198b064a4a2fcc5b70bf1402e33185cd2469400632a87829fab3ab44474e6f803639ba7e6c58f20993ed6a43865310a219ca7d7c6950dbe194c951857329553e3e378970a974f0554b8849c993922e9a2e4c0510b9248da7bed77f2975208627c862510413dc62848555033d3cb62b990ed27bd3b3637b83a6902302dc3c48811258e145a75fc3cd23193ab68889269021a51d2740c57309f202dc31288210a2d39b62f584fb0ce939a6b0f86d884eb04f4a4d833c84e709d494d82730332159a71fd7b71c7e0f641f28b389c7f5b4c595428184fe0a041418e6c9c7b52dc0e0407f86fa01fa70ec5732675384e878905921f911e62a18803222211e26f8c3f3234936ae05180e49b130f541e98b569adb03545a34d518b7a0a74a4e829d20424074120848e9a9f19544ee4cc584fa33126a5c58328d10d661ac85389a8b16dc12085f8904315542ab8821096d34fe0c5963c9a771ab487e4d0ba79e04f2684c561286533f60868ca099f3062c2b99619245d33468889474996300249664ca1831642249354beb83164caa41bd525245d078e39d81e2899f08341b743898246045c519435dad1218fa11cc00b2531078e37586f7077608e41ae8837031615cc0f186f30dea1574393872b194232c449c8937099e41841c4810d2aea1e3c0d0878b0386221c58d922f274248a43448bf317ba58b40ab8bea899f32c4394818b0ae61bac2b086dd29e21acc86b8f7119fa33e443d87fb1ece133c27d8bf5267e2fc2658c72b0ae61bcc37581c30d2a45bca5e88850f1247a408690610d662d341ef8f5a9943328411c835d106e078c37986eb0ae645bca5e88850f12461c8f48a33021a4182650c72b0e4e08e41ae8837031615cc0f186f30dea1bac37b855d141224e449b916317ee41841c4810d2aea1ddc0d094750f162f74443922f27421a245f993cf2c5a056c5f5c59f129317741b847458e8a077a449c4611f1120de1ae82390ae6078c37986eb0dee1b7439d8be50d2a1c1444288810f1241e4413882d21f6310c41b8b390dee1bcc3759061021a070c91c8a1e906f15cc0c391b520c108e639d823906ba078c37b8ab71532275c41b8aa9217a1fc241bc1e306ba1bdc55b8a99106e1cac34a823913ae1bcc375908d06f629ccaf0886b217232c44a48aca906f1cac39381e315320d7434a86f7156e08e44eb86eb07761bcc17e957520c2224c3598acb1962220441681572bc229cc1bd95eb241e08b41b7474582fa392211cc1e304721cec54c42398e7605940f186f30dd61bdc1dd8ab70a8a2fac830810d2aea1d1411c8a5d031e5a1a3a2c745155108e637b86f30dd64184aba83f5047220da5f5c165027a224c496c11d159508e61fa815f0d96078c46e86eb0dee0eec37990611fe21ca411c435d86ba1bac0f1873b15990d7665081c319421bac0f1835d19a21cec37b83bb0de61574393872b125a055c5f59575211a2226444837099a31bac39d8b4e999f16d42d990f099431cec6504ca9822e606cbdc8e50994332a41ae8ca1022e078c37586f7188a2d3c2a28ccd87be606a654cca10e520d740f186f30dd61bdc2ae873b077631144cd818b19521b2c1fa815f0a7215148ba8c7b20c255d411c883699531bac37b8c450de60bf4612874587021d12650c1e30dd61cec51a4beba0c231ec0918892925b311417e8c2505b6))) (q (ReplayFast.packedGroup 6 0x2ea4ab1891d18ce2e5c103922f0d12440c4db8c7509e6195406b82610e6206f471849b7ade2117c8e78bb884c313cc32a80d71e823c0c7bb8e270492092c39481b70f46123a103c6c103161b940a683d90fa60b7c16e857310f62214440914f0fb61e24416834f071e06849128205040e098c13081152df1172663d8c430dca308c360814d0ae626544c88b4d2da251c44249567209a1e4408a810f0d221a2c1318261105a444488994c324f617241a744d7824e593c26b47bd89f645e440189b689af049c26b87bd0e7e049c36583f10dee282c4e08a4d17022d9c0af819523224284a12813d181a045cbfc8cc318171e8c29c4b81ab962932505c1270d960fc437b8637170222c44f590a102be06548c88c6f0f461acc505853926b6344c6718cfb09f213cca4a829f123a486c5234b81824e57cc36583f10dee10343f387e9212e20b48888e81138a24749b4815f032a46449ae8c6f2d5e1e8c850853927d213ec27997f917fe302c5c08b8ba39e4b6a4dac4fb252525be8968b688f7b135c0938c7b18fa1ef44b5cb1112391ef636583f1024e264c9bf8b4d02be06548509425276604f43598bf729e20a0473144d789ae1ef45888c5e8f7b049c26b87bd12d3062cb084913a7422076bfb88868f7b062c63d93a1110a1e2428b44d7824e247440e896912da289c6218c610d9610343f287e90fd6204c41691110ed2215c4e28b8b26d2057c4899293189a405462d865501ae135c33a87bd01ed244e4b7896b09f613cc6268c5b2de23f04908865901ba14142819508903b2474093881d18f6293464e90910d962d9c0af83f5081a1fa44169111122626d44e28ba319ff0dd41e38f40938b17b48db852929f526d65268127027a0eec4da8c0c936f15140389258922731ec4e089c509f613cc6458c992de23f04908865901ba141428183c72a120b5466b481d824e1cfc9bf8127123a244c40e49b5822e3952489c5730dca062c48983f5136a245c2ba84f3081a0f1c3f396631ea633fc78180ad0ffa5254b3849b58ae61b940c5840d078e1f9cb3190b9015a4e8a48bca47136a26dc966491393d6244c48b92cc903b1b2c2b986e5024e062c5198991132a2d340af83f51f4a05b49d993a5278a4fa4908853918ea115c9e4865501ae17942f384d7102a207484b90b90eda47a40d1922f0e0e03dc0878115015e1a2c30f936ca7d3156c66d8cf3292a0a7c26353c988ae117c92e8c74a78b28cc63380710bd64eec16a808d1ac54eee1ba836b06de0aec11d82331e254ece4cb899309f613cc6338c7508be5bc47e0921101ba037c2828503004a2ee406095bd24354e961dd86b329e23d9a9d1d3a324354dfe0d49369824e0722992c49f0c3549a629292eea2b31b1c1b54fd59d022d9a7dad3e905592f86a8681a4824f071c0e2873d024e24745f084f914ca2ba43128fb51fa944be00497ea97c3071439e8be0a21f0fac5d94d4d8ca64e925f0cd4d149a27ac3bf8be09a9b049c48e80b7221e2d9c27c8d4ca21f049c48e873b221e2da432986df24a6214486792a2a21f13e405b8d4d81a635349d54ead87ca2eca654c5930b3219825f0c73b149d2c8e3148dd09623189427c89a68f7715842b183a0858f0b1c339464f8a2e0ea6a988780859344548cb92a6824f1cf416481270c9e2ac4210873b082a108c57583e91dcd049e0e38127027a0b240e283a90e762c8a1d4c1c729921acc0e2873b075229349bf8c0d0a8a32a21d4c1871622443c50c8b7717c1049e164873b038a049c5b48b330f761054211912e824f049c164873b075207140e39159193a29349bf8c390f763ab28acc187024e0ea40e3877f149e30ec2a283e5245a439c3c88421021a49a2164c1c70e760b244ef8aeb0c9e4c9457442c9824e1cec0e281c705922c8c0c39369193a45645265369830e1cec0e3875b16234da452742c98e7607140e382c9193a2934ba28b6686e7061c58842c987da0ea486c825d06e6434410082e9230a1cec0e281c727664eec32992a711220ed416480cd01ae3efc5b053bb838e071439d83a906e60fb486890d905d246143bf93b384ba08045278b6901a6498c3c983b50592192c32a92471935049e39e8127157e317c0e28b410efe1cec63053778cda3bea897c3e71dcd3ab67569146964744bc591536996ee303a89ecc8d26ee44aa093c41b024d240e0ce890301f13f5639d8aea9f4b15cc7d291732c91049e0e381268c0f17ac1edc45924b9049e39d8607227a049c5278c3b084207145b483db24523ab43c84127a27a181c0e28fd50842049a7eac9eb13fe2862093d5411666049c1ee8fd4a67713ec9c3513d8c0e108c1b98ee4a25f29944f58b69227a2d9a303c607027a44bc20a84210e7a4cec5758a4f16ee327299dc3e31e6544be327912f022e3152897c1c513d5193e0e28a648c0f303c5059541038a2c8a093d3b31665034637283d90c0e44bc16f82dd024e1dbc41887410c9e081c06882cca58f02d4b31529996d245845a650cd8316592284ecc091fc13e3e1e383e118f932561d98f8e99270304b4f4c6f85d21bdc8664c558846390a12cc25904aa0c9ca314c2f83ce436a602c5571f492e8616c8df096b70f341a54add8a62463a520c0b5033926b605a8dbc935721a48fd49a9878e00b248ec9a9135a4b1c649929916b607140e18c6f1482) (q (ReplayFast.packedGroup 6 0x1e52016c737012e049c01681c3169900b60938c7b030e00b43ad8c7c805b049c04b8187005a308c8fe8ead0f221e4c48e882d222620643b488572db22e5c0a783e50d82265c4c980d10696319c16c818918ea26dcba3965f220500b60938097005a31ecaf98b750c9653c406981870ae6036463382610356147c29491ad276221a4435861d2e66425c63a81a3015a189490d891c84c31e3c3c88e1d105a0434af095ed172d03662f584fb23521472068c14f0d8217ac27d912b10d221c48088857179606ac33a952118e900b60c38c7b0ae626544c8816518861b941ef926b2fbe32843c78793016602bc84b915321720ed41c7922f005a098c34880d0812f025c06c82df04c203640a680970dfe151436084d7070e125a26bc2610d82151406c814d068e025c37f81272a32135c89883c50e6e1fa41fc882d222239a489e90830bc6019c85d86631a9a326c2798f7689af1b042a2814d092f44fc1e687e50fd205acaef914f105a44441a594fb27be503433d85e70e9d098606c809704c20b7e39b9519149d098606c809704c20b7c24b87372a3230ea24bc1950de21cdc86991910f4654642a28c0f2c3e47648de852900ce01c4a7d952d19190b7e06c82df012d109e206917b2cb50b7e39b951912dd098606c809705be098437f87372a3231844b4840d078e24743f287e90fd660943dc8813105a44443b48857191a27145d2818919365bc47e090150c9603340de97f90596303c12f8375069a0edc79942618e6e098216fc0d9012e049ca8c873718c2424494c425985b22d6a087c1b70acd036609380d9184628cc04b810f18861bc49628c6705be247427c873718fa1dc463a82590762579c2f1956d29850b7e09380d9184628cc04b810f1886558c5cb92c518ce1bc44cb89930e6e07240ca82df18ea5bc424c8fc122fe037406f8505004a4dbc2208fc509850b7e093809701b2308c0878c430e6e31f426684f30ca209641d886631ec90966093813d07022fdc1408e4c821f049c519818b04b215c496284f918ce1cdc63e90ab2646043c44785e318ea44449ce90ba84b324749628c670e6e31f48559323111e22442f1911110321da442b927b00ce42ec0c48c7481b3049c519809701b21cdc63e86bd1752319c12c891d016e13e416f8c7508be07248c890d32f1204f45fb82811b410b7e09384f914661cdc63e84cd0ca24d9c5a690d3027a2fdc14086631cc1096609389971326096463a84991f82117c0e480dd01be434ca59813d17ee14141408025197e11049fb838484b3049c39b8c7d1466133427986510f7a319c0e4815f21a6065409e8bf705023984661921f1fc9081e3ba8777219e425c8af8fac81b3025c0938c4303161cdc63e80d9123a15c427c810f18ea477c7c788912676468c3b48c670bc6402c84a410f8dd215dc91340d9824e28cc63e86e90dfe477c7c7888d22a61d341a6863d23be224442b876910321af42a291951752178c633818918ea3f0485d921b019a4c1204bc20709ae049c04b8a1901b2289c5268a19021e432c527410f949a043c48e8115881a45ec740410f94323e4c4f583f30dee065436088b3116244fc1e687e50fd21fac409882d0ed2215c8958a3b0312291cb78845f22fe4b6c67491cf0705036652686e50ae644c43f287e70fd6204c84b90b90ed2215c95f93a10e0e02b448e861d2436062448b4097840e151426b8127012e30e40a686c101b2317c08781952ac654648ec8ba3193a303437b83f322ee44fc75f87e905b220b48888df1298649ec1d785e300ce0b4c12c410f829a44745b340d98d8205344e189bf0a8a0f14898891102d61f943f48115021e1ee48a7882d22220d3c1a591fb2256530c93d805105be322c2f185e50bce019c34f90bb10be3264418874104c6193406c82ca812f081c2a284d7024e10343f387e9212e42e441691111d0224749b48097084e2dc4a61927b0bc6019c214873f258a1b040a681950dee0fcc9ae964b092e124424784410a6a118c3d18fe0892f2ffc5e68ebf075e2e82214c573180a5922213c40d0fce425c740891d12a225344da8c290e7e10343f49111105a27145c28953129e06543f588570ed21f9440981890b9230d20c4c65509e6035c33984d501ea18749034097892e10343f4911124f601a40339475021e045441694c30bca178c2a291fb0d161a443f2914f0d8205340e692c50fce3afc213896d189a503485d87c70f92316c3a4884301ae062404b44278d82053420687e5229e0f341a787e9222249ec033882d2986178c0e692c50fce425c40987db03161b94966838f257e10a421389a1057203c485d84d1122d125e60b8951129a4b32130cc1722c230ea103c1270e7e049c26b8c23146631ec103826112d61b045d48c67029a467c5fb9563172e06544cb8993092e31d42e4d6f108be2e2a24bc5730caa13cc06b84cd04ca189c0b683af27d25f4c7b28e1f1b561cb487242658ce621444298813217241a426a4261824e135c103838718461b04519814d0a8a31ec4ca8991169a061c1f291fd21ce1e3c3c88115021e20b4888911322564894a61927b069e0d2c63386910d16178c2f28067040a503485d87c70f9231d43a4884301b6025e24b80af04ca025a103c127146631ec62186e50316308c360814d132a26444cb89930b920f643e982d91a7e) (ReplayFast.packedGroup 6 0x25ce64e8e4512e625d427f86cb02be3fc45f68b8d1326144c459972097db057c36583750fa640a41068fe1220a505c3d14b8989fe1f943f487eb10266054189876910ae30642f586cb02be313c908818918b9258e2a28bed081a5fe4b0f91d90fd2582c8d693eb189d045620081c9052a13fc08a840d0fca1f9c3f488132ea2605418985eb12c6305462486cb02be3fc4908845718a6259632a84f326a1258e20687e9062617acc0a87e72ea23b2416f840103920a5427f8fc51c8a327473a89631712304c4b283750d960fd40af87d3205208345438fe1220a30d27e2c4ff03c62f6c5f392df0d96057c85b921f242258527d3d8150fd244c2764c5ed0626450273ace9b216e04343448e1d2ff50c4e416936b24fe147214ac4010e7e10040e4819509fe1bdc1f9856726ba592c14a8e75093e12847648313001204dcbb08d3b0d4a45245dc90fe862713fc2b384a1093e4f1c0ac80df23260c4a764c4ff032a1bdc2b38e75094258fc2008c0b16d20fcc1c093d51be23b341e082871dd636f4777866b01da3bc4a5b8e029ceb13fc60581950dee159c1f9930d1d924f543e3429583920a541f981950dee13fc73a917f17bd302e0ca86f7232252dcaf9429583920fcc37b81952c9613fc2b3935d22fe126c60593d51be21f1c5ef83c105260a549e78bc90cc243fcb72914898171bdc0ca84ff23221b2c0af8c0a9f1f6054c104f2d9d3642dc08686891c392046bea88112d313b8674d90b7212e42e4086925485bf1a5416f81170aae3874796886b23591ab6356844321e13b2627f8567261a0e9c74083a29d3f1bc427f86ab07625a5c3df90f09d030c7418f90fc9ceb13fc0ca86f70ace126c24e83f32c964d7464e8159004a463c02f8ff128223916356962c9a9b0c8487e4ce98a2a58fcadf93ef2101330e177923e90230ca44084ca1999e17da64ec1372df9326e27f843d2d6647347c6978299333a6cb6a91cc90230cac87e47ed816e13e42b8840d0fce1fb484b881125ca0672646c12d2e25322e086916698df1e8c7f84c5fa2fe119c8284a0b8316317a4a8c6f112a2282a630c0b70ae2317e1e3966289a7151c2694c5b9a76167a626c6cd2dc10c9e3d1849b0d4e3e9a189c4ff0f4634ecb3b40319dce3bd474f832b064e0c4c19482031e1639d47708e45281a41d40184c3b82ae2226444836a98730edc7cc9696811714540c1887f0906022a61ad41722fd30a67f1839f0b3d305e87e93cf27a603fc1b64c0f876e270cb8581d923e1303609996fc980b414401282691d992f5627f8bd497ff604c8ae4bef89f24c225efd77f1f452f362328fbe974b02dc96c4ba3816e13e496587e7227d2e861e39632949f0f1c5274b8b80be13846d54b859fc649b25c0c0b7104258f25bcc1172d552da627f9689205d0816102923696cf13940a945219d36148485b4b61a16e4f3c8198fa296a7182c320420b82ae0ba41bb83af29da079c03f821128d643648288079041609441b680010a6653aa5a0c96b22f6102226bc49922fe18f4263852d018202fc26b84e4966713dc9bd4995932a0cf2108c26b04d2167c01286cd04210e56354839495fb0f5cc224a4f816e598a0f8c13103e20cea526c99306dd291e5f783c517c528ee2af81c0944f0b145bc4a1987a60f3459b4a0ba43e3e6201fd685007e006c06249f38bb23f924f5cbdf1f262c7a37ec4f30dfa1944ba9876293870edca46491988024fa49dd85390786115c48c8408841327cc0468a2109f608224e0c917137f132c263843f250126d6bd1969093534b1c1a649a1893250ec10b84650bb6491a4cad2770675264e29c85dd2f4126462968fbe92df457c38e48478ada211a4b6d5b5260525ae520834c92a7079c1d784090fce42e44a9810d068a0cec34483990e061c1430e8557056202b4b31495383ce0ebc85c90971c3a457c0ce86890e0e02b4a47861d07320ac2423c84724a2143a4a8c16110de4144b28494f8ca625361ea87209297438c28b4919a5de1fa248bc63b28952456281921092230214543407f826201fa459c15f07ea1b2c3e9831706e1217e1fa885e8d6f13bc35b4429a12e42e421448b18b76124242fc15f18de4642425c56d13e2429c82d4843849608d43e947db86260dc23e9c6cb07ea3b223e4c3af2fa51f1e1f98195074d1e56ad9878487130ab41c482ae8f07090416a467b8b1e19ea3a7cbb901cd1d364a5840c8b5f406c2d7474981ae13cc16680f70cea080403395ae8e670334166469fa2e61c0a348c1190a7e1a2e9c09111304119ee2ca86608c9b189442544d781be009224bc52921050b7e2b981170e65025e32a80d7300d00b604b802d2c12135c016809705be582424b81c31232245459986c1079a44fc3f287e9229e20b4131912b15fa2d4cba385e30bea147436c86890a3e3afc16c9103105e2ee424f933e892f00b404b82df2c12070c5998b61092e44fa2e4c5ed10490b7e04b802d2c120b7c26bc1c32a322da216fc1c3081a1f9c84b82df123a1cdc7ea42df881a125c5b087e9105a1f9c85c90970fca1f6c48a9497068e059439b8b6713522d04af98b750c965ecc35982df12ae26dc06c8b52892f195424b87831239125e3f287eb10260e3e3b4885703110b7e57e97b32bc1098e10191072db500b604b8127005a31f435e81c3169a09860c380d187d6)))) (q (q (ReplayFast.packedGroup 6 0x28848b08a3e948f2854193c15f01163ecc27f81950de246441f78c832966592c193847a942b100450a81c8947346b48ec4a1581161cdc51c8a15165a18f4577921b015a291c35e916115f22ea45f34aef81161cdc51c8a1515f62bbc0568a4796b21fa43c28407033a045c5234b59b02a0c4c2f58c2c95df28e4045873715de285257dd16115f22fa48608bda95f31af4b0f8b7929f617ac6094aef8a8a022c39b840107020fe45ef93cf0d121c545778af91b9928569ba840d0fca1fa4867882d2256285451090ab147d28e6045840107023ecc27f81950de252cc8bf849d14722cb464a863d07661a843538afb29062e149e184bd02b214549c19781241a0a247f34b2d8a8a022c39b86ff102214a48ec977095f7022c39b86ff0cc62bec6e98dcf2ff25dc4408863d0cd6374257dc5450e6e1bfc05a834d192a0ecc3448af915df48c443a87ef15dd2be679b97f901e24a2c5f14a399472022c20083811dd60b4c1d98f3695974f0c06282392b7d29ae27697e08f3b08743ce45a389e64972274c4e309d10e561db839485cb0ec417244398b4610e2508c4ed2dd11f1e37b87c68f6716e43d947b78b661eda503c56d20b527ae0938aca831b42440c649c787de42822a8c4f30aa125d635597f092e70fc4bc7426f86ea09ba4b5c4fb255d259e2b5983692cb0fd481c49638a8a271a4a9c11d2f8d25262b989668fbf0f143ef490d91024e82452d057091d228e340906090f33e34b1f48619d360cdc85b4811881a1f9c3f49097105a25ac93f8f948f871b3497a46db832a13fc174815f07de20441a786f92ce512860af8c6f232111ee27f93d3279e255cb16819702b60d3a214c54114790d3e61486cd129108160cc849d224505c60ab87c281171004045873e822b03540b8408b822a022c102960903862cd4360840d0fda1fa45ae882d22562d5474d843d216e05ecb2f8490840b582408a81c3011613fca498457081a1fb43f287e90fd62d74409876910ae08145aa845f052b06245b142058bd613ec36d408b97fe022a085c5eb09f64ce2059c5eb0a8211ea045c0b30ae604540e1810b222e04d428a843101162e041028e9b167a3e4c60a42058d1208142f584fb266a1fa4bdb84088117045408581350a2a445c05981c309fe1b2ca49837702ae3a1c98e934300ce21e4bca808b2c12100459d85eb0a8213ec7b089190779042e0598573022a070c0858b812c122cf2085c1150166078ca5284ff181a042c14a8e9b087a42dc09695992f06127418dcf8d09890a5620083bb022a070c27f82050bd613ec7b08ccf23fe17dc87e81732705081659d8f931825042e08a81c3016615cc36588610d2a10343f38e1d021a3a6c27f840121fa4184344868118760f0c20487e721721c142ab84090fd220b47fe91ad0bd6443459d40b38ae604540e18401052a2e0405991170d12042c1028f93079a15cc5c0840d17fa1f9c3f48557212e20b40d195e129162bec1d7837d12a63cca102d609165d042e09a91170d12070c74d840d0fce1fa485c8429105a1c0c28e95e10cde17ac26d8f9315f22c2c1be83af1e6d02ce2b98b810802045414a86f70386529427f820513d61a542068bfd0fce1fa42ab90b91c3a20b4381810d235a1474337866921fa4184acc8bc92ab21b1434080b32d6655a4828810b0ace009405284a10152198476683c3221a38c406b8b58816715cc5c089eb0d2a2ff437080b2840b1bdc08a94a509fe30341028e9b087a42dc096817b0916566423191b920ad08162008115052a070c18d810d21fa41843448679016715cc206831b17fa1f943f387e90aae1b8c8a79097217220b40d18703235a147405780b30c4617942f584db0d823e4c0e68ff3121a0f340898205069d136eb048b2c863715cc20687e70fd2425c70e882d03421a540c393e722562c7214ac6f70386529427f97552be60fc4365949302ae1764b578c3b05ea4184099817d06de018c82885671fb6136a104cccf2b1d0456200873f052a04541048a2903160c6c6308a4286370a5420081c9022a08244518a290a0e129c18d8a1b0d8244c43f387e9212e20b48958a3d1d3610f485b810d06720cc43448337033a3a0caf08f35016a10ea18dcc9d1c8a22dc45a84ff08021b2c1fa815f1fe22fb41e382d517aa27dc4c98a6b1dea0c6c1b848a388020eec50687ed1486228c1c093d5275e3c8a451c1e309fe1b2c1fa815f25be3fc43258b610bb21a24aac80d9147a48443304209852a04542b98b8112c608245ff8a2284132ffc20081c904122844360840d0fce1fa4416912b1e5a2882104c8a3114a327472284ff0d960fd40af8ff117da264c45983711d3608224b1c57317022ffc5118a070d2a10343f387e91c3a20b4086851d1d36555208ac40103920a5427f811512c625a42068ec90fca1fa4409882d2222605418985eb12e625d46188c850d96057c7f8921108ae2594647497592ea30ac4ddce9b216e04344dd4975993a391427f86cb07ea057cb938ff12d5e2fb44c98b9d11663a6a4b9c40d0fd20c4c2f59815222220b44b48401077625cc6038c312ff20fd41e38f5292e7078c27f89730d1243c487e90b7279e1124ba58c2b22fe0fd45ef49738a8a46b491c91d9021a3a6c6004963852a045420081c912c61fb462b496392c62e2420483c312e6306496281d1189d) (q (ReplayFast.packedGroup 6 0x25b44ac48b58fd220b43f3880b212e023c1d8853d0de2227c8fd8689264e1cdcb85861d186602dc8c184f90a1212d244fc7371439227604788590e6e2f8c4b68a0e903b021498e848a8e932074b2c469f8a7a4e5a348c6550e91023eb04808e852b13ec93a41218c4e1a7c4a44115ac52103206cd2750229023e408960d011e048406c8b4303162164592891b0ada14f40458b5f081a25444d496630fca1f9c3f487eb13da02dc4099097105a1da442b8b5d21de043414a8b3502ae1b2c1bb817100ce1a44af68b550bd613ec48c469180ce100457f82d50bda58848ad8509285e3ba214ac6c11cd25b6c89585e315fe2d54ba3829481b3070c06c856d0d2225443bc89708d230fd40af86cb2d5e216420088b7141a28a420683c703161f943f596631352204c3b48857015a02dc52181891492486c34883750fa60dac10687db85da245a348c3f50d96057c16a89a11dea181e3ed87d281b314f406c86c10d2244fc73488b5116e28a43f287e70fd617ac2f6818b1026425c3b48857147a27dc28b8a43031229244db8fc108be140c36281bb0a71048642c8121164a14f43038b75166a1b041e6840b0fd220b436c85e32db644ac57f8b5506fa5d1c0738b6309e6035c70b4607b07e04860e188590242217c49d895114191656279860689b720bc9058ff484cb053475f41218dee0fcc0ca917703860e1c29e8859080203643608e69081a1fa48889303141a0f3401882d30f920ebc1458f530cde3d5a06cca1b12aa2542047d60d1022023c06c81c30d2615b41328b810241099626d86cb01b2055c42c856d0d26070c2ca837729d25884a4b808b17421a4c57a889d0932099459d8915136d22760738b3f09e6195406b87e19c6638c480c95530cc1165658c87e12c65136e06c81c30d2615b429e939716525edcb19412197422cf2047c8112c1a03640e186930ada2164045808f02ae1b2c5ba83f1292e5abc35989571702588458f8af1024212644db8265163904860738b2109e6035c719408f8a7a1a4c9cb962115e615b45c08b2f120a241c42c8b17024214f434993970ada126413284db2e8e26dc7dd85f30bea140c2ca86c52a22448c047905084cb1a4c2f584fb239610c4261861d2cd504860738b3109e6195406b82650c4e2c141d78e1e81b360fc94e86930ada03640908b811742288a090c1210d2615b45d0412181b24a74349856d081a2ff43f287e70fd6155c409909721721da442b81a30312243c0568a250c3a486a06cd29d0ada2164090885f113a2e0406c41218a7a1a4c94e93970ada04845c08a168243129c29e8693272e4a7444f80d98d2615b429e8969081a2ff435c86bf0d761f9c2ab86e321fe425c7ec90b90242192c285890f01b2188c3fc4979a15214a497c4969ac3e1b524a8c1190ada14f4899840d0a52051c0a587e70fd24be484b8fd9222246cc34b819d140e059c239800690b3022c01690fb1abe20a2408c08b00591fb60ab84ff189a320c3788c0d22fe12647cf90510986131cb8b838b192a4ff23a6c42b294e1c4c87842c78ca219d44288813219e2ef2045d5192c12022c39b82c70fd9109e2b1933e858f0b1c045840d15de1f9c5ab90971931101e97f8514864f5f2c2b19482858f070ca8c82c6862747c461c42c7b07e022c1938737062630cc16384070d5643c42189167026e04347d98427016e13e44b492cb12f21f9c43587770eca10249ef9475138a3e741e1814518362e3c066909c884f022c1938737062630cc16384070d5643c42189167021a25a45968c508627022c19384070a8a459c08686ff062644cc294881086270c9c045863d076e1cdc35590b7084e101c764840d15de2e7c3f4837506263cec3378f36884f109c5778c2c884f0b1c20386c11f4e2ea462842c7864e022c8b381370d5643c437f84ff264e1cdc50a8c33175a0b1c1a68859084e061430542c795f60c9c0459167026e1aac99390f1142a2eb416387370762101c2a2810d1f6613fc5ac8a9105d225443a6892096b344b459b4afb9f1e101a50ac2c701160c9c39b840722ce043435590b7142a4502163c08b064e1aac993861d0e6e43c42189167021a2bec61980b709f24b2c3f3876510a610241638f9c965b01c427b930b02cd1d361e9981a880f546420081c901160c9c39b9167021a2cb45158407186615c43a6440781160c9c39b86ab216e101a596c08b064e1cdc35590f10862459c08690d315f628745d18c3295f7065474f4a39a6be0e8a510c6bd092a1944275820727be149c87492f12d52205250ac54522220c4c8e085eb16ad0c9e1938a152a321fb63f68c32942b1cdc04544d3903243a2203caef147d0c9e0458fb309fe10041938b731d3642dc21e81c9239a08e4b6786a10e26130c9e1849b02b2167c230938309110c9e20081c9142a022c39b8327080e2bbc5f391611805101e5108117142a0c9c2a2815f01161cdc7d984ff2ff228e487890fd2c5a4f3c21896cf032211e4203840d237a44cc3f287e70a4e204c8679097033a457c07584d322c23eb462544d398a23224269918688f3126462692b0880f01c423c87e9080e0f0c5ef4a39ac3e15143448a3895f3057c7d984ff1e6e1c3c38a90f121fa58b49e78449047232c4b67819121aa159c24d859f148f1b342ee8c169443022c39b8a4714422bbe27d93929443) (ReplayFast.packedGroup 6 0x2bccb1f8af48a47062c08b91870f021e143fd91110a464f7a57ac1651f66045c57881651f662bcc2498117000e1af457a8b730b3e127c103885918d9081e279820717b2535257ac007175221646314af3ac5a4a02523c4ff148d2bc627f80070d7a2ea461e8b73243e42dc2cf8c3f093e28846204955800e311c0c58007022e4cac63e84ff000e267c4ce815f02ca1c5438790f1279e43f42188047002a006c0c890d521ee255463c8c4d0932127c1cb859f165a2dcc635495589e62be45d28396920f045c0b28007120e2d444aa8b2b07660e040b28e4b027a3cdca3a98150eaa1e14447887522be4a8c33694c292eb05940e4490782ca0e0408b8af115ea2bcc0ca8165000e392c48383c329e61c7e38f8f36920f04f437883a112ea4f4a38fc9070e3e03bc8f04af5822e05940038c271c9604f4a79800717523cdc63584f903a231ca578c3b315e22bce57983e115e92bce0038c1107ce2bca57ac7d90316045c00394f3147a4a145d48c23111a307484b8c992306307a579c117000e30443618cd10e3d2bc60b28007184e311c38a893b27a60fe47924aef88463bfa51ccfe31471293e39f8a4b8836292621184211dc929161f0933a947b1af45894a2581fe4f3a511d0ab17c9287672a92d11af1286636382f5241125664ac90aa942f605489d4959b02a223a38fc785111e1c7a2fbc5f712b1285632b84ed01ae536a4d4d32b024d17de37f834d0bee26a2505c4f9016e375a104c4ff08da13ec2f582091ec127de43c8dd692df13fc23684fb0bd63cdc7b08179041117de39e86ff069a001c0e18b1b16a21af42fb8b390316430c446888f212e3f6441690fb169a44ac5a380070a2e32645a445f78e7a001c5a886bd0ca617dc5a6812321f6207c41490cf0f1625ba2fbc3b3000e1cf45a886530de2242448589f7169617dc5a38b732d66282c0ab8c8d1906542c64d859f1692127c27c80b721ee5f046eb4a0b96a2194c4fb8b4b07fe2cac1f38ef51e660b5412597468bef11b427d85eb270e3d841f38ccf165617dc0ab950a93ef133406b80e70cc638924d4c00713521cf44f449a98e7a001c5048a370d7a26a450f818b07c2430c44690971fb243ec51980070a2e28bc64c933b145926a60038a370d7a282437881950766194c4d48a33027a0a042b6869b19821b5c72d85670bc617ac3318a2d0932579a4d4c3b3032a1bc400388a7115243dc4d4919102be0fbc64189e78f460e8c1d08ff104d64f4c36691be935328dc32983811e7a198c24c8f3712f313e45174977800e071c0b6497182ae418487e86c70d020daa410c4f910422f824aac00712a925660038959038625c40e38b1a92e3071c0e1800716a2001c0e18faf169d25660038959141225b60e289e692b325640e289ed1f5e27ba4acc007146e001c7d78a34927b1a5449e495596562ce45a887dd163525460038a1f1412284c3ee8a36927b15cc856493b800e53cc5fd913518f9248e5288b111489133e36684ce92431b040a68b5a923f178ca7d460782be0fd4365860692371a24349911700592466b9984f323a124561bd82d68c5b00cc316490f975a0aca483cf33037a3852482c6f5292e04d462d48b589f6582a44fc57322dd216627c938890231c4c158405180a2000a277c6892bc113663f287e70fd2204c85c882d2c56136428d8525226d12de0428fc6858f15b42b8891c800f5824a8c8006841713bc2f582c6811f1af45d4408ba31a281a003c08f0e6e204404786ff0416022c016856d000e12dc0c583c713512046105808b005a15b400384b7031620445278c329023023c003820b096e18f4105818b011600b42b683c7081a598c3f287eb015a204c3b488572436070c0c48b64896f070c5a2420b800e082c04786ff069a022c01680b5096d082e003808b005a082c61980b7096d1de62ae85610dde487c32f933e896f15b425b81192ff912de5058a2a8417001c047863d011600b410589510ef225da105c08b005a15b451583c703161034b3187e50fd602b4409876910ae486c0c48a4a800f023c37886ff10b210040038737096e070c59383b105d20ddc105834d016a0b4c66a8dbf1f1a4dcca02833a84172a441bb82e90e6e070c490892302ae1bc4200839504160b5458085ed19a65b7c77644b7811e001c39b881110b212dc86989ef123e254225bca0f127a25420a5c3a10f460d5c29c4007811e001c44f84b7000e023c200814b038622d445bc73707fd22d61d89842896f001c04784b7113f070c39b8a18896f023c39b84b6913b1b04aef44b7800e052c40884b703862cda25bc08f076615b429e86f10d82577c20586890fce4c9cb8590971016187461980b709f212dc7b884b48297023c003873710b2070c5934007902214f4047800702960464345873712b225420a5c3cd113d001e0478811113a0ec42b6853d0de21bfc2008007069a26a45a080b50812061408c87e9105a0b4c44f8cd51b7e47ec04a81478a123bda003c08f076215b429e86f10816001c3f387e90aaa202c7ec882d2222051c08c897912da281c0b386890862019c03893270e6e5c2c616861d186657347558c36828f023c1d886f1113e47ec34493270e6e5c2c30e8c33016e13e425b4007811e15b420587e70fd2425c7ec9111116a04644bc97e9140e27c40b38697028e052c0388737000e))) (q (ReplayFast.packedGroup 6 0x45fcbbe90fc8fdb1af40038c41293221a43c0912b193231923eec6bd000e194497d973310d21e0464c912b18791e560c3800718821ef46364551800e609c97d8c3e864f1bfc1a68007064e1f745fb910f17e614f42b680070766061c31e8c950d1215445fa84992436130c05684310f2a068a3eec6ff069a001c49b893907661bc40ab820917e20ea45f987838ef2282a193c187064e26d401643278dfe0c9c1a6477989fe21e2193c3b302ae082419383b302ae06a43bc87dd2a161fb4b59953f091a1e0c0ec801d03a6075cb1f88110e891e0e5b98c8307661bc42cf957304d6127c87b8fbb03325f04ac182af05621e0c85d47ed800e443c63147dd800e443c636477989e61de2193c3b30c7a0c9c64a4779876606a426680d52bad0c9e19394a702ae001c104897f0aa23194a8587ed1f420b54aff8efa8aa306a426683ff81aa13ccaeb43ed840e061c00383ed17ba0fa44e492ad2e5a2fcc3c085490c7a068c88480ad24362fd21f6c3ed040e0ffc214d60500590ffe0c3800707fe280488485510ef210a460f8c110f7b419c28b4429830e001c2144779800e18f43bc8c1d13ce30823bcc0070fba4ab461e87811931154627d85410bd65604608960b228d10a63ee89c9187d0ffe27f80070de20ecc1ff9261183e02dc27c89f687ff0ecc378863d192a1a241938429030e001c1ff4327a94e1bc419383a88853001c9308c1c87ff3034a53854107fe250c10481452dc6154490d8c2087ff4ab44d543ed840e06a4003895114260e041d983e907fe3cca103c007146e001c5fd83ed188e061c103894b072d081e003818717f64cac63e84ff0852055c4cf899d0ef231ac5b9820707511de6003863d17f610a41f68187265631f40ab82090a8213ec2f58715000e311c27f8157133e26740d490fd21e258b408684310ef231e423c921b01365df23bcc18708b211dc3ff8801250e425c2a390ee87db001c0c3932b07da31f2214c007184e2fec49d87d7188e0fb637883b30757001c4cf899d12de31ac1d4839709f2609c05b8f3718f205f46748dd68753326c0968e9a8217023c39f810b038e0ea43bf8a0c87531cfc1d583a904510eae3bf86bd075627e451443ab8efe061c995812708520eac8878a4287570fb41d593e10a3211ec5e495590cbe194c5774429a7f2061c3bf8a1b2cc20fa44e49147255a421c7d58a43105a1e042a481a1238a04348fd8e9b0851042e39f810b038e283a085c73f038e042a327c7870bef1da498b410b8e7e28145288695297a049c49185f71456227c29089bd110a220451f810d100e20b408545f787562922291cb81187d137ea43878089670a8414f921a87530fac49e408f949e1cf40474207a43e47c20a5c5ed2329023e52785f7000e05b40478b1b000e2fec0a58bf7023215b40b2813d0d7a081c2598be503160ea40d044b397f61bc40ca83b3232233042b386531cb6137c3314207800e04640b28bdd07024c0c3ba8e4b219e0ecc511414b800e1af40a58be5031625645ee82070c9e2fca103c15f09fe001c49b893902ca2be45fa87bd17e2487c50e414b82ca001c1d98955142e2f72047c5f7149e25d4291800702da241c08b816502be12cc047813d19822bcc378819507de052c8c8408f8a46001c0b6890709660594483895509fe057c047921f143a291c0af84ff243e2dcc2a28acb03161ba45108779040e1a249324a218a8a05947d98117000e2882565cb7302be13fc90f8165070a3ecc08b800712be2bc461f91f108be13e410393f70a22395250ecb731f6618f474d90b7143a5b3c8be4a4782be13fc90f8b7302ca3ecc08b8007133a311c8f8818b040e1a2435087130b3e28741cb85170f0a20b48889238943b10f495c408f822e291c047816512aa3ecc003897f143a2be45658a0b18c52be627f815f0c7a126490d84c32786111c23c81b703724f1a50ec007022e05946328af909e62872523c165000e291c63544b3800e05b41d984b315e52bfe038806f17212bce0168a3d000e2fac62344b3800e12cc0b64a2195e6288428b898d0f0a47c441696cb040d2bce2a281651f66001c4c38c6d23e2194410386891d212bc60038c41144230fa38fcba90a5205ba259c3b30e2a1c3c103c165279e064487b84931f66005400d90fd21e2011c86a8021086213fc0af81170e3e1af4578818b040e45fc626849f0b3e2dcc00384b31752318a103d0f10862062c35e8007040e12cc5d48c6d216e319238fc007188e062c24990f1086243f427f8165000e12cc63990b715e631ac96893830bd613ec0388d828a47001c0b689070a4625d40b281170e3e04f47254af5836e3eea523c4fb00e2287238fc00702da059457a8955022e1af4003816d0e3e3cdc1f08ba909f213cc61e8c3f148e310257ac15f000e3cdc10484f909e631ac6398c79148f18f44f3c4992f9525567d9815f0de2065464183ef2322520c4f34523920e001c1d9895516a22ce42918a3d1699148e3748577000e0594484890b0e2a1c3c87893cf21fa011c00a801b02b6040486a8a4721ee124c5798b490ae2148a4aac3b312aa241a259c571016e145c27c84b292ab255457a8afb947a00b257acaf512a92be608b800700e230f46328df3040e22342a396c895eb05947d9815f0e2a1c3c87893cf21fa011c00a801b0042064486a90f7148e) (q (ReplayFast.packedGroup 6 0x15cc31280b710410fb699a888087d31a4c51943ab800e34fc5a443a798861a4c6224283800e2d3c67c8b388217001c05b8b48811f0a0c19382c70216023c0b2827b000e1cf45fd83e9027a0e9c1d543e9800e1cf405a827b07d21c3438990fd17ee04646608d9f208a3e3472a80c309f613cc01b8bf12b9a2fd21f4c0070e7a02d40b283ab17ee04640ce8e590f021e1486788231caa143c33586892e024a8a1d5c0070e7a02d413d85511bb21f743148bf286e709ec7dc87192eae4e32141c10b064e0b1c047811702ca0a0c09e83731c850a0e08b816504f640f42a88283074e0dcca1043a789fe1c34389968921e24f3c08087bf07d90dce39e8028850743f43898282864f023c08582c70e7e0594193813d024e046462a43278e7e059413d903d064e08e495d8373084608221b9c27b02ca1cfc1938239257609ec81e8423075650849c7962d2e690c9e13d903d09fe43f483095590cfe49bc9fe82731b4d0a0e71d8e590506367a163c10b011e001c163842108362fec13d841b07721bc40b280070e2a1af419383a7005a04f408c8373000e09ec8c88195019a02d437e8bf505a6367465e917f018d0e9e13d841b07721bc4003816521fa4f3c08090f7074e0dce1b98b1a864f106c003871704f60ee4378816517ba0e04193802d027a04647278cbf07d218a458d8bf3032a45fc5fa84f31c990c9e20d816507021c5413d83b90de243f49e78101064d1086047827b08360f02163c41b058d0c3eb448b52858f042c04782c7084225d413d83c107722bec0ca86f107de592c0af935d022e059413d84ff190643dc1d386890d4e0d3c16c830f0f9e1f2c83c889a874f06541f793d325360e9a210c27b07820ee4003899f133a045c0b280b520620674baf8b510f0a31f41f7819502be20b488884ff190648e40b3868900e24f4c6358b73069d0b1e04782c702150c9e87b929b04f60ee41e086f10e2a1c5c27f827b207a43c404a827e858f0b1c19343e987d210a2163c27b07821c5c38a816507020ee43788a3d005a13fc81e82c6864f05941c0893b04f640f427f83c107721bc40b287150e2e0b1e87e90f1279e040487b8095253609fa104c27b0f29042e085808f04121cf416381c7064e283436f81871f490c9e210827b018e325c322832708363762210c187135209ec81e841b0842108c1d593d303bd0eae13d9559269a49bc9fe9420858f1cf40e382c6864f189c3148a42858f25b40e28faf13d90826085808f07561cfc1048327058e00b40c38007016a1fb45f98629304e145c27c8bf50f0e1da44078857281242f485280672b622fc23f6c0b5030e1d360918fd2864f0c9c05a827b018e1fb2193c0b50e2a43f408684df033908261048187005a15b405a84df0345082613d81a90e7e072419380b50e9a001c3ee93fd0de22f94ad49499028a1e041048c9917e11f768e68dd709f62fc23a6c007126e1d341dc86f127fa0ea43de8bf104162fd2193c1a90e7e072419380b5102209ec81e88490fba1d3443c871321fa05f46e64879981a09ec6d39421098e4c040eb82d7093a405cb8997189093001c3ee91cd1bae13ec60e481184f60ee405a827b0de24ff43de874d000e20440ce87810f0a4044409882d119e263435e83a922563192408c10d0fff1c5487e47bd8e2e486a193c187255a0c9c3c085492c91190e313862918e10eae085808f0756190c3de47ed85a636fa3dec00703862c6c8248b4c8f2b50849c79689203d190e13d81c3016a190c0e1800716361e543ee8dd70f7a13e45a447dda07a41cc9fe86ed0de21c2c18087448f7b375c8e684fb168d1e5600381c31212242c387871527fa43f40be8dcf09f613e45a383a91691190e0038b1b07822d3c2b986df127a1a5467c870507862ce44428789033a068c0868185040e418487e867f07410eae00389e914120eac519828121f620a43c58a4087570eac39f43ed8c16190a1d5c007016a09ec1d585511bae0fb44bc4551a0e64ff423cc70b279d0fb66eb91cd09f628b21d5c007016a13fc13d83b90e1e1c540ca856721fa124c086819d0f0e203c1d58a2f0ae256b21d5c4ff094e45fca14820b1461042e047810b0756071c1d5873d141e0fb452843ab800e28dc0038bfb04f611e42a88c4707721f5c6138157000e061c9958c7d09fe267c4ce820918d62dcc90f91f1075515460038187265631f413d86f127fa02d400381a905a6034c6df8d930e2e039c587921b18e511e60038bfb18fe0fb634a81208217042c0e381c513dd042e0038a37000e070c5a8408f811e042c1f68479030e47dc1a6447997562ddc1a643ed9496023c085974507d910a60a481871092152435e8faa87db042c047800717f6045c0a48187000e0b7c81893df18fe02b43ba87772022425c0d0857118e618f490d89b118f1081e45190fc8217023c085873d040d0c9e1f4972c840f1bfc1a683ed040e18dc1938187000e11e42148be517ee1af4a4c856d25f61e040d18bf50a2e02b4b5b8bf288f311e435e85510fba1ef22a8c1570aa21e54a85800716e654fc24686c7221e261c61f859f107a127c83d47bd830e001c63187bd18791f7600385410bd656048878c3e88f318f4a5384ff02ae06a400387dd0fda126490d97cb098602fc22387ff041230f44bf922b293211e4434965523dd1ffe27f870f0e2a) (ReplayFast.packedGroup 6 0x1cdc38a800716820ecc1a6855514d2295c003840d11f31af43f387e9101620b4bd4912b14ca297c878843d086223e45304555909a0ecc1a687370e1e1c5c38a80cf000e245447d88ff154a10343f387e90fd6202c416876910ae155455a815712ae2d6456c8b5715ce13cc06a80f5015a02e457084c7137e156c90f4b59905a17ac27d960b22a214725abd0bb0bc6429428e8ae10d3642dc5754b5589e649022aac00711fe23ec9ee965d1cd62b642a5855515d60ea4ad68ae0922b21341d98717019e0f5c20086bd080a1f943f490cf105a5f3c941912b1ffe2d5433686691e2a24547a44b55800e3ffc95685e3155e42ec5554b41909a1cdc0038b41168729a48b08a5a9683001caf28b37aa3e2b0a47ec00715fa2a5a426c007019e100439f884d038623f4533491f96ea575455948fd800e10343f287e9105a575455995f30c965ccc57290930a3e14a436c912b0bc642ec56b484d800e2b040e1884c88f713ccbbc40cf88f660fc59e8b430e2e1cdc06783b3069a031c47e48f98c5223e247ecb3b094923e627c97be894b1004a8c8396819f11ecc1f8b3d16861c5438b870f0e6e2d5427c80cf076e0d340638b36819f2d5427c840d0fd2444441687e5219e204c0038b4121fa4f3c0868239020203ec5ab936b02ce48e487b891f0bc617942f390bb094a180c5ac94c111f223f45528ae70d1e573c067980e96b32b0c5e18abc96ab001c200839722c22aea5a1c00708021cfc56f8b55000e2b7c96784f9081a1fa44168803222211f44e28ad714fa2d0c2478ab31086336c6054b55800e100439f83bb1582001c27c840d0fd220b4401911108fa271456b8a7d16862acc1fa8cfe968710343f48545000e1b04c0a8e6915d2178c27e90bb168615d45724b3d800e278439b8b3c96871fa441687e5000e258c9bc891f15ad0d661ad8358967f215433b4b3b89f22cde31492e088f72cec23d83b10e6e1c5c003868b081a1fa44019111166e11f45aa4b37881a1fa44169111138a1fac42b87690fca0edca53800710c2546447d88f911fa2bac53f8b370bc617cc28e94c329f64dac34b868d156a14a435f81111522420c41789bf0c06126c8398a47301e130c048970e966f204c85d818915cd1a2e00389e322c2275223dcb3b0e6e60fc59f85450e2e529c38a800716862cdc87e810d2d9e2d5c20691330d161fa4294882d22562aac1f7847a96af151400391330a522ea45aacad922c22ae259bc545000e10343f4882d166e1af49188ba915aa1a6c54d4b418a8a10343f4882d16822cda5a1d0b7081a1fa4a8c8b37a22220b40038aa5166e2baa5a0c00722c248c454b869b157d2cfe39b8007167b54644f14b3b800e2784200873f307e10343f287e90fd620b440191110ed2215c4e28a7d08fa2b5c00388f711ea2cec5728fc12de226dcae690bb03761cb42818fee9677204c0c44b378d362cda23ec5eb00e213ec23e491f88ae149448f848e966f047491c4b35ab6e5d3a50cc56f12391ec650c87b0869f001c55188f711ea151420689690fd21a2434d911112ae2ba483084ff27a643c4086834f0886059c0388ad68c5710343f49111105a1f9c85c8fd90a8a1a4c2b5914d23422c7c8d687032a6a142c08d86bf0d761b8c8a1862b0ff12cc627f90fd20c2012c74d95590df241449cd4b2f8dc61fe2596c0f11b252ca6563942715892c9e2b58bba964b001c31b89ca964300b44f54b1f8ad6568258ec2bf058a351a58ccb171b3603c47184b1781de03ac6f14b01960236dc0778d90960303ac0788dfa857b3d4c7b282bd1d9d282e5058b00962718248354b058c1e0a442de9174887304bc8b3402b805610e2580cf611af211cc7ae4687a3e21a1c7cc4af395e636fa57dc03b03f92be6216842f16cd2bce70280ed1df12bc63078af1107127ee00989fa95e31bc41394aef883a33146564acb845e3a4a528c67d2a71292602e81bd2aed27e64fc8d5c948f0024c0b4a43887a03a24fcc9f91df1290614d924490ef015443b4a3f84f6030a51ed0350d564c62515c281141128a699884c29447184432f4a218b9e198c32f85cd0c263eec81d4a1db01a361250dcdb505f9283e24c943a941b01749e04a0b94163d7c23a8d76941711bc2388d7a93f303bc70249f782ee14e24f7c5cf1a8527b618a86869393486c81149bd8fda2b324dacf2b1d1a0c1c72a49b18b6e1ea24d5c159038126a601d947e933f1a4c093497999f633c42848cc092df11b42284761849639fa05ec61512d900be0178761287100be01780bc92db0a249b1495580ba36aa4a8c5bd053a52724a5c5bb25ed22c631f97cd116124f6b3d8b4692775b5c56743d19276533c56183d1154d24ee55b8acf07ba2aa2491c923156e0f645544811902224e61e383d51585248e1e383cd154d212632988488c2f185cbb1490b956e275caa08ace920f04d4bca48a395fa2b9a44fca2d00e627d244dc0d301ae2d2a43cc5eb14bd212632a8ae68197183cab580cb04f120a683e856690435ae4408cab707c22b3a407c0d515911fb634989ea8fbb1a4ca92464d8ade19323e7c693157d1e565a48625169d0f8e1cb83e3167a0f2c5a443e387ae0f8c61f473d8ca6278a37ec6fd069a18a456f46fd8c4e2f122a8d56b208d10a600385710ae631c20d2c56d22d620a4411878b110206942ab95a08843)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b2c20086ff07760fc40ab96af2be6192ca4b81e30782129c003840d0fca1f9c3f488131fb242e441682cd0a961a54b1587030a3a178c2f5866f0d761d047f8845709a258dc569474194ca5ccc57146bb8bc6001c25990bb1e060f4c43c454b9542295c27f8c0d1fe25ccc62f8a9e859b001c2b5853d0d2645ac58f91a10a165884381851d021a1b8c37086bf0066169c2f595eb117e1fe2146c4ff032a1b2caf9919102be3fc47ed903323360bcc17a84da850f033c37f84010e7e1dcc01883bb0782070c2538007059a0e0420687e9105a046c26c89d113be1a54b1093d50a3a27343e385e3051a0a1c12d44d9a222200c41680070a8a11f426c9815152a2aac34a93f5247113665508b711561046e003853d0d26046c9cb89d2859b1bfc200873f07e6078c0ca964b26ba070c00386cb2be646440af864b019a3e5c08e82cd13a2277c27f840d22fe13644ee42cdabe610048c881c307e61b2c0af8f97019a078c0ca964b26ba10343f48803222211f4637816fabe6192c37f80070d662a8456a895709b226dc571411dabe6192c25386ff000e141c34986b312ae046c4e8840d0fd2136441689dd0a3a26dcb32411b8d2614f42b58007081a45344b487e7023a046c29486bf0d763f6485c88c502de142c58f87030b4e2cba018c773019e1bfc200873f00620b341d7983f0e820b7600386c1081a1fa4416912b2342152c1e782dc8a97001c3b788611512152c52f476f800e2a3c2a58a648e832dd41d780071506189c3b796210e0629bc44288811106221c1be8807104e20b442b87ef08120f0c3a0856b0a7a45ac285810d0862060c40e853715564d1c27d971a8edf1a2434991171561152e0a7854a859b00c43b980cf0dfe100439f82cd0697001c1a58a5b2baa2a9a1a5cb5b0fce1fa485c965906951d065b08ab109f617ac09a9338869720b4003834b09f617ac2a0960b23162ac21a5c00716c243e416eca6510c2297a166c6cb000e2d5c592815702e2043409a831d078610243f38fd922d62afca8f8a6480db200c888847c80631dcc06786ff08021cfc0e1806d075e217c1f980310253001c4e989cf0d82189c2068967025100c61d78387000e10343f387e9217220b4401911108fa07343498b61079a10343f2914f080221b410082d30061073691287030c4e2a0a036c0cf0ee6070c166806d000e274c4ea86c122625dbc094c7e913be20b4430912b13b101b6003840d0fca1f9c3f4914f217220b4401911108fa01b45538ab90d8207448d08abe80db151418280072cb22d84360814d244a49ec8c59381039a1a2403680690bc6043487e88ef15aa23c409483c5069504a608682dd05b204a491f876f0e8202460488ff496c32aac4308ab090db1b0490942cd8ee6033c37f84010e7e1b2c0af83f5077a181c18e844b0c9608040e18007081a1f943dc8b6113aa0f1c16680cd10d92d8620687eb10ae1da43f49111100620b43f288130f72033c37f84010e7e1b2c0af83f5077a181c18e844b0e52264c0ea8007138a11f439983c711aa29c455c89b703122af2399c4010dfe0ef430386cb07ea057c18e844b0e6621b6365815f07ea181c18e844b0e52264c2ed81d515f2070448b886c88970754271844a93274ad4176832b06d521b62af933313260a7c1ba8ee68e67192c10087328897057c96f8db30aba15842b286f30dea01742ee924f122e167c82184c30896519a3b9c0cf10da12c620086ff07761cfc3b984b116ba001c5308aad153a2d7e1e7951c896357cc325800709622984b118a9c896312c4ae84b5d881a12c43f34b3789b210323b9c1c3166e001c20687e70fd220b42588aad13b62f0454e44b1a172001c27c95072a0a12c43b94b3788021bfc1dd81950e7e070c0f183c12be64644a5b84ff166e001c48e89db2c3a2a7259bc62509f2343c1508cda90db033c37f84010e7e001c4368b3716820ebc37e97fb21721c0c3498b5d0d261a24003840114c2247488b86369683001c5a08b5b14b65c945534b5b800e44c4b018a589683001c3f287e7202242e45a08b5b154e567c55d4b5b800e48a49d08aac966f21b437f800703862cdc1d786fd0c8a031c5ad4b5da172202c00384f9266e12c45474b5b88020b4c78a8d6701e2371a59bc0071226274c4ed89d52742437c8984913881a001c3f387e9105a244c5538abb0d8213e48d084b1157d244e3f390b90fd2001c9d08aad2cb2605448e486d8d962cdc5ad8b2502ae05c40868135063a0f0c20487e50fce40447ec8b75000e244c436916b157d21b60c7886c964b10045924913800e29844898a5a96b72cdc5abc40112e917260038a6114b6294c27c85c8968329849d08a5a966f1b2c00381c310be181c0af83f504022cdc4ed89d509f224e49d0882513b2220c2f188572176353c9294b37881a1f3e00387e721722cdc55d84f92a0a12c43e74b378fd21eac3f390b9063a001c9d09659256e247453b8ff121fa0dd418f9184863b0ca418e836a8a97189c202854b22192bf632889dc8a97152c88544b18c4a12c249cc5eb09ea209248ac49d01c515562a295ee819f033c0e18554909b001c49c4555909a1cdc003855507622d0c42683b10802001c39b8821076e0d3459b81ad800e2bf40d684090c9619443f287e7157a433cba0880b217e03342a485532e1a56b455d4555909a) (q (ReplayFast.packedGroup 6 0x287c08c819d07561e140a691111822050c1ba8b8686671fec59c427f8062106c13883b702da1cdc045832b065243f4016856d031609fc0e18629023206848fc87852222208c8d99303140e178c2f5843109222bfc1ba8c1c84ff15b429e81c902da0ddc1be827f0ede56044ff85ed170509fe5a88b2b15ee1ba41ee938484e3022c195832921fa00b419a841b00621b8c29e818b04e2070c1bb837d169e30945cc9229269e5b6a138c56d146a04640d091f90f0a01bc8888b9926060dd4612408b866a106c018808b04e209fc38b870f07620edc8e193fd02da2cec3ed427f8e7e311437b83af27fa05b416989ac84e3022c20d8031070e09c40c5808b1d020cd420d80310e7e09fc19981c9146a4b9c1e78c250a1b31a4c0a88610f0a145c6384333838604d45a781712452309213fc78f0f22425c45a851718d2218463842718e2e1c3c1db916727fa05b4199827f202e43dc05382708117106c018802d0a7a15b428686e30e6e0ec41db8c4702da02d43fd8b390386287c08c83cf033a30f43c28823011646ca3fdc6bd030e068c3c087852022204c41688cf0db244ac62085e3217630f2371c56d0a7a0cd420d80310e7e31141d7816d016a1b8c51a81c90756217c0a68c248dc70ebc0b680b503862dd45a78c25030e1b040a781a30f021e14808882d17961b64b6d912b18ee178c5cc974718d11436016856d066a106c018818b0dc61c5c39b83b702da1434314811903421e148d987e38bc60b4c7f34629831615b427e8a370aee1af437490cd0f021e1486787fb105a37cc9518493225628c4325933f145914360b6818b0ada13f40e1850d16a215dc35e86e9219a1e043c290cf0ff620b46f992a3092644ac5a5864b267e2d1a286c16d031615b429e87e3021a14340d080c7016a1e046e894990c520e5a3f1c18302e20514a79919d0edf309c3f190cc8a1b15b408692c3034210c43c288230a191b8e0c5856d0a7a00c43718a3502320f3c0d08c690f0a208cb0391b28dc715b429e81c3169e33f498e8171184a1b049148791105a44ac36c952d18d11b8683390cc8b03528c8b4436b987e59b461e433588361bfc39f8031066a0cac19490fd06d627ac3f6856b073e435c3819693156d0e7e29e86e086d70cac19490fd005a4a741b5839f0ede07241d7885f02da284c3138966873f070c1bb81218d2615cc5c0839f075e05b4313812112ce2caa1cfc6930a7a15cc59c8c11187e061c360896723f6072c30e886b0862425c87984ca86d70e1c3b7837706fa1d0219ac41b0dfe1cfc018833506d613fc74086e3156e1bdc1d7816d0c4e16044eb81c9079e4b9c0ca83f30af62b14554839f1dde07444584581a22e1fc409a81710d122aa4381858110f51b8e74086e3106e275c0e483cf25ce2b1455481d1302a243456348378fe204d40b88805a4522aa2371c78f0f2242e445a93a1158a2184563436b93d61fb429e856b06d60ebc55b90d70dc322144408827105a142c28e84310bc617ac2488ac486d71fb416986e2866f605444085730dca25ec37043358ae6106c37f873f00620cd419b802d1d020dac0e492e70f1615ec5c087da8f1715cc5c088050d1248bc41b88810bd62074c0a878a903b28bc4308a2c900b15cc5c090fd021a47a43c288b528521b843c5cc1d10c2307a1b5c337005a1bfc0e194a5222e04d43448183263a05c40aa815106d615cc37f8b810af60ef4150829f12be30fc64e8fcb098d0dae41b85e30bd6123c60e89af168d0cde94e82d3053e0a841d786930a7a15cc5c08337143e28bc91794cd09950cde2b98b81053e0a841d786930a7a070c19b8c3f167212cc26584c7030e3104218849309e6142c943881e866f1a4c402922f106e043444085e30bd64c740b8882d091e46843608c1c866b106c37f873f006220741d78337005a15cc5c0836b0fb61e2c3448335106e178c2f6825b2bfe21845c9478ba1fa04343c547db943e30fc1e7886118791e2e2b98b810dca47a43c2878b110e1c1c30e8fe70bc64dac45a942886d715cc5c09117026a1a2419a931d06d620dc61f8861187a13ec775436b8bc617b42f5825b091e2e4219bc03108361bfc39f929d0d2620741d7857317020cdc45f88a9114e287c0e48a2f106e21b430383f502be178c365844b0bb60dac3ed8fe6917f0cdc2b98b81075e070c0b888be866f1a4c19b8ef2917f1a4c29e886d12be258461f8b391822061c36089672146072c30e810d0862060c26184cb0ac20304b71486d8d2620dc6178740903b1bfc0b683bd0dee1dcc9fe89ac8ff307240ca87c72536159a3b9c02d0d261b8a3b7c693143e48bc41b88810bda20b44fa91a106ea1b0450947418d2648bc41b88810bda20b4b338b828dc71bfc0b686271dde5eb477946e1b02a1e148f446bf991600b235dd3b90f01169ea2c8b2a8a97218463543cf89f601c46b843ab8232500c4f842cd970228ba143c3ab1671033e16b8dc68063033c37f84010e7e1dcc0188287307e078c2538007059a10343f287e70fd242e441684d1079e1a54381851d0bc617ac334854b217658dc3a0454b800e2aac5af8878879f10343f28007152a295c55083cf2b4a13fc5aa818522fe2a7a268c40d0fd220b43f390b91fb2001c2b5853d0d2645ac58f91a10a161c0c9cb851d0dc61b8435f80330b4e232c2f587f8859b) (ReplayFast.packedGroup 6 0x2c656786bd13ae151454c88d911ae237446d8ab712161ba43ec8a5d1552057c5d48ac5029613fc87893cf21fa2dcc85b921f008e005400d80fb03222b1c3bc90d521ee13e42cf84930c06184c24f8ac9127653547488de31b0e116c34c868f0162603a0a5cb21027a0a0434d8e651cc619ac74841438a92254a089c0310836022c04888d911ba044c38a87170e1e1cdc56787f1028643f40be814b156e0ecc9fe833307521ef45628ac9116a45e20a5c6bd245620f4a4c851f101e21a489586d92b622b120a1ca9913d65ea4a4388688227106c018809101162a641dd8acd03861a5452e811302862b1c27c950710f622048088813105a22d48d6851d158a178c24790bb08ae219c564414395322b3434a88d911ba30340a18ac5216e10f4b1b8e9b2ab22f242458ccf025a081482b414389f617ac45a851d102e1d9c44088690e0618740a1921b015a4eaa0a1cac9101e49e423f85470e09044e048803108361cfc04581c314ba2a64566869507821acc4f5856b073e541c58f8703158e155c2a9861d02962b140898ac909665734b7890bb0cb6050c396817919c634da089c4f3250e21a48d681130a39052e27d85eb24961474218886909864a1c24c8ac8815f0b7c58d40918116106c16387370776078c0188091015e0e041c286cb2be6052c5fc899b133228d408b81c9032a057c8c8827109fe3fc460585672066117c24e828c84e353c4359802d027a398cbaf80f11a71052e36581e30e6e072408f81950941047ea78802d108e52f450440af8122022c20d82c70e6e0eec0f18031038602bc5fc8b4f030e4cac01684ff02f205f487e8515040e41845e486c51f12047c3bc8c7127ae13e405b98271b96368463b83072a7e27246d4411f8a2a13fc4cc899b181a3a6c5218c5f18d231dc23584fb0bd6035402f8e2c822322d463440af8116106c1638737077602440f1803102f205f413894bd005a13fc83086c51f1252f401690610d8a19e487e8bc92b32081c28a94a509fe1a542b981c3170202bc5a4814b27ae061c08896b32a7e3fbcab48c6d20a22cc427980d50ace466c24980a5183e38bc716814f022719a4b414111a492318c81184fb0bd63a5c1838f30815f52f4016851509fe1a542b98c0d1d36290c62f846b0222013402f9097217238743818705023e044c311861f0aae068c0578299130225f4632923709e617946b68e2c853313ec2f58d8301d638b2138c17d0ae62e045f9827109fe43f428a90611d361a2421886c517e23e2427d85eb0a82115ca6542718ae653c4359802d04e20a6485d96532b990a6635994f103862c6c5fa84f301aa039c719427197e213ec2f58f830bfe092c78c414b830e15cc5c08e1d03421e3c43587850a3a46b445a85e31796318c85d8c6c82231e3c435851d235a17ac5a389a518c90246045841b058e1cdc1dd81e3006202440888bf9146a045c0e483cf18d2052c14f81d12c6e42dc3d88c24829753c4359813d1ca104460f18737039206542b98b8102220b7c34a94bd145e00b427f917f146213cc7a68bc90296043428a8e9b1486490c516414b9e9a35c47268e1d0a2221ac7a2814b0a3a11cc51641118ae62e045f98a09253a0f3c016833517e23b8443540918116106c16387370776078c01881c301222fe44cd8999169e061c995802d053e303414c82712ab22f2408685150306111c088429f8ef221646384271830e09c43c28817034206742a380ad05320a7c69a80f11c990a7e6068999133604b428884c5093a1264bc18c7718d213cc495429989fe43f485b962d02e631a4ac7827f89f6490a138c82d116a052c63440918062022c20d82c70e6e0eec1e0827107820eec14f827f294a0a642b982c703862e041d5810d21fa145410381832b3255645e485bf02aa05440488bf31d0a13ec2798c6318da5acc60280011f910eae2b98b8107562c6c5a48695096638745a588150eca214c0c443ab8ae62e040c381a10f021e14808882d116a0cd434a91ad25b90cd65f9814b17e109fea7886b31aea3d340788dd484e3050ca52857303862e04138810d21fa145410381830d125664aac8bc90b7e05140aa815101224f5c7f385e323fe1474b598869180a40441e18b7b16910246224809084e315cc5c082710f0a22040d0915f030e1c1434a8b1a84e31f3441688b504fe052c5f986952bc20c4428e8271172509fe5f886952bc20c4428e8b9104e3076c86d414ba16e597cb1b4143a9e21acc779411182aa0544048c2050049022e018841b066a022c56687170e6e2b3c35e83b7012227ac8b391c3021a0ca44eb827f06662184562409187622adc56784fd0a7a050c4eb809104e20dd40a58a7281230ec44858a5d13ae14f428384fd156e2b3c37483b702da236446e82711522057c19983cf158a0eac1ee857d022202443de95cd260e3f02048c53d159e236446b88db159224ec27990af1d223d246b885e30bce179434686210122603a2bec2d31c810f762be92c287571414839921f137d0cce0b68ac7018e02e4591427f89f617ac0388751225509c655b8acf0dd21af42bb8aa907a20534855932317ae223c2f18ac50ebe115c2474143956e2b3c37481c314ba2084ac08bd70bc62b1485d91091591022e018841b04e20edc0b683b10e6e022c195832921fa00b42b6853d04fe311c05a83330386))) (q (ReplayFast.packedGroup 6 0xc420d873702ee0604140899913360a8431d863522923bac27d84f318d25e6c63b42818062106c39b8b4f03020a04056921b098e31dc24e84f301aa510470b4281831641b2090c41b00621cfc38b83b1076e070c39f91c3005a15b40b68121018e2cec61f8b490dc231ca090c73f238600b42b6816d00ce04846238b51016a43343c3876901e603e406680d509f631e47e08c6a824305b405a909b1672061c26f83aa819f106c37f873f006204841d78b750386033c00382830502031c32286fd05ba021416b8dc70696445c1958eee8697247405c8a8e85bb241c1a54281806204841d7841b0dfe1cfc5ba81c3019e0a0c003828108da0b72140c03102420ebc20d86ff0e7e2dd40e180cf0506001c033834b222e04d428a868908620a0416ec2dd16c10a062a085eb0502189c38188851102201c41683c88697001c2a58ab127ba2b52141c00700ce14f434982810c4e1c0c440882d23f657845378085052a2aaa140c007272e2a0a067c41b0dfe1cfc09081c316ea0ebc018816d0c4e0a0c06386450502180c016887f026a246cab8870308da22143c480ce8503031c0b6862700ce14f43498703110a22043c48827105a0a540678aa906962ca2067c6ff0c8a05b405a8281010a033a141c121075e106c0b686270dfe1cfc0e1803105060f744f59117026a218428a8689158a10c438185eb09f60fb21eec627083600c4033891b005a1c0c09a88610a2a221444084310f12201c41682810a8217ac1e4d27301650a0e0b6862716ea019c29e86930e062204416829505062b14554834b810a5b6c539428380ce05b431386930e06220414a88850f12141c0e18281010a0b5c0c08772850325245a3412183860484003841b0dfe1cfc01882830502296c2e48a61010a24e42a34281800e05dc0bd8b410d960a041b58abf0dca0f241a5436b8a2a5e542418ff08697193448e4281800e15ac34982812c422aec538966d06d50a0e14191170656218437f94a51d02048420d83bd0e7e00c40bb861306950a0e1418121000e106c2a5951f157d0a0e09080070ad61a4c1418ba114b50a0e34981210062019cb10856b000e0a0453883d305060dae0428ab8850717acc054281879258ca090c41b0dfe0ef40908ab70fe2106c37f873f00620a0456393a110f6404414189eb026a1454bca8e8710090a0e56393a11106215c442882710f613e42b7818f09fa2ca465a8845010a2b242498a7321c24cfa140c41b0062019c1409117026a218428a8689158a10c42a085eb09f63fe2140c6e50fda27ac27e853d0ad62c7c43d8885108a209c24986290a1504860e1841b0dfe1cfc018812106d600b409a851512365e54743828105050dae37f873f0d260a0c0bb81810d26019c1b5808501020a0436594e9091a061c349853d0ae6148cb1e86e5245e2e4c43d88850bda40444138bbb0a1614a484c843103562f2c1759783019a4204636436b8d2614f427e857306d648bc67c887b110a220442288270a1612a4631845b24e90a0e08582828503148c917887b202233e491480b7183d04862b9841b0dfe0ef439f8031123606040bb817b024200b427f8e81294a218472285152b1e10c430982811656151c59c86c10a8217ac1ee4281850213ec3108c3c8c27445c35284ff0d96524c88c94e906da177c3988a87122e5c34524921a85030a049218c3c850348bc14097051101048648d841b0dfe0ef439f803100ce048433c80850c260f0c39896f105aa039c44d86232f4a2d2a311c623035e2e1c62087930bda13cc32a8b7c8cf319e42a38b3909f6062c30f4679830e188c61e84fb0c3d188e29e84fd0ae611ae9178cf910f602b44228feb08d5187e2b985eb24ea4a443c2888108625932090c91b083600c430f80850e82048230fc41b0c4613ec2f5857308361bfc1de803100ce187c8e584990c5310c4154461f8c3e49d4311cc3d168e18861408c1c8c3f1e444408b1f245e155c59c8c411822053c5e5461380f602040ab83770d9653a4a4b911906de0bac1768025093a02fc15484c70906245c6d285db2565180e5638b3b02d9148e00385730a45179e27c88248553130c15484c48bcb29744ff8aa88b4f001c474457d930e001c472454b969a001c5324549800e296a2a3cb47000e297a250c541231111feab789da88d71b9427e856b0d262c7caa693551109116e27c84fb18c511269d48a35145a287c1f48a1314661b942f586c1164d0eae1d581a287bb1b945dd43cf8a960e5a1d5c19d0ada1afa1cfca372136287a19ace810ae62e0445488a7143e284c517881d0dca1b0472285eb0a8213ec5dd868921e243f48818431021a47a43c2880308ee115c22c8a311772491a199d565156d0c3e0c3856d0d76068a14cc18716710a0691489af20221a4cba7802c84e328cc4b38a1282971a2438f8c6882871f7458f41138ca65bca058c55f1b01022e0459457184d024627f830e811728042d340318062022c20d8091022602c439b83bb0e6e2b3454c89d72c3a27ac27f869503c607240ca85670e3e2b140a18ac718162da431284f907023d220a1c19509fe236446e90b7087a45fc24e81d1240a0a3455440b18062106c0488acf0226275c0458a990e7e1af438a87170e1e02c41d9816d01f613fc87893cf032e02545d48b3b158a42dc56340fb8d7a151459081430295) (q (ReplayFast.packedGroup 6 0x275c5628089258a015c3038aa8819f106c37f83bd04f602bc55b86e50172275c2a280c314ba1cfc01887ed13d615acad088851102201c413882d0a1625ac99e922514e62aa40f383750c0e4b9c119831f1cfa00d427c8f18815f106c37f80c3017200c406783bb0ae61bfc39f80f9023e14649f080af01b20b7c5c08bf2823f1bfc08f40f98dfe1cfc2b988a9114e27a408f82cd01b313fc0ca83f303c621fc8bf8567093a26ac02995571b560a349ea87c6819f106c37f873f0172033c1d786f702da189c06c8645016a031c65980f9024200b474087f881b3106c06783af02da189c37f873f017200c406c8121005a21fc43092d50112015402c8ff10e5e463c0e441218d26160206cc41b019e0ebc0b686270dfe1cfc37b80c3017227a40ca885f016a03643138270819f106c37f873f018602e401880cf01f24a740168e81050e04840d2c6cb0c0e4b9c11b8bd48243106c3c5852281f315cc16640cf88361bfc1de873f018602e401880cf253a00b443f88611c8a022400b801900aa01647f887270e5a1b243629411122e126cb9e8293098d033e20d86ff0e7e00c445488a713d203e4365860702be0fd406740f988361bfc39f833514261b0450f818b0dca15cc37f83e9005a112486b84fd0a7a22145dd88270bc633e428580ad086213144458493146215d42ac40d98af64ff40488dc6819f015c18e844b0e52176c4c989171cbe085c0448fe1136e4f044df40c3883606a40e480b98242001c06787370172030c0e18a688187546409040b9834a033c39b87170dfe048401880c307660d3406380b9167630ca05cc00700ce0f5cb5380b914ee3ffc04285eb15a1030e20d80cf0e6e048400380c30062208406c8007080a1fa4af28ac316b247cc56c808514fd02e627c80b908125f6c07c41a5819e1cdc38a86ff0242001c06181a505020ecc1a681ad0386103447c8a688503001c0e18b42835b070c52b41a5819e1cdc38787170e2a04840618031035a0ecc04a800700ce069420687e90fd620b43b4817b21fa0a0457397a915c50a06279909e835b048406180cf0e6e0364003841b10420ee438a803108121f945aa81ad0f7a12cc0c0817b054a3904779830d1ce106b600388a31579036600388fd1549033e09080070062019c0e180cf01b22b7c53384f9081a17dc3f540d9819e030c2588120819f030c20d83bb0e7e070c09080070062033c5518a67030205dc0bd95d515661b2caf983f112e20dbca2986b315d21a6c77940cf8186070c09080070062033c52b869501b221e408a40d9800e0214b108a52819f030c20d873f03c60eec1e08121006206040bd80cf093212cc154842b007a06b435980d905020b7634a8ef281b3021403c958b265a414405f87f70acd033e06786b30302001c03380d9010a0a0434a96211e9a13cc53c4281800e29b455086932c41036600380d90d2a3d3427d84f315a5036654d8a9f154213ec06c41a5800e2a7cc1e8aa48243030c20d803102421c5439b82c7034a2b1c27c8a99030205ec87e89eb0d363d320d2c1210e6e106c06182c7159e1c3c38b803100ce06941d987f1012a203c564847b09e6570a0d2c7f10e6e0ccc56741218186106c0188067038604840d28acd169e31c40c384f90c9e145a0d2c067034a2a6456386952a0e5a2c27c8885110229cc403882d010a2b142a0911e834b1cfc0e181a5005a05dc0bd90610d8a0daa0d2c53d05022c6c085812303490a06588954317e50486061841b07761cfc0e181e3006204845fc8acd13362d3c0c3932b005a21fc0bd82808243030c20d83bb0e7e078c1e080310242236446e8a990d2a05ec16e8499055210c401e81ad13d614f42b5850b1fb2208c43588812bc239ac3818a731552187403c971328ce131a16ec031083604840618a990d2a1cfc0c08ac9019e13cc3598f4c8243030c20d873f03c60eec09083c0850306b40674121806205ec20d81c30242020403d848d1d3653c4359802d297a24dc82882810966338c8bf428196362fd427980d51a2638cc48a8566824300c40bd857308361cfc0e1812109320aa42158431007a06b4a78802d297a2fc42f584fb239506b627f906122fe167436297b120a1048603380cf29e200b4a5e8bf516362fc427981870c3d033e0bd84ff20c214542c786c5296a27da061c121019e0a041d883b7069a070c39b8717000e106c06180c7167630cc53083e30359030e39b870f0e2e106c018809505ba001c5348a5b1346298a04ace5f09321ef4261895b0186026c4c8809485bb001c41081ad1586591c57342818242001c06782810386299a140c121000e033c20d873f05020ebca8f8ac08503001c48f83bc8243033c20d803102422b3438a87170e6e0ec41db91c305020a0e06386028503070c55b8acf0dd21af452e953d1042063c4469153071a0b640c0817b0bca20f41a0880f218e3eda090c0cf0836048439b8281075e05b405a82830c86031c6388645054313e46f04283819e106c09087370502070c5a78b75184a0ebc0b680b50dee00c40bb830f005a13fc4308e4527fa31a4ac785eb09f6377a140c0cf0836048439b8c45077a070c20d8737169e0a0434e8c708503106c39b8b4f050600b42b68280850700c40bd81770302106c39b899b1d02445c43085150c261a246348431184a13eca1193be8503) (ReplayFast.packedGroup 6 0xfbcb4c44b1833a3092254c0d701ed125e0ec81d3067912367da82b288ff19a478b444b83b2162c0e9859d0d5e0cf2224c6c520c10c067d18300883713fc8bf4405892613121f6c3432b920cfa1f4d023121d0f761f783dc87c7001c9818c1e87bb065401892a885db0bb48ac43dba20a4acc30a860905590f46275892e879f00c47b043c9806236d2185c30b0c590f0601894d8877b00c47b143bb80623cda1dccaf9278d05860b096bc83e300c40f843b7806257e21d8c03122710ebe0188c928757049c2a5422d845a26a21cfd1c320790e3e0189696871b00c486c436b8062471a1a1c03106850cfe018833e868b00c41a2433d80620cf219dc03106750d3e260894a869700c4a97421183ae0842102c01d04090d262168c5e837f06fc2734341806224c219ac0312d690cce018946a865700c49db43298062265218fc7a103f10c76018935884df00c4137430f80625222166c03120090b1e0188f52855313ec1ed42a5880218da14fc59b21a9084e0188ef882bb5184109815d231d0a4e24c8fc119d6486a07cc0db01f10a3606b9674850f29a40038b508507001c561428198fe001c57642718ca64a8a11bc1d903ae1f1c4af422983ae4dc47f042258f5e21d2100d3290be201cc43887ad044907868769474831f063c8f441cd8b9648ba0d6c6092565069627d8071105a200c888928912d506763609134831f43aca3a411d81b604720b7c583271504c61bb8157026202040c141698a0e001c08c8a2a825305ecbca412180e2571a08fc18f156d047622c85410af2053c360854d2519046e572800718ed03ee5a7800714cd03e635b92c924e1030e03885430185022ea2d808a81e72f3c5d79085045103669628aa8818713ec2068ba90bd649a43f440b9a5c64a5202cc0591f7d02be2b58a18812b14a4895405590fe022402a80591fe101b60038aa12a3a152a02bc5452cb25dbc4428529219100c604a873700ae001c06180b9083600c403380af01e603e41dd83f100da299c0af8195081a1fa41a79111092d01b604a80f30e6e106c07c83bb07e257cc3658057015e02e4018983f02be4644b5780cd1f2e12c4b9380d9081a04743f4806d02dd03e60798057015e025439b8007018600c407c8a6707ea217c303840d158208043f487ab256e29f41ba8233303d03e60798057012a02e407c885f307d03e604a80f30172015c057983f0c0e080436583f502be0c74003803100ce10343f287e90f9e1ee4416911121061ccc29491ad23421a2487e83c7157d03ce07c803100ce015c04a8737015e03cc05c840d09622d743f4811b09b103e6018806700ae025439b80af01e603e41d78007081a1f9c3f490b9105a44440e6927b02ce1a2434991f5156103ce00380f3156503e602b80af000e00c4033840d12261fa425388032222134493d847d16c103ce20680cfa23649ea057c0950e6e015c00380c30172106c0188897113227844e580af07e6033c365885f2be6057c8c88f97019a12c408e80d913bd033e06180b900ae001c4e580af012a1cdc4f08899112e00c44e980cf13a21a5434f89df01b212c2067c057000e02e44e980c3139602bc0ca80950dee1cdc4f0841b075e273c313896713be4ff4048857b025211fa057c0570172001c06189cb012a1cdc4f0841b00620eec4ea80af13a61b2c30383f502be0c740af86cb000e033c079874913bd03ce74d836a819f0234b328375047608cc77640af800e1b041e2976f080a277c3f387e9217222d49d089d910c2276a04ac05708361cfc04a8715000e00c403380af081a1fa4888908302ce14a408690fd211e5a6a057c41b0e7e1bfc02b80b91679025620d873f076e0ec438b8057000e02e40188067012a02bca8c840d0fd220b48889083138a14a453f94fb06ea1f8a057c41b0e7e0ec402b80b90d150256003951913c6151400383d1156a10240a691ea80af02bc20d8057159a1cdc567870f0e2e1c5405c89d70062019c04a80cf21fa043496890b70ef2180c1d98167156e1dd486788112509033e4eb8a990e6e03ec5674095815e106c02b8acd076e1c5c141841b015e00c402b8acd0e6e0ec41db8acf156e1ba435e870f0e2e025449d8ac90e3a224440c838e815f015c06180b9083600c405782c70e6e2d3c1dd8737146a2fe408b89991336019cbfa8167016e1ddc6388fd901b243ec63d40af819e02bc8b3810d076e1c3c9fe841b02da0ec439b87170062106c03380b51676240c0ce84fb09e61e1c1e7876901e6426c0668c3f187a3f0462040cf815e033c1db802d0232106c0b6803100ce02d48f140af81f2033c02b80b9083600c4033873f023e062c62283af0dee217c0b68c25016a053494592c5015e1a24634802d21fa2184194829e823f106c39f8031023e00b47408121034a3092090d2c50a19047e033856d023247e207cc0b908360722067c0570172106c51a873707620edc1cf816c815f14fc08c81690339015e06180b9083600c403386ff0e7e02bc46c88dd13ae297402b8a9907761a540f0928b16422aa427f80d91815015e061841b015e297405c86ff0e7e00c402b83af07e6065442f816d1552189c4b38b211d0202442bd8f071dc63bbc1a48383046e3a9202bc0c3083602bc52e80b913ae1bfc39f8031156e033c740887f00ae218456393a1110260540d28aa880af)))) (q (q (ReplayFast.packedGroup 6 0xa9452a42a18062230c39d816d05422a0c5b583f5308e2a12150c73b02da0f341a6854501e61a4c44e41c7838607145498a8d14aa61041e9969516aa1f920e2ca8d038a273c32b80d7069a1b7c0e181c714aa05b41eb972b04df3ea439241c58cae0a8452a826f038a25340b642a182922504137c6df069903ce0488410818f495c480888f0d1244445da90fc812303cc0638a5512ee0242063c1c30123031c048816d000e2a2c1a686ff0c8a1bf427c83bc8123031c0b6800705920a844e78a8901e60d3437f843d03a23a6c54192c305ce09bc1fa809085cf44041a642a18392031e16480f3069a1bfc0e289e51616295420a82a1161a189406342a1869a0b7c58180310a4210f485b8e9b160e0c942a540c794aa191458680c729160a82164c2c90e7605b400389cf018605b2164c34d0bd613ec17382c914090b9e079834d034a223cc18826f962a07140b68007152503ce173816d0e760b9c0b681c70832061c07982e702da0d3423f8935126628140a48b771756034c0d5879120224444ba791b7177e09bc1d6447f8832061c3ad834c88330b9c0b6834d15261b7c35e81c7253e273a079c2e702da071c20c834d08fe061c079875b176d03ce23f8419069a421450298150f22498c0668419069a42140c3954f17a6215437f92c501e63f047de8bd10c96494a23fc4191506273cb668a9288336104173c00705ce1064549847f2baa2a0a23fc34d0352100400397552c462a0220cc0072a3e2a12173c2e706991046093816d000e2a3a1cfc7a30142017c07043998d96055c27f88888723001c469916111f50de61bc800711d6194447d4379933a19444c6434f926e001c46342d78e2643f2167c927000e230213bc1d726bd02ae05584ff1e5d02ce8f98286815709dc05582d5016509de21180b2815702cc0ab837b099e104405982cf06f61b340ab820d06da133c27f8c4d0b2616442c7820923863fc42ec846904ee0a1414d823f03864c74000812d2aea009439b839b01561274640898f1136001c42497d084ef08242c184ff02ae0b3c13b86cd1fe211a49c1803106f60834267825702521c5c1bd86cd02ae08341b684cf0b26164464683992f260ac2167c2d3016509de389863d08a243c20bfcaf7000e294a059c0b30e2a05fc1bd80b3083243f20bfc15709fe177405986cd02ae0dbc2c791c306da0e44aba87fe81671b342c7858d0412055c8e184ff05ae0e7c05985dd06de0db490f93830a7212b4234817f0732413a0bfc5930b2213fc9c7938d069e43c428a8711025a4482059c15709fe17741bd837905ae0e7c366820902ae13fc90f93830a72115c23f86890f4209dca1082cf075a34f4033817f0a2a10c454496391fee02ca13bc20905ae0dec27f8157243e4e0c23f870b0f42082416b84ff02ae1b3429c8469073e164c2c8858d0dfe3e340128c8d04ee4e341a647a184120b5c1bd84ff02ae487c9c1871308ff0e7c2c184ff21fa43c40bf90591a7a0eb40d684c115e224b216bc6cd0b2616442c7858302ae470c27f82d708fe3ee487e90f10e3204b4aba8da5243e1774234905906da5e4c1bd957b056511fe10484ff02ae1b3429c846905ae164c2c8858d08fe0acc156809d004a3234a0f447f89fe055c366853908d217742c985910b1e470c397837b06da11fc3d0812d2aea5e4c37887788f43055c27f86cd0a7211a490f85930b22082428a9571097a5e4c08493f28e2f070c8b2447f82ae13fc2ee837b0d9a0db426782d70b1e16348e182af073220d413c43e987d23c4c78d866b1e390fa61f4866f0cda3c7a1f4c47f1e290b5e31e820902ae13fc16b82970e2643c490f95c485af1c4c31e815709fe43f4878921f07d1082609990fd0f42082416b87130e2d0b5e0ab862106f60de416a42098f42055c310837b06f24f949e18c0d0dfe0d3416b82088f4304cc3ff478b959e0fac52e478981464a6c7f48566835b508483b938c81230244b448565035a19023c3c3231a991e062db900c8c4304ccafa461f8c42187c5534773833209a4906476f9fb2425cbf494e1140d13ae27583d10ca2214433846f38de659ca3a8c0d301ae298a3a7c55d270647c23a6c01d001e031425c47418ca60f847844733a0de17e41a2472fa06a4f949b290f08e4f15b43a64717a7ca4f0c159470f82ae531c174838d29da0e540f882108dc714f434d812328591b862a28b6e8d7f60bc916457fae7e15fc3a743db8b2e0f6a35dd111105a5f0a34fc3e7142917de08b85450bed15462a882788d3319bc77d454b8f76152c1ce45a180fa168217ccfe320a200941d082f9147103460c386bd01a11a3e3e995f3287e4642345c203204e0f9c5d89803111d19e627d93568593194c164464f8dee41441d1462da1024eb2314c55d23e21764c0646238f5a1dea310c61f07c22ad230fc3d907ce2b0a100c2030401184e2b184c5054e130a002d0550009181e27284e708ca350a1f4c04707d1180e19690fc8bef47047d892628be314f445c45e595c2189457645cb8d7a1b7c34994f52341172600f80130016006c2ac43079d160c1c7944581a7a6412c9e7457b8bda3bb22acd6992a8d153635294be8a97130c3e284c487b716142c683da8a871b04a7e45239b4a1cd2286c0312369137ea4d834480ff3f0c03f940089b30c9418c8ba689a3106c2338fde8967) (q (ReplayFast.packedGroup 6 0x2a9a461c12d0049230600389e2917f2a5c0038be4917b38240758dc2917700c46f848b9917222ec3378ea31d860ad478248bb9e063a8415a8ec091733c1c75282b51d89228e2de88a285ff48341d183ef05fd22c6661924f07f1166e2c6849b0b3522a61ba83f88f7b18f490d427b84f64692048c7bd0121228e13d9052913309eca0347738ee602423c4c27b0f112226ace809084ef09dc04847b18f620242387c70f012106b613d81ac8e9b1d3404842f985f20242309c6130121221e9c8809087b70f6c04847af8f5e0242246c48d012117262e480908ab3156404843ed87da02421eec27b07b921ee13d967890f309ec8d346878d0e0242437c27b148d21b613d8af090cf09eca36486184f64aea37ec27b0df9216613d93fc8e4b1c9404841f183e202421dbc3b701210c4e18980908e2b1c54048421184220242388c7110121211e13d8b52872b0e5404848459386024226bc4d701210e261c480908f931f2404841f784f607da41ec27b22490ebe1d78090907309ec8eb483784f6352a41ac27b280920be13d937284e709ec139482984f6256a413d5790121208e13d90f4863f09ec18f407780ee02421a0c3410121011613d8044904309ec9f1481d84f6527240ac27b23b5203e13d89c6900b09ecbd6480384f645123ffd77501211feeaaf80908ff309ec94d432b865602420ffc27b03fd1fde13d88388c8f191c04847e384f651ba324c27b0c911f7613d934883f309ec0fc47db84f64ba23ecc27b20fd1f3e13d901c885710ac04846358c6a0242319c63301210a9e1538090853b0a7404841e983d202421d9c3b301210a3e147809085370a6c04842a38546024214bc29701210306060809085230a440484285850a0242145c28b01210a26144809084d709ac048426d84da024205fc0bf0121079e0f3809083f709ec0fd40c984f60322159c2b3012118ee31d80908c7318e404841eb83d602420f9c1f301210aae15580908c8309ec320426984d202423e6d70b012118f631e80908f8f057c90f47bd83ce0dd419d474f8c2a1062008c0110e9d09de00882768f6300444e0470f80221c3a17cc01105f118a6008862889a3004426847af80225e4a3d6c01127e101fe008807e8ab300442ac4229802208a2343c0110d0d1eae0088a1c8f430044c06473b802226aa392c01114711c5e0088b84840b0044102431380220c4a1d4c01107511c560088c0e89b7004426d46db80221b6a108c01104211c46008891689af004426b4709802226da36fc0112bd1056600881588d870044b7146b1802225ca34fc0112f050cd600883348c9f00448914647802255ca322c01126dd18fe00895088b4f0044437459f80221c222cdc0112561165e008942a8b230044828458980224f2a28cc011105d14060088bb889c700448f844b98022464a259c011229112b6008910488ff0044815442f80223f8a216c0111fc110ae0088f98883300442cf40258022009220ac0110c9d104610d8d4887af30943128c1e877b2d240038a60875b0044298805b20a2400c012434f802214e4c0681bb1fad0d3641d882885cf362449e42d385364072164c0392db90ac600388d28543075c0ec82a0855f001c45d42ad8d9607540ec83f502be0dc2149c031149616740e98021001e162c0ec834f055a04e472486b10e6e0a4a156ca4b069e00c414981d303b21cdcacc87448527292c149808f11b10a860ca920c85270a841498007055a22ec1579503112d0abe00388bb14960d3c01881d303b247943448744855b292c1a7800700620084007801d002e0ab48d584b329fe234a156c3470062292c0e98021001e07640e181390702565a150ca4b05410a4e52582930543267400388fa8527075c0ec803107860e7452583d507c2257a0f2c0071199054e0eb81d309724e3c048410f855a4e340484023992a024200fc6c30d3d00662c193d880234f3439b8011294a162400c85970c7e292c008842b003e00c428a90f10a323e1c1928339052605b413c80231336262c46e862509f202dc6f04023800e572ca8c88bd1be223fa00cc011294a292c0a9842f0a0210b49238fbf0e7e0724394810e802300440f282c9000e00c42cd8589055e1abc0a98597085a18fc1a689b3248e0a8414b82a30e625f4c1588f0b078e2352008c1e50062054c2158011294e0064ac894af2b9a091c126848c80330b24a5380070b12054c91a88e1294e0b4c16480070022008c00f8019056257eca6f42d38b4e0b220f2c2c908020abc17385890b2e191c018941503c90b2615782c905a6266a173c2af0b2e162432094a685930b244cf90b305930b24173834d05a6262a1a6c1530b2e10b42c8865f248d0b9e018859b0b120abc357859705ce529c4d9864105463c02173c9b90593162415784a70b2e18fc2cd86af02a610ac16982c90c4a573491a94af049a3c82169c73b27990b264cb966d13050ac615780110046007c00c88f70d26537a157c73727990a860a9859b085a1624923857f1f7d0a4e45480071131079657c84e305a619240e3c1e5055e02420e2c00707a6295a0b6c2b11b4e0242079c0f307a6517a079cb4507aa2ce2048c0f3000e0242079c0f301230244a48816c81e710040e282d3069a1bfc018809101e61a4c78097ad1dfa1bf424c921b052628a20e2c1c7139e071454982a13082) (ReplayFast.packedGroup 6 0x3ac2203c56b2495101632180070df90eb62798a62865b13cc610431f89e613ec632427b815a10120d9c71b011d031620080c517ea06cc279831b17e609ec0e18b1a86375acc27f82931d3610f485b812d02f605cc248869f123e16cc24e8589063509ee2b880b714d628440868809080d06ce5f880c50b2a2fd2062c0c50802070c58d873701a22fea062c1c3163613fc0628c0d04f62fc427d81b302f605dc28a832d17ba313452195bb079d06ce062827b17e213ec60681c3163613fc18f90fd065a2f740ab8c4d2bd617f45bf85ef03650cb687e868917f2100427f8293210a26bc5fd88bf03c611241a4917f1f7e14e40cb83ac863f031413d8bf109f6303427f817302fa0c7c22395bb2b1e0f3a18fc49909fe43c47db84c50b721c841518eea84f73a6c21e817b2b9903165fc840117e613e405b862504f6117cb59830b1bc20314bc49080861713fcb44902f286a109a13dcbf917e6189427c95bb241e49247bf41f998c613b463241ef9d963d4415f8e18839f01cc0fa412780623732092c0852d5903f60f781e28177001c07d8c251d5a31c2049c56900eb1854304810e809f23d40038998806742dc38989e680571aac70940278062339c013823d00620a6c02093110fba33dc013829b047a01040fd85850062226418a807504f610740229477262a13fc169902112f233ec6728cc119ea32e407e8cf1061600ac0b2808d194500ae21280330056013c3f940758abe15744b683a4804f00c401384ff0a0a024cb6080748127140c27f894e80eb08f401384ab03f20a72013c23d09fe0b4c810830500620cb418a832f09560a74582841d004e001c67d8cf112f232b46728cc1063e16ac0938b97017603f463380750b5901ae0938c42804f16f40fd802709fe0b4c81081cf19e225e46568ce519820c7c2128ad514f6024c07e806b00ea0492255c4ff05a640842ad84c909550b4e2e0895b047a12bc27f93190ab614b46a882d3098d2536296852f12a1252e2118028903b19ac67044af929612bc19685c18062339a257c94d095e17040188961103a33524b0c94b0062079c52582d519a912be257895a929300c467d44af895e2524643829a92a31784a4044af8a5a122c257895112b700c466a44af929200c4255c4ff12b6247425784ab196512be65684af19e1256e0188978929f170435a494d8a5a122a4a5c52d091614b4ba484889293156c29684c3098a122c24487e3054d25060938a33000e277a49ec4ff2e2924ee0e28a0892732bf44f14937826a1452423c66d1dfd0d7e305884706be1c343024933893224ca49ac5990cbd139e27284e708ca197a499c4e52e1a176481649319c0237f43368dfa925f2a4423f492dae1a491c268839e9257141408087be920f21dc04347618a6214b428289068e4328fc04d8f8d0e1a211a200c1c515310f2e0938bf6854b169c8ee8024838b001c3908aa308020f2c52b80d3038a166c3b086cb07e257cc1528157125613ec2798a9b153e54fc9088aa10d661a4c683492b9a02389c3c5d7030a711d8600383cb261e295a390c7370b35100600383cb14ae034c20094f9117d166e003878a8797001c0e189d107962a54149859b09f213ec27995632a322a7454d8a9f14da2a9422f8fc12de21c240dd85030e5a14e22cdc1c3079653241dd43cb800e1e2c0f192df0796464401897d317161b2c003872102be100439b81c31fe22a8c4e88f970a722a84359869319c633b438f87610492123c54d43cb800e100445f83cb0e6e070c55189d101862a6c20687e70fd242e441691112cb24e8455089bb15390f2e20088bf000e2a941e5859a8f175464552472187860fd41f78007154a166e3298401117e1ba4390427d8b0a166a017c27d005d1c3e1bb870e89e323dc3c544a989e612a208ec4f10239203e156880e91cb292cbaa4569a83e043a209c4130ad1234e07788d28b9715ac2e54589852616223b9c1d511c91d3e0eb874e8e3300c438c43b387661dca1d8c3b10525249e9c782aa892f125c149434b86960a4a3ffc1d90d0210621b9c3730ffd1a1e31c8686920b1bcc4824725ad321c921a4c52d0691203e525880e85675084159491fa706115248bcc6500e228c248acc65000e2b4a193c327159d244e0168abe91f3030447c490f9cbe555a486c2ef05e60e0205cc4990171242e2a08b088e472b5c0038c6884df0fac32b826f0e45241e032802492073e34417490180625e640ef93d10279112e2258292913f2bfc44f48ff9b7a380c0768eea91fb22f447e81f480db001c200806d15d123f64698d2891f307a415948f788020f4c1ea828691e314d498e86211185233e0be90fd0632081a45ec8bd119d23be1c282e907051a96352911691d718f426548e9849a0b52472c09900ba0092470c591074923763fc85668fbf33742b3474f8b9e1d3a0fbc24303ed193600382a513960f1c372894f22ba19344f187e50fce1fa43f589db102642e43b488572cb2277c46e89d30fbe22d44e889d92cfe42dc1dd8689022923761fa815f0d960b1c0c484fb13ba54fc4ec4115aa1e1c0c337811491b70ba404840b980b202e4044405980a6016246bcd030a712356256873491a703b468c48bd81de22f2467cb2d1c1103ce07983c728a923367788ebd05723a7210cca0f0431232e3658370918f001c55a48c5800e))) (q (ReplayFast.packedGroup 6 0x15740e1813b1142391421e8313002211a42ee8ff10d9a1b3c92383f90542044c18f8eb51dae0ad47bb42a1800e21344248f7b1eee19bc7bc421f8f5e02fc0608159038600c42d4813b00460cf42c38e4506261f0c50d419f805a15b436b4125806218f400180d902da03040878125092e070c2d4412580620a845258737018201444ce80310542257c16a837d06ea04ec45389591285014639b8390800700c406c863d02da03040878a4b0e6e000c01185a902ca087c7ee838b060a0cc4192846d02e605ec906839d0abe000448f8fc1059e07540288125033d01462cc865d03aa292c837821b06f20abc6f78d3300a237e2157c89b01a60aba167c0bf14961ebc7fa973729c9087e018863d02da030406c8003004616a437884c32556126c90694832f020c942768140833f087c167408b80620136525863d05aa043a001c031149618f439b80d902da043c0018663039205f43c5800702263cf2001c03114960b5410d863d0e6e0ff405f977d018212647db974d03923f342e6816502fa05ec0cf87cd22fe3f741c58d570f820c142368fbb011603846528cc7009a000a0cfc0310dde1c2c23f8a1b067a077c390814081b300c431e816d018202fc056810f1496005401085050202040c906873704fa0db424c917f0e16036407084e681b300c439b81c305aa1bb47db84310932043427380cd0c52491c23284191a1204f413a83752de2067c408842301b2102c3f4882d274e45848958ad881b3275c06c8ac4833f001c016819f0eca223407a84fb18d6477c61e419f8ada001c84b8fd9033e281c0c58a1e8c53173432f85d70c5120be047840086db00c443081010042141413e8a4b0c7a1cdc081810f05aa198c41781c906da023c3c5824b1ed50db6018863d0e6e292c0b6810f05aa030405f8375108a0db43e386de90c300c452587370202040c90683f917be0724417c12b02fa023c3c5c0310cc6212479e45a99bba04ea211cac326762ae21b6c6ab06da055c1d885a686db0b54211836d0d9a1b7c1b383c30b52001c4ce933b12fd16a647d933b11bd108e0ea820d0dbd0b4624385fe858b0fcc39d41a784f212cc87f40bd8e5a1e2a05ac0311dfa108c01880bd006202d46ec80f11ec502f66be803105aa092479d40b5806202d47b780bd1da2069c75782b51eae000415b8e22834f00c405a8f6f28a635f42ed8cf71ec603c40778dd91c4628342d4805d20ba069ca0b815f21760a64b9742c3884623a205ac031016a3bf4162905d1d5e00c416180b4858b00c47b442c380020b0c7ab40b580623bf4018882f1c46108c05a82d1058a3abc1188f3a816b00c414480b490b311b41c5482f8062388c6ec80ed1ec520162718718816b0afc7684027804e00a401880b51b7d09ce923839f2e19051e0999060804f00a40188cd500621bdc39b8027013a28fc021886110b200b40a38f012aa609ca0a3c031028e390a013c03110b2321c0168027021e335441a84c1100a00c4a7340278062009c4178cd51f1923760e1880380621bdc0e481952fa6237401883f30a6214bc401918e920700c466a883491eb00c404d8cd50c09230e0148cd4913300c44da486780623812427c74b0932039a404d3c30d85088e13380e7033645fa110c6592649087e6b98221043e3502110c22304411fce1218afa8b0f163c2c384e30f991f5e77c93771dfd1e0e0008e308e4752cc0e446418c1e1902390c1c501891bf601489268d33090c43346658d421a9c20c46438d323be2311c0311dc918261a18292808301042de87208bfb0c84b6145c19c22381c2848dea861b0c3472141ff807607fa2d6c2790cca4e522c0c4b11e9e19ac7a344b18cde19a47a542998e5a584a013c0271205047e08f818b0531047e08f8a5c826704cc46143ff95522adc3eb8a5c860312cc39a415ba3220c020a5c02d1561048e21195b882232fe4566811118f61acca78812302b6046c2798e63027a417c86281c301f6038ca5441118222052c5fc8acd146a045c08d81e3006207242d684f31caa3cdc65883810d96057c96f8ff119961184b0a90b68297044408d803103860ffc07d411183c613fc5fc8acd00620444622814b038603ec2d687d70636309463481570bd613ec6268ca11ec1056e39f853d17f21a6c5668111109e3112088cbf9159a044463d84b117f22b340888c7b21f63f6443594f10d66078c027803107e21b2c95989570cb257845cc85810b921704391845f0c7e14140ad85388b8317ac8ab411183c604442dc804f0b0217040e445b989fe065420d8c0a8b032b3440785b8822316045fc8acd07860fcc07d916d022228d22c0cbf9184a1b0456681e30062044451a8581022e05349334111838603ec6128acd017648b418d81110f21170627f803102ae0fc464694930732172423388cf0c4200922dcc00717f2023c0f18007039203ec0c3804f265631ec27f85ad181a45fc2c88349125a05543968ff08297001c51a8bf9022e062c2a2814b199a03ea0a5c00717f228d404781e3265631ec27f85ad22fe06440db93cf1f82052a2d6c00700621e0c63845ab943e0f8451b4571804a029e053900689db1a9c35080ab08310dc62d38370895f188c11344ab8a1e3f44bf4444986860dd418142ab87864acc71f40cb8556032c159444783a6075c0874427abb6159a212ced30572) (q (ReplayFast.packedGroup 6 0x1366018969889af00c4acb44ab806239e223fc0310ad111a60188926884700c472b440f806233d21fec0311ecd0f060188f54877f00c47ad43b780623bda1d2c0311ebd0e8e0188e1e874300c47b2439d80623bfa1cdc0311eb10e460188f3c82db00c40b6410f8062043a1bcc0311cb90db60188f2a86c700c477a4361806233ca1adc0311e450d460188cee866700c41d1433180620e82186c0311dbd0c1e0188d7a85ff00c477d42e580623db2167c0311e710ad60188f00855f00c479f42a1806239ca139c0311bad09c60188e8c844700c46bc421f806236fa107c0311ab9082e0188e2083df00c41d241d980620e720cbc0311c2905860188d6e82b700c479941258062390a084c627016903665258002804711843d040038062000c37e80310e6e000c06c870d01fe1c4c25f84c121e2042409286051f1a52cc43c80291df235740db815b004600b20adc0310372204477a41258062230a084c8350386137207fc03101b21c3400180ff0052249c47a80310052249c073887913f103fe018873701b21c34318800301fe00a432f892719aa23d42c985d708ca2f34a8887aa81ff0364386827281b300c408780290005014607f8d0a809b014400180910e261c3402680d9006239cc1868f0081b300c44818926812300c4026810e811700c4577405194961cdc417404d9296000a011c0ef0b81000e39b80028023076430440038062013401880230f9a1bb436e80110006292c02881c9006218f40b680030022008c3e6810f0dde030405f80ad01160d141a1824b03b218a47b5408b806218f43e686dd0dda01443778a4b052603643149799049601860188f6a80a3292c1db80510b362fec0e1811f22522c6a028c0312f3239241bd82fc804700c400880030c7a05b405f870b0116014401181c3109e560c11185cd1f2224f2011c03102121aac18280510c7a022c10d86890022000c0b680ad149604945908061004602440ad8a1f146e4864509415b82b62adc56793411551056e255918103163042011c1d90045018640885ab0a1e12ac40f85570316433c1388c46804700c43858023002218f40b680c1017e292c25386ff00c1049601881090d560c14028863d0116086c385868900460044001816d018202fc52584a70dfe2134092834b067601860b0815b00c216bcb5f40619a0a01840e4415b998e056a0b0c41d02b7088c030c1b722fe09f45ef8060824b001c1ba840b0fd220b49d38f952bbe14f44ef41098062014431e870b0d12008c008800302da02fc0568a4b01b20424426819710760efc111977f032245fa084c109011e275a084c08f156e41045674051806218f4087808b00460044001816d018202fc0568a4b02120494028815b2b2e03662cd88bf17f60f8406c415b852608c4124838106e2169c2998161085a0722028c031024a042431e810f01161a240118011000605b406080bf14961aac048833b049609240e48fa300a21cec3d788a502b501465258051133a250c453934112bd049601881090c7a022c0118011000605b452581d9024a1aac18c81c9018202fc7d1873b0f5e0f04604815b8c024aaa092c6812ed2056c0e44109806218f4045870b00460044001816d018204940ec86c303de20ecbb483bf2bda0dec08484cf22fe3e843318f6a83df00c431e816d01821c2c08780030022008c045812503b21b0c35583192dfe4cc47db8663030609347b54125824a0df419d41259496070c092837b1c7e20bc0cbc031060e394a092c0312b2e20ba030c68100c101965c3800714e1018618183bf0d520c6449740238e6e00c403080110c7a043c52581250062019431e810f02da000c0088061037200041a5833b068a1aa4385863d14960b541fc88b106c20d8c26b87af2f1a30240119343049a0582092c8a905a9048e60e8c210416309a032c01114964592030c0111496459439b80310c7a043c000816d017e030414981590786004400180ad1496070c06c8065070a0e04091824904620d6c1a887610f4248fc3d7846700c1019601881c303720a4c480959700ca20ec9c185b304fa1ffa06cc401038a22fc49d818b17f64a14446888f212e5fa40168e9b034a2fc2032c031038606e448095970e1620ec8bf8061af1a3daa011d73d002e0cd44a68060802300c431e816d0022019401880230d561bc4060863d149614341ce85590746157c2b1872309b24cbc95540658062008c00886a90d56000c17286890de218f4087816d018202fc52583c3000203640ec82ef07361ebc09281c90e6e135c0ac978d05aa5cf426d87ff265e11a410784c300ca156c43b86b9032e4ea4aef419782260c7cbe88782824b070c00880d90de20e6c5258737066503660188011000618f40878a4b067648342af85630e460df4207406188d214e403085e0802300c431e816d0022065c3788a4b07460a4c060801511c20bcc45b81c300621bc4008819707460a4c31e816d0182005447080230d0214148bf8003149640240e48723037a1cdc25e86630a2a1ad42d9858103dd00460118a4b00220724018863d02da0a4c3d78003021e292c06c80310046004437897e5149622da06cd71705a9004601886f1032a0bfa001c031002218f4001816d01b2070c83240118062000c06c863d02da030405f8a4b0e6e04940ac87af043e0cc43e680230b0e) (ReplayFast.packedGroup 6 0xfc9508dc31bc6347416a802900de01a40f38da900ee07742e385db0f3236b422e88310f3a1b9c979418f9496063c0a2873e831f292c56281a1145a01fc5a3818f02be0514635897f0d7a068c8b390d31522043461e818b21865f8c1f0888d111e224484b882d0ed20ed442b91830dc2318c5c88e4503ce0dd418986912a1605fa0d1ca4b028a023c56241a1949601fc0e18b46831f292c03f8b470386292c0a28c1d145a292c50b8c6a828b292c0a2873718d10516525807f168e2b140e18a2d028a4a74633414594962b1403f8b47038628b416f8bf112fe13fc0a28c3d10be065401388bb0f921bdc1f98c1d22ee09ac13485672ac660542498b91102e051c09b84b9058a033406f87f4828f1e1c87e8d3b06321ffc0d384b30b9e015412b4145949613fc562807f168e070c51682df17e225fc69f974f18c6204c64e8e45028a43f4344922f039a22144418c1d0ed6215c0af86cb03123fc40bf8c4d095a13420a2ca4b158a01fc5a381c3145a0b7c5f88d3f18c6391464e84ff12fe04340c78c1d02be1b2c37988b30bba2a1c2568501125901fe525881f0a16319c0a285f118d6445c344874918d213fc562818712fe194431b8c3d18c62dd4a7686f7193a46ec60e80252eee055403f8b90828b292c3a4881f0a16319c27f80d3158a061c0d4897f034249ac8fe81ab035e30f460e814507860b9c01386f70d9657cc2e48399017a0bd41038867028e05f481482d48343292c3a48ac518d215cc2858c6701a6061c3c78793212e42e440c81a30a2e06840568c63021a43f434487050e06154c30e921b0feb05fc18f934a8e93292c2f8873718d5142e52580d3158a142c516853f24c604643c891112381142e52585f118d61cdc52585f118d614f4562856d0a0e061c63490b50d262fc431b8c630ca230f45ba8027183a5ddc8fe83e517221e3c3c9837d03ce3f643b483b510ae45ac2858691021a10c40bf868f861e3eda328c9fd24d518de5258c6916222b122f8c6bd149609845624363a52e4c0a137c0db04dd0c96525800702fe0c942a3836303862762235c6ff149d0d8e0038ad504b22b6432885f084b3001c12c8aab06c61d2455c43639496217cb0e840084b31a4c29e80070d8205348fd976f10d22ae48a7825911750c961928a4b000e27640e18546864b292c2a3914114961bfc39f800702ca13fc4169111302a2714555806502be1b2c1fa8a8706de232c1ba81e327a61fd400c92de82ff292c48a40c794961a3a032ca4b06c605fc52580650de2031c003863715ee065441a845f05aa0c944ad917e864b292c19280c7000e194c16a871b172613e45878f172f121de4510900a80cb292c0638007106a0c9431b8af708d60594032818b05aa0f848ef909b111a425c4178b9309f22c3c8d1912f242e56c2417d6f11f82268431e882f037a511ca6288b8906b292c0638007172a13cc19286510e361f0a417ca4b0c7a001c85b86ef172e22b482147c394960b543318f168c6f292c23581650c6d11ae5258325018e001c4fa86bd0386098457b4363ac9e0c9652580c7000e0c945c98b9b16221cdc5cc43259496031c0038b9b02fe1cdc5cc857306c60c94016948509fa14f43e181c315ee20bc2358064905f292c2bc853d09fa001c5ba8b830d82053c8fe878f0f223f64416875f0a161b4422b92008f87292c0038b99253a27d2192ca4b018e001c39b8b9906c63a6c85b8521026a0c945c388bb03910d8e525800716fe0b7ca5e89f506362e5a0bfca4b05aa292c06380072bfe17fc8d78b90818f031c39b8a7f1496546453940c7949629cc3e18065149e031c1b1951f02fd0d8e52583f505aa0f1c1b147c3949e1f0c52987f9018d1f0e5258a7314fa207c3e18b752c4629b23e1ca4b14e657543e1481f949618da3fcca4b03861a3e45d88ef0d1d1e8e82187a2818f292c39f8a4b0f861b0453e87f900ca5dbc06382d50c451fe652587c30ff2294c3608a73038622ec4e687fb85b209923fcca4b2baa29ca063ca4b018e1f0c1c18a4b14e6575466440c7949629ec53e8a73018e29b41c286950e5e05f446781151131031e53d88a106ee292c53e89cd018e294c3fc885f0e7d1fe65258a7314fa0194061840d14ea1f9c21e90b9274229da063ca4b14e6052484880c714e229fcb12836a8faf084c1078471076d1f3652584f315911f0e5258a6f000e2e0a095c1510256060a04ac4090fca1fa4808882d012a06c23e0ca4b03a6075c00143f794960fda3ddc00109c91e2e0ef8f8b0aad1d2e7f6816c83df1fe40f7458781461d2a018c0310b0d1e0e01887d68ec300c450546438062190a223c031088d1d360188846819700c406540938062024a212c0310849109e018842680eb00c403a4745806223e2392c03113f11c8601888e087b700c41ed46fd80621d32377c0310f991056018841482a700c40a946b1806222220d6c03103590be601882f88a9700c42a5465d8062221a246c0310919172601885c88ab300c42ac42bd80620af2318c03115e5189e01895dc8c1300c48f7460580621c92300c0310f750e2601883888b8300c49064275806209d22d7c031119101de018807683bf00c40ef45a980621d120e3c031038d166e01897d28b0300c4358456980625d622abc0312f310dce018837289db00c47dc42b380620aca26ec0310ff5))))) (q (q (q (ReplayFast.packedGroup 6 0x7d439f87230006511c303404b88be3eec7de90810ab6127c32f85d70b9e1e8480582c90095081e5258fc101ba126439f820708821314ae688790181081e06e84990f5a14142b3827d0c5107e622f8fc10cb61964396872903e60264050921b22fe56f4281850083e71eac34f8503087e10620f6c19507de0ba419841eb8932072e99f801e81fb251403240bd920a078a014c499034a055c04481bf06f600a426780e92b4e3eda014ca4b0932055c6868f131c5a524c62680bd0052099c2c3839f08ce12b431d87af01fa05b20dfca4b0bfe0b547894097949625d2044ca4b003e068404480970b2a2b2204bca4b034202240e189d7003e13ec038809703e62b1a0d2c7310e5606fa04bca4b0342022400f84fb0386275c39b8acd0bd61894b36867713d6069442a408994961cdc0d080550112070c51a408994961cdc0d08055003e02240af81ca8113015452581650e6e068400f85eb022201c427d92c5184a0fd436582232776023202ac089003e015401686e50bd6050a02ac1c31496015404b80890342007c03881ea80ab292c04b81a103da1b2c02a845b044507b6525809701121b940d0801f03da2c4419b8c1e83db292c2b98a2f142610842a085eb0d820434b528bba812f292c04481a103da07e4ba78813003e13ec0f9809704260b5416f85eb258a2fd4610815f07ea1b2c9dd41f9949615cc0c5801f0a8217ac27d81f314623fec4009097217248bc34496b083e702e411141ed9496068400f80710bd613ec1548a31079e32842e985cf248d07ae69f8a2e8343070c0f5800703da274c00f85eb09f6084c1e78843034107b6061801e83d7007c360962f226202220eec3c502b507368c587532261068e2f5801e81131cdc0e681a3000e022400f81c313c207745599191019a2ea427d85292afd077600381c313c222ec16c939f0eea453c49041cd8112068c00387371581068e044801f0346070c0f581cd03b907ae525885f0e6e04420eeca4b0e6e28d20e6c7371496072e2f58071254a30920d1ca4b0e6e3112044ca4b003e02240d18ab70386287c03882df09f617ac9628be51822057c1fa86cb028e192c6d980cd277652c403282e10ecd068e044801f000e070c4ea807109f62ea4294852522860dfc25040898112068c37f815f0d96464442f95f32066071414c8ff10d2a1acc4a441a38112070c00383f3003e068c9a386b922562ea443a979f13a5068e044801f0a82001c0e1864b034617ac736885b10aa201c416847d2316274a0d1c77b10ae39b2044ca4b011243fc32581c3003e068c0a389d68347292c04481c30346007c87f864b0bd613ec33a8855105a15040e58b210efa150c504885f1425072e45a801e8347007c04490ff0c96051e03884fb0bd619d442d885520f2201c416829512d64a24590408994961b2c0e18089113e0e0c04682d51ab5022652583f30a6e463c36486cb0d7214bc0e188bb0b36065437b86ff003e159c24981cd03ba45fc06f8089183e0f5c27b85eb1d1e34b4789408994961bdc0ca88bb038614bc35c86cb0d920fcc29b918f0ace124c0e686c50b361e2413b81eb0c32327c26c801f03460a2c0a3825700ce022443f8b21263659b4517414794961bdc0ca88bb038614bc35c86cb0d920fcc29b918f0ace124c0e686c50b361e2413b81eb0c32327c05184d90702243418b8417028e1714590843103950776525801f2eba0c7c15d8595122d0736525801f0a8203342f18ca1164215ac34986d110fa21a44398433102641e493c81cd22fe5d7418f8917057507365258ac707c628ba0d1ca4b0146007ca99825507020c5c033975d0172051c590931b29a228ba0d0c0650bfe10441e7418f8452002c2d6417f8d121c6203bc6250169007e0c7801f00ee001c56c817f1496007c00395d5155606a403b8ad92a3e588c55c88e50801063e525801f00ee001c56c8547031e2ae439b86f7038622ec56b89d905b20c9412c8ad50b722aac3608264831f007c03b800715b205fc525801f078e151c03b800715b245743f387e9217220b4888965915aa070c4ec89c5302a019455583f5058e056c08a83750d2a07120bfc73715ad0516525964e80ff292c1fc4077aa32007a034c52d0ab634043dd8cda807f45fc2968d0119b600047df401f94962b140c78c670ada0514635807f168e007c5f886bd12a6070c516401f9496063c0a28c6b00fe2d1c562803f02fe035c32b801f063e5de442891150e7e1af4aff8077183a01a48698891187a0ed41f097e30596079c12e80d880ef292c32b80d72ef22144339861d07ce409c4488819076a1354165849304ba000c81081e703da132401487dd0b5d007e525814518d600fc0bf865701ae01fc5a38c6303f2007c95e8c1d10322244034ca4b25a61af463490c321a630f201fca4b007e063c633814518d601fc5a38ac50e7e1af403490d3183a070c8138363145901a6525818f028a31ac5628c3d2fc618f4419921b0b0a07cc05f8279012100fe52581450e7e292c562818f18ce01fc5a381c3145a046463180b708b605146358653099a15b435e92d70a1e1a2401f8e611c8e36847e682d500520a8c737829b104e13b4224403f9496318c0c78c67158a01fc5a381c3145a046405b814518d6194c2b686bd25ae281c21a850f0d2e1a3429f845b060a13f44c0897d2832) (q (ReplayFast.packedGroup 6 0x3ec03680070222013c08d81c908be001c0988b7529260b9c282855b0d3a4cfc0fc852481f3033c07d806d000e034c088804f003e404c27d85eb0a162dd4173869d01f21494014811a819f01b40038089034214940678fc1023613cc06b83a2819f02240368007034214940678673009e044442f82e702be1b2c1fa826d036e06a408d84f306c25c7415e41a98d96217c1fa826d052a5bc406e80df0a0a140c20e865909b6009412f878d075d06860368007019e19cc04484f92002046c1b08294819f070c1a3808900da001c088850b019e558c0f040cf829a01b400381d10a5e13f4981884b0eea1d5421888752986178c44584890236115c2ba8962812b15d4269852a80db293c0368095038603ea04ac0951582547c20b4095882e0f4c0678ab30d9601b40ab8b750802034c849840b0a3e14a43f295df012a2d5434d801f023654fc57440cf80da105c0e195d501f501b60368ab30d8227842a280cf082e0f340a68265227e05acaef82d90fd210043448185a222568c1f640cf882e01b455983cd13c202642018067019d01b60c2806d082e013c0d48a4f07de464437b81a11176166c3fc85c905ea0bcc13585190b4218fc07241a9901e293a036c41703522b041e3806d01f60fd40d082c706a20a54279811a8353105ca8c8280830b03ec036c9e1082e01b48488ac080db105c0d483d313c20524af2828107e21bdc886840b030a1fa41b583312222100417a93df10820434830806c8af7014c01d8087047e1d743114133883210bc09942f989b20be21c1c4f909e62b6a12dc25b0af60192129ca59000e0e0a07ec25301f911ce78684731e2502664a580988193088c06483a28c07180c2f984ad09c6293a301c45509c6293c22a84ac8b2f2124003811286bf10f400f84fb0446032427d83a284e71a4c01640c981de03ac1394099841e165c04c8043098216ec822883d0192026c04f8c91106e138c87b4099841e145c43785970b621c9404c87d712b6007cae6835f036e038a2cbc20f016a190c3c287d9041e043c41c8622814b165c25c80a521ed087e3758718841f083c10980f1043d0cbe19786028f0b084c335839c8ec3084c17f846f076d145e2488761003d078603282370f4a0784214c0070a1e34fc28541e1831610a400385171642046494e81e10ce5145e0c580070a2e2c4419b85fe8a2f001c29286730a2e60543c247a5800e11f458882e6846f001c0e48089070e1e9437b88bb07e6166c0ca823705de0bc42e4826b0c7e136c28c85a1084e36ac56e44ef8e6e215441685ed09de142c99e91b30d1242dc29744ef90aa20b42778b210d265782277c4ef216d21362ae8550908f11a44ad886c908b0c940f394c89077123c00f4835856655742344831a176007a417c07d003d209e14e84ca903f0454109481784f205b2408c5050f411f6e22f801e84db1f6c2d6826d2ec505fe368861d02fd200e2f185eb2e8e007a1c5c511071642ec7be48018c7a293a2c3c587000e298a3fad08b05cd1f7609a81708a1f276c003850e835b06b424647c995ce001c2ce47bb849e0c92316c45f2f1218b23d5c38708fd10ce35e84328daf104426a8b33072d10ce43e86d70866143c08c84348f4f292c46e41239496048a3d2ca4b100503ce52580f281ff292c07f40279496009a391ca4b0e450ffe52583fe823f292c08f411194960442202ca4b08090aae52582aa8177292c05d45ab949616aa3d1ca4b12750cb6525832c818b292c062404f9496013a3ceca4b1219100652584008503292c140432794960c9a1ccca4b07310ef652583bc8f33292c4de4795949622fa3c4ca4b28a90f5e52583d68167292c05944f1949613c21f6ca4b07d908de5258236850f292c143411b9496046a07dca4b01f505a652581688227292c089445b9496116a2beca4b0af90e9e52583a68efb292c3ca410b9496042a214ca4b08511dee525889a8ea7292c4914749949620421b4ca4b06d11cfe5258e3e8e43292c3d2470594961e9a1cbca4b072d1bce52594f08dcf292ca7946c59496402234fca4b13191a5e52588d88d1b292c48441c994960722342ca4b114d19fe5258c268ce7292c61246579496250a31bca4b18e518a65258c6c8c0f292c5f945ff9496307a2f8ca4b1311171e52589848b8b292c56445b9949631d22d7ca4b17e916765258c788b17292c518458794962d2a2a9ca4b1841151e5258c7c8a7f292c611452f949631ea292ca4b18e1143e5258a2e8a17292c51a44f79496284a26aca4b146d13465258ab68993292c4ae44939496304223eca4b187d11765258a1e8893292c4af444794962aa221aca4b158d108652589d6882f292c566441194962b3a1c2ca4b07090fee5258bdc87f3292c50443e3949626721e2ca4b14b90e0e5258b2a8703292c59c437f94962c6a1b1ca4b13d10c965258382863f292c1fd431394962fea182ca4b188d0b9e5258c4484ab34f412a806482670bc4390412d825a04cc3d7874285c3111c260815285ab13fc16990208597079c1ba8344859319fc342833e8577124400f40118b16074c2ce86af00210a665258abd000e310214ac6cb02be4842001c01f09f6000a12cc085003d08a639883a0840f123c71893330f4507d6a8897030e521eac050917e81733f04b7881b7040d000e5258499003e02e40388ca71b0e) (ReplayFast.packedGroup 6 0x1c841b340a5823a027c03e80490b86408c98c82d503a6011402090fd014a40d42f9822f09c61c64153829111fa058c29b8cb10341058e811931900fa0b540d48fee814b4c6402490fd023a027c16a80450082058c38c82a711fa01040f381d32fae016c0524163823a027c2e181d30dda1c342cf81319dde3bac3358ef0823b408c04f8045023a1c4cbec83e8825304c40e3411da04601149a293190b8643f4811807d008a047402081d308aa1a1c19093d2823b074c08e409f80820a1414d829d204601242e182d503a6011404f8a3d0e3213b42b086eb09c6118422a89b10ba24cfc1a7859701e651247a1409fa046011404f411d8e321154271409f84821cdcbec90bb00da165c7a5407da632408c02291c30e5e01f404f823d04824c74247409f808a012416a9319204601f416b90fd03a6027c0c18ba702a200940fa811d038d027e02281d30092170c16a93192046470c397807d21fa0b5c21b822b013e04a40e386a12bd6058c30a86cf03c1058e024931900fa43f416b843707d104a60e381790d4257ac8e180410dd6029c0e294e5004a07bc094827705fa48fc0b141ef8c2a1cb40f0c8930cc9071637581c50e5a52dca2395690b21071637586a1008204a433282770c3243dc0db816385560fdcbda409fa7da027a094c4610d92178204fc17923861cbc11590fd03a6539473780252f82027c38590f6823b1c2c40441078d9214e203ec17d2632470c397807d00ff0904311407d82fa4c6443285c3204601148e1872f03a60104ba3806d00fa0a74775407d8c061c62022c04500fa4c6481191c3010a1cba03ec045007a01fc9268713008201f2054c4ff101205442b8816c80ff011403f874702f643f203fc045007a010403f807d80fa123203fc0450252113a03ec0850f19011601e806708620104022807f02c601f481f85bf027a02a4bc5811d0aae10043d181c50796181c50384f92bf902a69d6816d0c121c64276884c80fb01f403f8045007a01043c6848c80fb13fc0b1829300fe0114a0e803d00ce0104246824903c2120c5b9807d03de1bc427685910ef21a2443286a10ace05b40548277004a041c0e487370f8e13e42878397251654642ff410783ee041c29c8f491e8e175c25841f7a47e07220f7c07f007a01140f0807d02c607bc0b687791cde11e20f7c4ff052607bc0fb80250aa206440e441f789fe07d638580a683df13fc30490fd047215420f0c07f008a00f4228924d2fda27ec2c284ed102d058e03f8045007a01040b18451249a113c358860909fe1bc4bf689fb032715440b6416380fe011401e804102c640fc0c981e1023a0c920f0c03d008a01fc2418163207e064c35487190aba0dd40d18343283248820d1c35706a9064e35484df0679058e03f804509fe2dcc1c786ab0de21bb40b184970792138c0b3c7c70391058e03f838f16e613fc022803d0082047401e804103c2241c19286cd09c50476124848c80ff011401e80410c6618e43a39155090604748b38167062e068c0f0832500fa092425c83b300fe3fc40b1819309fe010431981bb21021c34b2280a708d101fe25981c90a6e01040c9807f038250dc32e41e1802e1bf4124922083470dd40208bd5010e005c32341678e8e455408e803d0d56125c21c83bb0e6e072403687ad009504768aa8483007a1d1c02284310e26059c1498041023a53220b3c06721fa04349e981df08021e8c0e281670c0e2fbc3bb411d8c8e3fc48b185a6808b00f402085c305aa4c648118483023a0a741538291045a011426e87f300fa068c7f887130353289487e41a38a6e010414e82a711fe0a440e981a18e1a07240de80cf1c7a2332022c2a7053a011208ec1a1023a4c640d1870b0ef1068e0d0811d263201049d68e6f279e079cbc541a1a046120c98c803d0b86507411f8a3d03fa1c64197856100ca555c27285ed00da3d1a08ec03d0b864c64a0e811c826318541f4411d808201143f98fe6808b0cbc0f3955711fd01064a580990082047402282b2824b01b4109411d823a027443c8098823b01044a5810f0132011637f811d04864c7c0fb83150f9e011415a90fd076e0494284802d10c60c3208ec94b0c450106020811d0fed01064a5804108d216f404c86990c45047608e8099034207fc2de803b03f61bc44a5804102a604c4169808500fa46ec3918591004a0bbc0f741318262252c0d182fe823b02640d081ff0b7a00ec0fd8131129601040a9914b106e256c17f811d00fa068a0d0c94b0082211a098c94b008204c404c40418f8a02644a58c8701b2130425f80410fc60b4c00f855f0aba336466d846f0fbd04ce2ad82d5098504c63f18846823b164430581328237124400f811b023a11cc6b1411d88de11d46b0411b8922046c00f40cf836a033a08dcf131aca11c478740fb8fc6026207cc5eb079d033e0db81b9085902ee2988a3a80db13cc27c8383000e18a2027ca4f00da001c07c8673019e03ec0c391fd07ca034c3c98857009e007c08e80bb023613ec2f595ab015a0446990921a809f033c07d806d000e03e433981872eee019402781110236117c05d92471f7e1c24396850303e90446036800701f219cc06780fb23fa1e4c42b87691032062405d40f980da001c06780fb022203e4003900109e6195429293130ec62144472818925921fd207cc0f9019e))) (q (ReplayFast.packedGroup 6 0x5aec8fe40f9803e001c9628362818b04d400f85070046000c00380f90d8217ac2a081d121e2145449b8689021a0314368882d03ee1cdc0ae41f7803e150436085eb0d121b4443590b90f9621a48a7804f23fe541cb2183a506220ef439c843a83eb534c0f7c737009d074609a80f90862007c0118003000e116c0e881ef009d07462f581f3266a1e44406888125d647f41de40f9826a007c011800309f603e40e881ef8e6e582c0ae41d18862007c02781d121fa1a240f0c4fb0d8217ac2ca942312161e4442a84571cda192c92391fd0b0d074600f85110bd607cc15782e52c4e0ad207cc135003e008c00190f1126e074400f84fb23fe03e20e8c4fb000e010439b863d0bd6045c7db91a30552167209ac135087a074449b831a83a3008c0e441a9800e143c16f8606826b07bc0e88023026a0fdc37b83c300061b040d4804f03c2053c5d991fd0f2220b4c0a850f03e6034c5d98187000e147436a88030a3601b49cc862883e7001c48d8695018907be0e88023026a0fdc37b80030d8206a403287d503c104d60e881a90046000c09a873f07ca1bdc0f0c0070efa0ef4027810b0ef2466427c85870616378209ac1d10046078435681c9026a1a940f7973f01ce15fc99f8561093e0c020f7c1c909fe07bc22f8fbd0a021cb47c4834a83df001c3bd806d1c4d07860d4804f0046000c0f091fd16220ef20f0c0070f1e1e4485c882d03c2031434a851d058e19bc38141e1a992056a0e8ca4f0353008c0018b730e6e511408b800702ba20b4889981504c601940d491fd0f2e22548138ead0c6d06a6003868d077a0d8c042810b0c0613e43bc8dda82bb1e4444791fd204e0a1a08bc3e707ca0a1a011c0030046013c0ae81170e6e070c00384d507ce4cec0d4801e822f4b14c0a801f111e07448138737000e07bc086811722ce0c4a0aec023009e000c0f0815d204e223c888800726062c820aec737029a05742368041000e0f8c2a3811903de129c05c9563033a044c331859d1096019401a831309e6079c74c41ef800e0f8c31b80b7200213e43e4804b019a03d4492947483c3008c027800703c2070c39b84d483c3000c0ae81c30353409c44888570ed2206438d80070d0a06a42c580b90a1e012c27c8f9a83531dc40c4850e82bb007c0ae83e72675057600f8089258a001c0e184d4804711ac01181650dfe000c044929d2ac600b403281d1066e1e9445d823727a9008e37f8003000e05742358089005a13fc0e1868503521ab4bf981e108ba06543d383f30dee153430285c90d92008a0f0c5210dfe10a20d4c00727aa53241fc88bb08ba0b6c1ad415d8dfe05740d0c089149d057637f8a4f03860574001819d0d82001c2c586850f460684494845c8343000c0ca87a707e622ec2cd86f722ee172428682f104d618fc03283250f1a47b20aec003033a195427981c30f4606841f9823702ba01943c682031d410686003845d07b208a416341479e4e0a62091c62f0e9504863448693009e037e020863d043d0156144829b01b1000e00380df0cfe194c00180550082195c090863d0dce098412980b90aa60cb433180d708f61d8c42884a901ea445403380ad0bc6081a090c003000e037c33f86530cae17fc88780b709f2094c800855308be012c0dd97891bc632bc7e686cf2421000e00180df8e6e0152001c00304a6001c33f83eb01b74cec00f400380aa001c39b867f0ca6048c0e1801f000e13dc0018e6d0bfe216c05b876b0241015600380550bfe13e41eb89a7009d01560d4804f000e036c0e184f701be007c02a81470ca619fa06fc007009e070c27b82df07f6126432b8fc12de2068452781b7037a037c32c865b0e52124cb98850d004e1eba0d4c04f000e036c2a9832d0caa16548cc801f0bfe070c52784f705be0fec0d08493046e019427797c48343001c79385210a7d036e0e4804f0352068412980070cae036c0b1877f1766154c33f85ff0037059cb78800b003607e20d4c1a9003d06beb058790835306841298187000e034c27d8bb3035e56ac2ff8793015a206442b80db0d6e04442a941a184a6061c00383c307d61cfc33f86f701b606a400f80270b2a13ec2e48553038a17fc1eb80b70341071627d80d30a821264ba6864b1cda214442d9011100e1dac0d593ab0a4e02b49a984768353025c003825307d619fc06d873f0dee0f0c32b84f7004e17240b1855302ce17fc1eb80b709f20686b0093aa82cf117c7e096f10e5a544413386590cb607ca0b1c6551231036e12980070bc617ac2f6801f00ca058c2a980db01ce0cb41d14163ae8e0722094c6bd04dd047608e8d1b01da34aa08ec0ef01e23652082ce271bb603ac6bf409f8082138c08e407d813e010403e8845263201241979035047a1d6481182d503a604140b190fd02ce1a840208665085604a20b1d3190092170c04f832f00fa408c16a81d30082219411c8cb10352487c271829f023b10ac38c4105a632012404f832f0eb240d411e8041054e029632180b4813f408c08e80a5147a17cc98c85c30d5616243bc9319014a408c08e8a3d0b86074c02085f30d561624350842b013e012416a8045038e23f405382770aa2058c02d81050049058e98c80a52046047451e85c303a601042f986ab0b121a8404f842b038e09dc20c8619069a0b5402288fd045e120429c873727f6) (q (ReplayFast.packedGroup 6 0x72404580028053000c031802901172dd4527402980c6034c025804f0ae6000c00384490efe0c14014847d016e13e431293ab0eca4bb40f983a680531b2c1bb8157093206941b782ed13421c24401801f09f600a2031c00f0391012e027800f0046001c2c382990ef6018c2dc80890b5e000c00780230b0e061c472804a8113061caa191c90a3e497a031c00f0046161c0c380070d3e013c00184ff0086162c0ab80890366167436583f1073212aca4988cf2b0e2934031891111e102265ba804b8eb61f22021c097001f008c001800701f2003c34f8043053246440e183ef07ba0ba41c681ed21a61be42c58dab01462554135804f001243441b883750d9a4a7403284190b72144c356801e8087008c003800f008618a4025859d0e6e34fc027404b8046001c00781c30b16062c021862901f215dc1f086e90ca66014446909721724e84027876f0b72459c08691828087008c0078007008616e407c80030386162c04487c9009622347ec8a070862022c14c83ef05d2152a045cfd9140e10c484b85770ada13f40c586e92fd209ec3fe4089801e03e401180030e6e217c0a3804e80971f248ef829921a6293a021c023001e03e40018e450db60a64021804f0a420682021ce450db60a6439b86ab0f9242dc1f080da801f03e4001815f001e542c02180410d56012c72287c10c7a2012025c6ab21e2459c09b8a910082057ca85804500962eb421590bb092e563412586fc80971aac878807d22ce04dc09784ff0042057ca85838f035a288c3c68375092e1eb427440438006003c27f8a4f00430a54044400f800603e40e1800f00421b2c156808907ea217c0158fc12de20a54136857b0cb6140c29d808b0f61008600780f90006008405c87c1149d008600f84fb0bd606fc527804121a618f40f38833243603642c280bf04f1003e00180f9038600b42b68007004200ac52790d3001e045c00f400fa1a601040af90bb2b9a54ec2f1843100fa003c0238043009606f432e878d20ba092c165836f0d121ae443e402b82be1b2c156808908be42ecae682951b4a16d4281850125bd008600180f9038600b401083750f1a0234bc5862d02a6042c0278a4f0d261b2c1fa885f052a16b416989490f6605b2010c02b01f2000c010924f0386057c1a5810b149e1b2c04483f50fa6117c0e0822d1b4a0374166864512c9042e01580f9000600849278067038600b4003873721a604a400f810b0dae04642d5933a82530114020845f0c5a012c24487ad058600ec32e4021800603e401581c302be506ca0c97e71f0e00e4043845f0276526c1ba80210a0a4b9c3d08c4d0d8e293c02090d30856079c0c9402b838600aa085c007005a42c423e8a450c6d00ae2af800302be31340948191005604ec00781690112159407c8003149e0104548842b021600b2015c1690112159407c800302be542c09b802b037206dc1dc89352e1900ae52780410d6200aa094c12902d3158c57a41298112293c044801f032a159407c80070082459c016810b0c7a045e36b933b07c216ac599847c821715b400f85eb000e1c6434486a92bf620cc219863681f3000c0e180f902be001c04786cb0e6e0224a9f802d0de604f4359816906f103e600380230b5e070c2c5808f0e6e0b7c02740c587b611fa011d0010045013635e84590bd615048bc92f124b620b436e817e8047133400380f90226198c01184f301ae039c718402381f2001c0018023018a1334331811309e6035c78b87c30cc638c4bde81b72efe34443e3894b149e200413e810b022e01340518dab09b61b1c87241179296351414d823f040d042e19a90d303ce185c06c40f9899a001c07c81c30ef6039c27983a281f3133432a80030d9607240af84f301ae0d841d083a3036e5c72062c595003d008e011804f0e6e001c31b80c502520ef2062c0070c6e008c02780030d7a023c869847d07c223b44478891105a1da41da8857018a070c28740c580060104370806506ea079c34840238dfe293c01180858d2614f40018007010a0ef4aa191710ca2181c2878b7508f9021600180070386143c79381a910be11f2011c655099a000c003802d09fe11ac36584f301ae008c0af85691fe211f422b928f2e9d008e266802d08d6165400f84f309fe19542be8003000e039c1de931302c65d3c2f6847d00ca0fc460486270b225fccb5981a8803714040d34003804607240628003004603e400f802d033a14f427e86c1003615e40a783e52d1e2ecc03291fd0d7e02143c88793105a1d7c40c876910ae115c08591a1009d042e003873700820c4c1cb81e7031203fc247859d13de5bc200dc02d033a14f4360800706fe006c08b8287204e1a2c447889100ca20b43b483b510ae02141be809903ce042c348858708be3f1cba388032a2217d42f986d129c61a2438a410b809e4374195401b800e00b42b68737009e0da400d83bd02161df427c92ed10d6599a0aec80300c9006e003868d0036001c1b4858701ce1dec32a84f30fc103e600180c5005a06743608023000e17ac100859500ca057407c873f07ca045c013837f0b0e04d439b837d03ce0ef41b481e1033e10c4086868e82bb1654062802d0006008ca22813502ba47f43c8882d0a8607ba0aec587077a12640d24135acda07ba07cc4fb058d031609a801f00061b04062802301f2) (ReplayFast.packedGroup 6 0x133c14c8457115613cc8cc80d70caa206c77580d10bc608cc0ae82ba80d713fc03480210532030c8cc865501a207c40ae88a10f29010e26886ff00d201acb0e856b0d2618ac3ca80b901660dd402140b989a201a42a280b70ea62272021c6ff0ad61a4c034961d0f2a453408680b90a0e010c0af86cb07ea00ac05992e70532079cae082eb23320c3c0c780d10f5e05b205cc507008601a4033928b016e0fd405981e706ea0c3c3e98233018902ce034871f00ca1e3489385ed0a4e168c925829908621f6c010801f0f6e338a034c2030112081c0688737009e08240fe80b90406022403480b70052081c0688737009e189427c86772f3e2172034c0b904060224014820701a21cdc027862509f2084410581c30c96000c059867109a2034c428885b07a65474808876b00d21e540d880f72926149c03387db0da61f7448942118d9602e40ab84f9008615740f18da508ae1f6c3698c4d120a244a105c0b902ae080c0448029040e034439b804f0c4a13e495992df078602cc00180d309a219dc034951d10a6216ca4987951fb2201c3b584570fb6509c25086791226019c7e180648413466414c42078172070c0598207041202dc9ee81fc841302e410180890e6e013c0e180b3040e165414c849909f617ac021800309a2588c1e98795301601a41bb8067292604ac04c87dd08ce1ebc48984c50ad6048421891ca840f02e40e180b304060224103829901aa13cc104820b00060f4c268420b8386039c713420981660a6406a84f30e62039c50142078172070c0598737009e1f6c01492470e621cb400184d12baa588c1e980b70f2a055ca49837711ae335cac382350f19080e0fe82030166070c05c4203817260f414c820180523ffa0ffc0250b4e55820fec00309a107ee2df817483f303e429c41f781d2007a0f9c15d0a2907c606b8b3683cb1f6c27241a783ae069a0f0c195058907460c38804838b010420241bf8b3209f20d9c4d9082906b637a82208063010401841ab808219020d4c04111d5069602088a28343061c263419f8082208a0cec0411921064e020887a831701044104189808218ca0c3c0410c7905fe236844c82eb11b4229401f8912007a0b4c48b003d059e222801e82bb10f400f41478882007a09bc483003d020e041801e825f17cc00f41298886007a08cc43f003d045e2fa801e8217121400f40ff890e007a03dc07b003d0206040801e81f3118c00f40e988c2007a06ec2930831001e2ff80071559036e27b800713a5034623e8007157502e622e800713a902de4628492816715241c040ab8b16001c4ee40978aa6001c557409191821352047c8c70cfd02261418304810b171c00388e280d7132400388d080c71a1400388968097079432b404385621122016c5f1000e239a013c0b30821008e10d8214801f05d41c2400380c6000c0ab8023004e0e1c0079449000e1e240478351005a00a462683c100860e6c2e6865f0f52563c7ed84b72dfe04048d840438046009c00780070f120e1ca248a4f0082023c001815706ee0bb4bea8351005a313421580b50cd60b1a016c5970cc60e6a011c027001e008c0038737009e00b42c380430b1601ac3284043804e003c011858707be001cba18b350b7100b603180030d96055c014802d0086007c025803280d707cc139404b80061b2c0ab802d00861cdc027806b2b1e16cc2d885b5009501ae027800709fe1edc4a4891b0de5010e22f82e3242100b600181570e6e013c365804300d654fc908802d0f6e1a4c4a4406b80061b2c39b804f02ae010c32d900f01d2569c025d0f11f6e02d401686250109010e014840f2422007c019c4fb079d00a62f6815c804f009c39b8027000e00a4021804b00660c1400781c90082000c17483b30de2001c1f18a9102ae0ddca76870f238607c41ca8211078600945d986370c7a1bbc419809106722e9a025c023005203443e440438052061c0138023000e00cc2ce8313060a010c2a38041000e1b8c3938637015a1ef2021c00f0006010437886b1190613fc01180070b3a0c4c14980d30bee135464680ab0412027c215841904ee127c251861b004a192c02186370ef202dc27c81c727561e343b6880310ba19d2021c467041201043588293075203fc02c8fbf09861e040fe838b2bd500ce0688029804e003c0038381050e00a4003800f06fe008c2c386f10d1a0104001804306c6012c35e806b190600cc3bc86b101560ef4587842b04ee1e340b68d452e8d01ae89a83aa8097194c00f86bd1cda4f6c42a4029801e0a1c0e480030d7a010417483b31522003c0118587000e1a340ab837729da07c438791c3072a084401283c307561704919933b0ada14f42af888d003e31347ec8ba7013e0ce41944027801e0724014804b009e003c001800702ae009c1c0879501a60224047806b0d96078ca85953f1fe2328400f839f011b17ac10540278052012c027808d009e1dfc06981870006055c149800f000e0c9c36583f103c6009caf985c90c96025c05c801f2a7e484401686b30de6021427c8d128173061c2a085eb1cda214442a9011105a06ac29494fd0da207cc016409782ce007c2f581c4811b0a4c0078003000e0dfc04783f103c6009caf985c90c96196c04583bd02ce007ca5e84fb0bd60eac65083ce8117541cb0b92528053003c00380290702)))) (q (q (ReplayFast.packedGroup 6 0x17bc3cd8d6483c3079c3c6401383ce1e340f3841f0092021c02980890026074c0e481e10b2e198c0178f1684fb4874abd90fc84f712cc52742738de21bdc527426f841a010c78485970fb6491c3a083968007000c3e6426d80060ffa133c0031271098e00183ac84c3000c3cc425f80061d42013c003004d097600185e4847f000c3f642378006187a11ac0030e790836001874883d3000c6a741df80061fc20b7c0030d2d04fe00185c4827b000c223413980062baa08ec0030841040e001841081bf000c1e24079854200d41db4051800a2f24028405b80b60382028c103014a000c02884cb000a047406084010206037c2c78583148204fc03c82490a2d01e6001840103be01e42ab41038006037c09780050802013c34a80d989f60ff2028c00301be0014028812f0802013c34a80d9049613ec7a640518006037c00281030802013c02883e9047e081c27d85eb0d2a3e0a028c5830206205406f81e90266175c2ec853900a243f40ba883b047e090c7f3405182e60142096c8110049040e05280030802037c0818557046609242f582068207000c06f8005023a100409f858f008e01e40ef810302fa5322081c003000a013c200837b027a1a540ae85eb09f63e0a03cc2931f16040c09c814106f604b403c8256827f163c10685db07d208c43c5411d8212013a06fc78d01b3000c002804f08022f2434a82b4801f48fc08e4005800a003c04fc187014900c601880df0b9a027a007c005030e1e3402a81a12436126c078800f047a03640b7866100c103660d4827f02b9003e0c38055034203c40d48005001e05bc0ae80338bd600ca007c00300aa068424e849b01b209e40c39333208606a407885bf0ffe0cc41e1921b04ba1a242008237001e226433780b4801f061c02a81a101e2126c00782930cca05f409e400f830e015490d8737046900160018401030e0a4c002800f00aa090412581a903424ccc06c85b50ab6126c24e80f104f2097c097815d028e1ffc38b84d70cfa04fc69b425f89f60eea007c005001e0914311400f830e0acc007824789f6084a11dd3831ccd003e0018041017e061c1b985b3127a1a2406c825d000a1d142f18401052604bc271800f276a1ad423f87ff0cfa08ec69b813f0d86169ca6484d68477130c2a58499078608de28e886910ea1ee43f78409046d003e0c3866514864ae2002c18700821e343cd8389047602fca3d83730b66001483794c5127a07cc2e985d1001e04c211dc187035240d415940558082015211cce311c5a19a4717423780060a342e242358b2e198c1c8423388460b92117ccdb103a337a040c7db0112486cac4883a80f7020403d41778a6a05dc41d422d99b63c4c9c18732845713e40ec4229afae20ea110c76910ae03d4901867683f31e1405a41ab8932486c31d84c5007a05d208ec7ad0111042e0ae90f080f701ec01240f18ac21c6204ec15503f100be017810b0f1a252c1108289013a03c411a824b1c3619ac6ff82b91bed0276017810b12960a24110878d01de027408e81ab0cd619b415f8ed8835736343378d8a823b08d458e8d59056e354a085c02f10ce03bc04e8d690cd6359c3e282bf1aa903c601780f10cd619b470582211c6903c60178e370cde383c1108e38813b00bc078809d02161d3478e410b8f1a252c11982210512042c3378eb9056e3b6a085cebb056e3b7204ec2c309f613e40d58037023a027451f8ce101fe3c44085828f1cf600d410d85d51d4e0b047848ef106b206043dd411d9d8e043c565811c835708841ce411d856e3a9a078c02f0cd619b407887c5023a08840d5823b144d08864a582a283571f140d5411d8f8a1e3408e81ab857e3b0a08ec7c50baa289a078c0f10f1a0fa42ea88ae81e303c41f4823b115d03c64a58233049a0a2475b82b71db100be27d84f901e2047401780ed044219ac33681ab1bca0b0c6e341ab83561e346e285b1204a23ca0d5c21b0452371407f8117048e370423481ab1b4508a64a58233051609346d782b71b7108860768dc90f1a252c119824d1b62379c33782b71bd20a2c6dd402f800603c408e84f90442366c707878d129608fc10d824d1bde38dc33785a51c7200bc1458930844303c408e866b0cda088471a82c31c19088633684fb01e2047427c82210f1a219a110c21b0442382c07f8247022e381c2348ded035706ac01a4221929608cc145824d12620ae46fa40f181e203bc45e8b190f1a252c335866d1b32365c145823516020ae46c7411d844219ac336822901da234c6908d1f0f1a252c1458235023a0adc68a42298cda19ac6948d311a5e1e344a5828b046a047415c8d248443348c0768d32823b345c0768d26820b0474082421f8392085698e883a8423389c76a82b71d65082e2ec88aa841305d4103c0e91075080e1c3865c81631ca439681b301620cca0fec10f098211a20f8c0f910ee20ea0f2c003005d076600184348363000c200419fabe6010a0c7c60f033d03de00184f081a3076402140c580061d4a022c01f008a20ea061c695103d02e666d8cab01da32da05bc6cb0549022624c81e4808707f40219519011101a608a83fc8087000c034816500860722059c06b0ece215449f97c5019a192c6d9406b905a44444e2404383de13440348043122613fc7c780b702be1b2c1fa802100d63fc41b78a4d2052) (q (ReplayFast.packedGroup 6 0x15426380f10f82126c36f849d24361cdc10386630f1a165c0348249005e3d2a018c187013e00c42e781f88063027c020818702ce02fc3e0803106e616dc0e84031830e0104018822f013e00143e086a3042e1b7c73384e3093606fc30d8277094e1cdc05881b9289900c604f87c1000a0104018906f0dbe079c03a426f81ce097c07b94450b2e198c71440b1870e09ba021c0b1008503ce1c380f2818f031c02141ed83da010a155c3872111047e1c3811e81970e1c0654093870e024a154c42700850a963ce80428543236c021429f9986010a0d9c1b3008509de13b8042853b0be402142998b92010a14ac559008503161c380c4841b0e1c10642938c0a010a102c20500850a3e1a48042851b1804021428790be010a142c3870e7d0a0e1c3976285030e1ca23427f8b36010a13ec581008509e62b4804284eb13b40214273ae62010a136c4d9008509ae37d804284d312ac0214267a97e010a129d0d30085090e5ba804284834644021423b885e010a11bc6f10085066e1c3819a83330664021422d8dee010a0cac195008508ae1c3827884530ccc021422785e2010a112c2f50085085e3548004842b005c13d887683cb17a40f241fb86fa06c20f1c25504b6488c507835324790786007882683b709ac02141a1803219ec2e7874f0c5e068426541d381f611a20e7c7291445071e2ad84c4836b0bec2fc41ad84ea02720b3c16709950686007816c832309a40214147828e0aea0bbccdb19ba19b46704167801e0aca0aac87718b105462b3864f0e565122013d161004d04ae25985e1024b12cc46a40d78a1e02ac04880d707aa5372090c50f233202aa07fc655027d02a60aa8167015103b62d481b081c7546404740dd87a60f34129405b82b2016a06cc0a1002a064407040cf817614e40da8566813b155c1a281b080931a24024409b8b7e07ec4b786ab000901f6329810280df028c034c05301c901262f59423167d00ce0ec9199027d003e007807d006601bc02781b10d2a012406c815c8093013c0d8869500d208ac1fe403380fa170c024800f00de40d43449539006605740279549016a18940ec8115077608f41094033979225bc521803280fb003c03786b30092003c81a806f00fa026c0e493190b8601240ba806f009e06c481a82d503a6293c0f180ed047a090ca64807f107600ac96f80f9019e3fb483181c68137013c0d882410eb21acc16e407f825e081a03ec00f00de013c0d8869500fa17ac27d85c3009205d403782d500fe2f2473383ce80ff13ec87e8f8302e608ea03ec00f00de013c0d8869500fa170c024903505aa074c0ae82590d66070c52781e300fe57ac04d84b3013a03742c8806904d9037602482d503a645fc2b39063093a0094071815111fa08f40c1409b8386074c31a849b0ace131c147809b00265cf40d6809d0e62038c2c8825f0e7e38aa03fc1e30092170c16a81410bfa040449591030ace014424d80dc80fb4c6403e807f02fa43f203fc2d50b8601244b7800f206a01f40378a51047a3e243ed812480fb003c81a807f001e40d42e1804900de013c4b7807d10ca06c4076c695055d01f612c821480df001403e400f83c2003c98c806f0b8601f40f381d30d4a0cbc0328eeb149e17b40368eed0a025dec098408187e6010a03dc8bb008501be007931900fa079c0ed806503921e1c0278a4f0bda01bc45d850f0bce010a009c4b30e5a186a007c1e70092170c16a801300f60204abd827d02ea079c1928315243a010c0e981db00ca0724007815f0bda01bcbeb8941023a02ac8b084f3012204847c1408181fe012403d81e705aa074c0768081053602fc03281c902b217b4beb8eec81031cdc0c381d303b6068490d849b093a03c436f80e900ca07243d085ed00de17442eb82671e9d01be03785ed0a8a04ac2948080825701bc2f684af236d03b607f815d00f6004c02181e70092019402786e50bda03b40a18940824f013c5908261080d03b603786230776058414d9557024e03b40cb40ff83ce1e6c03d81e700ca17bc20f8073060d020611382250db101ee0f3806500f613ec2f7879b079d01ee0f3806500f6170c00982d503a6057409b80ff038605dc0c089f702f604ac04082c90e221064821861105360fa2095c0430d9a041c2eb8237063e200401392471eea458400140818086074c040833f0d061c4420c849b0ace131c05f90888103079c03281d30cfa0c8c3888419063a126c39b85ed098e009c14d9161045a0204001407b8b86012400981e7039e08a41398207107603e429981e700ca17b403d8217025501ee0f381d300f61c4420c849b098e0a6c17f412b83a604ac4a387af004a0a743a1427380ca170c024827284531e6c024822902e20b540e9815d2fae41540aa86c302a205e41818025063a12740d0422985aa0a0a0e7c1e700ca170c16a81d304520a9c14d81cf050209fa141c1732fad0a062e181d320aa167c0fc427f8aca081c41d83e9095a1f6c4f941cf89f6073a139c17500e609f40b04229a0860a74107407ba43a27b2009c1e70f1a004c16a82730502079c03294ed03a60124012807b02aa0b5413f80f9045101ee03d82d109f617bc7894281833202fc13481c78f7e071a009c1e1002609cc0f3804905aa074c13f91bb039206540ac917f0ace12f447e80e500be08a213fc06500e6) (ReplayFast.packedGroup 6 0x488cb9d85db0432283ca28807b06f60722021c01100125e9c00680310012010c00782a70266184c0fb8fb72475010e0068011006202fc0608009000a01d402892c109c2007c170811904f6010a028c011001a01d400480892f1a198c33087290e5a176c2ec81f7002a12f406781c88087016c29d9036801b010c008800907d21304018811b02ee001431a82a70c76030410a8c59010e07ac10d92c1005e0032021c01100120fa4260811b03865624b86802f04be382200ac0fd03020952008c01100a9004eb73970c802300440e180310182004cbc680010e6212647df8bcd09ce288ca268599051d004e00881c30026039c3c6825f002a010c07c80348087002404640158062030400880131952198c39486c30e5a1e340e1828905460a6c05f8009000a1ebc0d985050a725c742ec92ab055604044558661296a057410f955306fa03b2009c011038600c4151829b000a013c05f80ad001212647db843100260334270878d01c2562401a943b09f6095c07a837d0ece06c434a9422802700c414480bf01823efc5e68467002606cc2e6829c8027022427d8fbf0a6614d400881c300620a24009945303020dbc14282108027022427d8fbf0a5a14d45e68011038600c414d80bf044601cc03281cf22fe066c1558101113207ec0c140118062030400881c900263efcb868089179a14cc29684fb02aa00541dc822300e2018a00ac1b90e62288c8bf401380620a8c004806103925e3400880bb0c9600c414482a3017e03040048ca90cc600640ac842d0e76158c2b292ab0862004c3d081f108ae13ec2f58e6d0a82578a008c031054602fc004801100d2039c9e0801500be06dc021923b06c200de27d883a802f0014527401580620a8c02885930b1a160c008803705120a6c05f80c1001200143c6806901ce4f0402d8257002a017c1ba8001002e04ac52740178b1e175c3318ff104fe04ec80c98190685004601880bf018200442c9846500f2491c28285d70f420722008c0310182001400b850509fe01e409d8010802f00c41518fb7017e002402e8079002e03840db9063039e018203cc03101821eb40e4405d80620a8c7db80d920c6073c02ac0310546010e0048060806f00c405f80c1000a07549b08a0d00ba1dcc02d80e10a0a177410c802b149d00d60048259107500c64a58009014a00c400484c1023600dc0c9876112b6084c17f874d00861f6c33387290069010e004801e806b3e3451f40318012029401181a508d2192431840238f06002600480050062008c52783250d9607240af83f5006a41c43cf85d30a4500d6011800900620c9400281c9149e031cabe8035009e0424021800f0f55010e021802300620024002890f064a293c0e480c7006a06d49de810f05024b7a021c009000a293c0118031064a07241fa815f0d9602ec0e08db32706158c3cf85fb098500d6018878c804700d4011803100ca001400485e30f3605f40ef81f3024e098421895e102d221c43ed813f00060354110403583020022011c1c300621e340028031001205f43cd81f3242a013c0c0817900ca030c0d8837700861a4c67180230069010e1d595d5029500d67548d6b19c60874beb8e7c8063001402780090bc6092c018837d06f606c434a851d10d2404406181df245a04f2018c1c90012092c1238009049e0014122824b043604bc08b8a4f00620b84256820f0e4a256c0db90628063026425380788013015401a80090062026400281df013613ec00181eb01121f6c1408169001e05740fe80010f1a010c1ef82610d660efa04dc055001200d40e1811f03be178c1ef80d324d6058cad58793027e02b442b811080ab0eec0188161001203bc311819700020f1c0ad4043800a293c08b8035006202640f587db0e5a05a40ae844b068214040b9979c806b00d43c68622806b00c40048005009e1b942f18a4f006a0eec27984fb0392010c2a28623028604540e688430d12042c0a54043839202ac044802b037a077406d4035877605bc0028a4f09f6000c08b808903d61f6c0e481bb0e5a5e7428040318586188a004c0550b9e00d401883bb09f6002404480190cc218bc65481a10cc6000c11d849b018209fc0e486c304c6130cbc6872d197634da004c055000a00d404d8a4f03320654070800900aa00d4398804281370014527822d0e6208a202ac3bb006a13ec0f58005005e039c13f8a4e806b00c41dd84fb000a075c0ed8191006a026c02a81eb005e039403480e7001203e40e181690b6a057413d81ad0f6e1e8202ac031006a015404dc00f0522132a02ac3bb0b9e00c47f6849903b6197c01a819103ae01540ca827280ab13ec04480e100ba014c02a828b24350156159825120e100d6018819103b6075c1dd84fb01820a2414b81310b9e197c7f680890fb6016c396895b0a7100c61dd8031031e00d44a587d903f100d6018818f09f6132c0ae942f013100c6018894b03a500c6018894b01f6043a018c18b013220a4017400d894e39dc01a8f0c800b010400287c1030e00c402a81e1098e06a4821921b02da126c24e80f1086216fc36f86890d46027c2f1874f0ba21e34115824b025e13ec04d8859266a0034150833b10aa20fc73687350b2d027e0c3803100aa131c078849d243606a404f84fb013617ac004803d1bbe360c07580e51c59027e00281870062))) (q (q (ReplayFast.packedGroup 6 0x3e3c0e486c12a3200bc34981390ff601ea017c545272d006e027806b0bda01942f585e3001a001c00d81c9005e052c2e5914d011e04341168081053e466404b87db003e20ec01e882f052900be0e4800b005e06540218f49063201ec071402f89fe43c47c281c9032a00ba00dc04b009e1a24349814b09fe43c409481c9149e020413f8267007209a40ed801a80d7002c0378071081a019403587e880a3013c02886252196001a037c06f0e6e024400583d5234501be00a800b009e189433b8851219e01bcc00809080df002c00a804f0c4a19dc42e87ef10a642e4037822d2a0e06c40e481ed227e036a037c06f00ca01c610983bb04960f3a037d161043600fc20587e900d60054048882503dd00fe037806500e20e1419281c900ea013c01f80c7149d00fe2f69161104a0054059803e80eb1cdc106825280e301bc038804f0f1a070c0c0817d018603740b881b080e31cdc004406f8f1a3baa036c7db008901a689f87e50fd2433c888806d021a51d4034406da27e1f9486783cd0d820d1c020806902ca1514aef826502d61a2416c83ed036101a639b902703860242030d519007d000600080d680bf00040904033800200ca02ec00106b900b6000802c80b700040424059800205fa022c0010089001e000800680af000441a405580020aa2029c00107790146000825c80930004057404380022da201fc001072d00ee00097cc8073000413c403780025dea01ac0012b0900c6000955a805f0004135402b80024f5a012c0012a95008e0009434803b000493e40198002219200bc00112390056000850e802700040ec4011800254640f783968017002c006c001033a071405a400b800213ec27c806d03b21f6c00681c90a1e004439b804f0a8a002c0d88013000e1b040a6913f079a227413287e90d120b640c2401380021b2c015815f050e3fc403380571239004600084f9094a0762006c00109f201b40e183bd001a0e5c000820103b1003600084f903b21cdc02795d52c46547c00382430361002e34a81148013070c07b4005a94200060048001000a1e343c140058436002c0028001248e119429681eb2e1a126400680312436070c262863b0c6a004c007801d0142028c102917f02a200dc25680f2800b002c00880050386039a002c001005e0012005c0110436000400680090016072400a81eb057620ec08c852d01f2005c0b69043098e029c24d80e5034e00bc11c8597162e361a00bc0110002072410d800b002a07ac00c8009107614b429a82bb0232081c00684bb0ace005c39581bd0b2e00bc58c8d868033000400681b7005e032200bc0310c6a07242b281c12f7a049400b401580020724006803109f6005490d970d248e18ec31a81b7037a14b4232917f0032088c1418071006e0f1c08e401984da08ea00ac5eb09f600040048f811b0601c40f4401180220924000800907220eec33682ce80230004011400b80020034018800903c21e0a000c00b0002006400a800100120aec0ae8010802b00040048015028d006627d8004802b13ec000800b000b003406440018002006433d800d0012001400a803b007a00e409185150bb21abc00f97a70eae027200ac0010cc60034004801509fe1cb443b802502ba132c0fb862e804b082c0124015800200646548663001a00c400480150996071c31a862f0966176400f802593ee055200ac00b000200646548663001a00c40078175024604dc2eb978d0e52005401a8051001a1414012882f0f1a02e201ac0010cf6198c00c80050d5e002c0068031093a0a6426380510abe5c8c145979719c60f7c1e38368802b02ec067849d0f41002e00080190cf6003400280e70386479c00a806900a6316424e84c502ba1abc00540158002479c00680e70376198c0188015001e004409184ff0bb2041a008c00100320034018800f0022048a00ac0090a2d004600482088017003407381c300d201bc029857b001611a4bb381ac800300340188499098a003c0088015007e080c0008034807f003424c84c50062486c01e80590862187404484fb035631640bd804921f900d600a800d09321314018921b002200f402c800f0c6a138410187b50f1a5d9c10d803f0cbe08342c985d7006e010c01a9431039100fe270800d0932131490d87290e5a00fc0708043038606dc20d83b0807f00c431d801d0142140428187be802b003490d801100b21264262803d006200fc270800f00120154398870500022c4c00a4055801a12642628031243618ec01e80590c6a0014136827b0086064414c94310aba01464fb81c8808704b4070403f806218d431d8bcd12660814398829c80230014008865b149d00de0068009094e13ec7b98ddb1daa079474a40118062003490d86350cbe00441458005039e010c0e4802b04fe031401b8413020900de00484e1036e00dc01f40438062003490d86350cbe073c008828b0f1a1264262800f0012070c40187310e5a010c02882571f9e08645078711211a0d94af5850305da0bdc02381ff028245fc050835e80a30dec14283c0808700c431a863b001209b406887110ffe089411382190362095c0be8232802300c40068499098a003c90d863b0012054c38884ad0a0645fc065819504aa096c0e48219141e0deca28400d80620024008800d0086046c00784c103fa024c12a825b03c6) (ReplayFast.packedGroup 5 0xe4c0d18f4a802b0f841f382410279004e325800b028a004c44888570023001c88a959b0021004e00386bd0c961c6c38e902723be48cc36e813d01ee07b412081950362007487b937d164100462f1806c800b000400980150b76005c008801b000a016402390fc803700b400080fe802f005400b800b0b76008c0278f810bd600b40008032802b005402780110002006a00bc017015a178c00a861d009e0044003800109f219dc429880b096a10c400dd0f1047d005e01d860f006e09141258468802b005c00d8065002a16c4122824b00ad0056008800709f23e0c000801b00ca013c00a8249006617ac418401b8022006c2f682e48037086c01b4017804a005600882b48027013c03b80128023004402780070c4a005401580b4802b000402780070c4a15bc344837506fa04f42aa811c80231a24006c04f00ca001c2f6851d0c4a13e48e94007800e004a000c011009e1cdc00081c311ee003400384f9000200541bd826f288a00a47b9824b1e05005600384f90775004600386250dfe003405a8011036200ac0458695056a0abc01a82310849004600384f9001a00041be83ba800f018400b80530022005400096232baa06c41218006802f070c00040158002070ca8f8052801b00540068010802b0054006804e802b13e400081c300ca00fc00585ed08161fa43f5882d10ae578433b86890c3a1cdc0138274801b01942f68001001600fc20587e90fd620b442b95e10cee1a2434a86930c4a06c488b801680030054027800d003601ac2f185eb00da000200ac01b001a024400a823524a6465cc00402d8b76183401181ca801b006c031806b0bc6002c00685eb0bda019439b804f039200b4040822d00f60a6402f87db107620bc04180b7052a036c15283cd1e8100b600d87370c9a013a00dc06b0bc617ac00d806d005a1bfc0088737001600bc8b0820d08121f9401c8457008900e63e488130b2e43a2017c7370392094c03480e2805b006c37f80110e6e06c48ea802d2a3204e2016c01b0e6e01ac2f584ff005a4f4c35386a1005e53240d186c50fb603a4005800d0b2e198c7bb81c9041a0654149402f80160eea016c1b100d617b4032800b081a084c1dd87e9047a20b48888899021a48e41b6830904e1006e03585ed00ca002c027801b0362587406183bb081a08f43f387e921721aeca83810d002e43f483086811131006e027801b0c4a00b402d802f00a2001c0a686c1031a014c01c976f1f4e005a01cc07b05b23afa017c06b0bda0194005802e803701ac2f680650016006c017c3750775006e027801b0dca10343f387e921724e843838007302a012200dc04f0036)) (q (ReplayFast.packedGroup 4 0x472005c009020607bc00386ff0c4a001401987db09f23d24775802d0f1a007c1268168800704f4001800b009e001c2b786250d82115c06f814f0af2003409f87db0a8217ac962966d023a2c840078012801b13340194003801a002c0038003000a013c3128f490062000c07f862f1e95003600380110016013c312813d0012040c360816f09f200342a085eb258a047400791d30da1003602781c9001a003e3448695222e06c2006c007005213e4027856f0c4a00140068259106205a403f8117086200b425694f71f0a003c00c80a903050046003800b009e15bc09e86c116420984b3681c9005221f4218801102d1004e368886910d620ac85c854f0e01004612c800c8017002439b810280131c6c005811d0012001c27c800b023a1af48d18a15005204fa005c0070e36002c0088113027e125400984570a5a43a440c8891002a01042a286bd29aa4a8c97e82370a9e0f0c04a8299029201540ca80de802b4a9c0274013800e1514008813f092a1c6c089800b02de293c0268045002600540c487d10741005636e85e30d7a1c6434491a90da1004e00385e30d7a15141e884eb10d2187437086d100ca1a24097811710090046009871b00fa002c68881650392293c35e801110a2433c38e902723be48cc36e813d032a0f0c00a8567051a) (ReplayFast.packedGroup 3 0x1000e00240818003001613d4002811d001a1cdc0cf804f2cda2c8427f8e89027e008406f81af178d003600380090206002c325800d03ea04fa006c0090206196432d80070012040c005800d000e1cdc02e804f0c4a3a3c6678e66800b001c0048103000a18940f74005800e002c2f585410006055c27a8009020605bc0ef800f08ae14b439b804f000a59b45908621002200cc23380d316da19dc033807310a223c40329011014e49ac13e40118e6e0014365872b017a177cac3400f800e000c0ab800b0012040c3658ff1001b04d459040038016000c09e81c3258a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42255 : (runProg 6 (evenMask 217) (s42255,get4 s42255 0) p42255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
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
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h23 h28 h30 h56 h60 h64 h78 h80 h87 h112 h120 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u24 := (R u56 (R u23 (R u8 Z1211 8) 23) 56)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u110 := (R u128 (R u112 (R u80 Z2477 80) 112) 128)
  have u108 := (R u128 (R u112 (R u80 Z2480 80) 112) 128)
  have u104 := (R u128 (R u112 (R u80 Z2481 80) 112) 128)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s42255 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3653,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z936,Z4960,Z936,Z936⟩,⟨Z1625,Z5623,Z1625,Z1625⟩,⟨(R (R Z2680 u120 120) u124 124),Z7104,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z182,Z3876,Z182,Z182⟩,⟨Z1105,(R Z5089 u78 78),Z1105,Z1105⟩,⟨Z1866,Z5789,Z1866,Z1866⟩,⟨(R u113 Z2928 113),Z7440,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4194,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1305,Z5207,Z1305,Z1305⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6606 u104 104),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3179 u64 64),(R (R Z7658 u24 24) u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u80 Z608 80),Z4555,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1462 u124 124),Z5346,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2505 49),(R Z6863 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3451,(R Z7834 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,Z5003,Z999,Z999⟩,⟨(R u128 (R u80 Z1670 80) 128),Z5665,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u56 Z2738 56),(R Z7140 u30 30),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u65 Z231 65),Z4076,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1136,(R Z5121 u78 78),Z1136,Z1136⟩,⟨(R u109 Z1931 109),(R Z5990 u28 28),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2978,(R (R Z7506 u24 24) u104 104),Z2978,Z2978⟩⟩,⟨⟨Z477,Z4250,Z477,Z477⟩,⟨Z1341,Z5240,Z1341,Z1341⟩,⟨(R u43 Z2216 43),Z6727,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3235 u64 64),(R Z7683 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4599,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1515,Z5391,Z1515,Z1515⟩,⟨Z2522,(R Z6911 u104 104),Z2522,Z2522⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1028,Z5030,Z1028,Z1028⟩,⟨Z1770,Z5710,Z1770,Z1770⟩,⟨(R Z2782 u120 120),(R (R Z7228 u24 24) u28 28),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z292,(R Z4126 u78 78),Z292,Z292⟩,⟨(R u23 Z1165 23),(R Z5146 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1988,(R Z6198 u30 30),Z1988,Z1988⟩,⟨(R u60 (R u43 Z3009 43) 60),(R (R Z7572 u24 24) u104 104),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R Z510 u78 78),Z4472,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1357,Z5262,Z1357,Z1357⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6783 u28 28),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3317,(R (R Z7742 u28 28) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z776 u111 111),Z4686,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1571 u78 78),Z5464,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2557 113),(R Z6975 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1056 23),(R Z5065 u78 78),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨(R u107 Z1818 107),Z5742,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7280 u104 104),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4156 u78 78),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1275,(R Z5171 u78 78),Z1275,Z1275⟩,⟨Z2041,(R Z6482 u24 24),Z2041,Z2041⟩,⟨(R u45 Z3111 45),(R Z7635 u24 24),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u107 Z558 107),Z4516,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1397,Z5292,Z1397,Z1397⟩,⟨(R u109 Z2325 109),(R Z6822 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3375,(R (R Z7782 u30 30) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z906,(R Z4919 u78 78),Z906,Z906⟩,⟨(R u23 Z1587 23),Z5592,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨Z2626,(R Z7023 u104 104),Z2626,Z2626⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,Z4981,Z960,Z960⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5631,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2708 113),(R (R Z7112 u24 24) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3880,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1124,(R Z5093 u78 78),Z1124,Z1124⟩,⟨(R (R Z1884 u104 104) u108 108),Z5801,(R (R Z1884 u104 104) u108 108),(R (R Z1884 u104 104) u108 108)⟩,⟨Z2946,(R Z7449 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z449 65),Z4214,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1316,Z5212,Z1316,Z1316⟩,⟨Z2175,(R Z6630 u104 104),Z2175,Z2175⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7664 u24 24),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z627 45),Z4559,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1487 u30 30),Z5364,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u113 Z2509 113),(R Z6872 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1016,Z5010,Z1016,Z1016⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5674,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u56 Z2750 56),Z7149,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z239 65),Z4084,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1141,(R Z5128 u78 78),Z1141,Z1141⟩,⟨Z1950,Z6050,Z1950,Z1950⟩,⟨Z2990,(R Z7510 u24 24),Z2990,Z2990⟩⟩,⟨⟨Z484,Z4276,Z484,Z484⟩,⟨Z1345,Z5247,Z1345,Z1345⟩,⟨(R u43 Z2224 43),(R Z6736 u24 24),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 Z3239 128),(R Z7697 u30 30),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z724,Z4625,Z724,Z724⟩,⟨Z1546,Z5441,Z1546,Z1546⟩,⟨(R u49 Z2529 49),(R Z6940 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,Z5040,Z1032,Z1032⟩,⟨Z1775,Z5717,Z1775,Z1775⟩,⟨(R Z2786 u120 120),(R Z7239 u30 30),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4140 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R u23 Z1171 23) u24 24),(R Z5150 u78 78),(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨(R Z1994 u110 110),(R Z6402 u24 24),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u107 Z3042 107),(R (R Z7588 u28 28) u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z519 43),Z4484,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1371,Z5269,Z1371,Z1371⟩,⟨(R u45 Z2300 45),(R Z6794 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3325,(R (R Z7755 u28 28) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u78 78) 80),Z4732,(R u80 (R (R Z824 u72 72) u78 78) 80),(R u80 (R (R Z824 u72 72) u78 78) 80)⟩,⟨Z1575,Z5471,Z1575,Z1575⟩,⟨(R u49 Z2579 49),(R Z6979 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3561⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3858,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1076,(R Z5072 u78 78),Z1076,Z1076⟩,⟨(R u107 Z1830 107),Z5759,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u56 Z2841 56),Z7400,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z4160 u78 78),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1281,(R Z5181 u78 78),Z1281,Z1281⟩,⟨(R (R Z2047 u104 104) u111 111),(R Z6538 u28 28),(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,⟨(R u45 Z3121 45),(R (R Z7645 u24 24) u28 28),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z587 u16 16),Z4529,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1408,Z5302,Z1408,Z1408⟩,⟨(R u45 Z2334 45),(R Z6826 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3395,(R Z7787 u30 30),Z3395,Z3395⟩⟩,⟨⟨Z921,Z4927,Z921,Z921⟩,⟨Z1591,Z5601,Z1591,Z1591⟩,⟨(R u56 Z2640 56),Z7031,(R u56 Z2640 56),(R u56 Z2640 56)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,Z4991,Z982,Z982⟩,⟨(R u80 Z1659 80),Z5653,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2718 113),(R Z7116 u24 24),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z194,Z3884,Z194,Z194⟩,⟨Z1128,(R Z5100 u78 78),Z1128,Z1128⟩,⟨(R (R Z1889 u104 104) u108 108),Z5822,(R (R Z1889 u104 104) u108 108),(R (R Z1889 u104 104) u108 108)⟩,⟨(R u60 Z2957 60),(R Z7457 u30 30),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z463,Z4228,Z463,Z463⟩,⟨(R (R Z1333 u28 28) u30 30),Z5216,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨Z2201,(R Z6662 u104 104),Z2201,Z2201⟩,⟨Z3189,(R Z7670 u24 24),Z3189,Z3189⟩⟩,⟨⟨(R u109 Z657 109),Z4565,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1493,Z5373,Z1493,Z1493⟩,⟨(R u113 Z2513 113),Z6888,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1020,Z5014,Z1020,Z1020⟩,⟨Z1731,Z5685,Z1731,Z1731⟩,⟨Z2768,(R Z7160 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u8 Z251 8),Z4098,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1146,(R Z5132 u78 78),Z1146,Z1146⟩,⟨Z1964,Z6085,Z1964,Z1964⟩,⟨(R Z2994 u124 124),(R Z7537 u30 30),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z499,Z4364,Z499,Z499⟩,⟨Z1349,Z5251,Z1349,Z1349⟩,⟨(R u107 Z2234 107),Z6744,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 Z3246 128),(R Z7718 u104 104),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4644,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1552,Z5446,Z1552,Z1552⟩,⟨(R u113 Z2549 113),Z6956,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1036,Z5056,Z1036,Z1036⟩,⟨Z1780,Z5724,Z1780,Z1780⟩,⟨(R u56 Z2795 56),(R Z7255 u28 28),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u23 (R u8 Z306 8) 23),(R Z4145 u78 78),(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5157 u78 78),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2017,Z6434,Z2017,Z2017⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7601 u30 30),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4491,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1387,Z5276,Z1387,Z1387⟩,⟨(R u45 Z2308 45),Z6802,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3335,(R Z7763 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4908 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1579,Z5487,Z1579,Z1579⟩,⟨(R u113 Z2603 113),(R Z6997 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3862,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1089 u87 87),(R Z5077 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1850,Z5766,Z1850,Z1850⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7424 u24 24) u28 28),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4167 u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1287,Z5195,Z1287,Z1287⟩,⟨(R u8 Z2056 8),(R Z6574 u30 30),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u109 Z3141 109),(R (R Z7649 u24 24) u28 28),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4545,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1412,Z5317,Z1412,Z1412⟩,⟨(R u45 Z2338 45),(R (R Z6842 u28 28) u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3417,(R Z7794 u30 30),Z3417,Z3417⟩⟩,⟨⟨Z926,Z4937,Z926,Z926⟩,⟨Z1611,Z5608,Z1611,Z1611⟩,⟨(R u60 Z2648 60),(R Z7083 u24 24),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z988 u87 87),Z4996,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u80 Z1663 80),Z5661,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u113 Z2726 113),(R Z7133 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4052 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1132,(R Z5117 u78 78),Z1132,Z1132⟩,⟨(R u109 Z1918 109),Z5841,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 Z2961 60),(R Z7476 u104 104),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z472,Z4232,Z472,Z472⟩,⟨Z1337,Z5236,Z1337,Z1337⟩,⟨(R Z2205 u108 108),(R Z6719 u24 24),(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R Z3209 u110 110),(R (R Z7676 u24 24) u104 104),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u109 Z664 109),Z4582,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1503,Z5380,Z1503,Z1503⟩,⟨(R u113 Z2517 113),Z6897,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1024,Z5022,Z1024,Z1024⟩,⟨Z1755,Z5696,Z1755,Z1755⟩,⟨Z2778,Z7167,Z2778,Z2778⟩⟩,⟨⟨(R u8 Z263 8),Z4120,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u23 Z1161 23),(R Z5139 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1969,(R Z6134 u30 30),Z1969,Z1969⟩,⟨Z2999,Z7558,Z2999,Z2999⟩⟩,⟨⟨(R Z506 u78 78),Z4432,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1353,Z5258,Z1353,Z1353⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),Z6762,(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,⟨(R u128 Z3294 128),(R (R Z7736 u28 28) u30 30),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R u80 Z753 80),Z4652,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R Z1566 u78 78),Z5454,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u113 Z2553 113),Z6966,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1040,(R Z5061 u78 78),Z1040,Z1040⟩,⟨(R u43 Z1789 43),Z5731,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2827,(R Z7261 u30 30),Z2827,Z2827⟩⟩,⟨⟨(R u23 Z316 23),(R Z4150 u78 78),(R u23 Z316 23),(R u23 Z316 23)⟩,⟨Z1254,(R Z5164 u78 78),Z1254,Z1254⟩,⟨Z2022,(R Z6466 u24 24),Z2022,Z2022⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z7623,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4509,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1392,Z5285,Z1392,Z1392⟩,⟨(R u45 Z2312 45),Z6815,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3352,(R Z7773 u30 30),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4912 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u23 Z1583 23),Z5508,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u113 Z2613 113),(R Z7005 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3579⟩⟩,⟨⟨⟨Z175,Z3868,Z175,Z175⟩,⟨(R Z1094 u87 87),(R Z5081 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1859,Z5773,Z1859,Z1859⟩,⟨Z2893,(R Z7429 u24 24),Z2893,Z2893⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z4185 u78 78),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1299,Z5199,Z1299,Z1299⟩,⟨(R u56 (R u8 Z2065 8) 56),(R Z6593 u30 30),(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,⟨(R u109 Z3150 109),(R (R (R Z7654 u24 24) u30 30) u104 104),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u80 Z597 80),Z4550,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1445,Z5321,Z1445,Z1445⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6850 u30 30) u104 104),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3434,Z7809,Z3434,Z3434⟩⟩,⟨⟨Z931,Z4953,Z931,Z931⟩,⟨(R Z1620 u87 87),Z5615,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7092,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3654,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u23 Z941 23),Z4964,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R (R (R (R Z1646 u16 16) u24 24) u28 28) u30 30),Z5624,(R (R (R (R Z1646 u16 16) u24 24) u28 28) u30 30),(R (R (R (R Z1646 u16 16) u24 24) u28 28) u30 30)⟩,⟨Z2681,(R (R Z7108 u24 24) u28 28),Z2681,Z2681⟩⟩,⟨⟨Z183,Z3877,Z183,Z183⟩,⟨Z1114,(R Z5090 u78 78),Z1114,Z1114⟩,⟨Z1867,Z5790,Z1867,Z1867⟩,⟨(R u113 Z2934 113),(R (R Z7444 u28 28) u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4196,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1306,Z5209,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6610,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7661 u24 24) u104 104),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z615 u108 108),Z4556,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1464 u124 124),Z5353,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u113 Z2506 113),(R Z6869 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3452,(R Z7835 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1005,Z5004,Z1005,Z1005⟩,⟨(R u128 (R u80 Z1671 80) 128),Z5666,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u56 Z2745 56),(R Z7141 u30 30),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u65 Z232 65),Z4078,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1137,(R Z5125 u78 78),Z1137,Z1137⟩,⟨(R u109 Z1936 109),(R Z5994 u30 30),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2979,(R Z7507 u24 24),Z2979,Z2979⟩⟩,⟨⟨Z478,Z4252,Z478,Z478⟩,⟨Z1342,Z5241,Z1342,Z1342⟩,⟨(R u43 Z2218 43),Z6728,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z3236 u64 64),(R (R Z7688 u28 28) u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4600,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1516,Z5406,Z1516,Z1516⟩,⟨(R u49 Z2525 49),(R Z6934 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1029,Z5034,Z1029,Z1029⟩,⟨Z1771,Z5711,Z1771,Z1771⟩,⟨(R Z2783 u120 120),(R (R Z7229 u24 24) u30 30),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4130 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u23 Z1166 23),(R Z5147 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R (R Z1990 u104 104) u110 110),(R Z6210 u104 104),(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,⟨(R u43 Z3018 43),(R Z7573 u24 24),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z511 u78 78),Z4474,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1358,Z5266,Z1358,Z1358⟩,⟨(R u43 Z2251 43),(R Z6787 u104 104),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3318,(R Z7745 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u112 (R u80 Z810 80) 112),Z4687,(R u112 (R u80 Z810 80) 112),(R u112 (R u80 Z810 80) 112)⟩,⟨Z1572,Z5465,Z1572,Z1572⟩,⟨(R u113 Z2558 113),(R (R Z6976 u24 24) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3848,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1057 23),(R Z5066 u78 78),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u107 Z1819 107),Z5753,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7281 u104 104),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4157 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1276,(R Z5172 u78 78),Z1276,Z1276⟩,⟨(R (R Z2043 u104 104) u111 111),(R Z6486 u24 24),(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,⟨(R u45 Z3113 45),(R Z7639 u24 24),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z559,Z4518,Z559,Z559⟩,⟨Z1399,Z5296,Z1399,Z1399⟩,⟨(R u109 Z2326 109),(R (R Z6823 u24 24) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3392,(R (R Z7783 u30 30) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z907,(R Z4920 u78 78),Z907,Z907⟩,⟨Z1588,Z5597,Z1588,Z1588⟩,⟨Z2628,(R Z7024 u104 104),Z2628,Z2628⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,Z4985,Z970,Z970⟩,⟨(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),Z5632,(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2712 113),(R Z7113 u24 24),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3881,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1125,(R Z5094 u78 78),Z1125,Z1125⟩,⟨(R (R Z1885 u104 104) u108 108),Z5805,(R (R Z1885 u104 104) u108 108),(R (R Z1885 u104 104) u108 108)⟩,⟨(R u60 Z2947 60),(R Z7453 u30 30),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z455,Z4216,Z455,Z455⟩,⟨Z1317,Z5213,Z1317,Z1317⟩,⟨Z2176,Z6638,Z2176,Z2176⟩,⟨(R u128 Z3185 128),(R Z7665 u24 24),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R u45 Z628 45),Z4560,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1488 u30 30),Z5367,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u113 Z2510 113),Z6875,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1017,Z5011,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5678,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2752,Z7150,Z2752,Z2752⟩⟩,⟨⟨Z244,Z4088,Z244,Z244⟩,⟨Z1142,(R Z5129 u78 78),Z1142,Z1142⟩,⟨Z1956,(R Z6054 u24 24),Z1956,Z1956⟩,⟨Z2991,(R Z7526 u28 28),Z2991,Z2991⟩⟩,⟨⟨Z488,Z4330,Z488,Z488⟩,⟨Z1346,Z5248,Z1346,Z1346⟩,⟨(R u43 Z2225 43),Z6740,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u128 Z3241 128),(R (R Z7699 u30 30) u104 104),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4626,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1547,Z5442,Z1547,Z1547⟩,⟨(R u49 Z2530 49),(R Z6947 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3510⟩⟩,⟨⟨⟨Z87,Z3813,Z87,Z87⟩,⟨Z1033,Z5041,Z1033,Z1033⟩,⟨Z1776,Z5718,Z1776,Z1776⟩,⟨Z2787,(R (R Z7248 u28 28) u30 30),Z2787,Z2787⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4141 u78 78),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R (R u23 Z1172 23) u24 24),(R Z5151 u78 78),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨(R (R Z1995 u104 104) u110 110),(R Z6410 u28 28),(R (R Z1995 u104 104) u110 110),(R (R Z1995 u104 104) u110 110)⟩,⟨(R u107 Z3044 107),(R Z7593 u28 28),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z521 43),Z4488,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1383 u28 28),Z5270,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2301 45),Z6795,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3326,(R (R Z7756 u28 28) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4904 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1576,Z5472,Z1576,Z1576⟩,⟨(R u49 Z2591 49),(R Z6986 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3564⟩⟩,⟨⟨⟨Z151,Z3859,Z151,Z151⟩,⟨Z1077,(R Z5073 u78 78),Z1077,Z1077⟩,⟨Z1833,Z5760,Z1833,Z1833⟩,⟨(R u56 Z2843 56),(R Z7401 u28 28),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4162 u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1283,(R Z5182 u78 78),Z1283,Z1283⟩,⟨(R u56 Z2052 56),(R (R Z6546 u28 28) u104 104),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u109 Z3134 109),(R (R (R Z7646 u24 24) u28 28) u104 104),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4530,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1409,Z5314,Z1409,Z1409⟩,⟨(R u45 Z2335 45),(R Z6827 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3397,(R Z7788 u30 30),Z3397,Z3397⟩⟩,⟨⟨Z922,Z4931,Z922,Z922⟩,⟨(R u23 Z1592 23),Z5602,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7041 u24 24),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z983 u87 87),Z4992,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u128 Z1660 128),Z5654,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2719 113),(R Z7119 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3885,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,(R Z5101 u78 78),Z1129,Z1129⟩,⟨Z1890,Z5826,Z1890,Z1890⟩,⟨(R u60 Z2958 60),(R Z7459 u30 30),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z465,Z4229,Z465,Z465⟩,⟨Z1334,Z5220,Z1334,Z1334⟩,⟨(R (R Z2202 u108 108) u110 110),(R Z6666 u104 104),(R (R Z2202 u108 108) u110 110),(R (R Z2202 u108 108) u110 110)⟩,⟨(R u128 Z3195 128),(R (R Z7673 u24 24) u104 104),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u109 Z659 109),Z4566,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1495,Z5374,Z1495,Z1495⟩,⟨(R u113 Z2514 113),(R Z6889 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1021,Z5015,Z1021,Z1021⟩,⟨Z1742,Z5686,Z1742,Z1742⟩,⟨Z2769,(R Z7161 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R u8 Z258 8),Z4100,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1147,(R Z5136 u78 78),Z1147,Z1147⟩,⟨Z1965,Z6086,Z1965,Z1965⟩,⟨(R Z2995 u124 124),(R Z7540 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z500,Z4366,Z500,Z500⟩,⟨Z1350,Z5252,Z1350,Z1350⟩,⟨(R u107 Z2238 107),Z6745,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3252,(R (R Z7733 u28 28) u30 30),Z3252,Z3252⟩⟩,⟨⟨Z750,Z4648,Z750,Z750⟩,⟨Z1554,Z5447,Z1554,Z1554⟩,⟨(R u113 Z2550 113),(R Z6961 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1037,(R Z5057 u78 78),Z1037,Z1037⟩,⟨Z1781,Z5725,Z1781,Z1781⟩,⟨(R u56 (R u23 Z2796 23) 56),(R Z7257 u30 30),(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),(R Z4146 u78 78),(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u120 120),(R Z5158 u78 78),(R (R (R Z1251 u72 72) u87 87) u120 120),(R (R (R Z1251 u72 72) u87 87) u120 120)⟩,⟨Z2018,(R (R Z6454 u24 24) u28 28),Z2018,Z2018⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z7603 u30 30),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4492,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1388,Z5279,Z1388,Z1388⟩,⟨(R u45 Z2309 45),Z6803,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3337,(R (R Z7770 u30 30) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4909 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u23 Z1580 23),Z5493,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2604 113),(R Z6998 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3863,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1090 u87 87),(R Z5078 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1853,Z5767,Z1853,Z1853⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7425 u24 24) u30 30),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R Z4168 u78 78),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1292,Z5196,Z1292,Z1292⟩,⟨(R u56 (R u8 Z2059 8) 56),(R (R Z6578 u30 30) u104 104),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨(R u109 Z3143 109),(R (R Z7650 u24 24) u28 28),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u80 Z592 80),Z4546,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1440,Z5318,Z1440,Z1440⟩,⟨(R u45 Z2339 45),(R Z6843 u28 28),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3418,(R Z7803 u104 104),Z3418,Z3418⟩⟩,⟨⟨Z927,Z4941,Z927,Z927⟩,⟨Z1614,Z5609,Z1614,Z1614⟩,⟨Z2664,(R Z7089 u104 104),Z2664,Z2664⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,Z5000,Z989,Z989⟩,⟨(R u128 (R u80 Z1667 80) 128),Z5662,(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨Z2731,(R Z7134 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z225 65),Z4056,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1133,(R Z5118 u78 78),Z1133,Z1133⟩,⟨(R u109 Z1924 109),Z5842,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u60 Z2962 60),(R Z7489 u24 24),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z474,Z4245,Z474,Z474⟩,⟨Z1338,Z5237,Z1338,Z1338⟩,⟨(R u43 Z2212 43),Z6723,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3211,(R Z7678 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R Z665 u78 78),Z4584,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1504,Z5381,Z1504,Z1504⟩,⟨(R u113 Z2518 113),Z6898,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,Z5023,Z1025,Z1025⟩,⟨Z1756,Z5697,Z1756,Z1756⟩,⟨Z2779,(R Z7193 u30 30),Z2779,Z2779⟩⟩,⟨⟨Z267,(R Z4122 u78 78),Z267,Z267⟩,⟨(R u23 Z1162 23),(R Z5140 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1975,Z6138,Z1975,Z1975⟩,⟨(R u60 (R u43 Z3002 43) 60),Z7561,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4461,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1354,Z5259,Z1354,Z1354⟩,⟨(R u43 Z2244 43),Z6779,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u128 (R u112 Z3300 112) 128),(R (R Z7737 u28 28) u30 30),(R u128 (R u112 Z3300 112) 128),(R u128 (R u112 Z3300 112) 128)⟩⟩,⟨⟨(R u80 Z755 80),Z4668,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1568 u78 78),Z5458,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u113 Z2554 113),Z6968,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3831,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1041,(R Z5062 u78 78),Z1041,Z1041⟩,⟨(R u43 Z1801 43),Z5732,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2830,(R Z7262 u30 30),Z2830,Z2830⟩⟩,⟨⟨(R u23 Z320 23),(R Z4151 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1255,(R Z5165 u78 78),Z1255,Z1255⟩,⟨Z2034,(R (R Z6470 u24 24) u104 104),Z2034,Z2034⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z7624,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4512,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1393,Z5286,Z1393,Z1393⟩,⟨(R u109 Z2322 109),(R (R Z6819 u24 24) u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3353,(R Z7774 u30 30),Z3353,Z3353⟩⟩,⟨⟨Z883,(R Z4913 u78 78),Z883,Z883⟩,⟨Z1584,Z5587,Z1584,Z1584⟩,⟨(R u113 Z2614 113),(R Z7010 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3589⟩⟩,⟨⟨⟨Z176,Z3873,Z176,Z176⟩,⟨Z1095,(R Z5082 u78 78),Z1095,Z1095⟩,⟨Z1861,Z5777,Z1861,Z1861⟩,⟨(R u49 Z2902 49),(R Z7431 u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z406,(R Z4186 u78 78),Z406,Z406⟩,⟨Z1301,Z5200,Z1301,Z1301⟩,⟨(R u56 (R u8 Z2068 8) 56),(R Z6594 u30 30),(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨(R u109 Z3151 109),(R (R Z7655 u24 24) u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u80 Z602 80),Z4552,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1447,Z5325,Z1447,Z1447⟩,⟨(R u49 Z2490 49),(R Z6851 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3436,Z7812,Z3436,Z3436⟩⟩,⟨⟨Z932,Z4954,Z932,Z932⟩,⟨Z1621,Z5616,Z1621,Z1621⟩,⟨(R Z2677 u120 120),(R Z7101 u104 104),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3656,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u23 Z953 23),Z4965,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R (R (R (R Z1647 u24 24) u28 28) u30 30) u64 64),Z5626,(R (R (R (R Z1647 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1647 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2688 49),(R (R Z7109 u24 24) u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z187,Z3878,Z187,Z187⟩,⟨Z1122,(R Z5091 u78 78),Z1122,Z1122⟩,⟨Z1873,Z5794,Z1873,Z1873⟩,⟨(R u113 Z2937 113),(R (R Z7447 u28 28) u104 104),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z443 65),Z4206,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1307,Z5210,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6614,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7662 u24 24),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z618,Z4557,Z618,Z618⟩,⟨(R Z1465 u124 124),Z5357,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u113 Z2507 113),(R Z6870 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3454,(R Z7838 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3712,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1014 u24 24) u28 28),Z5005,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5670,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u56 Z2748 56),(R Z7142 u30 30),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z233 65),Z4080,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1138,(R Z5126 u78 78),Z1138,Z1138⟩,⟨Z1939,Z5998,Z1939,Z1939⟩,⟨Z2982,(R Z7508 u24 24),Z2982,Z2982⟩⟩,⟨⟨Z481,Z4254,Z481,Z481⟩,⟨Z1343,Z5245,Z1343,Z1343⟩,⟨(R u43 Z2222 43),Z6734,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3237,(R Z7689 u28 28),Z3237,Z3237⟩⟩,⟨⟨(R Z696 u30 30),Z4616,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1517,Z5407,Z1517,Z1517⟩,⟨(R u49 Z2526 49),(R Z6936 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3787,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1030,Z5035,Z1030,Z1030⟩,⟨Z1772,Z5715,Z1772,Z1772⟩,⟨(R Z2784 u120 120),(R Z7230 u24 24),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4137 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u23 Z1167 23),(R Z5148 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R (R Z1991 u104 104) u110 110),(R Z6314 u30 30),(R (R Z1991 u104 104) u110 110),(R (R Z1991 u104 104) u110 110)⟩,⟨(R u107 Z3037 107),(R Z7574 u24 24),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z512,Z4476,Z512,Z512⟩,⟨Z1359,Z5267,Z1359,Z1359⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6789,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3322,(R (R Z7748 u28 28) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u80 Z813 80) 112),Z4688,(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,⟨Z1573,Z5466,Z1573,Z1573⟩,⟨Z2574,(R Z6977 u24 24),Z2574,Z2574⟩,Z3559⟩⟩,⟨⟨⟨Z139,Z3849,Z139,Z139⟩,⟨(R u23 Z1058 23),(R Z5067 u78 78),(R u23 Z1058 23),(R u23 Z1058 23)⟩,⟨(R u107 Z1827 107),Z5754,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R (R Z2838 u87 87) u120 120),Z7288,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4158 u78 78),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1278,(R Z5176 u78 78),Z1278,Z1278⟩,⟨(R (R Z2044 u104 104) u111 111),(R Z6498 u30 30),(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,⟨(R u45 Z3115 45),(R (R (R Z7643 u24 24) u28 28) u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z565,Z4520,Z565,Z565⟩,⟨Z1400,Z5297,Z1400,Z1400⟩,⟨(R u109 Z2327 109),(R Z6824 u24 24),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3393,(R (R Z7784 u30 30) u104 104),Z3393,Z3393⟩⟩,⟨⟨Z908,Z4922,Z908,Z908⟩,⟨(R u23 Z1589 23),Z5598,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7027,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,Z4989,Z971,Z971⟩,⟨(R (R (R (R (R Z1651 u16 16) u24 24) u28 28) u30 30) u64 64),Z5641,(R (R (R (R (R Z1651 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1651 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2713 113),(R Z7114 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3882,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1126,(R Z5095 u78 78),Z1126,Z1126⟩,⟨(R Z1887 u108 108),Z5806,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u60 Z2949 60),(R (R Z7455 u30 30) u104 104),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z459,Z4219,Z459,Z459⟩,⟨Z1327,Z5214,Z1327,Z1327⟩,⟨Z2177,(R Z6654 u104 104),Z2177,Z2177⟩,⟨(R u128 Z3186 128),(R (R Z7667 u24 24) u104 104),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R u45 Z631 45),Z4562,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1489 u30 30),Z5371,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2511 113),Z6878,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1018,Z5012,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5679,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2754,(R Z7158 u104 104),Z2754,Z2754⟩⟩,⟨⟨Z247,Z4092,Z247,Z247⟩,⟨Z1143,(R Z5130 u78 78),Z1143,Z1143⟩,⟨Z1959,(R Z6066 u30 30),Z1959,Z1959⟩,⟨Z2992,(R Z7531 u30 30),Z2992,Z2992⟩⟩,⟨⟨Z489,Z4332,Z489,Z489⟩,⟨Z1347,Z5249,Z1347,Z1347⟩,⟨(R u107 Z2232 107),(R Z6742 u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u128 Z3242 128),(R Z7702 u30 30),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4627,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1549,Z5444,Z1549,Z1549⟩,⟨(R u49 Z2531 49),(R Z6953 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3512⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,⟨Z1034,Z5045,Z1034,Z1034⟩,⟨Z1778,Z5719,Z1778,Z1778⟩,⟨(R u56 (R u23 Z2791 23) 56),(R (R Z7251 u28 28) u104 104),(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩⟩,⟨⟨Z300,(R Z4142 u78 78),Z300,Z300⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z5155 u78 78),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z1996,(R Z6426 u104 104),Z1996,Z1996⟩,⟨(R u107 Z3045 107),(R Z7597 u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u43 Z522 43),Z4489,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1384 u28 28),Z5271,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2306 45),(R Z6796 u28 28),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3327,(R (R Z7757 u28 28) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4905 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1577 23),Z5475,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨Z2600,(R (R Z6992 u28 28) u30 30),Z2600,Z2600⟩,Z3566⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3860,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1078,(R Z5075 u78 78),Z1078,Z1078⟩,⟨Z1837,Z5761,Z1837,Z1837⟩,⟨(R u56 Z2846 56),(R Z7413 u28 28),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4164 u78 78),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1284,(R Z5192 u78 78),Z1284,Z1284⟩,⟨(R u8 Z2053 8),(R Z6562 u28 28),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u109 Z3137 109),(R (R Z7647 u24 24) u28 28),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z589 u28 28),Z4531,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1410,Z5315,Z1410,Z1410⟩,⟨(R u45 Z2336 45),Z6835,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3399,(R Z7789 u30 30),Z3399,Z3399⟩⟩,⟨⟨Z923,Z4935,Z923,Z923⟩,⟨Z1599,Z5606,Z1599,Z1599⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z7070 u24 24),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z984 u87 87),Z4993,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u128 (R u80 Z1661 80) 128),Z5655,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u113 Z2720 113),(R (R Z7128 u28 28) u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3886,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1130,(R Z5115 u78 78),Z1130,Z1130⟩,⟨(R u45 Z1892 45),Z5827,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 Z2959 60),(R Z7462 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z470,Z4230,Z470,Z470⟩,⟨Z1335,Z5221,Z1335,Z1335⟩,⟨(R (R Z2203 u108 108) u110 110),Z6717,(R (R Z2203 u108 108) u110 110),(R (R Z2203 u108 108) u110 110)⟩,⟨(R u128 Z3197 128),(R (R Z7674 u24 24) u104 104),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u109 Z660 109),Z4567,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1496,Z5375,Z1496,Z1496⟩,⟨(R u113 Z2515 113),Z6893,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1022,Z5019,Z1022,Z1022⟩,⟨Z1749,Z5687,Z1749,Z1749⟩,⟨Z2770,Z7163,Z2770,Z2770⟩⟩,⟨⟨(R u8 Z261 8),Z4114,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u23 Z1159 23),(R Z5137 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1966,Z6089,Z1966,Z1966⟩,⟨(R Z2996 u124 124),(R Z7554 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z501,Z4368,Z501,Z501⟩,⟨Z1351,Z5256,Z1351,Z1351⟩,⟨(R u107 Z2239 107),(R Z6754 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3263 u111 111),(R (R Z7734 u28 28) u30 30),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u80 Z751 80),Z4649,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1558,Z5452,Z1558,Z1558⟩,⟨(R u113 Z2551 113),(R Z6962 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3828,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1038,(R Z5058 u78 78),Z1038,Z1038⟩,⟨Z1782,Z5726,Z1782,Z1782⟩,⟨(R u56 (R u23 Z2797 23) 56),(R (R Z7259 u30 30) u104 104),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4148 u78 78),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u120 120),(R Z5159 u78 78),(R (R (R Z1252 u72 72) u87 87) u120 120),(R (R (R Z1252 u72 72) u87 87) u120 120)⟩,⟨Z2020,(R (R Z6458 u24 24) u30 30),Z2020,Z2020⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7606 u104 104),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4505,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1389,Z5283,Z1389,Z1389⟩,⟨(R u45 Z2310 45),(R Z6806 u24 24),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3339,(R Z7771 u30 30),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4910 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u23 Z1581 23),Z5497,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2605 113),(R Z6999 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3575⟩⟩,⟨⟨⟨Z161,Z3864,Z161,Z161⟩,⟨(R Z1091 u87 87),(R Z5079 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1856,Z5768,Z1856,Z1856⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z7426 u24 24),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z4182 u78 78),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1293,Z5197,Z1293,Z1293⟩,⟨(R u56 Z2061 56),(R Z6582 u30 30),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u109 Z3145 109),(R (R Z7652 u24 24) u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z594,Z4548,Z594,Z594⟩,⟨Z1441,Z5319,Z1441,Z1441⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6846 u28 28),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3432,(R Z7804 u104 104),Z3432,Z3432⟩⟩,⟨⟨Z929,Z4942,Z929,Z929⟩,⟨Z1617,Z5610,Z1617,Z1617⟩,⟨Z2670,Z7090,Z2670,Z2670⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3688,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z992,Z5001,Z992,Z992⟩,⟨(R u80 Z1668 80),Z5663,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨Z2734,(R Z7137 u30 30),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z226 65),Z4069,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1134,(R Z5119 u78 78),Z1134,Z1134⟩,⟨(R u109 Z1925 109),Z5862,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2965,(R (R Z7502 u24 24) u28 28),Z2965,Z2965⟩⟩,⟨⟨Z475,Z4248,Z475,Z475⟩,⟨Z1339,Z5238,Z1339,Z1339⟩,⟨(R u43 Z2213 43),(R Z6725 u104 104),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3232 u64 64),(R Z7679 u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4586,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1513,Z5388,Z1513,Z1513⟩,⟨(R u113 Z2519 113),(R Z6905 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1026,Z5027,Z1026,Z1026⟩,⟨Z1768,Z5708,Z1768,Z1768⟩,⟨Z2780,(R Z7206 u30 30),Z2780,Z2780⟩⟩,⟨⟨Z272,(R Z4124 u78 78),Z272,Z272⟩,⟨(R u23 Z1163 23),(R Z5141 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1976,(R Z6186 u24 24),Z1976,Z1976⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7568 u24 24) u28 28),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R Z508 u78 78),Z4465,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1355,Z5260,Z1355,Z1355⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6781 u24 24),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u128 (R u112 Z3306 112) 128),(R (R Z7738 u28 28) u30 30),(R u128 (R u112 Z3306 112) 128),(R u128 (R u112 Z3306 112) 128)⟩⟩,⟨⟨(R u80 Z758 80),Z4672,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1569 u78 78),Z5462,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u113 Z2555 113),(R (R Z6972 u24 24) u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1042,(R Z5063 u78 78),Z1042,Z1042⟩,⟨Z1807,Z5736,Z1807,Z1807⟩,⟨(R Z2834 u120 120),(R Z7263 u30 30),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z341,(R Z4152 u78 78),Z341,Z341⟩,⟨Z1266,(R Z5166 u78 78),Z1266,Z1266⟩,⟨Z2035,(R Z6474 u24 24),Z2035,Z2035⟩,⟨Z3105,Z7627,Z3105,Z3105⟩⟩,⟨⟨(R u107 Z556 107),Z4513,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1394,Z5290,Z1394,Z1394⟩,⟨(R u109 Z2323 109),(R (R Z6820 u24 24) u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3357,(R (R Z7776 u30 30) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z904,(R Z4914 u78 78),Z904,Z904⟩,⟨Z1585,Z5588,Z1585,Z1585⟩,⟨(R u113 Z2616 113),(R Z7016 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3591⟩⟩,⟨⟨⟨Z177,Z3874,Z177,Z177⟩,⟨Z1101,(R Z5086 u78 78),Z1101,Z1101⟩,⟨Z1862,Z5778,Z1862,Z1862⟩,⟨(R u113 Z2921 113),(R Z7432 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4187 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1302,Z5202,Z1302,Z1302⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6595 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3153,(R (R Z7656 u24 24) u30 30),Z3153,Z3153⟩⟩,⟨⟨(R u80 Z603 80),Z4553,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1453,Z5326,Z1453,Z1453⟩,⟨(R u49 Z2492 49),(R Z6852 u30 30),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3437,(R Z7819 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z933,Z4955,Z933,Z933⟩,⟨(R Z1622 u87 87),Z5617,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R Z2678 u124 124),Z7102,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3658,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 Z954 23),Z4980,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5630,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2705,(R Z7111 u24 24),Z2705,Z2705⟩⟩,⟨⟨(R Z188 u72 72),Z3879,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1123,(R Z5092 u78 78),Z1123,Z1123⟩,⟨Z1879,Z5795,Z1879,Z1879⟩,⟨Z2942,(R Z7448 u28 28),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z446 65),Z4208,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1315,Z5211,Z1315,Z1315⟩,⟨Z2155,Z6622,Z2155,Z2155⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7663 u24 24),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4558,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1466,Z5363,Z1466,Z1466⟩,⟨(R u113 Z2508 113),(R Z6871 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3455⟩⟩,⟨⟨⟨Z35,Z3713,Z35,Z35⟩,⟨(R (R Z1015 u24 24) u28 28),Z5006,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5671,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u56 Z2749 56),(R Z7146 u104 104),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z237 65),Z4082,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1140,(R Z5127 u78 78),Z1140,Z1140⟩,⟨Z1943,(R Z6006 u104 104),Z1943,Z1943⟩,⟨Z2989,(R Z7509 u24 24),Z2989,Z2989⟩⟩,⟨⟨Z483,Z4274,Z483,Z483⟩,⟨Z1344,Z5246,Z1344,Z1344⟩,⟨(R u43 Z2223 43),Z6735,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u128 Z3238 128),(R (R Z7691 u28 28) u104 104),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4620,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1518,Z5433,Z1518,Z1518⟩,⟨(R u49 Z2528 49),(R Z6937 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3801,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1031,Z5036,Z1031,Z1031⟩,⟨Z1774,Z5716,Z1774,Z1774⟩,⟨Z2785,(R (R Z7232 u24 24) u104 104),Z2785,Z2785⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4138 u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u23 Z1168 23),(R Z5149 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R (R Z1993 u104 104) u110 110),Z6318,(R (R Z1993 u104 104) u110 110),(R (R Z1993 u104 104) u110 110)⟩,⟨(R u107 Z3041 107),(R Z7575 u24 24),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z516 43),Z4480,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1360,Z5268,Z1360,Z1360⟩,⟨(R u45 Z2299 45),Z6793,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3324,(R (R Z7754 u28 28) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u80 Z822 80) 112),Z4692,(R u112 (R u80 Z822 80) 112),(R u112 (R u80 Z822 80) 112)⟩,⟨(R u23 Z1574 23),Z5467,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨Z2575,(R Z6978 u24 24),Z2575,Z2575⟩,Z3560⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨Z1067,(R Z5071 u78 78),Z1067,Z1067⟩,⟨(R u107 Z1828 107),Z5755,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2839 u87 87),(R Z7399 u24 24),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4159 u78 78),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1279,(R Z5177 u78 78),Z1279,Z1279⟩,⟨(R (R Z2046 u104 104) u111 111),(R (R Z6534 u28 28) u30 30),(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,⟨(R u45 Z3119 45),(R (R Z7644 u24 24) u28 28),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4528,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1407,Z5301,Z1407,Z1407⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z6825 u24 24),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3394,(R (R Z7785 u30 30) u104 104),Z3394,Z3394⟩⟩,⟨⟨Z920,Z4924,Z920,Z920⟩,⟨(R u23 Z1590 23),Z5599,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7028,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z972,Z4990,Z972,Z972⟩,⟨Z1656,Z5642,Z1656,Z1656⟩,⟨(R u113 Z2714 113),(R Z7115 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3883,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1127,(R Z5096 u78 78),Z1127,Z1127⟩,⟨(R (R Z1888 u104 104) u108 108),Z5821,(R (R Z1888 u104 104) u108 108),(R (R Z1888 u104 104) u108 108)⟩,⟨(R u60 Z2950 60),(R Z7456 u30 30),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z460,Z4224,Z460,Z460⟩,⟨(R (R Z1330 u28 28) u30 30),Z5215,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨Z2178,(R Z6658 u104 104),Z2178,Z2178⟩,⟨(R u128 Z3188 128),(R Z7668 u24 24),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R u45 Z634 45),Z4564,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1490 u30 30),Z5372,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2512 113),Z6887,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3721,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1019,Z5013,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5681,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2759,(R Z7159 u104 104),Z2759,Z2759⟩⟩,⟨⟨(R u8 Z249 8),Z4096,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1145,(R Z5131 u78 78),Z1145,Z1145⟩,⟨Z1962,(R Z6078 u104 104),Z1962,Z1962⟩,⟨(R Z2993 u124 124),(R Z7535 u30 30),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z495,Z4362,Z495,Z495⟩,⟨Z1348,Z5250,Z1348,Z1348⟩,⟨(R u107 Z2233 107),Z6743,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 Z3244 128),(R Z7703 u30 30),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4628,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1550,Z5445,Z1550,Z1550⟩,⟨(R u49 Z2532 49),Z6954,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1035,Z5046,Z1035,Z1035⟩,⟨Z1779,Z5723,Z1779,Z1779⟩,⟨(R u56 (R u23 Z2794 23) 56),(R Z7253 u28 28),(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨(R u8 Z304 8),(R Z4144 u78 78),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5156 u78 78),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z1999,Z6430,Z1999,Z1999⟩,⟨(R Z3047 u124 124),(R (R Z7599 u30 30) u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u43 Z531 43),Z4490,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1385 u28 28),Z5275,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2307 45),(R Z6800 u104 104),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3328,(R Z7760 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4906 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1578,Z5480,Z1578,Z1578⟩,⟨(R u113 Z2602 113),(R (R Z6995 u28 28) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3861,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1088,(R Z5076 u78 78),Z1088,Z1088⟩,⟨Z1849,Z5762,Z1849,Z1849⟩,⟨(R u56 Z2852 56),(R Z7414 u30 30),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4166 u78 78),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1286,Z5193,Z1286,Z1286⟩,⟨(R u56 Z2055 56),(R Z6570 u30 30),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u109 Z3139 109),(R (R Z7648 u24 24) u28 28),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4532,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1411,Z5316,Z1411,Z1411⟩,⟨(R u45 Z2337 45),(R (R Z6839 u28 28) u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3412,(R Z7791 u30 30),Z3412,Z3412⟩⟩,⟨⟨Z924,Z4936,Z924,Z924⟩,⟨Z1610,Z5607,Z1610,Z1610⟩,⟨(R u56 Z2647 56),Z7079,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3683,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z985 u87 87),Z4994,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1662,Z5657,Z1662,Z1662⟩,⟨(R u113 Z2725 113),(R (R Z7131 u28 28) u104 104),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z218,(R Z4050 u78 78),Z218,Z218⟩,⟨Z1131,(R Z5116 u78 78),Z1131,Z1131⟩,⟨(R u45 Z1905 45),Z5837,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u60 Z2960 60),(R Z7474 u104 104),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z471,Z4231,Z471,Z471⟩,⟨Z1336,Z5235,Z1336,Z1336⟩,⟨(R (R Z2204 u108 108) u110 110),Z6718,(R (R Z2204 u108 108) u110 110),(R (R Z2204 u108 108) u110 110)⟩,⟨(R u128 Z3199 128),(R (R Z7675 u24 24) u104 104),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u109 Z663 109),Z4568,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1497,Z5376,Z1497,Z1497⟩,⟨(R u113 Z2516 113),Z6896,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z5020,Z1023,Z1023⟩,⟨Z1754,Z5692,Z1754,Z1754⟩,⟨Z2777,Z7164,Z2777,Z2777⟩⟩,⟨⟨(R u8 Z262 8),Z4116,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u23 Z1160 23),(R Z5138 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1967,(R Z6122 u24 24),Z1967,Z1967⟩,⟨(R Z2998 u124 124),Z7557,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z505,Z4430,Z505,Z505⟩,⟨Z1352,Z5257,Z1352,Z1352⟩,⟨(R u107 Z2240 107),(R Z6758 u104 104),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 (R u112 Z3293 112) 128),(R (R (R Z7735 u28 28) u30 30) u104 104),(R u128 (R u112 Z3293 112) 128),(R u128 (R u112 Z3293 112) 128)⟩⟩,⟨⟨(R u80 Z752 80),Z4651,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1563,Z5453,Z1563,Z1563⟩,⟨(R u113 Z2552 113),(R Z6965 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1039,(R Z5060 u78 78),Z1039,Z1039⟩,⟨Z1784,Z5730,Z1784,Z1784⟩,⟨(R u23 Z2807 23),(R Z7260 u30 30),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R Z4149 u78 78),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5163 u78 78),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2021,(R Z6462 u24 24),Z2021,Z2021⟩,⟨(R u60 (R Z3076 u28 28) 60),(R Z7620 u104 104),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨(R u107 Z548 107),Z4508,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1390,Z5284,Z1390,Z1390⟩,⟨(R u45 Z2311 45),(R Z6812 u104 104),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3351,(R Z7772 u30 30),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4911 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1582,Z5498,Z1582,Z1582⟩,⟨(R u113 Z2612 113),(R (R Z7003 u30 30) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3578⟩⟩,⟨⟨⟨Z165,Z3866,Z165,Z165⟩,⟨Z1093,(R Z5080 u78 78),Z1093,Z1093⟩,⟨Z1858,Z5772,Z1858,Z1858⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7428 u24 24) u104 104),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z4184 u78 78),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1296,Z5198,Z1296,Z1296⟩,⟨(R u8 Z2062 8),(R Z6586 u30 30),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u109 Z3147 109),(R (R Z7653 u24 24) u30 30),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u80 Z596 80),Z4549,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1442,Z5320,Z1442,Z1442⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6849 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3433,(R Z7805 u104 104),Z3433,Z3433⟩⟩,⟨⟨Z930,Z4950,Z930,Z930⟩,⟨(R Z1619 u87 87),Z5611,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7091,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3707,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z993,Z5002,Z993,Z993⟩,⟨(R u128 Z1669 128),Z5664,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u56 Z2736 56),(R (R Z7139 u30 30) u104 104),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4073,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1135,(R Z5120 u78 78),Z1135,Z1135⟩,⟨(R u109 Z1930 109),Z5978,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2971,(R Z7504 u24 24),Z2971,Z2971⟩⟩,⟨⟨Z476,Z4249,Z476,Z476⟩,⟨Z1340,Z5239,Z1340,Z1340⟩,⟨(R u43 Z2214 43),Z6726,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3234 u64 64),(R Z7682 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4588,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1514,Z5389,Z1514,Z1514⟩,⟨(R u113 Z2521 113),(R Z6908 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3771,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,Z5028,Z1027,Z1027⟩,⟨Z1769,Z5709,Z1769,Z1769⟩,⟨(R Z2781 u120 120),(R Z7218 u30 30),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z283,(R Z4125 u78 78),Z283,Z283⟩,⟨(R u23 Z1164 23),(R Z5142 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1979,(R Z6194 u28 28),Z1979,Z1979⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R Z7569 u24 24) u30 30),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z509,Z4468,Z509,Z509⟩,⟨Z1356,Z5261,Z1356,Z1356⟩,⟨(R u43 Z2246 43),Z6782,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u128 (R (R Z3312 u120 120) u124 124) 128),(R (R Z7739 u28 28) u30 30),(R u128 (R (R Z3312 u120 120) u124 124) 128),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩,⟨⟨Z764,Z4685,Z764,Z764⟩,⟨(R Z1570 u78 78),Z5463,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u113 Z2556 113),(R (R Z6973 u24 24) u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1044 23),(R Z5064 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u107 Z1815 107),Z5741,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7278 u104 104),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z344,(R Z4154 u78 78),Z344,Z344⟩,⟨Z1267,(R Z5170 u78 78),Z1267,Z1267⟩,⟨Z2038,(R Z6478 u24 24),Z2038,Z2038⟩,⟨(R u45 Z3108 45),(R (R Z7634 u24 24) u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u107 Z557 107),Z4514,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1395,Z5291,Z1395,Z1395⟩,⟨(R u109 Z2324 109),(R Z6821 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3363,(R Z7777 u30 30),Z3363,Z3363⟩⟩,⟨⟨Z905,(R Z4915 u78 78),Z905,Z905⟩,⟨(R u23 Z1586 23),Z5590,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u113 Z2617 113),(R Z7022 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3593⟩⟩,⟨⟨⟨Z181,Z3875,Z181,Z181⟩,⟨Z1102,(R Z5087 u78 78),Z1102,Z1102⟩,⟨Z1863,Z5788,Z1863,Z1863⟩,⟨(R u113 Z2924 113),(R Z7435 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4188 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1304,Z5206,Z1304,Z1304⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6605 u104 104),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3158,(R (R Z7657 u24 24) u30 30),Z3158,Z3158⟩⟩,⟨⟨Z605,Z4554,Z605,Z605⟩,⟨(R Z1461 u124 124),Z5342,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u49 Z2496 49),(R Z6857 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3439,(R Z7833 u104 104),Z3439,Z3439⟩⟩,⟨⟨Z934,Z4956,Z934,Z934⟩,⟨(R Z1623 u87 87),Z5619,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R (R Z2679 u120 120) u124 124),Z7103,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,Z3652⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42255 ok42255)
