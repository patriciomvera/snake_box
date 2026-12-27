import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s25000 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 57349) (lf 57349)) (node (lf 10551960982613777367054) (lf 954849988058529820) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128106595131529) (lf 91268860657676) (lf 128106595131529) (lf 128106595131529)) (lf 13282160193960348811304)) (node (node (lf 79791760605864921497911300) (lf 1080971122617221136) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168319113) (lf 9371900839435329765406) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750363153) (lf 765702107344224292) (lf 53331750363153) (lf 53331750363153)) (lf 62129856946281)) (node (node (lf 113809185431687) (lf 1144006675268616232) (lf 113809185431687) (lf 113809185431687)) (node (lf 16040468623) (lf 122606285029384) (lf 16040468623) (lf 16040468623)) (node (lf 9076798002143725928598) (lf 96768029491236) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1108019664322756792)) (node (node (lf 5704491029) (lf 8855193839290336739344) (lf 5704491029) (lf 5704491029)) (node (lf 1126004373065121946) (lf 81372987424776) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1585320401457315920) (lf 107763951239216) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408145))) (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 123156108132504) (lf 1135001672419213340) (lf 123156108132504) (lf 123156108132504)) (node (lf 13893197963) (lf 104463000387596) (lf 13893197963) (lf 13893197963)) (lf 16040960235)) (node (node (lf 6198790635083801870468) (lf 1080971123154092056) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1342130965958639626) (lf 8855392010868080934952) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 14027399313) (lf 801734202898137130) (lf 14027399313) (lf 14027399313)) (lf 132507192107185)) (node (node (lf 26939175837705) (lf 1144027568137027662) (lf 26939175837705) (lf 26939175837705)) (node (lf 26941055115281) (lf 116012436684880) (lf 26941055115281) (lf 26941055115281)) (node (lf 14564270233) (lf 129753378816036) (lf 14564270233) (lf 14564270233)) (lf 68727732084845)) (node (node (lf 10671562903) (lf 8855391997673941401616) (lf 10671562903) (lf 10671562903)) (node (lf 21475344432) (lf 6494001586253917896712) (lf 21475344432) (lf 21475344432)) (node (lf 1892515) (lf 104465550524466) (lf 1892515) (lf 1892515)) (lf 3440927))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 1080987063388209180) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15906611341) (lf 127552879132686) (lf 15906611341) (lf 15906611341)) (lf 16980484331)) (node (node (lf 10403045515) (lf 116553869975580) (lf 10403045515) (lf 10403045515)) (node (lf 11068532859376786243596) (lf 9298113870836938735660) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 102762089264516544363790356) (lf 11946688562) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880243)) (node (node (lf 97317584773261) (lf 1144037461594194016) (lf 97317584773261) (lf 97317584773261)) (node (lf 97318390276241) (lf 950357389721616432) (lf 97318390276241) (lf 97318390276241)) (node (lf 1827019) (lf 8781695105466144456742) (lf 1827019) (lf 1827019)) (lf 14093884496544902398014)) (node (node (lf 88520954912905) (lf 1134990677302804504) (lf 88520954912905) (lf 88520954912905)) (node (lf 14295801989) (lf 12617580552) (lf 14295801989) (lf 14295801989)) (node (lf 15906709733) (lf 15570796648) (lf 15906709733) (lf 15906709733)) (lf 3244331))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 26940786647049) (lf 9297933719155262193694) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912858267791) (lf 96766955749396) (lf 114912858267791) (lf 114912858267791)) (lf 140203907735787)) (node (node (lf 95117487743109) (lf 927831144039825438) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460010125) (lf 9298113889528636407886) (lf 103915460010125) (lf 103915460010125)) (node (lf 974871) (lf 16375873652) (lf 974871) (lf 974871)) (lf 974951)) (node (node (lf 12013707411) (lf 927820693310242832) (lf 12013707411) (lf 12013707411)) (node (lf 1396180759026647062) (lf 15571083368) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 1810645) (lf 8707718980185845383210) (lf 1810645) (lf 1810645)) (lf 3514795)) (node (node (lf 1946378251) (lf 9371846792941266337816) (lf 1946378251) (lf 1946378251)) (node (lf 48933166948361) (lf 792721504743063564) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 130855843250256) (lf 16040927463) (lf 16040927463)) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3293521) (lf 1106053) (lf 1106053)) (node (lf 105014166282383) (lf 1144001175226662940) (lf 105014166282383) (lf 105014166282383)) (node (lf 8560262142083443769540) (lf 8707628891700623392780) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638257833)) (node (node (lf 84122371432583) (lf 1144021517400522768) (lf 84122371432583) (lf 84122371432583)) (node (lf 128105521225897) (lf 9298239963929923944478) (lf 128105521225897) (lf 128105521225897)) (node (lf 14027448521) (lf 103365100175396) (lf 14027448521) (lf 14027448521)) (lf 62129856913457)) (node (node (lf 10671480971) (lf 1008913530458210348) (lf 10671480971) (lf 10671480971)) (node (lf 16040583339) (lf 1044951121154342920) (lf 16040583339) (lf 16040583339)) (node (lf 5973385241) (lf 1062950678135930916) (lf 5973385241) (lf 5973385241)) (lf 8523849851)) (node (node (lf 954846693886673028) (lf 7822194185559232315408) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564735) (lf 792721504474628104) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 114361021104176) (lf 843877) (lf 843877)) (lf 3375385))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 303139) (lf 1008916274136809500) (lf 303139) (lf 303139)) (node (lf 14027415693) (lf 129751768203276) (lf 14027415693) (lf 14027415693)) (lf 16846282987)) (node (node (lf 7379454317793767399558) (lf 1143997876692082712) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1925291) (lf 9372080988917983051816) (lf 1925291) (lf 1925291)) (node (lf 132506252353737) (lf 1062942981286101034) (lf 132506252353737) (lf 132506252353737)) (lf 132507057856689)) (node (node (lf 10035389073414974177288) (lf 1008922877850550356) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 62125695672337) (lf 1728672) (lf 62125695672337) (lf 62125695672337)) (node (lf 761883) (lf 8560054953404329705510) (lf 761883) (lf 761883)) (lf 1711436585663037532)) (node (node (lf 711652314142883974) (lf 9298167898639304491024) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1614019) (lf 91268592222216) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 134152364916786) (lf 1990851) (lf 1990851)) (lf 3178789))) (node (node (node (lf 11074183301) (lf 3244399) (lf 11074183301) (lf 11074183301)) (node (lf 10847144904496058220550) (lf 1144046255204073500) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1062970472298791052) (lf 101165808386068) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 139104396091565)) (node (node (lf 15944059559947) (lf 123156241842204) (lf 15944059559947) (lf 15944059559947)) (node (lf 103915460059301) (lf 9298239971626505338924) (lf 103915460059301) (lf 103915460059301)) (node (lf 134704470204565) (lf 127555698163816) (lf 134704470204565) (lf 134704470204565)) (lf 8389566579)) (node (node (lf 114909770817673) (lf 1144046257687216240) (lf 114909770817673) (lf 114909770817673)) (node (lf 1080961228892078224) (lf 14161428530) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1663131) (lf 828759099868315690) (lf 1663131) (lf 1663131)) (lf 1148555360443678942)) (node (node (lf 119309428007061) (lf 8264852997332330070040) (lf 119309428007061) (lf 119309428007061)) (node (lf 6912860231) (lf 127552476479496) (lf 6912860231) (lf 6912860231)) (node (lf 16443613413) (lf 114361960628286) (lf 16443613413) (lf 16443613413)) (lf 3178801))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 97318121824421) (lf 8265042151815214858270) (lf 97318121824421) (lf 97318121824421)) (node (lf 8191291231262545068174) (lf 1062950677062189076) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16175194343)) (node (node (lf 774698310208405636) (lf 954849988058832926) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 9372026966613175435342) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1777863) (lf 8707610890496253411364) (lf 1777863) (lf 1777863)) (lf 17114783987)) (node (node (lf 7748434236364146507923) (lf 1134986279256293392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819341491) (lf 6124949611188743929864) (lf 12819341491) (lf 12819341491)) (node (lf 778319) (lf 129753781469226) (lf 778319) (lf 778319)) (lf 3227913)) (node (node (lf 10671579275) (lf 8265096191712208519192) (lf 10671579275) (lf 10671579275)) (node (lf 99135164195684672269221896) (lf 1062937482385784844) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577847527) (lf 130857453863016) (lf 16577847527) (lf 16577847527)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843072142) (lf 1008898681950502940) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560262142083443769480) (lf 8707655913298387664908) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16175145129)) (node (node (lf 84122371432581) (lf 774708756306296856) (lf 84122371432581) (lf 84122371432581)) (node (lf 8560118009301034123428) (lf 7600833269868454576168) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 123709085573321) (lf 1071946882005975076) (lf 123709085573321) (lf 123709085573321)) (lf 62129722499121)) (node (node (lf 7600770206283894702214) (lf 954873085252239432) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16040583311) (lf 122606285127700) (lf 16040583311) (lf 16040583311)) (node (lf 15101272277) (lf 12617809956) (lf 15101272277) (lf 15101272277)) (lf 16980599019)) (node (node (lf 116558434312324) (lf 9371720687753653223440) (lf 116558434312324) (lf 116558434312324)) (node (lf 8523341855) (lf 6125057697579801018376) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 8781713125362212110384) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522841))) (node (node (node (lf 1409392645) (lf 3342691) (lf 1409392645) (lf 1409392645)) (node (lf 1368227) (lf 1008919572671741980) (lf 1368227) (lf 1368227)) (node (lf 15906513093) (lf 792721504877281294) (lf 15906513093) (lf 15906513093)) (lf 1941613)) (node (node (lf 2885787659) (lf 92369915805724) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416811) (lf 9298059827641410191404) (lf 59926672416811) (lf 59926672416811)) (node (lf 8855446076609906933904) (lf 103365905481776) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 8892402629997261095088)) (node (node (lf 79724190736521) (lf 1135023667417153620) (lf 79724190736521) (lf 79724190736521)) (node (lf 7583703057) (lf 950356289404665892) (lf 7583703057) (lf 7583703057)) (node (lf 1007691) (lf 96768163708966) (lf 1007691) (lf 1007691)) (lf 1139548161054703836)) (node (node (lf 1261056275853262868) (lf 9372080975723843518480) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11953940559313576148996) (lf 8560081958509419560968) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315726437) (lf 13960151120) (lf 7315726437) (lf 7315726437)) (lf 3326245))) (node (node (node (lf 1006706695) (lf 3457393) (lf 1006706695) (lf 1006706695)) (node (lf 1035920284480454790) (lf 8264898036627138740254) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 61028331806735) (lf 828752501322055700) (lf 61028331806735) (lf 61028331806735)) (lf 16980484269)) (node (node (lf 9887580933094851559428) (lf 138549404860444) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130304812884139) (lf 8265096218100487585864) (lf 130304812884139) (lf 130304812884139)) (node (lf 9002984002601856041108) (lf 107764757299268) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16443662549)) (node (node (lf 7674638247921714299016) (lf 5829855753602429288464) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3422855189) (lf 1827000) (lf 3422855189) (lf 3422855189)) (node (lf 8389402717) (lf 8707655929791062081578) (lf 8389402717) (lf 8389402717)) (lf 9408965512754617893054)) (node (node (lf 7969714099905612644488) (lf 6346436649659320827928) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 13490512007) (lf 720654015100207116) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 127556503011396) (lf 16443547813) (lf 16443547813)) (lf 3424565))) (node (node (node (lf 13745036271623) (lf 3506559) (lf 13745036271623) (lf 13745036271623)) (node (lf 97318121824393) (lf 7822347315643144585246) (lf 97318121824393) (lf 97318121824393)) (node (lf 1712209) (lf 104463537258516) (lf 1712209) (lf 1712209)) (lf 140203773485263)) (node (node (lf 43432789794823) (lf 1080953531370700830) (lf 43432789794823) (lf 43432789794823)) (node (lf 12819243179) (lf 9371954912317672259668) (lf 12819243179) (lf 12819243179)) (node (lf 2023635) (lf 828755800930730020) (lf 2023635) (lf 2023635)) (lf 16577798329)) (node (node (lf 1946329107) (lf 7600770206279531741200) (lf 1946329107) (lf 1946329107)) (node (lf 12685041835) (lf 76974940848136) (lf 12685041835) (lf 12685041835)) (node (lf 1827023) (lf 97868346441776) (lf 1827023) (lf 1827023)) (lf 3195149)) (node (node (lf 1279038238836817932) (lf 9298167903037351002136) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 110514274869385) (lf 6493992581253686394892) (lf 110514274869385) (lf 110514274869385)) (lf 15503777959) (lf 3293509)))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 1597575) (lf 1597575)) (node (lf 123705863954577) (lf 927836086473162780) (lf 123705863954577) (lf 123705863954577)) (node (lf 5302214667) (lf 1098979473544347660) (lf 5302214667) (lf 5302214667)) (lf 1925227)) (node (node (lf 92919001391241) (lf 954846689523687448) (lf 92919001391241) (lf 92919001391241)) (node (lf 1342096881098178570) (lf 9297933724652820332584) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 123709085573265) (lf 801732003874881574) (lf 123709085573265) (lf 123709085573265)) (lf 13577312605488242360368)) (node (node (lf 44531361898509) (lf 1144024269602144328) (lf 44531361898509) (lf 44531361898509)) (node (lf 1071961176731369614) (lf 116009483894820) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 15101272265) (lf 114360215797796) (lf 15101272265) (lf 15101272265)) (lf 2089211)) (node (node (lf 1677910023) (lf 7822347307946563190800) (lf 1677910023) (lf 1677910023)) (node (lf 17114325151) (lf 8707601867903835865096) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 1062950679075455026) (lf 1876163) (lf 1876163)) (lf 3473693))) (node (node (node (lf 4630814725) (lf 3309929) (lf 4630814725) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 1008922871206674460) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15906513037) (lf 96766553096206) (lf 15906513037) (lf 15906513037)) (lf 13429734148749317144620)) (node (node (lf 9597722763) (lf 109962102112284) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 9298086849239174463532) (lf 26941055082509) (lf 26941055082509)) (node (lf 1990867) (lf 1044931881311469616) (lf 1990867) (lf 1990867)) (lf 1990771)) (node (node (lf 114909770817679) (lf 1080987068958376032) (lf 114909770817679) (lf 114909770817679)) (node (lf 16174686381) (lf 14161313828) (lf 16174686381) (lf 16174686381)) (node (lf 1810643) (lf 1071957877524906022) (lf 1810643) (lf 1810643)) (lf 9335178535360133824700)) (node (node (lf 84122774184073) (lf 927825091356753944) (lf 84122774184073) (lf 84122774184073)) (node (lf 15369576645) (lf 97865662087176) (lf 15369576645) (lf 15369576645)) (node (lf 7315693637) (lf 16376070260) (lf 7315693637) (lf 7315693637)) (lf 3309863))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241189) (lf 7600833264370896437278) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929465358) (lf 828755799856988180) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 69826438324303)) (node (node (lf 9887652997286160605188) (lf 878294296917508126) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 130304007577765) (lf 9372026963314640552008) (lf 130304007577765) (lf 130304007577765)) (node (lf 729111) (lf 13959954512) (lf 729111) (lf 729111)) (lf 1135041812513980628)) (node (node (lf 1204243) (lf 711647907975233552) (lf 1204243) (lf 1204243)) (node (lf 169332575600660) (lf 1827004) (lf 169332575600660) (lf 169332575600660)) (node (lf 8389369885) (lf 1062950678538584106) (lf 8389369885) (lf 8389369885)) (lf 3252619)) (node (node (lf 7969822190145161560200) (lf 8264916047727113371672) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1646665) (lf 81373255860236) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 8781695128555888640080) (lf 7047274535) (lf 7047274535)) (lf 3506487))) (node (node (node (lf 40133852274697) (lf 89619861569552) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447402121) (lf 9371873817837565493278) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192783) (lf 129752305074196) (lf 62128917192783) (lf 62128917192783)) (lf 16040911055)) (node (node (lf 9961593097067841052678) (lf 1144003926154002462) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 11879637135) (lf 9298240000213807661152) (lf 11879637135) (lf 11879637135)) (node (lf 1826967) (lf 828759099465662500) (lf 1826967) (lf 1826967)) (lf 15638143161)) (node (node (lf 46731190542357) (lf 9297870661063897497616) (lf 46731190542357) (lf 46731190542357)) (node (lf 16845889707) (lf 6124985639985762959368) (lf 16845889707) (lf 16845889707)) (node (lf 12986944728738600517712) (lf 12349472816) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162383)) (node (node (lf 1302559) (lf 9372080980121890029592) (lf 1302559) (lf 1302559)) (node (lf 128107132035269) (lf 8707601870102859120652) (lf 128107132035269) (lf 128107132035269)) (lf 13282160193960349040712) (lf 3457353))))) (node (node (node (node (node (lf 90117) (lf 3490127) (lf 90117) (lf 90117)) (node (lf 88521357615247) (lf 1008893184392282140) (lf 88521357615247) (lf 88521357615247)) (node (lf 128107668971721) (lf 6494019602851450667020) (lf 128107668971721) (lf 128107668971721)) (lf 13282160193960214593576)) (node (node (lf 79791760605869319544422404) (lf 1134996725959720976) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128105521160357) (lf 8855446048566051340318) (lf 128105521160357) (lf 128105521160357)) (node (lf 62127843385361) (lf 792723705108496420) (lf 62127843385361) (lf 62127843385361)) (lf 62129856946257)) (node (node (lf 10671497359) (lf 1144021519011135528) (lf 10671497359) (lf 10671497359)) (node (lf 11476983951) (lf 950349690455752712) (lf 11476983951) (lf 11476983951)) (node (lf 1777753) (lf 828760198977306660) (lf 1777753) (lf 1777753)) (lf 135255501242552)) (node (node (lf 117108257235091) (lf 9371702673355143708688) (lf 117108257235091) (lf 117108257235091)) (node (lf 1126004372394033306) (lf 738678308946083848) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1013431976714764496) (lf 8560226095687728234544) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3440913))) (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 123156108132496) (lf 1144008871808172060) (lf 123156108132496) (lf 123156108132496)) (node (lf 15772246155) (lf 107761535320076) (lf 15772246155) (lf 15772246155)) (lf 16846266603)) (node (node (lf 7379382255801213173892) (lf 1135014318682636312) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417387) (lf 9371900844932887904296) (lf 1417387) (lf 1417387)) (node (lf 16175079633) (lf 101166479573034) (lf 16175079633) (lf 16175079633)) (lf 132507192074449)) (node (node (lf 44531361882121) (lf 1008922871206674467) (lf 44531361882121) (lf 44531361882121)) (node (lf 62125695672361) (lf 122609506451536) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777817) (lf 130852890460196) (lf 1777817) (lf 1777817)) (lf 1711436586065756268)) (node (node (lf 10268893319) (lf 9298113855443775946768) (lf 10268893319) (lf 10268893319)) (node (lf 2621488) (lf 6567788562548890320904) (lf 2621488) (lf 2621488)) (node (lf 1990891) (lf 107764085456946) (lf 1990891) (lf 1990891)) (lf 3473695))) (node (node (node (lf 10000375941) (lf 3309933) (lf 10000375941) (lf 10000375941)) (node (lf 1026913085091496068) (lf 1135030259721961500) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1062970472298791108) (lf 129751902421006) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 15906726061)) (node (node (lf 13624270987) (lf 116559171977244) (lf 13624270987) (lf 13624270987)) (node (lf 97318390292645) (lf 9371900847131911159852) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632852) (lf 12617973920) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16846315699)) (node (node (lf 114909770817677) (lf 1144037459110920259) (lf 114909770817677) (lf 114909770817677)) (node (lf 132503030833321) (lf 1044957720908464176) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728715) (lf 127554489745446) (lf 1728715) (lf 1728715)) (lf 14093884496544365527102)) (node (node (lf 101715631349909) (lf 1143997876691763224) (lf 101715631349909) (lf 101715631349909)) (node (lf 8412670170696942895236) (lf 104462731952136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 15839232108) (lf 16443580645) (lf 16443580645)) (lf 3309867))) (node (node (node (lf 10134610055) (lf 3441021) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128485) (lf 9371720695450234617886) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967695) (lf 828760197903564820) (lf 131405666967695) (lf 131405666967695)) (lf 16175194347)) (node (node (lf 9731940485) (lf 927848736225869854) (lf 9731940485) (lf 9731940485)) (node (lf 130304812884133) (lf 9371900865823608832078) (lf 130304812884133) (lf 130304812884133)) (node (lf 103367511432038938879508502) (lf 6494001601647080685604) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2023667)) (node (node (lf 10403111059) (lf 954842291477118992) (lf 10403111059) (lf 10403111059)) (node (lf 1396180759831953430) (lf 15972810835) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 16980353237) (lf 107763548586026) (lf 16980353237) (lf 16980353237)) (lf 3547567)) (node (node (lf 2080595987) (lf 7822347312344609701912) (lf 2080595987) (lf 2080595987)) (node (lf 57729259970569) (lf 101165808320524) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 134154378182736) (lf 16577798375) (lf 16577798375)) (lf 3473729)))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 1138821) (lf 1138821)) (node (lf 8191075032088930599054) (lf 774711497837576220) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7969930299079227113608) (lf 93467883945996) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16175145189)) (node (node (lf 92918464454791) (lf 89620398440472) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104984289417) (lf 9372026940224896368670) (lf 128104984289417) (lf 128104984289417)) (node (lf 15101206735) (lf 882795697656070180) (lf 15101206735) (lf 15101206735)) (lf 62129856716849)) (node (node (lf 113810124955787) (lf 1135001675037114412) (lf 113810124955787) (lf 113810124955787)) (node (lf 16040419471) (lf 1044957718224109576) (lf 16040419471) (lf 16040419471)) (node (lf 6510288969) (lf 1071957877390688292) (lf 6510288969) (lf 6510288969)) (lf 8389615731)) (node (node (lf 116558434312338) (lf 8264916043329066860560) (lf 116558434312338) (lf 116558434312338)) (node (lf 516127) (lf 101165808287752) (lf 516127) (lf 516127)) (node (lf 876645) (lf 8707908134668730171440) (lf 876645) (lf 876645)) (lf 3408153))) (node (node (node (lf 1409359877) (lf 3539297) (lf 1409359877) (lf 1409359877)) (node (lf 319523) (lf 1080973869248479260) (lf 319523) (lf 319523)) (node (lf 15906463941) (lf 130851279847436) (lf 15906463941) (lf 15906463941)) (lf 16040943819)) (node (node (lf 7379454317793767399556) (lf 1144021517937393688) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1417261) (lf 7600959372857044434988) (lf 1417261) (lf 1417261)) (node (lf 123709085524113) (lf 1098971778305130538) (lf 123709085524113) (lf 123709085524113)) (lf 132506789224625)) (node (node (lf 10035389090457605750796) (lf 1080980466318344227) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3288670225) (lf 1826976) (lf 3288670225) (lf 3288670225)) (node (lf 680011) (lf 93469628776486) (lf 680011) (lf 680011)) (lf 139105067245757)) (node (node (lf 1253401) (lf 9371954874934276915216) (lf 1253401) (lf 1253401)) (node (lf 1630403) (lf 6494019600652427411464) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 1540280) (lf 1990819) (lf 1990819)) (lf 3195173))) (node (node (node (lf 13221666949) (lf 3342703) (lf 13221666949) (lf 13221666949)) (node (lf 11342766215) (lf 1144052852273938460) (lf 11342766215) (lf 11342766215)) (node (lf 1062970471896088716) (lf 855771900063236116) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 16175177901)) (node (node (lf 15944059559941) (lf 123158389325852) (lf 15944059559941) (lf 15944059559941)) (node (lf 95119232770189) (lf 9372026947921477763116) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406084) (lf 129754721419372) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8389566565)) (node (node (lf 114910844559497) (lf 1144046259834699888) (lf 114910844559497) (lf 114910844559497)) (node (lf 1466419) (lf 14966734898) (lf 1466419) (lf 1466419)) (node (lf 2056347) (lf 7010555475006696325162) (lf 2056347) (lf 2056347)) (lf 1148555360443547838)) (node (node (lf 101715631349897) (lf 8855148807692109463576) (lf 101715631349897) (lf 101715631349897)) (node (lf 5302181895) (lf 129751499767816) (lf 5302181895) (lf 5302181895)) (node (lf 15906676933) (lf 130854635290686) (lf 15906676933) (lf 15906676933)) (lf 3211569))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335525) (lf 8855337962174994251806) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092566125297806) (lf 1098979474081218580) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203907735759)) (node (node (lf 1171471) (lf 954870333990141982) (lf 1171471) (lf 1171471)) (node (lf 8707655931444491223180) (lf 9372081009808703979598) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 2023641) (lf 8781397866791225835556) (lf 2023641) (lf 2023641)) (lf 17114783975)) (node (node (lf 1220629) (lf 1143993478645252112) (lf 1220629) (lf 1220629)) (node (lf 12819341483) (lf 6493884492663606050824) (lf 12819341483) (lf 12819341483)) (node (lf 1040479) (lf 130853293113386) (lf 1040479) (lf 1040479)) (lf 3293449)) (node (node (lf 1302683) (lf 8855392002071987912728) (lf 1302683) (lf 1302683)) (node (lf 99135754491495030974873608) (lf 1098966279404814348) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16040911047) (lf 134155988795496) (lf 16040911047) (lf 16040911047)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1138823) (lf 1138823)) (node (lf 8191210140077751713934) (lf 1134999473395925020) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560262142083443753096) (lf 96766418878476) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132506789159081)) (node (node (lf 92918464454789) (lf 878296495538143256) (lf 92918464454789) (lf 92918464454789)) (node (lf 8560081976655523119240) (lf 7822194198753371848744) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 132505178595529) (lf 11007164452) (lf 132505178595529) (lf 132505178595529)) (lf 62129454063665)) (node (node (lf 1187857) (lf 1135017070347386952) (lf 1187857) (lf 1187857)) (node (lf 855780697633505422) (lf 950356288330924052) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 14564368585) (lf 8707718976887310499876) (lf 14564368585) (lf 14564368585)) (lf 2072827)) (node (node (lf 1237015) (lf 7822320286348798918672) (lf 1237015) (lf 1237015)) (node (lf 1564831) (lf 6493992579054663139336) (lf 1564831) (lf 1564831)) (node (lf 1892581) (lf 129754184122416) (lf 1892581) (lf 1892581)) (lf 3375389))) (node (node (node (lf 2483134469) (lf 3178857) (lf 2483134469) (lf 2483134469)) (node (lf 1400995) (lf 1080977167783411740) (lf 1400995) (lf 1400995)) (node (lf 14027366541) (lf 10738581518) (lf 14027366541) (lf 14027366541)) (lf 68727060930667)) (node (node (lf 5033271307) (lf 107213658325020) (lf 5033271307) (lf 5033271307)) (node (lf 24741897609229) (lf 9371846803936382615596) (lf 24741897609229) (lf 24741897609229)) (node (lf 696403) (lf 855780696961564720) (lf 696403) (lf 696403)) (lf 1085498367919390896)) (node (node (lf 97316511015053) (lf 1144030862041055267) (lf 97316511015053) (lf 97316511015053)) (node (lf 11216124826914660876304) (lf 1004399484933111844) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 614427) (lf 8560090982201348735014) (lf 614427) (lf 614427)) (lf 1139548161054703804)) (node (node (lf 1261056275853262856) (lf 711652306021744664) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 97926681115941660810297348) (lf 96766150443016) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 15570763880) (lf 7047258181) (lf 7047258181)) (lf 3162407))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (node (lf 1384489) (lf 9297915704756752678942) (lf 1384489) (lf 1384489)) (node (lf 43435743043599) (lf 7010501419716539875348) (lf 43435743043599) (lf 43435743043599)) (lf 9298240007368016167084)) (node (node (lf 9887652990688889487364) (lf 138551552344092) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130303739125901) (lf 9298113886230101524552) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002017000365523092) (lf 1540256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980549861)) (node (node (lf 7674638256168252850316) (lf 7822104113566684741648) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7852154917) (lf 1540179) (lf 7852154917) (lf 7852154917)) (node (lf 6510321693) (lf 96768432144426) (lf 6510321693) (lf 6510321693)) (lf 3162371)) (node (node (lf 7969822190145161576596) (lf 9371702677753190219800) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 15503843527) (lf 78074720927756) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 129755526299716) (lf 15369543845) (lf 15369543845)) (lf 3522869))) (node (node (node (lf 40133852209159) (lf 3539327) (lf 40133852209159) (lf 40133852209159)) (node (lf 128104984289447) (lf 8265069173412979130398) (lf 128104984289447) (lf 128104984289447)) (node (lf 53331750412361) (lf 107762072190996) (lf 53331750412361) (lf 53331750412361)) (lf 17114718443)) (node (node (lf 9961376916589078724614) (lf 1080971123556745246) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11879669903) (lf 9298239993616737894484) (lf 11879669903) (lf 11879669903)) (node (lf 1728663) (lf 7010528450110397169700) (lf 1728663) (lf 1728663)) (lf 16443580633)) (node (node (lf 5704425491) (lf 7822131135164449013776) (lf 5704425491) (lf 5704425491)) (node (lf 12685041819) (lf 720654014831771656) (lf 12685041819) (lf 12685041819)) (node (lf 2089183) (lf 1044936280431722544) (lf 2089183) (lf 2089183)) (lf 3244301)) (node (node (lf 1279072873654468628) (lf 9371954879332323426328) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 128107132035271) (lf 828752500785184780) (lf 128107132035271) (lf 128107132035271)) (lf 1908841) (lf 3342661)))) (node (node (node (node (lf 1204363) (lf 3539287) (lf 1204363) (lf 1204363)) (node (lf 123705863905425) (lf 954857684640038940) (lf 123705863905425) (lf 123705863905425)) (node (lf 1695947) (lf 12349177868) (lf 1695947) (lf 1695947)) (lf 7449976939)) (node (node (lf 110511187435657) (lf 954846689523949592) (lf 110511187435657) (lf 110511187435657)) (node (lf 1342130966025822242) (lf 9371720700947792756776) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 132505178595473) (lf 101166211137574) (lf 132505178595473) (lf 132505178595473)) (lf 13577312604388730732592)) (node (node (lf 26939175854089) (lf 954876383787122766) (lf 26939175854089) (lf 26939175854089)) (node (lf 1071961176731336846) (lf 122606553661476) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1843417) (lf 8707908128071660404772) (lf 1843417) (lf 1843417)) (lf 2056435)) (node (node (lf 204823) (lf 9298086833846011674640) (lf 204823) (lf 204823)) (node (lf 21475344432) (lf 8781388844198808289288) (lf 21475344432) (lf 21475344432)) (node (lf 1925351) (lf 1098979476094484530) (lf 1925351) (lf 1925351)) (lf 3522845))) (node (node (node (lf 9463472261) (lf 3342697) (lf 9463472261) (lf 9463472261)) (node (lf 95119098552453) (lf 1080980466318344220) (lf 95119098552453) (lf 95119098552453)) (node (lf 15906611397) (lf 12349194254) (lf 15906611397) (lf 15906611397)) (lf 13429788191944845590572)) (node (node (lf 10403029131) (lf 109964249595932) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416805) (lf 9371873825534146887724) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728659) (lf 1062946279820984368) (lf 1728659) (lf 1728659)) (lf 16577896691)) (node (node (lf 88520417976457) (lf 1135030262339436640) (lf 88520417976457) (lf 88520417976457)) (node (lf 11879653521) (lf 14966620196) (lf 11879653521) (lf 11879653521)) (node (lf 1810635) (lf 12349390886) (lf 1810635) (lf 1810635)) (lf 1139544861982818492)) (node (node (lf 101715094462613) (lf 954846689523630104) (lf 101715094462613) (lf 101715094462613)) (node (lf 13490495621) (lf 103366442156040) (lf 13490495621) (lf 13490495621)) (node (lf 7315693605) (lf 12752224318) (lf 7315693605) (lf 7315693605)) (lf 3326247))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663433) (lf 7822194193255813709854) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929432590) (lf 93468420816916) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 69826438291535)) (node (node (lf 95117487743115) (lf 774708756708950046) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915728511117) (lf 9372081006510169096264) (lf 103915728511117) (lf 103915728511117)) (node (lf 778263) (lf 15570567272) (lf 778263) (lf 778263)) (lf 2023543)) (node (node (lf 3422724115) (lf 756683904920027152) (lf 3422724115) (lf 3422724115)) (node (lf 4228276263) (lf 14161526846) (lf 4228276263) (lf 4228276263)) (node (lf 15101305045) (lf 1098979475557613610) (lf 15101305045) (lf 15101305045)) (lf 3293443)) (node (node (lf 1269787) (lf 9297933715856727310360) (lf 1269787) (lf 1269787)) (node (lf 40136939708425) (lf 738678309214519308) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 127557308317776) (lf 7449927719) (lf 7449927719)) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 107212047613968) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716705222821) (lf 8265096195010743402526) (lf 101716705222821) (lf 101716705222821)) (node (lf 53331750412305) (lf 130851816718356) (lf 53331750412305) (lf 53331750412305)) (lf 17114718415)) (node (node (lf 87420906365067) (lf 1144021518340046878) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040468647) (lf 9372026976508780085344) (lf 16040468647) (lf 16040468647)) (node (lf 2023623) (lf 7010555471708161441828) (lf 2023623) (lf 2023623)) (lf 135256306680024)) (node (node (lf 1677893637) (lf 9371657637358869921808) (lf 1677893637) (lf 1677893637)) (node (lf 12013887643) (lf 828743704423596040) (lf 12013887643) (lf 12013887643)) (node (lf 12986944728738600517712) (lf 12617908272) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293455)) (node (node (lf 10551960965571011592206) (lf 756691601501437980) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 114912455598217) (lf 90169349013516) (lf 114912455598217) (lf 114912455598217)) (lf 13282160193960349040680) (lf 3539273))))) (node (node (node (node (node (lf 90119) (lf 3539279) (lf 90119) (lf 90119)) (node (lf 105014166282395) (lf 1080950779503951900) (lf 105014166282395) (lf 105014166282395)) (node (lf 128107132035209) (lf 828755799320117260) (lf 128107132035209) (lf 128107132035209)) (lf 16175145191)) (node (node (lf 79791760605869320014209030) (lf 1135014318145765392) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104447385737) (lf 9298167906335885885470) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192721) (lf 801730904363253796) (lf 62128917192721) (lf 62128917192721)) (lf 62129856946225)) (node (node (lf 113810124972175) (lf 954857689941966892) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040419495) (lf 1004392885984198664) (lf 16040419495) (lf 16040419495)) (node (lf 6510288981) (lf 97867541135396) (lf 6510288981) (lf 6510288981)) (lf 134155989614776)) (node (node (lf 117108257235077) (lf 7379472327789397770256) (lf 117108257235077) (lf 117108257235077)) (node (lf 16980091053) (lf 747685508200841224) (lf 16980091053) (lf 16980091053)) (node (lf 8302034753247350751392) (lf 8707800048277673082928) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3457297))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1008894837821472912) (lf 927851479636181020) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14027415749) (lf 114358605185036) (lf 14027415749) (lf 14027415749)) (lf 15906726091)) (node (node (lf 7379454313395251101828) (lf 1143997876691820568) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15772000427) (lf 9371954888128416448552) (lf 15772000427) (lf 15772000427)) (node (lf 15101206673) (lf 882798996190953514) (lf 15101206673) (lf 15101206673)) (lf 132507192074417)) (node (node (lf 44533509398541) (lf 1008922875703066708) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288702993) (lf 127558315409512) (lf 3288702993) (lf 3288702993)) (node (lf 761931) (lf 134151425392676) (lf 761931) (lf 761931)) (lf 1711436586065756252)) (node (node (lf 10671546515) (lf 9371900831738748370960) (lf 10671546515) (lf 10671546515)) (node (lf 1597507) (lf 8560036922513145774088) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 114361155321906) (lf 1925315) (lf 1925315)) (lf 3490079))) (node (node (node (lf 11074117765) (lf 3342701) (lf 11074117765) (lf 11074117765)) (node (lf 1026915284114751620) (lf 1144037459110920220) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 990906280788394124) (lf 738678309751390228) (lf 990906280788394124) (lf 990906280788394124)) (lf 16175177957)) (node (node (lf 7453250302387237781643) (lf 116553870237724) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 9298167914032467279916) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330671253) (lf 104465953980478) (lf 121510330671253) (lf 121510330671253)) (lf 9224480056519836713138)) (node (node (lf 114910844559501) (lf 1144037463741677664) (lf 114910844559501) (lf 114910844559501)) (node (lf 132503030833297) (lf 14161412144) (lf 132503030833297) (lf 132503030833297)) (node (lf 2056403) (lf 129753513033766) (lf 2056403) (lf 2056403)) (lf 14093884494345342271550)) (node (node (lf 101715094446217) (lf 6346391613663047041048) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630279) (lf 114358336749576) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 15973449838) (lf 15638241477) (lf 15638241477)) (lf 3326251))) (node (node (node (lf 11208351879) (lf 3506557) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 7600959365160463040542) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532684431) (lf 97866467393556) (lf 131405532684431) (lf 131405532684431)) (lf 140203907735783)) (node (node (lf 11611021453) (lf 954849988058570782) (lf 11611021453) (lf 11611021453)) (node (lf 130303739076749) (lf 9298167932724164952142) (lf 130303739076749) (lf 130303739076749)) (node (lf 1777875) (lf 828753601907441700) (lf 1777875) (lf 1777875)) (lf 2089207)) (node (node (lf 12013723795) (lf 1008885487810871312) (lf 12013723795) (lf 12013723795)) (node (lf 12416524441) (lf 16376291444) (lf 12416524441) (lf 12416524441)) (node (lf 2072797) (lf 114360618450986) (lf 2072797) (lf 2072797)) (lf 3178761)) (node (node (lf 2080595979) (lf 9298086838244058185752) (lf 2080595979) (lf 2080595979)) (node (lf 57729796874249) (lf 882793497290637324) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 8781713156148537688168) (lf 15638257863) (lf 15638257863)) (lf 3506497)))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 8191210140627843104918) (lf 927833887449874460) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560226109437932765320) (lf 828759097855049740) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15638241449)) (node (node (lf 92919001325703) (lf 107212584484888) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160329) (lf 9372080983420424912926) (lf 128105521160329) (lf 128105521160329)) (node (lf 16174948559) (lf 936838893184614436) (lf 16174948559) (lf 16174948559)) (lf 62129722695761)) (node (node (lf 10671480967) (lf 1135014320024813612) (lf 10671480967) (lf 10671480967)) (node (lf 16040583335) (lf 14966390792) (lf 16040583335) (lf 16040583335)) (node (lf 6510288921) (lf 1098979475154960420) (lf 6510288921) (lf 6510288921)) (lf 17114833147)) (node (node (lf 954846693886673028) (lf 8855211853688846254096) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1040447) (lf 936836692550746120) (lf 1040447) (lf 1040447)) (node (lf 876647) (lf 8781695110963702595632) (lf 876647) (lf 876647)) (lf 3424537))) (node (node (node (lf 2483101701) (lf 3162467) (lf 2483101701) (lf 2483101701)) (node (lf 352291) (lf 1144024264971190300) (lf 352291) (lf 352291)) (node (lf 13624713357) (lf 134149814779916) (lf 13624713357) (lf 13624713357)) (lf 16040943787)) (node (node (lf 1138699) (lf 89620801110044) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 7822320301741961707564) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178546321) (lf 11409817642) (lf 132505178546321) (lf 132505178546321)) (lf 1085498367919587536)) (node (node (lf 10035389090457605750792) (lf 1080980466318344259) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7583703081) (lf 950350791846445092) (lf 7583703081) (lf 7583703081)) (node (lf 1007699) (lf 828759099599880230) (lf 1007699) (lf 1007699)) (lf 139104664527037)) (node (node (lf 1261021641035644936) (lf 9298239956233342550032) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1663171) (lf 8560054936911655288840) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 12752191550) (lf 1597603) (lf 1597603)) (lf 3227941))) (node (node (node (lf 13221798021) (lf 3375473) (lf 13221798021) (lf 13221798021)) (node (lf 15503532199) (lf 6346436652957855711262) (lf 15503532199) (lf 15503532199)) (node (lf 1062970472298741900) (lf 1071944682177413140) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 16980484325)) (node (node (lf 24740957921293) (lf 131952334995484) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125925) (lf 9372080991117006307372) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117540287063797563540) (lf 130854233047150) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8389566549)) (node (node (lf 114910844690577) (lf 1144052856904466556) (lf 114910844690577) (lf 114910844690577)) (node (lf 16308920467) (lf 116011228921918) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956932425629850) (lf 7231916403891613597738) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1148555359906676926)) (node (node (lf 119309428007049) (lf 9297870665461944008728) (lf 119309428007049) (lf 119309428007049)) (node (lf 13893181639) (lf 130851011411976) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 134153170223166) (lf 15906676901) (lf 15906676901)) (lf 3309873))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 9298059819944828796958) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125265038) (lf 12349243412) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114734831)) (node (node (lf 43431850270727) (lf 1008895937332641822) (lf 43431850270727) (lf 43431850270727)) (node (lf 8707709976289488486540) (lf 8855446078252865290324) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1777815) (lf 91270471270436) (lf 1777815) (lf 1777815)) (lf 16577896681)) (node (node (lf 1677893651) (lf 6346391609265000529936) (lf 1677893651) (lf 1677893651)) (node (lf 12819341467) (lf 7231754255613330292744) (lf 12819341467) (lf 12819341467)) (node (lf 778271) (lf 134151828045866) (lf 778271) (lf 778271)) (lf 3326217)) (node (node (lf 1269907) (lf 9298113859841822457880) (lf 1269907) (lf 1269907)) (node (lf 99135754527527676485877768) (lf 10738565132) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 130857722298476) (lf 16040911015) (lf 16040911015)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 88521357598865) (lf 1144006672784883740) (lf 88521357598865) (lf 88521357598865)) (node (lf 1663051) (lf 828760197366693900) (lf 1663051) (lf 1663051)) (lf 15638012073)) (node (node (lf 110510650499205) (lf 900827138058944536) (lf 110510650499205) (lf 110510650499205)) (node (lf 8560118009301034123400) (lf 8264916056523206393896) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912858284177) (lf 765703206855852070) (lf 114912858284177) (lf 114912858284177)) (lf 13577312605488510992464)) (node (node (lf 9346855575561) (lf 1144024264971190307) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071961176731369638) (lf 14161182740) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1777877) (lf 104464611000356) (lf 1777877) (lf 1777877)) (lf 17114816755)) (node (node (lf 1677910035) (lf 9298059812248247402512) (lf 1677910035) (lf 1677910035)) (node (lf 2089151) (lf 7231862342004387381256) (lf 2089151) (lf 2089151)) (node (lf 1925349) (lf 130853695766576) (lf 1925349) (lf 1925349)) (lf 3391773))) (node (node (node (lf 4630618117) (lf 3211625) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 1135020364117164060) (lf 1466531) (lf 1466531)) (node (lf 15906611409) (lf 90169483231246) (lf 15906611409) (lf 15906611409)) (lf 68727060930661)) (node (node (lf 2885804043) (lf 94568939094044) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964965) (lf 7822347323339725979692) (lf 59926403964965) (lf 59926403964965)) (node (lf 1745107) (lf 882802294725836848) (lf 1745107) (lf 1745107)) (lf 1085498367650955440)) (node (node (lf 88520417992841) (lf 1144030862041055299) (lf 88520417992841) (lf 88520417992841)) (node (lf 11879686313) (lf 1044951123033391140) (lf 11879686313) (lf 11879686313)) (node (lf 1007643) (lf 1044936279760633894) (lf 1007643) (lf 1007643)) (lf 1139548161054572732)) (node (node (lf 1261056275853246472) (lf 774702701744455704) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11953940565910645915652) (lf 828760197098258440) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258149) (lf 1099008063799459948) (lf 7047258149) (lf 7047258149)) (lf 3211559))) (node (node (node (lf 4764803079) (lf 3506545) (lf 4764803079) (lf 4764803079)) (node (lf 26940786663461) (lf 9371702681051725103134) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644900102929465414) (lf 90169885884436) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1957999)) (node (node (lf 9887652997286160605194) (lf 139648916504604) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 103915728511141) (lf 9371900862525073948744) (lf 103915728511141) (lf 103915728511141)) (node (lf 729159) (lf 12751994942) (lf 729159) (lf 729159)) (lf 16980549845)) (node (node (lf 7674638256168252850312) (lf 9297843639466133225488) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 7852154901) (lf 1728700) (lf 7852154901) (lf 7852154901)) (node (lf 8389369941) (lf 828760199379959850) (lf 8389369941) (lf 8389369941)) (lf 3195139)) (node (node (lf 7969822186296669536392) (lf 7379472332187444281368) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 13893165191) (lf 720657313635139596) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 134153572876356) (lf 1892455) (lf 1892455)) (lf 3359031))) (node (node (node (lf 13745036271621) (lf 13086515228) (lf 13745036271621) (lf 13745036271621)) (node (lf 101716168335497) (lf 8855364983772758523934) (lf 101716168335497) (lf 101716168335497)) (node (lf 62127843434569) (lf 114359142055956) (lf 62127843434569) (lf 62127843434569)) (lf 140203773452495)) (node (node (lf 9961593089371192508422) (lf 1134996726899245086) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040468651) (lf 9372026969911710318676) (lf 16040468651) (lf 16040468651)) (node (lf 1827015) (lf 8707628904894762926116) (lf 1827015) (lf 1827015)) (lf 16443580601)) (node (node (lf 15944596496389) (lf 8264852992934283558928) (lf 15944596496389) (lf 15944596496389)) (node (lf 16845873331) (lf 78074452492296) (lf 16845873331) (lf 16845873331)) (node (lf 1826975) (lf 1062950678941237296) (lf 1826975) (lf 1826975)) (lf 3293453)) (node (node (lf 1279072873654468620) (lf 9298239960631389061144) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 114912455614601) (lf 7010501415318493364236) (lf 114912455614601) (lf 114912455614601)) (lf 62129454227529) (lf 3375433)))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 88521290481808) (lf 1008900880973791260) (lf 88521290481808) (lf 88521290481808)) (node (lf 1925323) (lf 12617613324) (lf 1925323) (lf 1925323)) (lf 7315742763)) (node (node (lf 110512261177481) (lf 954870333587488792) (lf 110512261177481) (lf 110512261177481)) (node (lf 10994736873683535806474) (lf 9371873823335123632168) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15101206729) (lf 11141382182) (lf 15101206729) (lf 15101206729)) (lf 132507192107241)) (node (node (lf 44531361898505) (lf 1008919579315667022) (lf 44531361898505) (lf 44531361898505)) (node (lf 1450033) (lf 122606687879206) (lf 1450033) (lf 1450033)) (node (lf 15101272217) (lf 8781695104366632828964) (lf 15101272217) (lf 15101272217)) (lf 2056427)) (node (node (lf 253975) (lf 9371873810140984098832) (lf 253975) (lf 253975)) (node (lf 2621502) (lf 90169080578056) (lf 2621502) (lf 2621502)) (node (lf 1990887) (lf 12349489202) (lf 1990887) (lf 1990887)) (lf 3359007))) (node (node (node (lf 10000343173) (lf 3178861) (lf 10000343173) (lf 10000343173)) (node (lf 774711505958748292) (lf 1135023662652096540) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14832672909) (lf 12617629710) (lf 14832672909) (lf 14832672909)) (lf 139104396091627)) (node (node (lf 11476770955) (lf 113260637044764) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416781) (lf 8265096202707324796972) (lf 59926672416781) (lf 59926672416781)) (node (lf 1744981) (lf 11812470832) (lf 1744981) (lf 1744981)) (lf 16846332147)) (node (node (lf 97316510998665) (lf 1135030264486920288) (lf 97316510998665) (lf 97316510998665)) (node (lf 16174686377) (lf 1004399485067329574) (lf 16174686377) (lf 16174686377)) (node (lf 2056413) (lf 12617826342) (lf 2056413) (lf 2056413)) (lf 2089087)) (node (node (lf 101715631349911) (lf 1008889885857382424) (lf 101715631349911) (lf 101715631349911)) (node (lf 117111478853765) (lf 1098979473275912200) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 13154877508) (lf 7852564549) (lf 7852564549)) (lf 3162411))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128487) (lf 8264916051025648255006) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644899552838074382) (lf 828759098391920660) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 13503584177088541573222)) (node (node (lf 9731940491) (lf 878296495940796446) (lf 9731940491) (lf 9731940491)) (node (lf 130304812916909) (lf 8265096221399022469198) (lf 130304812916909) (lf 130304812916909)) (node (lf 974919) (lf 15839002732) (lf 974919) (lf 974919)) (lf 974963)) (node (node (lf 10134659219) (lf 774698303697944592) (lf 10134659219) (lf 10134659219)) (node (lf 4228177943) (lf 14966882372) (lf 4228177943) (lf 4228177943)) (node (lf 1843421) (lf 12349423658) (lf 1843421) (lf 1843421)) (lf 3326211)) (node (node (lf 2080612379) (lf 9371720692151699734552) (lf 2080612379) (lf 2080612379)) (node (lf 57729796874309) (lf 747685508469276684) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 8781713142954398154832) (lf 7986798631) (lf 7986798631)) (lf 3375425))) (node (node (node (lf 40134926082057) (lf 878288798419763216) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121808009) (lf 8855392005370522796062) (lf 97318121808009) (lf 97318121808009)) (node (lf 62127843434513) (lf 134150351650836) (lf 62127843434513) (lf 62127843434513)) (lf 9372026984762366017742)) (node (node (lf 9731956875) (lf 774711505823563816) (lf 9731956875) (lf 9731956875)) (node (lf 12819243151) (lf 9372081019704308629600) (lf 12819243151) (lf 12819243151)) (node (lf 1630359) (lf 8560081973902582349860) (lf 1630359) (lf 1630359)) (lf 135256306679992)) (node (node (lf 5704458261) (lf 6346436645261274316816) (lf 5704458261) (lf 5704458261)) (node (lf 855787295240175770) (lf 7674512142180183867400) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1585320401457348696) (lf 8707718983484380266544) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326223)) (node (node (lf 10551960982613777399830) (lf 774706000279355420) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107668906181) (lf 6494001588452941152268) (lf 128107668906181) (lf 128107668906181)) (lf 108807456308923179341512744) (lf 3359055))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357582479) (lf 1134993975837704220) (lf 88521357582479) (lf 88521357582479)) (node (lf 128107668906121) (lf 7010528436916257636364) (lf 128107668906121) (lf 128107668906121)) (lf 15638257865)) (node (node (lf 79791760605869320014209028) (lf 1144003925214478352) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 101716705222793) (lf 9371954882630858309662) (lf 101716705222793) (lf 101716705222793)) (node (lf 12396716465226540187664) (lf 101166076919844) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 62129856913489)) (node (node (lf 13892722831) (lf 954870334929666092) (lf 13892722831) (lf 13892722831)) (node (lf 12819193999) (lf 1004399483054063624) (lf 12819193999) (lf 12819193999)) (node (lf 5973385289) (lf 1044936279626416164) (lf 5973385289) (lf 5973385289)) (lf 2056315)) (node (node (lf 83572884127876) (lf 7600833256674315042832) (lf 83572884127876) (lf 83572884127876)) (node (lf 16912982188) (lf 765699906710355976) (lf 16912982188) (lf 16912982188)) (node (lf 1013431976714764448) (lf 8781587024572645507120) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522833))) (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 123156108083344) (lf 954873077803057180) (lf 123156108083344) (lf 123156108083344)) (node (lf 15906513099) (lf 127552744914956) (lf 15906513099) (lf 15906513099)) (lf 15906726059)) (node (node (lf 7379454317793297612932) (lf 1144003925751349272) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1400971) (lf 9372026945722454507560) (lf 1400971) (lf 1400971)) (node (lf 16174948497) (lf 1044928582776586282) (lf 16174948497) (lf 16174948497)) (lf 132507057856721)) (node (node (lf 44533509398537) (lf 1008922871206674499) (lf 44533509398537) (lf 44533509398537)) (node (lf 7583703085) (lf 130856850292846) (lf 7583703085) (lf 7583703085)) (node (lf 1007709) (lf 6494019617145101828134) (lf 1007709) (lf 1007709)) (lf 1711436586065690716)) (node (node (lf 10671546503) (lf 8855446040869469945872) (lf 10671546503) (lf 10671546503)) (node (lf 565315) (lf 8781397851398063046664) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 129754318340146) (lf 1925283) (lf 1925283)) (lf 3522847))) (node (node (node (lf 13221601413) (lf 3162479) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 1135039055815114780) (lf 1368103) (lf 1368103)) (node (lf 1062963874826322060) (lf 765699907515662356) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 16980517101)) (node (node (lf 1155085) (lf 116561319460892) (lf 1155085) (lf 1155085)) (node (lf 130304007577771) (lf 9371954890327439704108) (lf 130304007577771) (lf 130304007577771)) (node (lf 134705007206549) (lf 107764488863812) (lf 134705007206549) (lf 134705007206549)) (lf 2007157)) (node (node (lf 97317584773257) (lf 1135039060579942512) (lf 97317584773257) (lf 97317584773257)) (node (lf 132503030800529) (lf 14966718512) (lf 132503030800529) (lf 132503030800529)) (node (lf 2056395) (lf 134151559610406) (lf 2056395) (lf 2056395)) (lf 115457101795695841518534718)) (node (node (lf 119307280490633) (lf 7822131139562495524888) (lf 119307280490633) (lf 119307280490633)) (node (lf 5302198343) (lf 8781695088973470040072) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 16376103028) (lf 15638241445) (lf 15638241445)) (lf 3457325))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128457) (lf 7822320294045380313118) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092566125297862) (lf 855785094202769428) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192058063)) (node (node (lf 11610988677) (lf 954852741804097566) (lf 11610988677) (lf 11610988677)) (node (lf 130304812884109) (lf 9371954909019137376334) (lf 130304812884109) (lf 130304812884109)) (node (lf 1827033) (lf 8560036937906308562980) (lf 1827033) (lf 1827033)) (lf 2023655)) (node (node (lf 12013756563) (lf 1080943082922541072) (lf 12013756563) (lf 12013756563)) (node (lf 12416516248) (lf 720652915320127496) (lf 12416516248) (lf 12416516248)) (node (lf 794719) (lf 127554758180906) (lf 794719) (lf 794719)) (lf 3211529)) (node (node (lf 10671579283) (lf 9371873814539030609944) (lf 10671579283) (lf 10671579283)) (node (lf 99135754527527676485877828) (lf 1044923083876270092) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 129757942218856) (lf 15638257831) (lf 15638257831)) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843104910) (lf 954855485616750620) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560262138234951729288) (lf 8560081960708442816524) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16175145161)) (node (node (lf 110511187370119) (lf 878288798956634136) (lf 110511187370119) (lf 110511187370119)) (node (lf 6789194545579406164104) (lf 7379472340983537303592) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027448465) (lf 1062939682751217700) (lf 14027448465) (lf 14027448465)) (lf 62129722695729)) (node (node (lf 13892837519) (lf 1144008874291871788) (lf 13892837519) (lf 13892837519)) (node (lf 16040386703) (lf 122606285062156) (lf 16040386703) (lf 16040386703)) (node (lf 5973286937) (lf 12349374500) (lf 5973286937) (lf 5973286937)) (lf 16980599027)) (node (node (lf 116558232961156) (lf 9297933711458680799248) (lf 116558232961156) (lf 116558232961156)) (node (lf 8523341855) (lf 10738532360) (lf 8523341855) (lf 8523341855)) (node (lf 843843) (lf 127555160834096) (lf 843843) (lf 843843)) (lf 3473689))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 1351843) (lf 954876376337989660) (lf 1351843) (lf 1351843)) (node (lf 15906463885) (lf 738678309348737038) (lf 15906463885) (lf 15906463885)) (lf 9224444023324234301610)) (node (node (lf 1006739467) (lf 107212987154460) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131661) (lf 8855337969871575646252) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353681) (lf 101166882226224) (lf 132506252353681) (lf 132506252353681)) (lf 1085498367919587504)) (node (node (lf 10035389090457605734408) (lf 1080980471888609364) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 62125695639569) (lf 1004393987374891044) (lf 62125695639569) (lf 62125695639569)) (node (lf 679963) (lf 8560081975002093977638) (lf 679963) (lf 679963)) (lf 139104664395965)) (node (node (lf 10330573011789929414664) (lf 9372026932528314974224) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1613893) (lf 93467615510536) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 13154844740) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309861))) (node (node (node (lf 7231862348606289805445) (lf 3408241) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503515783) (lf 7822176178857304195102) (lf 15503515783) (lf 15503515783)) (node (lf 1695823) (lf 10738630676) (lf 1695823) (lf 1695823)) (lf 15906676909)) (node (node (lf 80999653353768227677749252) (lf 131954482479132) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460059277) (lf 9371873840927309676616) (lf 103915460059277) (lf 103915460059277)) (node (lf 9003002018649834406036) (lf 1507488) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16980549875)) (node (node (lf 6493974569610265067656) (lf 684626310076760080) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 133052920774802) (lf 1728696) (lf 133052920774802) (lf 133052920774802)) (node (lf 6510321749) (lf 8560081977201117233194) (lf 6510321749) (lf 6510321749)) (lf 1148553160883421374)) (node (node (lf 6789122479188201341064) (lf 9371657641756916432920) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15503794375) (lf 134149546344456) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 114362363281476) (lf 16443547845) (lf 16443547845)) (lf 3326257))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 9371846796239801221150) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092016033906830) (lf 12617678868) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16175194319)) (node (node (lf 43432789811215) (lf 1008913529518686238) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879669927) (lf 9298167936022699835476) (lf 11879669927) (lf 11879669927)) (node (lf 1728711) (lf 6494019616045590200356) (lf 1728711) (lf 1728711)) (lf 16577896633)) (node (node (lf 46730922074131) (lf 7379409277394614468624) (lf 46730922074131) (lf 46730922074131)) (node (lf 16845889725) (lf 8559919828922833928200) (lf 16845889725) (lf 16845889725)) (node (lf 1843423) (lf 828760199782613040) (lf 1843423) (lf 1843423)) (lf 3178765)) (node (node (lf 1269899) (lf 9371900836136794882072) (lf 1269899) (lf 1269899)) (node (lf 128106595147973) (lf 6272631652368769122316) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 134156257230956) (lf 16577781927) (lf 16577781927)) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3473751) (lf 1335431) (lf 1335431)) (node (lf 123705863954585) (lf 900814488306286620) (lf 123705863954585) (lf 123705863954585)) (node (lf 7181295691) (lf 97865930522636) (lf 7181295691) (lf 7181295691)) (lf 8855486620552901755048)) (node (node (lf 92919001325701) (lf 927848735823216664) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560118009301034107016) (lf 8855211866882985787432) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 132506252353743) (lf 792724804620124198) (lf 132506252353743) (lf 132506252353743)) (lf 13577312605488510795824)) (node (node (lf 26939175854093) (lf 1144024264971190339) (lf 26939175854093) (lf 26939175854093)) (node (lf 1071953479747289230) (lf 14966489108) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 14564368537) (lf 107763145932836) (lf 14564368537) (lf 14564368537)) (lf 17114816747)) (node (node (lf 2080579607) (lf 9371846788543219826704) (lf 2080579607) (lf 2080579607)) (node (lf 17114325151) (lf 8560027915313891016712) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 134152230699056) (lf 1990885) (lf 1990885)) (lf 3440925))) (node (node (node (lf 4630683653) (lf 3228009) (lf 4630683653) (lf 4630683653)) (node (lf 3020234789) (lf 1144027563506122780) (lf 3020234789) (lf 3020234789)) (node (lf 14832771213) (lf 828755799454334990) (lf 14832771213) (lf 14832771213)) (lf 68727060930605)) (node (node (lf 5033287691) (lf 107213926793244) (lf 5033287691) (lf 5033287691)) (node (lf 59926403964941) (lf 8855364991469339918380) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728707) (lf 936845490254381104) (lf 1728707) (lf 1728707)) (lf 1085497268139327664)) (node (node (lf 114908697059465) (lf 1144030866671910996) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879686289) (lf 1044957720103157796) (lf 11879686289) (lf 11879686289)) (node (lf 1827037) (lf 1062950678270148646) (lf 1827037) (lf 1827037)) (lf 1139548160517701820)) (node (node (lf 88520954929301) (lf 900803493189877784) (lf 88520954929301) (lf 88520954929301)) (node (lf 14295834821) (lf 8560090965708674318344) (lf 14295834821) (lf 14295834821)) (node (lf 7852630117) (lf 15839199340) (lf 7852630117) (lf 7852630117)) (lf 3227943))) (node (node (node (lf 2617368583) (lf 3252619) (lf 2617368583) (lf 2617368583)) (node (lf 22542605918217) (lf 7379472335485979164702) (lf 22542605918217) (lf 22542605918217)) (node (lf 100948774286038799349235726) (lf 8560036929110215540756) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 69826572574799)) (node (node (lf 9887652997285959254020) (lf 139651063988252) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318390243469) (lf 9371954905720602493000) (lf 97318390243469) (lf 97318390243469)) (node (lf 974937) (lf 13154648132) (lf 974937) (lf 974937)) (lf 16443547861)) (node (node (lf 7674638256168252833928) (lf 9371630615761105649680) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7852040213) (lf 1540191) (lf 7852040213) (lf 7852040213)) (node (lf 6241820701) (lf 97867943788586) (lf 6241820701) (lf 6241820701)) (lf 3227907)) (node (node (lf 7969822190145161576584) (lf 7822194189957278826520) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8486430125394151096454) (lf 828743704692031500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 8707908152260916215888) (lf 7449944167) (lf 7449944167)) (lf 3424567))) (node (node (node (lf 22541666230281) (lf 878285499884830736) (lf 22541666230281) (lf 22541666230281)) (node (lf 128105521160359) (lf 9298086841542593069086) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523123217) (lf 127553281785876) (lf 44535523123217) (lf 44535523123217)) (lf 17114718439)) (node (node (lf 9961593097067841052682) (lf 1135014319085289502) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12819243175) (lf 9372081013107238862932) (lf 12819243175) (lf 12819243175)) (node (lf 2023647) (lf 93469494558756) (lf 2023647) (lf 2023647)) (lf 16443449529)) (node (node (lf 1946361877) (lf 8855148803294062952464) (lf 1946361877) (lf 1946361877)) (node (lf 12819194011) (lf 720657313366704136) (lf 12819194011) (lf 12819194011)) (node (lf 1843297) (lf 1098979475960266800) (lf 1843297) (lf 1843297)) (lf 3326221)) (node (node (lf 1279072873654419468) (lf 9372026936926361485336) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 128106595147913) (lf 7231862344203410636812) (lf 128106595147913) (lf 128106595147913)) (lf 62129453998121) (lf 3424585)))) (node (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 1008894837821472912) (lf 1080958476085461020) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1663115) (lf 8707718963693170966540) (lf 1663115) (lf 1663115)) (lf 7449960491)) (node (node (lf 110512261243017) (lf 1008913529116033048) (lf 110512261243017) (lf 110512261243017)) (node (lf 10994736873683535806474) (lf 8265096200508301541416) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 16174948553) (lf 792727003643379754) (lf 16174948553) (lf 16174948553)) (lf 132507192107217)) (node (node (lf 44533509398543) (lf 1135020368882270286) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288703017) (lf 122607358967856) (lf 3288703017) (lf 3288703017)) (node (lf 1777865) (lf 127554355527716) (lf 1777865) (lf 1777865)) (lf 2072701)) (node (node (lf 10268893331) (lf 8265096187314162008080) (lf 10268893331) (lf 10268893331)) (node (lf 21475344432) (lf 6272640657369000624136) (lf 21475344432) (lf 21475344432)) (node (lf 1892547) (lf 12617924658) (lf 1892547) (lf 1892547)) (lf 3408159))) (node (node (node (lf 11074084997) (lf 3195245) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284316102818) (lf 1144030862041055260) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15906414733) (lf 114358739402766) (lf 15906414733) (lf 15906414733)) (lf 16175177963)) (node (node (lf 13624254603) (lf 113262784528412) (lf 13624254603) (lf 13624254603)) (node (lf 59926403915789) (lf 8855392013067104190508) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135043605) (lf 1044932980823097394) (lf 64327135043605) (lf 64327135043605)) (lf 16443662515)) (node (node (lf 114908697043081) (lf 1144037459110920227) (lf 114908697043081) (lf 114908697043081)) (node (lf 16174686353) (lf 1044957720237375526) (lf 16174686353) (lf 16174686353)) (node (lf 1810587) (lf 114360350015526) (lf 1810587) (lf 1810587)) (lf 14093884496544902529118)) (node (node (lf 101715094462601) (lf 1080947480969052184) (lf 101715094462601) (lf 101715094462601)) (node (lf 15369674949) (lf 12349145096) (lf 15369674949) (lf 15369674949)) (node (lf 6778560549) (lf 13960183888) (lf 6778560549) (lf 6778560549)) (lf 3195179))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 8855211861385427648542) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967751) (lf 7010555462912068419604) (lf 131405666967751) (lf 131405666967751)) (lf 13503521126143666995278)) (node (node (lf 11610988683) (lf 900827138461597726) (lf 11610988683) (lf 11610988683)) (node (lf 130304007577741) (lf 8855392031758801862734) (lf 130304007577741) (lf 130304007577741)) (node (lf 581655) (lf 15973220462) (lf 581655) (lf 581655)) (lf 1040503)) (node (node (lf 10403094675) (lf 900799095143366672) (lf 10403094675) (lf 10403094675)) (node (lf 1396180759832051734) (lf 14966980688) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 16980386013) (lf 12617859114) (lf 16980386013) (lf 16980386013)) (lf 3350935)) (node (node (lf 1946378259) (lf 7822320290746845429784) (lf 1946378259) (lf 1946378259)) (node (lf 44535120437257) (lf 765699906978791436) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 129756331606096) (lf 6912794663) (lf 6912794663)) (lf 3408193))) (node (node (node (lf 79790579942186610048679940) (lf 1008913528579162128) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289445) (lf 9298113863140357341214) (lf 128104984289445) (lf 128104984289445)) (node (lf 62128917192777) (lf 747687708834709540) (lf 62128917192777) (lf 62128917192777)) (lf 1974385)) (node (node (lf 9731956871) (lf 878296496611885096) (lf 9731956871) (lf 9731956871)) (node (lf 16040583345) (lf 9372081028500401651824) (lf 16040583345) (lf 16040583345)) (node (lf 2023575) (lf 8707655926492527198244) (lf 2023575) (lf 2023575)) (lf 135256306548920)) (node (node (lf 1946329093) (lf 8264898028930557345808) (lf 1946329093) (lf 1946329093)) (node (lf 1126004373065187498) (lf 8559955857719852957704) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1585320401457348688) (lf 104465416306736) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375377)) (node (node (lf 10551960982613777399822) (lf 927828389891653660) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 119310502109321) (lf 8560036924712169029644) (lf 119310502109321) (lf 119310502109321)) (lf 13282128667113555558440) (lf 3440975))))))
set_option maxRecDepth 524288 in
private def p25000 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e2c775c19b03613a4e2ab8e929dcf1b9429185150a3627445498ee715293ba6744878a8f2707740cb879303f937fe6ff81b09dcf153c6f9882110c21e545058e938ae605e40f981dd149a1c6474940ab8ae60e64336874e815302a400480aa92fb1b944be8a4d1db31c642b98e9387321d2a54bc3990e9d25f638c897c9523182c749497d92fa3b644e881970dca15cc3a5874907122a5c5488ee58f3a21a4771c7dd073d1c162f085c10e092a5e198866d152d2a462b68a9104013b664be86e51db22a5c1a483310a462a3c37f8cbd1b2e070c630838b06aa35ec6bf83691ae13b6629186e50ae62a3c47e88ff0df6182c74987151db13b7e26c857c951f2a3c54d87191dbd2a462b980ef15220e5433d87509dbf2a3c54d86e50ae63b7c3a54ee198de070c6d54edf951e0e5454d4edd8da21b5c76dc6730cee16ba76cc66d0e913b5e37285730d9e1b4c3868ed69d3312cc74c4ed78e923b5633086650b5d3b062b38df3103e21a43ce8df09d77148c0e94e9f8ade3aea07dc1e901f6082a74dc50909663a7a547ca8f149a3b045498e9b14153b4e6f98ed1873a3b3e41388290fc93b262a78ec89d9b207c765c86910cd3a963898ea38aca191c39b4a8f9d4615d47608a9309661b1c7528a95042e274450585090aae05e4261880f1052219473a8a990abe2a3a752cec11d4a2a4a761c7091d6715ac36f838d0e813a8e2ba8ec115261b1c7598ec315323a1c54a8ea31d413b260be8ea09d873b045498eb31d853b1e40f8df29d8b15ac36f83910e813b0e3638eb49d831b5454c86c714163afe2ac8eb49d7b14342be4ebb8a2a156c2c34eb98e823ade43388690fba0e72435c38f0ada154473a886b10be135c43088210af93ad636f838d10d53ace2aa854f15322a54758c56f1d0d3abe1cb8e709d5b218442f486390c620342614eab901e20a443287249d5315742c34ea59416155c25986c70a0a3a940c084c29d4f1c947068df29d4b141473d8a9b1416155c4058861104215ac2be480d90b22032751c18114153a6e1c78e9a951f06042ab84b31d422a5428d8583042e08644e8897d0a12130c40588610f1606d403c849d151d3a862598505098638446f9486b8ad61c2473a874110be21844354e9f898606c474ec80b10c21e2a74dc56b0aae12cc36381dd030207cc3ca879710c221643cf880d03fa13642614e878a363a1a74cc4c3101a21643cb81f29d2f17843a44e958e4a15f4706ce0d10bd3a4e37285730c0a16bc38b86610e913a4625a86d70c5216ba747ce8314153a3636387249d171b3c36985ae8f4b20a43d24e8990c21e52743c55f0b0d3a1627f86fe9d070e2c6fd8e81873a39fe3ce8e7d90d21f7273dc7191cf30e5473bc5730dca1d2a73ac7090e4939ce0ee8dfb0f2707cc3ce88690f2539c60d08df89c3f15bc70f4e6f8a2a1bfa11cc039047139b62b083b709991ece04087b310b61d92735c5f10bde1402035c2310be201aa152c2a50b5d39a609980e89ccf13fc0ea4e658c3e0a7605a829c9cc7156c2674e618a3e185438043b5874e0ed272fc44d0f51397611a86bf069d1fc640e87f09cb738f43d44e59885e11042a64e578e5a0e1a72ac043030d18ee30e863a87a30f440124e538162035a1d9c3a7097e0eca5fbc23517ed39460578117019d393e28985009c9b012c264818e8e0b1a7430b406b80d6094237ec6fd09d61c1241bc857106d392e0f781ed00491dc642e87709c931f043ac8e1c8ea71d4c00347558eaa001a723c5cd0ca51d8e42b88408b7b0e9c2de84bf076910ee1178049048910ae21d842b0a991cee3b187908e671ccc29e873a9c8b01ac2804e438bc2185a422c845107d3906117804505c208f271dc61d045a38ea71fc771108b21743e5475f8ebe211271ec85b0f6538ee0588e21053d38e6117804d0ba6090a71bc30f0d611ede41e86388eb31d643db48318b221d7c41844658756019c23285eb07ad189630e829a8c47188c312854c8f931ecc42d87c89c6b02c415782989c671ed43dfc85d0f7d38c6226876e8f7b0ea402685d3078514ee28a84d0889b216c3de4447889a14ec2234e2f81ae38b64218775903a1dd2715c7731c53215c3f74e27845e01342e982409c4b21043d6c8570f59388e3b787eb01ae06041da4e218c721ef442d883c9c3f156c28885849c3b08b402b82489c3721a43ce40c380a6176412440c189ce139406080c30a991fe642987f8972f097412a8b969c3315bc245841b08d1385e2ae822288db15c423643fd817a0b1407443ef87fa0fbc2804e158c5219f2709c71d0e3616ba209c1e90049103620984e9081918a631586290a993846410860390c2202a300c6030b121802707c1e90189383643088209c17322c13d8cb49c132f6c13d8be090071b9c37187110b5d1d863b0880289b7138426d87409c0f15c41e6841b091211a2702c71305460e141c0446d879a11b2701c7190e9938062b7849d0aba160a6ffc79d10d21e221bfc74103b31e944148870839f076427681ce86fb0dfc2a5837c9bfb175c30f865e8c9b06940f382128c83190432685ae9bf715b40ee8df49bf307ac1064df789f613ac04f840e9beb0e2c6f84df38ace14142a7857c9be306740fe40bf8a1a15e205dc0bb017e15325fbc161069d2e56114823896db2e54019802d16d92e565fb80291729) (q (ReplayFast.packedGroup 6 0x15642b3857d104221844058f7389661b342614ba78d9a2e9a7b8c1dd1525218e259855910c53dbe40788649d5315bc7544f1b8ade3c6a7b6c1dd03e53dae2e386169d2b159c74a48638e4a06044314e638ace398a5d3c559174d3da62b3857c90bf218442f87249ecf15b40cb81fc9e1b08bc786471182d63bb2387c7110e1e16ba3fbc8590fed3d9674781ac8ff70e6c76f81b28f231e441f487e90ff51e6e3f4879a80fb01f44c24f638342085404d81d090d30774265486790d215ac43387409e33146c78c4f6180d614027afc0e30049130625984c09ebb15d42af851d042e161a5cdc1771e8a0e8a3c6cb9b0f1912be2b785870b0612bc10e4f5982f23a6a7aac38b1ea93c662af856f1e313d567798ee29e7b15b479e4f4d9d121f7a7a3c3c707d93bee0b584cf8a2a133a254ce8309513af619683a09d331c0c2f285009d0f1b9437f4df9830207ca6f8cf3b03a92e9e0c08e988eb7001c40e875a8fab1c4c3ea4a578aa60774505c56d141527161c7839c8fab0e543ea44cb8ada0e446f844a991fa132c2b7855f09523a1c28d8583138a08744b6832b14ae128c1a48b4d98c2070c6bc4a599d121e0252bc16b03022d324e2c471043612bc24c84ab138a297c52c8a5702ee0f1c03e850f0bee06b41f687f90f1d2e6e42c8f46901f20a440747878fd21e1a3c1c1ad15321e0a413cbc7173609645d347fd90d21ff2254c55f0ade3a1c10c82170e2623f41b383931cee12a47ac89908953209c254834893ab18a42f0867c904f23f41958d78895312a40548827177d2636196832b1319209e03b807b13a906d601d80e8835b06d426c81ac8f2b15bc10b8efa899723f42658a5d0ace154c6fc89c5044214340bb8ebd1042209c4118861105221643ca87e50f1a07dc1d181b5018e0c74196832b00de01f452f896d02ae12b452b4df98e26132c52e85231e9a39dc531838d1bf13d362658a5d0a460e241ca8a631bf33adc1ce87df0fca21844148795104e3d6c6f9816b169b133c52d49d98df63bdc54847d58ae63d52265c7d51e9a27640bb8713072639dc5638367071a2d346338df909da06940c581870daa158c02584ca9e9b1f5447e85750e26148c1c98e771ce22b1c10a898b06560e8c3ef88610f2a3d3475b8f5b8a6a149c0f94f4d82d606042678abc8fab1c4c3ea8367072639dc7a68f59871a36b27a6c5671e9a27727a2c1b11dbf2a643f047d58aa6159c47e81eb0aea1c4c0d08523072639dc7388213042a043c084810d0faa0e8c3ee87df0fca21a4430882910ce1e54413857f1be63b7c25a86d50ac6132c26783a9009605ac0c181f3004a14d4759890e9dbf262423d8ab48fab15d473887131cee159c7a2838d0dbe0e746d687dd0fca072c434882917861f54413825b1dbd133e25a84ce9eaf136426b83629dcf12d47734e6d896a39b27aac66d0e99214642988509d0b13b47424f538e263d462b286470e613d3e37386050df53d360bb819b1e093d2e2b287309cf31c4c73c4f498e260e5c73b4f478fc20e8a7a2c5750656264410a8efa899f1b542674df983d62a6e2ba8df91536084a793c5091e4d3b7e76f83629e87209c41487e507453a062b68e809e833ab43ef4ee98ab205dc7888ee903610dfe2b5837e9d7315ac75c4f3f883615321fac3f50a013b362b385510e123b321bfc37f03f93cf677281fc9cfb39f41cf4f3b82d607ca79cc0910112009279bc8690fa93cd63398f32902721a440984e29e671ba437585ae9e630d2c1af4f2f8a6a3b12254c56f095214642c147e78fd21f9a796c86f1003214c4004f2b80f206ca794c33107453c9e0bc81b0952715b41c88a929d9b1d04766857c8af3142c23f85789e4b04147034f2389721532790c5e70c2d2f1603c8bc49e3f02ec0124f1d8e123b1278dc55d1e33128c2c14f0f8c163c3c2d74f17833606ba78ac56f0a363aa2789c079035d3c460bb81f29e1f18f438887309e1b171c11f4a938e122a4c6f84f0b8a1612042bd44cf8ac6133a784c1071c0d3c1e43488671d65398e2a98ebc9537040c113479d8fba1f9443488290f3a209c76f81fc949b12d47314a0b9d7a065c41581fd0f4f1fa43d349d18aba12942c248fd94163a0c52688fd15360e344e883931b591f5e42c87d69e0b154c2868ebd03623a3e4118a9990b21e3254ac6e70dc616ba549c1d91d8927464e88e8e951f218442f872693a32a644e88a95042e0d9a4e8ca0b11fa2a6c1c68a8f11fe2742547ca99151e148c0e1839d0fca20a44138df315253c063ee87e510d220a43ce882703fa14a42be4a9995323a3a740ce8103f92a6647e8a9b0aea3c0454a8e8715323c0e3848eb7871a3adc7594e7d9cfa219a780ca0b1dfa3c044e84eff8aea3bfa780c8fd15360e3447f4eff872637e247fc56b0aa623fa77ec5751df70e4c7384ef98e2e1c542d74ef789721c543624ef58b82185a29dc4b50a753bce434879d1bf52a4e7778a92952f15cc54b4eef896a3bba778c3c50a013bbe2b084ce9ddb12d42674ee7876e132a757c5c10ca53a4e25a84ca9d1f3a3c526497d9052209a47eca0b11fa3a0c52648fd92fa15cc47e89d1042a3aba47eca0b1d2623f454948ff8a1a3b442be48fd91fe23f454786e51dce1bec1cc84b50ae61d2c3a7853d0e2e1c542f084cb0b8a16ba749c6e50a1205e4749879510c2) (ReplayFast.packedGroup 6 0x3a6e2aa8e9a9d573aac26150579bc636941a98d18a0ab1eb43b94f8180123e02829c04920a317441224dff832e37fc7b344038a4e3da21f9c40307e614022f2c5e50bc61402827c67d062d412e8258468a09b153c261504b8622119a824c22d055a08e2433c8670af5411e2e682e504893dbe7b78e74a08b1b045fb50358aaa40d2821c7bf0f952f465e88b73024230c2820c4850afd40fe1c5819d0f260e7281ec75f0c7102ae37280aa90cf219c40f41918aca191c221418b832200340c5407d80ee01f281dc17910a540e60878e06a06f147c3078408a06b066c3668e9a9edb155c7b68df2a067129c0a85031833640be0bb8852a05b043c2374071906201c40034e478c4e391a7b6c8211d123db2815c51b1e3540a66f990279e5e207a812c48d08d53dee02f8f7aa0470eb42a6502180de10323ecc66d1c0501ee03d812c8faf153c2bd41d983b21d12265c7d90fae1e9443684caa03f0114122501d84960a3a80dc6210b5d406640b87f10761405e71583b0a02b1854381501381de07ea808c2611af1403e3f987b0900b1d243a586550712201422d500d87ae1402402c8050f4e07fa40ac19d1e3a1b7c40a886c9faf3f5c0fd500b817603a2804c19d03f5401e20f844aa00b25f47b45003817203a2800c3cd08cd19063208fff8e1e1cc2778cef107cd3e467448ead1f213ff604681a31fbd3fee37186c49ff3191c25386b69fef148c1b28ff31feb13fc0e94ff38a4618441b287029fe318441b286fc9fdf184437e4fed84260436084810d00493e66246841b1f311ede2c887b69fd70d947f4c099039d3f9e3868fe58dca1d227f1c10f04253e4e36f8f929fc318342d74fdf8a460d940ea4fdd89fe075a7edc80110493f660d081d69faf137c22b46738cee19cc7454fd589f611ba3aec56b03361b7c3ae88710e7d3f4e02082969d3b3a742614f738aaa05f47b94fd18daa3a4a7e7c4df03653f362a3844a9f9703ac1094fc98dca3b627e3c7190e953f1640087a29f871c3c2a64fc18e121cfa7dfc40f1f7b13ec3814fbb808603a27dcc41d0b5d3ede20e84429f6b14c439f4fb38a6a1d02797ce1b1d96132e79784ca905b186c2d885fd0c7220b441a4fb183d6084a7d7c03d01453e7600d81869d8b0e447ce8ec49f5b18c434b47118d8e1c427d5cf4f0e1e1cd27d4c19b03653e9e08a84569f4b107c2224fa3878e115a7d0c5c90ca53e7e20e854c9f37157c7cd4f9d90e21e941004f9b8a36160a7ccc66f08d53e5e2608603104215ea3b0c4550d2a1d8442a4f8f9f1e1d427cac1a500493e4e38487409f233d6c3924f8f8caa116a663c3e3198d3a462868e909f1b106c2334f858a66115a708c57b1c22130a7bac1a502d11d6e3ad88169d3b3a740d74f17809a3c462e982449e1719ac782c70d0e913c0629887269d4f05dc0d84ea1883611a2748cf8d10462a6478b4e3b8aba160a0b7c7af0eea0362015c02b02de02043aa87669c6b0f342044041807a0104266406180c21402711c3bf1d252e5e30783b7081926363688e9090bb0e9c711485b8ad23e1242cc5171ee9215e2a88ea690a7159c78247938ace3c022b6c56d0f251e762b3879c9097153c75048478ab23c4241fc2b71c7520ee18f898c905f159c78542398b7e08e214ec22b053920a612d8b968187097c06147e9845a38d2312c22d0c4907fe2b681fe8b03159c2c042498456092214cc22d05310a7e116829e853708b414d42a1845a0a821d8c3a70761115e2b48456898712cc261457f8ace15fa3a0c56b0e8107ee2b681fa840315b410047438ad61d0a39fc56b0e7d1d1e2b5874688bb15a422e445b8ad2116a22ac56908a911662b484588fa71fa43e9475d90521d723abc8570ead1da642b87688eab21743aa47ed90ba1fb23d5c85d0f5520b642e883e8f8f214c3e3478590a61e1240ac85910291f4642c87d08fb71f6c425481d8fb620ea3f9c7db0fe5202640e88088ef720743bd476b903a1daa2c8c85b0b211d4e42d87529037216c423477990b61de22c8c82d0b21205e417859089c7205c27148199036138a40ac81509c51d7640c84e2800f1d7400347578eae001a2bcc5670af107f62b681fc9f1b14342bdc5670af5059635f8165069d3b9e28985611dcd3e2e0d0820c8e8b15ac3a24df58ada37d274bc5731d2d27462b789d09ec714847b14e718aea39c22dec0370b7939961168e649c0715cc7014245845e0912121c22f04850f0e1d483c28d8b12e43624169897605a211fc22f047d09061178240847b08bc11e4251846209422c3c56f0b0d16162b785848b0715bc2c144d3896a134a266c4b50999134625a84d088d315c423443d787560f5a235c57108d5119e2b8846688df15c423747518ae61d423a4c5730e911d362b9874c869f08d41a742118aea0842105c575041508362ba820c841f15d4107474b8ae61d2a3a7c5730e9d3bde3868e768dd31ba477b464d8aea19327c4c5f30df93c3e37f86fd1e9e1b8c78742138aea084a7c3c47319b13e160fd853308ad3e0e1e6849508213e0600a818c817f14342b381b31d1e02fa7bfc41b08913df630786fa9ef700ec0504f79829202a274bc6eb1d2d3dde2b883cd0a013dd60e981d703063ce207dc57501f538061fb850090c71b3443148618a3e3802405c4a108151fbe31c87638ec61fba2bec1810a0a))) (q (ReplayFast.packedGroup 6 0x11942805145865a0e8a8a1cc131766045461c4da19b4231c41a88d14a2831d643b9513f9c2615323ecc3950fb129362888a4c8a3314641e6849108150f461d583d0a27b3ab4391513b8ee21d9a89cc7e10741387e76a87488c27184c35844998932387a675c17d19d544de1568d108f67030c02987b2a26b0e7474087df0a6a2a3a899c045223944c673582508b4308c42d0506b833e00925a5c09b20d52c5e59d8b1706a22d2a897c69f0e9144b603c8b8ea2570124121512980920912893c0ef08ad449602d80a0a247337c65e868919b54486273854c848b1734122446d820e11b288fce39081944762e88242a2370a8c18a51198ba6407a882c2371a21124e0758493220902fe03780bea20f124c883511790760c9447e5115865a0c9c47e5113864a0e8a827c38f1d0214d475c45a18b4208cc2d3904ea2230eac25b8500a21f036c0708024a21b067c0b44ff589d63fd2036c1a300d9442e842823f0ba21cc2884c05b00760292043c8c3118e0092042c0850002021a883c66f200123d647a88f700490f561c983d4a20b19bc23651038b4208c411985a7220319f418a4e25857e389284dc25d213543fe2a9907a9d371b3474d4ea783363a9a762c19d1d89215e3668856849f08c41274b3782962cda847c2af212d38462a78e109a8315cc6a04fe18b9e3f82583c271160d10862ae908e821710840854d9b807e366a87ec51b1d0d3dce2848f72847308a411c4f978a0a153c7cb50e98a2243a2823c657208e1d0a7b6c1811ed943ee77281fe8d3715e423f882510a21a6a727c4b51c9d2e9e23983c708a9218e5d3853510c53aae0f585750e2615942a64dd983d6082a6ebc2150342075c07d8f389a8312dc1d585230dca1402697c4f70a993476253844499d71b347554b918a22156c74948279722209c12f826519d5339e2508d2e978f06e42804bb19bae360c3428dd8974b09f41204b91978e350412b8d1c90532e445d8882919ce09845d250f98e8207f627081fca1ef129c0c8437786ee15326accd751ab20aec6a44d75855a0ad46ba50f5891a06461d483ad032134be1d483ab013614842054cfd87520eb42b2864708952ec65c88bb119fa095c697503787520eac81b50f384fe4382878c515099943be0d08500a1db06042ab8e72a1d7124c71a50e98ab613327f0c4c907851ca63048fe08e471c8c2938728a1cf18dc34b500981de40227bdc09f0c2a0a5a505c5270a6a282a334c6690cc616ba2a0c5410a6e101420084448f93015c3e440c38456030a583c13d1ef52c165828b06a1cb04fc0745093808a424a871c50520f543862e380450481437e7a18df28537187c14d50dd8b8e0a1401f8240a19f09e486750db8ed61eba84ec2af21392cde14586ab06912c2e3548348960b2c145858261166d2c161318b04a1b317b412850d7880a185a86ac40501492d0e7188e649667070c110424f8b3e093c0124b0796662c1c1328b42a1a7179c12850d180be016c18b483f8b7220fa867c5e700be0942866c61d053d2c161338b04a197186c31c4b3f88a237f259ec03d01492cbe59e90cb165e098c59f50cb84ba095459b4b3d96662d0c12c8b3ca193014c85a50c78ade15d40a38222a18b02d414f50c38c3e0a7a860c689217f175c2fe50bd824e0cca85dc057216942e602b8248a16f17842b885730c421a7433e50b58bb60922859c6430b5d42c602b85d9049142be2bf85810a4a135422b47d78a0a1f5a856c56f0aea088a855c2490bfa42a640e87baa14f14742c350a58a461c0a851c035076238ac06850a1805a2e52712c5bb213e389431c509d8162427284fc0331729427630f833320860a7a84dc0570bb21f2619987c9049142662c4858d0c71425e058829e93a3147410d89d0a12b0f1c23984569fa314542b18fd08ccf199c1e98466877f158420d848d0c8a0efc221410b8216383a7e1c5651f853f6e2e085c90df534ce28584730af5338e28585808e7f11e432b8ce30e7e135c26e857b1fb61152671c86f10e220044be845509aa15ea65fced11ed12e8616690849727214441245cb8b96173c3994b919726098c12e826717212e4e5c9826504b22e825dbcbb71af52e4e6718b92976f344415c8c1c97472edc132825917452ede6998257176d326601e80a6990b321464c8259197d424e2e682409c23141470850918f0e20aa847c48b0b0542362e8823ea117011411e508986a631f2843cd0117f60af46904ce384be338a6cdc27d0479340e00d818e98c7366c63183571a0542162e6823ea107010c0c741f7a0aa2e520f8c1f10a5207da840c5250af541fe35b84630d5d41f6024804d099941ee8138f68a0f30e2452b50478a621152736ce931cda3bb279aceed1d260584736c04b030d07661c881d910d1144e2898e6c8827010c02384cc841f41bc108820f034e104a07fcf330e9d024e07e80ff0049022e049808b00493be602290468e9b3be43a5c74b1e6a1d3283bc50d1ed141d640e87b087ab07ac107410187aa04042345073857633ca838c6df1d9941be0f381a5041941b680783b0a0d712b40ab4f7583ce3dd2834c5650ca21cda833c5fd010241963b588389d3705f474d506385460df2830c5470e99417e32b8744a0bb07b41a74f95834e3e5282dc1790a1207746ff4f598aae066c7ac50598c921cca81ac17d2069) (q (ReplayFast.packedGroup 6 0x3a0c4b15251871e0e7c79787dca48b195c9224ed79dae3e6a927cf9f0b5d49361c98e04a497122c235512f9f9226948978f03134544be7e489a51eba258c4a98fb382ee3c1636f838d22f53b5e38686e5225e3b5c3984a9195221c547f24e6192c61b947418ed912e519ce37286731e091e761b28e6088071f74201879d1d96135c7d952499b86344415a8d5ea2f314348bc47378e260e1439b52478a1a3a9a922c38f03fa3b8a80cc6450b5d39262e086fc8c5f0e9c80c44239c920a72062c4230c5e152c06243c38b8a0f0a862c61d2189490e1ef83b0a483113431244878d061144243523f89da48e291ec0b1219948ee2f3923980d609440348500a46f0b7458552358026002c0525233859a4372918c01300160282917c685219548b634190ca87fb04f401d83fca457073420380a8a1b700bc86d8080a45303d43bd87c2a44f1eec3e292258492001414f456d871e15b2795c21b214d0f462878f2a811f14841e88025011e102a911c1e704154886123831aa43f026c2908561076e144c25083bd0816060c1e880dd1f49487615a863aa43731b41a88d9ca433095c1308d30a42f313c1a88cc080ab0154041521597820f8c6de5213903e195c8fd50dba1b608e2908d0910255483e01f920d8b8e090a905c4bb096a063a904d2091b1e1a1c6c452098d161a246ed520780a200a408a8080a40b16c42ec83e50d1a17f2901c5b323d6030a900c7ed0f6947fe23d9108a3fb1e6c0f84b2389b2137c1f64b2196422c8c2a64b49a3862d228fdc7fd1d9611728dac6e70dc616bc74591b4a3f3148c37f51f7a1e21b628fac263213d47ce05780d2814f017c13680a69a0f33e4683825d19c9314662883551a194726735900c86c71b7c1b14fd786723eb633486ae9c6b0e148e448558ffa386c7eb4489891238d2292ce0701d60cc47d644d5909a21543fe897d0afe160429284d508a947c62b1870d0e6147be0af8186a33312d425c86d89f6b12048cc4f2d82060cdc10981510c9a069c887445d88b6116426e8fb483ff08040ff84df09c214cc29a845d1e5a1d1a8f6c00d00120d3c2ce8250a3d71ed43f683b090bb16e442e51e987c60ec2031c06300ce14040e485151f01479e1c68e7d1d8547960ee8f3ca3c70cc47a1904089b70e3c26d51e18e1a19ec7f251719dae45c226dcecb1c36136a8efc49f0c1e191c356407b865601ea8eec80109aa116a884c5510afd3f1623d8f85103e3f12711c6d70a2a388a826c50520993f56098910890bb00d442e4ee983363ba240ac56b10293a762848e9c931b2634773474f9faa1d3a8edc6d51dcd449e35f86d89f7b13a47de5081871e195c0fe46758ae619d27d6c12b018e3eb27e2c0ef08f642042c085290a4a13540ff8fc5224d46c62bf8df32361476637291d78cf6474288ad1151055475623d8f8489b707fc100853509b5338e2408ce2a3a7142c81f508188f615fc7c2881e8c0f181c1e7840890b711ec077850b105e0f1c40f90810ffa216a8e8c3950e9d439e23c90e6a39f3a041ce853510bf217c3ef41fd9c363b2c3a187450a6a07f23c9c5d10db1100e1c787dd0fca1e4c765897d0806136a8e6c6e70e051ca63948296a397093414a51c985460cdc17651c78e361c743948e130dce1c028e2c7090e4d470e25d84b9069d470633d91a8a37f1d1426e9046a37b1b9474391bb8df618441b351b98a1a40fa153c2a7018941ee03b81b2a0ef25f43d290770a523d9a1bfc50d032e0e4436f907b141614a41bf51b78a2a3bba8dac60b0df93e163fe8e1b01de08040ff84df1f0946ce286914ea36311e44cc51af883e0312811c4b7204546b62428580a35733dc69082b717f539d62a88e74a353041c8d3c48f08d7106c23547398ca21ce2706ce0d0e4d469631b872680db092c0365025864a0cac47e4667883640921dfc4b50ae2106c2468667077d3cfe2b88f3ea3470f0426651078836441a8d0c4290a99467e1d8919d8fda20d27d6c41b0912466c22486551f59466e20d848920013c8e1ca874a8ceb106c33a8f22a33301e409650818f46386c400881f2102115a89fcacf0a262b8a1dfc3bf227d3c8e2d78e131e453f5e0778fd6a32f08dc68f4f1f89e6068c78f43d387a614028cac2371a1d3f762758fdca327031c0f85191801e00840c34819861e0a52296c3c70a5a20628bdceb922f60e727f0c04b1fc1463e15f8cbaa31b1f944be8ce2a31711fc2c051898fb61eea8c3d0050fc944f62b280e50ca244f28c2c0490479460e3ef83a2a3032e3c6498257193945fe19b82a306253cee0ce838b04010ef6290818507793bb679d8eeca2fb053c0ab80eb08e2115a8bdc7df1d123d6a5c9cb930d3145e67688580a2ef0774740517584b643228b9c17d147d45c63868f50a2df0e54701516d863245ae0328250a2d30cdc0a74ea1891e3a828b3c631222e34ca675c55519d5459602d80249e9b0e7c7a681f4a2c714940fa51618716457e0ce8f3ca2bb02248878152a2b7129c223513d8836123c2245117a27a208288ac7e7073d2606198839e907720ec88b91151301456606681f4a2af0c741cf5155864e0e8a1dec3bd0082104c83e804ea1f70cc407790fa8b0b122c2c251538b5e18fc8a8c41d055218ba8a7c5511ed1439e19390e6a29b117c28041fb832e07ea8a5c4ad0d6d452615182eaa28f) (ReplayFast.packedGroup 6 0x1ed43df82a093330124829899917c22e2465b813f01d210dc009801b0146063c0e38e929333414c024899916ce2e3411680e9086e006c0c781870c5f145c74943b3a2c62e1c1d9815b05560adc5ed83dd07c60ac4641822d17060f642f9803b01d2004c05185ff9fea42921d9c63117c63e22116c13d028a2e320adccd3170e0adc15891630bfe056c6418e4117c1056e2ff8cd302b639045c38cd30bfe056c2dc82b70c620aac5f1823d133208fc5f5800900922d9c2c98bd507661fac71e80c304a22f720add1630bfe2e1c15b8bdb02b631fc58d8b190b720bec648822d0762009c01780371706311409e805f160e02940dc8521226108b62eb86810fe2311a0add16302b632045c1415b96e617648b18b87056e2f6c2ff85f30b721874155813d0076321c64a8c2f01d248c40ad81c51889056e02b80b5048e0e9c116862f07621ae43f58e3d0ea638740ac815b069e32125b9d163170e0adc5ed85ff0556009c01780371706311409e80e92462071466545ff8b722e1c15b91630556094c2ff8027005e30c45c285d916e62f6c5c1813d2006326c6174b7398622e142ec82530b720adc158827d19362dca618c2530b720adc1588c83171209b46188c970bb2326e94c8e1c8bff2e1c15891630bfe176464d8c83192e09ac6574c9b8bfe176464f827b04d2326a64fd1630bfe17642eb8c9e99430be463f45ff8b72467c12985b90bfd327e63f82fb19212e1664f8b8504d22e0a64fc27104fa31fa64ac03b027a400a618c2ab19062f84618803f25492dce1558b8317122d9c5b980451cd132061f1802f2405311e41c85f8970f328c9558ca50b72458c640863105562f8c623828104f60a0c5c38c9f194e4aa464a4c47995608f411f800d0092165c6508c46876700dc1d952aba2c63204788c04d05563c42954c8350fda47a2650c355069e3282949d29323d300bc8f452a78b8e407a64ac25304d60a0c64a8ca70bb20f8c34785fca54b04c480152a3855600fc11e41bfa46a03a202ec05d037e0282855c2590bb2015c855500b8e561cbc8054f2184e63c82734c0b91cd1458e15a8cac9997321c15a8ca297c70aac84685d1203e2f8c8b1827b19960adc6514be397be09ec5f144bf897e335a950ce5b219149862ec9260974b00fc5d2529f89f61bea94ec6fb0dc60d3a91bc289246d4a6e2d186d8a53342a42ff52979c7a030a4cfc5d9133d4a5613d86fca52746743005163a2c60af415b8c9ea2c732a41578cba97bf2f845f482b117bd215604c918c8f030cac1d0477f81de0774066832502561dfc3c088551d12458a807c39d0fc22a647754b238fc21fdc54c8b2307a11e8e3838e8c83fb0e3c0fe445d8f4e21cc3d1880101de195c22e4fbf8a3e3efa03ad00f047101c603a8070a523089c11181a11f61451e1c5905a899b144c2b084b5072e15cc0d085171f623bbc26685cf1e66451c54b528f9f2a14028c6c52323194a361e3847708b546361b281d693b31b944ec5091a12201ea79ed18d07411d060ee8f3d073e13843ee87df1d963a247ad8740a517154c066832524211cde2b286510e6d13060bc84c0a513158c25a86d51fa210ac3984a57871e295a7e3c6e51f8d4a1e1db8408a50b05dc94281f10f2e3a2454c87df035a049c1d15285824a048c941c3a320c33b7c0d6474fa0c21d3a940c0c90ea61fac1da527f8aba122c222527d8c2a49a27d7ca5903e13e067c08faea4f714742af85830daa3f4492d91f90dfa1b9c2e284311ffd49e610d8eb0a4ef07ac0d08215041949d60d082151bb149ce0d083931f614846908857e9bff05f46ff527184de0c5a937c10307a944e654c9138a4db164c2f086d90df53aee0cf8eba8777152429f84a10776038c222409587760254205526b8836381c1e684450262102a934c51f0821499e2e8912aa3d316cc8f4526583d61c641cb8380a44b176c30f922489eb38f42268e1d0b1a0a72277c4f509d213f427785e505160fdc30b52638512185a930c249215217ea5b6c02f16d9497e3248736a4bb15841db84428a970e6408787510a8e152c23784fd0425496e74f81c3149949668e18bf70d8615327b2cf651ed13a9e54c8ea6a2f73b9c2584efb9eaa1b7c1c683a10fba1f7c7658e891d863acc92c85351bf245ec77d8a5aa4b329847aa8a20a4af00cc8d8c61d0162035c8d2ce31053d44be11a82330705447e14581cea02b2f8408a8b889fc738ac06b406183460182677c2b719dd3c7e0cf8f1e9d3b143c77541af878e15a428784b302f2155c74e81af0d8e1e243c788130ff21b6c7a385f30df53e362b280ba9daf09fc7864e61895a183c88f88289bf3155c6fc49a58a460d9480a49a38aa639ca4d0c27721a5267e8ce85fe93330b546cd49938b760afc84f49738abe3b5a2c2c55d0b09258e2ac91a491ff23fc4d089a3225e39844d2838d0dbe495c4cf89631ed2142c4c9839d0fba3b2c3a2865523bd258e73089a512a70e3476848ff9cc226941c686df11fe254c4b1881f1d963cbc3a289730cae06840f583931fc626624b1d12f1cc226941c689630dbe495c4cf857f0af246c42388993079a3e347038655021e1d144b988710f4a37ea47fd12f1cc226941c6896311fe267a926c1eb2499495e897899f0aa6258a92ac4d72009494e40f8ecb1d85268e4d18e611e062692897d12f12e6)))) (q (q (ReplayFast.packedGroup 6 0x35024c7c38d20e126261d684b71312238c0d08d4112420e344c7891b0a0a41c4755891e931f0ea47e88f03123d262674188be930b15d40f5902292e7318c63583511a192436142920e825307d409481db1f95241e16a908c920b186c4cc48dd8eea1dec069800101e5236e28d86fa91270b0c5d248918502447242ac61d211d200e08b8b668efb30345f982ad1809172e2e583a91fa1172e28a85ca8e7705dc624456b83422152296c3470c221ada251c4cd11b601f424bc2191d610dbe10c926e835f0e4c66a407d899a236c4308eb1042e01f44498891136a12a40d789d703023d2478289dc835f146c7cd855f100501f675882171f3606bc1b788fd1ef201f41b38bbe86df3f4426783a90a363e6c2af9191100506be7588217131e06bc1b7818b18c106be7588f9b042e066c4c784a3035e26244838905155a0cc428783d1157e1e2439d8973092e3b2c5618ab50ad61b7c2968eb2835f066c0bc8f270f162a6474487e1035e1df409081f08efb3d243be8990835f066c7cd84710a3623744c281af0842261a46ec19b1f360cc446e84710a3606bc78d8421156d128e4ae890d0662128c50f490d92ba285c03c8a1b17ba24324c7c19b063a263c4ae8a1717060e241c68ef71445263e18e819b131e23fc555c5091735263e18e8f9b08e2146c78d84211e92263c5578ab314c22aaa4c7c19b00f22e0c1c68ac3035e2aea486cc611f022eca401cfd10daa388c40184310c123ffa401cfd10daa388c21886fb10061cc246dc8db121a13344c78113043a06741c58ab10662479428e855f0b0611c4198838b158228647718f2f23c2288a560c33107162ae67c28ee29563147478d8e83143d263e48688db131e3a0c4edc9b5043625724c7c4cd121a06ac4c7821c895f157c25748dd90c23c6455748db921a13344ed821d0a3a236c78d8a5e91b719fc10e89fd09520d9428e896d11ba236c63f8a630ce63a1a530c33114430e346468ee293b7263c26644af8a3612ba4c7c4a51f35243675884cc921705dc9414805821e3e62266c805099a276c0cd8c86900b201456244cd899a20145628df310561f9c73d8acd0efb0e341ce44cd900a2b1455c898f158228842a984cd156224344858a6102d606140c183b70ac21df44108e8903e2031c5dd849f23c62b225ddcfa5011d1df64028ac51572263c2a984cd1562145c2bf904108f61df45644a61958213342898ab0899b2ae44c78805158a338c64488fd06ca322c530882b0fce2f545dd890d12160e741c3838d159a499415484cc97772ae44c78a2110561f9c4108e8902d607041c383a303e204845dd4c899572263c41587e71cf632243c04c9186560e8a645ca211de6207a0fec1fd1d8d1df6307877c95732ae45308c458342085477f4ab99d062882265c19d09960d8a402cf15144220144c7821b191520165108c9114c2077428d88611562325c55c83c708ee03bc78d8ac9188a2b3437287191009325e28d8420985f30bc8644c919e2a085c645c9db192229840cb8c8b22ed32461c38cd30a36324410c8a99131e1f847948f1b159132460bb81ad1e2a08644c7807910c22ac2646cecb0ffa195c23e91be99170e247e38c89871a2b32643d02f1441321627e927c98ff297c1988efa988f0cc450f4c45871e07fa22ec1a10206082a0ffc65708ba03bc0ff4c319cfa1d0a617ce5b21412fae0c58c4e97cf143c7894be59c8a47225f1cff30c220cf48da863d0cc61aba5efc6bf17ed1c3e37386050e0509ee2b184b51fa21b5426786fd1cde0ea42e2804b232213dc37386e323de16bc387827a97bb12f41b74bd5870e330a5c6c019004606a48884b898a2a1c0a5c3c19b170744e41e84b739a6a098c6964b1989421122548c6e515224292583c03d03191df68758ab88c4714340cd907a877f15841df45cb9fa21b542b185cb1f5517e61cd8ecf0fad0ece3688ed486df05f40bb8a1a85433a3c775427b8c461cc20e6c5c10d3a194a0dfc36d06de3962099c0b508a248a415040ada2c6324c09980ad170e0adc1588f11196a2f94155804520a243cc37e4133815a2e1c15b82b122c60aac0998c8919a232c413d8e26826704cc0df8be51c12389a0dfd01f1c82174c70541338766320c5ed8c8b026610cc64641338266011c58d8b190efa2e0c143805d037e31fc02f8b07039a44c20dfc287192a011c34685b10c3a2dcc41985f907b206fa2fcc5d90bf12dce61780b5089a0a823bec68d0b620f943be8c2f16e60be463f8b85060232425c2c5d70bfa4a5c4194b7384be32823bec06f01d602d4028811d0ef904ce2d88113027a04cc0a28b83185e323405a80510d1a1df65b98c9108a237f43be80f496e72e0c61783e516e60bec63f4b738bb2097c2fe90a91c390ece1d98c9293331a0c2ed845101ea197c3bec7db0ef90ece4cc8cb522322f82056cb87056e0ac48b182ab19a602b41d98c9313322f849538cb8933309ec76b8e4117cd1aae355814506910ece8b18c93015a33245c382b70c620aac1d98ed717bd0ece15592a6845b206c32f415b8de20182056ccd3075e2e1c15b861d0562458c155815b07b20f8c1ee80ad076608b44cc8e41047a00fc5b3499984f60a045c4422d99062f6c5c1822d050e00ec0df40ad9332320c5ed8b83045a010c0749003015a48d46178253170a015c2ec82490f7f) (q (ReplayFast.packedGroup 6 0x21dc440902b1f92252a440c2171142262444b819b205624bc79387891d963b0c557894690ef3c5410b82190ada16942cf867f1f9219f443b8657071a0e4c6e54877912e222446b89371156216e19887a382ee1e36284873f8f1a3baa2b4ceab127908660c88569075a12dc93782190c473aac781893c8ad3064473d836f128912ce0c4817918f5114e1c98391a5220f520e9c5510965065e1288314832315b41d483910322065c43e81d3110a3f4447f854f0a0a114c5c688810af6207c8408e791111114e2b28011003e33f492f80e883a70e440cb887d03a639ec44441d39e3a21c43d2886910f5065e1c883ad096e3aac442819710ee14348a788210c063dcc49888fe832f22144cc8f03111106460cb839108a606442bb82228323114c2b6847b0c4603bc39f88df03a6142c2b488f3032223dc2a8857b103e3b2c73d8ec311f51cfe2b6862301de114c48d88f30ad315dc49091e283a7074c2b6862301de114c1c8857711be12c42b48e7b11f515a628586df071a3b342b488f683a715b431180ef08a60e4423d857311f61cfc48d88df03a60d9446c838d06563cf20e9c91b09ee13e4291801903a6075c7f98b3c8e7f15cc47d856d0b4a167c39f88f28c4700641c8801f08a604446194569802212dc3898ea30e6e33f48058f5088a70e442b68efd13320eb425b8eab08f615dc490857f103e1ff47658453129a0e347598c8d0a62251c48d891307264254075929088a7266423d8577124215fc4108ead0a46114c46b85690afa24da2b4c3a90ac23a4c3d189848967494c2bf445388f61c242bb89210afe3c1c40f4197832e24c4446889d08a60eb425b8eab0afa228a229c56d08f624c444e87d7103e386c446888f03ba40220cbc4530a1a15b423d8577124215ec0088931072200640518197096619fc25886230ad22f1445d4623978a24422b4c82315322ac2259c50d08f615dc490857b10462a6440f85690022008c00f80190336491c04388bb119e12cc1e380ab10261b7c46b44538aee114c1c8822688a7065c28f850d0ada11ec2bb83a9075624842bd88231532114c0bb819b0c4622cc30a840f00de06ca229ceff032606c20cbc3910aee15b40088023003e006408889211262087c0c481970a3e246c42d88af11d605e42298b111575216e0778c32832f143423d857b103e386c0088023031215dc10f8019014622540cb901310b6077445d489591be22bc47580791129246e24f9036912b05e45bb486789fe3fca39fc6570cfa2c9a229c8fb0ada16942cf867d123623ca1c8ce7b0aee15b44908453112a2b2446b83910dbe247c38488670a161cfa48fc5771242438c45f489588a615dc4908e7b0ada247c44a8f6d123922560ee839121fe3cbc1bf8ec10a16207c5628894923f114c0ee8577124239ec2b68f71123e15fc40f8e1b1be9114e73d84530ada2d8c47d4b9b830231ea5b1c6df0aee24841c68b6319ce237c1e3850b08e634cc766881f11ee1ff476590f7208e23ca5b1c8af111e24c40cd903b11d524c61d480110046061c3aec56121e1114e229926e8e7f22ec2868ce71119114e1d684b71d5607ac2bb856d042a114c38c8397130a158454d81930e7e228c469903b12611cfe2bb89210022008c00f80190e7e223474d80868e7f30344118a99248e15f444e4453973615b42d2859f0cfa0eb425b8eab042a301422989471146234c23c86571cc6378440f84a10ffa3b2c4898ba70a623aca229cc050aee0854490870918922b2444688cf0afe143432b873f103e2d8c8fd84530eb9312660282150aee24849298c0c980b08542bb8921123e235c45581770afe2fce28682a0973702ac1d482150aee24841d684b71d5615b45f9915b173618c46028c0d1042208c7448ead153231248e28727115605dc7ad4c49914624c42868ab0981b398c44a4c058aee24844698ac911ae44243848e0c97e702ac10a857712420eb425b8eab018e30145f988d31e06235a602c8a3112a494c4554bf39cc62084744817703e12f7607286511c692f561988f5497771c641cb81eb0b52008c151834f07052e6e1d483ad0ac234725c6c47b08f222025c1cd2118520acc6b44b679abe35ec1588dc2959b127c325925c923f11cc23c8919123e252a564c47308f222ec48f88ce92e725cc631835318a123d61d480110046007c00c88eb1fa223d2490c921119615642ab88e2958b339c1d489111fa2244a490c55112412aee3728b8c956f274443d4ab581a62ace71890cc955b1b3475a4989a056233a494d02b1295228681588a08ad708542b548959a6615fc44a847108f240dc45049218aa6153c45f491f895a40da48ec3a9126e3f444a648e38752238a48dc6571899238e49e8fd1125122fe1d480110046007c00c80871fa2234a44bc3a90022008c0c390e88adb262448e856f0ada248428d86e5155915b655988e31e06247c4c4889707523f4448d88bf0302155c2b64ab3923a3c0c48f8aaf8abe295e3898984931f1424675491d9312225c48e850d155e248452b898f123d295e55789211312225c48e850d117e398c52b882311c62a6438989850ac6246c558c1791dd52abe48e8989112e3f244718aaf123e3bdc83c88be955f238c45f8989112e14348a788211d1207744234aad9db22e324c4c8bf13123a0c471498993121e5448e49998342) (ReplayFast.packedGroup 6 0x407a658c26f1e1932be6ba8d488dd70c7484382bb057230a233bc6770dd64742655c00d1cb91ce638985650e71329e2b085151d251ede2db87b6994b15848034ca18a423e0a64fc6c123f1326e7ad872699173b9c28986c702d6321a60fc1d5039e06841114c118e320e0a603c94b19fe35441598c1097eb307c6038cf3056e2fd2603c2bf056a301a60fcc1f1a260acc6b046db8db613747c74c898a3e1b947be4c878ab23e421f4c50f0fee2a647e783e898ff1a048654c7b8b7200d41d8482d8d0220b2635c5b504ca2e52631c25f0f650de6058825705660de2362c6cf0d891ece01487b298a3158479f4c4d8a2a1402624c5c704fe185a623c51f081530ce12b90da8e9b00ac3a6867c88771734171843a8e2f0ac408d88f720860cca38ace6d031503fe38a87171db603fa288c5111cd9276e93389da9863002c7ce45c38a2a170c36b86fa8b8717142e18e92981b00340524217842e429a604c3991c05301617a8d5e97f33ce40e84bef82fa26f21adc35b1b3d217e42f8f2897b7064c8174a5f861e34f2388c5590e0e14f47448ead03e61c4439249db9c7217448fb496d80924832439c9d11cf621cc251896d042e298c5118f552056297a4b6c8731322288c4b6833120562b2a4b6cf551dfa298a439c8730d8e128c75f895d2056287c19891e7094521ce4398f150356086c10b89db1d0625b2439c873204a2f6c78a821713fa3bec73d8a6297b721cc812838b1eaa0e843ee8f2f152739ec511487395260d944398fef17de311c1b28bdb12b92fbe549836521fa288c3ca8a9324a227f2549c36510e62f6c3ca90fd1fde128c52f8f5523ce298a52fca5f03ba2a4c56583311321297e52f833112d92f6e10d8fe890e71e541b290fd1fde05ac43984a313033c0c5114873894615647398a6314be0e347c988730fce27444c0896c978b0e4c7f64bbb873a3ae492a87e4966b048406c4b098e5a3e823a9ce3f066514e629c826304c22c2229ccb0304ce2cd21fcc543096a14e43de83f90891163e12e90b08457015c1158e3d0ea6163c85c4b9b84ba45048584b8d906e17ea5b6c2af01622db25bbc12101a501b6036802496e743343e2875f0c3a18e23edc7c50fb619725b6c44d05312246448870296c71fc44218839213217f259ed19d0bf92c9e141920c962316d412c85d90bf92c1e0a5813f05d52b263458332958b17043538616896f178425b4abb838a2c1a55bc393070512de25c84b70b82406a557c05102360202556d0990bf5295e021920a928f1cb44a34989838206324c2c03b096e12ec05c916489cb13948904807823a201a482c119120925362ed90bb2312197a4a5c94b05720af41578cf49297252c5fc82ad1811252e15882bb17dd251e2e49198927b351c6f5825f179d24e626d881e926f35746d78db7107e306a497c48b04450de630f90c91c660a7a1bbc37906ed244601481230101241602b8904900f24441ef8e29100e121a482c0af120924a61ee88688efb1df44948cf9055e33c2494c2b905663522201c38f0805247e27f923e923b1c647914869807221a2036c08d00d9130628484c0922719d48b849118b72490a484c5bb2439240e15c91f4876b16fc1da48f78562431246dc2cd1c8d236637288da839b18840e648ab80de2db2451c28d2455029e01f80a6912300fc44848a185ae43ca44fc2e5212522762b08e228ceb43d401546718ce219d244ac50b2315223e0248186876b00e41da48858522072c14948818b261674373860917121b6243fd091105d21de1989161074214a43f2897d208121d601d900290db00ec05e90e490d316fc836823890b3379c6908265179520562dd8b948f4f0aec15e8bda8f4b0d441aa8d248e9f15848d146539d5212c2311c6530c46341a329cb7319c9188e12a82591ae516965df82571a1d15b62ca929a8a97422462a452f8b76428226ac6f51e95132e5ca8589217112ce66f8cd90d0633721d2c67b0a95086604c8fde84030e6433d810f0e9d07fe23c84d521cd06ce0c78025034621620c8c56314ad00ae10c802b032215b42d2859f205639ec33e88fb115e40ac47986570752004401181b303fe23dc47a8fd1031e2e6a0ffc87d06621c241c68c30836723cc32b89d10022008c4478897096623aa015ce7b032215b401581dd1bf6386c3d387dd10e606cc2ac8ec31ce605ac0bb88ab12520e2c87d8ebd1112240c10d8fea836740ac0d990ed123906ce6fd87a710e60e2c1d486df03663f4482f90ed125d06ce82f894681e3157c92f402b871606442b6802b11ae03c44698f9b24f211c443d81ff131103c6469838b0ade0ea400883ad096e008c00f80191fa2157c38980870a9a223428481db1bfd00ae46b838b033a3b0c43887a5005606442b6820101de2ada015cec310e61f9c43887a510da2a641c5819d032215b41d280110046007c00c888d10ea225c7b380870402132c1d0852f03ca142407780f1102a3bac0d983c704b600aa2b4c555155906460c88569128a0e540c885691f8e25122b4c191043223bc46581dd1526064410c88ef11c6232c0ee88690f3e3a246fc421983220eb425b88770432227c4cc8623128908660c8821910ee21fc2d285990356089c2b4871f1e06251437280ab152e2eec49c83d506020c2c4848653066202b465d4569875a12dc2b448779e2a))) (q (ReplayFast.packedGroup 6 0x2a6c07e84ed09fa02547ca463f8d2e213442787fd1d5a3c0422c4175890605d2309c3bb1c9517d67a09154883f05ac42943218dfa1b8c36c42a78bc21c0a0e9d02b15e904be0f88a59025d01ce06683251e9901560398055054e28040f581a1188a0e4c10988ff01d6043c517847b03a628ec1988321147e3d2451e8f4322110c8623d86df071a323482f8657103e21bc8ee91ac83a739ec51f832103a628f2190ce7b147e0e341c988c3118e1c4c323924d1e963724309849f1e7a289a153ce7b147e08060ce86df209d07be1989115208104a6654862281fb037420f81ef01fa0a9a02ac0731d0604a42bb82011dfa31141c9929101d6043c62288ff0c7e0e4c0d081eb0aea154c29186590afe4a2c40f85f50ffa0a8c02a86e5182247448e186550a020f1422d91e315bd01562a981a103560c848f1892b125a2bd402a8af28cb3154c926928b0be918fe242847b15bd17d68f18abe8b23484c2bf42018aa629f48f188ff0b2220ac3f3914507460e748aa8a4f063a0e3454088ff238229c452d8bdd14fe039404c85530b2220847568e89103e2394474852306ca1b948e886550402299c25086151031080623c87fd0aa6142c5d382010a66064c6f845918af215fc53384791e1229c2237c63f203104a62bb8e7b0bea11bc77e8c4507264a440878c4511fe39ec2a9832108f615fc41581290fce0e8a190cae31e062b82094cc4511fe0c94195831d021e03ac1c981a11cf6148c2a9881f10421ff4744895315862b8c55182a30c9611ec1b2861102520fa488d8ad51f4614cc0f981f502d6031c0ea826d05d504a60758655061e4a3414a809f15a9015623d9109103e47ec32d865910561e1c4108ead1d121ff438485531cea1c9c36486cb0f6e16448ac80cd0eca14cc0f8812924223e8c22b817f064201522face7b0aee159438986470cea497c7a586d30d9e17d40f58efd188a0e4c94888ff225e03ac3349151152a330c7f986ad095211c49454613863a32e481245f58cea154c4738a810cd20e348ef839d14ce1f9428590048acf0e1439c452b889a217226ec7dd0fca3cdc4be8f571ed111be5408f0314fd10661118cd2882f11bc01543e9893e184a1b0c33f1ff108061e387fd0aa2159c22d8ba70a6614c429580b7082e07d4393881311ba18d437086dd102d07fe081903301ba3d7a0bdce7b150105b627e8fb080e318cc038407387d215dc0ff850d0bea230446288c7118628f42a8819b229e3c0c81f881f1042208c4158a3f14023cdc3fe8ead15321f9c38c839703d61b940558fa903620e8c3a88a3b00de05b40bd831d064e0cc432a8a1b11fe2a6c1008f2d0546040c0d28a2f09420e0c1898a2706960d3c1238073174e1ae41b08531082e106437084dd0e4d17d681881fe89bb18d43ad41ff87d215dc44d8899137627b42a98e83138e3c0c0f589ef0e321b940558397152e27ac32a91e311fe07fc1c382ab0bea207c410882b1e6e1ff47448ead0fce0e8c18e8a9b0402040c1518193034a278c1c18313069e11e41a582470d720d8426e86e10db611542998531082e10640fa872711ba18d440b45f5a212225423c89df1e4a278a0ffcf0313de1b9454b8655015627ac1cb81eb0702080415189e303fe275a1f4c3e90bea065451f91b91e9228020cac38d0a1a0e740ca8eb68beb40c41f4c9bb1d06271c1f489eb0bea3d244f745f58aa6478c47f86df071a0e743ee87e51d9625f482f889513c63c244ef43e987d21f544f743e98aa61b7c1c6839d0fba1f94765897d0e8a3da432a850b23be277a0ccc0cd03e10656293918682eb3ca43f187850fc22a64198807916460f440d6812f07d217d40ca819902ea4a02650c60f013632825f1c36517c52c8e03c8b230745349683e8fd28f0701e43c1812e9a3b157479f407580ea0ed2689c021001e070c0c346678cde04143334d0d808a4832683cbc11a2209946e04d039d163c3a67fc713156d33e667c8d9c99fb33841ab8c4e99f3343c1a98db8995b33745f68cad107e335a678c24520a21cca672c0530bb2419a40cc81902a1126e1d6849a98c70f8c6314cbb990635ea65bc26f196d320e6418d5e996f179c8b54ca99a1e32a48678d7904aa34ea657cd0f195340445df4c8f9abe44dc6bd446787560eb4233802a981f0a0c87044e989d24a7a5ffc6cf16dd2ff65b786ae8267187c099449b8756126c0154b6f8cde00ac3344b6996d2097412d8b6e96d32da41338bfe96d72dac5fe825f181d320e1578c1c856333dc1588d008937126c2344be199e22f825e3c5230e1e3a2c8da91f8838f071c9058bc697e30054004818e97d30ab405e82b8841f04341074be1995e33e23d3ccb719c90ab605687a7055a32ea3d3c0ad19510ab61568c8e85732f843d38c8f05722fa25f0cc83231e2f824a5c94b17e133ee01f90dd20a21bf2677c18102ee27ba62ccc591ab60d546aa4ceb9fde1cb465c42b1855a0ac46904c07855a0ae46054c0399d634025f8cc0717e20afc6774bf197e20ad46014ce599ca33ea678cd5919e20ac46844cf5a436343a679c01b001a03a2675cd530566304a673cd93057e304a672cd7d056a352a005c00b1a0533465fd8d01055e33da665c1c1007a061a661c6051d1531b66dc8c6d06ae343a65cc6cf0da618447d64cb7996e344c1568d60996f0ac48394cb58ba2) (q (ReplayFast.packedGroup 6 0x11ec2bd8f9710fe20ac1d7852d0f0e183c24f902102591cc6308836503021414291855724e6299c0758aeb08f615ec7088f97103e208436383af0ffa3a243808df91bee14cc84a852c8e4315f44d846419356190457e8aa506561fea320c3650c222bf4939833d10c624b428387df15ae444c04f849f158e192c71b82948c0331141b040858c024194042452d95b615f456b436180fa40ac1b044978aca191c24b8f508987204406391fc892f151c8c9844a86c301f424b8e7b09860e340c084bd03161c4c7a883931896319c11386f506c1130e32089f30302141438985571ea2191c39b86c713ba130c708881108e21f4c3cd835903e208dc06689d30a5a255a370c19313ad19067ac86c713ae13b427f91bb1d09125e73d84a5092e27e48188afc892f15f44f98721131d07662b2864083333a243ef873880fb07640cc86e11cf601f47ae84a50f1101f60ec81990dc239ec03e84a50e6101f62528497097a062c7cd8181135e157c2b7871f0e2607ac9268a71019a01f239cc38d07351cc64fb91471515066637081d91cf6066439884a515f63db45454731894a2bec6f9818110423a240f880cd249a2b2a160c0fd004906663708e7b094a2bec4d781991eda3114545419995f637cc4118a990e7227da097c71f022601f47ae8f9b0aae23640c081990f2e203409786c70986141c24e8a6e825f3d747cd84710abe1c7c39886310872044c03e80cd0a360664097879900de1f1c1608e73046e29541b286ff1d0a30640ea86e306a62fdc60a46e18dc207643a089ad1d621c7c0c08aab070a3b82555c1810662044c0cc8e89230526b63a086e103b239ec25289ad0662493493980eb021e437c1988ac715ce03340c0847d1f5e04aa3a0c6e1022607643a08eb11f36087425e818b0abe15bc089871f0e2607ac926807d019a0604538cbd9162a46823a0c6e1066229c455587410aae478a3a0ce7b13921d0435c4aab94e21b8473d833116461ae2538ce7b03b21b84089822706620f5477f924d01d6064c5388df3090a208c9458a990e7212944ee4a71955612944f94991935631144ef46e183b239ec37089911eba49e425289eba1da25ea4efd0ed150d264673d81d90dc2264473d84a5135b43b45438df31da6208441583891d121f9c6fc915503b638145314991988a493425289ab135a2642370c1d91cf61b823c6c65524411b86370851b1d621e343d1c6db04391e36370871f06de493403e8327094a06043c689568dc312943704747871a403a370c6e10d721d1c3d189f3135b37cc41587e722a91b8619387470d731b8454386b9139d1d1e92689d7158e27740c9903a8ad324ac223844907723ee20ecc1d90e8e27ac73d84a50ad11d061c781810e8101ee36f838d14a63af453087dd0fc629dc76587850e8a1954925919b01d601ec536485b80e601f22b4c79521da2a320ecc74713d639ec0ec85690f2a1e268768a8a83b315a43a389eb03b239ec4ef90ed0f2a25ea3a3c9eb03b239ec538885b15fe27d44d68179071a1b7c39c819b228e1e243c58a9915123cdc7658e890fc20d8c0cc82471eb60e6c3a3831d0caa0e4c88d485b94e239ec0ec84a510b52e1e1c6807d073e01cc3ee85351e0d2c8e1c691390e712bd6373892a956301dc8308f2890b727e442d89b08333066403e4a719cf629c42b4903513ed29c62b48a7094fb043c2354a7193d6076473d8a711cf6216c43089e10a0e218a496c181125929c681a895693d712944f54a67821e49ca4f5ce7b03b227ac2ab8afd15fe478c4d849eb9e0627aa527c2f31abd27ae4f5857d15f527ae2be89ab13bf0cc43fd41af844e0e340d745c58b8a185a4b1c231045e0a3a255cf6f098507664f589d103b112960c08f0483b339ec4f584a5095627ac0ec89f5228e0dbc54441d983b227aa39cc5091561076636f836f0bea07648a386550cae2794083924a8beb0e344ef89cc895712ac4e889f88957451c1b78a8c894b27ac73d836f0ad206043668c870fbe218c28384a521da086c5458a6f228a026c2558a55190a4632252d0ed094913062fa8962894b2a2c4e787390c6e298c25280e5098127ae73d90ed13d606045278df3103e208452dcecb1d123d6c7594a4f93d6293c6228a599e062a12527c181097a062c627822107260e3463849eb93d615f45468c4513ae2f6c4fc49eb950e2bf4622903513e51b860ee86e10716416c4f949e39d1a27e24efc1790a12403a390c70913e61ce43908f5893af07ac1c98a9a92a70e1482c492d8d9a321a03dc48300f524ae32790b291d30c7c1d048e5a2da446a46cc38b03ba01ca463c48b1efd2316326834e84230e64108906f0056083a108c399074a043c27f821091832a5c1cb84ff1f61226e1cb81eb0705226621484370a9921be0e58cd290bb00540cf900c909b0ba489982ec90331b9429188190abe3e6c75887490ae619cc76d90fd11b21cc425c8365037a0fcc38248199fb6157c3698730902f19ec0158eda8ff7060436683a3190e1f7a3eac21d1e291ede76f8f288ea30cc439f4105820a469a301c1051d4113060bc85090aae3bac39c878b0c62180c22383af09811ce60bc85090aae3bac3c58e891d5a326a370c38b1d811b7628d86db894a38ea35cc19b20751a5e0cd838d0ff519d61c68b868cb7192c3584659872e0e4204ac4a103d6) (ReplayFast.packedGroup 6 0x104047809e8157060c0c2810c811f02cc09680bb011e49cc0558efd14ce0424238848108f6064a084cefd01d6154c055857f251620ac3f38c91021208c4117890f12020ce430888848213299c015810901d6158444e80ab096a07ac2ba845906b23fcc54e43598a2a12d42ba81a10a020f142a9857f103e1ff453383930ac202ac0f583a508b6115c55484cd0caa1054308833d06ca349456683592235064e89f8acf03822e5a05dc22701560f544eb85530a2a13f405d857f083e11c430792868177208405d810912623e5481888a681773ab474485530a2a1d3c1e0816b194e12947ad89e2811f154c0558515096a07ac2ba89b1110e22241cb889d0ac20efc0d08459133a14041e2819301d60e942388473132e3b9c28983b7077a0f3c3688183011e384c23780bb19490e962a9857f103e0f244104193815607ac4448887077e26740d083911bb20e241ce87e512fa15fc69984710326265a096c0b301562bf44d58453025a145425a8575034207ac0558945128222742b084590a020f1407583bf15ce3bf41d28ff3154a0fa464844598dce2a547098f9e87d31f743ef83c98ffa0f4c22b43a588e211dc56b81938c1e144c1db81c1081904b6229889d01562bf44d58941128a27cc0cd89d702123e540bb83c1194e1b1c3688c8716de1f7c3c58c910746444c1e88aa5063a2b1c56b864b07d1027e03e8041016607ac2ba8193074a06841e4812d24e603ac53385610aa614540f5857523c62bfc57491ff103e208441587fd07a61f9c84a8c9115b22a9c1db809f0c2a0d947df412d8342145425a81eb0aea25144a08afb15fa22742b083311e521f743ef87e30ffa1e141e58ae708fa49cc075812d00de0f4c22b8fa3078a2b5c7278ee7076e1bb43778fbe87a712d429984150e2215321e4c515096a26ac44388890aa622742b083c907973cfc38e8e13152a0f4a1e4c9af1356267423c857f10561f9c8a2898306ca36c425883b7013e18547df43a5872e0e941e4903113ed0f262a991e2874b24fc4a18afb15fa27cc19883a302ea1f7c6458ad6872f26ac818895683271b9454b839703d61c6489786590a2a12d42ba81930342266428085eb08ca08462b0898c8327089c1cb81eb0e3244bc3728a97074a08440158180816702cc7a484488167130c02a844903321b940c986e5152e195432c80eb11fe2bb419885591246249c23e863f0c6a18cc79487dd0fbe1f8c3fe8e890f0a116422d812b0a6614c405983c90796032c0f9885f02e21b243ad44c3815611220c9c3a515b901061b7819300810d8e3ee8a5b0fbd064e0818393188a275c1c6819306ce36b20c9c38d0dbe064c19d839d0fba3cdc76583630f1a1d12257cf0313e112b629f81db1dd912a609c86b089373ae41ce84e109ae3d1222ec21508b907fe0c1910c834f11a4015404186de010204ac57503d61c4c944404180fa025405584490a2a158408180fd07260cfc24d8fb10c9a069c24b8025008207fa24bc23104660c4a04acc4500fa125c04a44a597e6398a24bc5651e92112436a84cf0a2a39b40ae89d6883f154c7318f690a1627821b0c4a10c0d0d66015857504623e545f2409580fa02520ccc05515dd02560f5857513ae040c07e839309da13cc27e81a7034a180c0158199083e11242b0835913e627e44fb88a713ba154431b8327012a00944f0804107821a6c1c3921486b315d40f581030726275c27981a7034a13f4301841f0056064c27680fd06b205dc1b0850d0a1e250404a8ad688930154578441f805603f4151833701ca0c6418985a121b217b4012808b1c2a08ec0a8843505d50d8639f832710a62bea1accac3121e2b1c012841f0e9d06664eb84fd0c0600ac0d281a7072603f408181eb0e3223048978655012a00940c0805515da2bbc56889e915ba11d428783c71dd214cc22a8ea70ffd06061e08edd194d05e608984a3064a2e1a097c02b012501f6252807c81e3026c256926880fb39ec03e819902f20d84389835906ca06044ef927901e227ac812812e830343b41ac83610e26060447c860086b340ac4ef90ed06c21c4c47c88fb178e060431e856506b23d4420e84710d8e1124261904c86c343b4546857d092d01b6049806c82f301f40cc8e7b06c212a40bc90ed095d14b66fd8e7f11d112be2578739139105e60bc807d03320d842578221097a2faa254c4a921da273a254d1470e261d047ac89ce86c339ec03e819906c23a0c78185f486c30d847418497a0562a1a1b0c5770d71066603e8e7b06c214b40cc872086b314142ab857b1c223e5c41086c7075e3a2424b419986ca19040cc8df310561f9c9269025074506661b2864106b2493481284a9019a06040cc81f086b31c4c7ae8aa5249a060425480cd046e07c43cb87d106b21d063638f508e4301f41b087210a591cc65b783ad205a00aa320c641188a1c841b281eb0e263d742918efd0726493493981c309521cc439cc38d1da51cc64bf838d03020c7c11b8c5f18a60bcc846823d1e1a0e0c006929c8e4307ac389839314ce44bc0158bc70c7a198c8a846419eba264438981eb0726311489788890302191c7a886010da61b3c5e38b6f22a118063238f510d8e1b4c36786f51c222dbc23886ac8a5b0d843ca860106c201f473d84a50c821c842be873115520cac0c085050aae49cc53380eb15d6))))) (q (q (q (ReplayFast.packedGroup 6 0x12b447c88fb09ee1b9c37180ba83a7295447c88fb0c0a182c3078a6f0a163da441587e707460c7c53181af0cc62a548fc81c3236d06be15188e482eb154c04c834706ca184414a824702ea0e340cc41758c220d1c1b28099052a091c2a98175033313741ce417591f618441a3836501320a5414b8963071209340cc86d10dae2dbc70985af055205d418c838705c612a20ccc611068e0d9404c82950496258c28a870109fe07540c181850581064e3ec8e8301da06060c98f030301064e81889ce830306544e6416d8c1e03c2095c09b1cc101b6003804102da04ac7418e7b00da05c65458f03151101b62a9806d151a1b7c1c6839d0fba1f94765897d20be1d142bf889514ee1954238846d14d901b62a9806d030245143f2897d0afe225423c81711e1206467818a6e83033c0c52a406d86ca026419d8963243e0604083848f083601b41d58468830300ac036c36501320cec4b1889d0ac203f403686d1110216bc20e8181070e36aa0c0c0fd06ca026419d8963125603948a4844b04763f8410c8ffd20d501b61b280990676258c28a86ff1dde13ec0c1818500d905fe0c2874e82eb0df482e838082e32994470921e8257001c0958007008205b47418a83150a156447788ed0dca15cc28a84b50cee474476e817114a248e48a287df1d1212b40ba8f5b02d646da0bac8ed11de1b948e88edd072a14542608a5d05460cdc608831303023bbc0b0809282e31b948e8867b14e623b44778edd0caa19dc1ca85730a2a12d41b2879d0e0229a442e85f3078e11d40ba863714ba0a8c0b841758d2a1d844278531151d05c619d88ef11da18c4072818105d6024c137831282db001c1108e7b02563a0c0b689cd032a2a320b6c16d1e06273a0b6c5530a1a398c40f882110561ff474487e702da05dc81788471eca07c41d184df0a6601bc063831d029e45f40838a7482db398c41587e710423ab4744881f1d961ff4286855302ee40bc4238f651eb607c41d184df09c214cc0378727018e0c743428157029e45f466f8fc108c629e2095ce8301db296454340cb91da1b9406580cd8da21b5c06440cb91da1b9428a889d0ac23cd437480c9902e4742055c3cd188d01ce02a8e8314f50106003807d033239ec02a84491ee229ea003c07d008201cc00380951e923e6c9268f5d0e3e02ac47f871f249a128c06683930e2607ac2af8575071a2d6c8d08c20815723fc25180cd064a11c44f781770f06127456a400780fa010403987950192001c055902b096a07ac0658fb313ea3adc53087071a3a2792065cfb312a903263ca902b11fe001c05589ed15e60cc4530867515c240e456940ab9e06001a047c41b00e30e4c087816d08d1001e3ca808f01563f2403889f9000e40ac4fb40078ab23f2445388a51152156c44b84b503d6146c2ba833110c2278424183a30fba1f7c06587fd1d123ab41e9816b02e205fc52686c70da21c8c39280bb0c6a18cc29a87070e1617540fa8d1d106203244f3800701da3e8a065c897114e156443089e1090612d42ad889d08b22294454851b0fba1f7c3fe8e891d5a321c1e981f11eb607cc39386c70b6e1b2406580c903be18cc5268511002a057428083cb078a0f5c4f384570baa03b43ad4071811e02ac8158fc900e22bfc198890b00f2218456d407183d63f242ba886102ee066c03886c7190e1f7c3c58f2917ce2b62038c89d0336156c44b84b50a3629345c8851123220ebc00a815902ba116428083cb078a0f5c2ea807115b201e428783d1250a1e42038c55906620e8c3a887df0fc2143c7448ead190e2a6448a8917108e3d6c39386cb0d9206b40f08070815740ac7e489b1135e3f244ab88870ab6225c25a81eb0a3615d444e845910c2265c0bb85590ab612d42878ee91dd61cfc29a878b0f1e3ab464387f90e4e1b1c348868f149a2e4428883af02ba3bc2047cfc915ee33bc4f788ff03a64a1449989350a360cc45588f2902ea242c55187dd0fbe1f8c2ae8ad500de18543fe8e890f0a2144292849d0822211c0f88ae3078a14cc7d34073811e010403e807301560684389812b0322133c0c1818506b104b61c68363073d04ae05588ff0e2607ac1c9924d14ce49cc89780eb00aa0e3436f8abd15ba0c94066839b0fba1f8c765878520be04ac576847715a23d448ef86d317fd02ae096822711fe01541c68393249a0f540878cc5157a2b741928a6119662bb419e836680e7023c020807d03260e5c0d78f03071a1b7c2a981eb0726299c93980ab1d6e0e7429a87070fba1f940398f3712fa13347b482a309b23cc41c140ab81d600ac1c68883133602ac75b839d0a621f743fe90950a2626520d7c041035e023a1cbc193072e0ef41c686df0342145425a81eb0aea0e4c533927300563c0c49d8ae501563adc1ce8a610a6a149c3ee8af900e63b2c26687450672195488d889d0ac2144c22c8be4877b3c0c4d4435983d60e4c1ac43979f6612ba0c9c0551e062bba059c66b1fc9023e020807d0166064c0474359a25e3fb20c9c3a5025a068426781830326154c1ac8fd1009606447a491e3072d0e9636a8f52872f07ac4a48bc486b33f44267804b03223d240f588871789064e267812d030606847e8804b03223d240f58941178904b67e884cf009606448c88c311f2a275a084ce6b017712d444e8561013f384c927408f80fa) (q (ReplayFast.packedGroup 6 0x130c2608117108636fc0588c3d095e357a26cc5cd05b22e921f7cdc507de357a261c035024a405c06c44c1806a3f8c1d844af880a0c2c6e082471b8912b60298a5f187912a601a82bd18f638ac06c44a585f230f224ec1370149126e1ee83b08933357c05890c28853344411c81d3085111be2f082851ed507de60e80291af604846888bb704c216fc0fb80d888db0e3c6dd43e384ce048484e8d5f00520f8c2d990c119ca20e469e876b240e116e1818c3c88af0c0461e444981b238b49164417816202bc20b442984aa37048678d3c883f2db43b74417949e30f21fdc3fb1b79105637a8daa88271bc491c43ef861630f21f5c967145601e44df43e9815e045406743c984fa09fc1e443d39e2e36f202cc5df00b209221e7d09b1a790f361558348879348546e043c585f634f21e0c2731a790c1e1838dba877f38c486143bd8d1e16c493043b384b633b21cfcd1319f105860b0908282ff10a475540c782fe031a1cbc18103ad0e0636a818a821312d4084437d921a2f021b1c38b1d01079e0d281e715350d1e19d8222863f050409e81d0858335c41a88d0082ab45740aa429b8bb6197a123c5b118fd086e017880683eb1a1c59f41f389e6247a0f8c25f240901f61d5807c83c31c6444d41df805a31aa0eec13110e9074e2da890282ff145c0bf41af8cca1984335802b0b5d064e4b187288323097c5c2418189f23c7a0bdc5b5215505e624a926a82eb175c416417197a2405408d8802825b384c334915281ff11444a640fb822e2dd2064cf75019103c6209907d05d503260d0821501f62fe203ec5990b521cc203dc3ab075a105a039c71306b101b607f874a80831b9403686d100e5001e020902b000d01ce37287191c3d001e0208073000e01f40648e8300f5031e72580ba80f701ec47888f3018e49ec0b840c791e623c4372871902ea3b743a4407b9cf6031c47a807b1d621b54267927b038608d41178cf880f72a3436f838d1d6e0e7429a85270fba3b2c82f8a77025a03c442d833100f60d9419a8d78825b086c24c40c79cf6156c28d871f025a1b1c75f80c71e5603c2063c5590ab63ca442f87dd0fbe1f8429a85310ffa3a247568c870fee07d4391816b018e18c48748513075e05e4537412d8ab21c7c2ad856f149a2e440b583af13a203c4198812d076e064479487dd0fbe1f843fe8e891d5a1fdc25681f11eb60f4c06387270c6205e60bc88c714f105e624183c71f46115408a868107d505d692d90fc819301cc02080070a361e8c74f4073808201cc003807d019249e447f817502f23e6c238851b08422b7c3bf8737157d05e693c8bd511fd05d693c88ff02ea2a0438f8eb70a4e1cdc0bc417591ce23ac38688188193001c02080730a361e8c75840739d06001c03e8a7f1e0605ea020c04100e60e940208073000e01f402a8a7b03ba0e2c6fd915f0f3e1e8418e8e89153205d40c080c9157a19244a98385054621320c0c9250e3e238c5f14175863a08840c589e90e7605dc0d6836703e204843088ff911fd032653d8a9f071614b2039c007008201f403981750192133c0b58f0501da1b5454581810ace298a0c0d1550fca25f444a91db14dd05d607684cf02d63a0c7828a8681db3f441d484cf0daa158c28a84b50ae61b9477b8fe70e1a47c474385c30df61cd43108e9706d21b142d7919106ca06ec1f787048193133c0b589a2810b149c24d40418082001c03e80c91d06021411180ed00aa1f6407885530fb205d4546838d1e0a0e740b587e50a2625f44178a6c82eb154c3ec8f0302ea06041d187e512fa20bc8ff8a6f233629e20c0c67f06560c9452a8a6306ca18441518ccd1992328c14d85d70c3e1f6a0bac66f14f247fc41587e719222954095c365199d03b63ec80ec8193001c020807d010a01cc74180c91cf605c42a991e301e325ec78189788193148c1118975150623b454280ed0ab21b9438c8f290fbe227474480f10da20322078c561150625d425a8ee7095a29a479f848322f63362042ce8301e2021409587d9030104ae28a80ed11da23bc372916f237a01b41d940f19d06271c8188a7a810b021403940cb871621da042ce83010a032c2a9903123c6272a065d03112a1021606580ec80833a0c020406d8a2a1b5c30586fa8083001c020806d03261f64076855302560214781838d1d6e0e7429a87df0fca3a244be81f51ed20cfc063850b169629b2042c0070256154c546808514aa078452a88f911f6154c1c4833f02ea03c4537850b1ed220844158ead0fce0e8c18f8a63035e1b1c36886d70e4618c47eb41af867e154c1c481750a2a077a078c09b01e206660358e6082eb2954302860f14de142c7b4882b0fce0e8c18f8a63035e19bc3518f8714f102160d5867f0a2a044c129809906ca18447f58fdd1716332438080850992331a095c55302ea074c0f982c114a60e740cc87e5048e25f47b4833f0a1604ac53642c18aa61c245dd41f3871a074e0ba855314aa074c0f0c39d0fba1f9479b897d1ed2142c7ab8a6f048e026c19f8e6083a72a340ba8a5511f2154c1c4833f03a61b1c36886d716de07840f98a63211a0c7c11b8d0083e70cfc15181af22360c642f88139020e03c43588a7922ce29ba0f0c6050dea36ac0d7838683a70cfc1c485530a2a074c0efc6fb0aa6145427d80f114de142c7b488211d12) (ReplayFast.packedGroup 6 0x210422687ad219a000c40a411f8d22047c3e48333108a4262101c255057616ec916883d108238f43d690b5000220520f1cdc31af601346df86911a220aec2dd81e3061e0c1461e8d5f03ef187471088f683c7370c6bd804d1b7e1a4468882bb0d6602dc18182e9143d02de6e28dbf00b330f42358451146501366e18d7b1a22013460e80591a7a020c6e0868f04c6389430d861d1b8a0c146af4059806635ec15d85bb04aa20543d487af0f6211343ba875f10aa0162041d0cf005d0166728922f07dd01366e18d7b1a220aec2dd802f086636f401c804d1b821a3c13188150f621d7c40e8aac809b344401c8dc31af60aec2dd85f3009a34f412a881510d201d43d487b10a0e38f43af922f1b8a01640fb8d5e80b311c40378b5316ae0c2c61e90b900b217741f687f510260d741848dba809b017c13c8510805f35ec5e080b7009a020c155802f1b7e049c0f18c1d1906080c6e0826707ca087c61e83030f6634f210fc029015e481c89d80d084072f046bd80b7009a020c155802f1b7e078c60e80291906049c6588d3d00a6096c1018dc50d3a07341858c3d02a202bc06887730ede1da43bc891101ea11d42398f9b134d080e12d805303c630748ba87b90ed624441ef8dbd07b6389a0f1c43f113e36f412983df043e37043499292805f0aac2e6822f086210e46de8c1d190600bc090862703c6371434f830b187a014405780d10ee61dbc714877923d237042f080f5089e0c243a641e38c4e10e460e84311b7a10d41f18dc10d4e3abc38984150e69020e02680b7178235ec0418dbf024e078c60e802901b21dcc3b787590ed21134101822b1b82099c1f28911098612b2115c0b7009a35ec5e0808303c630740148dbf024e03643b987590ede1134101822b1abe425c2c683e11a7a014c12d824887c31a742f086210b9a08bc187826f0e0a0d8e703830d0e9908ae02680b71af62f0404181e3183a00a46df812701b21dcc3ac876f089a080c34e8779059a0c2c46d8c3d02a20c1438f8051015e34f4251825b1316130c23980f4840730745e08d7b1b8a45d469e84991b8a35ec5e08dbf024e0b341818c3d02a211ac228898683c72f040418dbf024e10fc172889f1b7a0f7c0f1840d142d078e017825304de34f402980810eca1d9c71e87ed076216241244083886210e46de8c1d005e048406c87730ede1d647148769089a47a46e080831a7a014c12d91751b8a078c6af90970b1a0922041c439183a10c46de85e704de2b141ec83b10b16425c5d08d5e809b02dc5e08d7b1b86020c60e82bd0052048406c87770ebe1dbc3b987590ed2113442a8d5f057a01346e281e38ef20484014830b187a014405783051a7a096c115807f01e6066c0f18362809b48bc8ba82470b7216dc69e8dc11b7a371c137804d2239020e6e180b7178235ec04182ab16ce0f846df8203060a34f410f8dc1018642a40f8420397820f846df81271b8a080c7138253043e37042d883e509ba20cc41c8e3d101245d4243845a87c32f042198dbd040637141828d3d1902370410fcc0f1b55080e6de85b917824a9c6e0826701f348548f4919d09b9020e6e18d7b010636fc34880f9143e1adc95380b681f335ec5e080831b7e049c6e18691016e039416589671abe1acc35b80f9187a014447b80b50e2e1f0c12d877b0cda34f4079896b061a11b207cc0b7178235ec1878d3d04b6080a041cdc3016e2f046bd84331b7a16e404192a71b821a3c133921516c647a2041c4331b7a16e405b8bc11af60b2c6af861d0106370434787ef23d1020e05b80e51af62f0407c8dc5086636f421b8083043e094c686421f816e080e1ed895a8107178435180b70b8e2f0401785b9045e35ec5aa8b590236334c61e830f08c634f4029825b07c20f6443083b10fe61db404181ab043e082410186290e990f8605b85e10d46171c30b83db850636aa0fbd2410f5103e62198dbd0b7248bc41e88411c7a1134714917523d234f46e0826f21c20b2c6af88f7196e30f205bcbc11af634440168261016e03e460e8bb703ee04846de80d908621dcc3b787751b7e1eb43ac844d0f9a42842c4858b07b63714257830b060a30f485c8d3c87b7048456440f99af63444130802d087210fc6df8dbd024e16fc1ef88690762323c3f9876d155e020461e805309c102de5e08d7b1a2209840168dc3057620543d78775016e2cd460e40b79af6370c68882bb178200b413088150f561f2c2798d7b1b8634442dd82bb178200b413088150f621d7c9178dc50f5e1fc43d48779089a38f45a98b5708e210cc6de83b107c20f6c29a8c3d0236014447b8d5f060a34f418490b91b7617741ae838b09c603cc07c8801016e115229acd111af60aec5e08261005a20543d4844d061618946af41f583ea1292299c7730f5a10a2296c1cb044d0f8e34483e28a4b1494054446f8d4611ba22dc45b1a7909c62da8dbf187a371434384510c3e37f4424883704e2094c918852590de36aa138c5d7129a17f469e83d904e248d228bd0490f5238f422692251cca34f461e82791fa9144e07f8c3c806f0ec401b8c6e8a2300ec09f90d489f717642fe881d244d13ce6df8691217913861818d3c89bf095c1778d3c89bb1a0485f44c380520fa489d8aae898302c430e8c6f0c7200c471744afa12e357a254c3d90b7231ec15e84a90fe2))) (q (ReplayFast.packedGroup 6 0x224c16185d10ba6371c6de85bd230a31ba02fc0371b8a091c4218775108238a441e8e3d23d236f402f80c31a79017e000826905de389c6af82d7183a02c401480d6806f3714123883d089a38f40008d11006e357c7328c3d05f234f412c922480b300cc7294037848e21043d68d1103be2f0441e8e3d0002001469e8259132642ec60e8c3d058a0772017cdc3005e0df400088a1183a00a402f827f05863c32017cdc31b8a0004688802f178200dc60e803300b2017e8d88d5e80b72acc06b40599a2200046e28dc3005e2f0401b8c1d05160bbc69e82f3187a24146df814b080a02a46d586f5038a371c1ab8c6e806f0a2c68885bb16aa2d6409e80371abe016461e8e650f8a36ac3af88a3245a36fc202851102b602a202cc5bb00b63f5428883d9080236fc6de922d00721d8c1d840379a2216ec30d82c505e60bbc61e8d3d0bb600dc6df8683245a1144116883c806f0a2c355402f9a2216ec6e28001005a00dc60e802f1a7a0be40028c3d1abe2d0c1f440378b76371400080591abe00dc2dd82f9187a39943e087c51c521d7c91689091b7e36ac2198dbd076a1b3437a8dc680b316ec00280379a7a00be12b8c2e800b0bbc000c02f006e020c01f85cd016e35ec0028dbf023e3704349808300b200dc0178001183a04940b78d5f016203543ba87cd0666094c12e8d3d00be43620b7c5cd007e0b341858241187a09b41e740019af61a4c21f889f1b7a094c13685b307ba34f42ec85fd106620d471e87ed049200041d8411f8612020e02c80051b7e00dc6bd8d1101063704349811f176e323c182830b087e34f461e8dbd07ba05ea08fcd111af6020c6e08263000a36fc0b780368107344401b80590c4200145aa8b590b82178434e808305562edc64781cd061610bc220823306ee1c4c3a6873508d20eac74540839af600bc01b805902ea34f412a80051b7e020c6af811f183a00cc09280d90ee61dbc3d6844d172a162c847411f9af605d469e8255087e36f443483d9023e1c120bac69d0bc21704310823104f21c141878362810701640028dbf006e00bc6bd8083183a00cc09280d90ee61eb43ac830b187a0c1469e82550995020e119869d0bc217043108b5516b210bc220837706161d346d58e07051a1c1202cc0051b7e00dc01780590556020c01f824481070aac6e28d7b16aa2d646888bb7191e10fc6de80390b7e020c6e0826307ba0ec48ce90c0810711042178377219e077418d4059800a36fc6bd8dc50d1600dc017808302ea37040f18d5f0c3e016421f889f1b7a094c13683dd0b6613ec69e41e3800a371404181750d6a00dc6df8d7b0d160b3450f4175800a36fc01b802f1af648cc86e8d5f05ca016630f8c1d212e049405880590f85020e0028dbf006e35ec68880831b82098c0b7c16f183a10fc09fc9291b79020e68880051b7e35ec6e2868b006e00bc0418d3d04aa05d460e843f027e36f46af886907b2145a0bac033024a1d4c06c413f85a623f408fc28d1b55045e85d914101a100160178005006e173401f8117016f0aac05b4117806e10e460e84311b7a00d46bd81171abe02c420f80d6822f00bc00281171b8a08ac6e080370b9a00fc21c8c1d086236f401a8d7b059a0c2c1208c3d04da39445cd8d3c822f00dc00285cd005e00fc21c8c1d086236f401a804d1abe0b3405bc241050236aa026c0b1077e035a002c037087230742188dbd005e35ec5db8533000a371401b8439176e30742188dbd006a35ec72880d7187a02c408b4005806e10e45db8d11183a10c46de8035005e35ec21487a90f5e38f43ba8e5101ae30f400280b11abe0c0c69e8255216900de6bd8dc306ba370434785b1006e36fc0268c1d057a049408f8dc5016e34f412e85d92136080a08fc5b1048e1124421800300b31dd406a404d806e36fc6e1835d1b8216c46bd868f009a00bc02c80b71a7a09742ec811f05562d9c1858c3d0b1e1eec40e85fd07ba36ac6de82811c4d047e08f8202822f0c2c6af40b79b8635ec1878c3d060a357c5b381f680b30d7401b86b71b7e35ec6e18dc10d1e00bc6e2861b016e0aac5b380591a7a097407f81dd187901666e28dbf0606016205bcdc31b8a186c01b846706ba1adc6df8d7b1b821a3c017804d007e08bc05b8247017204c402d883d0ebe009440d87cf022e34f412e829b02ea11dc199411780b600fc5aa8b5904da02948928521033e44c201bcdc306ba37042d88d7b0d1e01340178037183a0af41658dc5027e34f412e85d903c6357c1858c3d022e426a165cdc3005e01341ae8037183a0b2c6bd82bd1b821a3c30d85d7048e20f44218e3d089a206c3ba82e91a7a09742c792250cba30f46af838d060d0ba601f805f04da0ba40528c3d022602bc06a42cb805e35ec25483fa806f370c6e08433006e0f6c2d88d7b0d1e04fc69e825d0bb2078c6af82cb1b560a0447e413f80be09b486c40379b7a370c6e08d7b1b8a00dc69e83db04ba175c2d8868f048e2e344204037827e00fc6e1805f04da029405083d9006e0f6e155886d16cd00de2d88247108236ac71481c5006d0d760268309921a00ba174c05b09390aee71485bc84571014237416f824a00cc0b781d2840730f41858d5f03c7187481e9226809b370c6bd804d1b7e1a4468882bb0b76078c69e82550406371408f8c3d0616357c30e8639107a) (q (ReplayFast.packedGroup 6 0x2f0406b8d5f005e307401982b300b21dcc3d68b95047216d46de8dc105161004382402f85f634f468882df027a0c0461e802f1b82176407a92011c3900be1458b0a805b34440028001006e1a840178d3d00a6016c6df80d71abe00b460e82b300b203fc3b98dc10ed217042f0891107b2498c6d5402d80a600b421f8dbd0b7e0f7c1d887f30eda020408e845680b7344401b8431087236f460e85bf01ae357c159805920aa428201bc0050002370c01b8dc10b62016c60e805f016e094c05a8bc1010636fc223868d0ba6389c449912b055613046af4083800a000405a8bc1016e094c6e180371b82016c60e814b06020bd461e8d5f015e0adc86687c30eea020c01a83fb0a4902de00080051b8600dc6e0805b183a0bec69e85d905f634f41808c3d05ea357c30e82b7084502d601b8dc1005e34f400080051b86016c60e8029016a30f4057811501a21dcc3ac80c2816b0004180800480bf00dc6e080050002344402f82590789017e00080051b8600dc6e0805b00be307202dc05b1a22011416b80f900b6344417a8d5f0c3a02dc5e082fb1a7a176416b82fb1a7a0bd46af8c95187a02d43df8e1c816f016c68882d705f634f408c80b71b7d04662198117990236f205bc1f1106a1fb48f483d280b70bec69e825905f634f42ec82f51abe0ad430e842308ad00de6e1800500021a942f0802f1a7a00dc60e8117189202dc000800505ea357c15b80b10052016a08bc001000a00bc69e8037183a370c68882bf01ae495c6af40d780020bd400240b7978208ac2008446810702c415b80d680bf0afc4c987af0eea016460240378bc21a946e188a11a220bd46af861d056a017c1298dab04ae2f041808c3d00ae02d414e87c1010600dc6de4083807202da02fc8a11a220bd46af82b50bc21a941808c3d09ea1ea42978239178236f4145803788021712017c00505f60002002c0011b8a00bc00284d9178200dc6e0805f1a7a097c0418c1d082e00a464090c91b7a1ed421887711b7e048c06840838bae2f0421c843f1b7e36f490a86870b662cf48f4405f806e3704000802f000a13645e082d904d2227c7138c1d1b7a485420b85b3214604542524037800200bc00282d91dad00160178dc50002344401b805f1b82001469e8083187a0bcc6af82b3183a10e421f80f51b7e36f43f8868707ba20e458840839a22017c6e080051a7a0964114802f1b8a000402b90bb0f6a1dc43f680f5183a105c019808301a204646df8cd3086236f41d383b50eaa12f40ac817318de00f44c440f58b6a10e421f8dbf1b7a00e424d40059b8a017c6e08d110b6a00dc0178001000a357c1598c1d087210fc6df8dbd00720f741d887eb103607d2041cdc11782341c08a821f07ca48542188dbe80bf00dc688805f005e371400086a9010634f407a8d5f0566307421c843f1b7e36f408b8bc10516047a08bc5bf0072095c02983df23d642d207ac001005e344402f8037010634f43548dc50c4e0bcc7578c3d00ae045c60e8417006604fc06887730ede1d643bc90bb01ea095c2288124827f045408c812597822cdc6df41178aca00bc69e8b5516b210bc1bb87131b7639641bd835a810717043548dc505f23c8461e83d905de357c15980b5183a10e421f8dbf1b7a114401c85bf07621fac3bc8083219e2f02041c051023a03d201bcd11005e020c6e085b5022e357c01b8d3d04b2049460e805920aa427a092c439087e04fc6df4037805e03fc5e08dc50c3e017c000803708720be401d813d04e203a207fc1df0f5e1dd43f8805923d203fa08bcd11010637042da802f1b8a00041798c3d000a34f412c90bb0f6a1eac11c909f01ff36f421f8c1c8107344402f802f1b8a000435480831abe187c07f8253022e34f412b8bc1023e00de60e8417006d047e09e8348822f00bc2e080010d52371417c8f21187a0f6473287c10f8638a43ba8059183a10fc6de80390b7e0ec207fcd5f1b8a23f41458273178234f41bc90c9183a1ed421f87ab047236f2041c001005e34446e282f3187a020c1778d3d00ae36ac1fe8c1d082e00cc06b87730ede1de405b8dbd086236fc228811901e902de7148229074e0ed43ab84bd02b205cc55d8c6e8107344402f800105e630f46e28bc1005a020c60e83e90ee61d6426f88fd21760f02041c001005e0bcc61e8051087210fc0028dbf1b7a34f408e83df1865017e0178dc500020aac16f82c7183a357c20b861f006f469402c402f8002370c01782ab006e017c6af82b51b36344202fc2ab1b36370c68882bf07fa307201bc02f055637146e180011782017c0418d5f056e307402288a11b8216c434080b7006e03e6129823c816f22846e08e27086609a46df8d3d07ca0642041cbc11b86186c00082ef1a7a02dc6e085b10d02097c01b80f9183a00a40418c3d022a02bc08b40b79dae000202fcbc1005e37146e1861b000234442dd82bf056a30746af805f1a7a095c05b8dc10d0200dc07cc43305e6144c6df40b79b8a095c6e1802f056a357c15f8c1d0c3600040418c3d016e03e46de84331b7e1a0c07f40f99b860afc60e82ab04361aac6df40b7851236aa041c2f30001017e6e1802f1a220ad40028d5e806f2f0407c8dbc805f37146e18001005e3704123883d10821134714803700be2f040418d5f1cca430c61e80b1183a0b5c0ee408384fa) (ReplayFast.packedGroup 6 0x3b60768101099a05e451181fd20e214142868303061226d20fec179144603b408084cd03fa41c40ac850d0a1626d46508a1683fb056450f847f1e12285a0bcc0ed0dca05e48eb8a1882f322dc45a847308f2285c50f8c8900820c82080c8b50202287c4898101143e0e9418181591be620ac3f38179143211cc3238a1722ae09e20bccdf3103e288c0ac81790cce27f20bcc47103fa136c32a80eb08d504062388159116e22d423c847f060e286450b89fd0aca106c28f900123b604040bc86550606184c1dc81fd0ce2288a183c15908f211fc50c8f25142d03b61838a230616133407683219da60c0a185ced122110c1e0ac88b522f226d418585050a160c1c181430b82b231142c0902713f905661858a1d02b2257419989fd0692288c797881f19c60c8450b8485220e287a1a4d1d902b10cce0ac810f08a60c2e64b81598616056443987d4861705642518fc91301056650c895d143a11ec45b88b5061627f40ac8a230642207c4158ecb0fce0e347618c8d0f0213341c98a1f11fa2f8c1138cd4864b1c2442b43218fae44246718303099a476c50b415992ba286450e830b13fa11ec32c80eb060a30243368a1f02b20e8a185c38b1f890c2650c88b508f611cc4ae8307a43e285a182c7dd0fca1ff44be90ae8607001c50d42e5863a0b9417442fb87e20ffc28042f5800e22c2152c23305490bbe59d8b6104ca2c32144c2891b06362c3418d8c85130a2434686871b210a261448d8485d32ec434586911bc90b9634486931bb90b7e5b88bfb04ca309a0a4c149026a036404542d9a20a256a15fcc9319ba0afc5f642d78a1a142c4db41098aea14540f5810885a7129c32d427381ca158413942cd8ac218ba097c107025d0a9e30491ca82371b9c15340fba28603ec08d812117a50b2e30491cc858f0c8438142c387560ea4204429b8a460a6c37e86ff121a3f7212ac255058648641d942c59afe2f0c0908c2084ab0b0c5ce825517510b0e5d992191a010ace2cb834e855f11e4242896084e70edc773827309421b442b442038e121434101429d802a303214dd267016a073a146c57908fe17dc5c941b3801200540d942898d02361a143c4b518a109f60818393063109e6307914a81571254055405f84b2017a002c27700090136157804c823b0d947bd4115823a0452139c51f06c103e637180f880b71b8c02d41f389f207ca03ec5ad00f909c62b883ca836706cc0c3426d89e211620e3c03d038d09a60a1892e84af1b9c74c4249815e2372123cb6916d50436087802b0219085e1c78216848b001c4654241a372270a116c007141108ae3758ce7210d08a66018c0719a1087e60582bf19ed086e0038a02842f1f742018e1b1d9614a429390f8842706544e0420f936e3c244dc41ef8a9e07ba101c5511d2907de28a86fa83e3306c6bc82bd1b6d0556143870281f703ec5b8413f989e12fc6704133800e39ec0f8855d026614742c1847108423c6c795813f0e3e1cdc2518155016e25844b581592489055619281f70406055451b420381de0e2c7728f3a83ef0c945248a33071e2ae209fc1330aba3cac09f896b03eb3c0c4b4413f83e21574099851d0b0611c42108f1b027e0cc40fa8a3523ce28da0facac1027f2924519813f148d07c62ae8133042e1474795818d1e36108473d8a05066227fc5108a0882671b7409941e3800e28d20efc007148d056e05891a4827f1c240778ec48267157428d8587043a3f24099851b084240ac00389b91386253c53089be8267001c09f855d0a36161c10e842110c2056c39b809502b2077c51691730265077e0ef817b11fe143c0be873e82b740ac43081e30e6e287a09fc13f000e270478189c2827f001c09f851b084207c44b587b702b507c6781896914c228d209fd02b027e291a0efc67503bd078e05b8a2b14920fac192850f0d2d077e5308a2483bb17dc5bf41cd813a28520aac33124a1024e19b809302a9069e22182e7088906460038a00831b001c4ac417b800e257a0bac681104d05ce0588ab282df41bc107415b800e066c1e88861145905660038327066225720a5c007065a0cc44ad413f9e062922099c50f0e7d0496081916882470e54608411f869a0e0a08cc5550955045e0038a1523ce284a08ac051026503fe00388c881f3145436886fa81eb069491140d987560eb40d340d7801e00840c640d58b923922061cbf11ff900060038000816f001c4b340b5807e4472054c6ed0de6380401740a5a21a3ce2041c53d1f9902060038a4080c3148c1b3405f8bb216d42fd9075213d017625a8c4c80b71b44737403b8b3a49b201cc575251d00de7ca82128007035400180d8805f0294054852300c100b62269224800b179c37c8412800300040028037005a136416c8bc11dae3704017825f078900be0008005006e00b416c8ed71b8213645e0802f183a105c01482fb1a7a014c01c84311b7e048c1f280d12276020201cc001000a00dc01682d909b22f0476b8dc105f6045c69e402f89b22f0421f88a1113e36f46e08269079216cc8f4899f1a7900b60028001006e1a845aa8b591a2200b41298dab005e2f0417d8d3d04b237042e084ef0e0a0f6420384010de236f428080d7007216fc1d88d5f0fe61ddc01d8c1d00b30acc02c403b807604f402e402f9a22095c1e2402d9a2200dc0028001005a)))) (q (q (ReplayFast.packedGroup 6 0x19440764303800e28ea17ac0810dba02da049c09301d9039607280ec85db001c52442c3a49a03b203dc08103be01ec51d8551033a40fc0bc850b0d8e3b9c515407b80f6020215ac0071be6338c51d91db1455048e71390852116048a08cd0d902310a96003895a805b38f40164109854e0544247867c8023004408442a380220a92139c01104e5032600880c884230044108416f802205ba049c011012500e60088038806f004401b40c78022031a04fc011013d01060088040825b004409642a180220d6214ac011125509b6008826c8177004405d4271802209c2122c0111a0508ce0088a9484630044675406d802201b20ecc01103b1022e008808a844b00445f1421f80222a4210ec0111f29081e00889d8830300440c041fd802224720fdc0111fad07be00891c683c3004488741dd8022375a0e7c0111f85071e0088e4a8367004433941af80223a2a0d6c0111e65069e0088e12832700442d74025802200920c4cb8323560ad410f417786d62f8209ec0990529038e008813d01c60e5a091c0832215046686986ae814b00440e280a481ff13f4276880a81ab0a8c076407981aa12d403c838705c633d41b983750eba2d4421540d98c9a397206bc0110a0200e41038e0e81ab01e41c382e318da33d42e4912680f3035c0c5852301ae01e406a82c681af004403c8387001e2e243718af481672fdc67c40a38446333a03cc011001e170403c85e10c4216bc02d801100f21784310800f0b8216bc1c382e30316028c64f8cf88147004403c85e10c42028c33e800f0b8216bc0c58a6702d60e1c17182dd05ce18c436386ed01b2035c05040a38022003c2e0891c80f301e437691d1014601e435f871b0b3a17041c382e305a20b7417380b307260e1c17382dd05c6028c03c86ed01ae1b1c0b5863101420366099805b0c2a03640038a43148a28e451485070231036600380d9109628f206cc72310ca203c8268a3f10d6064206bc59d0b82094c65786170a820fdc02d81c7031502ce6bc838705560e0c29f854903da39340d380b304a6435c65740b39a1e357460d8daf01620a6472f904880f3028c1c382e319f21b0403c40a3870e0b8c5fb8cf900220e1c007892b0bc6179c17182d105ba1b1c44091d119520c541c980a1800e04cc4fd8a15142621ac50840878a9a3cfc2b9867c80f339bc8fc818a80e7139c27b86fe804741bc1b48f748043169469d401f96e20af45d9401d98d236641aa8db4801f0074011800f0aa2007c00388ad033a40fc78181790a1623543638c891171007611a823303c2003c0038f0311a9005e2868cbe801f028c03980230356001c1178021001e007411a801700f2035c043817d18ca31541a9884a80e7001c05088ad0022001c010800f1116068403940a180f2008c00388c300f7141481f4079845e08d436a84cf073e028200fc0790046154400388cd00f6222c2868f6923c6207c41588791c361f9c1d1839d063a0e2424b801f01d6040c05988ad03b607ea03dc007046608d403d88ad03c231149398a6711aa03ac45e82af0b2101ee003807b0716067446a8e8103b602ce1198235024501e603c80a3800e2342050c22f046a01f66498cc106a6338203cc0791cf6001c466800700462354456807b80220e3c10b80070b56169c11780cb06fe3af41d0887911160bd418e809906ca064a03cc233046a07ac67f4077866a03b2015c7a50a95008e09980fe803f08cc1189103020e0c4a009c0170112073c00880130365006619b80ec80230064015848f0b5a0044011812f01b1006600c8245205601da00cc07700f2028400c807b00fa21f200cc0a10aee007c008801900ee246c051807900f601f4112912d11bd0286059888900ee246c48c80790aee007c00880190146028489640b380ee02cc01540a180fa089203dc50d071e41dc50588710e861954233807b08e203ac49c858080f3007c03c4077803e01dc03cc007111901de00f8011003201e403b81770142146c28f822703110286050801f0056004401185ad0756161470c810d0439028603c807702ee233c00c801103fa007c01583a9048a089c0d78485105620943c388510142195434c85f309120626051912d11750286015807b233603ac7da88ba80f3001c43d4077803e00ac1d480110046167c2cc801900f2028400388cf116601dc0d68a99104606bc44b8519031222ec30b81dc835f0914490850d090a15ea03cc01f0056004400c807900de028c28f8615058611c4248824512423a4203cc007003e00ac1d480110046233c0d78227112e14640c488bb00f2120c2458b7c835f00ac0d7851b0b0906be467824512421434150904081671c64059401f8b5216b42cc81ef000e21ec469801f124209148f18f03119e235c0d7916e83df001c1768eb10606091438f802b10f622bc45f838b2052235c3728f0b03de233a181ca6700550bb60158a67003e088a074c0350099007e00f80e884f3148c73390a484d30bb407640e980560ea41d6927e803f004400f827901d200ac2d4802314ce0d3c134830305b632f400381fc8607004400f80e90b5200ac011834f14ce334c134c02b07520eb41d58e1704d2069c825906284f300ac246866f08cd07f643d8331119d05e61c591ce82b3085c4e24101a42e324a076c00701da0e3454940ed81da287428d86db02b1) (q (ReplayFast.packedGroup 6 0x5640208007014e25ac0478240814f020c0ac80410716001c06582ab06560e6c8b087dd0fca14a470d91d512fa20bc79d8a37092628b2047c08300820564037838b000e003c047839b0fca0d044be8a4b229e024e769850b147e09cc516408f810601040ac8007063a0cb4524808f145a026c129819902d9023e8e980838082020a045c61106ca04f203dc18300490106003804102660e2c037819d0682290c740852902f21b3451c84b50d8e0e743ee8e1b1e7603ac3f08a9903b61c642b9800f0ac246dc7738ca7050e15340b58a29009628c421684251d3a03bc4de89650306024c00c8ccb02a101061c5806f033a0d041ce87e512fa1f7479b8e810a52076c2bf808b001e40fc281838b033a135c1af834b00821c64003813300f6410423c808f050e0ba2047c06f000e003c8ec827312c1022e1c5819d073a1f7479b903f09ae0d7c1a5850b0a061f944be8e810a5215fc769806f0682386c79d80eb000e003c0998a3d144e05e4363820700f611e47038a2e80df01bc73c830a80df01bc0ac838b000e0c2c81f8ed30a1628fc8ed8a2c810708040038133148901be1858201000e04cc73c8a4480af0c5c1b5831a8083010410340458cda087a01bc2151fb1000e003805703d2005c1b780030caa041416b8551006e128417a857910561f9c081926f0726053418c915501a900de02b81e9002e0dbc0018655020a0b5c2a88103006e011417282f5187e020c285857901ca006441181511b1248243fb832d050a01bc506404580ae07a400b836f0006195408282d70aa2040c01b83d90116011423c86570106270c0728019033602fc0a84045808a28da045c103045e085422e921f1ec603d41dd818e8007000c7818056808b083c92991b28007040c0f4801706de00dc5228045146e11e40018a2d0942020c07280191b12054419681cc81070c2c6df400386de29140f4801700ae011451b84790aa2040c089822f03f20f1c2bc881f104a1ff4428845521ce14c407280190106000c1468d950c5a285406e823b0ad60872041ca450aa215e441187f710423ab428587250e4e1b1c366868f147e0f9c1d78ca680df0064081811303f23624612815102a6092403782150f723d1c053858f1a7d015e1b78037000e290c081927504250116247808e8007304c6ca8c39000602bc3b7877901ee03cc22780570cfa17b4698403783d2005c01b85650e3e044c2ba8007008a0c1c072838f01060b540688e39089603f407f832d0006354c6c98d810eee1d7c04540d1808a00dc04182d5071e0394183800703d2005c2b2871f0226094c11d80fd04d203446098d9302e6000a068c253000e044c0928c29000602c43b7844d053e430c30c8ded01a219f2092c1130d0a187434781251856056c00141258226040c0928c271882000c71888f6824b040c2ba83f904de24342f08313024a081470a42699aa635a4348868f1aca359c2508283078615ac13d40fd81ca15d422585430a9203fc07e8d531ad21a3c3428d6713aa35aa07ec0070226000c3b7844d016203f48668dd281ff15242a18c1318521a3c3428c2713aa30aa07ec5490a86044c2ba8003006a1dbc3bb875f0116364c0268ded1c2a03462f681031a8a13d4621408b8b7218ea022c00703d2005c01b856502260c9c7888123008a1c4c045833b1aa6304c5a28d81056e00d40588eab1b26034420e834d070a1dcc63082bb1b2d01162b28123006e0e7c022833b1975020e18380e5074209a404183091c71022e1cb8ef91e9500de2b2810306ba048c19d8133188a07ac1c98a9b01fa08bc01b84ed20fa079c44782b508e23c4404580ff03d2005c00382ed058631845f78a3886bb159418380e505921ccc1d0854701062c647f084cf0f790b0e0038f4305850bd6516865714490bb60228327060e0d72174c2e5146211d451442e588fe11e451242d7948a195c51842c385ae1602144c28905ca1a3c17441cf8b3610740e7405d846601720f4c33f0585037606e81e9235d0b0e2538103056a08bc0f5839301fa00da10ec21d13ad084e1098a4a856b011401f8150823f0b2408f42a3982e2f641aa8c2c842f31846b883551b2d02166f986cd222d005e176838d000e0bb415182ed05560bd40038ed3073a28ec10b84cf140a05ac15a89bf010a005a15ac2ab188a02da155c2ab05da001c7818a47056a207c41587e722263cbc1618a04855704cc04042a39e06291a091c2ab024503b615180ec85a70b4c076427384e603b20dac2ab0369049609280ec87530aac7dd43a7a2fe03b21d1d14901d903c607880ec852b0a5407643a1a0d203b21cfc2ab19e10e5e1558cb4872b0aac67d438fa27a03b21c3c2ab19e50e161558b0886ff2c1c076437d855620ea1bdc2ab23090dde1558e5686c70aac64a4361855642321aece3501d907ee0fd80ec86b7446c0764359855641421a6c2ab225107860f080ec86930aac88543458556414a1a1c64301d90b8e17180ec847708ec07642dd85ba03b216ac2d501d90b9e17380ec85c30b840764341870a03b2167c2cf01d90b6e16d80ec81cf039c07642d185a203b2164c2c901d9037e06f80ec847f0aac11f423d855608f219cc34501d90cde1a180ec866b0ce407643338c9603b2175c2eb01d90c8632780ec86170aac1c34309868203b206dc0db01d9038607080ec860f) (ReplayFast.packedGroup 6 0x3b41c14025804a04aa040c133000e010450189b31d920642036c06d0d161a446f6406d9bbe1a146f04025868204cc1118309044202641b282a7005a003c06a806d0da21b5c0c98081030a060c097808b0136031418b824b0049026e26484c704421b5c111809906ca0a9c36881930c56112a045c309001e0b8480e81e0810304cc11182211ffa020410c40878dca0332036ce7b0266088c18482210a460d940368615023a1744163406d80da04cc11082230132030c0408fdf01aa0c242918365005a3f8407283a3088e17443c98139058e168c084927081030354099822306120884016800f033e07841d1823b038e04bc8d7802480db04cc1118309044201c4433806c80e30d94007823080db04cc110836504460c2404c8611052e08ec7ef85d1005a003c036818f0da207ea036c3650612026430882971fbe174404581ed03061b6435e811f061a0b4a034c13300cb290c7818a4480c33c0c50a405d8dfa018437d405984a6188c41481c506cd01360268b1280ab347c63b83571bd5013e0b2837306d20832026c351168100f6003803b808227ea019cb4916720d4c5b2402d80ba013c01981c5007a00b402a843105c60b74099818b030e12f40ae89d7019e336c65e8c9319ae098c03a4033805a0174027833305ba00cc01d81c3010100ee027818b005a0154218805d05c60b7400783670526329c12686d1052900ce02e803306ce0b74171802d00660134414805d009e06ec0e48333060e0c841a18055013600b421882e3001e08cc37d894700b219f42f5803b0a0212f459d807516b901662b8914c809b017402781bb039201541a183210666003c2f682950972013433e8573035a48e2026c4b90ae2117c3718500806700b402e82e305ba0a4c2f68365001e0a54016804f01f2062a016c05508620174027834306420c1c199800f013608cc37a86f9194e00b401d84b70cfa42dc22f85010376062a016c05d00aa013c37a8431194e00b41b2818a805b015402e804f05a20b7401690d1038a101464c402d801e0b74171805d00aa0c841a1823300ca10c416882e7000e00b467b8d0117f6348c0748d16805b09540168bcd17662ebc5b88033009900b6455806900b2308c6158c01047200b43d440699ac635ac69592a10471016605880590ee61dbc3d6844d172a162c14f406588620c8419985e704ee0a5430b81f309720f6420283f3168e2c3459d8b5d04c221a202ac05505a20b8c17382dd00ca01a402e805505c61bd482b406986420ccc02a82d105c60b9c16e800f06e60da41ba8065014e01b414a801709722d7c68c8c251aca3624215803301621fa46e787c10f861eb43ba8239065e034a032cd19184a35946c48ddb03a6397c3f4405d860e0ccc03c404f86860c84183833305a20b8c17382dd00ba10d42138065009e01a42ce84b90d860dcc043406980ba10d4218830706420b7417382e305a20ccc1a18065009e01a42698c6d001e0a541b485ed062619e42f085ed0bd204cc01d85230a3e12c409b829306cd01a635f91f6809f109c21a843100562c5c4a391f70d7a153401586bb0b3a2c5c67a800f0dee0db43a6846308be0c4c280806903e6058c1b282750352013c038406580ba109c21a843106420c1c16882e305ce0b7400780c119ea00ac58b894723ee167435d86bd0a9a1bdc1b683150632019491c8275009e071a060c05d084e10d421882d105c60b9c16e800f01a2167436186bf0d8231b41b48315063201948b589a104ea1bec02780c109ca059c01240d180ba109c21a843106420c1c16882dd001e0a548fb8369014e0c541b983750bde139437d405d86860c84183805505a20b8c16e800f1a322d7c63a835706a2378c6d2912702ca1afc02e829506d217ac2f88314819f04cc59940cb8582318205fc1a7070502de00380ce815f00ac042c1c300f902068918084805700ac68280811b51029e2f085e7062902766e68d1506ae31c2049ccfd1925020e68c8de306ae31d2040c35718c901c606b816e80df15148e1838280ab01bc049804100aa01c4238813306660204241847d013a020c8cd8a68813b001c0998a7d146101be049800700aa01ba049c093013a001c242847b066628ca04ec093000e01541578055066602da049c07108e229f4020805500e20ccc8cd80be80ab015403882d105ba0104099827d04350156038833300aa02168b7801680ab0c1c038847105ce0b74099867f00f246a40538093020604cc053847903c611c4318800f013a055c1108085243e015204ec13519be1a2c65e4071860e01c4057866f013a11c416882e705ba003c099801700f2121423f80cb020e054c0a881cb04420e4c085864d02920d9a065c17b207201040c640bf817e12142408a6a817f25bc23f897680e302bc238813308360104038821a815f02741998017013a04cc00382e90c420ccc33e85eb0bc217a418384710a3e4a1c01d408f8082020c242847912e1020e047847d0105029e00382e8813b0c8404dc00f03f9024e0a8809b013a0d9a047c133008229ca041c133008225d2037c13312c90106037819d071607e4003800f026601040418159011e285405389c306ca024c111896b198a032c155836b044a328c5258e810aa205e489a81e50d962dca049c041000e020c0ac806f0716003c049903e814f46e4041408f8106))) (q (ReplayFast.packedGroup 6 0xa400886e302160d94007807880a300a400886e302160d94007809700a201e637e860d03b1014627b84f1001e1b540d78037831e057c067402980221b8c5fb8029038200dc1858efd004900de1b286fd050a33e2014c0110dc62fdc372816b02160d94291800f02663f740468ff10dfa0c2c00b80790c1a03b406b8cf900920b8401b8223169a00a409c812500d900a609983651fba088c08986fd0c1a1b8c08580ed04a606ac61d8c1b177e01440144037801e07ac01b808b017b03f410480fa811b0d9400886e309fe042c00786ed052e01243c983450ba2060c01281a70541004608583650a463fcc4d286ff214a3f843068143233201e4008808d017a06dc18580250aea3b6401b850101fa03ec03f8446817b02340a183650a461bfc7ec80a6811b00441b28ff3028601e429186ff001e070404b808d01fe071c066836b1f16029e185802480230d9400781431fe601e429186ff008600440e0808d037203fc0e380a7017a02e410582ad0049029e00881c10a460d9437f81b9028642940078043011a071c04c860d0216069c7f98079233226941d480250aea3b6410580391132005c23280a68023010c1b290a50c1a003c0858143034e148c37f8011032603143688bf1038e0c2c01282cf156d00460218365214a1834007810b0286069c29186ff0b4615b4263818106160b840128011051d050e4d2852306ca1bfc7f08ff30216003c7e8872f035e1cb4395814d2106295c021818102be05448c6815302863eda0a9d0ad019d054604c81c11e7e10743298442829b148c1b286ff0216003c0d783410e5a007c15480cc8293001c509414798620b3400540bf838e02fa02fcb1d164a2c6c02f8b0e81df03bc69c82591a15050686c83a681e303541c9927303d607fc1c1810d0a7a03c209bca13141e0c9450a40d3800e01044d9817d032101ee0c2807a80ff019c1f9846107ad004e007801303c100c60d281a10e2900a601480310ece1dc406991f3016230da018c02900fd007616a82e1005a0b244868137003a316405890cd0f861dd40188b7b18ba00a45bb403185c204dc01882c918b202c416a890d02822ef45bb8d76828300c405882d5121a0d546b78b77176904de09b8bd681c7002c00782db07520504071413d826628447698a0e81e7001c079413798320d5460a406380c6403209acd67179237a46a183791a3d04be2a4815f1c9a112a096c0590e5a0d041a2812d025e07240e18efd026a1bd41b28137057d04ee01d8bfc826f0d04841803d05de04ac03241358daa0162097c38100b104b602c81c5070104ae00a84bb02ba44c2029ccbd19ba336c64e8053171d016637a86ef0dee1b1c1858e7b0256016403b8367038a06ec0e18efd014246041778b291ec10166185812b005a01641d1412b826617448958049004a0d941c981e7030d016673d830b0dea1bbc37b86c714ae0b840958365038a06ec0e18efd014201645828f60825704cc72a836702ba275c0124125862204bc0af83828247001c508411d80760f32085c52306ca0b2a077c68101dd03a627f84eb036a0ea40ea4065846e042201dd02b067e047401d833501d20194322924905e20bcc1c840e9867a0cd401d80650ba203a41bd810a823b40ac01d833f0831042e6cf8dc706aa31ba032c03b066a0cf4007823f00ca1f64882803b067a0c748158007142a28441c685f923ce283c2e58a1280cb0cd419e823f000e0474032847b0215047e0038a351e0628da085c57700760cfc19a833d1a22334c11b8223100a2832032c00702161f648158064823b001c01d833f066a0cf416c410b80763a92084cd1f19da097c5ce41079b4e0d5463c40ad9aae316c1aa8d6c80770cd419f803b021202b411b8c930266088a082c00f04660172056c10900760cd411b8133067e0c2c389839307220bcc17c830102160d8c3239195023a041405682370d5a041c8cb8b0304be2cb208ec64709a9042e19a8109007608dc6878335067e04cc01d823702120e4c1c882f305f2042c18581eb067a04741b38f8b0396191c082411da46e0622085c6310311042619e833502121594091410986160cd201dc00702660cf45088007067e0cd419e803b01d6042408782a5141a11ec182911282130cf401e403b800e0cfc19e813308a600ea083c133061605fc11140fd81fa001c4b5410599d2346c12f8b9882070a2c0aa40ff921a224207ec0fd000e03fc0ca894e81ff001c0fa80fd00820634003873d071a299c939896101d60e74769830508f223fc1d2801681fb04cc003896481a31b5c096405380a6034207cc32b06622a8207bc6f921de0d9a079c0f3055e11f451840f3855e2592077cd0904b234da074c23d047e003415940dd801e06ca06bc00f03dd034612e83bc819f16540e740c381860e52066c94b05d5031611a86bf032500fe27b826c803f033c1cb8359007e0d841bb80c504d60a0c00f8f111b1e03346c040cf872e0d6401f836106ee031413582831766007e067801f1795033e78880cf185204846a28de718c6374a067c2bd184e308c15e8c81180103366408d30818b0e5c1bb81f081870a0495140c1828e04ec3be40a780da35e204dd267016a0752040c14702760baa012c0250101021e72e8bdf1d750206363800f01021b540438133000e010410d89b3045a080c503408b834e) (q (ReplayFast.packedGroup 6 0x2fc436880d0803f002c0078044801704cc00586e51db2028a005c00b000a004409985230036307c93380a300560c7493982f90042045a005c005002204cc291801b183e499c36a872d0016007a015c017029635e200fc341023a0ea4115401d800a1cb436a80110266148c60f92670446075c0ae90830682047415c401b800a004405a813319ea070477e80a2800b006c002801d010a33e200dc005003a00aa002c01d0036004429183691f8e001402e929d0dce411400a8251003e00d4822829d000e00e403081488073010402a401f8022001402e86e70a464a7400a82510dfa4114274801b06d23f1c1b8801d00720c2c016813300aa007c738852d081e104421982eb063a045c020c109127a0d5c1328b8080730044002805d208a00e201ad277006e0272002c01b06d23f1c8e1830b005a0044291800f000a005c01a8bf70b2e16742d186e30c2e1bfc0e181bb1eee1d342598b2b07e500d61b48fc7000a005c09991c3003a148c63686f1006a00e400f857503420fcc7bb80f3010500e600e8369013a3f1c0204035803a0da404e8fc7008200741b48c6d0de2470c0088523003e15d40d08fb101ee1794033810f07ad001601d860f00360da47e3837106ea0dcc00e830b005a148c1758005008e10cc1e1842d1dde039421e925901fa42b403981c516422c7c0938b00800b0dc4307852306d2470c01a853b1d262fdc29b86e300b600140dd8501062a1194189403580360c2c1b8801d005a0bac30791c306d20dd41b98523001e058406f80e501ce31b4378801f0aea06847d880391132019200fc1330446024a00ec01b003a0da47e391c306160b2416a80111c7239040168523003e044c01a890d241a03ec162800d23da0d3c2ce85a30dc61bfc028867f0c1e00a42ba81a101ee01fc032c4650d65014601b81a1009500d600f8113003600741b48fc706160b540088e390a4604cc02e929d09fe1b9c8228015001a134412882430b2a00d40258223197a04fc07c404b86163ec41ad810f0cf900d60088e390a46007402e904509a213fc00f811300360da47e3830b05920b54720802d0cfe1adc2388029000e3ec4075907f00d2047c09b8305192100a609982231959007e00d801d06d23f1c18580111c72390401680fd22b6006c00e83691f8e03f418580111c720b541648017003e24342e3920d001a47b41a7859d0b46185c0559100803f006c00e83691f8e03f493b830b005a00447208e3905aa0b2401985230dfa017494e805100ca1b9c00a8251003e072c038803519b9007e016804b16d200f200ec01b06160b2416a80111c723904016801d005225b437e805d0386071437386e5002e007c07e814f22d600cc0288065009601c6614868f184d01966b4868f1acd01466e9868f1ba1012e01a8d451796318c6f340339b26304c6c080351aa5007e00f81708053007400d830b05920b540088e391c82148c2688033015a0a8c10b8331005100ce00d830b0592004471c8e41005a02b41518033020e00d463983551b4500d601a80b1156900ce058802d1bde375463e852b247900a6185802d03be0c0c3668def107e375200ec01b06160b2416a80111c7239040168523001e19fc7a780330b8e25b490681a7003a02b415180271ff602c40c98619053e1f0c3ba80b7022600a2019c00f0a46081c33f801b06160b2416a80111c72390401686fd0d6e0b34253848d01fa00a402481c3038a051c5f8818f02e204441c9906e805304cc05682a3042e0484014852d17722f3c1aa8b808053335c41f8cdc803f45ac029401b8022006c38983410aca0d2200dcf53003600441a08033005208dc59d804b06d20dac01581bb038a007c0288229037e0ac2028c237173a33dc59d811d05ee0bf417f8065186a348c37881151a3205141f98ef50311012e1a08029046e3d4c0088fc71a2a005c1918d01023a010693b803780820e3411640299ea6006c0088029007a00440998123068202540039277141e0df486f402986d202ba00fc0110a46164c2cd85e50209006e008852323f21bf474286e3003625b4059401b9fea0754486897306e20d3c1a080c1003603a408e877c8023148c1b28011003e1bf474281d5050a31b200fc01102160d94291800f006e00a400f8099009600b4012857500a207ac7e48007002e03f40388cf506ea1afc1b88369118a03344c288991b6212140344071801e243407f85d10dc602ec163405186ca00dc014801f01320d04025c30b01861cb439581771cee005c07e832904562d445a28f8d0369007e014801106ca3f7c0d0819f004a397400f8cf480530044099804b00523f7c0d0834680530044025810b0a4604cc04c8103218e088c2788077001e00a2025c365223e17fa01bc0111fe613fc10c86e309ee13c43088ff702160d940078133044600dc025802d0d5e01440f5807104661744148830f24e501c600780bb0ad9014600782248097042c7f984f109ee004427f821902663fdc111803700e20c2a01bc00f066e00a618581eb019e06ba008c037005200441858076806f00441b291f90dfa1b8c13f80b2805300441b285230daa1cbc396872b01c604bc008872f06ca1b54291872b01c61cb4085800f035e10742258fe1009626949058d2e8023042c1b2800f002213c427b802900a201e437686d5035e0a5c024803680f3) (ReplayFast.packedGroup 6 0x200240028399000500167e38003800e002404a830b005a001400180e500320e8a002c1330012001c04a8515001e0014113800d00160694667805907aa1d3c086400d800a04cc4eb400b83d622740078561007e145425a8575000a46dc37f87151dce07dc018836701ea18241388062800f00240028133000e00340088013001628fa009c0070266142400987471489004e28481331be6208c54c86e103610036002800702660034008c9bd13761ce44e1400d800e04cc0be91730017065451c4009800a04cc11080090316034c62740098022002400584cf061600948db4009826600141108009099e029c0494009826600141108c9304a6145425e800919ae3f441858074801704cc00282210092002c1ac8024801710ec0058ccf001a09ac1408052802304cc002822106ce333a006c049164d002e13f9294801313242628f3500f900160058009000a00442918bdf1cba0dc41b4800d033e3f1c88e80130e5a006c1a08015063e00dc5fa4015806e1e9a009c0050022002472e800d223a0da47e3819f002a0dc48e18bdf00161b1c291801306160284016801d0dea007c0e88019061600b41bf8021002e0bac14481310281008619c86b6803f0c2c016808105de44c400c8828803b39740cf8bdf0a46021c04081d480270014004800b0266004c37a8223010d004e002800906d23f1c72e819f001a470c5ef800b0022148c0998223010e0744377829d1eee007400b8b2b011e004c66c401d861600b400280091cba0054008801d0076046200ec67f061600b400286c7002200241b48fc70016028472e800d223a0dc41ba91c306e6007416d8b2f00550076099800b04460c2c002801100123974006911d00be0014004800b0266088c04386ef1cba067c8e1852300222f7c0e8829d061600b41b882fb0051002e002800906e6004429185750342002c00f801d17be39748e1837506e20da406c8fc9002a008c898830b005a008437a81cb004e00ec015c2eb11321ada013c017004e09540a58116804f005c185802d063a0b6c08b82df060221640ba813480430074002800906d2068429180110aea470c72e801522622f7c0068fc901b2007c0058133183e095c054829d1f7a009c893856d0b9e102424f80210095009e0d080050aea00248e18e5d0a46095c00a86bf001e031a010cfc9063a045c185802d002e0c040778db2803b007400fc009000a0854027401d80220014004800b00371cb472e834106e204741c380cc801732ac88e4009800a006c2e88011047e00b416480b524ce241c71c8e410012002c37a85230682007400f802103423f2405e81d0804304cc111802919ba336c3478cbc803f3f1c1c180fd03d600dc162401d8a7a1af44ed401b80360d0400580210396070c00f801b0012001437a80110266088c7e4802d074649cc18e82f9022e04245d1801d06a2096463b402182020014096800a803f006c002800b06820164080800b0266002411181c300360b6c0088fc9003e005c0a580ca803f002c099800904463f2400d8341215a072c0de82cf05b600b400286f50dde0044291800f0d5e007c280806b1052048c00380f1026d007e0f584b500de0e241868829000e04f200dc009000a002c37a8011001e0c2c39686d30d9e007c0e1813b0035007e002830b0e5a0044004811d05720014185872d0022002408e8be90752040200dc11d06fa032a009c3f5005d0026002800b0dea1bbc36380110a46003c009801b019239ec004830b001e0324016801901420e8c07080db0042007c29c804d1661008604481c70149007e4148b0500d648e4280819f049d002673d8113000a1bd436380111c8238e42e8823f120e02d488e82c9004e028400482470056007c0108bab1a9e318c6a64009a23a0024128859d13b615843c9402b8226001437a824701620a643e18775016d008612e825b1759007e5cf8d2904ce349a00ecba306a2315c1328b788037004c00280590015004e002800b0dea003c39686d30d9e04ec002872d00161bd400885230026005c1a08361025a003c06480371b420dac00d82370079006e68f8d2105621a0417f8d2280270374002400b9cf6002c0028011188a004c1b0830b0daa1cbc39686d30d9e2d4467a8b4f003608ac0c482f1006e36b200dc523001e420c0cf815f04ae027a009c00b188a007400286c70022148c007802d0682006406a80a1003602d404080910746004c0e3819f02d22d44095812880370014008800b0682035400c802d0226148c007801b1c8238e42e8809b0536499c8cc84f909fa13fc13c923b003e005c01980210236390c20580ab027219f41d3856d06da0842010c019005a01b409c8056803f004471c8e4101aa00b433f8936803700143638011001631141a0801a803b001436380110a46003c00480150346022488e81dd03aa2fc47268fd10616006e0508019195d002e00d852300161c3c0028011001e04cc60f803b003e1b5439786d30d9e091400e8bf116de0aa41c98196803f002c01d8005002204cc291801b183e499c00f870f001e0c2c01680d505d6010c01082510056420c0cf81d704460e4c05f860b1052048c0038136805700b4002801124ce035401d82eb001e1b4436b807b16de02e402b4021801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25000 : (runProg 6 (evenMask 217) (s25000,get4 s25000 0) p25000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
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
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  intro h16 h26 h27 h30 h32 h64 h78 h87 h90 h91 h93 h96 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u32 (R u27 (R u26 Z1414 26) 27) 32)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25000 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z749 u16 16),(R Z5067 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1879,(R (R Z6958 u64 64) u128 128),Z1879,Z1879⟩,(R Z2653 u60 60)⟩,⟨⟨Z164,Z4036,Z164,Z164⟩,⟨Z1029,Z5302,Z1029,Z1029⟩,⟨Z2067,(R Z7294 u16 16),Z2067,Z2067⟩,Z2841⟩,⟨⟨Z333,Z4310,Z333,Z333⟩,⟨(R u87 Z1184 87),(R Z5968 u16 16),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u107 Z2241 107),(R (R Z7433 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u26 Z478 26),Z4795,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u93 Z1516 93),(R (R Z6763 u64 64) u128 128),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7672 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R Z5100 u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u109 Z1931 109),(R (R Z7015 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2708 113)⟩,⟨⟨Z188,Z4108,Z188,Z188⟩,⟨(R (R Z1068 u23 23) u29 29),Z5404,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u102 Z2088 102),(R Z7321 u16 16),(R u102 Z2088 102),(R u102 Z2088 102)⟩,Z2870⟩,⟨⟨Z365,Z4672,Z365,Z365⟩,⟨Z1213,(R Z6270 u16 16),Z1213,Z1213⟩,⟨(R u107 Z2277 107),(R (R Z7485 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3163⟩,⟨⟨(R u107 Z545 107),Z4890,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64),Z6794,(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z932,(R Z5183 u78 78),Z932,Z932⟩,⟨(R u102 Z1989 102),(R (R Z7166 u64 64) u128 128),(R u102 Z1989 102),(R u102 Z1989 102)⟩,(R u102 Z2768 102)⟩,⟨⟨(R u65 Z231 65),(R Z4165 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1121 u30 30),Z5497,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2177,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2177,Z2177⟩,(R u113 Z2934 113)⟩,⟨⟨Z393,Z4706,Z393,Z393⟩,⟨Z1239,Z6450,Z1239,Z1239⟩,⟨(R u109 Z2319 109),Z7558,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z602,(R Z4919 u78 78),Z602,Z602⟩,⟨(R u102 Z1775 102),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2549 113),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1001,Z5220,Z1001,Z1001⟩,⟨Z2029,(R (R Z7237 u64 64) u128 128),Z2029,Z2029⟩,Z2815⟩,⟨⟨Z285,Z4226,Z285,Z285⟩,⟨Z1138,Z5841,Z1138,Z1138⟩,⟨(R u43 Z2224 43),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u43 (R u27 Z3019 27) 43)⟩,⟨⟨(R u65 Z440 65),(R Z4761 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u27 Z1384 27) u28 28),(R (R Z6688 u64 64) u128 128),(R (R u27 Z1384 27) u28 28),(R (R u27 Z1384 27) u28 28)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7608,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3337⟩,⟨⟨(R u45 Z627 45),Z5028,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1852,(R Z6920 u16 16),Z1852,Z1852⟩,⟨(R u113 Z2602 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3694,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,(R Z5072 u78 78),Z758,Z758⟩,⟨Z1884,Z6967,Z1884,Z1884⟩,(R u124 Z2663 124)⟩,⟨⟨Z172,Z4048,Z172,Z172⟩,⟨Z1033,Z5308,Z1033,Z1033⟩,⟨(R u102 Z2076 102),(R (R Z7298 u16 16) u30 30),(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z2847⟩,⟨⟨(R u87 Z340 87),Z4352,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1189 87),Z6010,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2246 43),(R Z7449 u28 28),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z507 u78 78),Z4807,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1572,(R Z6767 u16 16),Z1572,Z1572⟩,⟨(R u49 Z2490 49),(R (R Z7677 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5160 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1973 102),(R (R Z7033 u64 64) u128 128),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u113 Z2718 113)⟩,⟨⟨Z192,Z4119,Z192,Z192⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5417,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2092,(R Z7328 u16 16),Z2092,Z2092⟩,Z2879⟩,⟨⟨(R Z375 u16 16),Z4676,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1217,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1217,Z1217⟩,⟨(R u45 Z2301 45),Z7496,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z559 u91 91),Z4896,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6805 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3821,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z959 u23 23),(R Z5189 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u102 Z1993 102),(R (R Z7178 u16 16) u28 28),(R u102 Z1993 102),(R u102 Z1993 102)⟩,Z2775⟩,⟨⟨Z249,(R Z4170 u78 78),Z249,Z249⟩,⟨Z1126,Z5504,Z1126,Z1126⟩,⟨Z2201,(R (R Z7357 u16 16) u28 28),Z2201,Z2201⟩,(R u26 Z2953 26)⟩,⟨⟨Z397,Z4718,Z397,Z397⟩,⟨(R Z1253 u96 96),(R (R Z6530 u64 64) u128 128),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨(R u109 Z2326 109),(R Z7568 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3258 u128 128)⟩,⟨⟨Z607,Z4932,Z607,Z607⟩,⟨(R u43 Z1801 43),(R (R Z6877 u64 64) u128 128),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2553 113),(R (R Z7807 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1016,Z5280,Z1016,Z1016⟩,⟨Z2044,(R Z7253 u28 28),Z2044,Z2044⟩,(R u87 Z2820 87)⟩,⟨⟨(R Z294 u78 78),Z4231,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1143,Z5849,Z1143,Z1143⟩,⟨(R u107 Z2228 107),Z7407,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z455,(R Z4766 u78 78),Z455,Z455⟩,⟨(R u93 Z1493 93),Z6717,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7629 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3353⟩,⟨⟨(R u109 Z659 109),Z5042,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1859,(R Z6928 u16 16),Z1859,Z1859⟩,⟨(R u113 Z2612 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z775,(R Z5083 u78 78),Z775,Z775⟩,⟨Z1888,Z6978,Z1888,Z1888⟩,(R u124 Z2672 124)⟩,⟨⟨Z178,Z4062,Z178,Z178⟩,⟨Z1037,Z5320,Z1037,Z1037⟩,⟨Z2080,(R Z7304 u16 16),Z2080,Z2080⟩,Z2856⟩,⟨⟨Z348,Z4600,Z348,Z348⟩,⟨(R u87 Z1194 87),(R Z6172 u16 16),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2269 107),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4812,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u27 Z1591 27),Z6779,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2505 49),Z7682,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5173 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1981 102),(R Z7056 u16 16),(R u102 Z1981 102),(R u102 Z1981 102)⟩,Z2734⟩,⟨⟨(R u1 Z200 1),(R Z4126 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1099,Z5479,Z1099,Z1099⟩,⟨Z2100,(R (R Z7334 u16 16) u30 30),Z2100,Z2100⟩,Z2889⟩,⟨⟨Z380,Z4688,Z380,Z380⟩,⟨(R u32 Z1221 32),Z6302,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u45 Z2309 45),(R (R Z7511 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4903,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1754 u38 38),Z6824,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2523 49),(R (R (R Z7758 u28 28) u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z986 u91 91),Z5203,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2006,(R Z7192 u28 28),Z2006,Z2006⟩,(R u102 Z2780 102)⟩,⟨⟨(R Z269 u38 38),(R Z4182 u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1130,Z5802,Z1130,Z1130⟩,⟨Z2205,(R (R Z7363 u16 16) u30 30),Z2205,Z2205⟩,(R u124 Z2975 124)⟩,⟨⟨Z402,Z4734,Z402,Z402⟩,⟨(R u26 Z1315 26),(R (R (R Z6568 u28 28) u64 64) u128 128),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 Z2332 45),Z7574,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3263⟩,⟨⟨Z613,Z4937,Z613,Z613⟩,⟨(R u107 Z1819 107),(R Z6885 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2557 113),(R (R Z7826 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3566⟩⟩,⟨⟨⟨Z146,Z3885,Z146,Z146⟩,⟨Z1021,Z5292,Z1021,Z1021⟩,⟨Z2049,(R (R Z7271 u64 64) u128 128),Z2049,Z2049⟩,Z2827⟩,⟨⟨Z318,Z4238,Z318,Z318⟩,⟨(R u87 Z1176 87),Z5856,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u107 Z2233 107),(R Z7413 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u26 Z465 26),Z4777,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u93 Z1497 93),(R (R Z6730 u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7642 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3373⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5049,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1867,Z6934,Z1867,Z1867⟩,(R u113 Z2617 113),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z812,(R Z5095 u78 78),Z812,Z812⟩,⟨(R u45 Z1905 45),(R Z6999 u28 28),(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2681⟩,⟨⟨Z184,Z4097,Z184,Z184⟩,⟨(R (R Z1063 u23 23) u29 29),Z5325,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2084,(R Z7309 u16 16),Z2084,Z2084⟩,(R Z2865 u64 64)⟩,⟨⟨Z357,Z4620,Z357,Z357⟩,⟨(R u87 Z1198 87),(R Z6234 u16 16),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2273 107),(R (R Z7478 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u43 Z521 43),Z4883,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u87 Z1618 87),Z6789,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2509 113),(R Z7693 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z906,(R Z5178 u78 78),Z906,Z906⟩,⟨(R u102 Z1985 102),(R (R Z7117 u64 64) u128 128),(R u102 Z1985 102),(R u102 Z1985 102)⟩,(R Z2757 u38 38)⟩,⟨⟨(R u65 Z221 65),(R Z4154 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1107,Z5492,Z1107,Z1107⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7338 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2893⟩,⟨⟨Z388,Z4696,Z388,Z388⟩,⟨(R u87 Z1231 87),(R (R Z6346 u64 64) u128 128),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u109 Z2314 109),(R Z7528 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3209⟩,⟨⟨Z593,(R Z4914 u78 78),Z593,Z593⟩,⟨(R u102 Z1769 102),(R (R Z6838 u64 64) u128 128),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2528 49),(R (R (R Z7768 u28 28) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z993,Z5215,Z993,Z993⟩,⟨Z2020,(R Z7217 u28 28),Z2020,Z2020⟩,Z2801⟩,⟨⟨(R Z273 u38 38),Z4192,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1134,Z5813,Z1134,Z1134⟩,⟨(R u43 Z2214 43),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2997 u90 90)⟩,⟨⟨Z406,(R Z4751 u78 78),Z406,Z406⟩,⟨(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R Z6600 u30 30) u64 64) u128 128),(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R u26 Z1333 26) u28 28) u30 30)⟩,⟨(R u45 Z2339 45),(R Z7593 u28 28),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3322⟩,⟨⟨Z617,Z4961,Z617,Z617⟩,⟨Z1837,(R (R Z6916 u64 64) u128 128),Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z7834,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3578⟩⟩,⟨⟨⟨Z159,(R Z3978 u78 78),Z159,Z159⟩,⟨Z1025,Z5297,Z1025,Z1025⟩,⟨Z2057,(R (R Z7289 u64 64) u128 128),Z2057,Z2057⟩,(R u87 Z2832 87)⟩,⟨⟨(R Z325 u23 23),Z4250,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1180 87),Z5864,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u107 Z2237 107),(R Z7424 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z3098 124)⟩,⟨⟨Z472,Z4782,Z472,Z472⟩,⟨(R u93 Z1507 93),Z6750,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R Z2456 u64 64),(R (R (R Z7651 u28 28) u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3382⟩,⟨⟨Z724,Z5056,Z724,Z724⟩,⟨Z1875,Z6942,Z1875,Z1875⟩,(R Z2649 u60 60),Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3686,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z752,(R Z5068 u78 78),Z752,Z752⟩,⟨Z1880,Z6959,Z1880,Z1880⟩,(R Z2654 u60 60)⟩,⟨⟨Z165,Z4042,Z165,Z165⟩,⟨Z1030,Z5303,Z1030,Z1030⟩,⟨Z2068,(R Z7295 u16 16),Z2068,Z2068⟩,Z2843⟩,⟨⟨(R u87 Z334 87),Z4312,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1186 87),Z5970,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2242,(R Z7434 u28 28),Z2242,Z2242⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨Z489,Z4798,Z489,Z489⟩,⟨(R u93 Z1518 93),(R Z6764 u16 16),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R Z2482 u128 128),Z7673,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z5101 u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u109 Z1936 109),(R (R Z7021 u64 64) u128 128),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u113 Z2712 113)⟩,⟨⟨Z189,Z4116,Z189,Z189⟩,⟨(R u93 (R u87 Z1070 87) 93),Z5407,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R u102 Z2089 102),(R (R Z7322 u16 16) u28 28),(R u102 Z2089 102),(R u102 Z2089 102)⟩,Z2872⟩,⟨⟨Z366,Z4673,Z366,Z366⟩,⟨Z1214,(R Z6272 u16 16),Z1214,Z1214⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z7487 u64 64) u128 128),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u107 Z547 107),Z4892,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u32 (R (R (R Z1651 u16 16) u28 28) u30 30) 32) u64 64),Z6795,(R (R u32 (R (R (R Z1651 u16 16) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1651 u16 16) u28 28) u30 30) 32) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7717 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z933 u90 90),(R Z5185 u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u102 Z1990 102),(R (R Z7169 u64 64) u128 128),(R u102 Z1990 102),(R u102 Z1990 102)⟩,(R u102 Z2770 102)⟩,⟨⟨(R u65 Z233 65),(R Z4166 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1122,Z5498,Z1122,Z1122⟩,⟨Z2178,(R (R (R Z7353 u16 16) u28 28) u30 30),Z2178,Z2178⟩,(R u113 Z2937 113)⟩,⟨⟨Z394,Z4707,Z394,Z394⟩,⟨Z1240,Z6476,Z1240,Z1240⟩,⟨(R u109 Z2322 109),(R (R Z7560 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z603,(R Z4920 u78 78),Z603,Z603⟩,⟨Z1781,(R (R Z6862 u64 64) u128 128),Z1781,Z1781⟩,⟨(R u113 Z2550 113),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1002,Z5221,Z1002,Z1002⟩,⟨Z2032,(R Z7238 u28 28),Z2032,Z2032⟩,(R u87 Z2817 87)⟩,⟨⟨(R u102 Z286 102),Z4228,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1139,Z5842,Z1139,Z1139⟩,⟨(R u43 Z2225 43),Z7399,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u65 Z443 65),(R Z4762 u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R u27 Z1385 27) u28 28),(R (R Z6705 u64 64) u128 128),(R (R u27 Z1385 27) u28 28),(R (R u27 Z1385 27) u28 28)⟩,⟨(R u109 Z2361 109),(R (R Z7617 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3339⟩,⟨⟨(R u45 Z631 45),Z5036,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1853,(R (R Z6922 u16 16) u28 28),Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R (R Z7842 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z772,(R Z5073 u78 78),Z772,Z772⟩,⟨Z1885,(R (R Z6970 u64 64) u128 128),Z1885,Z1885⟩,(R u124 Z2665 124)⟩,⟨⟨Z173,(R Z4050 u78 78),Z173,Z173⟩,⟨Z1034,Z5309,Z1034,Z1034⟩,⟨(R u102 Z2077 102),(R Z7300 u16 16),(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z2850⟩,⟨⟨Z341,Z4362,Z341,Z341⟩,⟨(R u87 Z1190 87),Z6012,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2247 43),(R Z7450 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u45 Z3111 45)⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4808,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u32 (R u27 Z1578 27) 32),(R (R Z6769 u16 16) u28 28),(R u32 (R u27 Z1578 27) 32),(R u32 (R u27 Z1578 27) 32)⟩,⟨(R u49 Z2491 49),Z7678,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5161 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1975 102),(R (R Z7035 u64 64) u128 128),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u113 Z2719 113)⟩,⟨⟨Z193,Z4120,Z193,Z193⟩,⟨Z1095,Z5474,Z1095,Z1095⟩,⟨Z2093,(R Z7330 u16 16),Z2093,Z2093⟩,Z2885⟩,⟨⟨(R Z377 u16 16),Z4677,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u32 Z1218 32),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u45 Z2306 45),(R (R Z7500 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3191⟩,⟨⟨Z565,Z4897,Z565,Z565⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6806,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),(R (R (R (R Z7740 u28 28) u30 30) u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z968 87),(R Z5192 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u102 Z1994 102),(R Z7180 u16 16),(R u102 Z1994 102),(R u102 Z1994 102)⟩,(R u102 Z2776 102)⟩,⟨⟨Z258,(R Z4172 u78 78),Z258,Z258⟩,⟨Z1127,Z5505,Z1127,Z1127⟩,⟨Z2202,(R (R Z7358 u16 16) u28 28),Z2202,Z2202⟩,(R u26 Z2964 26)⟩,⟨⟨Z398,Z4720,Z398,Z398⟩,⟨Z1254,(R (R Z6532 u64 64) u128 128),Z1254,Z1254⟩,⟨(R u109 Z2327 109),Z7570,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3260 u128 128)⟩,⟨⟨Z608,Z4933,Z608,Z608⟩,⟨(R u43 Z1802 43),(R (R Z6880 u64 64) u128 128),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2554 113),(R (R Z7816 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1017,Z5281,Z1017,Z1017⟩,⟨Z2046,(R Z7255 u28 28),Z2046,Z2046⟩,Z2821⟩,⟨⟨Z300,Z4232,Z300,Z300⟩,⟨Z1144,Z5852,Z1144,Z1144⟩,⟨(R u107 Z2229 107),Z7408,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z459,(R Z4767 u78 78),Z459,Z459⟩,⟨(R u93 Z1494 93),Z6719,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7631 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3357⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5043,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1860,(R Z6930 u16 16),Z1860,Z1860⟩,⟨(R u113 Z2613 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z776,(R Z5086 u78 78),Z776,Z776⟩,⟨Z1889,(R (R Z6981 u64 64) u128 128),Z1889,Z1889⟩,Z2673⟩,⟨⟨Z179,Z4064,Z179,Z179⟩,⟨Z1038,Z5321,Z1038,Z1038⟩,⟨Z2081,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2081,Z2081⟩,Z2859⟩,⟨⟨Z353,Z4616,Z353,Z353⟩,⟨(R u87 Z1195 87),Z6186,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2270 107),Z7464,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z512,Z4870,Z512,Z512⟩,⟨(R u93 (R u87 Z1612 87) 93),Z6781,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u113 Z2506 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5174 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1982 102),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u102 Z1982 102),(R u102 Z1982 102)⟩,Z2736⟩,⟨⟨(R u1 Z201 1),(R Z4128 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1101,Z5480,Z1101,Z1101⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7335 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2890 u128 128)⟩,⟨⟨Z382,Z4689,Z382,Z382⟩,⟨(R Z1224 u23 23),Z6304,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u45 Z2310 45),Z7517,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4904 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1755,(R (R Z6828 u64 64) u128 128),Z1755,Z1755⟩,⟨(R u49 Z2525 49),(R (R (R Z7762 u28 28) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z989,Z5206,Z989,Z989⟩,⟨Z2009,Z7194,Z2009,Z2009⟩,Z2782⟩,⟨⟨(R Z270 u38 38),(R Z4184 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1131,Z5805,Z1131,Z1131⟩,⟨Z2206,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2206,Z2206⟩,(R u124 Z2983 124)⟩,⟨⟨Z403,Z4745,Z403,Z403⟩,⟨(R u26 Z1316 26),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 Z2333 45),(R (R Z7577 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3317⟩,⟨⟨Z614,Z4951,Z614,Z614⟩,⟨(R u107 Z1827 107),(R (R Z6900 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),(R (R Z7829 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3570⟩⟩,⟨⟨⟨Z150,Z3886,Z150,Z150⟩,⟨Z1022,Z5293,Z1022,Z1022⟩,⟨Z2054,(R (R Z7277 u64 64) u128 128),Z2054,Z2054⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z321 u23 23),Z4240,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1177 87),Z5858,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u107 Z2234 107),Z7415,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u26 Z469 26),Z4778,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u93 Z1498 93),(R Z6732 u16 16),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7647 u28 28),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3375⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5050,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1869,(R Z6936 u28 28),Z1869,Z1869⟩,Z2628,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3724,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z821,(R Z5096 u78 78),Z821,Z821⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R (R Z7000 u28 28) u64 64) u128 128),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u49 Z2682 49)⟩,⟨⟨Z185,Z4099,Z185,Z185⟩,⟨(R (R Z1064 u23 23) u29 29),Z5326,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2085,(R (R Z7310 u16 16) u28 28),Z2085,Z2085⟩,(R Z2866 u64 64)⟩,⟨⟨Z359,Z4652,Z359,Z359⟩,⟨(R u87 Z1199 87),(R Z6236 u16 16),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7479,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4887,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u32 (R (R (R Z1646 u16 16) u28 28) u30 30) 32),Z6790,(R u32 (R (R (R Z1646 u16 16) u28 28) u30 30) 32),(R u32 (R (R (R Z1646 u16 16) u28 28) u30 30) 32)⟩,⟨(R u113 Z2511 113),(R Z7695 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z921,(R Z5179 u78 78),Z921,Z921⟩,⟨(R u102 Z1986 102),(R (R (R Z7136 u28 28) u64 64) u128 128),(R u102 Z1986 102),(R u102 Z1986 102)⟩,(R Z2759 u38 38)⟩,⟨⟨(R u65 Z225 65),(R Z4156 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1108,Z5493,Z1108,Z1108⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7339 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z390,Z4702,Z390,Z390⟩,⟨(R u87 Z1233 87),(R (R Z6348 u64 64) u128 128),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u109 Z2315 109),(R (R (R Z7530 u28 28) u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3210 u128 128)⟩,⟨⟨Z594,(R Z4915 u78 78),Z594,Z594⟩,⟨(R u102 Z1770 102),(R (R Z6839 u28 28) u30 30),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2529 49),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z995,Z5216,Z995,Z995⟩,⟨Z2021,(R (R Z7226 u64 64) u128 128),Z2021,Z2021⟩,Z2804⟩,⟨⟨Z276,Z4194,Z276,Z276⟩,⟨Z1135,Z5816,Z1135,Z1135⟩,⟨(R u43 Z2221 43),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2999⟩,⟨⟨(R u1 Z414 1),(R Z4752 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1371 27),(R (R Z6626 u64 64) u128 128),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2356 109),(R Z7595 u28 28),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3325⟩,⟨⟨Z618,Z4964,Z618,Z618⟩,⟨Z1841,(R Z6917 u16 16),Z1841,Z1841⟩,⟨(R u49 Z2588 49),(R (R Z7836 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3613⟩⟩,⟨⟨⟨Z160,(R Z3980 u78 78),Z160,Z160⟩,⟨Z1026,Z5298,Z1026,Z1026⟩,⟨Z2058,(R (R Z7291 u64 64) u128 128),Z2058,Z2058⟩,(R u87 Z2833 87)⟩,⟨⟨Z328,Z4252,Z328,Z328⟩,⟨(R u87 Z1181 87),Z5865,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u107 Z2238 107),Z7426,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u26 Z473 26),Z4783,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u93 Z1509 93),(R Z6754 u28 28),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R Z2457 u16 16),(R (R (R Z7659 u30 30) u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3388⟩,⟨⟨(R Z746 u16 16),(R Z5057 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1876,(R (R Z6945 u64 64) u128 128),Z1876,Z1876⟩,(R Z2650 u60 60),Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3688,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z753,(R Z5069 u78 78),Z753,Z753⟩,⟨Z1882,(R Z6961 u28 28),Z1882,Z1882⟩,(R u124 Z2659 124)⟩,⟨⟨Z166,Z4044,Z166,Z166⟩,⟨Z1031,Z5305,Z1031,Z1031⟩,⟨Z2069,(R Z7296 u16 16),Z2069,Z2069⟩,Z2844⟩,⟨⟨Z335,Z4346,Z335,Z335⟩,⟨(R u87 Z1187 87),Z5972,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2243 43),(R (R Z7443 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨Z500,Z4804,Z500,Z500⟩,⟨(R u93 Z1554 93),(R Z6765 u16 16),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨Z2483,Z7674,Z2483,Z2483⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z828 u96 96),(R Z5158 u78 78),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u102 Z1970 102),(R (R Z7026 u64 64) u128 128),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u113 Z2713 113)⟩,⟨⟨Z190,Z4117,Z190,Z190⟩,⟨(R u87 Z1072 87),Z5411,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u102 Z2090 102),(R Z7325 u16 16),(R u102 Z2090 102),(R u102 Z2090 102)⟩,Z2873⟩,⟨⟨Z369,Z4674,Z369,Z369⟩,⟨(R u32 Z1215 32),(R Z6276 u16 16),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u45 Z2299 45),(R (R Z7488 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u107 Z551 107),Z4893,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1678,Z6801,Z1678,Z1678⟩,⟨(R u113 Z2516 113),(R (R Z7722 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3817,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z934 u90 90),(R Z5186 u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u102 Z1991 102),(R Z7173 u16 16),(R u102 Z1991 102),(R u102 Z1991 102)⟩,(R u102 Z2772 102)⟩,⟨⟨Z244,(R Z4167 u78 78),Z244,Z244⟩,⟨Z1124,Z5501,Z1124,Z1124⟩,⟨Z2199,(R (R Z7354 u16 16) u28 28),Z2199,Z2199⟩,Z2942⟩,⟨⟨Z395,Z4708,Z395,Z395⟩,⟨Z1243,(R (R Z6490 u64 64) u128 128),Z1243,Z1243⟩,⟨(R u109 Z2323 109),(R (R Z7563 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z605,Z4922,Z605,Z605⟩,⟨Z1784,(R (R Z6873 u64 64) u128 128),Z1784,Z1784⟩,⟨(R u113 Z2551 113),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,Z5278,Z1005,Z1005⟩,⟨Z2041,(R (R Z7247 u64 64) u128 128),Z2041,Z2041⟩,Z2818⟩,⟨⟨(R u102 Z289 102),Z4229,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1140,Z5845,Z1140,Z1140⟩,⟨(R u107 Z2226 107),(R Z7401 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u65 Z446 65),(R Z4763 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1459 124),(R (R Z6710 u64 64) u128 128),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7622 u64 64) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3351⟩,⟨⟨(R u45 Z633 45),Z5040,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1856,(R Z6925 u16 16),Z1856,Z1856⟩,⟨(R u113 Z2604 113),Z7843,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z773,(R Z5081 u78 78),Z773,Z773⟩,⟨Z1886,(R Z6972 u28 28),Z1886,Z1886⟩,(R u124 Z2669 124)⟩,⟨⟨Z175,(R Z4052 u78 78),Z175,Z175⟩,⟨Z1035,Z5312,Z1035,Z1035⟩,⟨(R u102 Z2078 102),(R Z7301 u16 16),(R u102 Z2078 102),(R u102 Z2078 102)⟩,Z2852⟩,⟨⟨(R u87 Z343 87),Z4364,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1192 87),(R (R Z6028 u64 64) u128 128),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2249 43),(R Z7451 u28 28),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z509 u90 90),Z4809,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u32 (R u27 Z1579 27) 32),(R Z6773 u16 16),(R u32 (R u27 Z1579 27) 32),(R u32 (R u27 Z1579 27) 32)⟩,⟨(R u49 Z2495 49),Z7679,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5164 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1976 102),(R (R Z7036 u64 64) u128 128),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u113 Z2720 113)⟩,⟨⟨Z194,(R Z4122 u78 78),Z194,Z194⟩,⟨Z1096,Z5475,Z1096,Z1096⟩,⟨Z2094,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2094,Z2094⟩,(R Z2887 u128 128)⟩,⟨⟨(R Z378 u16 16),Z4679,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u32 Z1219 32),Z6294,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u45 Z2307 45),(R Z7502 u28 28),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3202⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4899,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6813,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2520 113),(R (R (R Z7747 u28 28) u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z969 87),Z5193,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u102 Z1995 102),(R Z7185 u16 16),(R u102 Z1995 102),(R u102 Z1995 102)⟩,(R u102 Z2777 102)⟩,⟨⟨Z261,(R Z4174 u78 78),Z261,Z261⟩,⟨Z1128,Z5508,Z1128,Z1128⟩,⟨Z2203,(R (R Z7359 u16 16) u28 28),Z2203,Z2203⟩,(R u26 Z2965 26)⟩,⟨⟨Z399,Z4732,Z399,Z399⟩,⟨(R u93 Z1299 93),(R Z6538 u28 28),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2328 109),Z7571,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z611,Z4935,Z611,Z611⟩,⟨(R u107 Z1815 107),(R (R Z6882 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),(R (R Z7817 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3550⟩⟩,⟨⟨⟨Z139,Z3883,Z139,Z139⟩,⟨Z1018,Z5283,Z1018,Z1018⟩,⟨Z2047,(R (R (R Z7256 u28 28) u64 64) u128 128),Z2047,Z2047⟩,(R u87 Z2822 87)⟩,⟨⟨Z307,Z4234,Z307,Z307⟩,⟨Z1145,Z5853,Z1145,Z1145⟩,⟨(R u107 Z2230 107),(R (R Z7410 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u26 Z462 26),Z4769,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u93 Z1495 93),Z6724,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7632 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3359⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5045,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1862,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1862,Z1862⟩,⟨(R u113 Z2614 113),(R (R Z7850 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z808,(R Z5087 u78 78),Z808,Z808⟩,⟨Z1890,(R Z6982 u28 28),Z1890,Z1890⟩,(R u124 Z2674 124)⟩,⟨⟨Z180,Z4088,Z180,Z180⟩,⟨Z1040,Z5322,Z1040,Z1040⟩,⟨Z2082,(R Z7307 u16 16),Z2082,Z2082⟩,(R Z2861 u64 64)⟩,⟨⟨Z354,Z4617,Z354,Z354⟩,⟨(R u87 Z1196 87),(R (R Z6230 u64 64) u128 128),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z7467 u64 64) u128 128),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u43 Z516 43),Z4874,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z6786,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u113 Z2507 113),(R (R Z7686 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5176 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1983 102),(R (R Z7081 u64 64) u128 128),(R u102 Z1983 102),(R u102 Z1983 102)⟩,Z2745⟩,⟨⟨(R u1 Z206 1),(R Z4130 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1102,Z5488,Z1102,Z1102⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7336 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2891 u128 128)⟩,⟨⟨Z384,Z4691,Z384,Z384⟩,⟨(R u87 Z1228 87),Z6330,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u45 Z2311 45),(R Z7526 u28 28),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4906 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1756 u38 38),(R Z6829 u28 28),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2526 49),(R Z7764 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z990,Z5207,Z990,Z990⟩,⟨Z2017,(R (R Z7201 u64 64) u128 128),Z2017,Z2017⟩,Z2787⟩,⟨⟨(R Z271 u38 38),(R Z4186 u78 78),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1132,Z5806,Z1132,Z1132⟩,⟨(R u43 Z2212 43),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u124 Z2984 124)⟩,⟨⟨Z404,Z4749,Z404,Z404⟩,⟨(R u26 Z1317 26),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 Z2335 45),(R Z7578 u28 28),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3319⟩,⟨⟨Z615,Z4957,Z615,Z615⟩,⟨(R u107 Z1828 107),(R Z6901 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2575,(R (R Z7832 u64 64) u128 128),Z2575,Z2575⟩,Z3572⟩⟩,⟨⟨⟨Z152,(R Z3902 u78 78),Z152,Z152⟩,⟨Z1023,Z5294,Z1023,Z1023⟩,⟨Z2055,(R (R Z7282 u64 64) u128 128),Z2055,Z2055⟩,Z2830⟩,⟨⟨(R Z323 u23 23),Z4246,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1178 87),Z5859,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u107 Z2235 107),Z7419,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 Z3093 124)⟩,⟨⟨Z470,Z4779,Z470,Z470⟩,⟨(R u93 Z1499 93),(R (R Z6747 u64 64) u128 128),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7648 u28 28),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3378⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5052,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1870,Z6938,Z1870,Z1870⟩,Z2640,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z5097 u78 78),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,(R u49 Z2688 49)⟩,⟨⟨Z186,Z4100,Z186,Z186⟩,⟨(R Z1065 u23 23),Z5402,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u102 Z2086 102),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z2867⟩,⟨⟨Z360,Z4656,Z360,Z360⟩,⟨Z1201,(R Z6240 u16 16),Z1201,Z1201⟩,⟨(R u107 Z2275 107),Z7480,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4888,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R u32 (R (R (R Z1648 u16 16) u28 28) u30 30) 32) u64 64),(R (R Z6792 u64 64) u128 128),(R (R u32 (R (R (R Z1648 u16 16) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1648 u16 16) u28 28) u30 30) 32) u64 64)⟩,⟨(R u113 Z2512 113),(R (R (R Z7696 u28 28) u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z930 u90 90),(R Z5181 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u102 Z1987 102),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u102 Z1987 102),(R u102 Z1987 102)⟩,Z2762⟩,⟨⟨(R u65 Z226 65),(R Z4162 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1111,Z5494,Z1111,Z1111⟩,⟨Z2155,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2155,Z2155⟩,(R u113 Z2924 113)⟩,⟨⟨Z391,Z4704,Z391,Z391⟩,⟨(R u87 Z1234 87),Z6356,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u109 Z2316 109),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3211⟩,⟨⟨Z597,(R Z4916 u78 78),Z597,Z597⟩,⟨Z1772,(R Z6846 u28 28),Z1772,Z1772⟩,⟨(R u49 Z2530 49),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z996,Z5217,Z996,Z996⟩,⟨Z2022,(R Z7228 u28 28),Z2022,Z2022⟩,(R Z2809 u23 23)⟩,⟨⟨(R u102 Z277 102),Z4196,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1136,Z5838,Z1136,Z1136⟩,⟨(R u43 Z2222 43),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u43 (R u27 Z3015 27) 43)⟩,⟨⟨(R u65 Z434 65),(R Z4753 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1377 27),(R (R Z6652 u64 64) u128 128),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R (R Z7596 u28 28) u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3327⟩,⟨⟨(R u45 Z622 45),Z4965,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1849,(R Z6918 u16 16),Z1849,Z1849⟩,⟨(R u49 Z2590 49),Z7837,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3614⟩⟩,⟨⟨⟨Z161,Z3984,Z161,Z161⟩,⟨Z1027,Z5299,Z1027,Z1027⟩,⟨Z2059,(R (R Z7292 u64 64) u128 128),Z2059,Z2059⟩,Z2834⟩,⟨⟨(R u87 Z329 87),Z4254,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1182 87),Z5868,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u107 Z2239 107),Z7429,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R u26 Z475 26),Z4784,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u93 Z1513 93),Z6758,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7663,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3390⟩,⟨⟨(R Z747 u16 16),(R Z5058 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1877,Z6947,Z1877,Z1877⟩,Z2651,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z755,(R Z5071 u78 78),Z755,Z755⟩,⟨Z1883,Z6963,Z1883,Z1883⟩,(R u124 Z2662 124)⟩,⟨⟨Z167,Z4046,Z167,Z167⟩,⟨Z1032,Z5306,Z1032,Z1032⟩,⟨(R Z2072 u38 38),(R (R Z7297 u16 16) u28 28),(R Z2072 u38 38),(R Z2072 u38 38)⟩,Z2846⟩,⟨⟨(R u87 Z336 87),Z4348,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1188 87),Z5984,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2244 43),(R Z7448 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3105⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4806,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),(R Z6766 u16 16),(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨(R Z2484 u128 128),Z7675,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3399⟩⟩,⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨(R (R Z829 u78 78) u96 96),(R Z5159 u78 78),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u102 Z1972 102),(R (R Z7030 u64 64) u128 128),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u113 Z2714 113)⟩,⟨⟨Z191,Z4118,Z191,Z191⟩,⟨(R u93 (R u87 Z1082 87) 93),Z5414,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u102 Z2091 102),(R Z7327 u16 16),(R u102 Z2091 102),(R u102 Z2091 102)⟩,Z2878⟩,⟨⟨Z372,Z4675,Z372,Z372⟩,⟨(R u32 Z1216 32),(R Z6284 u16 16),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u45 Z2300 45),Z7489,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u107 Z556 107),Z4894,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6803,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,(R Z5188 u78 78),Z936,Z936⟩,⟨(R u102 Z1992 102),(R Z7175 u16 16),(R u102 Z1992 102),(R u102 Z1992 102)⟩,(R u102 Z2774 102)⟩,⟨⟨Z247,(R Z4168 u78 78),Z247,Z247⟩,⟨Z1125,Z5502,Z1125,Z1125⟩,⟨Z2200,(R (R Z7355 u16 16) u28 28),Z2200,Z2200⟩,Z2946⟩,⟨⟨Z396,Z4716,Z396,Z396⟩,⟨Z1246,(R (R Z6492 u64 64) u128 128),Z1246,Z1246⟩,⟨(R u109 Z2325 109),(R (R Z7566 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3237⟩,⟨⟨Z606,Z4931,Z606,Z606⟩,⟨(R u43 Z1789 43),Z6875,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1008,Z5279,Z1008,Z1008⟩,⟨Z2043,(R Z7249 u28 28),Z2043,Z2043⟩,Z2819⟩,⟨⟨(R u102 Z292 102),Z4230,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1141,Z5846,Z1141,Z1141⟩,⟨(R u107 Z2227 107),Z7406,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u65 Z449 65),(R Z4764 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1460 u90 90) u91 91) u96 96),(R Z6715 u16 16),(R (R (R Z1460 u90 90) u91 91) u96 96),(R (R (R Z1460 u90 90) u91 91) u96 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7626 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3352⟩,⟨⟨(R u109 Z657 109),Z5041,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1858,(R Z6927 u16 16),Z1858,Z1858⟩,⟨(R u113 Z2605 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z774,(R Z5082 u78 78),Z774,Z774⟩,⟨Z1887,Z6977,Z1887,Z1887⟩,(R u124 Z2671 124)⟩,⟨⟨Z176,Z4056,Z176,Z176⟩,⟨Z1036,Z5318,Z1036,Z1036⟩,⟨(R u102 Z2079 102),(R Z7303 u16 16),(R u102 Z2079 102),(R u102 Z2079 102)⟩,Z2853⟩,⟨⟨(R u87 Z346 87),Z4366,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1193 87),(R Z6040 u16 16),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2251 43),(R (R (R Z7452 u28 28) u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4811,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u32 Z1582 32),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u49 Z2497 49),(R (R Z7681 u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5172 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1979 102),(R Z7053 u16 16),(R u102 Z1979 102),(R u102 Z1979 102)⟩,Z2731⟩,⟨⟨(R u1 Z195 1),(R Z4124 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1098,Z5477,Z1098,Z1098⟩,⟨Z2095,(R (R Z7333 u16 16) u28 28),Z2095,Z2095⟩,(R Z2888 u128 128)⟩,⟨⟨(R Z379 u16 16),Z4680,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1220,Z6296,Z1220,Z1220⟩,⟨(R u45 Z2308 45),Z7507,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3203⟩,⟨⟨(R Z587 u16 16),Z4900,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1731,(R (R Z6817 u64 64) u128 128),Z1731,Z1731⟩,⟨(R u113 Z2521 113),(R (R (R Z7753 u28 28) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3495⟩⟩,⟨⟨⟨Z87,Z3827,Z87,Z87⟩,⟨(R u87 Z981 87),Z5202,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1996,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1996,Z1996⟩,(R u102 Z2779 102)⟩,⟨⟨Z268,(R Z4176 u78 78),Z268,Z268⟩,⟨Z1129,Z5801,Z1129,Z1129⟩,⟨Z2204,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u128 128),Z2204,Z2204⟩,(R u124 Z2973 124)⟩,⟨⟨Z400,(R Z4733 u78 78),Z400,Z400⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R (R Z6566 u28 28) u64 64) u128 128),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u45 Z2330 45),Z7573,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3262 u128 128)⟩,⟨⟨Z612,Z4936,Z612,Z612⟩,⟨(R u107 Z1818 107),(R (R Z6883 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),(R (R Z7822 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3551⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,⟨Z1019,Z5284,Z1019,Z1019⟩,⟨Z2048,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2048,Z2048⟩,(R u87 Z2823 87)⟩,⟨⟨Z309,Z4236,Z309,Z309⟩,⟨(R u87 Z1175 87),Z5855,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u107 Z2232 107),Z7411,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 Z3082 124)⟩,⟨⟨Z463,Z4775,Z463,Z463⟩,⟨(R u93 Z1496 93),Z6726,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7633 u28 28),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3372⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5046,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1866,Z6933,Z1866,Z1866⟩,⟨(R u113 Z2616 113),(R (R Z7851 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3721,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z810,(R Z5093 u78 78),Z810,Z810⟩,⟨(R u45 Z1904 45),(R (R Z6991 u64 64) u128 128),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2677⟩,⟨⟨Z181,Z4096,Z181,Z181⟩,⟨Z1041,Z5323,Z1041,Z1041⟩,⟨Z2083,(R Z7308 u16 16),Z2083,Z2083⟩,(R Z2864 u64 64)⟩,⟨⟨Z356,Z4619,Z356,Z356⟩,⟨(R u87 Z1197 87),(R (R Z6232 u64 64) u128 128),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2272 107),(R (R Z7473 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u43 Z519 43),Z4875,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1614 93),Z6788,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2508 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z894 26),(R Z5177 u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u102 Z1984 102),(R Z7097 u28 28),(R u102 Z1984 102),(R u102 Z1984 102)⟩,Z2749⟩,⟨⟨(R u1 Z207 1),(R Z4132 u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1105,Z5490,Z1105,Z1105⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7337 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2892 u128 128)⟩,⟨⟨Z386,Z4692,Z386,Z386⟩,⟨(R u87 Z1230 87),Z6332,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u109 Z2313 109),(R Z7527 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3208 u128 128)⟩,⟨⟨Z592,(R Z4912 u78 78),Z592,Z592⟩,⟨(R u102 Z1768 102),Z6834,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2527 49),(R (R (R Z7765 u28 28) u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z992,Z5213,Z992,Z992⟩,⟨Z2018,Z7210,Z2018,Z2018⟩,Z2795⟩,⟨⟨(R Z272 u38 38),(R Z4188 u78 78),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1133,Z5810,Z1133,Z1133⟩,⟨(R u43 Z2213 43),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 Z2986 124)⟩,⟨⟨Z405,Z4750,Z405,Z405⟩,⟨(R u26 Z1327 26),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 Z2336 45),(R (R Z7587 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3321⟩,⟨⟨Z616,Z4960,Z616,Z616⟩,⟨Z1833,(R Z6907 u28 28),Z1833,Z1833⟩,⟨(R u49 Z2576 49),Z7833,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3575⟩⟩,⟨⟨⟨Z158,Z3976,Z158,Z158⟩,⟨Z1024,Z5296,Z1024,Z1024⟩,⟨Z2056,(R (R Z7286 u64 64) u128 128),Z2056,Z2056⟩,(R u87 Z2831 87)⟩,⟨⟨(R Z324 u23 23),Z4248,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u87 Z1179 87),Z5862,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u107 Z2236 107),(R (R Z7422 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u26 Z471 26),Z4780,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u93 Z1506 93),(R Z6748 u16 16),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨Z2435,(R Z7650 u28 28),Z2435,Z2435⟩,Z3380⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5053,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1873,Z6939,Z1873,Z1873⟩,Z2647,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z825 u78 78),(R Z5098 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u109 (R u102 Z1925 102) 109),Z7012,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,(R u49 Z2694 49)⟩,⟨⟨Z187,Z4104,Z187,Z187⟩,⟨(R Z1067 u29 29),Z5403,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u102 Z2087 102),(R Z7320 u16 16),(R u102 Z2087 102),(R u102 Z2087 102)⟩,Z2869⟩,⟨⟨Z363,Z4668,Z363,Z363⟩,⟨(R u32 Z1212 32),(R Z6248 u16 16),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z7482 u64 64) u128 128),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3158⟩,⟨⟨(R u107 Z542 107),Z4889,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R u32 (R (R Z1649 u16 16) u30 30) 32) u64 64),Z6793,(R (R u32 (R (R Z1649 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1649 u16 16) u30 30) 32) u64 64)⟩,⟨(R u113 Z2513 113),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3811,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z931 u90 90),(R Z5182 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u102 Z1988 102),(R (R Z7162 u64 64) u128 128),(R u102 Z1988 102),(R u102 Z1988 102)⟩,(R u102 Z2763 102)⟩,⟨⟨(R u65 Z227 65),(R Z4164 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1114,Z5495,Z1114,Z1114⟩,⟨Z2175,(R Z7348 u16 16),Z2175,Z2175⟩,(R u113 Z2928 113)⟩,⟨⟨Z392,Z4705,Z392,Z392⟩,⟨(R u87 Z1237 87),Z6384,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u109 Z2317 109),(R (R Z7556 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z599,(R Z4917 u78 78),Z599,Z599⟩,⟨(R u102 Z1774 102),(R (R (R Z6847 u28 28) u64 64) u128 128),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2532 49),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z999,Z5218,Z999,Z999⟩,⟨Z2028,Z7230,Z2028,Z2028⟩,(R Z2810 u23 23)⟩,⟨⟨(R u102 Z283 102),Z4220,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1137,Z5839,Z1137,Z1137⟩,⟨(R u43 Z2223 43),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R u65 Z437 65),(R Z4759 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u27 Z1383 27) u28 28),(R (R Z6672 u64 64) u128 128),(R (R u27 Z1383 27) u28 28),(R (R u27 Z1383 27) u28 28)⟩,⟨(R u109 Z2358 109),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3328⟩,⟨⟨(R u45 Z625 45),Z5023,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1850,(R Z6919 u16 16),Z1850,Z1850⟩,⟨(R u49 Z2591 49),(R (R Z7839 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3615⟩⟩,⟨⟨⟨Z162,Z4032,Z162,Z162⟩,⟨Z1028,Z5301,Z1028,Z1028⟩,⟨Z2066,(R Z7293 u16 16),Z2066,Z2066⟩,Z2840⟩,⟨⟨(R u87 Z332 87),Z4256,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1183 87),Z5871,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u107 Z2240 107),Z7430,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨(R u26 Z476 26),Z4794,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u93 Z1514 93),Z6759,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7666 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3392⟩,⟨⟨(R Z748 u16 16),(R Z5066 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1878,Z6954,Z1878,Z1878⟩,(R Z2652 u60 60),Z3683⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25000 ok25000)
