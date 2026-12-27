import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s41364 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 17180360760) (lf 57349)) (node (lf 130303739076749) (lf 1135019269370642508) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322191048) (lf 131955220676686) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16175194319) (lf 792721504743063564) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268778629) (lf 3244397) (lf 10268778629) (lf 10268778629)) (node (lf 1405189058732695576) (lf 7822257240352062128152) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 9150593986187708924056) (lf 9298077849736501100602) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16980582645) (lf 1071971070053826574) (lf 16980582645) (lf 16980582645))) (node (node (lf 1243039678052057092) (lf 11544059934) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1663171) (lf 900822184887795742) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 116012436488200) (lf 7315726437) (lf 7315726437)) (node (lf 141304224719085) (lf 129753110380600) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1368227) (lf 16107724912) (lf 1368227) (lf 1368227)) (node (lf 7181295691) (lf 1116994973712973882) (lf 7181295691) (lf 7181295691)) (node (lf 16712016073) (lf 134154378182751) (lf 16712016073) (lf 16712016073)) (node (lf 3490065) (lf 1062940778772791334) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1204363) (lf 3539273) (lf 140750642249788) (lf 1204363)) (node (lf 11289920815357227327522) (lf 1117024662070427760) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 102762974726248130400632852) (lf 7600896327959819272246) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 140746884055052) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11476787339) (lf 3228021) (lf 11476787339) (lf 11476787339)) (node (lf 105015911211163) (lf 8265060162915189489688) (lf 105015911211163) (lf 105015911211163)) (node (lf 137453047988378) (lf 9150485886046581620800) (lf 137453047988378) (lf 137453047988378)) (node (lf 16712130743) (lf 13959102484) (lf 16712130743) (lf 16712130743))) (node (node (lf 1253401) (lf 123156241842206) (lf 1253401) (lf 1253401)) (node (lf 8412670172896167502018) (lf 918844280247222302) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 14161674400) (lf 15906676901) (lf 15906676901)) (node (lf 140754267586750) (lf 114362363936836) (lf 140754267586750) (lf 140754267586750))) (node (node (lf 1324114369164140578) (lf 1135007172595253302) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 12249124496039062568972) (lf 1135023665873649748) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16846250155) (lf 6051171642093026263048) (lf 16846250155) (lf 16846250155)) (node (lf 3359007) (lf 114360618287146) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 1071971073275052094) (lf 11074084997)) (node (lf 34638441930803) (lf 11543969816) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777875) (lf 9298059833138968330294) (lf 1777875) (lf 1777875)) (node (lf 141303419117745) (lf 9003074034455920082956) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2080497675) (lf 3416479) (lf 2080497675) (lf 2080497675)) (node (lf 35738356244511) (lf 1409054) (lf 35738356244511) (lf 35738356244511)) (node (lf 141302345441489) (lf 9298239982621621616704) (lf 141302345441489) (lf 141302345441489)) (node (lf 141303956283609) (lf 140748495519780) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 118757994471560) (lf 102266124656698) (lf 118757994471560) (lf 118757994471560)) (node (lf 1646665) (lf 1135023662652096542) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 950367284923760682) (lf 15638257831) (lf 15638257831)) (node (lf 141304224686305) (lf 765702100633337892) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15637815461) (lf 1080971125435793466) (lf 15637815461) (lf 15637815461)) (node (lf 1062962225558880396) (lf 105565599039546) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091627) (lf 936839991085285384) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162411) (lf 1153052357899960362) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 1099008065410072684) (lf 13355786375)) (node (lf 135802505322675) (lf 116558433779736) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288969) (lf 7379562422871689527354) (lf 6510288969) (lf 6510288969)) (node (lf 66528306159701) (lf 936842190511226894) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 149536802717708) (lf 878301993096364056) (lf 149536802717708) (lf 149536802717708)) (node (lf 1441187619047669808) (lf 14227767326) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892581) (lf 9150666036628746534988) (lf 1892581) (lf 1892581)) (node (lf 16980599019) (lf 882802294725836848) (lf 16980599019) (lf 16980599019))) (node (node (lf 1261708) (lf 13087719478) (lf 1261708) (lf 1261708)) (node (lf 114912455598217) (lf 16912842876) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196226605860044872) (lf 129756532932664) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3318163) (lf 1062963872275464228) (lf 3318163) (lf 3318163))) (node (node (lf 129205167038635) (lf 1135012670153392192) (lf 129205167038635) (lf 129205167038635)) (node (lf 1071971074416656582) (lf 138551351017536) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9298240007368016167084) (lf 8560172030501967134728) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3277113) (lf 1098992670099800112) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 155655) (lf 3195205) (lf 129756331606072) (lf 155655)) (node (lf 1062944631225090188) (lf 1008922875703066708) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080987069898653896) (lf 131955623329876) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1974385) (lf 738667308729532428) (lf 1974385) (lf 1974385))) (node (node (lf 900803497552822404) (lf 3285391) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 33539064487979) (lf 9297996766251510611992) (lf 33539064487979) (lf 33539064487979)) (node (lf 680011) (lf 8855392020763685584954) (lf 680011) (lf 680011)) (node (lf 139104664461525) (lf 1153051256509267982) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2080579607) (lf 107214597963806) (lf 2080579607) (lf 2080579607)) (node (lf 55531042086981) (lf 1008908577555300382) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852630117) (lf 116012436520972) (lf 7852630117) (lf 7852630117)) (node (lf 139105000128748) (lf 104464342564924) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 160531180961796) (lf 16644595832) (lf 160531180961796) (lf 160531180961796)) (node (lf 13758980235) (lf 954873083708735560) (lf 13758980235) (lf 13758980235)) (node (lf 8255283307) (lf 1062977069569114216) (lf 8255283307) (lf 8255283307)) (node (lf 3195157) (lf 936856485773213734) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 134154378182716) (lf 7158066364012550996100)) (node (lf 12282388627) (lf 10200793112) (lf 12282388627) (lf 12282388627)) (node (lf 134154915848402) (lf 9150422830154240180278) (lf 134154915848402) (lf 134154915848402)) (node (lf 141303419363537) (lf 1071933684510588940) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1126004372998078634) (lf 7822347312344609701912) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241820749) (lf 8855355995265201438784) (lf 6241820749) (lf 6241820749)) (node (lf 2023607) (lf 130849266171924) (lf 2023607) (lf 2023607))) (node (node (lf 10330428896601853558792) (lf 136350381572126) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8412670172895966150788) (lf 927853678659469342) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 950356289404665892) (lf 1892455) (lf 1892455)) (node (lf 17249050873) (lf 129756332032108) (lf 17249050873) (lf 17249050873))) (node (node (lf 12282290311) (lf 900822184887795747) (lf 12282290311) (lf 12282290311)) (node (lf 130306155323595) (lf 1117024660526923888) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930667) (lf 114358336258056) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490079) (lf 140748897353770) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 1153052359242137662) (lf 13221798021)) (node (lf 31339772698647) (lf 927836091439497240) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728711) (lf 7822347328837284118582) (lf 1728711) (lf 1728711)) (node (lf 9445818464106941382832) (lf 792721504877281294) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5301854223) (lf 3539325) (lf 5301854223) (lf 5301854223)) (node (lf 106115691405495) (lf 112161729380382) (lf 106115691405495) (lf 106115691405495)) (node (lf 140752589619408) (lf 8265096218100487585864) (lf 140752589619408) (lf 140752589619408)) (node (lf 1153058410315284696) (lf 792727003643379754) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3959676955) (lf 123156846370912) (lf 3959676955) (lf 3959676955)) (node (lf 12101532535098123534404) (lf 1117024657037197342) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15503777959) (lf 1071972721200316458) (lf 15503777959) (lf 15503777959)) (node (lf 141303956119745) (lf 1153018272636338212) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 127555161342116) (lf 1135014320964337722) (lf 127555161342116) (lf 127555161342116)) (node (lf 12322848423038629232654) (lf 116560715481146) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 130307900154029) (lf 1153018270757289992) (lf 130307900154029) (lf 130307900154029)) (node (lf 3178801) (lf 114361020907568) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 1153051262549065832) (lf 11208417415)) (node (lf 855784546461073558) (lf 138548666662936) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973286937) (lf 9150449853951027707962) (lf 5973286937) (lf 5973286937)) (node (lf 66528306045013) (lf 936846588557803534) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1543675923) (lf 878304192119652376) (lf 1543675923) (lf 1543675923)) (node (lf 141300197744801) (lf 16912449566) (lf 141300197744801) (lf 141300197744801)) (node (lf 1876131) (lf 9150666037728258162766) (lf 1876131) (lf 1876131)) (node (lf 2056379) (lf 1071953479075741744) (lf 2056379) (lf 2056379))) (node (node (lf 10551960982613777399822) (lf 13087801408) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 119311039013001) (lf 927841590339813430) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835915977) (lf 134154579509308) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178761) (lf 1153049058962374692) (lf 3178761) (lf 3178761))) (node (node (lf 1053936882281627786) (lf 1008916280780783688) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1071970524325265550) (lf 123158724870216) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9298240007367613317292) (lf 1071971069651173384) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3178813) (lf 1153052358302613552) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 140753326932024) (lf 1138821)) (node (lf 167133284139057) (lf 1135023665269669972) (lf 167133284139057) (lf 167133284139057)) (node (lf 1745107) (lf 136354475212896) (lf 1745107) (lf 1745107)) (node (lf 62129722695729) (lf 936839991353720844) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2885804043) (lf 3441009) (lf 2885804043) (lf 2885804043)) (node (lf 67624059232299) (lf 7600959361861928157208) (lf 67624059232299) (lf 67624059232299)) (node (lf 1007643) (lf 9150593969139103825978) (lf 1007643) (lf 1007643)) (node (lf 9298276040563618513108) (lf 13959954452) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3691241495) (lf 105557411520542) (lf 3691241495) (lf 3691241495)) (node (lf 97926681115943859833552900) (lf 900825483422728222) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 140751649488910) (lf 7852564517) (lf 7852564517)) (node (lf 17249034431) (lf 129753110380604) (lf 17249034431) (lf 17249034431))) (node (node (lf 1417381) (lf 878304194132918326) (lf 1417381) (lf 1417381)) (node (lf 1679437) (lf 1008918478260535372) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 140753461993582) (lf 7181262891) (lf 7181262891)) (node (lf 3326229) (lf 140751448358950) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 1071986461069115452) (lf 4630585349)) (node (lf 8929061901273685835922) (lf 900803493189894168) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729111) (lf 7600923349557583544374) (lf 729111) (lf 729111)) (node (lf 132507057856721) (lf 1153025967607234572) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1207006482449645572) (lf 3449251) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 68723839311931) (lf 8265096191712208519192) (lf 68723839311931) (lf 68723839311931)) (node (lf 778319) (lf 8855365002464456196160) (lf 778319) (lf 778319)) (node (lf 66528306077753) (lf 129756331606036) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330573028832560971784) (lf 1409059) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 5302181895) (lf 1117004865827602462) (lf 5302181895) (lf 5302181895)) (node (lf 7047274535) (lf 140751649669156) (lf 7047274535) (lf 7047274535)) (node (lf 17249018097) (lf 1062977066146562152) (lf 17249018097) (lf 17249018097))) (node (node (lf 1035927981061849222) (lf 918836583665786938) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871693) (lf 109963377180726) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722662989) (lf 114359947821064) (lf 62129722662989) (lf 62129722662989)) (node (lf 3227941) (lf 936856486041649194) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3440987) (lf 140751448604740) (lf 2617319431)) (node (lf 34638307581975) (lf 1116987275789402136) (lf 34638307581975) (lf 34638307581975)) (node (lf 1630359) (lf 8265096208204882935862) (lf 1630359) (lf 1630359)) (node (lf 111830139851395719213236274) (lf 114359947870222) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13825597578) (lf 94568939978776) (lf 13825597578) (lf 13825597578)) (node (lf 105565935583414) (lf 131952938975262) (lf 105565935583414) (lf 105565935583414)) (node (lf 1153045214162190496) (lf 9298239987019668127816) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 2056315) (lf 855777398426681386) (lf 2056315) (lf 2056315))) (node (node (lf 1269899) (lf 131952939393136) (lf 1269899) (lf 1269899)) (node (lf 12101532535098123517960) (lf 12886310976) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 62129454243913) (lf 950367285326413872) (lf 62129454243913) (lf 62129454243913)) (node (lf 3187075) (lf 1062939679261163556) (lf 3187075) (lf 3187075))) (node (node (lf 127555161325704) (lf 927847087293972544) (lf 127555161325704) (lf 127555161325704)) (node (lf 114912858300559) (lf 138550948364346) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091597) (lf 882780298319200264) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195187) (lf 1062946276330930224) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1677795335) (lf 3178857) (lf 1153055660864077932) (lf 1677795335)) (node (lf 1107989974220062870) (lf 7822239225953552613400) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885013) (lf 8265042167208377647162) (lf 16711885013) (lf 16711885013)) (node (lf 13724936103172250566740) (lf 1062927584633257998) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 82814444134824463330082835) (lf 954870333587488792) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 140750441922720) (lf 918834384642424862) (lf 140750441922720) (lf 140750441922720)) (node (lf 1892515) (lf 9298239993616737894484) (lf 1892515) (lf 1892515)) (node (lf 68727329366077) (lf 855781796473192498) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15100813465) (lf 13691805772) (lf 15100813465) (lf 15100813465)) (node (lf 8560226109437932765320) (lf 1116992774689718326) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388489) (lf 114361960652862) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178765) (lf 765703200144965670) (lf 3178765) (lf 3178765))) (node (node (lf 97318390292621) (lf 1135017070347386952) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573321) (lf 113263388508236) (lf 123709085573321) (lf 123709085573321)) (node (lf 1648379043718709350) (lf 1153049057083326472) (lf 1648379043718709350) (lf 1648379043718709350)) (node (lf 3326269) (lf 1062947375842558002) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1138823) (lf 3408201) (lf 1062953972912341052) (lf 1138823)) (node (lf 16174817457) (lf 1117015865977405536) (lf 16174817457) (lf 16174817457)) (node (lf 1744981) (lf 138555109113976) (lf 1744981) (lf 1744981)) (node (lf 1657386792662138928) (lf 9002803818478277361676) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10403029131) (lf 3539313) (lf 10403029131) (lf 10403029131)) (node (lf 94905178124557991190806554) (lf 9150485864056349065240) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1728667) (lf 9298276008120105762874) (lf 1728667) (lf 1728667)) (node (lf 8121147447) (lf 91263491948564) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282175639) (lf 109964249595934) (lf 12282175639) (lf 12282175639)) (node (lf 125908377215173) (lf 1008911876090232862) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 116009886548010) (lf 15638241477) (lf 15638241477)) (node (lf 16846348479) (lf 1044939577892864062) (lf 16846348479) (lf 16846348479))) (node (node (lf 11611185285) (lf 954863187500105782) (lf 11611185285) (lf 11611185285)) (node (lf 51132458639373) (lf 1117005968829251662) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726059) (lf 630578718649188360) (lf 15906726059) (lf 15906726059)) (node (lf 3424537) (lf 1153018273038991402) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3440975) (lf 936856487383826494) (lf 2483200005)) (node (lf 1999026) (lf 1008889885857398808) (lf 1999026) (lf 1999026)) (node (lf 974919) (lf 9298023804341949300790) (lf 974919) (lf 974919)) (node (lf 132507057660081) (lf 1062963870664851468) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13758472325) (lf 3187075) (lf 13758472325) (lf 13758472325)) (node (lf 173731159187514) (lf 8855446045267516456984) (lf 173731159187514) (lf 173731159187514)) (node (lf 1585320401457348696) (lf 9150539929242110165056) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 113643491687329514818043960) (lf 140753461166100) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 972865490711134344) (lf 100067101294627) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13490512007) (lf 1135020364117164062) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 950357389318963242) (lf 6912794663) (lf 6912794663)) (node (lf 17248952513) (lf 1099008062188847212) (lf 17248952513) (lf 17248952513))) (node (node (lf 11879637129) (lf 954870335869190202) (lf 11879637129) (lf 11879637129)) (node (lf 130305886822541) (lf 123157516910646) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788193594314408036) (lf 936838891573641224) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162407) (lf 140751448391722) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 1062977069367787624) (lf 4765048839)) (node (lf 93696104703966975552176150) (lf 105563317338136) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288981) (lf 9150593966940080570422) (lf 6510288981) (lf 6510288981)) (node (lf 16846315699) (lf 140748226936846) (lf 16846315699) (lf 16846315699))) (node (node (lf 3288457225) (lf 10939990040) (lf 3288457225) (lf 3288457225)) (node (lf 35738356228145) (lf 12482723870) (lf 35738356228145) (lf 35738356228145)) (node (lf 942183) (lf 9150539935839179931724) (lf 942183) (lf 942183)) (node (lf 8255332411) (lf 801737501433020464) (lf 8255332411) (lf 8255332411))) (node (node (lf 10805797005) (lf 136350985904248) (lf 10805797005) (lf 10805797005)) (node (lf 128107132035271) (lf 14228488276) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 140751649767472) (lf 66528037642313) (lf 66528037642313)) (node (lf 3252619) (lf 8560145024297365651492) (lf 3252619) (lf 3252619))) (node (node (lf 1342130965958639626) (lf 1008911880586788928) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 131405532717255) (lf 116561118134336) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127590573) (lf 140746615652360) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424567) (lf 1153029268558086192) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205143286557491204) (lf 3309929) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 66524816023577) (lf 9297978751853001097240) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101272217) (lf 7822338323837052616762) (lf 15101272217) (lf 15101272217)) (node (lf 139104664576213) (lf 936856484162600974) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46730922074117) (lf 1080947480969371672) (lf 46730922074117) (lf 46730922074117)) (node (lf 581699) (lf 1080963973643681822) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 9298276029010826690656) (lf 1990851) (lf 1990851)) (node (lf 14020088513050138345532) (lf 104464342564920) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 319523) (lf 14228676692) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 927843789363068986) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 1062965523690389572) (lf 15638241481) (lf 15638241481)) (node (lf 3375377) (lf 1153018272770555942) (lf 3375377) (lf 3375377))) (node (node (lf 130303739125901) (lf 1008918479804039244) (lf 130303739125901) (lf 130303739125901)) (node (lf 132505178579145) (lf 136353133035596) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194347) (lf 720654015100207116) (lf 16175194347) (lf 16175194347)) (node (lf 3375425) (lf 104457765879864) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 1098982770468175928) (lf 90117)) (node (lf 792728653582860428) (lf 1008919579315667022) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080978823360118984) (lf 136353267253326) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16040943823) (lf 87970325954572) (lf 16040943823) (lf 16040943823))) (node (node (lf 110511187370117) (lf 3309933) (lf 110511187370117) (lf 110511187370117)) (node (lf 1531963) (lf 8264979098121896673304) (lf 1531963) (lf 1531963)) (node (lf 761931) (lf 7822347331036307374138) (lf 761931) (lf 761931)) (node (lf 136905641205973) (lf 140751448162318) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1243039678253408260) (lf 13087637534) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1613893) (lf 918836583665713182) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 140751649439752) (lf 7852597349) (lf 7852597349)) (node (lf 1153060609606975724) (lf 130852622024760) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1400995) (lf 16643981347) (lf 1400995) (lf 1400995)) (node (lf 99740291179273090748661770) (lf 1135009372222488634) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9150666052579048063176) (lf 17181573203) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522833) (lf 1071947978161750054) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335435) (lf 3244363) (lf 127557308317756) (lf 1335435)) (node (lf 11289920813158002606098) (lf 1135039060579942512) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134704738771141) (lf 7822257256844736544822) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107185) (lf 882782497342455820) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 13624270987) (lf 3277173) (lf 13624270987) (lf 13624270987)) (node (lf 138001528610987) (lf 8855355973274968883224) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321749) (lf 9298059838636526469184) (lf 6510321749) (lf 6510321749)) (node (lf 2023667) (lf 129749620293652) (lf 2023667) (lf 2023667))) (node (node (lf 13745439023113) (lf 123158389325854) (lf 13745439023113) (lf 13745439023113)) (node (lf 7822338331541218279556) (lf 1008916274136809502) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 17181179987) (lf 16443547845) (lf 16443547845)) (node (lf 140754267521214) (lf 1062957274937262148) (lf 140754267521214) (lf 140754267521214))) (node (node (lf 1324114368157466630) (lf 1135014320695902262) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 12249124504285601153036) (lf 1080987067414872160) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15772246187) (lf 6272532570977943535624) (lf 15772246187) (lf 15772246187)) (node (lf 3408159) (lf 1044928579018129450) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 140751448555582) (lf 13221568645)) (node (lf 31339772796967) (lf 819749700382408728) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777863) (lf 7822338321638029361206) (lf 1777863) (lf 1777863)) (node (lf 9445818464107210014896) (lf 1153052355886694412) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5301723147) (lf 3441021) (lf 5301723147) (lf 5301723147)) (node (lf 35738356211743) (lf 100067101294622) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709622460577) (lf 9150503904843137646664) (lf 123709622460577) (lf 123709622460577)) (node (lf 141303956185305) (lf 792724804620124198) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1269787) (lf 107214867365946) (lf 1269787) (lf 1269787)) (node (lf 57729259987013) (lf 1080987063388209182) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 116012436766762) (lf 16040911047) (lf 16040911047)) (node (lf 141304224555201) (lf 936842191987621924) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15637717129) (lf 1116994970222805027) (lf 15637717129) (lf 15637717129)) (node (lf 1062963875027648652) (lf 109963645616186) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507057873069) (lf 765686707470549000) (lf 132507057873069) (lf 132507057873069)) (node (lf 3195179) (lf 1153055656434892842) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 140753327751276) (lf 10134610055)) (node (lf 100617327796375) (lf 123155503644696) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120967257) (lf 7600923351756606799930) (lf 8120967257) (lf 8120967257)) (node (lf 68727329415253) (lf 1153014972625010702) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 149536802717704) (lf 837753097467224088) (lf 149536802717704) (lf 149536802717704)) (node (lf 1441187618913452080) (lf 15033171998) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925349) (lf 9298276018015710412876) (lf 1925349) (lf 1925349)) (node (lf 16980598971) (lf 114361021759536) (lf 16980598971) (lf 16980598971))) (node (node (lf 1310860) (lf 12483584058) (lf 1310860) (lf 1310860)) (node (lf 128107668906181) (lf 837769597792239670) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282196226605860028488) (lf 14161674300) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3326211) (lf 1071971071530221604) (lf 3326211) (lf 3326211))) (node (node (lf 129204227498123) (lf 1135014321366990912) (lf 129204227498123) (lf 129204227498123)) (node (lf 936862535504150670) (lf 112163608428616) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8855504637150434525356) (lf 1153029265873731592) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3309881) (lf 140751448440880) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 134154378182712) (lf 155659)) (node (lf 1062946280693858444) (lf 1008922877850550356) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 696403) (lf 136353669906516) (lf 696403) (lf 696403)) (node (lf 62129856946281) (lf 936838891842076684) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1138699) (lf 3342703) (lf 1138699) (lf 1138699)) (node (lf 33539064487963) (lf 7527136356769936703512) (lf 33539064487963) (lf 33539064487963)) (node (lf 679963) (lf 9150539925943575281722) (lf 679963) (lf 679963)) (node (lf 16980549861) (lf 1153052356020912142) (lf 16980549861) (lf 16980549861))) (node (node (lf 3691192343) (lf 102258473984030) (lf 3691192343) (lf 3691192343)) (node (lf 46734412128261) (lf 1080966172666970142) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 140751649472524) (lf 7315693637) (lf 7315693637)) (node (lf 140754468897004) (lf 107762877497404) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 160535408844834) (lf 16912769148) (lf 160535408844834) (lf 160535408844834)) (node (lf 15772278987) (lf 1008916279237279816) (lf 15772278987) (lf 15772278987)) (node (lf 7315742795) (lf 140753059340392) (lf 7315742795) (lf 7315742795)) (node (lf 3227925) (lf 1153029267886997542) (lf 3227925) (lf 3227925)))) (node (node (node (lf 872488965) (lf 3391821) (lf 17181573180) (lf 872488965)) (node (lf 16308953267) (lf 819738698689265688) (lf 16308953267) (lf 16308953267)) (node (lf 134154714497220) (lf 9297996782744185028662) (lf 134154714497220) (lf 134154714497220)) (node (lf 141303419363505) (lf 1098955282677465100) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 1126004372998078618) (lf 8855364980474223640600) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369941) (lf 9150503900445091135552) (lf 8389369941) (lf 8389369941)) (node (lf 16577781943) (lf 17180360724) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573011789929414664) (lf 136352529055774) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1630279) (lf 954875276826345502) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 116009483075620) (lf 7449944167) (lf 7449944167)) (node (lf 17249050865) (lf 130855843659886) (lf 17249050865) (lf 17249050865))) (node (node (lf 15503646887) (lf 900822190994817082) (lf 15503646887) (lf 15503646887)) (node (lf 114912724082829) (lf 1135039059036438640) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722712141) (lf 792721504474628104) (lf 62129722712141) (lf 62129722712141)) (node (lf 3522847) (lf 936853187506716714) (lf 3522847) (lf 3522847)))) (node (node (node (lf 882795696314450053) (lf 3424599) (lf 1044949475913433156) (lf 882795696314450053)) (node (lf 65424767508519) (lf 954857689203769368) (lf 65424767508519) (lf 65424767508519)) (node (lf 2023635) (lf 8855364996966898057270) (lf 2023635) (lf 2023635)) (node (lf 9445818463007429755056) (lf 87970460139534) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 9597698182) (lf 3383707) (lf 9597698182) (lf 9597698182)) (node (lf 12953575611) (lf 113261241024542) (lf 12953575611) (lf 12953575611)) (node (lf 123709555343520) (lf 9298113886230101524552) (lf 123709555343520) (lf 123709555343520)) (node (lf 1121531563521933528) (lf 801734202898137130) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3959644179) (lf 123156845822019) (lf 3959644179) (lf 3959644179)) (node (lf 12101460469257547055112) (lf 1135043453861691422) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9076870068535266164902) (lf 1098994318964588586) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141303419248833) (lf 1062939679261130788) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1044931881714614408) (lf 900825489529700416) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12322920488879339945998) (lf 123157785346106) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104396091621) (lf 936846588155150344) (lf 139104396091621) (lf 139104396091621)) (node (lf 3211569) (lf 1098975073886732336) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13356032135) (lf 3228003) (lf 1153055660595642472) (lf 13356032135)) (node (lf 1107989974220161190) (lf 6863008534118911098904) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901657) (lf 9298023806540972556346) (lf 8120901657) (lf 8120901657)) (node (lf 68727329300565) (lf 114358739206158) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1812111379) (lf 900809545872900120) (lf 1812111379) (lf 1812111379)) (node (lf 141300197630113) (lf 837769590141796382) (lf 141300197630113) (lf 141300197630113)) (node (lf 1925351) (lf 8855446078252865290324) (lf 1925351) (lf 1925351)) (node (lf 16846315707) (lf 1098975076840013872) (lf 16846315707) (lf 16846315707))) (node (node (lf 10551960982613777367054) (lf 13423108168) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128107132035209) (lf 954863188104085558) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016103) (lf 17180549180) (lf 16712016103) (lf 16712016103)) (node (lf 3211529) (lf 1153051257985663012) (lf 3211529) (lf 3211529))) (node (node (lf 8633913990596238000266) (lf 1080973874818842696) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912858317001) (lf 131954818023496) (lf 114912858317001) (lf 114912858317001)) (node (lf 1957999) (lf 1098992667415445512) (lf 1957999) (lf 1957999)) (node (lf 3195197) (lf 1153055656837546032) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 140753461166136) (lf 1204357)) (node (lf 12953460909) (lf 1135023667417153620) (lf 12953460909) (lf 12953460909)) (node (lf 1728707) (lf 138553498501216) (lf 1728707) (lf 1728707)) (node (lf 1657386792662171752) (lf 1153012773467504652) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2885902347) (lf 3457393) (lf 2885902347) (lf 2885902347)) (node (lf 34638576115755) (lf 7822320290746845429784) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608356753915930) (lf 9298167921729048674362) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023543) (lf 129753110380564) (lf 2023543) (lf 2023543))) (node (node (lf 84022336846697872777953286) (lf 105564055535646) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 117111747322053) (lf 918839882200645662) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 116009885581332) (lf 6778560549) (lf 6778560549)) (node (lf 17249001711) (lf 130852622024764) (lf 17249001711) (lf 17249001711))) (node (node (lf 15369347237) (lf 864791194952532022) (lf 15369347237) (lf 15369347237)) (node (lf 59928551710789) (lf 1117004869317623884) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 140753864646772) (lf 16040960235) (lf 16040960235)) (node (lf 3277079) (lf 9003074048749571244070) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3539277) (lf 140753326932028) (lf 1409392645)) (node (lf 16443138213) (lf 918817891967811608) (lf 16443138213) (lf 16443138213)) (node (lf 680007) (lf 7822284278442500816950) (lf 680007) (lf 680007)) (node (lf 132507057856689) (lf 936856484028383244) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11610988683) (lf 3473785) (lf 11610988683) (lf 11610988683)) (node (lf 173727132655674) (lf 8855392002071987912728) (lf 173727132655674) (lf 173727132655674)) (node (lf 778271) (lf 9150512907644345892928) (lf 778271) (lf 778271)) (node (lf 13872496543863466164312) (lf 17181573140) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88520954929289) (lf 1409187) (lf 88520954929289) (lf 88520954929289)) (node (lf 98531217785703672605851654) (lf 1135019264605519902) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927751) (lf 950352991003951142) (lf 7449927751) (lf 7449927751)) (node (lf 17249018081) (lf 1071984265401319528) (lf 17249018081) (lf 17249018081))) (node (node (lf 11879637157) (lf 918841538850160698) (lf 11879637157) (lf 11879637157)) (node (lf 130306155323589) (lf 112162400469046) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930637) (lf 1062937482117349384) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260709) (lf 1153029268155433002) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3490139) (lf 9003056050843736145988) (lf 2617368583)) (node (lf 93694038668630720082395158) (lf 1135001674298916888) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023575) (lf 8855392018564662329398) (lf 2023575) (lf 2023575)) (node (lf 16577896691) (lf 1044923084010487822) (lf 16577896691) (lf 16577896691))) (node (node (lf 13825597574) (lf 94568201084952) (lf 13825597574) (lf 13825597574)) (node (lf 1581121) (lf 136350985551902) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 9298276015816687157320) (lf 843877) (lf 843877)) (node (lf 8389615731) (lf 114360619106346) (lf 8389615731) (lf 8389615731))) (node (node (lf 1532059) (lf 131952938975299) (lf 1532059) (lf 1532059)) (node (lf 114912455614661) (lf 13423181896) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500755017) (lf 114361021128752) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195139) (lf 1071946878650122276) (lf 3195139) (lf 3195139))) (node (node (lf 1400875) (lf 927848738507571264) (lf 1400875) (lf 1400875)) (node (lf 131405666967751) (lf 109964048269376) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091565) (lf 114358336585736) (lf 139104396091565) (lf 139104396091565)) (node (lf 3227955) (lf 140749300006960) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1677795333) (lf 3211625) (lf 1153055660998295662) (lf 1677795333)) (node (lf 35737953558553) (lf 8264961083723387158552) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564368537) (lf 9150485882748046737466) (lf 14564368537) (lf 14564368537)) (node (lf 139104933028083) (lf 140747018305550) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 1008913529116033048) (lf 12013723795) (lf 12013723795)) (node (lf 140750441808032) (lf 927841584031383582) (lf 140750441808032) (lf 140750441808032)) (node (lf 1990891) (lf 9298276022413756923988) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675347548) (lf 114361155977266) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15101075617) (lf 13825761358) (lf 15101075617) (lf 15101075617)) (node (lf 8560262138234951729288) (lf 1135007173199233078) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145189) (lf 116012436930622) (lf 16175145189) (lf 16175145189)) (node (lf 3244301) (lf 7010528451209908797478) (lf 3244301) (lf 3244301))) (node (node (lf 130304007577771) (lf 927853686511222860) (lf 130304007577771) (lf 130304007577771)) (node (lf 132505178595529) (lf 116561923440716) (lf 132505178595529) (lf 132505178595529)) (node (lf 13503521126143666995278) (lf 9003074032256896827400) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3162431) (lf 140749434224690) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 140750239547452) (lf 1204359)) (node (lf 131954281685164) (lf 1135030262339436640) (lf 131954281685164) (lf 131954281685164)) (node (lf 64327135043605) (lf 7084387493895012302902) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792527921200) (lf 1153018271025725452) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 11476770955) (lf 3359091) (lf 11476770955) (lf 11476770955)) (node (lf 105015911276715) (lf 9298059816646293913624) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056395) (lf 7600959383852160712768) (lf 2056395) (lf 2056395)) (node (lf 16712130803) (lf 114360618139668) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 112161125400606) (lf 12282159251) (lf 12282159251)) (node (lf 117111478853765) (lf 1080969471201902622) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 116010289201200) (lf 15638241445) (lf 15638241445)) (node (lf 16846282943) (lf 1062953976402378814) (lf 16846282943) (lf 16846282943))) (node (node (lf 15369347237) (lf 954870335600754742) (lf 15369347237) (lf 15369347237)) (node (lf 59928551661581) (lf 1008922876307046484) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 936825697433911304) (lf 16846282987) (lf 16846282987)) (node (lf 3473689) (lf 936846590436851754) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 8560172060188781084734) (lf 4630683653)) (node (lf 16376021156) (lf 1080947480969068568) (lf 16376021156) (lf 16376021156)) (node (lf 581655) (lf 7822320307239519846454) (lf 581655) (lf 581655)) (node (lf 141303419314385) (lf 1071971069919608844) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13758734477) (lf 3219847) (lf 13758734477) (lf 13758734477)) (node (lf 173731159212093) (lf 9150593950447406153752) (lf 173731159212093) (lf 173731159212093)) (node (lf 1585320401457348696) (lf 9298113881832055013440) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 13872496543862660726840) (lf 792723705108496420) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 118757994471574) (lf 107214598930486) (lf 118757994471574) (lf 118757994471574)) (node (lf 15503843527) (lf 1008922871206674462) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 116009885696042) (lf 16040927463) (lf 16040927463)) (node (lf 17248821441) (lf 140753327358060) (lf 17248821441) (lf 17248821441))) (node (node (lf 15637815463) (lf 1008908582051905594) (lf 15637815463) (lf 15637815463)) (node (lf 1062963875027697860) (lf 131953610063926) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13429734148749317144652) (lf 8707601867903835865096) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3211559) (lf 1153049059365027882) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 1071984268622545000) (lf 9597689991)) (node (lf 93696104730989123407757334) (lf 109961363914776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 9298167919530025418806) (lf 5973385289) (lf 5973385289)) (node (lf 9224480056519836713138) (lf 936838891976294414) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3288440841) (lf 10201096216) (lf 3288440841) (lf 3288440841)) (node (lf 35738222010417) (lf 12885426206) (lf 35738222010417) (lf 35738222010417)) (node (lf 942187) (lf 8855446073854818779212) (lf 942187) (lf 942187)) (node (lf 8255266875) (lf 96767761121328) (lf 8255266875) (lf 8255266875))) (node (node (lf 10738679948) (lf 136350985551939) (lf 10738679948) (lf 10738679948)) (node (lf 114912455614601) (lf 15033794656) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196226605860044900) (lf 116010422599730) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260675) (lf 936856485638996004) (lf 3260675) (lf 3260675))) (node (node (lf 10994736881380117200906) (lf 1008913531800387648) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 113813078204559) (lf 123158187999296) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307497500845) (lf 936853185225015304) (lf 130307497500845) (lf 130307497500845)) (node (lf 3506487) (lf 1044949474571255856) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10268778631) (lf 3342697) (lf 10268778631) (lf 10268778631)) (node (lf 1405158271937331224) (lf 7379535382582227583000) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 16711885001) (lf 8265060181606887161914) (lf 16711885001) (lf 16711885001)) (node (lf 16980549875) (lf 1153029266276384782) (lf 16980549875) (lf 16980549875))) (node (node (lf 1243006692703223812) (lf 1080971123154092056) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 614467) (lf 1116992771199516702) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 9298276037806919712880) (lf 1990819) (lf 1990819)) (node (lf 14020088509751603462204) (lf 107762877497400) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 352291) (lf 15033720928) (lf 352291) (lf 352291)) (node (lf 5302231115) (lf 954865387127341114) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803273) (lf 129756331606099) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408145) (lf 91263492096038) (lf 3408145) (lf 3408145))) (node (node (lf 97318390243469) (lf 1080976073842098252) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353741) (lf 138552156323916) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090831) (lf 936826797213990924) (lf 132507192090831) (lf 132507192090831)) (node (lf 3408193) (lf 13959135288) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 114362363183160) (lf 155653)) (node (lf 1062946280693907620) (lf 1080977171206242382) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1080987069898670284) (lf 138552290541646) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16040911055) (lf 114359947853836) (lf 16040911055) (lf 16040911055))) (node (node (lf 13490004101) (lf 3342701) (lf 13490004101) (lf 13490004101)) (node (lf 34638710399027) (lf 8855274908481676066840) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007709) (lf 9150512904345811009594) (lf 1007709) (lf 1007709)) (node (lf 16712114405) (lf 9003056021156922195982) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 1597470) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 927843783054671902) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 950352989259120652) (lf 7047258181) (lf 7047258181)) (node (lf 140754468946164) (lf 134151156957240) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1466531) (lf 16644333688) (lf 1466531) (lf 1466531)) (node (lf 13893214411) (lf 954868685662224448) (lf 13893214411) (lf 13893214411)) (node (lf 1925227) (lf 17181597904) (lf 1925227) (lf 1925227)) (node (lf 3522835) (lf 140748628918310) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1597579) (lf 3293515) (lf 129756331606076) (lf 1597579)) (node (lf 11289920815357025861650) (lf 1135043458626453624) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1098997070630109380) (lf 8264979114614571089974) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507192074449) (lf 114358605021196) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11476885643) (lf 3309941) (lf 11476885643) (lf 11476885643)) (node (lf 138001260109995) (lf 9150503878454858579992) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321741) (lf 7600977398250670227520) (lf 6510321741) (lf 6510321741)) (node (lf 16577880247) (lf 107756703416340) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301653) (lf 131952334995486) (lf 31337759301653) (lf 31337759301653)) (node (lf 8412634141899923931268) (lf 1117002666804314142) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 17181179999) (lf 16443547813) (lf 16443547813)) (node (lf 140753999085758) (lf 140750643003460) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 10847144912192639614982) (lf 864793393975787578) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12249124504285601103884) (lf 1117015864433901664) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9224444023324234301610) (lf 936826796945555464) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440927) (lf 1062942977796046890) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074117765) (lf 3473749) (lf 1153049060707205182) (lf 11074117765)) (node (lf 65424767508531) (lf 837764098891923480) (lf 65424767508531) (lf 65424767508531)) (node (lf 2023641) (lf 8265060179407863906358) (lf 2023641) (lf 2023641)) (node (lf 8892402629997261095088) (lf 738678309348737038) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2080497671) (lf 3473789) (lf 2080497671) (lf 2080497671)) (node (lf 34638576148511) (lf 102266124582942) (lf 34638576148511) (lf 34638576148511)) (node (lf 141302345441441) (lf 9298077857433082495048) (lf 141302345441441) (lf 141302345441441)) (node (lf 9445854497302812360920) (lf 114360350670886) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2080595987) (lf 112161730093132) (lf 2080595987) (lf 2080595987)) (node (lf 40136939708425) (lf 1117015860944044062) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 1044951123436044330) (lf 16040911015) (lf 16040911015)) (node (lf 141303956250849) (lf 1153014974101405732) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 15637815433) (lf 1116994970222878778) (lf 15637815433) (lf 15637815433)) (node (lf 1695823) (lf 112162668904506) (lf 1695823) (lf 1695823)) (node (lf 139104127639757) (lf 936842190108573704) (lf 139104127639757) (lf 139104127639757)) (node (lf 3244331) (lf 936846590839504944) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 140753461969006) (lf 11208351879)) (node (lf 135801968418983) (lf 131951596797976) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288921) (lf 7822284280641524072506) (lf 6510288921) (lf 6510288921)) (node (lf 68727597867109) (lf 936845489046159374) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 149536802701320) (lf 837759151089598488) (lf 149536802701320) (lf 149536802701320)) (node (lf 106115691323553) (lf 16107044894) (lf 106115691323553) (lf 106115691323553)) (node (lf 1990885) (lf 9298113889528636407886) (lf 1990885) (lf 1990885)) (node (lf 2056435) (lf 1044931881311469616) (lf 2056435) (lf 2056435))) (node (node (lf 10551960965571011592206) (lf 13087752250) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128106595131529) (lf 900819992575541302) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803303) (lf 129756532932668) (lf 136905372803303) (lf 136905372803303)) (node (lf 3350935) (lf 1098992669294493732) (lf 3350935) (lf 3350935))) (node (node (lf 837764100167843978) (lf 918844288233209928) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1071971074416656526) (lf 113263120072776) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9298240007368015970476) (lf 1044949471886901256) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3326265) (lf 1153049059767681072) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 17181573176) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 1080980471888609364) (lf 1450033) (lf 1450033)) (node (lf 942163) (lf 138552693194836) (lf 942163) (lf 942163)) (node (lf 62129856946225) (lf 1153011673955860492) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1006739467) (lf 3375473) (lf 1006739467) (lf 1006739467)) (node (lf 67624059232307) (lf 9150449835259330035736) (lf 67624059232307) (lf 67624059232307)) (node (lf 1007691) (lf 9298113878533520130106) (lf 1007691) (lf 1007691)) (node (lf 16980549845) (lf 1153055654555844622) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080563219) (lf 102265520603166) (lf 2080563219) (lf 2080563219)) (node (lf 97926681079912863791333380) (lf 1116994970222805022) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 950352989393338382) (lf 7315693605) (lf 7315693605)) (node (lf 17249034487) (lf 13959954492) (lf 17249034487) (lf 17249034487))) (node (node (lf 1315106069256880132) (lf 16913031292) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893197963) (lf 1080973873275338824) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 1099008065611399276) (lf 7315742763) (lf 7315742763)) (node (lf 3277077) (lf 1062963872409681958) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3440973) (lf 1062977062656868412) (lf 1409359877)) (node (lf 12550824083) (lf 837753097467183128) (lf 12550824083) (lf 12550824083)) (node (lf 729159) (lf 7379562420672666271798) (lf 729159) (lf 729159)) (node (lf 132507191877809) (lf 140746884087820) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5167489035) (lf 3408249) (lf 5167489035) (lf 5167489035)) (node (lf 1126004372998013082) (lf 9150512885654113337368) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8389369933) (lf 9298077853035035983936) (lf 8389369933) (lf 8389369933)) (node (lf 2039929) (lf 114361960480788) (lf 2039929) (lf 2039929))) (node (node (lf 10330573028832560988180) (lf 138549404860446) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 5302198343) (lf 1008918473160097822) (lf 5302198343) (lf 5302198343)) (node (lf 7986815079) (lf 114360215822372) (lf 7986815079) (lf 7986815079)) (node (lf 17249050849) (lf 134154378543220) (lf 17249050849) (lf 17249050849))) (node (node (lf 15503515783) (lf 918836583665713187) (lf 15503515783) (lf 15503515783)) (node (lf 130305886871749) (lf 102266795671606) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792478797) (lf 87970057519112) (lf 68726792478797) (lf 68726792478797)) (node (lf 3178789) (lf 8560145027595900534826) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1062963874422947908) (lf 1105927)) (node (lf 34638307680295) (lf 1008900884732313624) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728663) (lf 9150512902146787754038) (lf 1728663) (lf 1728663)) (node (lf 1990771) (lf 87970460172302) (lf 1990771) (lf 1990771))) (node (node (lf 113259295359110) (lf 136352529055779) (lf 113259295359110) (lf 113259295359110)) (node (lf 12953575607) (lf 116559775957022) (lf 12953575607) (lf 12953575607)) (node (lf 140752589619360) (lf 9150593976835685220424) (lf 140752589619360) (lf 140752589619360)) (node (lf 1153058410315186392) (lf 93469226237994) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3959644171) (lf 123158389948512) (lf 3959644171) (lf 3959644171)) (node (lf 12101532526851584983048) (lf 12215222326) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1908841) (lf 140751649718314) (lf 1908841) (lf 1908841)) (node (lf 9482761497348356702400) (lf 882795691481989156) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 127554490237064) (lf 900827140743299136) (lf 127554490237064) (lf 127554490237064)) (node (lf 12322920488879339913230) (lf 131953878499386) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507057823949) (lf 114358336552968) (lf 132507057823949) (lf 132507057823949)) (node (lf 3244337) (lf 140749299974192) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 9003083094431732973676) (lf 7305658333200028598407)) (node (lf 1107989974220161174) (lf 7527091320773662916632) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272277) (lf 7527172404258653405242) (lf 15101272277) (lf 15101272277)) (node (lf 13724936103172250681444) (lf 140747018272782) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3422724115) (lf 900827138058944536) (lf 3422724115) (lf 3422724115)) (node (lf 106115624206496) (lf 864791188308672542) (lf 106115624206496) (lf 106115624206496)) (node (lf 1990887) (lf 9150593983432754987092) (lf 1990887) (lf 1990887)) (node (lf 16846250171) (lf 140749300826160) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572064459407374) (lf 13423370312) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8560262142083443769540) (lf 1008906383632629814) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257865) (lf 17181597756) (lf 15638257865) (lf 15638257865)) (node (lf 3227913) (lf 1153052357497307172) (lf 3227913) (lf 3227913))) (node (node (lf 1053944578863022218) (lf 1117002671837872200) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 123709085573325) (lf 136352864600136) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856929871) (lf 140751448113160) (lf 62129856929871) (lf 62129856929871)) (node (lf 3244349) (lf 1062947375842525234) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 114361960480828) (lf 1335429)) (node (lf 16174686381) (lf 1080987068958376032) (lf 16174686381) (lf 16174686381)) (node (lf 1990867) (lf 136355548954736) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992432) (lf 936842190377009164) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5033517067) (lf 3482023) (lf 5033517067) (lf 5033517067)) (node (lf 94905178124558541550665754) (lf 8265042148516679974936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728715) (lf 9150666026733141884986) (lf 1728715) (lf 1728715)) (node (lf 8121147507) (lf 90163980304404) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268893331) (lf 105557613084702) (lf 10268893331) (lf 10268893331)) (node (lf 125907840344261) (lf 927847081589604382) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 14160461844) (lf 15906709733) (lf 15906709733)) (node (lf 17249001663) (lf 17181179964) (lf 17249001663) (lf 17249001663))) (node (node (lf 1351813) (lf 878307492667850806) (lf 1351813) (lf 1351813)) (node (lf 42336231399437) (lf 954876382243618894) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 5239505895649074839560) (lf 16846266603) (lf 16846266603)) (node (lf 3375385) (lf 1153051258119880742) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 140753461166140) (lf 2483134469)) (node (lf 1458340) (lf 927825091356770328) (lf 1458340) (lf 1458340)) (node (lf 974931) (lf 8855301946572114755638) (lf 974931) (lf 974931)) (node (lf 141303419347153) (lf 1153029266142167052) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13758472331) (lf 3506553) (lf 13758472331) (lf 13758472331)) (node (lf 1423205656265465914) (lf 9150539907251877609496) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1843297) (lf 9298086860234290741312) (lf 1843297) (lf 1843297)) (node (lf 13872496543863466164280) (lf 140753058463764) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 119307817394313) (lf 1409091) (lf 119307817394313) (lf 119307817394313)) (node (lf 13893181639) (lf 954876376337989662) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 116009617293350) (lf 7449927719) (lf 7449927719)) (node (lf 17249018049) (lf 140753058922600) (lf 17249018049) (lf 17249018049))) (node (node (lf 11208532105) (lf 954865381221548067) (lf 11208532105) (lf 11208532105)) (node (lf 114912724033677) (lf 113261912113206) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792429645) (lf 140748226887688) (lf 68726792429645) (lf 68726792429645)) (node (lf 3309861) (lf 1044949474168602666) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3539291) (lf 1153049061109858372) (lf 4764852231)) (node (lf 93696104730989123407855654) (lf 100065759117336) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108004269683425430) (lf 9298113876334496874550) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16846332147) (lf 1062937482520002574) (lf 16846332147) (lf 16846332147))) (node (node (lf 1006739465) (lf 107213927677976) (lf 1006739465) (lf 1006739465)) (node (lf 35738356260921) (lf 138550008840222) (lf 35738356260921) (lf 35738356260921)) (node (lf 876645) (lf 8855365009061525962828) (lf 876645) (lf 876645)) (node (lf 8389615723) (lf 1062942981286101034) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550627475) (lf 131954482970736) (lf 12550627475) (lf 12550627475)) (node (lf 128106595147973) (lf 13691617356) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642341) (lf 116012436815920) (lf 66528037642341) (lf 66528037642341)) (node (lf 3219847) (lf 140748494700580) (lf 3219847) (lf 3219847))) (node (node (lf 1342104577679573002) (lf 954868685058244672) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 114912858267791) (lf 112163071557696) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057627309) (lf 1062924286098374664) (lf 132507057627309) (lf 132507057627309)) (node (lf 3309875) (lf 936853187909369904) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4899020805) (lf 3228009) (lf 4899020805) (lf 4899020805)) (node (lf 66524816023607) (lf 8855256894083166552088) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101272265) (lf 9298059835337991585850) (lf 15101272265) (lf 15101272265)) (node (lf 136905641320661) (lf 936853185627668494) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 945853788618670227) (lf 1080947480969109528) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1597507) (lf 954863182198259742) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 9150666047623862812768) (lf 1925315) (lf 1925315)) (node (lf 14020088513050675347516) (lf 140749435043890) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 123158188531864) (lf 13826023502) (lf 123158188531864) (lf 123158188531864)) (node (lf 8560262142083443769480) (lf 900822191598796858) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899593) (lf 1062965523287736382) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293453) (lf 936842192121839654) (lf 3293453) (lf 3293453))) (node (node (lf 95119232770189) (lf 954875284275494988) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353743) (lf 123158993305676) (lf 132506252353743) (lf 132506252353743)) (node (lf 1648379043718709326) (lf 1153051256106614792) (lf 1648379043718709326) (lf 1648379043718709326)) (node (lf 3244351) (lf 1153025970157371442) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 114362363183164) (lf 1335431)) (node (lf 1466419) (lf 1135030264486920288) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 7379535399074901999670) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 801717703512834060) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624254603) (lf 3178869) (lf 13624254603) (lf 13624254603)) (node (lf 105015911276699) (lf 7600977376260437671960) (lf 105015911276699) (lf 105015911276699)) (node (lf 1663131) (lf 7822320312737077985344) (lf 1663131) (lf 1663131)) (node (lf 2040055) (lf 114361020842004) (lf 2040055) (lf 2040055))) (node (node (lf 12282159239) (lf 112163272884254) (lf 12282159239) (lf 12282159239)) (node (lf 125908377247941) (lf 1116998268757737502) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 10738098236) (lf 16443613413) (lf 16443613413)) (node (lf 16577847487) (lf 1071961175657136190) (lf 16577847487) (lf 16577847487))) (node (node (lf 1368103) (lf 1008906383028650038) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601153092) (lf 1080980470345105492) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040943819) (lf 1152998479547695112) (lf 16040943819) (lf 16040943819)) (node (lf 3490073) (lf 1153019372550635562) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3539279) (lf 1044949475510779966) (lf 4630814725)) (node (lf 1999012) (lf 1116976278524903448) (lf 1999012) (lf 1999012)) (node (lf 974871) (lf 8855337975369133785142) (lf 974871) (lf 974871)) (node (lf 141303419314353) (lf 140751448145932) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 918828891447050372) (lf 3375485) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564735) (lf 9298167903037351002136) (lf 1564735) (lf 1564735)) (node (lf 193520556818524) (lf 9150593972437638709312) (lf 193520556818524) (lf 193520556818524)) (node (lf 13872496542763149099064) (lf 114360216453156) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 118757524684936) (lf 102266124582947) (lf 118757524684936) (lf 118757524684936)) (node (lf 13893165191) (lf 1080980466318344222) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 116009885728810) (lf 16577798375) (lf 16577798375)) (node (lf 141304224751857) (lf 140753864228980) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 15637733513) (lf 1008913531397734458) (lf 15637733513) (lf 15637733513)) (node (lf 936861435992506508) (lf 136351656640566) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13429788191944845590604) (lf 1153011673687425032) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3227943) (lf 9003074050948594499626) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 140753059315816) (lf 10134560903)) (node (lf 105015642841255) (lf 112160387203096) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901717) (lf 9298239977124063477814) (lf 8120901717) (lf 8120901717)) (node (lf 2007157) (lf 1153011674090078222) (lf 2007157) (lf 2007157))) (node (node (lf 149534520999944) (lf 13087473688) (lf 149534520999944) (lf 149534520999944)) (node (lf 1441187619047702584) (lf 13422362654) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942147) (lf 9150593979034708475980) (lf 942147) (lf 942147)) (node (lf 2072827) (lf 96767761154096) (lf 2072827) (lf 2072827))) (node (node (lf 1310874) (lf 136352529481848) (lf 1310874) (lf 1310874)) (node (lf 119311039013061) (lf 16107536496) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282160193960349040712) (lf 14160461880) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3285391) (lf 1153029267752779812) (lf 3285391) (lf 3285391))) (node (node (lf 10994736881380117200906) (lf 1080969474624847936) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717199) (lf 131954281152576) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127393965) (lf 1153025967338799112) (lf 139104127393965) (lf 139104127393965)) (node (lf 3178809) (lf 1062963873080770608) (lf 3178809) (lf 3178809)))) (node (node (node (lf 110511187370119) (lf 3178861) (lf 110511187370119) (lf 110511187370119)) (node (lf 1405189058732695606) (lf 7527109335172172431384) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 14564270233) (lf 8855355991966666555450) (lf 14564270233) (lf 14564270233)) (node (lf 16443662549) (lf 1044949472289554446) (lf 16443662549) (lf 16443662549))) (node (node (lf 10182981044251920580612) (lf 1116999920173121560) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1614019) (lf 1135007169977434142) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 950352988990685192) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304224768237) (lf 13959954488) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 417827) (lf 15033983072) (lf 417827) (lf 417827)) (node (lf 7181279307) (lf 1008908582655885370) (lf 7181279307) (lf 7181279307)) (node (lf 16712081641) (lf 129756533751916) (lf 16712081641) (lf 16712081641)) (node (lf 3440913) (lf 855775192826740774) (lf 3440913) (lf 3440913))) (node (node (lf 130304007577765) (lf 1117004870861127756) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353737) (lf 116562057658446) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194343) (lf 1152999579327774732) (lf 16175194343) (lf 16175194343)) (node (lf 3440961) (lf 129749620326456) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 140750642249784) (lf 90119)) (node (lf 1062946280693907596) (lf 1080977173353726030) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080987069898670280) (lf 123159530176596) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1080995317913796814) (lf 140748226920460) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13490135177) (lf 3162479) (lf 13490135177) (lf 13490135177)) (node (lf 34638710399019) (lf 9150422813661565763608) (lf 34638710399019) (lf 34638710399019)) (node (lf 761883) (lf 8265096210403906191418) (lf 761883) (lf 761883)) (node (lf 16712114389) (lf 1153049057485979662) (lf 16712114389) (lf 16712114389))) (node (node (lf 1677910035) (lf 100066497314846) (lf 1677910035) (lf 1677910035)) (node (lf 42336097181701) (lf 954865381221548062) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047258149) (lf 116007872462860) (lf 7047258149) (lf 7047258149)) (node (lf 140754468946156) (lf 17181179960) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1351717) (lf 16643981379) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 927851485944463432) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 17181573215) (lf 7449976939) (lf 7449976939)) (node (lf 3178773) (lf 936853187238281254) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3342667) (lf 130855843250236) (lf 1597587)) (node (lf 12550856883) (lf 94568200781848) (lf 12550856883) (lf 12550856883)) (node (lf 118761551708356) (lf 8855274924974350483510) (lf 118761551708356) (lf 118761551708356)) (node (lf 132507192074417) (lf 1062926485121630220) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13624500363) (lf 3342709) (lf 13624500363) (lf 13624500363)) (node (lf 855786745484361882) (lf 9298077831044803428376) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389402717) (lf 8265060184905422045248) (lf 8389402717) (lf 8389402717)) (node (lf 2023655) (lf 129749620326420) (lf 2023655) (lf 2023655))) (node (node (lf 31337759285257) (lf 131954482479134) (lf 31337759285257) (lf 31337759285257)) (node (lf 8412670170696942895236) (lf 1135017065582231582) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 950352990869733412) (lf 15369543845) (lf 15369543845)) (node (lf 137455464202430) (lf 127557308776552) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 10847144912192639614982) (lf 878307492936286266) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912724082885) (lf 1135030262943416416) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 1152999579059339272) (lf 1941613) (lf 1941613)) (node (lf 3473695) (lf 1071950177185005610) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221601413) (lf 3490133) (lf 1153051259730493502) (lf 13221601413)) (node (lf 34638441930791) (lf 900814493675225112) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777815) (lf 9298077847537477845046) (lf 1777815) (lf 1777815)) (node (lf 9445818464107209818288) (lf 765699907113009166) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5301723143) (lf 3506557) (lf 5301723143) (lf 5301723143)) (node (lf 1432179870104240182) (lf 109962706092062) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 141302345375905) (lf 9298086864632337252424) (lf 141302345375905) (lf 141302345375905)) (node (lf 1153058410315284712) (lf 1062940782262845478) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2080595979) (lf 123156845821987) (lf 2080595979) (lf 2080595979)) (node (lf 57729259970569) (lf 1135030259721961502) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 1062965521945559082) (lf 16577781927) (lf 16577781927)) (node (lf 141303956250817) (lf 936845490522554404) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 96768164659336) (lf 1135009371618508858) (lf 96768164659336) (lf 96768164659336)) (node (lf 12322920488879339946054) (lf 113262180548666) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104127639725) (lf 936845488643506184) (lf 139104127639725) (lf 139104127639725)) (node (lf 3326251) (lf 1153019372953288752) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 140753864622196) (lf 13355835527)) (node (lf 105015642742935) (lf 136349643374616) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901705) (lf 8855301948771138011194) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867093) (lf 1153018271159943182) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1204243) (lf 837753098071392280) (lf 1204243) (lf 1204243)) (node (lf 141300197744817) (lf 16643981342) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876163) (lf 9150593980134220103758) (lf 1876163) (lf 1876163)) (node (lf 2056427) (lf 1062946279820984368) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777399830) (lf 12886237248) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107668971721) (lf 918834391085056054) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175145191) (lf 130856044576828) (lf 16175145191) (lf 16175145191)) (node (lf 3547567) (lf 140751448342564) (lf 3547567) (lf 3547567))) (node (node (lf 1053944578930204834) (lf 1008916278633300040) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1071971074416623758) (lf 116561655005256) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9298226494919463764140) (lf 1062963870396416008) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3359035) (lf 1153051258790969392) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 140753058463800) (lf 1106053)) (node (lf 7583834161) (lf 1117009268907638868) (lf 7583834161) (lf 7583834161)) (node (lf 679955) (lf 131956428636256) (lf 679955) (lf 679955)) (node (lf 62129856913457) (lf 747674507984289804) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2885787659) (lf 3408241) (lf 2885787659) (lf 2885787659)) (node (lf 33539064422427) (lf 7527172385566955733016) (lf 33539064422427) (lf 33539064422427)) (node (lf 614427) (lf 8855446063959214129210) (lf 614427) (lf 614427)) (node (lf 16443547861) (lf 96767761055764) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080563207) (lf 102259078152222) (lf 2080563207) (lf 2080563207)) (node (lf 97926681115941660810297348) (lf 1135009369000722462) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 116012436537358) (lf 7852564549) (lf 7852564549)) (node (lf 17249034479) (lf 127554087092284) (lf 17249034479) (lf 17249034479))) (node (node (lf 1315106069256880132) (lf 837769597188259894) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8634004080183119200394) (lf 927853684967718988) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 140753327775852) (lf 7449960491) (lf 7449960491)) (node (lf 3293461) (lf 1071971071664439334) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 140753058463804) (lf 2483101701)) (node (lf 16308986035) (lf 864774695634059288) (lf 16308986035) (lf 16308986035)) (node (lf 974937) (lf 7527136373262611120182) (lf 974937) (lf 974937)) (node (lf 141303419347177) (lf 936853185493450764) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5167489029) (lf 3424633) (lf 5167489029) (lf 5167489029)) (node (lf 1126002723126591642) (lf 9298086838244058185752) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 794719) (lf 7822347334334842257472) (lf 794719) (lf 794719)) (node (lf 66528440295481) (lf 114362363183124) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10330573028832560988168) (lf 138551552344094) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 6912860231) (lf 1080976068271767582) (lf 6912860231) (lf 6912860231)) (node (lf 7047274567) (lf 116012436717604) (lf 7047274567) (lf 7047274567)) (node (lf 17249050817) (lf 17181573280) (lf 17249050817) (lf 17249050817))) (node (node (lf 127005875298439) (lf 918836589504331834) (lf 127005875298439) (lf 127005875298439)) (node (lf 112713566560397) (lf 105565330604086) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930661) (lf 855771899257929736) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195173) (lf 1153025969620500522) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1071971073677705284) (lf 1006706695)) (node (lf 30239992635415) (lf 1080958478770372632) (lf 30239992635415) (lf 30239992635415)) (node (lf 2023623) (lf 9298086854736732602422) (lf 2023623) (lf 2023623)) (node (lf 7852679219) (lf 855771899660582926) (lf 7852679219) (lf 7852679219))) (node (node (lf 113259295359110) (lf 107212584501272) (lf 113259295359110) (lf 113259295359110)) (node (lf 12819325111) (lf 123156845821982) (lf 12819325111) (lf 12819325111)) (node (lf 140752589553824) (lf 9298167929425630068808) (lf 140752589553824) (lf 140752589553824)) (node (lf 1153058410180968664) (lf 93469226270762) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1269907) (lf 131952938975267) (lf 1269907) (lf 1269907)) (node (lf 12101532535098123534344) (lf 12483657786) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66528037642343) (lf 950363986791481392) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162371) (lf 114360215633956) (lf 3162371) (lf 3162371))) (node (node (lf 127555161342088) (lf 927847081589604387) (lf 127555161342088) (lf 127555161342088)) (node (lf 131405666967755) (lf 136351925076026) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057823917) (lf 140746615619592) (lf 132507057823917) (lf 132507057823917)) (node (lf 3162419) (lf 114361020940336) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122313) (lf 3342691) (lf 1153052362329145452) (lf 1122313)) (node (lf 1107986125593821334) (lf 7600878297068635340824) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564368585) (lf 7822320309438543102010) (lf 14564368585) (lf 14564368585)) (node (lf 13724936101522781798484) (lf 114358739238926) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3422740499) (lf 918841536568459288) (lf 3422740499) (lf 3422740499)) (node (lf 140750441922736) (lf 900819985864507422) (lf 140750441922736) (lf 140750441922736)) (node (lf 1892547) (lf 9298167936022699835476) (lf 1892547) (lf 1892547)) (node (lf 2072701) (lf 97867272781874) (lf 2072701) (lf 2072701))) (node (node (lf 12953329817) (lf 13691543628) (lf 12953329817) (lf 12953329817)) (node (lf 7969930299079227113608) (lf 1080963977670688822) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803301) (lf 17180647484) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293449) (lf 1153055656032239652) (lf 3293449) (lf 3293449))) (node (node (lf 97318390292645) (lf 1135017068199903304) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595533) (lf 138551887888456) (lf 132505178595533) (lf 132505178595533)) (node (lf 13503521126143666995278) (lf 9003056017858387312648) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3277117) (lf 114361155158066) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 1044939574134423612) (lf 1597573)) (node (lf 132504104607917) (lf 1117015863829921888) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728659) (lf 138554572243056) (lf 1728659) (lf 1728659)) (node (lf 1657386792662171696) (lf 936845488911941644) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 9597722763) (lf 3506545) (lf 9597722763) (lf 9597722763)) (node (lf 94905178124558541550600218) (lf 8855337958876459368472) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056403) (lf 9298239979323086733370) (lf 2056403) (lf 2056403)) (node (lf 8121147495) (lf 114360215437332) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893319) (lf 107215269134366) (lf 10268893319) (lf 10268893319)) (node (lf 112713432342661) (lf 954868679756480542) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 129756532932628) (lf 16443580645) (lf 16443580645)) (node (lf 17248936127) (lf 114361961283646) (lf 17248936127) (lf 17248936127))) (node (node (lf 1876133) (lf 918841538581725238) (lf 1876133) (lf 1876133)) (node (lf 59929625468997) (lf 1008919577772163150) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726091) (lf 720652915320127496) (lf 15906726091) (lf 15906726091)) (node (lf 3408153) (lf 936845490925207594) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3408207) (lf 140753863868476) (lf 4630618117)) (node (lf 16376021156) (lf 954846689523646488) (lf 16376021156) (lf 16376021156)) (node (lf 679959) (lf 9150449851752004452406) (lf 679959) (lf 679959)) (node (lf 141303419347121) (lf 1044949472155336716) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11610988677) (lf 3539321) (lf 11610988677) (lf 11610988677)) (node (lf 1423205656265465914) (lf 9298113859841822457880) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1585320401457348696) (lf 8855392024062220468288) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 13872496543863466033208) (lf 140753326931988) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 87971199107208) (lf 1597612) (lf 87971199107208) (lf 87971199107208)) (node (lf 15503794375) (lf 1117005965339246622) (lf 15503794375) (lf 15503794375)) (node (lf 7986798631) (lf 950356289807319082) (lf 7986798631) (lf 7986798631)) (node (lf 17248952545) (lf 1071986464424575084) (lf 17248952545) (lf 17248952545))) (node (node (lf 15637733541) (lf 954865386523361338) (lf 15637733541) (lf 15637733541)) (node (lf 130306155323533) (lf 116560447045686) (lf 130306155323533) (lf 130306155323533)) (node (lf 110016824881924623630630988) (lf 738665109706276872) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3326245) (lf 1062963872678117418) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617434119) (lf 3318163) (lf 1153051260133146692) (lf 2617434119)) (node (lf 93696104730989123407855638) (lf 102264782405656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 8855446061760190873654) (lf 1777753) (lf 1777753)) (node (lf 16443662515) (lf 1071944681774759950) (lf 16443662515) (lf 16443662515))) (node (node (lf 3288457229) (lf 10200834072) (lf 3288457229) (lf 3288457229)) (node (lf 35738356260913) (lf 12214255646) (lf 35738356260913) (lf 35738356260913)) (node (lf 876647) (lf 9298086866831360507980) (lf 876647) (lf 876647)) (node (lf 8389615675) (lf 140748898172970) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 136350985551907) (lf 12550627467) (lf 12550627467)) (node (lf 110514274869385) (lf 13825835086) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454227529) (lf 1062965522348212272) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227907) (lf 936853187104063524) (lf 3227907) (lf 3227907))) (node (node (lf 1342130966965346338) (lf 954870336271843392) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 131405666967695) (lf 113262583201856) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590605) (lf 1071931485487333384) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359031) (lf 936856486444302384) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4899151881) (lf 3260777) (lf 4899151881) (lf 4899151881)) (node (lf 66524279136281) (lf 9150404799263056248856) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711950553) (lf 7600977394952135344186) (lf 16711950553) (lf 16711950553)) (node (lf 16712114419) (lf 1153025967741452302) (lf 16712114419) (lf 16712114419))) (node (node (lf 46730922074131) (lf 1080953530968047640) (lf 46730922074131) (lf 46730922074131)) (node (lf 565315) (lf 1008906378532012062) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 9298240000213807661152) (lf 1925283) (lf 1925283)) (node (lf 14020088513050675216444) (lf 10737909816) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 303139) (lf 14228414548) (lf 303139) (lf 303139)) (node (lf 8560262142083443753096) (lf 918836590108311610) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16712016101) (lf 116012436979780) (lf 16712016101) (lf 16712016101)) (node (lf 3326221) (lf 936845490656772134) (lf 3326221) (lf 3326221))) (node (node (lf 130303739125925) (lf 1008918477656555596) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085556937) (lf 131955086458956) (lf 123709085556937) (lf 123709085556937)) (node (lf 1648379043718676558) (lf 1153055654153191432) (lf 1648379043718676558) (lf 1648379043718676558)) (node (lf 3350935) (lf 140751448457266) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3490121) (lf 1062957271447273532) (lf 1597575)) (node (lf 11289668611578869858322) (lf 1117024659922944112) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102762089264516544363790356) (lf 7527109351664846848054) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363565) (lf 76969840934924) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10403045515) (lf 3195253) (lf 10403045515) (lf 10403045515)) (node (lf 138001528610995) (lf 7822338305145354944536) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056347) (lf 8855337980866691924032) (lf 2056347) (lf 2056347)) (node (lf 16712130791) (lf 140749299908628) (lf 16712130791) (lf 16712130791))) (node (node (lf 819738705199775878) (lf 116561319460894) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 117111747289221) (lf 1135012667535654942) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 116011631378500) (lf 15906676933) (lf 15906676933)) (node (lf 140754267586798) (lf 140750240350270) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 1324087979878400006) (lf 1008913531129298998) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 12249052438445024641036) (lf 1117009267364134996) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040943787) (lf 720654014831771656) (lf 16040943787) (lf 16040943787)) (node (lf 3522841) (lf 1062942977796014122) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9463472261) (lf 3375445) (lf 1062963874020294718) (lf 9463472261)) (node (lf 1499191) (lf 1134990677302820888) (lf 1499191) (lf 1499191)) (node (lf 103367511432038938879508502) (lf 9150485880549023481910) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132506789224625) (lf 1153049057351761932) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 35738356244535) (lf 9298275989428408090648) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556818520) (lf 9298167925027583557696) (lf 193520556818520) (lf 193520556818520)) (node (lf 141303956283625) (lf 1062939682751217700) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 972865490711134344) (lf 102266125443130) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8486430125394151096454) (lf 1117009263874179102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 950363986388828202) (lf 15638257863) (lf 15638257863)) (node (lf 141304224751841) (lf 747687702123823140) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 11879620745) (lf 1080966176089964602) (lf 11879620745) (lf 11879620745)) (node (lf 1062963875027697804) (lf 138550679928886) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13429788193594314358860) (lf 747672308961034248) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3326247) (lf 1153051258388316202) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 1071986467645800556) (lf 11208302727)) (node (lf 105015642841239) (lf 113259898847256) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385241) (lf 9298276005921082507318) (lf 5973385241) (lf 5973385241)) (node (lf 68727597867123) (lf 936839991487938574) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1225005487863463944) (lf 819744752580083736) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 1441187619047702576) (lf 13690830878) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 106994141370981130044981282) (lf 9298167931624653324364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980599027) (lf 855780696961564720) (lf 16980599027) (lf 16980599027))) (node (node (lf 10738679948) (lf 12215148598) (lf 10738679948) (lf 10738679948)) (node (lf 128107132035269) (lf 16644407416) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196222757368004680) (lf 14161674296) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3293443) (lf 1044949473765949476) (lf 3293443) (lf 3293443))) (node (node (lf 102815948431499) (lf 1080971125838446656) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532684431) (lf 136352327729216) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298240007368016167116) (lf 936856483759947784) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3211577) (lf 1071971072335527984) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13490004103) (lf 3195245) (lf 13490004103) (lf 13490004103)) (node (lf 1405189058262908952) (lf 7600896311467144855576) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 16711884953) (lf 9150503897146556252218) (lf 16711884953) (lf 16711884953)) (node (lf 139104933028053) (lf 1062963870799069198) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1243039678253408274) (lf 1135014318682636312) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 1630403) (lf 864793387331960862) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 116007604027400) (lf 1876069) (lf 1876069)) (node (lf 139105067245805) (lf 127554087092280) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1351843) (lf 16107462768) (lf 1351843) (lf 1351843)) (node (lf 5167996939) (lf 1080966176693944378) (lf 5167996939) (lf 5167996939)) (node (lf 16175145161) (lf 134154580263028) (lf 16175145161) (lf 16175145161)) (node (lf 3457297) (lf 114360349851686) (lf 3457297) (lf 3457297))) (node (node (lf 130304007577741) (lf 1135019267223158860) (lf 130304007577741) (lf 130304007577741)) (node (lf 8855446076609906966728) (lf 123159127523406) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192058063) (lf 792710503452540940) (lf 132507192058063) (lf 132507192058063)) (node (lf 3473729) (lf 130849266171960) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p41364 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x454e0aa82aaa2a305e41218220a29f22a43f6514d9bce1bc415c514b82fe07a28a4c52b0c1e156a873c6ef0bc237b4304861f0c5e37a46f286b121cd451e2d084a0a28b106420d8ddf22870bf41dc8328a2830bdc287841b062144fe1d684a08f9f22e43e7513d85ae0a1c159479f825e1d9e3b3879ea277126c1df48a58cde04043b088a4a2731f4c45487c4a26b0e4489c40339b36023c2908dd31bd60ddc6e3803309ba08e415d80b105060a1c37780d70722376c6f68db11b4a44d431785dea26b366c6d4803302fe340427a91352273106420d91378652377a89ac4f509e60ba4080810301ce0484118817504be098426290ef2267019c22a489f9bda163c44f513185fa0ca2897c6e50cb544b6406912b9112228a894c8bb0f95449e16d82b2910b1d94442512591721ee2891c61f1bd91ef63ac87bca243447c2c687c710df137c3b2886ea23f16340eb511d8e2e37b288dc5df223316542cb84a0a22f08443dc88b90f9106be27e8029035e13f401486ab222b04741385113a226075c6cd858d0402379a889c08f03a944463dd88a191761f0a1bbc1b306ed21de1438dd28fbb1f3c3a8878f8fd20aca3a9c59903d116de076821e8a13054c15544dd811e0acc0ea91090fd10dde2db8deb1ba60ddc6e28dc102f236a46e681c1046637946e5853101da090c144878e86ef16dc6f58dc102f236a42848dcd02fe07041198de51b9603b412187dd0116028404d8da51b36014c01983770f761d543a987d1001a137411147dd9b52372c076853102f20794141878f843e1f443aa87bb034118de3e788b90fb916de6e085b70c6e07046f2475da2121dc231bc5091b9a091c6ed8dd30eba1bc46f38ded05ce18da3aecdcd0d62140c6d485310f1e157c1a088770ce222843ac87ed0eba156a887c2fd0092149c192475d8a1237341238ddb221e1d746f3510f8c16442e6f6889f8e2e37a243bc4190836377c3f5c2fd0092149c193478f8a12373435885031b5221cc3aa87eb10fe227c338866d0832106c26d8ddf05fa0124293832907221d742de8de68ebb374c15d82d31bda18de31b821a8b6f37046d485091b9a07046f285030d6214c43c784190836377c17e80490a4e0ca419383910682157c6e9887310ee1d543ae887f0fc237b488586090c6e18ac6f38de90de2161c2db478f9b8207046f285311b9a1ac4281865d1b5234043c78ddf05fa012429391110ab6157c3048341064e10a4238846d221e09f43ef8755113e19c43778ded1b620bac3a6510f8c1237046f285311b9a1ac4281817905a637b43a686ef0ce2443c44e511182f221c443987510eaa1ee43c48377000244423c7c1c11bca14c46e686b10a0605e46d4803b0f1e18242ad887110e61d443aa87b90f120ddc888c00902011e3e6d4803b0382379429885091b9a1ac40bc878f221f1d44886c7b90341442e6e6827d05a6086a3c7c2f70a06201c438889d0622156c33883910b661bbc2f28de68ec31d843c7510991721f02883c7bb11761f42882c009044544062238270a1df42c40b04509a1de377c29381fd1bce374c0fd8d9b03de37140cc858d1b5244046e582331bd614246f586f11b5200cc047858d1a0244142de80b111061dd642b8774a20b0bf41c883250652440e2378428a20300cc17e808f02f60a2407681db0f821d443b88787016204041c88419065143be0fd8d9b03de371404781fd1bce16340bd8dd30a160e6c01b91011b960a240ed90ef0f81440601b82f7046636a46f5841b01620c4487fc773101722a440550ef8ea243ba87ec08f016143ee10d90f985ca36c287bc88121eb22a43d850f380ca032a878c50d0072063a877c771016143b63ac886b09bd43ae6d28de9014243a62cf81e8a1cf14ac2ad45e988da132a2f2c5e509c617a2872c17b00a6068a871c77901a7232c3d040d181a200640694b499692032467450e1a01a40ac16a9042a0e741cc83550df8ab2416286ec0510a62068a839d0710c1641ca86dc5830382145410450d982a2435e05384a0a1ab195c28b8690a1a705cc17950d18882027c05184a0a19f02842cc81eca19b1aec865c2e1115e22c43fe50c9898a130c38f849b07c1431e44a881ca18b007c0078523064d430e1078a64a18310442368454a17f11dc3a284cca17b0fb41c283e286c70d8c1aa8454a177167c30350b9853608c427981eca16f13cc0f350b58dda1bac27e43778a6206921b8c37708860dc22cdc59d0b361282859c47d027942c60a78151005104fe23e813ea15f216c2b1c8c1108115862b184d30ac142b6460885aa1570dec1cf50a9871a0fa2853c17f03020732386c4550e1a1282852c4550e321282851c47507e24274850c7170991427e19a838507d60f8a84ec3f1066a0f9a84dc33507e20f8a84cc6e90e45425e1fb84c8a12b1b8c38450938b3e07b2154c7a111961e520a0c1e503d2054c2d085a3094104de0a08447026d0a9e154849f054d4246295858f0be5423e0c985790391423628b85828b8b17142ebc5d709f9422e2e385d909f942260438372a10f11ac13b86b6a0ff0b0c83f508588a61114043813ca10712bc22c84a30975420625284bca0ff04440b3507d894a0e7a83dcde91bce18346e35079895e119425f5077894a12de257809d88ca12da04cc099013a12826ddc03d006236ea83ac1770319) (q (ReplayFast.packedGroup 6 0x131425080a307b645c6065916f80c61152864c443088a43223f7c8890fdd45b614e82d0a2d31b74382515d812207628a5c535229544de1239122a26b16140198db902ee076c1438ddb221b097487348a38f1a22243d9442388f616043654329830a00cc6dc817703e607c46e98de71b36143401a818f0f621ecc454888911021e348b48da90652099411880210026009c073823d03da424c08084e30b0a37a420c84230b7a16ec377860b0d2237b435f8de488470e441cd9136865300cc6dc81770a1a00d40c787b31112228c3d888a90ee6061427284f309f2193432b81ed1bd6004404586f10cde44d40584265847e07c46cd80331b7205dc0f98de70a1a00d40c787b111521dcc3d688b90f7206141328011004a022c0f180b1047a0e441cd8ddf0a460ca419284fd084614a419b83750a8245ac6e04265847e07c46cd80331b7205dc0f98de70a1a00d40c787ad11721ee40c281ed212616846f4915d221a37041328726a21b14d4886515d847e00cc6dc817704ba45746e040a5814a128285cc18504ba08c485c84ed003206c28b5c177034145a60198db902ee143401a8dcd031e1ec445487ed05060a6c6ed82d50565459e05081e8a29b07cc8a651658f721f0489141a789ae069a8b1d1090f59458600780ca901f215c407515fa24a1eb28acc7b111521fb415c515587621282886c0331b7205dc8865151875e12828a2c1f12253026c0f25123850e075c0ea84d7000e069a43ac60b10e9444e19c8028a20b0bdc20d830ea1d705dc04881d50f8a22a43d8818e8fe302443f850e7830a13ac27981b1003608c285bc7af225208425c2c185003200840d884ed0461229e0198db9007236a244fc5350b1e452a43ac5870b7121ae3d888a90fda0aca3f8c17703a91f4630485de8f9b11bc22a476580661b3c6dc47558f5a00cc6dc8751806a1b3e0bb818886ef00d40f5c1770a0e063a019c1911ba607ac6e286cf0b1a379c290858f1bd2161426d84d5006606dc6f28dcd06ee371c16d87511bb60a1c89185e11bda1bbc38082b51bd61fc4358866d0eca229a3a8c1eb1b8a227c367c033036e37943aa852b1bd2374c3a890ea8d8f1b1c22286ce8eab374c01981b71bca37341bb8dc705b61d541198deb0a061ac43a88ddb223a37a430782110ab61f343e4c8a910e91d460f58dc510ee1d423aac1eb1b8a372c1448751832e0ddc6e380331b9a0b6c0db8de503d637140bd81d70f821d443e487e904220ad4304860f0c221bbc6f48de70b26178230ec15702aa00a226ec065036100ce0f58dc11b8a05ec6e684dd0066372c12181a10f761d543e187d11ba60a248a884db03ad00ce26e8dcd03d637046e2817b0066376c12381a10f761d543e1861d10ee444a30ec1eb1b8a05ec6e0837709ba37340198ddb048e06843dd87550f861ee43a888710fd2371c16c81cf0a3608cc43b8dd31bd6075c88f82b509aa16148738de680670ddc6e68dc7216e13740f58dc11b8a374c1198deb0066379c2c686f122b2452a019c377039e146c01985930c3a06442f0871b0e2e1c12019c19109ba0ddc0e7851b1b9a21ac0f58dc11b8a05ec6e38d011bd2163c882914b0ea21dc43c387c90fd208448aa907b032a08cc6d48deb0066451405e8b85077210aa8a5c17b0f721f040d1800703b144161bb90b71b8d1d6616d821089bb06440ca8dd3220a0ddc26b8dcd03d637140bd8dc705b613740eb88771bb62d441668b4c89bb0ddc6e69105039e146c6e085351bd2136426b84d303d637140bd87c30eaa1eec0cf80070eb2372c1198da91bd6452c26e51598ea21fa415d51059b9a370429a8de9048e43aa26ec3771b8e0b6c0f58dc502f613740eb8d9b0f821d443f48871113a0ad48ac8593228a439c337475983d637046e2817b09ae13640ec87c30f8a1d543ac8dcd0f761f4c1219105033d456e46588aa926b1f143de90e490d70644045802503d60ddc6e08dc502f6371c0bf819710d60a0c0ea87c10f8a1d443ac87e90fa624d426c85290a6a37a46e691511b9608cc1178dd31bd613f416d8593056a45663788de6926b022c0f58dc502f621ac14181d50f861d543dd81571b8243946d2809702c121ae0f58377126a022c0108dc11b8a05ec6e3817f1b9a45646f4858f0a6a07643e087c30f8a1d443aa87590f0e1fa43dd886b0342068c11f8243000200246e58233046236a46e98deb0c9a0b6c26f82bb0cd604028aad1551b611d3e3a7800ca2b307ac6e28b4f229721dc875d11d1bb507ae6e683771b8e07ac85bc2db1ba507ae1bb8dc722b207ac6e081b703220ddc0bf915f03d216642cf864516b907ae0f58ddb032237340bf90eb0486372c14d81e503d6376c6e690eb0486372c14d823f032205fc01090b7046143ae1bb8dc722b207ac6ed819102fe07945a882c9169907ae0c88dcd02fe07ac3a887b9229637040bc82470342067c29a805321d5452e8a5915b03222d748afc1b71bca06441bb8dc702fe18443a98de6a2970ddc6e3915903d61d443dc914b1b9a0ddc2cc859f1bd219140db8dc102f2091c8aec535034107ae1bb8dc70f9207ac304821083d707ac8adc3771b8e456604d80a122b107ae3f487c906ee371c0f5914b0b3e41ec108514b8322452a8accda522af035c6cd41eb832e06440bf859903d617843778283056a374a8aac2e91bd9) (ReplayFast.packedGroup 6 0x15928d2c727234717ac30c51a1886212ea8cfc6770d0a13f28cec7a11196216483c519b844e0a9a8ccc6d705621bda8cbc2270555465638f91938bf217f427e519188fe04ea8c7c8cb10b1463623f911ca31705c40ae514f88be102c8a75189a1060b748c3c861230b218c400518388f615ec366517388ee45ca8c0c5d10e0d45ce0b99172a2ff232c3fc82dca2fb11dc39984cca2f70cd41ba5179a15a1bda8bbc8c1117d45d625982c10292059a8b9c74909992106420916b91822062421c8b11085459620584590842455e8579082a29f1084096884111821e5a8a5c6e90d3a1cd41658720a17311dc85c51358a761c7a894c6f7097642b685688be8acb1a742b284fd0dce17e438f511d823204ea885c0c901c543ee43187a8a1731cfc266507b80de038a6f5c86110c622d26d4c2dd114f1e8446587f890ef0464354826c831b00f40c647c188de109a3dcc313084d1ec613c846b025d1e7604d90e88a8f15242a384548eab1ba426ec6a90e410a7645a81dd90c61e720d3c5150bc5063e0488053034e07720c4c0330312071c0c788a70f5a22e43e08189030a00cc6dc817709ba376c12e90e7170a0a740f68da51b8a1d94885429d853a074226ecdd309ba37140c48755047e229c3d688b90f8206140198db902ee0a1c0ea81d101220a746d247558312371c26e8dc51b9a0b6445387ad11721fcc43b82c689bb37340c48dc705b21d546d284dd0136455a26ec18f0312371c0c2909303da166426e4755831e06246e381850142433c84984dda0f642dc453418f9b9a06246e38283031e376c16c8dd310d6229a1d8c2470a6a45aa14ec54109b9063e14180331b7205dc14d8dc5114e1eb445c87c1223a37a42c781d6831300cc6dc829d1b3600d43aa818f02ee0ec4141829b1b8a062404787ad11721f040ed858d0b1e379c6f58de88763229c3d688b90f721ec46e283b11bd91ec63aa818f030a00cc6dc817703ca079c01080a109e608c485c8da5047e3704029819e87631d5417388a70f5a22e41d8862b1bd2163c8a58dc104ba0b421d8c75505ce36a214ec185031e0a748948dc51ba61ec46f388a70f5a22e43aa8185076243ec6f4858f2296370412e806522ed43ee3aa818f1bd7188c87d4d018a7607321d8c7b11bce0a7445387ad11721f043aa818f030a00cc6dc81771b4a02443e18dc104ba44d43b28de90a8a188c0d88607003601ac11883e309ca0ec42f147b1914e1eb445c87c1006636e40bb858d0f62022c0ec47b1831e1ec48a7858d114e1eb445c87c1006636e40bb915c8f6316340198db90a1a229c3d888a911021d540c78d00853b1d540c780331b7205dc141829b1b8a229c3d687b1117222a43e08881053a379c286858d03b6022c0488da51bd634061c885bb0c1243ea14ec755053637140198db90506229c3d688b90f820a7414f818f02ee34048aa81d5011602448a7cda51bd7458405e4de5a29e1ec23aacddb031e37346e982d50eaa2d426d4c18f0435227e2cc81e68eab36c41758dec865311fc132c69d0d95063e19480331b7205dc6e987551b8a07cc0f88de71b36143401a818f0f6222a444087ed113e37a42c382651bd61bc443a85bd1bca0e441cd8ded1bbe36a414182bb1b9a340416982d51bb61c548b2825f05a1459628c82fd06c60c848a6c473027936a60198db90eaa37140f98de70a1a05dc6e981f11b3600d40c787b1115209946f587ed2299099632b80331b7205dc6e68dd30eaa37140f98de70a1a07c46cd8035031e1ecc444878d065204840c28da922ca0b546ed829b04c936a632b80331b7205dc3aa8dc503e6379c28681f11b3600d40c787b311121e341948121030a0a0c132cda904ca03ec0738230a2cb1d546e280331b7205dc6e981f31bce14340f88d9b006a21ac0c7489f8eaa37142cf8dcd006636e40bb8dd303e6379c28681f11b3600d40c787b111521fb46f687171bb60b5444f8deb0de20aea44fcdd30eaa37140f98de703e2366c0198db902ee143401a818f0f6222a43f6889f21f30a0c159489f8cae1d546e2818503da008413282308eab1d546e088a70f5a22e444f8de91bda37343aa8dc10e2e43e23aac0331b7205dc45387ad11721f043aa854522e637a46d287658b1e45723aac3290242374c45387af11761f7c3b287ad11721f041098185036201946d287551bb602440198db902ee075414182d08eab024415e87548ecb373411f825d04f60b546ed4329830a0ca46e287651b824594032821322ea45de8b981b0a2eb1d946e083291b8a373412e8ddb1ba60b541438227178145ce03288a70f5a22e43e084ed035615146f4858f22e600840655173830a00cc6dc817704620a0c0ed916d8116032a8b2cda50652371404887651b8200cc6dc81771ba61d5412e88a70f5a22e43e081d50506084c16848a7806636e40bb88a68eab00cc6dc81771bb60a1c0ea87c50f8222a445c87b10eaa062c6cd850d03fe379a3b2c3291b8a37340198db921f21d946d287c380a605dc3e181a309a6135c0c5916322b91f0e0bb87b90f7622e445d87ad0f86062c26a915ca1f300cc6dc81771bb6091c6e9916511721eb4453c8a703111d9687c83291b8a442c0198db902ee163c29a914b034222e43dd87ad11761f0c0ec80030ec943e687c8d01047e37b46d8916d05a203440ba829f0e2a))) (q (ReplayFast.packedGroup 6 0x21ee0bc912290eb05ec89b4141830605022b2c7310ac921b6251916490d30fcc918418d8a260632433c50110e9218e0c1889e90af05e48ae45b782fa16da42ac17b223d20160bb90f082d312cc0b4419f82f2067a25fc4af097d088e0be8222844305f4110422582fa089210fc17d043d068e0bc81a2834305e40d041d982f607620eac17b03a9076e0bd81da83af05ec0eb430d85ee0c32187c2f7061d0c4617b8310831705dc0c543c989620f22210c40b08411076205841c897b12bc25e416d896605b20b2c4b302c905ae259816a879b12c41e643c789620f1a1e5c4b1079503c640280f09047218c411478190c61e0240fc863103d1d5e45487568f1722a43c5476d91521db2413c8bb104d202645d88088f1322ec3c447af91761eba429c8bb10fd20be44a882e8eff22543bf443f916210fa415c8b1115d204e4608812902b23044154651919619423fbc8cb10291f9e46587e68f0b1fdc3c248518fee222a427c7f710f520463fb88108707215c1c1433390ae0cca3b7c8570edd044e44481128fc322243f0478d91121e3226fc8b909bd1d3e45c874e909b22e444347f391721fca328c89b0ca1137e43384de909721b426f482790d2137a249c8550925209642884929047214c2494815909a124a409c84f092510fe425843e870720941c1479390460e0a3c2c82707050cce40a83328ec7204c19941138f26044a078c78501e100363b1800c8eb71d6c00647578eae0032947c531034b05e40d244b9895e12e2946c11102cf12cc0b3442588de1092843c699210d41fe259907ea40f05c490347c188221f028a0c03b22811d960bd8764a2cf060c8b3479d83061e72867c183219d4a2e2a290baa127060c849432185fa0c82193c2fd064d196e20a865a81eb105c07a41b1830206c20f2c18303c910ae208842a884f1044213438f86020e3a191c2fd06450c9617e8324867f0bfc19f41ed830607b20f3c18303cd07a60c181e89b7300cc6dc4dcb8312372a118c185046148f623a923ca4431b749105211859a4842897c6a3225d425e23a9096a5131cdc8f4528780860ef2942c01101994a0e39886cca50302ac072442988e21044214527f866e115293ec305069549ee2d99062a4f3059424783c888531a1c214409d895e0274097527788ca49d48414799870a0efa04ec7991162217404e52758f3e21922bdc57b0d8949ce34092718dba1ca438251358d4e44d2937c67b232549b62e091f2a4d7172c345870aa4d30cd422a523d87ee132a268c3fd09a1206e91e881aa4cf231c418c8631061499642388c6a2d70cb4855834b22d620aa931c1190279498636486cd0cee159240ec895087220741a744bb895e12ea92fc12f053a1aea92ec4b30212059a449c7fd0ffe22c444a88af11261aec30c925b8d2617ac38f515ba38a04ba3d0c4310f4120d68ad8834a4b31b8436f84fca4af127c38452559162206a929c74109991f4e45487d2a4a31a8434086c8a49f105c22a51ad8b4e46b2926c6a905a1492e34c86ba8d73153435c524988e648d2923c0ab074549169168816883f102c20f5205896648123d0c4b305c21fe43fe88cb11621e844578167087a1aea921c59323e549061829054a47f22bc91ec8b1112141ee238907aa4771ca491cc69d0d9148de39487548ebf003442b875e90ef0b3c43b51bb896646ea91ac68d236943a60c190e8a46704240965231866a46da917d0c70f35211e43188468f0720143c1522d919620d23a9c6e30d021c12098c1830ea504a60988431025148ae3a091e8a45347143fe507b882241ea212c41108491ee620887b8a44f0cb41a7522590ca200c1715223912a224a43bc22710ed4886394921f8d3a1c8283dc67f085136a683d813c917f12cc6d4426b84d622fa453c2c102120b744539174a43b45dc3fd521ba3f21ada90cc3850941465e3748153232d485e1bc84a0a3db10448f652158a4a08d2135c8c1115909a6134845304d5484e39c82f0a39f15648e786b2a4231aa4906520f823211cc09d520d8e5e4782905c40b0cce1082904c2b105b91d561678754a40f11e488e520582ce480e45382e0a4030f5c06851ff844e08e28fec60b0de547ee858815aa3f3158c4565129895e118c2539128a207104488151f788160c1420e47d791961f5a8fac15302b921264658849087d47ce35186a709f945fe161917f236547c683c91efa30e0b828f6c473085147ae32e86b6a3d30ff48f3c475099145fe3d082b122fd479623c91d6a3c71e8432e88cb11561ada401c805100520ee44a883aa3c31b7439051df80ee04ba8eec68d0e09476e1c283e0a3b31d0c26651d78e5a13328eac4670ab21aea8e9c4150941474604c8028a39f10e41a751cd8d421b228e5c3fb0991472621d812aa34301dc09544b988c212e2430c7f91002232c43187a110c246840b347ab900a1eaa3ecc8b10fb1471e42e91c591621e628e1c69f0d3613f28e0c6e30e0936a66d48166a37f230445f86f8a37b1fe440088cb10c61e844308167090e12ea8ddc10902ce463c04e51b9870a46de30083e0a31f463c3d051858dce1b9427e512f882a44ba3d4c7a9230a0b7a8dac411085110961898424a36704448ba51b1894e12bc42c84bca35f3be416d8edea35b0de41e051ab882210928d4c86310c1469e08491748adf0ce422a45658ade) (q (ReplayFast.packedGroup 6 0x1bec3798491091a1b5c0b283a305660234062933a9097420c42e882b16a20ba417593cf10962b0c94d8ad2909712ac841885b0ac61074181885d238a20ac42c922d01a60424097806f10962dc435e86b70a9a10e41b99327066a2da2425d08310ba4714084812f00de12ac42d85630842107401d830310be488c4158859245a034c1a0929b12ba25649f1836f06e615342b68579230a3f2c348864d0ca61c9c2f586130b6616bc4258b929f973f2c80180d927b30b140b2849127a54f3e39a8b5092b74f645a8441fa1062164069922d27c6217c911885b0ac62054255806f00e6049c20f830306de212c5c985b3279e186a425c95b12ae0d041c883eb061a2e6440780c9264e0cbc0b2884b091e17b41e553e192b225741f590ef27c22e629f3c95912ba44c49ee837500fe43bc05580dd27cb02fc064909f17314f761da83eb02c24f745cc536580de049c9b253e386560cd49938b98a7c302ac9efc0c901b94f760a193db819205929ecc6670e6a2d7a9ebc85d238a21643eb810b025e01bc11c81cf043a067412c53d5859a461439053d3a2ee158c255841d08421bdc379803b056616cc2d787ed10160c329e8d3d1149611945cd53d188be116452653cf81b603649af83a2a79b41d49e5c8110f6d4f262be86c6a78f181430184fca78b147c19253c3860a415a9e0c8bd0de54efe06492dca58f107496383a4a77b12a485592c708394eee36b87f6a6cf4d9c0b25309a6121e8a9dcc52306414ede3999238a76b1eac45b415b816a056a9d9d1a909754ec63c188c8a75f20ac35b53ad8dd21c9a9d5d35302c146e61f791b8a75314fc84653a7866a0f829d2c07b022e04e29d1c48d07454e86415925525294e7e40a9177268316cc9a0839ca73b46a425e539b80f6045c9b653998c021c7a936c5cb24d94e5e0238322a72b114c09d5393893a0efa9c8c523064d4e3e196915ca71b11fc9c5c57d0d994e2603281b0a70f495c0ae5385a16205729c1c32d11154e0623f937aa6ff18a4393537d821a09ec07d87890fbd4dee34e8894a6f31ca436e93778d3a1c7a9bac44308a204f29b9c78500194dc62bb84fca34702fc06c91a307d14b6692a882b25b14dbe1c283e8a6db11fc09e536b846a435411e5365a6ca107a9b4c83b10bd4d9e21d83c8a6cb0c0c1b95363858a05249465361879a0f2c21d935f891e059299fd33f21654d762c985e2a6b7017c0e452f380ee4bca9acc72d0e094d5e90d8420a53f01dc94f53558dba1c229a9c04706494d4620e92650de54d3e8e292fea69b49541a852e18afa4b829a5c3fd08ea132a9a4c32d01924bfc9a3d255069d47261a8834f083647229a2c5b326870e8c9a0c48d0de54cfe23d845108a60dcc96a86caa67b197420e533b8fde1d6a8add15b25fd4ce61a5925525fd4bee234865d08560c0c1a892fb06954cde20e884325fd4cd625a8174a66706ac355854aa663169c321532f808602228f5d1eb23694cb63689322a65716042bb8324a63f054c371931ea653016c04453278212222e064888aa64b1ba439052c582a61ba496253238e421c7c15e85eb02d60f2c990c83b0f4d15be031856ea63f1c1c38284a10a3a165c2f1531d8b4e02ac1d247b988de1ee298dc43d0d6d4c662c086c6a62f160498ac69d0d994c4e2a683728d4b1a94115865aa623026405e530f88da48d2986c72d212d4c2e23684c890a7214c43953098ac61072983d2df053a492a982c6e909414c0e28b908d260313b4348484186a2210420e52bd8052046e08d92bca5ff1e9441c888aa5fb4b7c14e9086a5f710ec97cc6b1025d4bde8f9871ea53f156494f52f5807e02f400c8088a53f0d441a7830308724a7c35952f388ca15641a8834f087610e4095841b0d654bc62d38616a5df19748da52ed8b360f741c7524b84ee492a975c46f24694ba62f58726a5cf0c1496552e58d521152941c69d25054b8e0d881c8a5c31cc436352d58cba4b5296fc10b04ee04ba96ec32d0791209e4138872a5b7010c19152d98cce473a96bc51d0d95178628e85e0a5ab0c0c20e48a9823a22a2969c4770e8a1322968c4770e7e1322967d1310a3e148c38452cd81a6216425d52cb8946199c857d083215e1072964c0d302c94b1e4178844a58b1c7c1e784a0a58716cc30b52c180de0d2a95fc54d0d954af611480f4a577148c19251f9a3f210721a2c69908be102c33384ab210e22ac45688490ac60d1420e52b986f60f2295bc48f07914ad62518667097642bc21052b38a8a06c2958c59b0c0d4abe215910f04794ab614687f6a5571b7439152a9a1ea1b3a953c75f109500ce0c48033046d4a961148028a52f1cb494b52a38e5a1d52950c519064944560d49114a52b4a5435952938ab20d42918c82b24624a4c181929f8cba10aa94ec74f0f0d4a6e3339086a53304bc8e29290a52f1aa48f0529588720d22949c5590d794a4642e84bea4f30594930c0d310b212fa918d255105615641a484390d7546f630091658dba1c7a8aec37b078d44de2a686bca2470ea42505121832e0654898511f8d421b2a878c33506d9420632e86f29197010c21348c1823a22ee030845491730c748d548b1866e13f2457c65d0b4e1bca454c11b0051227e1ce83c7113748b441448958e624982445c4b124f122260bd9120910f12bc840487f895e46f2430c4af10c1) (ReplayFast.packedGroup 6 0x2b045ac869d0e6a1c84372872522962e945ba91cc974b25345d18949232615945cfc6850d8d2dd6084872510b22194069878316ea05240b280c927ce2e1e5c68601170d2dd691680d316ea2dfc9c1860116f1234e34e873508f6460c4a8895511a52e265a887350d3a4f4420f895917122b3c566890112062b1c56884a30972216c10c857d0ac61b1c32e86770d0a10748c983050e3e19243218ac9093e0edc0b04b8996a2452c5d28ba117362e245b58b7b094e2e7c9b14ba5974a2d328e6c4a309752e965a8914b174a452c39a91cd26c61e8c069917710b2420c4a68949174e12ac36b82190afa1b1c32e86770d0a1bcc8c99330a39b2df4841885901a64f725d2cb7f17562e8c5c6936309562e7e06988590971256623d8735262d23468c79082883f2d440b9841e89030344744441f96a24f4420f848112b229345c5935f00ee23449f18ba492b3120420f8b5124224f4452088d1200619744ac8b9f17122dac03b92fc92b3420c42c91cd01a6256456948d5a59a4d8a468c681200512062408b5a8fcb199c97e4481883e1f942408447088a2d449f48a4b144e420c42c885f01a6488c9f58a4311aa234439a82cd0e421c9413886e70bd615148cf82ef0d8e08342a68618a7d74d8c8a58a44a7d32d4420f87e509024fa45ac844527d54fbe92e8149169d4fb634285770d8d4fae1668735210621943c18b5327cf01dc9f353e996a2107c3f2848127d22b345b5907910b2034c9b1914b16f54fa65a8841f0fca1204841885901a6452c9ee8ac0a7cf1c84177849f041a4a069408160a7bb2d34979d363169d2b2e069936291a71a8439a93dc8fcb12bc20f93d116a22b2c97988d3148e292c5298a2725ce156420584a32106199c42c885b10ba034c916917710561af4359843d0d324e0c52193e7148a052436b827b02ca1bcc3fb87e5018216a43c253e7859a465a979cb59083e420c42e882b24aa47149798b52a7cb01dc9f1c559260d2b2e5a8841f27a22b2c5258a2714a2420c42c80d327c3235446887350d3a452c522936314864f7616693d98e421c945c986cd0dce1b949e9c53b0a2e13f29e7c239047a08a40ca884b909600a2565cb5115962d7c16686a90e6a1b3436487210e4a14ec37382ef037609a40c28937233d2b2e5a88b5f20f2216442e80d3245a495434e87350d921b342a68517279e24044818ac700ee0d3c2b5832d233e461456586030e3d4f3e08493cf0292059c1628b4ca79f042428b914b0d3a1cd45ba8943127e4e0c33b8b79278e15ac9b2d1850e3d4cee84182c51297052442c80d32519107e5a8841f12964cec5ad535fa4222db299dc4452676292c513908310b2034c9af921114854d7e90682bd05964a340a48a44a67711ec99d90792422473642e882b10b2034c801865d210e4734561533b95a641e442c80d312b14c662d180a703d1252e5ad93d1083e290423d8b5916be2b04841885b22ee205442c80d309460d040848b610cce4b2c4a592b4a0af2b4c5b88b8102920b1492e441f883e415c5a852438ada15e427e505796b6290482b8b590e5e4844841885910ba034c4159317239a2b0c8438ad2a39b48444ac908716992566908895d12b22dc48a782bd05964a340a48b80a29f400c36e872f0e0e147490692430e45415e32e90038e5e45a27e5c51d172f164c27e441f883e2d625c9c7352471107e20f8b60972315349eb441f9482107c5ad495b8022212a49cc6e9055524c60ee812e909702d4877441f90964f4449c841f158212ac841885b0ac6108407b841d00760bdc8bb881510b2034c1a081091261107e32e8667083e4734569441f8cd6198c333865d210621943c1885d238a216491680d327a218240848b91083d24e649c8ac092af06540254939a106216c8bb8563102a216406984ab27a20d0408493cf12721074210894b85ee00ec07b8931972e059405f80c91262252c5aa493192623f2a4a5d09f16ad251e064935f079524e63338b5e909712ac9e88341109624e44a3894b16da042c5678957262e256c5d24b678b021b324abc65d0cce48e45d249399096420c42e882b12722b0c94d931715a524e6841885b22ee158c40a885901a6212c25593d10682042498b8b93083a108417b803b01ee255c49c8fcb16ce4f840b28b97892205249e949578956420c42d8563084203dc20e803b05ee042442e882b22ee205442c80d306824a6c4ab4b938212420c432878310ba471442c922d01a6182432e86670cc619ac20fd3e3172e107c095841b047a06540cb90030bca2e4c89085b320ad400e80181c31bda4f746f15003a7ce400a20fd08310b2034c91693e30212216c2b184ab26ca153420f4b978cba420c42e91c5025a4034800841b0de208f48039011032a065c1d991309723197498c484b89560d049e88b511096251c4a58b6d02162b3c39a8ba50cce256e13b92fd229e421c03980f7115622b4069881522ee4cec7e580bf01922e4484f8b9690972d449e8908310b2216c43280d30f06256c42593d9158609dc39a8ad2a7b312ac2b18421024a049c07b841d00760bdc8bb8815279e4f6449c8fcb16ce4f8406e81650156050c0b053e1817e032484f8b68a7b312ac2b18421024a03dc20e803b05ee45dc40a834104ee255e4ab8fcb17264f9499dd3d902d5400e1b9836d00fe02149f04fcb8b66)))) (q (q (ReplayFast.packedGroup 6 0x1774002493f88c624fc25f4a95a446217a002c7d3229e483401386a3242200144a78230927f512442f40058fa6453c002872f054e250c7ce8ff3050e3fd23e9c7d31265192e1a0858289b7147c291870a85571804200864a800b1cbc36e87232076164c00287d3043a483490882ab127e136ca2790171ef924fe10e86dd0e5e1c8c3e9903b0b260bbc15582a70c46483435386a3127e178c3458521046d175e23193fa89b7136c7b982851ee1001639786dd000a1c1a126c98f132247ca002c72f0dba1c8c2c98005049a1f4c10e920d0d4e1a8c9089479202e0aac15385e328ee263c4c885d6800b2a5481d872f0dba1c8c2c987d3043a1bbc16982ef05563e8c8e685210a3e00147d64fa3a41a1cbc36e87230b263df410e82a70fa61a9c351844b2442188c2f1893f1f46160c3038385213e1284a3dc09f019524fe49f89430bad40ee3978f598dba1c1a54ac72f0dba1c1c90686a70e5e1b743918f590c46164c303821d0fa6111417890170bc651cc0b7920d0e5e1b743918f590c46164c3e9821d05560a9c10692211529405e0cb868b046d2a5635385930c0e169c10e85eb0d461a4c22584450dba484480192350cba1a2c2f18f7d070a12840a18151046a032c0bf909f278e2a544c09483202e51ec81d84a31212090ca3e5483943215644f4503ba4ba4a344705017a8921e9a155c2ab28e13df600e801f23e53d6639782ee8fa71cbca404005800a3d6226dc28905263df2002d0172076144c14482b5000a1fb43f490f5221241d400181da800b136c26a8289056a1fb487a87d320ea0014112548184260bbaa3fc7ed21ea41d27d7c2891f5d51f69fd892aa8f7266c4dc9363123d51e6397935ea8ef0a4c1428fa89f4751dc14982851f4551de80b82891f5951d63c18864a8e70fb426454718b3e079aa37c07b00514e262a29388a8db11b4266546b88c612eaa34c3cb28cf120c25d54658e461c943539184a8c7129425d546181b23962a2fc46500ee12fc8e392dea8bb217483b400d801a0c3aa2dc64b07ae190aa2cc8270ab9515e0c0817f039551560248426a8a713bc27a8606a8a3138c303544f83621a9c2a28726a89b0af42f59098a5df20ac977544b82f205f412c5449a446185a9ffd3ff10b50aae15382ab02ae07a2a23c4a7097512263d3883b0f4a12cc244522f88d6156403b812f245e0d42244c0c9065a10fc24483c8a88b4714196944381924bfa096c46b0259510623593e4a87f054c0af52efa5de421a8f5c69908d64d8c3d2882b23d550f62a381b0a8770e3401454398b2e0e3aa1bc0f5005150d60238426a86747cc39254318dae1bdaa17c097019d50b61f986010c9150ae7f180db1c7950a62ae884f0f6d3b6676c8edd05123b22a13c44708a20dcaa12c8d12519508e283907522be068aa10c52306e5507e05b80288baf164c2eb541d8bba1c1aa0dc5dd078150663b78878a82f0f5c202541586f60f2a2e9c5d30e0d4ebe9d787a4a827126c391541188ba119c549521b8cce486aa07c5b30dae1be2268c47509a150361828f24a8170c1490dd21b0839502627985e291a7234c0b652c789520c1496348239046231aa03c6e70e4d501687a8772a807080c867820aa803118c22e846b15611086254842086b30d9c1ac84548a7b14fc29e8454952b500455a846308d6119c54a540188b2117c22d8a94956b2ad42328ceca7ff20541d151cd8a2e47326f2c17b03190aee6f282baa7fb042c09653fb8d6e37ac25d53f987ea133a9fbc1f902614fd60648e72a7e7084c105535788ba199c2559356a7e30fec267486f90de1eda6fcc4750999367e6fc8d9f01b639229f7c33507e60dd29f5c2c3022221fc16e413f810e046409f53e982a624e29f3c31b0f814f8e44285baa7a344240ec53738ba20eea99cc6670d6d4cc62a081b0a4df45dc3d14e6d819239b2006c81100191f7e40487de8f2743b43c951cd8a2a1c2a8cac54d041a186a82bc5b307452e96413855e883f2d440b9841e92930324196933891a74c841e6441f883e2d44469921112912e8e32e882b210d2e8604d81e892a30fbc1f24949a7a2253c4a48a4b149a289c52191cd14892526801872f0dba1c1c28e8951129a2e8c4a4926d159b49bc38f495196b24f444a790030e5e1b74383851d0cf6254415e8acd1202240c5688acfa4da4652566cba527dd254639786dd0e0e1c8c4a889558c460bba4a8c95112aa453a4a7d0030e5e1b74383851d02a60b2c84c82ad241a164c0c1844b23e6235618084a091a7234c5a893d1083e23545208b5116b62d645608b61059a253c4a9c73926bd253e08484a3081612bc166894f12a62ea433392cb2106216442d80d30ac645dc21080f901ee465c5bf81490dae05943fb86f301820324062858b07264dca46aca4111aa2b3c5668ad515a6291c56148d5a7a22d6c82b8ba116d62e7425393dd11aa2dea82bd33127ba415c5c18b73239b2e949b150578e7204248e6885910ba034c415905725362d8c0a4821902ce4f8615e82eea7bb1ce4165935f84320bba998cbab16de2ea4523d29b1bd6420a469cb5127a2107c4698a4b149a293c513874709461a745d293eb27c2290c23d82cd148e1c9425c85eb0c022164524922d065a03241e64ba581a621648e64b8990ca1e0c0714b758e8e460a469cb5127a2107c5c482cd11a6) (q (ReplayFast.packedGroup 6 0x57061f88475213a4e9c24a838d0ade032aadfc4ad0562550caded21d05bd56ee0078011019556e632e86672ac22f2289bc27908d61ec40378235047a097432e9137039956de23a83f122f556d6901816aab671ff43ff882b24461adc92d86168f43052416087a12b5156c61bd80c902ca569e99083c8ab3b569c7f34edbab3a3b6aaccd5991ded56b6161810904f24bf484388ab116e034c40195acab5f042413c87db0fae077487d87f90f6256b60b580d905c108ee0c8810b0d3220ac3ec908704ae197410e823a9dd73fac77584c71fc156ae2568109115622b445a80d3102a45dc0ee86f30f62124424280d502c956a60a482c12409569e77384c71fb9567e8308eb108364132acdd59b1e014e8eacf8f10890b12149d155a58b661bd2ad1cedd2b433f4c2638fceab3f40cc2639024ab3b3f242638fcc85530b0408494db05521ec2acdd011098e402292fc46b24bd3a86802841b1d4156667fd84c72001559e77c8ef7050e3b3256ad56715a9565e39691e084d709ac37951958ace15cc8c24fed838e46540e64f9f9ffa3e7c1448fecab2b02dc0b1559382a202cc0af55918322071aac7c0c9162d563617f841308a9562ea8884732b134aec8da4e19845a03d26ffce19083637fa07ac11501e9561e220844d02754e562229394ab0b045c0365583830a0604137558186ea0dbcabfc519226155f6a888473236a148c192957ba86a058aabcc151029e04dc01f9572aaef3ee47fb8289205555d60a78185046213e485846b5881612a4409442f8d6a10bc35e51f9895211742ac830523f21af29ddc149277555ce05e9571832255be11e82350cae08c2ab6c907121200a2ab5c11700fa04e29c3c087026d4c769c3931d02c555a623a83f10995559e2d98ad0aacb12b4182921aaac71974ab05265895a199c182919924ca1072ab0c46d23690936354824ca81f12b4a0752fd88d64bf2973c46125cd4c1e2359306831f05ec0c755078b32541a96fc50703152ad6a008ab4a5971164965524b88d6492a207c46b25bd03c620780f08ca31034328438385f60e0a3c2c2fb0f091d8e17c876286670be4199548980d25222a08c46b2821079605081e4a32f0b3c8cb53b788ee4eda0c6c177031945160c19144aabf11b421354a182e25282897c22f225d55763d48168a8770f9c1f2833d2875556e25c955990be555e911861aaaab1ce417755538d4e1a8c8c291930e451f3620887ccaaa30cb41e3554f81a612cc36b9175029210dc3fb554d88224bb625080a325d9227e1bd889e9137226c1ce554b847a08d432b8690aa930bf421352dd86f64b72aa3c41305fe11fcaa2c69d08a9550e158940ea35f46bc16a82d71db555060f482acaa7f12b4379848d074654f605581629273054c1658938aa7725344fc953981760f02838c5b30cce41c2a9bd1770de554d623691aaaa67199c83555318d3a1cd412a552f85fa5442a96c45b08ce283aa95d0591fb6183482d5529893e0572a93c0cb07d1549647e855911d9175e25285d6a907520c50a5523843215f40e7552184320bcaa8fc2a10941547680b8204aa3711f417e82ff0afe4222a8cc41305fe54263549508aa2f0c04209951582a61b8c250537385fa0c049b9551389060f2aa88c473084d4ffe252837b27fe420aa87c30105fe46daa86c471084d542e23f841305fe1a84a84c11908a923464688166aa0f07cc2f155058322084c0e8523b8d0211fc91d550384f204b2a80c191046d206e913881b0c3553fe3989376a6e3521c2ef85950e3d43c61f990f08df715ac9b846f58dea121437d54fd81922d5a95ac463256953ee930816aa9f3121424891baa287011c28f9142a9ef01bc07254f59316263427e54f381922ffaa78c18503060aba9fbc09b27ed53be32d84fca1bb05e486e48a58c9e2292a76c87f05c153ae0dc82709147228c07d54e9a9b241d2a73d19f0d9553969129082a9c7076c8b18750a9c3163c0eb54df8c9e0892a6ed15f033d536e0a4925ca9b31dbc3da54d7816600a2a6ac58d03b1497e084925ea9a7163c9e854d181922f5aa67c5870b75533611a81f502c1532e8af94b8a55b0a2c95654c980a252d2a63c4e303d9531604881d8a98701440d254c1a2be062aa5fc58f03b150a6283860f0a5650a40c554bd8c1e52ee295855ca973014ca5a54b78f7a068aa5ac535034552ce0648bc6a9631824a4354af8b9213f2a56c053295714c40d154a98142424aa53d18f02d5529642787bea947458c0ec54a188f2133212ac47f0d99094e12a843d04a5527e0179074a2cf16640f99166a93b1434a4c90f70b75526e29585072852526601a9074a92f443c192804303a152561b0910ea927134c26b85baa923023c0ec548f82de058aa46c0c9291749840b4548988a61c7c390854504ce06c2a43c5930bbd5216238867f235517fe2ff833b07c117361c283ef0b9a0c741dd547d86ca14640218326a58f116c96354798a2a1474362547788c2511a9fdc461097d4e86216843b0976463c0b3520d817605828a7c4670ab24e8280bc1e703da026c1054fad8aee1b2a799c0430a320d9419249558b3214840fb85e28fa73cdc77486111e65001639786dd0e0e001439787d3229e3eb439786dd12aa1c8a7d6c4f509ce52042f14fa383da080a7b9c6dd0e5e4772002c7d3229e13d401285dd03d2) (ReplayFast.packedGroup 6 0xe407381010f1a1ecc3674f9f816e02cc1c895e30d5258d40bf823303ea09b47cf89bd115158d605b80b30722104411a81852012102420287c108de49a417e88a8ac671bbc2f285df0dce165c2cc84a102b258c60c88202ac5f147428f842aac5b139427985deac530b4c2b385b32c4a1bbc1c891f502ba58a4ab9d5732c570b34af65573ab2a05440a7957302c558a60ae815102c6179405e93e72c4f1024794562585a618242b381730e96133c266844502ba127c179862d0e3d4eee25993baac4711742338cc8ac43199c530561f8e7215c2135c26b0d6d582e04d80bcac0f077c15650778d5251c439245678ace2b8c83b8567124a582c0a983910e7258342259606abab440caea561d8a3a1a42b0dc2770d3220ac3ec908704ae586632e821d047115c63008570ac17582c5315617867a0fa2b05cbcb04ee11ac0888b5b26c61e9441591c5249604bcaf3c54d00de5412af0c32d2b6141de2b39077124950b61bd8788a0ef58145dc478981924c8a2b3c567124a41dc3c453dd89ca08c297bc815073d41de83b8463094a4f74af04789a0ee28a22b8c869285a126c1c5857125ed1d8e2058421083a2124076830b00b214e407d87890ec5578625d885901a64f5e9b18a56a0ef41dc42e882b2496421c231869904ee153432e821927ad5556b0581d0a99b01dc665539980ee3102957c07718392b3e39c93988acf2494af385671456289c323c217255d159e49295e70c8e2b3cb028566a55f0b34aaa456787220864957867d1586064411a94cd0462006c00980892c22071c2b381b0a99b118c25284bb10b6205448489072bc1191e56787c1220619f434792eb08de552420896050cba12944838afd20ee216c8bb8ac3042e533457586d70de6169c39c91930c8e0d7c32155e7abce2492b0ac1910452060c10256138b8613f2b08d5050322582e9ad808885570aac32156078e720b2c3749099283e12842fc8601071d579eb0295e68237053c08d5605859a254aaf3cacf0822129423184bb10b2034ca6689532c1e2952a66c15329990a9611a82a50409533639c82cb0dd25804a0f9099055a085c87452138cba2b52567cacf2bce0b3490942c9859253341649604a99b054c11394cd054d58160a98227054e08d40b0809b008a02f2af3c2cd0e720bbc10b841e959f118c25284bb10b2034cb02960b0e72118c25284bb10b248b40698acf05e20b2caf34acfac0e2b3ab06c2cb2649209e36a8826ac0b129423184bb10b2034cb02960b94e22bd410c89532c02583ab02d6052c16129423184bb10b2034c567d60d159e254cb07c2bd29b62eb2567c739120e24245678afcac1b1ce446f88e114f22b3e80186dd24d619ec5678706ac17581425284630976216491680d32c0d58261198ff2ac0f1ce4165894f213229e457e85eb0c0204244a38c4eac0b5814af3cbad2bce2b5ab02c41f2c07085cb00c73905960bbaaffc045032202f2a6bd4d716a157f605f83e8abd305d48fa4b3d88de4bba492cbdd167a2492a75c16f026d4e5635482cd023205bc8478136967b05bc09b9395167a0464166908ea15f0c14828508fa9d60bb259ed48f02de0e44aed957902b92be68bb8563095a1174333841d2bd21ad256ac305215d2ae6239957d02ba55ac8584925a11e28ecafe8af916862ae423584ad0976216c8bb919716161b5c35482cd124e249425686ef072257fc59e95e30cba2b52affd177095a1bbc3338ad58de6169c1148ad4abfb2d0c51d8ab9095a0e4423584bb148e217459e882b210e57ee32e95e2a11f423c60755f98e4e126cafbc3e507d20cd420455f58a3a57c6a4394070bbd507e37490d705594a9603b92faa11f423c9528ab88453084c0c89115046a08149f982290136507aaf3c4ad08c612ec20592cb0cce57aa952d5e70722578c32e84ad08c612ec42d91772be21b5c37986ad0b4e1aa416695e3222a4a945ae821303224fcc05b80892a0a5644af9c1ab21194a9635482cd222a11bc9f3954916ba06449f982350166061495255e3abc646d2af8d1971799579e60484ad08c612ec20592cb0cce57acaf355ef8592089c1778269036608d2af3c6ad059a465caf38b7f2bdb084c17655eb90b645dc42c84b3095a052436b87f72bd30e4c37955e78dde107c10981912a9608f4271851d2a39423e8478ab8abcb0de483e508f895a118c25d885b102a2164069908f2bca23dc47d8a752bc24d8c54255e588c612ec42e882b07222eec84392ef0cba578e23792aeabc310441c881530dd20b2c9f48161055a128411780ab01360de42d1838f20fa0c0c21584270d1e1114aefd3c72759423e60492e714ca1bbc3568a47187a2dbc10981912a964dac270908f2a0a577602f81b095732ae460b55db8596054c37482ad02de523c9ca82ed01364eb40f890e8abab443c2154ab9abaa2ae2aecc17f0469575e32e91ecabab0e44ae8c16f02ba523c24f8151026e00fc397870705e62b2e0ff80bc95732ae45a184a514762b2c9088af8959711ac25d95d310b92ae690895d11572129455c846314ea12ec4a7885915962a12ae8d211129e57446478c5726c61e94ae9cba32005574683b9003000a197415e885910ba034c41594db210e309aae7c5a70cba1c22ae6d5952709572e91187feab934e5c0b155c78562229aae2c6b105c1570e9fb81f12b39))) (q (ReplayFast.packedGroup 6 0x294a272c229031e0b4c1c886ad29d6523c39c89252bb64e549ee8b8b047208f47448cd10b6600fc1c881c3017a008411884e52262021c20490df2b3e33225c5c6ad072253aca4793dd19a21ab41c8961d0b6600fc05e80212482070c043840921be2e2a9eed2e3037e4902971c03f0042084c05e5241aa964f7411a4cd180f60644aa5936b09c24b8a5c6c11904e12be625981490dae2be2558c1f30bc9294e02d80ca8453063c0b791f52a5e11cc1c88a53072208a40c74a53a7ce55ac0ae920f157255d4aec422982de55f20c7c391031e08a4b238173171a182452991d90e86111480186dd0e0e1c7c28e859321aa178a529c18f0452591c55881730e7643545294ab1971a2ac4304817323b211d41c88743099e100c22296510722182410990030dba1c1c38f851d0c06178a558c17315621cec10982f1059a3c1c13b8b72973b15649204b8d956205cc66891d90e8611d41c896530432084c5c68f25060a2e72668cab102e60e4410c8cf10e7637e466895c928195966310871eacaf0c1454056558e96434a412c43f1049594e26d8320aca305cc3a182f2ac9f0cf4014564794c6591c4a796472422400c32e8bb9276a2f2ab26c14f04610a660bd817d0531591e0c78c12ac77025c065562f808e05829d5c42b220658bc9d556298856440c0b1962f26a55556aaa807f03a108a61c895fb2c5208a2ab9c46d236a4aecaaf540986c2232c1924abd814e07b250dc4e528110b260bf8183040508a616985670c1210440c783910d5a08a40a982c92c92287450d8abd18b611ac9f292fd05961ba49f4941f199e01bc25082ad045e58ec88185a3046607449219646874b1cbc38343a18742120c1d2422985a6159c0c783912c92287450d8abd192655ccb2693b50452316a9dad087276a4d8ab26c3912c922e9aab9d6492bc61a3c30484110bca177c2cb85990b2a1284ab98159042658c2b25c55920b9592634695e2ac8f07440e385412119555eaab88c4ac8b0b2c1765643859a0bb2b20d6270a3e128437685dea5430d7c950563b8822084c0a0563788ba482a9f9c19127e558d60a986e90559589e28f85970bbd589623391ceac2b00f428993cd061d57fe2cc85deabe713ac2ef54618b3207b29adcdb528c23bb286ac21305e541de222844704d93e560e395f303a13ce619c807f06e53b1e06483c89d2716cc79c44dd859a1372744c2010bc936ce27184f30d21280e22e846b1565063e0c78173140605740a8814f02c647d46d98ab097370b340b98b9a9b671bbc1c886ad042602f4022803f2a964dac11a81cd09ca08c412e8b9b8e760bc2558c1730e760bca173d5ff2a964dac11a81c909ca0974118418f831e0b9c50189bc949b07f42f249bd85a608f40c8841e9377064411e418f8d5a280c37783912c4a587432e82e705a6159c2d984ad149a3adc81989bd05ca063c14193e90466552c7b584ff007221ac83a418f8d5a0e44377961d0b6640cc808865d137641dc27f85251506321cb1b8f6b04ee049c07c86a920ea37d483187250f5a52040dc840507ae51c489291091f2a3a240c78fbe937b4044177963b059226f2526c6ad14061bbc1c896252c3a0b9c16982e905d6107c52681530dd24fa415681850466435411681df2a96082c27380b700524d6ca824a4d85a6589450182e70d5a1bbc175841f072258740c8954b0aab1554102487b839257740e8455589c6405a173c2d30ace16ccb1286ef072258548fa8391095a589450182d30ace16cc1738555280221ec5588a830816199c36b93c10de6231c423841d072a3904b1a8a4d03f608f243dcf390cce28245058f0104ee31445cd8229859a1aa411445558dde17940b1820104790b9eb1282d30ace280c0b191f50d5a0e44377961d0cba58d41738555042629322aac3912c661ab4377961d0b66589c78082771d263c8c093803b1b6606e4794836b1e6215545dc8ec71e363c4413482332a963afc10984e320ea079c3d68ed5224a442443d563f83e2582ab13c3912c4d58d62d984ad05da58ec78056338a4658b60239130ac3b58b4b0e4a03940658a60b9873b28d957be08493daa4cf12b41d292670de50986130825f08a94aa695487ec9407280c16985670b6658941c895e30cba1a3cb149633137657bc4ded01114c609dc5dc49bb8b66404481984ad072258ec83b89bd137658dc354906327aa1c943028404a0ef411c1438fbf290241dcb1a563d8d521c92b1dc2bd059a58dc36b86f3117a034ca6d936314e558de541827718494f0636b93bb278158d6b1b8a4cac67104437785e5290e177c2cb85990b2a12840ac963105ca1c8a809cfcd2026183c807561585e6058c79d8ea383fe1792501c411072258a417495e30d1e19f45ad963505a6159cb12962905d20bac1c884112bc61a3cb198ea316b658547a583912bc6104432e868f0cfa58cc5ad96390156056405980b71405585654189bd04ee30943549614940716cc25686d70de622f446380d310624d8c5dc818308220e4408d83a507460c0c1bc837b0f82109c250840908861b9c38783e1140606bab1cc191040958de13b8b6c9d470e44af1867d0d1e10445ad8ea32c6b054c37493e9283e0ab4250818503c20c047cfc38f23e6577a751cb5b1d463d2e0c8820a9d470e44af1867d0b662d6c20c8f9f03223a8c11a8f4b0462) (q (ReplayFast.packedGroup 6 0x36c03b90ab198d4abe254810908d61adc20e8439060a56c466351eba5125584aaf846d23d659a4ab9867d05fa4e649a980152a6d1e5e24082792b8e4abca2187972b7209e4ae3969922b51e6e23a95cd02ba0ce408e940c8f2f510c13c95c70f2e56e43cd569b8d320b0ca8196978ffa0b823cdc27907e2571c1c886ad179a16cc79c4797a88609e4ae38109178612b413c80770f621e5c3cd856324465a5c3338c890b66083c2ac861aad2f11ac14e91f71911510e13c95c7095a04249449693257a199c6378c83266f01dc064832d269e1ec295ec10908d62f1c5e18bc901920c14196933690870cb420e884328854abe13c95c708225584aaf846d0cba1a3c33e82fd06064abc9f392bd2d2e5a662d992c9178d5a5eab0955f0d1e19f4957928922b54e7e05988a8a57b56b413c95c7095a042495e85b32b5610bc2a695b700de1ec49cf8796a55f1974ad6827905fa0e4495d9353001e004400a8043255e09e408495c7179a0a745e152afab8e1cdcb4980cd2a6e308495796958192369aa9bc6a92ba254da95ed289137e5a14613525f892205928adc2792b8e2f32240c48117c1402e9b583749e73402cb0e90089b9f438c070448182121ab46e7925f08ea4a24b4a89a7134a319463386670b664af463180c922b60cac5a881912a9659c49b5823d0a463ce41b695cd098e120295ecdcf24be5a5495e827718364a2463385b3134a269c23a86ad07e22d440c89697010a5a14b388d7ca57b373c92f969518ca199c9448c670b6626944d392c918c62d440c8969700de01fc04292fd21de42c460d80b325795a5e356936b2b6d5a5694484ad0212052436b968f17b2102c3338af90f46059405f8bd7095a426c1bc93c10b662f7292fc4ad021211ac92f8c6518c2199c03b8305083a210441f855901a648b463393832d26318a92fd25f17b2199c57c88ad10322f4c03b962517b9497e08484ad0dae0524b47969317ad207603b8559025e497c40e879aad271cdc30083f527f243242645691993a32dc974c0772c49373e08484112ac2557c236865d05fa373c13b8b5125d2269460d81910d5208d4b4893e725125a146338c630b66456c19590c1023a22a405990eead232694aaf82fd2ac219f4347846d07224aec9a98c612b2a232c0b08077093e0624a9b84c708064ea69e3871ea5d35584aaf868f0cfa373c13b86ad16a20c0c17e865d08da1044256810902921b5c9d493e725125a3c9748993186a30c42d993c707e2499c9d380ab24d54ba608484ad02921b5cb4792e90b665a42b47c4b32d1d4ba635486d7029212b408486f3117a2314069922329b6059415e80c92d22499c05580d702c24b0c24f92e8ad234a244ee968519614ea6aaf82fd2ac219f4347846d08220e4488792bb26a608d400880150026232c0b08231093e1aa4a9b969104c209749d481ccad2357c43939093041154de8c987370e3d373eaaf830305fa558433e868f0cba12b42358dcf2d224a2463385b32592318ca9b826b0d6e1234456881507395a464d282fd021211ac1c8935318c2058403b829d093e4bf486b8c6718364f1c39b96878d521c7a6e7d5612abe2d4418182fd0cba11b420884ad021211ac25981490dae4ed4b4385b31b9e4f9c94489dd186a5a14658968f86f60324ad8816508665a3640987a29b9f557c17e95610cfa1a3c236839125764d4c00a95951196058424f968b193e01dc6e784c71b995a2e8c987370e3e5a269268722ad0f12b408486f3117a231c06981dd02ca04bc06a9266ad0b1aa4934833507e2047445484c921620e34250870f07c15a0e05f909aad030c0c32e9534aa6f11b41f884c9066a4f9c4d284110d261a648608c1b023a22a4858838d274e1c3c25052c9895a042423580c922b610e413586b709224b24455515b81920dec25695b107921244a9b8836853b11ac03b8559025e0a7421750d782123184631807701920cb48ad4c9b9962156464d4141a1ae050202ac055028a051cb3fc75b0f1a03eab3bc69904ea1ada541ca7304ea45fc54156758a2a160a11dc23b14c5540e13c882b238a1f6492590872a061ec412b825b0c9e03b4b3a55f3858257ca11dd6772cd6063c5ad95e904f22ee4b33823b0f4a4d8c5e5567da80a1b3ab3dc72b0e0e59e69368accacef465cb35818f16b62f2c13c8109114e56a48ba820d0f4a20ac8e28191226e05d48d75675844a441c86e56738cce56b2b38c23d0a3a552ab37c6670ded46fe3fd8491237d59b60c88b50a4d712740b04acd8dba1cac9358acd0e0959ae0c78bdaacd31a3c8da566785862ee2b32c5590c31174e36e872b0ba5598e18187c0acc31c1c38286792115597e8498abd2cbb0544250565b9076211291fc42f247e184ab23c37b245a1fdc219915cabe70b0c61255d1893e0582114c2792b8d063e1c8818f02de08a490391f5231655e4a4755c9892a0fa2acfc5b32a7d503624c8454a7bb1384af952e389d213c42c150df89ce13bc2c14229831e0e44ae8822889cb13a4278818102fe160c0e442298722063c0b784e505e6523ca7592e304521ab40df95db272a4902272c229031e05bc16983910d5a1394a75948f00de576c39c9395124a4f74176871721be08f474493870386333c20485592a55437e677865d270e12a422e8ccf060a15644204cd187d218a41f14b8b812e) (ReplayFast.packedGroup 6 0xb040a484ad0df222f446388c901a61f9caa788311006059c0b48299052e0bec1be837f05be043408780d703b20e843e283070ead23d6461882b117a034c359843d22e916d634c827523a91036555840d0aa70ccc542440daac60dec47c88f521ae16b42da86d705620b040a4832d06f6119c25684b3233222f446187e7245a4eecb23882b052e0f2421a840d0eca1acc3e2855321d9435e36b82b1095a1be44638831073a3ce6181955e9cdb558c8cc4cb181920382421c37b277d0cce0a9894884d72964096c39108d604b40a9826b04f21ba419992891086545c3968cb729e24704383865d0b4e14742e391f32b2e0af4736820f2b660b82421c333025a09ac79c90d705060d04421820f04f24a243748153072232c45df85b322262edc33395ab085e4b242a68bb502c256dc05995c314a6428c156511382a61044aaf96412b35435e8cb812c99630e442f2821b1962567279cc26b06664a241a0812d0506465c4218bba866709ac13c812d02120ccc951872d23821974ad68e6d053a2ec2736c72d23821974ad686e902a653c4a8b92a32cf62eea65bc72d23821ba4383851d0bc64c7c2c9879788961c7a199c26b04f204b40a9828302120e444a491970666083c8f58bb10f2e2eda199c12d232e0e440a989490dd209ac1418109196e1cdcb49833317de30145df80c9065a1a64161950325fd0cce13c810908d639b434c82c32b5a540c19986670f4a20e49c18bfc9cdb2ec45da8bb706f60324ab28693264532de13c846b17d630245dd8c170d325592658c5b316c1326e23a833507e20dba421d5ad066709e4084846b09661a64161950323d656bc3d2825b04ae41fc0b580530c9e122c0a280c901b208943d893070faa1e54298833310911d9e17f911284d704b40a9876708ea1ba4421826b25461cb48e08707099219742d383f1175e421c5ec8bd7115a12a41bd881518cf491c0b0426b908604b43b3919718ce09aa45bc81522ee4d0a135d289232e2f740a9846b116e1a645ec826b17c122de1c886ad187230cc2d98667259230c41f88f3890874c3c096876708ea4a241c8884317ba054caaf8303116e0582633c277175d22de0558baf25de20b41d085b317c1210e0a986e90822128418093e729e211d435482cf2d0a1c9ca0f82ad0b3e0e3a3b3c12d02a60e444a491970ece210c13b8c33116e30b2421c767025a465c1c881531292210c5e9426b895216cc33386b704d622b40b08815140f02ac242484382121e5c23593e518651d9e09681530dd253c48cb8391129204242358c9b18ce09dc3b38c35186630e41828a070952199c4214c9b8dd2465ca8b872d2cf6470464f8c350cba01dc97e4c6788d60e4409681531292465c6338bd302a6326c055816099370c14254846b19361a64ab28cc12d2601dc8b58cb499370c1461a8c39140e199c9de4c67821232dc64e80772d2604bca228cae970f169c1d04a078e6e5a4c3aa8c309293058440cc46d286a55ca3b3cc9f185a093639b8754825b04b43b3881912921cb436e87050e0e197428e85a70dba1cb413c846b041e56b4ad982e1057a565c39185930499281692c9660929325249158bcc92934c3c39686dd0e0a19745e69693257a12a45e448198ece09e408495a9041e2062458c65d27692066084876722ea1e9441587a3102a0aa403782792b520524096846b103211d491580db0e5a1b7426487050e0e0fc432e868b0cf6169c35b842f07421a4c21c854d06061c7cad883730b26281450388b090331d9c13c810922ea1e9441582a9029204b423580770e5a1b74382865d0d6e1a4c21c871f2b622e1c2e98bea8ecf04b4084846b0ece206413b8c1b261e31944a48c67116e318464d8c6306f6032439686dd0d524c8a64dc47507e2274e39684c8916f12a423588b692933194084839124561d04630965300ee0c1482883f51292318a40cc767134a269c096810908d64c3c632881918ce1e5c63084750e5a1b7426487050e0e0fc433d8c9b18c5274628f851506d92066632839124561d046309653060a435c1fa90508ecf04b408481490ece09dc987872d0dba1c14383868b0cf620644e8847509920fc44e98c311326265464dc37b01924c8c353908b16a1274e36e872d02121aa4a168bd693a3182439686dd0e0e169c382865d04ee04241c8965313a2100c26484452b2e1c7c15e85eb29b61e9c9118613285a326a4e8c46b13a230b4619855900ee0c14254884093a3182436e872d0d5a1aa4acb871f057a1814a6d85830f4a20ac92a9691173a2f4a40cc72d0dba1c1433d868b0e0e39b44e8837b0192578499188190d5248ac61a49d18dba32c44e889d32cf539b6b498c3513be277435493a8916f0c142ac807710822d4432e89ba8ecf0524096810908d61cb436e87050cba1a2c33d8767276a22dc23a84c907e22f5c06495b102ca10e49d748b78c120e4414e89cd139630b4354871f201a4f1c20147678e5a1b74382865d0e0e04242358767025e01dc40c8475245613241f88cb101a239b23b3c46b0f2a1d9c06988b729b61adc15e86932b2d20664e689cb2cf2327a3cbc305245d120640c8815263904b62408797025a2f428f5c27902125a6a096c279021245d4ad482a90f461e9440a85631056471409691eb255f083c60b51eb82920e44944969323d6533425492af0836))))) (q (q (q (ReplayFast.packedGroup 6 0x286e5668c0e933b19748f6899f133a3144043866718b6421436e8acd216608f43848239022a064450d8230906b20ccb358835200e2f2a41ac23b024259ac1a0921d106657cc5ff8763041a083c5049249174e45fc5be8835191d2e9e5d38cf7106b021c41a4a09990e282c5048ceb22fe33bc62bc6dd2cf51d8e08886990966117425486b7115622b406987d70ac61d8c0b54bff984a401c043820d041e2db462b8835832215fc0e848338476054c37488330cba25ec4be80871c3209ac859823d089a045c0ca91d090671ba40a9921d047611f4b35922f2cce48ac5dc8111180e021c20893e72a2212841818835041e2d6c60785d30afe4fbc0b08c1317fe02ac25680c9215605ac3d58832906b04444be897b05c225243fc842d01a61f5c41a816b04b6095c5ff80bf033a087419a838d2b0a03d4014522fa43a08ec23e966b08ba599c91589490d6e083c4558bb9181e034c04381110afe4fbca79816aa4571a645dc521d8f4208ea803d007086256a2803c2c1200d480e43b823aa3c74274250516b981e18045ff5113aa2258bcac550a39c36372406a8e66a00f56a421e8948996f1aac93f483581920dec41a4b9d83ea582a3b1c25b04ae03243b14a91810601f4a6b90ee94eb11f4043819126ea552c11e936b284123a647495109493034c0888149058a4eec0b683792bf9280e239958b11ef232c09e46298c5223ae35482cf275923a608c86a90f9a0d5c85948df8a3e0c82206c4670819224e3ce82ac906f0b44390482980de04da3d0c119078f021c8594299895a4662135c15302c108ee0c7823b025a0a641358a91078e1e844498829106e09d452a4837a1861cb452b8a6114aa470422e883691271e8444982752186295416081490f421cb436e86a90e3e17ac5328a5b08ea13241f887070b4e185c44680d3201605a2449c7a10e5a1b7444988df041e56a40888a5491bf280c53a87050d32478c9b148938d52430cacb88e9017e032452d90a314bd1e8636e922b11da23acb3d43c785321cb436e8a9104d604b41c88341078e1e844498275105229ac46f88e114ea29c465b91c12ca61c1c2ec85c70cf62e7489a84fc9127430c233872d0dba20a447b855911260b841618a5491ef2a1453a91c1106f1a64161865d129120a69518a568f4304b414c826b0e5a1b74b4991130d3209d438285d30cba20a452443c786821cb436e83910d5a1e8413a9113078e29d453887052ca61a2c41b43c78f4209d488990c308ce1cb436e86a90e3e17ac1e39665111a223c44b80d30ac6207c8ba843b219629821e3c5eb0dba23ec47b83c70e0a18143018ab38d1619ec27e47a186821cb41c887a124062acc1829653200d444e889916aa4075a4c0a4911322d60444af085d3149145ae36e88df11c259ea889c6a911ba236456650cd85864332865c46709520c1420e86b106911e8610785590f41402e0648a5e913f0dec7634837973a44d42c143c795562acc1bd832d09520c141e3889f106e169c2b1933d0e05120632e84809aff19743594a91a61e0a62474c1490582480c0b44299825a0a6453448e588ea0fc42644835ab4e05aa414c467108620d435b440d883a21142b190c7115a4a5214cc12d10525884414826b025a2a4414c88e504ea487420648e5a19610368b58a5685332a44414826b053212b4096840d222609d490e83f1066a11d41c886ad11d223945428a6b0b6629140c8900b010a5a146bf961d1af9444e548829904d612b42068829025a295c865d1972186298422e8a550d320b0c4a4d0cb0d6d20a6ab18949082209ac0968a912abe0c0c889827522d620a490ed19714a945ae16084371556083cadf5113895a0e4486b882902a61ba40b084a101560de484e82bd21860b8497b87fa905312b453f8a8506f603242d9839d105220bc069922d118a0f24379843b24bd435e15882c12332487416e509d8dd2507c1568e6d8b460e3a54bc20f05c52a4694482989293558c14c84752a924f9c208826b095a04b4b49840d2ac259a433e894902a61ba425094f107164f1c8f995c0929311d44728a852d0a4f1c1078a6b213a09d41618111017e56d2206c1490582466445e80d3081a553a44dd0b5094110361bc968302d10a66135812d0532103452d46bd818a1d3a206c40d2c4250442568a61060a107441f922d1086297a2dac4ad152e4662206d411081a5a4c35e866715022acc10785b30ab2186c4489197105616d453846bd85f62acc542919714ea1a6413a9564881b4994530429984d604b41c8846d2a920a642068a910d7a10de064837b095a12cc0a482c10dae05a4b4787a3086e204a206c4ad025a2524206820f0b66154c44d440d872210324a4c12d1cda11b41c895612cd20ccc33e88e51292127cb45489b8722557c199830314fe0dec44d88429cdb119c2568e6d152f043c15882c1029212b445e88c71192034caa7881f100645d40b4839305be10ec47cc0d906950a66135812d053223e4b498a9691f30e4410785530d7b0ccc53d4553858256fa14cc26b0532558c17dc20f0b66156430d88911056225c40f888f22ee205444680d308ce12b437a86f32c4a1af4248848501aa0b540b44299825a0e4414c96930aa50a66256839102920b0415886d7021e169cb499563149e4664aaf88bd221e20643f3820903a60a5a087c6d70562) (q (ReplayFast.packedGroup 6 0x31bc6418ba71845497e9158cf18f3611e467884caa4571e6c23c84cb0f36481c25a922b210a497c09c8c42a4bf11e4aaf91b50a46502409b522ba3ea12d491584b523ea1e6ca97955f2afa0c6c09c89af1571491e0878c1ea457043c63c49df8dae4664aa79175052e05a414a86f90cbe162c086809113be088a8adcc791906210c6374aab98462aac6244f9590060b7a750c20f05bd015633384ab08ba102c259869904ea0b0c088967724364d5c45582f70076034c3eb884920fe05aca25805494931e1c07d499d83be294a3cdc79b14361e6c75091f5133a09e4ae3915b149209e433395c702120a7491e8bc2949309e491e8a4918dd26768fa8ea114c212ac3338a65247a267426584431f2a052416082b1233248ac45e838507c6034c05f81689f2b1ab47ca8a7a933b12ac33383ed14ae0524158899ca45f144c83a4a4994923bf41f68c82a45748ac333899ca4572a045558aa89f2b156479693031e4d3a862f48cf1aabe0ed40b14aab841e0324160955c933b26741078a5705823a824cecaab150a0324160919924de05a23cdc99d0f361cdc47a4b7781320e3a47acf0704f229723cdc99d0f3623d413a827914d923d647a95c716ee47d460f967318f12ddeae3956123ea1974ad68c1e91eb47d4915479b933a465c3cd8279154629f40a482c105621b5c6788a8f08ce15645bb8a9f0956199c47a4b77aabe55842f4846d2cd250245bb4cf1aad2083c6788a9c96ef19741818aa30d5a2a3c887914f1f2a1ff410682de8f371aa48cb899d24560424ae38c7d135e26cc5bb8c790cce0a743cd8c6c96ef26cc4d7922f0f371e6c5bb522faae656545bb522b94fa052416082b1047622fc3fe882b13c619743339561153d20ce1828833271d1ea63d48166a43b430c16f520388c6511a8fdc4ab2c6d47e61899510a2ff112425050fb8f7a52d2866c4ab2331229e13c88a6a10b09d48bf500785623a8636b95bd0ded23d647a86f699ef083c678c0c92ab933ae0a984a0998320048d493fa8fb71a6408882570fb646a487d8cc0999359dc45588b501a646a4660d07f090e12ea657c153193b02ec0af4c8f8bd61804aa88bc698e315645d84bff90a21eda314c7550c521d325d5c2c3177d2e9e06484670d320b0c088848902d52926084933694371cdc9f84a09a45a251a4f1c4312635277e89c81d893bb0b045e8499d896a043a2dac10902c9154e25686f9091a0e7211dc2c12411063e0a482c1291905b6231827527d504e611d816d249208ec2da816d02e20e44087818f2afa11e40b883912a22132c8da8523281204e408b865d06060bf49a593e723ea05748588163134a27744f080ab0dae16cc933416d831e0bec087823b0b6a05c48fa8c650292481c61982c502221a6423c84cb0722282464e846702da27544eb847902e2132ca50840302764e94ac3813708a20454ae68081005247ec1c69311012e1c3c1f4416d87ea32bcac7848902d9043e11d85b508f205c42658391021e5444abe8361026d043e11d85b502e2479411d85b502e247d490382fb08f2132ca5089e313be154c13a8c551876308c2d9810e8aa708ec2da8171294211e426582fb240e47d44f189df047616d40b891f5240e0bec23c820f133a154c9d289b7137257345bd49df943609d462983f513bd286e39b8cf118a645fc64449e38b6a282411d49df98aa312421b8c22933b332c62a84670ab21a648664833acb620d23b1c30510690bee2da823b29421cb423c8171031e0bec3b1866713c627845a893a52b991d8e41982fb0b6a08eca5087370e5a12a4205847902e2132c0c7839123ea04ec09b958708a2045c4ce89df0b6610343b18a09080631844e589cd0dae4f0404086f306f242c445e84a10e1e2922504c171270d277e4ee89df2b9a2d424ceccc1081a4e1c65147638952102c60d8c2d278255a41bd8c30881b12a4182855908190bee2da823b29421cb423c81710ec609d490382fb0cce4e944ce42fb847616d43b1920704ea528439b872d08f205c409d8105022e267417d917515f21e8a17dc23b0b6a05c48fa8c27270e0bec60e499d9342268cae68b728ec716d411d94a10e6e1cb423c817110661d8c32e8667133a282450d820f2b522b36082813a943726ec5d54a099856325c1618111041e48144f3c14302b91d8e41985b50476528439b872d095211e40b881210ec626744f3900721ae083c62e49e7984e263c4c891f9183a2d8cab595cc933b08ec2da817123e920ce2da9207047516d611d85b50cba47b4603966b106616d44ce8be9060a1ac432e839113ce1b74382823d0e56443c204904b203a070416d8fd693cf16d43338c12933b16d4333865d10660e444ce830518261b74382823d0e5610248879004933b19741c889e913ce333c36e967b047a10248878ea08b6b20ccb35823b02420e442da869904ea0b0c3b1899d1436119c4a486b7041e22ac50480d3251a050c8894a1b84ea3324638917f2492333a4cec39102a6444c6034763858609d434c845d0952502c3b145b5977220cc11d83910232280c603823b2cd620cc90184a90722046450196230d52560c2da8be9060a10342ac897d143516d65f48bcb0b6a304a419c8332cd6487413a8bb8906b1174254841c90674874b35823b072220cc41a899d02222f2c4bd897d22fe56a4609820f210a) (ReplayFast.packedGroup 6 0x474a9c2c0c901a648b40b5944d128d4d5e35482cd0e494d2e1bd934381924d9a434c6012c3e21a4172941291a346e422788d1159d2ade3d380d310762164a3448d187de4d0a0e7cab7039e3234064908310b2034c10c93e102d5073e13b869908c605249b182c511a21e948e287d90912103c12d8ccb00de073a9a1c49b0c020f948dc950f0e4a019c17280cb0c92008c8ca41cf833a15fc10c81ce956f2a241628a89156e05244685341883a0c0c99ed26b07794ce62ac955aa3a3113408b91d0939b0cec22a49cb8dba27344e5967aa66f1b743959180a63751c476b5311aaa61c824ebc51f2261275636e89d713aa59ea654c92519514c1e0a994f0a60700bc97bc50d20e94b26286818aa57b44d4b3a908d0e0529ce13a827914e54a560d4806ca51b218416f528790a21efa93fd589084d499e19693fb10b248b48ae5265a766200292fd65714f9491e08882c302d548ae1618baca3772a5430c4a8f82722a3a8b7c2d505b23b7289bcf2f0e2e3c5a883d1af1e1143c60c28183054d435e196834aa10b12d409c4f058a3e14748d54efb907a1eac0b24ef9858a3322766c4a708c6159c2d984bb116e216a70cc49d250e42c26e7c49d02bd33c6033916e9993129c8dd4c8f8c7a1d32643cc1f148e31e2628cc2d26c63182612c05b0051308622e9338974f199c2064ab9895a4d023edc4672ac90bee084811114f105560aa8e1880ab2ae43ed82fb096a01545d3827516e604e447a8c46974f0b0414182d305a23be255cc2fb240e2ae413c805514d12df622190bc95730bec9038ab896db4b7c8af928e959b04245344ab98fb60b0402a8ef916c2064453482c10212536c3d2882b238a44da555c081026d222e161811124090bee02a8c1305f6222a4efd26126c5222e02a8bab111609d45df488b88c601544458bbe8fb701548fa8bd085f70bec02a87db0582052408c86a92b06483c88e8137088611f4037808100f63034841885910ba034c92a917502d210ec05f8463131a2fbc08d8029019230141a790a90ab2180460b48bfa1c6038a3edc87717a11f560648c0485f7465c17d479b9b9e05a217dc05517a229a4173c2c108c608ee93094da82b712ac087c667233101560ad82e705f61e6c8fa805504ea04e462288f516d90156090810f047612ac333805521ae309211dcc51210a321a087d5f3021e0524158823b117e1ff48f6882b0cba278a0adc2fb02321aa4ac182e70f3604dc4be81390236020403d8bf5005242c40ad410f821e31ec47a8b7c85cf0bec17387d4844b2224231944710ba20ac42c87d701a61a6413a82248fab47d43ea4225858604443ed8cc920fe096c35d816b0cbe05140298531044a441c0d147d58faa222684289de8fab118c25387d5111209d409b8c23010e199c60e8ad5183e23d45b148898faa118c4448a838586222e3ed961919912226231944710ba20ac42d9177102a216491680d318462d8c33392cb11ea278c35b842f0606307c21c854d25ce222c60e959f184211f48788c268fab118c3ea95d719911f564c8898f16c6565447a8ab885cf0bec43b82e681ff16dc07687d50ec203fc07d803b25950b9e17d8889155604643549583047e277c9078463288e21943c1880310b645dc42c922d0f361ab488e811b2b2a04dc47a847d02c601bc05580b31506199ca9482e712870b6c07242e7894e0b4c78a86f70e9a12344a182df1e1208341734aab847e277c5a74943857a1c9c6478bc29113250c77b86ad05a61e6c783874d02321aa4ac1823f13be483c231944710ba20ac42d917710b2034c253911d0236058caca813711ea11f405983231df60bdc54186672a52278c35b842f1e0a1a5c34a85051b6607b47668aab057a059c24888890de52aae8d7862b0e4d2a0e4dc946e928704643549583047e277c4a189e7826e058c01f807b27090bee8fa82fb0f36279c5668a8293cf2aac4f389df14d5279e231944710b2034c4f3907e9557118ca23885d04f2571c5d681090d320b0ca8142fb85f62aac8cb8ba708d6042413c944710ba4714097806f2b8e046c0b18b4f2b2a02cc4b28963005208540d49590974f465c566c2792b8e1e6c5e5431d8d1e0c742154aaba32e08fc3cd8a6314ae277e231944710b645dc42c87e701a6129c0a482c10562277a542c03b2cfd0bee35682d30f361d345d391f505f61ab4169879b0e9a2aac52288f58176058a17dc6ad05a61e6c3a68acd0832199c79e961d1e7633c447a866708ba348c2d982fb288e4b2caf58ba7150933c635682d30f361d345668cf124562e9c02a8a6ca45733c435682d30f361d3456684190cce3cf4b0e8f3b08ba16cc17d8cc9177533c635682d30f361d343aa4acd8d5a0b4c3cd874d11ea47d435682d30f361d345668f1505622e9c5404acda3ea1ab4169879b0e9a2b342d98f3b0272118ca23962910b6197440a91772a7d2b365668ba784f23c1a566ca8515570ac478a479b8f3611e409084b523ea2aac5d38055159a481c50d9246974f2aac3cd847909960fec9154aaba3ea1e6c23c8121096a2aac22e8055240e2b349238c27247a307426583ed18420cb4064813b020a4bfc41492d8959b199c2559199117a034c5669174955747d43cd8479240e48ac26583ed174e0524158908519e22aac6294ba7a4561e6c23c84cb07da48f48fa920724be))) (q (ReplayFast.packedGroup 6 0x1ba40b782f914c10b1e03a86e905960b1c0a982ad27d253c411783310822578c250941f0d1e0c042d18f9e866305bc19882d308690cc61988463065e511c42e882b00ea0b1c84382cb27d208b48cb81530dd20ab4a78894f02de0b4c356841f03be17b40c89671041517b616986ad096a02ac05b81f51d9a4dac4cb955500510cc632e82c702de578c32e89bc858f0424231832f288e21744158859245a034c03a81530dd20b1c2f68331210e1e3c629841109420e1462593830f7230f23c7c1530dd20b2c15693e929e205bc117878f082209aca0f84a101760e1c0f4478f88c6511c42e882b24aa473c843810910b645dc42c922d01a6129c1658c3b0f1e4eb49b48693189203244a38165092247f23c7c99b05a617ac2cf89472486312420f9505133a427a198c33100e91bd60a98e188bdb01d40a9816f05a610644d4432f80ea253c0b7832f14d116be0649360865f01d44a7907910ba20ac163832f210e2efa21ac213083d0cbe32e8075129e0cbc21a95e3181910d620c865d02de26f2197c075129e054c83c885d10560cc48439197065d0cc632e81530dd20be470c432fa41a2dca17cc153082209ac8a8842a858f465c03ac16f08c601d416382f9097e21640699363066200141978a6886630b3452a432f896a118c25f885b094e0cbc169856715450cbe8bb86d714ba2be42d9833114c10be6163807505f246749b194db057a00145df8005131a262c21a8b6085f301d40b782d3096a0be42b38bf685f30b1c0a4810908c6511c42c80d302ca21748e284a710b645dc42f9223102a332416282bd0dae0be403a84b5065e1bcc2d98bb312e225bc21a8b54865f02fc32e8667065e16cc2d785eb2bf2113c1f48379093a319a2d7c5b32586184c06c92f8865f578c5f942c782de295c25a816f00ea0cbc83c82c710ba20ac2d79087175a48445e844358d52445400284352bea26ea2d7c4b502de01d419782c70cba400c5e8432f85a60cba163c463288e2174415885b22ee129c16985af210e2f142d986f30dea53e416387f30f1d16be333865d2bc62f2221ad3f3016602dc08d802885f301d40b782d308c612d417c8149086a159c66a8aa30192042493c4435829205bc23184bf10b2034c9b184350b5e17b444d8a6d24222a9a2f6ca6f24222aba2d7c1490212536c0b282bd01920014602443588c612fc42c80d310ba20ac42d9177245a05240b784a70dae10d42d786f30b662a740648165087610f48fe83cc8b5f118c32e86670b5e226caf18a9e8b5f578c5544435a2ee1b5c0a4810902ca03245f88af90b662ff4198d5fb0de50be616984b505f20cbe2b38c7c85f3118c25f885d1056295c17c8bd12422400c32e89f285f3129c23184bf10ba471492a882b10b645dc42c922d01a60b4c19791cf178e032417c8bc2865f129c23184bf10ba4714415885b22ee216491680d305a61974333832f086a032417c432f8cba199caf1915a85f304240b2849105f21bcc2d98c77264e251c21c91fc85f304240b28145028e05ac32e86670cbe199421a9327128e0be4198832f0bda1e4c88189b4886b440c641407582de0b4c2318391171e25fc25f885910b6217442f80d30ac645dc415925524461f7c0a4936312e6295453488d711b61aa416684a70dae25dc52f91c914b6156403a8165018249b437986b30b5216bc21a526d8ab20e1432e866714c246d421584430606468c1a851c987d61ee45308667148202ec9a0497781a61b5c46c88dd26c629540a4922d0192059421d843d079a47f432e9115279d25ce23184bf10b2034c9b1814910ba471492a882b10b645dc08494db02ca0af405f80c912e6427c9368bef177e01dc2ac91cf239225da936c463097e21748e292551056216c8bb84a70dae4a9437985a724da473e03b91cea4db49b45a952a58cce25dc5db92a5176125de32e86a9222a4bc403b92fb12ee25e49e752f192d625b49e74973980a2ed44ba89730d524454978865d279d4bc636b84a70de6169c93694fc8fbf05bc3ef8a56a5b30e141f59369077e17ac97847f588760f323efc2d30fbe4e645e88463097e21748e2925510562f0c03b8559069e4b6421c87f517914e660848463097e2164069909f0f7202fc0b281431c3305bc16989a9a41a107a3efcbd108c612fc42e91c51056216c8bb8859245a034c25387df178d1fd697d86b28fbf042406493272706251c0b2816b05f210e4198832f0bda12440a3814523fa199c32f86650f2626d43dc89a88f2743b495387f500e6103c16346978176176c105852707811a5670c8160886b10d434b86950f264eea03ac43b087a0d3c1a486b30d7601d4287866704f61f7c18851fda3fa1aca4bfcbcd08c612fc42d917710b2034c5c791810d520b3460b897f1302129c36b9115279e197437985a724da2d729b4c38507d64e9a936c0bb27e546069b18bba971f05bc23192112006001432e82bd097e216442e80d31056170452b89f3a10e2eb24a2c07701c5172e3d380d310762164a3383c8874b001415e921108c61704069885928c60e922e0d36329b629521d2c0050ba61b748c083a50b822b3c5c745c18b82172c2e9844f0e3a3df44a2926d004a0c04a9389f2a6971c7c39085eb057a2adc0b48487091e12ec9b483ca9137129425d885901a648b49a545cd8b9a226a8e9c4fd216a) (q (ReplayFast.packedGroup 6 0x31942058849065625fc44d89930a9a1564630847d010e42cc1b98375022e0c5c1da90ee93271acc32e833116a125fe19584630cce4b2c359830306861534630897788fa4222434c463097e47b432e87b90d32216442e80d310564d8c359855910d231824b9c075266925be34683308acf1b5c2539447215a1be21d7c4b500ea05d407f83af0ace2d34198920d0cf6053c1188951832208d243fc4a3083917b6160922a8bc30e148bf83e88acf01d407f84b502ea0ebc356874d0ace17b42f0887f2419178607f8075096a05d41d785670bc217b435684b50e9a058443fc49f029e20dc351823104721ab432e887f11b74854348487f88c612fc42e95110f720c0c8a78c41111230722f0c07501fe12d40ba83af0ace05641d786ad096a1d344b785e123da21fc46d888916e5236e6158667184521fe10d8fea8bc302ac4b783af0bda118c25f88650f06038406480e510be488c42e86ad096a1d3432e887f1b66178446d89470dca1a442918525077601bc356924126ea0454859840718e2468a4a3c9470941236e1c28b6890ff54443dc8303229e2d922f6cc27111231722b3cc39186a306c36b8b51241a159c32e866723da30ca2b3c463288e216c8bb885d094e1bcc2d3832f0606453c9658c2d0f7230ca1d7c15304d60ebc37180bb02aa02d405c94f12a2e00a45a8896f022e159c25083850756086c06894fd1cc9159e4b780ab08c6110425f88650f0653dc09e43af84d602ec0a986ad16a2159c32e91ed0dd212d43a6896f10fe455425083ab075e414475985ed0836315243fc74d128d159e13586ad096a1d340a986e90ace21fc6c984a10756419a43fc0bb0d5a2d4405a846311b625444b782e1129210f443f496f841e2dba4a8c6e9096a1d3405d815312a212841c283ab20560b6c10d80d129fa399a4a8c74d1ada0b6c4a3c21b1ab1236e6d986e902a60af4aa040ffa66e01d407f8699177e1a6421e869308c6511c42c80d311b622244a38b630baa02ec9068143093a127c0b383bf106e0af49bf494782a6483434c8b4c91b71a645d748d182a617369068b5081ff01d423180ff0b9a226c35b8bbe913730e44ef8c6a8b9b03fc2318153241a17345b986b784ea2a0a2e6c07517c1159e20891512a2103fe25a807502ea03fc2b38225111217345b182150baa3d2a2e6c0bb16c5159e231944710ba495442c922d01a618241c884b3175e044444d936318ca54443dc830318a24e0c63191b906564b049ba42f981762d4207fc463288e217441584b500ea05d42b3828302a60554135920d016a02e417c82250b9a03fc35b866716d503fe11280ab08c6511c432878310ba20ac42d8563094e0e44468810d16d6482c965866711b603fc01d86b3075603ec28287910f1a20443d9830d20ea0d1c4a191290da212846ad8d69046634aa46dc463288e21943c1885d1056216c2b184a724164b2c33380ff00761acc07d85050f221e3440887b3061a41d41a389431fde3d3c119902891a3118ca2388590c120e44259889b1332266c468802911af021c08b90b291a348b40698999133630ec014807b26ea4e0c8dc8c488b9b054c2e642f980ea12d40ba85670c120e4425982f90222226c5ec886982a609ac2e6c4112a220ebc98242f984d602e405a815508c6511c42e882b10b6158c42c84a7132a264c01481170b9a30cc90592cb0cce00ec35b86b326fa18241c884b305f117364c9899502a6495423184732a221ee42e68303185a30c4196834b0bff01bc09e456780ea12d40908174874b15fc1b641cf870a254203ac1cf10d212d40b782d300ea18242b3894f266e0e9453e41cf90d212d40b782d300ea18242b38a5d10d2073a2e6c411070a0fbc2ff85cc9137118ca23885d1056216c2b188590cce251a3f9c0c90fbf48b40698491091a4d9a17dc31f084d073e03a8739039e054c37482cb0fe5073e3ef816f00ea1ce44688463039e1ee417d944710b2034c91688d714fe29ac53d811127050bee2318a7915122abc17d8a9b0d3212249b141cf8fbe05bc03a873911a212d416986090ace118c25981cf288e216442d885d01a6158c415889b0cce236c53581110d32251e17c86b291b7118ca23885901a605bc46bd36314a9226e53893631501073e53c8aaf05f6073a434c4b502de0b4c03a86090ace21a436e894f266e0e944d989af2cf50e9600282bd0e72118c0a4948d074921a63ef84b502de0b4c03a86090ace118c434889b0432580460f8c8128be511c6438c6d167a217244dc16f00ea12d416986090ace1f7c43487390212118c468889b288e21640698953057a0b2ca59816a913705bc03a84b505a618242b387df10d2254c1658bd090d3052444d886919920b145d9486988c6311ca2f88689137052439c810908c623444a982bd29b6523466487a52c36313a434c1490e7228044ff8c47198a0b14434948d19ad1fceb0682ad089648340a047dfac0a01d23c9c07725311e3e03b92fb239d1bd623184bf246221722f6d02b0de2418a21ac30315710cc62ee925724190cbe24e815907810be625384630816482c96588490076141429783430aba0c34163c80910e501d6163832f00ea05bc16984b505f20cc413580ab1d9a2972198c2cb02a61ba415686f5082209ac05d814085f301d4163832f0cba199c17c95e302de298217cc6670cba) (ReplayFast.packedGroup 6 0xd26841885d24aa216c2b1846310fe0d2c1a480d92b8920d641a95cf073925ce3b38889017225cc37189cb04d602ac4f9919702a653c4a8b967b0dde280c23184a5097621a44ce847d02aa021c09e91d1016e2d324cec463094a12ec42d881502a612d42048bb7133a2ec2501c89b210621a45d9489b9136310a4ffc087020a04f2434c46304ea0b0c434816c9397054c34693ab21292676252899c8ecf01d444480b908c625cc9248bd50ece046c35481192b06272c4ff847d2166546454849ff896a32a423184a50976217492a885b102a1b744ff87090b4e2f645e989b3060a4ce406d83a093ff19745ec840d17a5272e35481192b06492436e89cb2cf6275623e95188ecf01d43b3846301722f5425284bb10b2034c53549cb894a1b7439589d51396484c38249f3808e4b3a3b3c075111202e423184b502a61b8ca8b94f112e64924b3d8ca90ece01bc5ea84a50976217492a8bd91366021c5e949b3860a4a4a3b3c4b50dc6545c0a994f12cf609ac924815508c62f5425284bb10b620545ec8767016e2d423b3d249259e47443b390b308111d9e0558767133a2f4a4d4c47d284e04f24cec305073e35dc90b476788fa560422480990ecd23e606a8ddc82831ba40a982ad02821e7422593ac911302e403a84b502ea267444489a908c62fec25284bb10b2216c42e886501a6158c92a880313662f440a482c102d24e844f987a1181a23e45f749b3a32e26a65d5846317f62efc252827502da21a425d4889933a26cc4ff8889178a27cc5e492e7135127fe4448225175926ce8cb899d0dd2118ca23885b102a08943568bb313fe2edc5a692e714ea2ec24cecbe108c626cc42c80d310b6280c5ea8a6b13e62f6457c92e7133929ae5e09363175d280e37484631366216c40a8bd513fe2d443568bd925ce29d45e949ff82a61044a88826b09420c0c05595e491f3432c18288f905c110d632e843493e704644748a02937b09d416182e09367511c25d84a51959264e08b813c863f15646bf42f981024dd20e7c389015103fe2ee82088173118c25f84b501fe073c18f807502ea1aa408c958313261b7408d82f91366235405c49b39366128c4c9814905f20b0442c80d302d245d421e843b10ba4954415885b0ac6073c18f807508c605644de821b017e118c5ae94fd213e083c5a985590d660d241a7865d01aa37fa4dec5dd06624b5419740b982c2483405a80b90052086c0a482c110b2034c0b480bf16ba53f41c2833d041e12844a383e90e2e353a4d9c85d096a03fc0e7831f00ea05d49248b590bba4834198832f0cba0c0c604914f0f422f9a4c9c31f0dba073c07f91970d520be403a84b502ea49244d98bc92106216442e886510be034c92a87832446264c0a1849d02b205a40b3843b08c626d4a468bcd178e4b645e18559069e468c037937493270464ac18161015602d405c89b5196225945e38385132612824dac20f179926ce07f84b500ea05d4354831f24921b740e7919705f20af439385eb17922f34841820f10be488c30c855913531e845e148d58826235218fc1cf05f203fc03a8973063e118c3568889097e217c91184b50e9a1aa45b0920d093e1c7c95785eb182e18643d0855917dd0c7e07f9197135225cc356831f1706064490696712a9608f4291832e93531ab407f8973063e465c4d4920d17924b2c181832f032259c24d4c0ff1097465c5a747df821209e4ad441cfa66e073a293c4a70df1073e17c80ff00ea118c25a81751096420c42c80d30a4e05241608889291a05a405f8c050c02073a293c07501fe0be425a81751096420c42d8563063e118c3ef89a9060621fc32e823d0092149a4d4c32f13511f7e8cb84630baa1f7c3338b829353465c460d20d169d1f7e2ea85a72106216c8bb856310b2128c08c86a92b06465c08d88c1016a02e41db87df2a1e593c8dc47df970653f45bc87df0de523060b09341093e224a425c31f232e118c42588c102922224a468ce50c02073c05f948a91833234a23885901a62dec05d920d028612740b489a907de17541df484b85822f2218fc1190d52560c08d841108e65444a97813d063e230442549af841e4ce2293c5270f420c9a4d4c0c91905269e05594f6934b54441898ca29333156430949938882105c2e8802892ff0f041e18385080d224e31a96588ba301ec93143f98ba20fe41dd46b782a602ec44942f988c612fc35b80ff00ea216442e885f01a620ac92a922305f226944bf85590292118c3548be10dba264c21e843902ce05941a782bd01b246924bfc07513320be635b897301fe01d44d282f912fe217492a846317b21aa408c89a6934b01d44d2826b1781269e20884732a22453422a830300de0cac1a549a580ea0be24cdc1852bb11ade07f8973023201d435b816102a226944cd807517a5269608c86a92b06046c5e9847d0ece50340b046b78232046c05a80b90d52560c5e9847d2166546435b499d8f4231824ccc99917c1266e04190b293334cdc5ee497f8dae129c42d917710b2102c33392cb27761bcc18191ac8d6f01f401443af870a0f9207fc3af08c61adc07f489b84ea118c54148698d32044442c885d01a61f5c415936302d6096c35d82b900a614c4a5b87ec81ff0ebc07f807508c625cc25f8bdd10d21a6408884630966216442e80d310564d8c46889a7134a)))) (q (q (ReplayFast.packedGroup 6 0x19fc2f58aa90d0619cc232925d0b82121c5b484ba8d071a0c069885921062ff2341c5c1178d05ae23286bd02d60af411d416b88ca12fc090816b0d2e1a7425a81750e6a1c9430287210d7a2164069936312be230434182d30242107c05d95d08d071a0c45c48c1893e23048c2495f830a0604134895e9183483449b46bd88ca050435e82bd16d612ec42c80d324ba050c4604b6b894e2f425b4c121096a05d434b873526ee1a740a0885901a649744b2896302864f1c90c84410aee1b3235ec4b5024205d434b816b0e6a1a7439087250dca1b9c30286bc917311c445c469782421a5c25a8175000a0af4232823b14212af60a9957490ff116443f4aa388c6588a53dc3ad2c4d29e623e956a8b47168c55e4a0984ba0a6c5c290e703d90d1608583448fcb11743f2484188b621024c2c6a927a91d9e25695428d7b05044b2896309fa1bec5cf416b8d2e1a7425a81750e6a05ac2e5c47b16cd05ae0b580d310b211942e584bb094e30122e5c0d310b2172c25d84a717dd05ae35e86970d3a12d40ba8735021205040b5814926c6536c0b282bd01921c9439086e7176a181c29d854522021b3235ec465096a05d434b8767130a034c42c84bb094e10a435e4985896a05d434b869d0e6a04240a0816b02924d8c0b280c92c0a2ed23b3c69d16e905ae5e38109019205940b58487057a12dc39288590bd6282234bca1100ea1a5c3b380d310b212dc2538c188ecf4d8ca6d82bd177a1aa4390849f241a2d7a34bca110292042425a8175028201d43b3885901a64d8c0b280c918060e1417582e90ece216c8bb8bbd0d5226244c28c19094e1b5c5af80bb0d2e4834ae881510e4e424c9e382070b4e1bcc32e86a49423050403a8bce8d7b034c42c86bd0b96420c67246bda106332a2e5c0c90b951786037858106e5171606086bc828317840a08a112a2e054c37194f10d3a1ca48e087070ce6171489a8254942301d453f8b5e93a3032460148d1858629ea44ac0c914f212fc2438483085a05a49908ec68feb028487943cb88620f2a35bc4870979178646886b7112a0504551807502de1fd42f092af0c0a180c2f581530dd2486420a841108920e1434e847f11aa305c5b4908327f6284466593c707d60c544e883ba96d311fc42f92230c32262c2a694e68bc3054c374921908224da42f080bf255e2da484193fb19952da6432878316cb0384055826a9547050444a807502de1fd435b88d116d21a740a986e915460464167827125160ab2551cb690bd61ba455184bd097e420c243848308622a0c1e5c0c91df60f2a551c5eb0d3a21649168b65189e0b0c5514b658192544c5b24b698d3a4eb415e8aa310b212f425f9083090e120c218842d02ce1e9c41d8ec715072a0c8fc8ce4954721a460248d18d6e05040b78be08d6f465c46884a700ea05040b788950fea1a7423f81530dd2235435b8aa302220b0c5b485eb0c0618145b5820f097a217c91186190a9a53c4a734b6b912a29fc5ae4aa394fe2d3235bc6e900ea05040b788950fea1a7455187270d6e09aa551c6e90d3a129c5b282bd1546044425e885901a605ac53f94fc96d3178405f94a7097923460a0816f11a12d960648a79097a0af442c872701a648b44a3c5eb26c11fd660c84b50e9a1fd45ef8b65070a1ba40a98a7f128e083c5d44b6594fe2e623fac4a7096a1d3437480c914f212f415e88590e4648b49c285eb0fe922560a08075112a2abc60c4aa98e420af4064934b086210b4991848f11a522560a986e911aa0504554869d08fe266c44a4aa9955201d48cb84a702a61ba41f78b6518050fbe30083ee96cb29e459ec2c317792aa60a08aa9155f1a74398938c955301d40a0816f17bd2a8e53f8b68953f3e5443245cb865a172a548c5d507812a0e9fd8cc694f329e425e4a7f82a6483253dd08314f321a442c4a758d3e1b32538d18f097929be6fd80db1cc929ae3988754940746a4a2349ff88ca09cc9f549a9870a585a0a0c4b502ea054c0b082cb017605024cec4a7094633ca4b9cd510941226e00f802505fe032c1f14869a45a034c064816b02d210ec95b4835821205aa3d0c465288d1d9e25f84bd08ca129c55f43ef870a0fbc8bf91da8693021c4d4431fa30e12fa17cc0ab170d02e6228827080eb22244b9876700ea02e425a817505f21e8417c831f08c60d2425284bb10b2034c8ba8105078d0d2623e92491136420c42c80d313fe45d218fc2f908fa492436e86ef08c6280c25284bb10b221a40698991131e48ac043813d020a04540b3814302c2474405b8b6285f329ac41a899d08c6129425d885901a60b040a48169017e45d421e843b10ca200c42e882b096a523417c834924922d642e98191063e302217cc99b02361b744b68b5317ca59ec0c88409047a1a2c33d93c707ce0be4a1d499d94d61bbc23184a5097621a442c80d3106a0b040a4816922ea10ec4328803133a0d245d8499da4922eda41aca6b14de118c25284bb10ca200c42d8563102a216406986dd14e22f0c1828835091e26740b44a71a4922f22537c463094a12ec42f922324560af436e86a90e421cac39385eb136a2f0cb328bcc94d72f149248a6b14db128c5f94a6b88c612ec42c885d01a620ac8ba843d17c62d542e9819117ee0c7e18f823c940731e460f88692105272e1608bc486930c141a4499da742) (q (ReplayFast.packedGroup 6 0x51b45ac8b55090213445a9870316c2199c3b18845218e51b45ac8b55090213445a983050e1a290422f93f916ae01dc86b4703890213445a9946d16b22d5492987410dba133c2228b570e3e224c2f587030cba20ca240cb550e1a29045ae874916be11ac3c78b610e5a51b46fc8b5916a612a42ac830500ee210424089b28f1f2d745aa86ef0b6617943c78f3b0e762d423a4cb5d16aa42e45b085e50b663b3c5a887491e751c363868ed1a2fa2d7a386c479099a1cb423c84cd0e761c32767d0b90f1e2d82766c119223a53ac222908e96d311cca88815d026e04ec0b1804316d13ace81b86b1205d3a969e6830c9d2b084ca8281c900be513a30ec0290c3a581a420c3051081234e19680c911a5386623f8b668acb18942b2463784fe18dc32742c7805a140c1a3841b061e0b1c2af4dff805e530c6eed15f20e936ce28694989b5336a47b0850b1eb536a6289850d2099280e50188c68ea71d2c9f8473f8e7e1d4a6c9d19f0d8930b60848c2c8acb159437294fe987b129c2329265187935fe9b180d3236105060a091f49ad31ccca504d5b88f2132a444c88900a9354639f92509a9f186c44b91a9097d33966a787171ab1335e36e968922c93356ade8766998f232cab94cb78d0a14543634cb1a20e46bc8b78ef6926b24d442b4cad8d3a1c92643c50f190d32a628c832699471634a624c97801603ea643c41b220a44b43384c7998d63c2414282931d9d31c628c962c98d70a141448ed098cf16340ed4c65a99641d2631c3e9080531867768e5901ae381a62ec50d20ea1eb4884858d10ad314e30694ce98a3314401c803d1d49314674a803b1e99193e3278222989f144401c9074972b090c5ca4c4b8f7e1f1c624c1a3000e0762621d0411e3a131c8244c3d84e6225261dc27327f930e623491de8e831d049fc4c35816e0582616c1490f51309e07680fa983b37641a3902097fb148c9a94bb588f611dc2044bab87160fa25d4c39b29392e7e4438b99a8ea03825cad1250f9e530c26c8222971f118c2ac84b91bd61aca5c3cfe50d623faa5c2cfe30c1e4172404c50521ba0c3440487ba97071ebc83a4b7b814207b25bcc6e923c52dce218843b069d2dbe5af816515812dae23184be96d3127c0a791d0956f0b34354873508e24f62541c6010dba53fa508c4770991279e1f083e5067a032a4e4c47f0d9126e602981a2936f1b749ac45a18b42079a4d2c6e30e0d03f694e80fc932348b406993428d6f1aa439345af8eaa1aa40f685a10e3d0f2e2d788590d6e0f2a4afc6e90e3d251e01585010736236e1a3830c918302440ea48b98536424a44ac2bf24111e3e16986ef16aa2d742f2821b0b66083c7734425841e489425e4165884a290403a81650f1e22520b2c07502ca22568fa8b4e82cb05240b28b4d058a4ed4664865d20062d823c7cb51084a0b9c5204425926e24cc03a89e682cb05949088b6082cb01d40a486ef00aa2d442128a4119920af40b287390d5254a4390423991b608e2212c121272a29020b2c89516ba129c23184b502ca12dc32e866710b621745ac9177105649548e2940f16aa10943c78b52912b2d741628b4d0dde01545a884a7096a590c10693951482059432e86670de22d6499c95e30f722d4a0b2c6d716b6129c23186ef158201540a48109096e2d4442c885b10ba225406991771056495439c81650de62d7405f85b316aa53f48e7909f16a5225615e86d705060b145a691290d520a1c98d87248e1b2d4402a8ac08b9b45cc5af45c182920b040b4457582321a84ac143cd8bba1c22035c3cd0b8201ac2ba86bd21062a0c36e907b0e5250745ca45758aea173403585c1079a0e44386923b18091e1616892208e1b0524160885901a605a4060885b22ee1e122e6c06b079a05bc5eb457582822f1c035c5cd00d6151e160868280d71a0c2e083cd02820af4910806b210612f49fd84a718ea47e4646406b8b820af491085cd05861a741e6847f0282216443285af0d2e1e0c2f587310e4e125c24d849f0a8e30ac4e489c700d6325a2a3c1410b820f342e6869d10b21a5c4328783057a16bc2f5872710b610a42a38459093e126c24b87310ac648b406980c908fe129c2ba870d0232560ca8c8cb70ad2461434286ca8e1b0b0c4c88c27131e083c2b480e300de4cfa2bac731057a11fc2ba8119112a1c322bac2c3019211fc60e8c272706083c0828da88a8f127c24d84970e620b0c15e869d08fe26e44db8c23191201ae08c8271041e1c342a3806b1962461419f80ab0aea0c5496b83c08b9b1a0c2e083cd02de0af491085cd210612f49fd84a7134a32ea2e6c5c1057a1a741e688590b5e17ac393849f02de173244ac69d08fe09c409e805f0a8e0cfa2b4c5750ad246123c2c1490fce129c36b82b12a9e1be414b858b0f0a1f1c0ec45afa45a034c2d743cd82d6170452f869d096a05d439a83cd0dba4ddc2f58aa8879b12d40ba87350d3a1a5c42c80c902d6050444a869d057a1c942f588b902920f340b284310976129c53443cd8f4e2adc41d842d07990f2e25e84bf09060f2a45cca890d7b129c25e46978192034c9168869057a251c39245c18b8201d460145c18d0628442e0816f00ea0b045ef468390d219fe42c88948b8305ac03a8a6682d71194930814102421a5c34e84b502ea1cd40b592110dba4ddc91082bd0e0a) (ReplayFast.packedGroup 6 0x7b463582310362548c203957698d71cd4166935726be514a5bac7350d3a245c23d958d16ea009c00f9357023d2dd634e8b7528a529c622c8ad493b73c246358ef0932b0524af74917922e26544ed816f0506009c27c823f046204dc0e1823493b754c448bc9950d7a09144ba891713b60b14341499588fe091420982ff14e254244ca4a7188fe1af420982ff1aa2542415e8975002e009c012801f14e2267a6a8c9750d7a286c4cf8017004e009400f956d079617ac39a8cac94e31a0cab646bd848a45cc4b4467f82125a3a122d26d048a11dc33f8a710d7a23fc6a888e094e3091405a823f08ee1a74904467f848a4a4c33f46bd9ad20916936824511e61af45578a148d7b091493688f30cfe542c4cf811102920b0491d8a1d0562083c3d4467f848a248c93680b5119d09164ba9299048a19fc91d892e8cff0b044ba92992a8e04148ba80d30cfd0916aa3810505fe104c23f95090d3a129c15886d709620bf400b8027004a007c538956d057e1af442c885b10ca1f9c916917710061be48cc82df05ba19744e4873124b6108c493891f123218342058459065a5544424848f048a0a52538c4a714e245d294cd26d11b9431e86390d6a4db25d425882fd060249b436b82b1120a0b048d381490f4633248bb92930852282c20584ab10261be41bd85a72a754a4e4ba8025003e1ccc06682b127e949e60a49424a4db49cc4c652698dd2054c46a526587f64dca456cc210cce22b4930d177219908e617e84f92a2208e292dc4732355495e23b958ca4a71c042ef50f7892e11522fbc5870a1a16e487b949e8beb17d426b85f6a42f042490b52518b9e584a922c503068e4412362c4770e661b12920c58d292148c606b8e729b2f035c6cb522b801e4a121e4c32d060a0dec86b92450791071e0e3933103a104be085812e94a309cc13a8a50a20f572c30b4f4da20e1ff2097c07708d209cc7a6812ea3ab1b7495e48b380ee15648ea88b3116a431c0ee8b728dbf19ec36f47458d421d1211dc465047548a621891748e8b11dc3a2938aa44f4dd41f348239046503a330c4b50901122e8af90dc891319a43309458887f122421f848b27b5468623491a0a44b03241968109269e30e290bc46900ee4d2290ac18102fe0722909c36b0811482e04b89e691b700c446d4985859a58f42fe8984a413007c013811f2b1915a634e847b0ad21b32903d1a726c6290a420c4a91081471e8e38c3aa3f3164c31185e2813f027c4f380d0a3c70ed495051df8a324d4a8e8c127005a01e28e7c3232576558493f84090802110c31683e8a38314c48e051cb8a5647262ae8871224a43728e0c55d294a43928dcc17b0122013c3a751af850608c28d6c6410e99469642685eea20b00ec8824b9581da2e5244ed1251139463e1b091010111462e07694dea2ff14648b7c047064a440c89841a78c66069a8aec0432789456e2af941900f1454679e912d9e6a1ac478346e18682022204cc5e50bc61b8404c48a581da229240ec10908d609e440e51078d32540a5b9cb73187122263778888a09f1ca498a4de99bd20d1c8275101ab160c8a6adc1711ab52d9e23d86a116cd43fe9e5818ca1cf019406750cb82920ac43d44cc184ea3304170489584ea225236fc6df0d4942fe257915d24b610fa847c69d26492e4e2388687172504a69148128a1131bc41d0507b821a18da833c341060a38149cb8f20a083020409e5029973212f274ac1911d293e7e03b80e49f2b16741c74f4da38a5a5a7a5c14919913c7623d92689df7373c1e04ed1830a060413448db8a0a236a767c4d90349312629a858f18913b367668f6103f638e2766c1ff03fa382a42bd1252212439426b88569c0339f46e2cda5068e39e26d5cfb1068e37126c9c0750271339628a85de96b704548c84b578d024f2250dc16f1d991c3616182c11851139638884a0816b05c48fa9207016a23d48c5957902c502d605a94a10e761cdc10d40b582e2058c23c8171274a11e40b894a11ab61cdc05a920723ea475c6b4938702762aac09b84e5022a1c34014951109f208c411c4893958201544c440b5a70e025c05a8025004600840088403112642a438791d10275224e228813a9067380406a8daa8bdb17b456b8795857e2b62268c70f01321344250478f848637fa3a4d0ff01611d0604f80cc8e1b0ed41b0957d06451c0e3338b068d932f0456d82c5175d173608c82d08acb04548e844d18b360f3c1c7448196b612042688171148113465ad856516be1204268817316a22b04396873716c22d74114820f169e47ac8cb8b4c8acb1ccc268c4d116be11dc2e68a1115821b245a6870316c22d4416182732b8e2d3c5a8893712661a744af856516ba086c1078ce505c24b143fc886916ad159634e85650bf217f46c9470389a22d7c34089b68d9313445af86a1158204245088477085249445ac8b610d921b3422f84ab0cba15342c08b5300ee4d244208b5507da2d5a2e6c5cd09a312040b984d116a209e48f48ac116a604240968c3916aa1e548e580d3245a110c9c191b916ad13465a8870316b912063868a41090248f45a9846909a22d743a084cd099e11dc1f6807716be2d5c2ac832d244e205c069922d264e2b023a0ced109a22d743868a410e762d44381c2790436083c76d44d19436120624087370902134485f8b5e89a3))) (q (ReplayFast.packedGroup 6 0x63c1d282a913aa0a2a154c0c90b821eac0a484b105fa0bfc23a83f902e20ffc47d86a905520424037836f2abe0fdc2638a0d13f6102c254837b265a124a1ffc149058233dc107813905621f7c1ff930d11dd0fe691e813913f6083c05a87df11dd0e96077866b018609141d2847507f248f48eb891d124e13d427c84e7152224bc34885df123e199c74943f981860e9423a818f01de19ac4b4824505fa0bfc0b88927119e083c13c83f9098e0db41b781c51db50fe635484f509de425c1fc84898c0e45921fcc91d124e13d427c84e7152224bc34885df20e2247a1d2c2f51245063e17a80ef0cd6030c4b48975074a0bf417f80c90b821e94069882b0ff2063c5dd8a150d3209d444a8475016a288c47d872d0dba11ac154870500de197435c8372831f03242e080d30ff205241608cf70272083c158879b137a02ac0c743a5802e009c012801f2ada03bc4938969018619ac17a82bf04ea0e043fe882b238a0bf417f892308ea02d4467924b0b52103a1c0c20f05c10bd6077866b12d225d400b8027004a007c23182f5097e21644328803074a0e04493956d041e09d417043a5858221a21c0c017004e009400f82bf2ad90bd606189d512d225d41d2866b08c625a425f885901a6469c48240ef8186104c17f80ef077625d44b482f507020e962a388ce870325a433582f505ce12d40ba82f512d219ac12280c308c612fc42d9177074a247425283810ba6240a1d2c2fd0602245c1fc8892870324bc0878b75123d0bd606186f5074a0a2e4b488f30cd609e44ba8025003e248c0ba80cd0192392a077c66b018625a4145951b074a267c4798a7308d60bf418082f5143a0fe407742f58d320bf444a87fd105659dc610865d0e82282a145c66b018625a44ba8017004e009400f84630dea0a2c47084bf10b2034c8d3956c851718241a082bf04ea1a6423184b105ea12fc42c885d10ca034c3eb882b238a200c9b196770d76225416e8503119e042c2078c3b2896096c12b802d0a620a3414588a50912102c25183810fed1d0623791aa8deb546c06145a980de4c4a1ffc41305fe23fc1ddc47d2a11063e17e83011346265ca0d893a818f0afc93c40c38b52031c06140ef924604e44fc40c785fa1a3421540c381de030c06383ff0cd62a8c12290df05fa063c4f58a15141a27ec251830515aa412c3589004831f03bc06180c707fe19ac12290df12da0bf42ac904b12e20c144bc40c792ea25a4077866b1546031c505818f123d031e4b480ef0cd625d406386f5094625a406180ef0cd625d437a8aa305fa0c0420383bb0b4e063c4d789268deb16a407782450186437ca4186dd124623544ba801f0e82101c0648e7c8cd709144c445a981de091406190df12d20bd43a686f51046234c50c88cd13da26745128a0f28ee1b5c158885b22ee466437c866b0cc616a44ae88ed0aa2182c26f81910f5a062ca298f6c91db0ac481748d389f2139c077824512d2030c3a686f50d22437c4699483143a54cc50548d389f2139c077824512d2030c3a686f510461a4486f82fd11a627c4509855920aa41ac20d8eb491a709144b480c301de1d3437a8aa3094e12ec42d91772332199c4bc4823944228545118a0d2106199c930885a8deb260412282fd06021bd450c89ed144a51dc36b82b1094e216c8bb87670df227f42d3840707751bd637a824521be54bca92840720b91bd612290df05fa09e437a86d7056210ac32e900f2252520a37ac279143a1bd44f8475b8dae12c41bd88228def09cc61c40ef818625a412280b501de27b44f588ed12320c1e10787de81df030c4b480b5002e007c044824521be25d427c802509ce03340778a912a5a1a4418386f7125624bc493891f00ee15643338dee8def469c3d3877f0212052416080770192234c154934901c6183c510430789f2139c34890df11fe23f446788fb11e20324a9286671d0903be00b801f0112437c39680ef119e23ec06495251d0d03be07780772d2903be495892700ee15646f840c392d209144ba8025003e030c07780cd060e1af62e98660860f02d439b84f909ce2a44348830711fe23f447888cf0cce0324746430789f2139c54886912a5a005c00f80b501120bf435e892b060e01dc08480c907f637149a446bd802e007c05a80890e6e09e435e8229123e01dc3338df68d7b48944974307865a27f435e892a822701dc6ec40ef818625a412289ed096a246409c89e524ca0fec4f88d5b045223b2061c969048a25d406189ed018f27a448c8463031d030e63589f512ea0e444b4824508021184a318859245a216c8bb84a506f60cb4061898d0dae0ac437b89890cba26343338ec705fa10ac48f40c393120bf417a84f9004e1184a318859245a4b7406380c3065a0dec763938f0bd62194401885d094a0a0c25886dd0e56360c82887232d0e42fc18382bd04623fdc0be92ad01de0b743ad827504f2044a4fac97518d625a41228025003e354420093fb10b645dc4fa8a010e56247406680c91d0527d636b82b1094e27d437b4d51922e24da4fac65d05fa27f4333842b13e931ae635894d93f2245c4a64c6b848a286409c892296eb11bcaa44a9188da552248bc2fd060202ec54843a585fa0bfc23a83fd07491af60a481092b610916122896905061af448b8b75002e007c044873509ea13e4013802509de) (q (ReplayFast.packedGroup 6 0xa842d183dd053613e47c08dd51ffa40c47f8802f0a6a090c367915f298513e628684f91c1e36647148e1f1c3a14d43c744f99b661eb489290271efe3fec6e98fef0a6a090ca6142a18142032c00f818313ce14eca54859f11720a848e985172a010fae05080cb00c6019c02682e5043607c4add81f30ade071406883d10ed60fac27c83c08ed74a84479876b02e923ce26384c31ada23ca47dc587293923ce277924d08a91dae090817108120d04479802f00f21dac3d7818d25ee407a479cdd11baa3664478c39b0cd515be0e081c50ade3d3a46ec9e70e3612822b7cdb703763cfc9008f530ade032c04580a11e8217862c785e08adf34ac46e83670ade1c547aa48dd80c6003c172863f043648047a980d11b6e06ec79f84f911ba131c7aa48dd881202ec4bf8e0922ce3d043b1c58f011e1786a64911103b113e69508ca907da45340ba44ef8546547a273d3c726f1005e013801706020bfc0b3c025003e032c30083e8821f199c3b14017804e043c00b897107da1d0a00bc01702ce23fc4c44167821e0bf4273896d02ce557c4bc44e7804e0bf418080252136294c64d4167821e1ccc4c08167131a16cc27384f50722177c17e93c282cf043c01382fd0dba23540a184ef0d3a4b44a42922124ae0fc44828979057a04144b684a908b6059c18287a30ac6107432e93b689df043c396898109de139c4c485e112f22374264847509f123764c485e112f2043c4c0802709de139c1f884f992da160c2ac830509f11786548810e89f3043c39682fd20a9005e0878981004e0bf400b801f09f242e48eb872d23ca2624ab4846d23aa23744b689790ab20c1404480771bc113e60878981004e263427c8989152255a44bc8ba712d913e68be810e827f0d1c6f3410f930225f408784f912da4fec42c80d30e8610242f085a7027e23cc4c645e192fa4fec42c80d3027e263417f80270602007c01280cb07d217ac3a1890510be488c3098617133223ec2a6820d13120edca98873511ba05ac63044f992fa043c2738981004e0c0417f8025003e032c1f4909f12e2221c42c80d3027e2634a4385b311f504fe4a7921112ca24149b18960821f043c9348964821f25f417e810f131204fc27c907921062374a88897889f311ec478896905fa0bfc432878309f202fc2f080e289f3217c911885b22ee11ec4c08027060213d427c82ff09de139c1f4909f0bd625c430c87670a9a413ca7a413f821e26244be88f1130213bc27384f509f2009c18082ff12da4fec432885f1006488c09f94f505be0fa42f586dd0e52185c2d3870685bf009400f80ca827f25a415882df05822412087c97d11e2260401382fd06020bfc5b5886510be1e0c911813f12f2043c1f183e1017e17ac071861900de15342ac837112d904fe4be896911e224dc48287430fbe031c03a88dd12c2058c09f80bb0811043e27c84e709ea13bc4c08969021e53d449b896f25d61022087c97d16d6217492a882b10b645dc17e84a7021e1b5c8cc82b112f2197437c925b11ba11ac01385b312e20fac94f896c91f7009c2f5897d094e23ec42f92230c02185c10688f111fa452c4c4899912da1d0c013914b13120b2c1f5897105da23fe6c9890491fb00948499639126d23ee25e897c91e70c0417e85b312e254e449b48f192d2083c4c042bb857641d2477c27d056a08fc8d74867812e0f5c87348538a0214ac43388530ab923b6316941691c300ec64346c98bda1b22404c031101105960b284808f2711a43c9475389561d4a335c03d0cd5234e0508a52919f11b4663479585861e523a3c7472a4123362528a708e9700943a547418a261d02362c69d0d892296287910491371cac8de474386021d0a02ac6ef00a922560538e6c912711d4b4248698216586a411c2132c2106be76881ae90030564abc47f38b3e597a22ec45d13651f4e00795548ea7117490d474b8046256a3a1c89b004d1d0601e8310863f083c3d482df08620c7a37ac149094e0ac494646b9841e222c1708487273a200234bc12700f119ae2898ea48b5311e423f874c8a8f43d498144898fa61224306860f1e611226773860b1dc90ffe2868c6487f300e4632433f86820cfa1d2cb3b168e199c5a242f5963e2c5c3338b1c8553163c14481d6851706449b54245a0ba418c305906484731a64085884881df1a74398895e81bb21943c180dc818711ec1b94027a4d2259433580c301de009c3a58173099a11142678753002e0094b2a82170c5a02f438f818f893e057a013c027120a03bc09c894c804f241403a846301de063c141802709f208c406187391dea08e41428f1484730524a468974831f241407780c30e7201d414184f5004a0b340f68f1f1dae0a1c78a40ef930225d4145890500ea118c11c818f01de052406182ff004a007c5b5885910b6217406991771056033412282a901920f2c3f993db13221cbc3548e51020a10f424188ff080e1f348fe866711e10aa65b5885901a62652122d36304890a2e0c7897c8473063c4be8975120a03bc5b5885901a64d8c11c8245932a238211cc90516d621644ba86a90d2d063e0618245031e1cec54884f909ce1a440b98df921be45420c7c0c302e613d4277874323b2111424440ef818609140b7828309f2009c9ca823129d608e439782f3037e55ba061c2f501de19ac061896912ea) (ReplayFast.packedGroup 6 0xe92449c41109410b7e33a920105be5a1a2b7cb99097d0b7e068867507aa480416f800b266615bc0bf8197230915be449800b2b7615bc0e648938cea56ec17280d100b6224c09a80d105ca56ec33a805b1126125c1ea9508912705d41f880889083116c8fb46c385ca086c10487f50d851dae9d3917b071a294a3a1c47d010e45ea361c2e50436002c10488d3039919d600595bb05ca034433a81750d86126c38d802513cd1b0e3a186c3260e054c8cb88410c02086c53f8191046a0a6c9c4876a90831c7c2228453053d1dae11e86050c065534559919f2ce207345c582088d870b4492685cd07ba180430286032952560c10d8191047a08d412e822b039a13f45c5851d041119d600580d105ca5a4c10d84c90322432438d90d114a643cc0e6456f804a43ca1acc35920a1135622483db09410d66831839b1c790a7eadd813d004a294a005c0d105ca002c319863f0c7a189c14f95bb06b2126c1c683dd04d6085405e43ddad0e0b421acc00b0c7e1d0c31380d1013e0f844f3844900464654250429f870a279c04b83be84df09bc1c680ca84df018c03390c909a9002e17281c501a2002c220844d0892125424b813d02ea09bc14f82d084df0b940058441038a113409e8175092a112422580d1120a0f84263895e801709bc00582e5038a05d49cd936d01960d642e6400b85ca09bc0ba81c5001642cc2e6806301960d6604b826a80170d6437482e5043629fc0a9826f25da0b9410d8a7f081256ec0ba958b06460b3c374828325c6437c0e2800b0382153410682bd017e09ac05581ff0aca04f4222895f191e1bbc84a865d05721fb487a83dd173e15bc6668ced10820c146d4949f1eb50f765fa83dd00ea2c4c5908cc115e10f763b58cd886b30f74add82e504de05d40e285cd229a32a492680d1057a02fc0128675093a056404f835912fe102233ac21b041a48340b08409015607fc4f3849b0e3e323c384865d0cea1b0c63d8b2d02921e6a361c6c316561dae25190288d8701d45fc4675973e30442b7cd9316462cec2068b4287bb0b9410d853b29521c6c86d80bb02b24bb2137c2e5043606ecadd80d1004a032c031856f088a130c23b84750cea0b4413790c911720f7429d88fd21b519d62b7846d08ee131426195bb004a0b940e0821b01a2054c13588dd03fe126c383936a8adf56ec01280cb00c6019c17280d108aa49340a984d588aa1c5485283d10991009600c8023004a025c87742a1805e1b3ca6c8078853f24141f084c72d0d002e14f876b01a21354005920b0d85002e14f876b0a761c6c25082e500160a0c16886a901a21dac26a856f2b061d0c14f82a10382071410d947b02b2027c007806704121c5c33a96752166224c0ba456f888e114408c83e1214205d226ac29f00160a0c3b582e50436034490083d50d86025c05d81590196018c26a429f85ca002c14182d10d520a842b781c1038a06ec068844d0822104c20a8d351a7a33fcac1802f0d9e1eb489291091892359c38b8603278e1bec8e6936a80170a840e281bb00160a7c69a8d3d11e633fa14fc00b0bd60a7c361c2a105ca070410d82090a2a1dac1ac86c30942446c37e86e319ad1b0e3b582a105ca070410d8209241a0d66172821b093e51ec04f815300ce018c16886a92d0e0d6422a84c70d8610242ee8c8e853f002c2f5876b05ca070410d80d1012e032c4f3806700c602ec0ac84a109aa0a7c11a48a18a6a37fa26ac2d10d5242941ac88a080171dac172821b01a2135404b80bb02b2032c03380630016237485283671143130c204400b85ca086c26a81ff038a35940058cfe89ab23fc17282d1047e0a842b781c1038a086c0dd80d10412145448b920107be14ec38b84d519fe19d42c183bb02ea11d44824675942205d423f950889ab3ea4900823f0cea135426b8dff1efd19d690086a9047e246426985130a2219d445087bb29863dfa33ad2010e8614ec045808f0196341c7118e2b003a018c1b190c5211a19d49e34919a93e1eb488481db011e38b248bcfa71bae3e0c714808f11421eeca6184d309ae527c8b181da91ff071447f8cff0ed6054c98248ff91fe09aa482d201214123fe3b582e50436034404b81ff00163594818920111fb056446e400b8ade00bc97b87b30f1a1eb488480970ed60a84068815911fa002c6338d3d1f4e480446e48fd805e23fc90088dd1aba23f468a48ff805e3ffc75488fd824e03ea3b5c2a10ade07140dd80d1092a126c24e83d1071a0f6c1ee80cb001e0134031876b0a1a23f414188ff1f4e375c7ff8ea90b1a00bca4f81270f5a1ecc884878d192e076a47fc58711fe36fc6e181d721f61f1247fc5870a1a527c3d687b3224a44243c688ff18923e8247fc02f1ee23dec74c81db024e325a47ec5a705ca07040e282d1047e1aa4b438455098a1b0c0ba8c8f229a42cc3848ca9211a314429492f70f5a44940d28f7e8ed70b940e2821b0ed60a0c168823f0d525a1c22a84c502ea45348598ca902c207fc7c08dd52062407c29a85131bfd1dae3b581ff1f4a3e046ea903111e7163c0eb911129911dae3b5902711e652d46df48f391e6532470748f39f42163c04794e291431ebc450949f09aa076a3b5c7bb0ed6409a3c7c34127891dae45084f929c2370a27cc7af07d700bc36742a18ade0b940e2821b037603440f981f107d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14545cb421185d235320c3cd370422061c686421181b206f467e41879a7a34dc16d80650a8206c40de823f19fa09ec0938d12801305a469b8d3d05b63514283818b0f5e1f2c0048d470c220842004c187001234620c3c411007a00d46a091431a0900261108cfd02d234dc6a2850703161edc427888504460004699822119fa017c0b48d371a7a3514283818b0f6a1dd416d8181030e104c20884171a8200246828203083e3534040834900520f3404580b080130004699818102e2344c13683411a860edc0048d4c84db05a469b850703161ed440780011a66060420a8413285222946a48d4b0a8a3f2a110c169030e01bc0e8416984de08846a48d3d04da0b540b4426d800234cc1108d49037233f42a28181082a104c224844b088209b42c984fd0a2a147428f8d451a961b2c6a083730d620d1c650426d800234cc1108d49037233f40178d3d030e351c3678b510f661ed410487e10fde1dbc6a681bb1a8a115c1ed8d4310ce3434027826d0ab20a7a136c2b50506105420b88ef0e2e09b21edc0011a6606e467e802f0d9e1edc442850d07b6135c2dc44578892061c69e8b510412000469982211a9206e467e8d4d0c5606ec6a2802f0d9e1edc44287b5101e351c20884410de2352c22b83db29260e44b198d4106e60d1c64f4457882216cc6a188db1a820ed4b1944238c460fbe2c98606844335342f580011a66125422481b90376351429583db0c12182c6a18d4704420fa41f74221892e112c110872687df34642248441098e101420383b306e50f6e67e802f03d61edc4278507030e104422684410ab615743588341068e352c6a18d410c824e449dc80470766344c09e8209024e293a137c26f1a3109b669f82d50896113469c826d050a090460d43cd87220e6c6a18d47098e18d42044223813e010c208939125b60c9c6a583910a3e1ac46a386112926156a04fc3611a85002624a8449098e100466884088003000420880090a2614342838d411a8e35148a1947d079a3412004c001013e0024110c00b1a31002610f8009048634e420a823f082e08c469e82830f661fbc8938d36813f087c1108d41007a34346328d49013e0002004c3db1a0a087c3d687cf224a002467e8051033d00260d0819f09b2002402982231a1a34e40c2817087b702ac16fc49902c108861108d0507b61edc42780010822350c16f8cfd28fa0d8496d8d4527220ecc2988d4b1a8e1ac42ad8d4d0c161c5c6a442df85be00021edc00100860f3667e82df81aa036c6868d19001634da110c7b7109e08846a1429f8d2e344a110c0470822478c1da8d452c660c8c2988d4b06821ac42af421f843e104414f4001882200043dd87af04420a7e289850d1a82351c8a187511a09088600087bb0f5e087e83a80391a25000669f82470822087c3e787ad00024a3c0d28d4509a641d401e802f1a8251f467e400188220004028907503d633f42898d4528fa350210fcd3d1a7e091c225844d033a09c424c8497082a105c15682311a720a1410f822100123b3a137c2eb1a9905c601f8413082e025c61241699a7e027e38b8d4c804b2e543b4400b85be0344012800b0e2e4da2005c0d1004a0b7c00582e5013e05d41f884c50e2e1daa04fc0d1004a0cd416f800b2b760b940b8847d0e860f44320809f010e0dcc38a87cd21ee44c44eb852308461c243a6409f889a17340a984e4804b05a401282df01a2083405f87150e2e1c441378641013e125424e838d07b6032c031845508ae0584055856e84df0b7c388871705ca05a401284b50016034410d840911fe027c24e838d14a607340fd8160813f0f8404f84d482d30b7cadd80d105ca0e140b4826f02ea1c54388829f04361d3405d83cd0bba0efc1e083d50a460c9c53f841108e6173422a429f8e221c5c1c28641013e0fba137c0d1070a0fb416f8717013e09ba0b4c2df0e660b940ba847f02d2173414f416985ca0b7c3988a7f0435009616f80d105ca083405f816905a21c5438b871102a613541378175004a16a4398847f08120f8424a838d22e116a662c8b45197a491c3d3877f16c90096172816905a2054c13788bf05be1c44add820d057a2a8c5fa8d9315ee2c6434c827512921974479826b0e120094565426f81a20b7c38884d50e2e131c1f0849504dd05a616782df00160b94068924d0e2e1c443618175023205a444d821b081223fc0c8829f026a07320b4c2e5117e1b0c16f87110e2e493400580bf02d22fd467784a90b5219d245fd5bb05ca562cab9817482d30b7c17287110e2e493400586c317ea16a425681688b5305d432e85a929fe237460845a98e9a16a43654169857a083417282df0d862fd40b488bf1b2616cc6088731181d1b0e16f82e50e221c5c00595bb01a21cdc2638171043623fc9948191039905a6add82df05ca1c4438b800b01a205a439b84c70e6605c410d88ff26521b0c0e681ef149a07ec4828fbd20da39043b18f92920b29340df86c31be523fe03290f328f6028c26a83e08d870b9410d800b2c3a06440e686c311fb025c879416985ca083415e80bf02ea2fd408c88bf1b2605a4608806f26d922fe5849007163105a645f816909221bcc463878101c519d66498cef168e32fc66f8ccf08b61704182930885bf0b9416f867524020b444af844b0dd203441e88cea91e71ab45fa88dd9b26) (q (ReplayFast.packedGroup 6 0x232625685b311922a1c084820f1d4246fc3d448c98ece22f446480d31006536c90e482997ee272c4148aa71902083c6164829978a297408488288eb7292c6b58d6f153e2c6c5398b13163e2bfc5179033095a1b5ca07902b117a130c551814302b21d6c3fb8e2d162a0e541f890211622147c192807700863762551cb1b14e640cc6b6911922362634672851d206e1b1417a4a9f94962f5409c8bdd153e2f8415e85b320662f7c23b8aa2956b100c8154aa38d3a51e4af84a9f97c216cc8198a9f18d223be34e847711dd2a7ea0788bd01a6536c52c4a9181b63762539cb130b662c7a538c1731e2929460a4968c949f168c8a34a4b82ea3c523aec75d297d28e65508a39144b04e455d42e99dee40041748ff8853b22cc21e829c9447064410a81ca8327064c4b44a21a1ea4b7a35dc69904ea1aea50ec0c922d528562c780510a6a068c94385f09427083c5ae486184ea2182507c051054128361e9860694170b4480d4a018d3209d44a449db93b61e9a4fed045207a131c78c46f585821bd2429c60b10a527ee4b68bde8be714d42f949f9aa2e315a4f3c49d13cd27d63428fac8b6f14042db46eb805e07aa2d4c39b0b511176375845c879b1ccc1e6474b80321d2a17dc47305f527c602391e293db17f42fc8601004e13f24f5c22923d50266059809893d31064833480182a620024f3c495213908e62358238930b1ce44c248339b3e20cc06c8d9693cb083c57249db90764b724eac0d71b4d1a8e3518836939b274457349b3a0f60a524d7c5fb03c21692452c6ab13990c0644185ba85ff0bfc18088a493474864958499f85821ea24ccc5b3102a45dc1ce96812b49150610582070336077c0f085408d7309cc16186b8932f1afc853473d8e7a2d5a4c8c60129fd26362088f05223526262e48fa28793116c1e4498188363f824bfcf99098e3e5a4bec3ed23b525e695f861a92eb06ac0e449718bd651224b7c5db295d25b61078c1492d313842b9887a92cb406c16c900092c30fb43cc49278e4a249c393495da2ca171c8f941678602059a4add179288d253600e80150112429a279c4ed09e524ee8c29376926f2c3c15f8afc89e713cc303492f8cba5692493c6dd0e99247e7478e9f098e3a72410d1371e551e7e3cf88208b4b0e2c2d2491988724d1a15ac2b50409245e79d81ff1c0d24168d4888691ff184479344f189e213dc30348f38d3a23bea3c937089a7134c98842f1883e0bc2430c46310c1210642084bc91c3085c17948dd8bba40ea45fcdeb2ced22961f48026913b1a74393489b876a082a43cc16f1e29218625f918707011cee0b9873b21a921061078a9e9053083c8654809912a13ba3a0d0ff0e811f8e5c38fcc8fbb03cc08f47c7845a454a3cbc4a910811e4618283a08ed750ac6f64769841a0364537476189c24c023a1c2cb2bd90ab60a982ac8e1b04ec08a956e8d872e2483c4697973241e233ac2352ade057400d8abc89ab276c63c84d5050e3b2a32dc63524a51176117865a81bb037484141e9905211720f3c70d15f60afc586415783d24c640f38157094109be1378a5116e119c60a482c110c20b722bdc47b0d3a1cc42bd464195664964382462b8df61b1a311c05b07ae15ba2dbc60b299d16a62858037061915be05080ce88e31dcc87a81ea86c714641b184550b0611c41934541830622e4a774503956a500422c845f15751366298893489ab31e47774293a0360a4c7f944d38dca1b9c8c9943285270a4c7d4416785fe059c013445782923be2209d0ad0de50f6e231845919e50f3634e8477276e145c366434985820b0c61542db8b66555c3b342c7841e2b4215ac23d0e0259c214fc283219d0a0624b879684db09b46c4427b9a2e363420d8d7884df09e45288a4284db36343588d608483105420993d28447458ca6a42118c42521a0d2c51120e905c612185350341027e2c794bf0c1e14ac3e388510be100b6407888310f2524c2ae40258c123a22000c09f1a7a009469b8001005a349a04fcd130002349c16f8411089a110469d81a50466352c108809f0446350420d850f048208040b8813d149505c616f80011a4e05fc0b881c3036a34346a28d330d6252b444e86708483344c0008d27034a08cc6a582110446350420d849708221c2460642238002349c16f841122420ed46a1409f9a7600046938411024e33f41118d41013e1faa111cd4b0002349c24b82230e1206445b042238002349c16f812719fa350c0908201076e070c97a8d4506821ac447042119a9634ec16982df1a7a000469384110de2351c10082110242107c68c421185be00046938d3d0de2351c20891431a82106c01d8d4d0dde040c3c8876110221f8c8a0828107221ac4744862f1a89069669e8d1305a634ec69c81a504820a143ee85b6834b34641088d3e805b34ec16d966c804b088c67e80011a4e09b4689802d036607046998d3b1a8a014429880251a820d1c34b8769224a069412182331a71009602880011a4e344c01684110fd60d041198697004a34e2136cd4b1a76088c67e8d13005a00046938411024e06cc0e08d331a8a014429885030d620b1c6a087eb0682456a111c001037e349a000c0011a75088602189d6843f141c298855c830f1894a0b41698a760882004c347101100060008d3302d2002410f87b30fc2061a110c4150826) (ReplayFast.packedGroup 6 0x85410c811f16a240049e4826e8eb72ea471642dd9c5a0ba416e8609003e12d4815863f0c5a40d43ad83c508011d6e2c3902f0a5637643ad9021221e3d5498191a50f591d6e2c3852b128e469440342e3811e02341718fa885d3007c25a82e88df3147c9a946c5873640ac1b090208a8f40d43b18f8487eb40d43118e72871f049c0814333848e4a3a155c0d91ce5044e06d8e2c803f0aac0898333003d0e3604b8e728667120419981531ada0e34b498b78871b0a0c1c685cf07ea06447d491e91eaa080c9a990211bca1eb488487f11ce60e3c06843f59ada20241c7c3f520550e366b696392d262022199c21509010b7681981ad8c7240aa00fc2ab003e434c00f8fd3055606b447280d11ce617b44f28475262e1d6a0d6cab502260aac6b681ad1052272c56d41ad956a007c7e98113055652840a98d6d21861ba425081ad057a20a44b6827905ba1fe40698481066620d44f24333956a35b40a986e9094206b41418191186a0ccc7aa83232042144c01e90eb1f520a6c11a401f82260aac5388755003d047e11f804d023a06a419e8f8500da07140df902f16da3d5200fc1130556007c08f88e501a217b4739411f956a086c08982ab003e054c6b686e91e2a12841c681ad023e1be20d6c6e90359047e6b681530dd212840058e73001e2ad410d819106663d5419190210a2600f44538f850376017c8178c1d17a5007ea5081531ada0b4c10d86e90942007c23a88e513ce03444048e731f520abc1c78d6d032208b47aa811f0f8650f47c2438f8dd235b425089e710123ea400c807f1f2a0e3c6ec903522321d9481981910f8a151c7aa401f9ada054c37484a1156a007c0d6c723264a0f3c22284c8803f3c540058e73156a35b40a986e909420e2c169821b10f2007c00e800f294206441998f5506464084289818d007a1ed440788a71f0a06ec02f81ad205e376446d88ef233e1b12477c05f037640bc60e88ef15de04e461f48a798ca229a477c1bb00be40bc8008c1d04e618ae3158a30914f40d41e7902a90f3054c6b686e909420e3437c482994221a7496246f982a623549838c35005208b415781f121dd172e1a084008a73035471640598a7201640d14571a95a3e122a0c0ef0bfa17e4374919f225e49442a042e3a2ce39ca155c1130df20b8c2e58ae31496054c0b386e910524c1c73995bb01a215c4889910105564082171c2191e2a0b8c0058e7310522b8a437c60101dd20a63048bf5027228740778c1090470f5c85d47458a1a37fa37cc6f902250b8e80d8ae30eaa599c84782e28df3172c5718a4b17ea04e4608902b0d3a386420445cb95c6452c1dd42ab97ea2fa41828c068227044c15585ca8c572a3c54c45cb8df2172ca50969301a239cc2f6862b0e8a1d6e06489d10e0f04e45f8462b8e8a28a44df8ae68bdb534456d45cb8bda2abc5254479988a04e462c42e3994e04e465e42ab85c645cc08982e3155e3c5423c82ab080240aa155c1670d3a2a0c3008acf195a126c37286e705ca15f44a6862b25060aac221851d07d2179cadd882288f31a748c142e394e2044c43c8ae30eb620a423c82e3182111e630493570c02034450e8e7285c704e41714113822649cc23c45758292267a23cc11308f215d452588ef0b96277478a8707182a229c6c98c7c8e0f1b7438386f9252e5a1c15e85eb10dd277608984790aea292c47789cb97aa04e45ef45cb9496172c47749c1951604e454648ef95b61b7437c92972d0e17ac57282bd0dba1c1c437cea10ffe488c2d3820f0c2d20a663d813919211d6e5128aa08b97297409c8a6687770eec5fa457594e215d2052c5990b4602940f64575822611e457192732006197490883bb18f62a8466e93b5188911e643c81130dba15d423c84c90e0e35b437c96872a12150c2e546f98d92282a2bac879022617b423f937924421a7436e8d6d0e0e1c14a3c867326ba1734168954708aa15d42a1908a8bdb2b8c78a8c110a9f364c5fa43bb82723042089c3bb10f2044a1ddc1130a9e528458c8d6d20561024202833507760b442f6901a8a9f044ca508bf50272303c2a786f920661d6c67c8c91041e0b0466a475b88fe23ca37cc5b31825153e65f854f1979172e2c98a0c82273c542e5811302e62b8a2e5c1130b963c522a7c5b30a9d172e0b986f919be04e42e58cf88df30b4c37c8cdb124a33d42e5c69d0b960ba22a7c54f20651be65fa81390b6640cc608854f8d3a4dc4a3c8bb520550b8e1718c4485d3102481542e3858a09dc17442998ece49bc8d341139e2a292c3ad829915ca292c56f811315d216cc81988ef105216cc819820f1fa629347aa8a2902ee083c25685b304f20b8c3fd87ff102a45dc91185532b4a1be430d82f70a26063432f86d50a9e21ba414c2bd161a079c10787672c7a23142f592232585044e56f8a4b105228fc81584c302262d2c4dfc279200126662838ddc8227083c7e9901b05a21a745b386cd164e071408948298b6612b481988ef1d421fec8bb87672b4a1be45868667091a266458347a9838a376214cc82902721ea460b829911930b045e64299853227044df8c950d3a11dc91c83cd0d9a19dc2b585810df6461455a860326ed0a665328109234e432c3d19177053227ec32e847724711ea641488c913ba2f440a4820f159a1ea2464c5b3206623bc46482c1179d))) (q (ReplayFast.packedGroup 6 0xf541bf9035297e4fdc7d440498056007c0248057037e3d5481984b5205600fcb1f8fa90a1a163404f902f01d20d041b090210686063481a87b7109e047a074c09f205e102431690350a5600fcb1f8fa9037208547c280bd126a0e3204fc63f2425015e0158049003e015c25a902b1fa600fc81994952042142c5ce8fa9013e0d041b580fd205e39cc30891c1036a3e1204fc03f173a3ea4819840908021d2473981c3194640bc3e287bd036a15c202bd0331fa63d54024802b003e015c81583410a1a35ac6b7836106d64084817803d031a585430887b30f6e1164841878d110a213c42c885d0aba158441584d70a5a14bc2dc8849256a308409280e901f5015e815803f00ae4bd4880951120422d645a9830516a9015e25a8409080240cc7aa83c500ae190c2fd83cf2a3a054c6b682a50941015e3048f330c4a408481a818d0b0e1eb442685f3037a3e12024c02b0092015c81981c1205e07ec022963f017a3ea404b858d1ce606cc26c8f8480af00ac024801f096a015c8158fd31bb2027c1a082ab01fb40cc81785011fa618440228097017a07d47d4858d01fa3e1443390350c8652f4295840510e20f148d240fd8a6215744278c4a813f3f4c04f8dd880af40cc8158fd31bb20aac25a8dd9008a025c0c380bd206a07d47d480570c1a285202bc1b71f0901266ec90330056007c7aa850d00923f4c98187b7109e015c1a080d91ce603f48178611297a087c81a8f8510ce40aa07ed02b01b239cc04b84b5030e40d498180d91ce61eb489294c921e63e1202bcdd9003e00ac02484b52056015c7e9809f88121004a2d82aa80af007c0158f55206640ac25a91df2042015cb0a84190812182431290350bee1bbc2be936a80af3d54819902b0056477c81093030f6e22143d9878d0a1a007c25a84090c12189481a85870b760c14017807702063aaa024d0331eaa14346ec84b520564c0c02487ad0f6e27c40239109109a213c817963f1f52015c1a0811f206a23b46518e7280af163481584b508121004304862d078a40d429585ee8093408417b902b0a1a376401784b5031a1eb43da87b70ede213c02484090682585404f8011016e3aac07e902f023e40d447690e91ce6015c7d4411f8c1652ea07ec1bb1f0a400402891d0813f408481584b51bb214340c687b7109e012420483412c2a1ed43b787ad05ee00bc815963f1f52420c4328783096a10241a0820d0156038402bc04f237201e407b8eaa8093182431f862d205e40d41a394ba8057015c04f902102e2376471681ad013e408402491211c5a376401595d5036603f2024ce2d1bb201240d68f551c5a047c6ec41ef81aa39ca024c09f2042015c024817186c240aa024d0331c5a376402481ac81fb05c47c2900104663aac3c38b951fe5012604f90211c5a015c07e804902fe376417e8341003e12d4815835f205e140429c8e7311da40d430591cb1f0a01948774171883240041c78eaa81fb37640d68f551bb20d0400f84b520560d7c81780d51ce623b481a860b2935027e02b80fd02e20b747168fd303de40cc815836b205e007c25a82191f52023c06b8e7307aa027c81a421986d60d6c290804102fe16644aa81f70bce0fcc31092eb0e7a009c043807f0c8242c4800933302be09bc20f41ef86821b1428585a9101e086406b88832056023c73981ef1f510b760b881bf01f905c607e8e2d00ae0d0400f84b51eaa144c16e903302e23f4c815836b205e0ddc3db884f01ae151ea5e8e73206a0f56310941682e338b402b80fd05ba40cc7aa801f096a35b4815863902e23ea41a19035031a1eb48929109189206e47c2434391da06e47398f8505d3215c3d6818c82e307cc0b88ab0843300dc10c42dd9eaa144c01b8341279a16a20f7c36b0c4640bc2db903481fb38b46ec80fd035b036c7e940fd9bb238b401b801f096a35b407e81ad03fa14848fc902b0c7229342f185950b2e4464382840502a208ccafb8eab21e640047f98f85024e2e543c38c26835b03f4716803700ae0d04819839b0b5220443bb80b1011e3ea40f78b5481fb3764716805706823d5407e9033023f047c8154171a63e218a08fc2e3003e12d408f902f0dd61eb488480d51ce623b48b39035297e3ea208fc639003e12d428a95071f5203542028e7307ae06ec2a340fd91e23d5202bce2d023e3f4c0d6805720424b6c021958b01ae4ca47394057835a047c7e98e2d05ba0ba43f88609205618c4310902f206a141402b87730f921ef4817852b036a40042ad8f8502e2582475940578082007c25a80d71ce64ca420081b5078a0f547c28121006e035c739805b0a0a007c6b68d6b1ade3c5409a81331d5611543498829015a221c42c8057297a21c442685f480af05e417b846106860c14424805701d203f2414c0d71ce645b405847f185d20b7471681ad023e3f4c3ad87ad0f6a44243ba902b0c4240d406b8e73105202b4a5f87f0905300dc403c0d71ce602c404787f191a63ea23adcf550a2600dc83a42dd9c5a06b408f902b05d20b747e9801f096a100491887498386516a16ec2e91c5a047c00f8f5520660e6c7e98609205612d420080d71ce60f5c47d9034835b047c7e98a911c59047e17481ad023d08663a4830c823f0ba430482dd003e12d4819902b0c5a100481a8587037e3d543ad90210086440495d9329265e) (q (ReplayFast.packedGroup 6 0x1ba40ab40278126001c04c902b004e40bc00f8007005a40cc0228e2d03de480401640939eaa007c003802d2066009c81780451c5a00d41c88db30f6a1dd4058808d1ce648048154045808a3d5404c80451eaa06cc7c2902b07220ed4004c009204101160228dd903723e1429880371f52163449a8e7300b6024ca17409f8b76220487a818a808b0e4437587b5101e236c81083b52055009e003802703823d52013c01f000e00b40138f85008a38b429d862720660e4401a8db30f6a1dd402b80b11f52023485d8e7301270f5c8154045808a40ca024c03d013d01160e08f55006e3ea428680451ce6215c3d693030f5101160e08f5520021ea4a4f87ad224a014478a800b2036091c0cf40378b3e00da016c007003e0e440168045037e3764024902f01263e1400480e88127001c0d980448093001c0e080459eaa00b400f8391012640bc28380451f52012471680fd80ae5014a4c40459eaa024c022802d1eaa40bc00f839127ee04c4716808b006a03ae23880b081273d540168007003e024c7d49035038a06ec6ec8f850ec6532471687bb07721ebc0c690208127001c0e2809281d3408405ec3b32055027e87a922e812700b400391671ce6376429c802d0092007a022c02d206a001c00f839103fe07cc7168fa905c6163c02b93d10ee100b68198007005a40bc0228093013306fc6ec4093808a40d400f83910b6e21f4892809321ba3e12049c1b3000d0116022903480af00d487e4045803e0e442db888121ea3d5497b80391d5500de0f88ba0805b001c0e0800720661ea47aa850d206a00b40138f84805b527c3d691252991009e0dd8007a056001c0168027003e0edc71683b3204200dc1c88045206a070c81780571f52023c05887730f7a06d47c294ad240239ca02bc027008a40d4003801f076e38b404f8fd2808b001c016801f076e38b41d99021006e0ea47e983911ada01147d481f7013213bc0f29230808b023c3ae80b0805b001c00f83b71c5a0ecc8108037004e3f4c1c8875b0f6a1dd44034007a05640cc022902f0a023f4c3088007004e007c1c880571c5a024c81a81b51f0a14c40168fa9013f188c9184093a066007c0138007008a3f4c81786110722161c29585b710fa4494884884d036a3e14a568c490be6068c7398fa9078a01342b74057a06640bc1c880570a023f4c3088391036a3e14298802d1f5207d43ce4057a06640bc7e990350a56161c30885b710fa21342f84045800e070c0134007800e40aa016c58d27c6312a003d0331eaa001c71680351fa61434013801f07224bdc3d687b72212221492080d718a60fd47d44007a0663f4c7aa850d004e007c1c88d6b1ade00fc1da9021007a001c817861125ee19ac3a087ad0f661edc1a091250f1a221442785b7292616fc2dd90350ab612ac2c685890b163ea4b378623117a231c73987f7108e52b48fd8f8501d603ec02f81210111001e7aa803d20663f4c2868d6b1ade15340de8f8525ee19ac3a087ad0f6e116c8929109110a314c81a802d1f52535402c800701264002016c06f1ad635bc04d86231ce6014c4dc8059033e14dc1a7881710920944127901b11723fca013c0271bb23f4c815801f076e044a013cdd91fa6044c8159033008a37647e9801f07220ed4810850b004e40bc3088c1d005a236a013cfd32066015c81a817f0a3614ec01340999fa625941778b50804f0eac1da8d6d01b23c5473983d7004e0cbc8c284a08127163428587ad0f6a1edc8929109101e22140cf94d510aa0c442de824b0492024c04a84ab0dae209202bc3b52042142c1c88c5310fa2204892880b2992236c7c281b7205d01166ec8fd3003e01140898049876e40aa022cdd91fa6044c815801f07223f4c8198f550a1a376401792f70f6e221462990350f6a203c3d69109076a408418688db068240bc022804900ae39cc651879d1f51015e1eb8661080d012605d801e808b182431285bb0b0e40d2015c0650add007e00f802b0092011402b8099037e3d5204cd02b00ae07fc022803f017a025c739963f1f5212d46b68639013e0494751902f09b640840dc803d1f0a14c44cc90e480af011402b8201038640bc0da8f850a4200fc25a8d6d173a02f47d48097013239cc30494ad0f7e214481581c3205e1484a4a80fd204240d4282909123820f142e54057808a40ac7aa8fd3007e169c05584b502e2582c05e8fa90116015c81a862126ba10242f284db068203a20b8c4b50b4e02ac0fc8fa900ae40d43109417081239cc1a08361012203a68108de52c2a19ac3d684a32106442442d81d9102a16441d1405780ae40bc28380e906820d84a5e902110e61ebc6f240e980ae40bc307840122ba0f14810909117fe379202bc631242501166b6805701d20114290902b024b07fc31c8099017903a68158f5500ae18e4074411f952a518a074cdd91d46047c81780e90a3a136c81b90211d56313c9e5924481d307fc6b680e90bc5047e0ff8d6d034e03a688c81591e29015e074805681fb18849ae40e9808a08047e98dd9017a025c1554057a05637647e98f55096a015c81780e906821bac28387b7109e03642a340e99eaa141c7e984090c4240d437c9021183a52f443987af0319015e7aa8fd313e2408428984b50c6210241a085a70156527cb0a866b0f5a128c841910910b6036440a8e730746) (ReplayFast.packedGroup 6 0x216c8bb84a7133615c44958b0d0dae084c0c8956f0c42006c01080130b4607b436295cc8ae3115c5e742cb810a08bc17f840f0d5e29da117c99b0822054c49c86e9059658d453f8c35045e08b446a81e12bc62de430e868f1efa577a207c40f0b0e2bdc09c85711889161e2078ae305fe103c2c381390bca2f2c162936310d21e922c3ca390ae302ec1358555a41a053cab8440f88c60214208840f0b0e15c44838afd1212129ca23885b22ee19845dd82172c02155457586d7032255bc310801b0042004c2d181ed0d8b43bc37380088cc3118ca23885b22ee205442e84b115de1f043dc910306061b14578440f810a161c2b8866108c6511c42e882b238a103a330c46328be2c9c23792ef2521161e17f8a290ae301d4aca81910b0d0e9603a8afc810b02146088085074a2ee22a9c1912ce24fca1d2c0850aa60e943a1866110d21e943b943a5874a4bf403785708ee7536c5e547438bce24e4b0182cb2c6a08bc0f0874312460e945a192fd288201bc59192432a091d0e09c85e594fe2fd22a9c08505fe298a242c5d5272502160428c19010a2b9c0428bbd05fe0214281899d0976299c42d9177102a115c242816b0aa6085cb008bce8aa726742a98c9518fe16a62d98191047a59c432e93f3140e1bca2b8c28b2a09154e37482cb05163a52242c743179d021617f85030ae201d40428afd147e2d0484182130b5102162b8807505fe140ca23885b10ba20548bb882b24aa4714242840f010a2eec10b96010bc60644aa54085881e2bd43338909094e179c9748aef042606441459505010a59c43e990b127e64834055934515e1103e92595e7081d12162b882ff0a06511c42f922310ca1e0c42e882b10b645dc40a84a700ea0b4c5158a370d32199c359854d042606440e49671046a4fcc10280ab017628245198953124a16cc24285528ae30bfc281857115d22efc4ef874317a115c617f8503288e216442e80d30ae21dcc2f28ad68ee7179410982ed2c8a583a2f2c869057a57b22b8d44710be488c432878310ba20ac42d917710b2034c25385550ae228ac51b8a3b0d321d0c3338a2d04261b5c0c885528ae329543a193d68aab1ce447042ffa9d6266ca47816f1716084c17682f30e2e0bfc2b8816f2bb6084c179873903224e1c2f28554882716cc20994628ee3293c0f6458389662944a6d455590f6160cb3a85548ec315ac53a475d867642a22a9d1fd0d661bcc30885528b531a6442e8ba30b5119863308bca8eb73f1c1448f988e9312945364741924a2cba33ad3e70ce91c36543807514591be66488b09027231ea376c92518f91b1632e8ab88d5f2afc5438a3d1afe2aea352cb0b15722c0a33aca79216119865dc82c515c519067d78ff48c7f3f5c4c08e9c8c6f0ecc44d41138192044a318cb4719be04e467c461da1e2187204ec46502120272313c67d225d16ee27184eb0b75189632e851a8c4746ec25d4621847a22bc10245fb88e64534820946e8bef1a1411e45f5a0860a1c7dc45f3830a05fc11b45ef8c163f7a2f3c18509d205fc27d8691046d17963b0823c8bc7138c0cd85cf2a3916fe0ca823c8b77461435b859f0b2608122dbc65d047916a642e882b04ee2e4492545918086463a152c4170549163608e92948b131bb44d74587a3ea19d22bac10b1e9915c60b78b688adf44743864561872227a22adc45d0df61b2a2a9c6190c2e15342d381d1134e082a2a3c2810941059e64c8075161d03a69c087310d3a059c970857d106e1a1494184d30e3603a229bc2950862043431b850082cf15f40b3451b894e256a280c4a70a01059e35487312792460c4a692830cee1a140b389ed0a3514b633b86a48a3703a49bb4501940650c226dc081009513660c8914d078e08544b48f33292d135e20584ab102512c603b882b24aa471497d92e888e304e4556443f86f64c8a1face1b07ea3f9a21ec4690f3e435a201c9d51b3910066f18d9d073637d21fac39b1fb10f56234807724f9044e19684670966044434c843f25fd03a608980e8871b01dc234827907190f1606b8e8287530cb4258846b02120324912921725fe1abc21f438f80ee37b21c6ca971166156448c87fc80c3018485e437f932a438c885405d80ba0184860415b88d609e40ad88ad118e10f44984357aabe233c1ab87cc86b7035471c434381922bb2192c69918410c4640a91770aa50bf6084857485df270451742e39d02035471d42dd9c2a035473042ab816642c4a1b42a5829e12820abc71b02ad09be8118dd3068e4072128c3d11129093e0ba81628497113409e42498bb225720fcc1f91b5900b60168edc843f1b74a0e421986821022100d01900163c420fcce0301aa3932022c60d008907be02e88ba836f50fc0db41e5995e06deac99092836b0194a1741ad8cee27b20d3c7d515d1068e0ac859b0261061e09a813308a905c63a58a7f03d9055e27787f282632ddc004402d805a3932092c97d088651ca05ec0cd017a44ca089c6e90dce4614a1981ab05a103a622184450a964d9205ec063019902668848c48808b445ca64402d81b236b2013c3410805007e1a08324801305642504007804e007c05e801f0722001c01681bf1bb2070481781b300123e12016cf552056009c0168007003e0e446b683b3076e408471680451f52024e02b9405031901162c981f310c6)))) (q (q (ReplayFast.packedGroup 6 0x13f2014c0170051100e40a840284d32cec09c8cec835706ac13444bfa2c60752258c47f0d95108e2a2842289031e0406f44579a5e128220fc5d3025510763749306863b18e410442c9859204aa102c20502550bce371930685e3564c09542ed89c2514205dc0bb02550b4e2ea812a823f047c96142cd857a1c8435486c8840f081c09542c78e9212f2002c00502550ad61db84c88413082409541c3a9aa44e4327416f88c622fc901412b958213740958481038605bc2148b592106216406982b5058e289c9038a44858f12042148b5921062164069927316c21a7423f82c7059a2abc8c08b7e859b1204841885f2446216c2b1885901a61164253820f0dea2d8c49e8941058641fc9238841028e051406284f510da2a1420e42c7933612049398b61094e2b0c4818ac527020afc158884115a10ad60b781c302561ba49838ac1090229040a0847f090210a45ac908310be488c42c80d324e62d84253869d169a005c5aa82c320fe4e042488b5d1426210427a841282df070c0958b5122961204214816f16b2289c2a98a4514860af493c41c383862d440b782cd0aa5070e095884b090210a45ac908310b645dc0e18a4084a72ff40b1412b84a6465c09542538256094c5a8921116c20b1c4808903056a2adc56982d315a2261418e868f2bc50b4e2408465288e216c8bb881510ba12c45a987b922061f0421a8ac8856b0b1c5a7848108ca04ac1298b5124222d84a2388650f06216c2b182cd02422d6420f855305da2b4c10682b523f6559c0938554858f04ac1298b51059a048426e801712661cd455b82f084a72d3c2408ac102f304248ce9174825704ac5a6825302f1086e06c94fa82f3120425a812102ea2d443ca82d102f23c7c5b087290e56086c76f8b4f16be0b9c1634253890212d409581212bd105f68e3908282f32d442408c3d169d05960bc817d04a504ae169816502550b4e095848115860b4c5ac9083148e2174ae98b6085a704ac2408ac305a611bca2f8ac685a704ac2408ac325de217490185708257115c56184570b0e12045ac908310ca1e0c22b82d30256058c0558ad30e6a3c1c1798127041a0392095c4812106217c911885d238a042c22b82d308ca21b40958ad30cba400c5b0806f0e6a1d1c78a82f30d8e2b4437881c103763fb222bc56f169a12fc5ac848108522e0422b85719ee62d8225fc4810ae2420a169c56f05a62d342408465097e15c642c80d325e50b4e09082d3083e15c42c3cb9315a515c624080751586517c563846f0f724bbca2e8ac88adf12048a58b6e85f309ac17c9094832f065c2fb441388b2128c20941c388fe0464214936d16b2070c32e8681219a2d820e1c23d0386447a0d6c731279203bc9f681ac85fb0ac417e416fa2961cd40b794eb08fe0bcc0df856e8aab54f4072455396a210a439a82f08a9f129c158867089eb1974378897888f3083423c952a89bb05945af40ff817603fa25bcb8520c912167ed85ef1fb911e6307905e88670e1c1df42e588e623da15ad4710b421ada0b9c989041500867358e690486397a002c00524e60082002c021242200120b5d455286a082a002c16b000a2b5a0b5c16b02e6008446e8005056a400c32e8a2915ce421c45a91a915c6221c56f4005800a10cc0b5802111ba05cc23c4005886600140b581731821001621982b502d6008400288dd05ca59444a78a39200622c437c443382d601d45de816b00ea00844a7800511ba0af4b248bcf24f2302a15ac16f02d7008439790d4804305ac5cd802084270c14605416b84260ad40b58ae6881f02dc93f42eb816e4e7a0b5c21302d60ad4608416b82d6084e109802082d70ad40b58c1884270b34109416b80420b340b582138e6a52020b5c021059a191c35482eb02d6103caf195f5059a465c76882130322547427a85ba881f008417582b5059a129c25b816b10b645dc40a8647182a16a45fc416b82d657b2175c021059a0ad450d8a66856b0ad4609840f056a01d457442b585d6008435482cd0c8e3b4421984851246465c15a95e32bea154a15ac923059a3b443568213290206442dd82b52ce2405a242c40f05d6153c219c0210c8e0bac207816f05a6118c2538075288e216c8bb84330e821374af1865d090a1b5c2aa86f2890b01d4231944710b645dc40a885d090a598c35244dd85a600841758647081e01d43a0843309ba1b5c231944710b645dc25385550de6199c5704555859a3b442d385b3123a154e10981910b76547226ec2eb081e01d416984a708c6511c42d9177102a1ab458185a90dd910ce8cb802085d7103c010843314fe104416686a90176574426e872705d61fccb1844858d5a1c3458084b1161510ce05d86ad0aa5103eb1580218e760082201d53d0f210d3e07c80f70ead0bfe0a7956e859719d40ae422f8b6e1e5a010c02122961cd4117895904260644ab7801b002602240e3422f82de11fca4782f303f615ba10bd0a301b7100c06c80db1bf9021605d84852419008617f840f010a008450c8c5919f22aec5a28a17045e3244162814926c61b5c3d187a522ee49542aa8cdd2bc612b433f865d0cfa1a3c67386f3278e169c2d98cf5042e1ce4b0f8643199a153403b846906a20d3c1c984330b0500862078085045e0b2c232802118be2d2c4ef8c988043103c1658085177a08bc2088465288e) (q (ReplayFast.packedGroup 6 0x213ca5e8341081122be4548e711ea23e0402994b50f761ebc0c6901f076a0d84204d3a30811229e1a083610a0e52f480f8873007a2e0a3dec8a91ce222bc6ea81f11f4a1d943e287bd0372229a457c06f1ce222a47a88dd5204a07c47d287650f8a43d4456c6eb205a27c40c6901e915339c471388a90416071471388a9041606e47a8902d1c4e00d47c08999297122a606a8dd4914f52e47c0489b8e2e40ca440c63b206521f608b81ef0279169630185a490f3377c1cd8de690d308540e84845807e025c42243ab875616ba431c9ed0b764a2a42bceb71d72182c75a422b8b4208ac11b484b89d213dc2ef817e8d1326940f986a488bb117426e46798cf21a2426e47f1a4ba2b623b0c1ed2126501a399ce531cae182c72a402b8056072a392c5870e4d1a3e0c8868585160742339c65d0e55198615e86b70d9116a610180a504151676288851320a515a6017868e82ff05fc0c182048acf02042aa42538b26161a00bd1ed2a22005c129453f8dbe13f2292c16302ba50d42aa44ef8e5a3d62273d11922aa04c223bc6a108ee1b32226c02f18c90e961d28c5e879b161c38f434381ca1dfc42f8886856b0ad40f38b1d058a30da15ac1e718d1081e1a18c3080db45f43998a1108ee081c9db899b0b520ad4342806d0b421ccc23b876080db1a7427586e70cc248041f790bb0b3a090422682090d9a02cc05b8009037601b215ad17d0e66284423b82070d3a51cc15a872500160f3215ad3b71336180c30285a0848307143664207856a4edc4cd873308ee1324120820709ce212c102820b0cee1a142dd87d5211e20241d584ee89cf0ad410382050416026c399869d12be1fc437381ec879b1fc424d899b0b521ccc34e8477079a1b342b486610a7e318a103c73308ee1a7436693b70a4a1ccc4cd824122fa0ad433b85d309d61b9c2b38661093a0b2c004820684834edc4cd87330502139c12081911095139e399847726290ad69db85a90e6611dc2738863056a215a273c73308ee1a74a3c93b7133616a4a3988f30ce6139a431d5d108ee1a7439986cd0b521fc489a83ee90af1a0447948518faa212e2cf859304090f0605d83c0908f3e5c1448fc48b53266c23b85a8908b016c014483f893207bc2aa4837829212bc25393bb0dae216440994470f4648a2417c191045d1aae03d80288a9702cc014444d83821b3205cc6ab0172152a0d7c6df035d01b62268449082e01b218ec31d040520a62ea924f0051209616a8fd4902f2254a1c8204902309cc8f7430b861641f2403c5c514911fc63999376825304a417045678dce159a242c5f309090d261a48936881f02ec20747eb842a178a0c9c21503251f5680b82048ad715ac4ba444183021102165c183059516262e185888fa70bcc4fc47cd830a195c26e40e9835a03a2155c0b70555116e182845b021e21148638845105e20fc9168305095242ac06a92dc8f83276c41a473b98e604e4636419d833a1cea0b5c16b2ae51efe8058a2887f70fec39b930b25121efa036c06d00511efe05d82d30f7e08543f5820a8f7f02ec16983c28f530c1484487968f3f3b8c72880d91b61110604b80650051092e220824a859714ec165479d88c61ac4aac94628f0f089c11a47698d4212c22d7c3cf1f29018602d80608b372bb43aa8afe8acf166c9bb44d3a12616ba14bc8df044242ca14ac58712bd09a639884d2838709a45f940c78e62487a04ac6d702920b0425384592106031c2b3850110b2034c3f3954f22ea0a5414b8095021a070a352c6e3055918463b48a6f01aa385a242c441082a1a9223cc48508f21844a95477786061dce8ab887e8e8f1a0484a412b92a204aa175c2eb025505ae0b5812a8cff19fc095440f881e04aa0b9c1730255064e0c9812a810b02140954743a80604aa31bc63702551d06a80812a8bc7178c09544d989b204aa155c2ab025507960f2812a836f06dc095421f843e04aa0b8c171025515062a0812a8b131624095473b944604aa327c64f02551ce648b812a849309240954735986a04aa397cc9d02551cae4dd812a85170a2c09546218c4204aa386cecd02551bee53f812a86630cc409546f991ea04aa376d59502551b1e906812a89fb13f409545c98b9204aa2e3c5c7025507f60fe812a8333066409541f583ea04aa0fdc1fb025507fe0ff812a816f02dc09541f783ee04aa0f9c1f3025507c60f8812a83c3078409541e383c604aa059c0b3025506460c8812a8b87170c0954215842a04aa105c20b0255176e2ed812a8bb3176409545cf8b9e04aa0cdc19b0255080e101812a83bf077c09545dd8bba04aa362c531239103fe07f812a8d5f02d43a645e5825604dc03d85e48d4b174c32386ca8133449404c4695824e1a3ea7480788597167c26e4017802e0b2a175c01705d519fe00b8a048bf7005c2fd40e9802e03a22adc0170ab50aae00b82aa8ceb005c34a4671802e5192330c0171275150600b85408c9f005c4b74249802e0922323c0172385134e00b84d289cf005c2734621802e49422b4c0170ad1187600b8ab28acb005c2b245f7802e474a2f7c01718ad179600b95cc8bab005c45445d3802e1bea2ddc017278d16de00b93808b53005c9bd45a1802e467a2c3c01723e515c600b9184835f005c0d7456f802e43ba2aac0172161154e00b90b489fb005c84544dd802e) (ReplayFast.packedGroup 6 0x145eb48db800a2c5246ac0051865234e0028cb88e9b00143a648cf800a32d245fc005197522ee0028a8a916b00145f048b3800a2f02458c00517a922be0028bd8913700145ed486f800a2f7241dc005175d208e0028a589033001458e4811800a2c623ecc00515d91f4e0028b168f73001457f47a5800a2b6a39dc005163d1bd60028a2e8d7b001465e46b9822e17ea353c371012918ae0028aff04f228b22f7c087012915ce91e809488cf1ee404a443ba4ce025221bc38507574e9c04a438da2c6230214ecdd31bb60a146e541a1832207420b5c559041e119c03b8279071a0a74378881a828300145ef40ef8aae03f204acadd02822fac20f81a101de05ac5f4886f0756222404a43ab82d603bc0d0886f17d205e454d41a190de05ac5f4841f155e226c5f640ef81de26ac0d085ef18e90686002816b17d203bc4d5886f111203a4639409590de0b040b58be905623d2c54c8429012a2a4a0b5c06d07f612d4077873b2d262f9403683fb096a21bc35e816b086e330c05a82290c5505ae437969317ca03242e087a710761e943ec87a302920fec2598cc506f6505495c85eb087610e40b586d12ba21ad440c8cca82d7001410a886f058201b466980b5153609e44f7873707f603bcb43871f18820eac22286a704ae188410e86430e8215cc0b540ef81de05045f588b303422b72077c14117d621bc3e98bed01de21ba0a0c14115b919de408907882831ae40a08be9016a296a0a0c8bb10de22c4161820f116a1bd433b8bef08521cac0a08be70cba2f8c41194248deb21bc99d86f50852332a33bc8bb116a22c443782c3115e31d4214872b032231bc32e8677046a50942fc84910d8e104c63648bb90de22c4161886117d922d643788b1058621849398bec916322bc5d846b990de22bc4588be90d722ec2458c86f041e22bc03688b1116a31cc61f814904e6222a45ac8b510dd22c643788af050622cc13c88b1070215d45d848b190de22bc1618bb0915f21bc45788b115ba22245f480b5117608a452d48bd8b660222458cadd116222ce0368bec916322bc11f886f17d222ec29bc2c102920ac436b854f1e9646c406987e70a6e45d2457c86f17de22cc5f488b1117a49cc5928179115d22f656e886f11622fbc4598be905ce22ee8cb8bc291632fbc45988b114b522ce36e929725461cb415e96870bd613bc2d3806d016a21bc4598a31164a083c13c9107070122ce0368bed10de22cc45ac307178522ce03680b5096a228c31548b197de48ec5f68add17d201d44b582f102362aac3558136915f465c63948ad867a01ec2c6461d8b8e1872316c449092a34846b9862d1aa922a616988a78322082a451c72d043d21be0028bd281df29ac0778be890d315f40c8886881df03bc56e82c30d0621bc5f240ef95de1ba434e80ef0e6226442f58aa917c91f4e56e8be911121f4c5f7489b91122fba2a5c0b70a95001e002874d000d180e34e87170c0618142d089c890e70444232827329d91dde2638dd88def042c37b45fd8fde0ae22fcc1532c99000e283914910e221cc88487af297e000c0f5457b8cba1dda2a0c57b0bfa17e42d040c78dd21a742a080c691030ac404a4785800a1e12433c0bb22dd208e24884128feb045409e47bd9826305c1fd8bfa8f77304c05a8a688d470a0438f91190b0d1876302861c85a30014168462d80160f8a2c8d2011ca913e685d820889a30224817860b2069122e614807515d510266d58fb4876f0e24b2e423184060edc10241af8cae08c434581ae87630af415386c8865f058c19786c687571b943514131817604c204fc50d013d0cce0aa86aa8403085410541a1896a04e494483fb17c505ae0b586908113022481881a11fa2080473880d71c4e409478890331aca0ccc0ac84d0866706847e882011ce2035c05d8e268403022410090308343022481881a11ce2080690090248367064410441a18342389c0d98f8100a603546ea81bf011240c47138f51006a07148168ffd07621eb48928333113640620d0cf11034237540d98f811ffa01440449031006e3e940fd8f51040240b41d58e7100164064123819f09f21eea1d5c2e9203e27c4812420189161baa0d0cf11011240c401b8fa503663e040fd8f51038a40b429885070342406400587c31ce106867fe8f51048e53040d041b3811240c40dc8dd5204a18b40d982011ce203547138089206206e46ea862d03660804738804f1ea206ec81686eb0f6a1dbc7fe80b3017602dc1d58ea723a20d041a391cf203d08062a2886710460822044c1910b223e04100820b01122e2c2048dd48b23022410088fd04151026100820b204a3d44a64915f115908062c88e271ea2102481681bb1f0208043dd87af0ea108067fe808904023d42204c4091baa3d4437587ad224a164410484091baa02243fa90dd1f0116462048dd5204a02247a888ad03e21eb47d2809911fa3e02204c1c5205a3d44283808903161eb40dc8f810132234c7d243b18d9e3d42100c3b10401022673887bd1fa2022406c8dd4811322a47a890250112013402f8f81296a1eec3d7818d203e27c496f902c8113409420488a9007e1ef47e88f51110240b4453808902fe00fc7a88205013600a407381211d4e00e40f580391145102681288a90f7a3f447a888af037a017c81685070176164480f818d0f6e))) (q (ReplayFast.packedGroup 6 0x1fe40698835018a1f5c0b287fd238a1fec40a85751116051c0a2848f090e050c097823f0eae48cc094845f00e60354006886f01760fdc1688e2e801b0e8c1cf850b05ee00323abc15d02c202ac363886f20ae0e8c1cf850b0b560bdc01d87570ebe1f143f687b503ae41d415c95a103e207ec7a0486f80da31fa431c33507cd1ef60c8819712711dde0ca820f0f2a19da1e5c58108f60f1e19a809486d309841b38369039908ae19a83e884530254abf836e84370644117847b0b021b2a0d5c33507c5065643781950796305a0cac229181e2b940ca86e9083a06ac1e3875517760b0c341821b211e4ddc3018c00843708a45728c0f111230520d5cae50452303c4448a65043606ac60a421b95ca04241148c0f08ca06548cb8bbb0456086c33d41ab95ca08a40ca82c303562eea0cacae511922b941148c0f11121ddc60a822915ca0f2c0ca47778452303c5728a651e962f32114c86f00da12d41e5822919f60f2c57281390f7913ee25688b685ff1bec17f44e782b2139a0d5d237035508ae1618872836f13ec1154037806e06da3adc75b1fa5134e3aa84d28dcf17744b345a58306218a1dac047076916762be9282880f1b9c2d243758a0e16721a0c341080d0c861a08320864f0d04193432386820c8a04ac37501290db61b6809486df0dbc04a431b863602521f9c3f301290d7e1af809486c30d8404a43138626025218bc31701290d561aa809486a70d4c04a457f8afe02522b6c56d01290c6618c8094862b0c5404a45798af202521b3c36701290d961b2809486d70dac04a435d86ba02521b4c369012901f603e80948107020c04a446f88de025219cc33901290cde19b809488f711ec04a469580721a52114c22902a612d457288d70d8e1dda46bc06d182908a605a8a6500da2f345728229182919ee3d08465021609cc93a43cb90de0f2c39683c714ca1ca45728175087e235c8fa867a91af05e4607467b8212303c63e8c95094a252221fc0bb049d0f2e8b4865d0cf61a2c34083cb181e10fc10f8ae50eef04e45fb443f89de171c10f86dd15ca287c67082490b0e02d42dd8a6519d22d24084843e87971b748ee821f15ca30543a4846309762174415967717765a1c2f583cb133616ea1e5c3cb180109261248f588d7301243e246278c121d32300c8990c31162622495c887071ddc0fc430187060c022c0c58101290ff61fe809483bf006c35c41c788e610440c98191042a18042c485870c4e21f426e81c706760ccc0ef963b2151077e10a81910666077c10148818cba26da27cc3ef09f10fde1fb8094878f21bc572895b0e5206566078881177625d404a896b11ae10a44cd83c70b02114408a89772ade06543a5912092eb10a49fd885901a641fc8d9814312d64fec42d856319121b1c0c8822f18f922062148c0f0356305c6048881179925ae0aa893692b730546078ae500ea17964cd85e49293118c25d885901a645d45e648f99c6223e473b49459cea38bc06a8dda90a7214c781422192b6010c11092bb04790886110804325d644c4345935484430884975915c86e30dc404a896b1b8d120e1d989d6876b0ed4898440f9c66366c71b83f186e225220d5c2cf1da21aa43aa88eb044e466c3a6859f035641dc24140f587e20252043c161081e152c04380f501e604f23e0cda7098e36923bbc7771ba50b660648843244a1f0441e82d90f062512323cb3f139a0f22321c0bb065d11f623e80948b432144321445d8b42191c22e40039dc63cac7938ed300063af2306cf291e5618347714971845a08d24b7c153055d04fe09f904c92db0dc470080948187030c04a433381020cca4b5cfd7068e3f6a4b2c9651ba525a6214874c92cf4e4c0b049659cde0354712495d85a21c9a1b9c3730129256e88792eb22412566374815322452396472809492ab1ba400449538416147449c49518b760fa2298c5312845253e9aa874c84df0dc41378094929b45640c646fd840a205c37e84a092930d1c04a42f9a106216c40a88cd060a197417c419580520654ab742ff8d8e064417f4565822e15542b28160928f08cc3844941800235cc1438d62927b4bac04a493b822e00a249cc20b2bfe080a49bc99b2736152c13549358df61b1c3a5956f0932066443e80289267266c498d19102c62d6c495c1170a95249eadb809480ff01fc04a4925932e17ca43fc6d30cc6104a2a0c6ad032208f432e887f119a0c242af443ba9fe17ac2a0843a866b0cd404a492388e64e94292491d85a2094a48ccf1d012911d623a80948d2713bc2d389b70cba1cb44a482e10d261ffc4b8916491d3479c04a42e588e6104408c86a911d2103c43e82e50add14de6bf85368ab72584068425389de26dc28e872d2b2e094c95544838b42156a1d8c48f09064b3483f4005800a0ec2330c0050cc10ad600282b4840f0014103459b800a166a48bc00523591abe00286ae859b001416640e9800a03a2177c00505dd093e002824e922b001453945ed800a17b217ac00505e9244e00289268d93001436443dd800a0f72488c0052499173600285cc8c530014314412d800a04b2484c00513c1241e00289ce9207001448a4901800a244247ec00512cd23ee002891291ef00144ec4175800a05d247ac005194923c60028b1291df001465548ed800a30ba470c005194d237e0028cb291bb) (q (ReplayFast.packedGroup 6 0xc0c11c832b06dd01ee20f82bd0d26065201fca57007e02d45e5405985a203443648e74807f12d452b88b3017200fc03d8059033101ee52b80b9007e266c037807b0bde02042aa8087178a02ec09bc08100f615ba043d3fb10ba495409b899b08fe021c5e4413788c22334182865d06a215343b4403f807e266c09b811b02ce086c841885b0ac601ec2f7808100521d2c41782d282cf00fc4cd811b02c601ec2a5413788e659a44659511007e266c08c811b0bde17ec3a5801e807f12d4459801b09160bc44c7816302ba00fc0a786aa8173295c05c84b51166006c0b3848b026d059e3398167056a04dc17f88cd08fa498a17fc2d30bba0cc42bd864285a731fc03a8b02856b04dc0b392490437322c03a8b0682cf22cc0b3821b191a322c4448b0682cf0ad44599263026e11f40b382d3032a083c5e784a311124ce49658b030b4e0c0c32142d38832064410a8684856b420c42d856324c620bc23e40b994ae12d405c88b2822b0454495422582ea057210dc47324c5079e23f926283331ee400d8aea82db148c193406b8672115202ccbcb00b210a405c806b231a05b205cc47f0036498c5d6406b97960164214813302da01ac5e580590852266c23f86a10236066416f887d0172020c2b740b98d4211fc22a8bcb27f60cfc42d853d0a8615242b187690172197415e868318ee1e5c641419980de02ac2a5807d03de4fec2e588651ac6357c3c1894280d72f2c02c8429133611fc035803f016605b4350811b108a00a402f81ef171a180c2c4416d80362f2c60f8c23110e216c2b18191045e17ba035c06f17960164214847f00360b7c0358c1f1846221c22c885d24aa55140a1c32b24fa0cd2035c47f0d4201bc5e5805908521154195833508c24fec42e925506962f241828bc480b3266c23f80bb03321b1c37c95d102321a84931852d093201ac41f88a50086193c197401b82da006c11f878517a1006e02c8bcb003611cc91a89c702ce248a00dcbcb0036079c16182b90fd2086c4e289c31916116484194250762216442d8143028a034c40a81610d8e491c0558c7f0616171210dc059179608fc03a815d02c61be440041e797962c3458384632106217441586732ced066e20f819482db016411f816d01761b1c0a18199064a2f2c0cd82c3044a5094645419b8dde2c3438181e683331b1c0a780bb0852266c23f89352ade114c34d869f0332066c9b6864f0ade190c193807c82db006c02c8121179605b4378821b08520ad44d889ad17e62c0c841886d0ee60b0c42c803b284a034c0a28807248d0ad602c85b304b32abc0ca421b9796006c0b686f102de2f3a0b6cbcb02da086c63f82251605086e0b68bcb094e10a45f98b0321060b0c42d942522ee05f624890810e5505b65e584a700b2221c42c885b10be034c40a9177244605b435684290ce61bcc248848d0da61b5483f839d160e243c4858305061211645578195041e047c30d852b174905b63398bcb110e216c8bb885901a6129c0b786f3092241fc5864059979601640b6817d150e2224516417d80b205b447388e3179610a454084592106216c42f856324461a740be8195041e096453e887f023e16cc10d861b0cba14ac3b984130a8214144134259847e0bfa0cec0ab0add05f60b684290e622a045e5821525c215f42ce81910cba11ec2d0877305a6497a0b6c05917961ddc33d806f10d22f2c02c8273021611943c9867b0eee18243d088590fae21744158bcf0d3205bc35d865d0cca1d0410e86c504b101660ce8a8917961ddc304810b04e61e4c15a8c9900b232342378427236a0c4c32e816c80b31a6408582730f261194257840b210605f442c885d0fae212441596770d7619a4297855d10e244943e780592316096215acbcb0f260aae23d859c833b107c5e5877714ad05f622c817c82db2f2c08582730f2611bc977816f10ba221c640401b9796006c0b68a2d0eee107c5e5801b02da28b43bb8465056a2c3413c8b0f03ce480c33d865d10b2217403787d710561aec2a68b0d0d3228b40858741043a067412c416d80360ad45e589ff02da2a1a0f3cb0d02de2c3a00dc1e708e60ad411f899b064a50d400d914d0fea02cc49d401b88e6266c8f6867d2cd20aac11a956f0bf2006c04342ab88e647b411984250a4a04cc155442588e650d4a88807d069302ec00f43259796266c8f6865d08e608fc0b08143029e55bca2a856f022e453403e846127f6216442e80d3105641fcb3b8b0c856b10a40f342698b3a06520f3c1e7179209d4139823f1796128c134908310b645dc4cd832510820b0c1a482b5145a0594395892f16050c96139827513360654192819504ea266c13485b71796116413a823f161a0ad464c94250e561244312432581d22a1a134cbcb094608fc20f8785032a0ad442041e79796079c134845927d62c3c5e584a3083e10940ca4269847e2c1c646816d0f0a322a0f3c963064a2f245e584a7084a4624a728a57041a0af40ca8bcb148e079c2f1826883cf08fc0f343259796129c2128195064a2c1c44485b719150c965e5845921064fac42e8aaf10560c94586456b823614fc0c8854b0411159e3ff877f250106de0c8856b023615f40e481a90a96080c1058599036e188222fc2150329059623f939b05fe1b1c2b3926282530cdc1b6400d97960b0c107827305c2) (ReplayFast.packedGroup 6 0x19ac760406b9e2a145428b81b680a73cbc001c0531da63c340cf80031dc620840c88ebd01363c84029818d0f5a3b4c04c8ec5037606e4035400383223af404d8f2100a606343d6910902d63b4c786820d040a080c0ed82210d5a02ec123819f1e2e44dc795800301320aa4a708ce51d8a3bcc141910c8443064475e809b1e4206343d987ef02d606541108f270c1e3cac0298ed31e1a44f489b424783223af404d8f210a2600f41238f0c8443076c0c88053041a080c102816b1d7a026c7908513007a3c3405d8221048f1bbc15d42218a2a1d349ee864b05fd076e0b5820f032905ae0c88ebd01363c840298ed30c120854102818d0f5a21340b58f271e5e187c795858f0a5617c20b5c19100a60854102862f1e5d026e0c8805302d6076c123809b0441091e10283b9040508860ca80530322076c1c8816b0a9a3af4769820d038a06ec6d88ec5005e1f0c36787ad0f6a02643ba805701c21e0c30041db8322014c0ed820502d63af47998db1005e3ca428690750f5a44248928ed31e1a06ec77e8ec510ea026441041db82d614640c8805303b618cc1018047003e15fa0edc16b1e6636c428c805303223af47698f0d044207fc702808f03760fac76287ad0f661d8c88487ef1e56076c1439136844305ac7998db10a32014c0c88ebd1e1a080c1f5804722861ecc995801f083217a43f7912b0ada3cbc3a686ef0e020ae479682d30a2219bc0c2864d09f905ae02981911d7a3c9c28382471dc6081410191430a3e0ee4023801f2852062c7978f2b0f66187ca43912b0442515c0b54247848e058a0b5cf2f08de10640c88ebd1e4e141c37785c70e0205ac79683370cde193426e41db83b60ae42c286ef0bbd091e10a81ff1e520654793860b1e5644dc0298ed31e1a067e15e8287013f58d4006409b8c7a3cba035cf271b620fc4790405382c6027c03593f71e5207d475e80531e1a026c0f893f703ea47d4192406b813e07c477193f71e5207d475e80ab1e1a067c19282d71e2e3cbc14d8ef325921ecc3c68e91007203b408085610e2e01aa0cfc05303e23b8c0fa8ebd27ee3ca4286809f171636c485b949e813f02ec0f88ee327ee3ca40fa8ebd0a1a014c786860d29520a0c89b82d7171636c4a4f87b30fde22c42d982b681374b2404f87b30b0a1fbc87c8b7a80a707c404d8e511dc61e7c0fa93f71d7a3ca496487ad0f5e44943e5834b1d8a014ca5c819f1e563bf412182471de622e478b434b9e1a06f477e88ff0eb10d16029853080d7183403583318afe0652192c00d1e1a3af479482b10a1a4b243db88850b7216143ea42ff88ea132a169ced305123bca155c8eb00190a9ea5483e0836f3cec3788f3c8227458ca70406b88f219140ca403f89aa0a9c006c00d017601ac192400d801a2f1200dc6a10b3a111cac180e8801b01ac45981131796006c0db800d0b0211ec88f8681085226d40ca865d007e1194a31885f244621640698bd117924b0c20985eb09221b4433087f0836f0aac006401b80362eb2089c03f116611a40358bcb036e044c0ca820f023e01dc1a180af0d860e4410c83310aae048416981751b6206e40df8ec518ca3af2169c1751dc5044e0068113042a0cc42a6803f08d2006c006946310b6158c2148191242a08bc16941b78036003417f8195042a1cf461589c7036d0bfe03588b3007e2f2c1078077068602ac17f4331807e01dc23488b30662083c1a2806b1796518c1a1885d07364d321a2c20f007e11a40068d4f02250cc60068113032a0854006857d007e01dc234801b28c6217492a835106060c1490a950d05a706dc611411380da2f2a00dc06b003622ca035c06d001b00fc459833100d6006c25a8113001a0652089c03f116601ac00d833105a604b41fd96930436044c63b406b80d62eb2198c06b15d622cc00d833100d6243448e8b0e866300fc45982d304f20cc41a2801b0d320fec10d8b030fb601dc583956325f90d160358aea866301ac575819505a622cc01f801b041e510423a8331160e4bbc23391b5084e20b4461843516050cc623586670f2a2802169cb0d116601ac61482d3116600fc0358c2904e6006cb498c85244a086a169c195003612d4006803e80d72f3c45982d3032a107c0358bcb15b222245e8432f866a0fcc8db432b893a0892035c06b06550b4e03582d3065712d456c813917890b4e56c803f024222cc5e5827900d6042403a8163015602dc10787930d2e2f144b180bf01920d0c1128bc700de155419a858c80d70b4c5e583fb032a228c0358bd0864b00fc17fc121049d0b4e25a803f024210fa10dc73707fa23a20b5c36d044202520b3c3f711d101ae459803f024201ac4868b0d0c5605ac10782d301761d2c0b0849d029e086c2ac80770c36059c44b421b88ea0fdc1de821b062e00a2169c20f007e048430486ef0e9a05d47768f3b056b07fc0b1406b80d61be20b5c5b3178a02ec0b1803f116602ec2d3812100d605d44b08b0502d60fdc4b3406b807e04840ba803f116601ac40e8bce80d711d41fb806a84731aa4414421b8d52007408e833908aa105424a83bf0c9e01fc2b6809480d71aa4377874b0436179c05d816105be4cf40a7831700521754035421b8626109a0ccc3850355059e0ee881f16e502e62559350810f010c19140818cce102c34c908725fa1d4c455806f068a))))) (q (q (q (ReplayFast.packedGroup 6 0xb60ca820f001a51841a480d1236a00b438082b1034e39220afc1e506ba00ac26682f107fa065407a83f706be06440af81e3902e1224105885105da054c38788930769057e0f2835d005613341fe80f507ee0d7c0f1844b0822125c24c815f076a58cc4f982ed13ea08e2136c2b1117908e60ca82390546069c4e685b304d9078e0f2802b07fa0d740ca80f507ee0d7c1a98191052a0a8c0f183b309de069a1d9c2b1063b47d400642a381a21cca14ac4cd05e213c427985af0e2e00dc389870f0412115425082eb0bf200fa11cc0d1032a08543998e4d0e2e00dc727819f1c8d085656f80c917e1078e78784910111077e8a68115091500ae0f281e306260d840c8835f03a2085420290a7039a08e418d831908220d4c1ae802b093a053c2aa844122de01a422a865312a100ae0f281e306c20644015831b03be089211cc19103ca0d8401581e30636093c0efc239041205840c1815103be155211cc99b022a45320f1c1e30e5508060b8820883c7148c1da81e305be08e20f1c1910056148c1da8209030608040f2835306c20d742cf81e302c605d414a8405226245845d54295862e122a11cc1910056148c1da820904020a5427686550ca60a8c11c81ed0022054489889a30e4d0a8e29183b504d50a560c8802b0a460ed4104820103ca0d7c1a98361052a060c2c382a30b462dec0f6895102a21b1c20242a3a75a16940e642958a460ed413582398a460ed40c882390e2a07941af835306c20d7416882df04cf115413381cc8473064401582090306148c0f2835f06a60d841ae82950b4612dc00880a105f608e214ac191005608240c1852303ca0d7c1a9836106ba078415182950b0e480417d845529120732100c02b03220ed410040979cba36f406a8e0c80570c7401580970a3e0ed40f283f3076645bc3808968863b025c0f2802b07e60ecc28f819105be0c741e883d702c605d41ee800b0e86545449c43ddaba2058422981510e0247b4065800f09050c7612780970a3e079401583b306a60c7432d91ed0b7e120a04bc1e506c20d7404b91430906003c00880cb2ba2058c1358175059a498c16888f8812f079401583f30766147c1a9835d012e0c7491a85de863b164c5d54097812e079418d836106be06440e681ff00ca06042b7409783ca0c6c208802b07e60ecc28f835f06c20d740c88097063a0f440e58441029e446c44986ff23690c76208935b02b248d488d409783ca0d840c8821704d61d0a015c3b303ca0d8420286390c6a128c241841103ca0d841d984050c7218d428f835f06a60d740c883dd012e00ac18e4097832207941ae836106a60d7c28f83b3080a18e431a83dd012e033c03281ca87bb4d6c10b84e709621154a2b83dc8963170c2c387190509128e0078011008e033c10b40d99dbe36bc06c8e4e87bb04540ba4349840a450c1014341a08a412430590468423147c10841e5850207941a0834909460f740a9826b0646148c8f682248947064425583210b9e082a1eec34903ca06441ee832309c6173c3ea43dd86920d040f2819104160c7428f85c30c6a007c0218b7b042d0e9e0c884ab096208221a4c21503c90d060f28191042a18da19fc49f02a60f720f2c281068208641d980bb04d6079217dcd0b1a06035468841e5832202ec10482fb030602ec02181370dc2016c0ba81e485f7064405d8209030602ec16f81632ba21d2c0b881750fe6138c17d8327001e032c9b78443089e498c4ae42fb88e60bec245428183220a0428f83b30646007c1908011002a11b4abd826b2ba2131ca30831d004e0aeca4383dd0e450aee33f860504910a061408523064609ac14085230646058c263816102a2574416f819104121fcc33083dd03da13ac19f800f0086032c15d433f8a460c9c00f83fb032a1a1c32590471886182c4fe4323808e0d22140c1912ac212ac104828105e250fc37681ed09c60c9a140c4c70322558425582090502054c0f086e90e6a0c9c19184e1074e0fec1f686070a8d0a06263870b0986082425883fb07da156c0ca84b70032004419384e10a320bb419f90730502436425186a92c7a08dc12f90f68947134416886c91cee128c0d344b78306424c26981ed05a2138c33844b186460c8400894c68957011c05d832289471bc4823416d8d1a05b2110c56d044112463058f12891b12dc0ca423985a2055c2c68239266615c486c41e583ca26a2245c9930add10b61f9819486a31cdc0ca434d869a10b41a842cf859e003223cd5150019102620486a688cf0ac4a70446187fa065222ec29d12ca251414382dc88a722743a642a78b460a9a149c50701f90a160c2818321e200341498453050e0a147ce4453830a060c878800d0c820a4a228c063019510d623a846d064d10967408e7d0c1639fa211d37506e50ec604183b0883f11440998094834317bc0d0441983e207ec07f44138e7e00321f8d4f108b90f8623a833504510ee6b498194876301f4014438f89920e3c23a43558b0212c21a5c47d02790cde23e85ef02790c9610788dc85ff3df40f742d791ba0ac460242d380ee208c15887ba809712641688475032204ac4cd826104ba0ce40e6855506aa012a15dc66107ba23e215bc21507de108c68042a99cea3d5c7d587c31f0d091e2a1833e84430cdc04a41db85061d0a0dbc191040505ae20280528137) (q (ReplayFast.packedGroup 6 0xd4e4af800c868f4c1c0064341934a0032192c6fb00190c562fb800c85f743c4006424d832a093400642e38c52003216eccd103290b5e3048ab085a318249ee42cb85061fca15bc60914f50ad614185a2855f1824b0e42a38c123a8a0aac15500190a86951800c848750fc0064241a32e003211cd2d3032908c643b800c844f1d54006421f85064512103c609251507e6141909283db1b8c00641738dd200320afc7310329054e31d8194823b15f40ca40cd850607b204bc6330329024e157800c80bb054c0064041844e003200cc28305a1004e016823907ee02d404980190082004c2e483870781010601685db0c85006600e80150dc1004e11c83f701260fec0ca80cd003206fc0e280130986090c1c882068027024c11c8019038a06fc06680970082004c46586fb02be552a020c23907ee02d40498019038a06fc0668097005a0e44370804103e6161c120806900ba105400086911a62342c1ba80fc8083024c11c83f7016a00b41e0849502390066066823907ee0fb405a8093017a0884020811d012608e41fb80b50dc20064261943f032205ca08ec58700d101060208230819b08e42638162817b016c94286e08127024c04bc239005a087c2ee84c71df5024e016864304720fb40c880bd01a202d41fb802d0722025c10b811d01b607cc066800d053637f473d80931cc5033605e823907da034417d8958817b08e41f6802d098e13043978efb05e212642ed85c903f203347be80bc83f308e4263943f001a00b477d85a703220fec0ca80b507da0fdc41981f9041a07cc14d839105ae0a8423480771036368c6d080ef1b290a8641182b114d10a6e3df81a700ee0ac416b837f0f49047608e8382846305c411842398472093a121c02d048509ae03f858c84873beca1f82f128c108e64cd802d2a22190c2ee8165032259c2110cd0b1a22035c6ac42079e6a3b0476b80ef1c0d08067878edd0c1e3c4a0f1cfd91b920d1c7f241e18582208a0d9c1530b5106060f0800c824b0bb4279853b05960fbc0d940ff892a0ef2075c47506dd023629d870f0e360a142b84005800a02ec05a8391005a03ac05f83af0f7e01dc07f8db91b3600d4046967d016103fe00280b500861b8401680bb02ce064407f851f040103fe00e804303c60c9a025c04b016a1efc50889cd071e592c0e28fe281d7065400280bb016a12d40168207030203fc9858125043e0c9c068804301d639ba0c0c01d0302008c00a818301961b847308dfb1d02397c3b18da4840f147c28c855b084903fe016816700ce03fc26286ed0869019e1d791db0892019c19d80cb09ba1b941db41678176172421940ff8176034401680051cde02d425a819102ce010c6d2817104d603fc169800c82cf03447378d0f016a12d4373858700d203ae6d282d300e709ac006406983de1b82002c0bb032a0e440168573086e0344002861100d2399474087c10c1e0d9473e4069805a034430881910096371c70b8f4706ca023401a80eb1fb5012e192820f00d100866aa8d0f01ae3422002c3130322008407f800500da179a002c1910176008410483ad005a10dc068800502ce11d418b80730442193c20a84e502a6012a010c3170176060c010807380fe15ba010c0bb005a10dc068800503e60efc2d1829b070e4e4c89d8183062a11d418b80b50ade00b411080d1067202542c683f1037600846d28dcb1b9a37043df89cd04f2090c103402181a200b40c882e3047214d40398e5b00421d1473f40738f7e03540398e0b07fe38e2002c0bb005a00140f98966800b0c5423a8317017600b40c882a1037201fc2b781851da2001415442a18442117400690f10aa60ab214ac32302c1099e0ba805284c70b8c16e82390bc202440478dfa8473397c06a8e10845b192424642118822161c67841e588da11cc0ba41e38b0e01720afc4772add0366208914305bd01a606487a4806f01a413187dc805b079401583fd032a03d41af8361005a131c068815f006e10446c782fb1b160ed430582ed1b2100de06c81e506be0d4c1b0835d032200dc168891104cd00de015819103ca0d841af83f707fa03d401684c701b2057c277819510121074374820912de068c01b8857045a152c02681e30c16403c7b48df1024e0a820f1d0691bea3dacacd85070d29057e06c81e5005603d401680d1098e0ff41fb836106ba06440af81e3042e084413589110dba0adc38f42118a3e084419f911a81b3079401580f5005a034426383fd07ee0d7c1b0835d0322036428f815f03c623e410b82390d921aa48f095f084731a240a9964083c7450c0ac84e7236a1bfc4c6415f8822450c17d40d981b2112c24b872081b313bc14280d1032a036417681e3001a057c73b8215034e09b42f641e382a62de20afc2cd0ae215140e6411d8a7239ca06cc341213258f4364403781a241bc74582150b66069a016c0d9005a07941ae802b099a0bc407a83fd07ee0d7c1a98191023a057c176803704120ed4208829482bf06542f682a2823b078c0ca40d983ca0d7401584cd05e20ff407a83f706a60d840c894390472518415a83490822057c24f91b50e0208444258525023a198406c411d823a4b9206cc0d105a203620afc4110dfa2632016c1e506ba00ac26682f101ea0ff41fb83610322057ca1c8239056a00b211cc153287e450c20895151319) (ReplayFast.packedGroup 6 0x2cd404390ae80c7012c11c83b9180600141dc84b50e0d0186002804b047202d41dc84b5146a11c454e404b816a0ee425a806300ce012c51a813900da2ab2025c06300c2118405a83b900ee022c0cd835100da2ce459b804b044e1aa40ad82b1166a35b46ec846d119601a2025c3b900c6022c0368b3703362ce4230807715e61f940258b34811701b403184b500ce04e41dc8c0280cf001403183b917e1018e002806108c202d40318067146601dc0cd835100da2ccc598808b17e6056c3f2822715e1022e025846080cf018c23080b500da019c51e819b147e116c0258a3680cf01b4031806108c20ee403b806704f2012c323406788c2012c230807700c60ee4acc806703362d040d383c880cf019c030808585620902033c46100da018c0cd806715f62bf4025845b15e9019e230807700c2018c139810b087a0c0c182955f15c1018e230832d00c212d40648063113e04e416c883d0f561704923806d016a093453b4063800a02d452e800500da11841d48bf880c3001423080b50772018447888f511760ea403688ee80c30ee425a806111b604e403688de80c3118403088430f4901860028461016a12d441e87ab0f06018c030806d05dd018603b899500c1018e41c925508c20cb405a86f508d201dc1ea90d71e721f4a030d3df015601ca02bc45f06620682025c46d0502109a021c1d10392017c3704023800a1e3a010c013102100760028ce300ea2cca009c00511c204e435e4005810a008400980bb000a008401180bb003a004c1c8822d048a38f482e819103e63d9c1498fb880471064313843f13360592010c021004602ec12780bb133604da011c191004602ec0098f67003a0e4471e905d0a0e03f47dc859f02e1008e0c880210832189c38b80bb003a004c0b38171064a058c127847f03ce0eb49b68063083d00860118021017606441d38545003a0732010c0bb00260084021933c8043008c05d801d00260084208930b0bd211b438981ef00960c4c1e1812907dd012e12380608043004c00e8021004602ec1e183ef0a86135420e82ed0b92161c1de849d01fe015c397806100963a0a030c187098a01a2010c02305da107405d8013032210d419383a7099213ac387802100c20bfc33a4061882e01fc014402180ae02ec0098389077e0edc24c81cf03e6008202bc0d10047015c011801301760e141de804300c2066405a86e08047004c05d8385077a015c02189610bb610d403084c90196008c0a8870f0b76105489f40578c0a02ec4b0805703e6022c033809e8117004c38b84cf0992002c5be4067817602d44b0805703e6022c0098067053a01dc0f08a28811700740098475078d019e00980bb032200744a2806307be11d404a4063817600740098391207a38bc7d580ef1ead015e05d819112c2176c164864f0ae210540d99218806705cc02e83f10d45007601981c50176004c02b8965003a034202bc0bb00ae00cc192801301161e640f9801d075e1c5c22e401d802602ec3cc8515070a0ef404b81670d8e12640a880cb001e0074031833d0b0e019c29d8362811703440098167064a025c019820d00ae02ec045808d0aee1afc24289250ba606440dd84290b7e08dc1938659031202941e1408d8832004c31383fd096a0a6c06882d31b49022e2c080570832025c3138475002602ec192808d070a10dc0cc8335054e0ef438987170e1e0c4c18b89412432179c045408d80ae106404b86270176004c0928005800a4cf2045ccf10aa9015e192801303223d9c1c880bb02ce38f401a87510f6a1dd402b80b11f72022c0664033811a00cc00980bb05921dac02d8674811b00cc00980bb1c7a3f8c00983c4806702ec0db80bb0592133428a8097064a004c0fb8195077a00cc0028169011a1122019c263099a025c19284190c4e1afc05d8013053e1844009803284c7004c05d8195077a0c0c26685a7012e153420c806f06ca51f41a692551122184c2f580050852189a0cac2b50649025e19281950026025c0c880bb04120ad41df419581760652042c0130109062600981c5024a098c0c4441980261774268841912cd135623a836c89a31774266c0bb114d004e05d80128997160419c8372801b25540064195915206521d3c60909f104963048124800b1824002428385060e9a260c609282d006e00d81948433182410c40278c12009a25bc9710019086e10d8194854f0a0c15341c7832a071c00644058c121012258c6090f79128e141891c82d718240b5432f865e0652250c6090c9501661418058893f25bc006443b8876065224bc60912a50be617c800c89230a0ca30448d926e0032244c609129d02160428194818f0654063800c86670ccc00640078c12001a0d7c283035d120e141877088ef0a0c3b044538c12212a225c2830cc1112614185a885db182417644338a12003220ec60909e10ffe3c3800c87fb182435742ad855a00321f7c60907dd0fee8ff800c87ef1d1c00643f38d4a00321f8c41d001906b60ca81ad00190b3614182cc85e70bcc00643ed932206521eec19505061faa0c9c19303290f5e3e3800c81d303a40ca43d189b206521e0c60911e5029614180a4876b18244c643b38c12244a1b1c60906c50eb614186c8871f1824afa4387850624421c1c28329510dfe304911a86eb0a0cab743618c1233921aec2830b99))) (q (ReplayFast.packedGroup 6 0x14553409d800a28ca045c619002d021630d801680e30014458405b800a2cca020c045002e0014038820f00ee016c0208b3280b7005c2358279041e016a03bc005176501c6022812102ea019c02582e70639019e0028bf480b74a5c15e86928097001456f4045800a2fe200dc005001e33c402d801a80870c1c00b40418fbe090200dc4110451005e0218005010a005c090804b02ea1cac32e801b008223c43e988cd00a610b403380050036010447887d300e2022c15e8017010a048402581750e561974436816301562334029842d11b64ffc2328077288e216491687d701ba2e7ca0a92b90246049c02284390482096c3ec4071800a01dc00d804111e2005c0428121009605d4395865d0fa621b40b180ab119a014c21688db27fe16b41bd8773061203e407b840b12062404232944710b248b442d84a7095e1b5c28092ad0d6a053404e80dd282a4ae4038853308721944953409d800a005c042872b0cba006c02087d311e22334090804b02ea014c21680668083021400b846500ee511c42c80d3003601040a489950dae16d406088af0e5619740428077094e005c232944710b645dc37984af0ee6135c285858b07260c02020c005010a005c2328077288e2164069872b0cba006c02082bd0d063324a7c8835028e146c062809d1162005c042872b0cba1dcc17b886d0242012c0ba801b119a014c159842d0fda241c1a740418082027600d88ae8083001417d8085002e119403b944710ba20ac090804b02ea006ca9484330082022c476929b035a23ba045c017010a1cac32e8121009605d44369529086608cc1eb816301561dcc17d88cd0612014c2a5842d01a2019c0268e4501ba1a547254077802e04840258175010a1cac32e801b01de221c045885900a6034c0cd88bf119a10b403b831c8117006c04588b4812f11bc21340858036012c042408b8d1a1caa042c8f701d2008203bc01b002e1cec4ca88ce80cf17b400dc19b0035018e78088531dfd006e00d80438086266c002815d029e127418e83dd0096005c090824f016e064422f8053005a109c215844308de19f403b85cb00c62e2c4a840639b6a054c16e84410395010e0258017024205d200dc067010a018c00d804318bd006e002808b00c6019c00d801708ca1d2425d885901a6048402581751696014c0849175012d022e042806300ce012c62d801b19f1021603180850096304a042c085002e042c139879308f609a2042c06300ce3062031c067008602c4021806700c6302c00b810b04e61e4c090804b06562b9c19788d11805018e042804384d211ec08e80170242117c0c88063242a010c1058203018e00442484085810a019c5de4085810a022c033809d0163012c608409d8116005c033824102f22b9a045c0170242012c0ba815f1e29019e03386ad08be1a3a033c00500de005c13c846b0d5a012c03386310e9212ec04e885d168220ac045927680cf005c037827900ce1e8442e882b238a1ec4045c67313c5019e00280170242012c0ba805500de1ab40e1815b0fca090457b402b88f601fc19c84cb00560252031c45f016e064402140578ce6233200bc063002e0964045804b15c5007606581aa802f018c0648259033602c403380ef110e216442d80d30ac600748d9801713360b9407e4017800a221c42d856313420e9400b805718a90076077888710b6158c12c819b003a03f602b8c0c81df00140cd8bfa8193018c058806701920014444825917f1032603180670162222412c888710b6158c064823107e22cf43418c03038e015c60540c990b645dc42c87e701a6222425381490582153c8ba91b305621b5c4d99198817b017403981ed07fe01040fa8092817700145fd40b184b202c42318067017602f415886730a0102f600280b108c6019c05e91ed249219744968b33110e2174415967705ca2bf205ec00508c61d2425d885b0ac6066c5998057168102ee05d80bc80af20bc02b40bd83362ba200ec05d082254440ae816124920c0c00e80ab110e216c40a907d001b0de400640bb816208c405d8067017a19cc0b740bd800a2bc457a92e700ad02ee02e951108e659a414a80568163066c058805d0482015c0c881932a960a54a8840b183362d2c0028b3100ce0296443885b22ee129433991988117001402583ba80cf012c03382590041021e00282970505019e03382590281019e00288b1000a019c231808b0e9212ec42d8563115e066c04388b4812f012c0cd82e2811b11f488e408b800a01d447e801680cf019c0cd873a80cf019c3ec808b11f60b92033c00511f6022c00b91ed0cba54440c8806710ba20ac11f82591032118c34c86b30a9a0f4422f813303a1022e002806710b6158c47887d304b22064043c10f00ad019e002888711e1018e4118a29000a019c031817307e2066c52e8a691112299c1f6843b14bd019e0258a6280c7066c0258a6310460184534804b02ea014c443802d10b645dc36b82b10a4e34747858a29072620da030c00514b9012e05a804b00c20d441dc80d10f7e3a0a030c06100c6032402580b50772086c1a880771bda02f47414063800a012c11c806311e22cc40cd821b06a22ccc03b930b20562fcc15887e5049a2bc2031c0050096086c1a88077261637b404390af15c10186002804b077201840318b29043601dc1a8930b1bda) (q (ReplayFast.packedGroup 6 0x51ac42e882b10b645dc23186ef018e059c3d28189023e17ac0f086f32cee1b44b438ad683c32b9c23186ef018e1e940b3818905de153408f85eb0cba0c1c808900d03c200b40d281fd2ce1071e0b3888710be488c07785eb10b6158c40a84ad173e0e8c3d480bf06f208aa0dec167062106968d59535043211ba0d0c33501ea135206dc16709f5035e7418f671f721f0c7c84097843200b404b40a78a3a07bc2088296813303d41d540838432020a032c51d02c900d610285a71f323d24055806f1ef21f0c06f80350f064b7c44c87ad013203ba01ac0ab1fca071c7ec806f1e9206f40428f79112e0ba4240402783e61534116802d1fb207dc7a485071fd214ac9fb8e1b006a3f4c6ac802700ca3de41bb87ad0f661ed43db91250fde203c42794b91cce0944050829f08f20c7c7f582b900d2294c0f14069861e199c2af402783e63f4c0fb8f490a9a08b46ac93f701ae004405080a71cce085c01383e90886113c19a8219016a01a206bd3f724d607dc0f993f70922356423c831f07f501962a681f3045a356406b825100ca0a7c0d88479046d035e2a681f3045a4fdc733821701b6009c3ae95dc804f009c06b834e81b707cc9fb8e1b006a085caee82370dde068206bc0d7017e4fdc0fb81f30442386c7f480350a56036c18f86ff0dde43640d0c50728fe068206dc5070a9a3bac0d287b7109e1f8c2af40d7805a035c06d820103e64fdc05f822718c2088410b8f790986017c0c992b307a603d4269950900221b82113c21918c2085c2f78174840300d41a241f58e36055c86c825a81b700b406b93f703e6386a06bc0bf27ee07cc0c480d701b6318471a818d0f5a1ecc89287e1295a384c2a295dd00e208fc71087a51b2609f20d0c4910571067619a84d4829b03d419641118a3e07d40d683aa81ff1cb419382bd01870a1412940bb9fc63d9c6f681bb11423e42058cfc9104a3f3a041c34f005a0cd4061407b866a0d3a02dcf590492169c020c5eb01dd00ce002818900660af415f82c315ce09d434c85d70cba0bec36e83f30e1206042d385d90e4a17ac0d04033800a221c432880310b6205442c80d3094a062433b8313055e0b8401982b90fda1fa43b6804120fe491c4c1898714ce123c0a28147018a4924039874f181602ac185404185e6221c42d8563147a49240aa80730e562cfc2a580ab0cba0be422c804d068647442104033847e46cc51e924903221cac59f823506ea197446680f3066d001600280330082010c189804480870b0c0254041a4e602ea019c06700da00cc0028189016a010402d80ff013a048c129846b00f500ce00282c3031201b405a8033016205344de80430ae900ce03680b5008213bc39685d902220624ad48032808309cc13a810e8067169c0c480330bd603bc44c8803137a0112002c041000a018405a8066800b01dc05d804100c202f405d81890dba48ec04191ed0e12049416380050b4e1164432885f05de200c91180ef0bd6112c17086b10089020e05d865d2492001605d923b0232266c0c4812505ba0b1c205845910da1dcc42c885b10ca217c0698783244608042f5800508fa04f4037807d010606740724005896a062410c8227015649ac13680e3017e0f94002426d81aa17040254227a052039405f800500de489a100c03b0082062407782db0a16080418680dd00890806257880d101e1e3444185bd0db6162c409814b01f505c60638226826f0524160829480830104100927302e204dc120817900b508060368040802f080400b4245848a005a10ac26d002d0016002821486c30014260801686af00146384351a0ae005a00fc005003d08660028219002d009e00b8005004d0d3e00b800508090ce600284b1002d05ae00b800502d50c8600283208663109400b432f8942005a114c00504510cb600283e0864f1a4c00b4325800a55fa18fc017000a125a18bc489002d0c4e4308016800f001c00b4309802e001422942ed85da005a0e1c00503850c1e3ce80168603001440b42ef9a9e005a173c3ef002d0b1e00282c6823f047c00b42e5800a18c2171c4f5002d0b76002874883d307a400b42db8c46005a16cc00514710b5e0028356834700140d14251800a0942169c005122a005a168c0050782005a14cc299002d0b26b328016856f005c00283b485670ecc00b42af9082005a151d5a5002d0a7600b8005071d0a6e16d8016852f005c002837e852b0c7c00b42938702005a141cba7002d0a06002917e84d300141b0801684c7001444a425b800a16ba12ccb8f002d093600289d6848f4ce400b4239802e001416b4237802e0014168421b881a005a107d23f002d081e002963283eb0adc00b41ef800a0abc00b4025802e001401241e7800a0a8c00b41e1a026005a0e8cfed002d073e961801683971d9c00b41c9a29e005a0e3c0051e6506ce93d8016835b005c00294b0834324fc00b419ba882005a0cccab9002d06568d180168327081c00b4189841e005a0b8c005188d05be2d8801682d316ac00b41678b66005a0b2c0050fa2005a0afc0052261056e0028aa082a7001466e414d800a338a09bc00519bd04a60028af0824b00145f94123800a2cc208ec0051659043e0028aa481ff001448d40fd800a27da07cc615002d03be30b801681d3154400b40dd8ab2005a064c557002d031e31380168163) (ReplayFast.packedGroup 6 0x1bca06dd23b0025033620b854b05bd02e648288c6814f0014712839b2039019e36b8067110d02760099273002601b404e889a814b08642c08082813b004c19c8005015622d40b3888710b6026e33984fa811b221c0024067800a059c252885b10be45dc91186f305c6149a006c00d002601b444d4017a4e6004a006c01324e600340b9805d00ce165c449801702c1019e0068013032e059200bc005094a005c25c885b102a00342d380ab0f2222ba00bc00d002e09a4009847b00871a7403286ca802f019c0b9800d0302127c0098593055611ec11b88b5002e083443d823304c9005e00284b5001a004c2c9888710b645dc40a806702e601742cb889308f6005c0ba83290cba06641818042802f001400684b502c6014c05581ff069e22bc0e3801680cf1604009400d80ba00340ae40218a9a0272006c00d004212d410c80130d3a11ec2c086cc8043001401081b3116900360028021001a026c04680671c71026e01088b5000a0034057888710be488c04681910135027609f86a6813700140b3808904163d84106808510d607aa046c4b5002601ec10c8581012a05d2006c0050042221c42d88150156003418183a100cf059c45a400d800a0084443885b102a1294009950d00ce22bc45a80050156059c1a8827b0019019e00280132a1a02ac443885b0cba1afc3608067119a036c45f4067896a05d4021c5ef084500861fb8013808605040098021009701d418e4021800a050409c80428027019c046801309de0082009c0130282012c021408d80260504021804b000a004c04680ab0b4e019c01089b70cba4b1c2ec83232abe22ba046c0050282010c6c98162809701d401fc4b50095004e0098823000a019c04684b501360504231946310b2034c021807505e2029419a8013029208ec2da82bd017e027418b803f019a167c5d5403f85e200fc203822502c6053c05b81ae813b019c0218141011a01d4052823b057a1b7417885d90b8e124401f81850e4a181429f83ac8137019c046804300261b74166823b10450236052802101031cb44724067800a05040219085000a01ac45a40138282010c05a80670026118c4ef883b000a05040218d930119019e03380050282010c05a8013094a51ac42e92551b2601ac484892303d222fa033c005008602d40098141094a51ac42d8d930dba019c0409249000a010c05a80130282129446a86990ce60962040c005028202d40218d9300261294a35885b0dba019c90788ae80cf001410d84030cba169c18b870480872064002804300ce01ac39d86dd11f602941128499093a020436f872b0cba1a2c34685bb0fa61adc10d81910256097419a836907550206002804300ce1bd40408021094a51ac42e882b10b21f5c3ec8699210e042c13b865d0e8208741d6825680cf00140218021094a51ac42e882b10b6158c035873b08c6029492487d300ce1f6434c81910e56197411786b3066a026a033c00511f6019c339821a80cf046c19a847d2a12019c9314081800a010c010806b0e76020402e86dd11f6492439a80730fa6159405982f906660d2a040c05d0449010e04e804304821f62021c0a5021e03d423a809d103202e439d805d016a1bd413b811d014e0adc02182f51b02020208ec0b50dea206413b80a5021e03d404e80b905a64022087c09d103202d437a824103361f6205cc0b50dea23ec27789b70e5a09242d3865d0b3623942f5827701ba083a04ec005016a206437a809d08da11d402182830436220439d409d800a02d4052881911f61bd404e84ef136e1cb44e985d90cba03d415d821b008502760028819016a1bd423588fb014a1cec16986d7013a010c17a8283017203d419a830305160db204ec005095a109cb3495610cfa0c0c32e85bb0de6231c4618831039202741ce40fd800a0dec0848788814b1e9400280a5096a04e40a040a5800a05ac3d28d93028102761bc80988137153404a407b843201ea04ac47d0bde018203bc005058a252c4434071843224641a7406785be02cc1d84061812a00b41b94055a446073a025c21900a5010e00288d3025a1f4a002c07100860012022c47d0451010e025804300ce026c030815500aa01d4246804480c301540ba804380da0114030809b014a01dc02182410251010e030846b00e206240218a0080ef01c40c4809b048227ac03b4061816a018204dc04b00e20ac404d80b5026e019a04dc06100e2062417e4055809601c404d80550a6e0c7204dc06700da01c418e82b10136062417e812304f2566204dc0fd0136056c036809d01fb026c03880b501fa054c02a811c81fb02d407e89308137026c4998060813b01c404e8055021d026e37784b5018e014c10c802d1e4a064404d40a58cba199cab0812480d7029437780c700d640041588167202206247e681e700e501ae08f806b1821047e052827504f201ac09c811f05b21bbc0638af7032208c4b3882b1012e40aa08fc06b014a04e413a8279042a0b641188af6814b0084035c171014a05040b886d7023e1bbc06384ad02ce51ac42c885b22ee2be43798d93095a059c37780531e76348c896802d046e4eec0358f25072a0cbc7039615004a3b020b8c11f02e201746c9815c82e3050408f84ad02ce221c42c885b01a645dc0b8817d20fd05c60b881e1177905c6377817083c3222408fc4ad15ce)))) (q (q (ReplayFast.packedGroup 6 0x1dfc2a580e5067a01bc2c68018809b001473a8f57207e03040c6839b0f5a38bc88481f129aa3eaa01bc00d000a014c00580bf031212cc01b82c10292170481c8d71202a1e6c3d18399072a0e6c409903f052207cc7d54037801a014c0058037203a3d3c80a82c3009a09bc6e981bb1efe0144a6e818c809b00340028053001640541618f4f203a02fc0c4806f01c63fec3bc877d01a647146c981c5000a00f40c687b30f1a1f8413f8121021216d40ba814503420c1408091a0806f0004006805300160ae43f687e921ea4424015818d20720b54802402b9eb600ac705870d03e221547a1402b800a02b41cd81d51ec207cc7a1402791ca05d2011c0270046032a013c01102a2028c449824c8047003c1268023127a0442012c005000206441058209001602847ab90151c5e40fc06580af25ee0cf43d982a70bf9004e00680010312399472d8e6f00260ae40e287ed144239f2009c0011cde396c6d282b9005e4aa2001c717013d000600680050006059c0008215004e02ac01581892b3a07ec0f88025002600dc04d877a806f00340c480e501c20e341f5402b800a00340138167000208540c48ee71e5207ec0f8802d1d7e3b54791803d245e1eb488494e11182164479b4027800a0034000821500e50096002800302ce3dac2638f608027001400181671f7e131c7db4001800a00343778237000600042f581ad05ce147428f851500da54d4012801301ea06240e78283016a225c5738a6703ba1bdc14c82411779004e001806d2a6a0094009819c804b001400184b515c204e46054013800a0034001806d060a0a0c80e905115ce0ac438b8241167a40e2000c0010a3a000c28f95350a2a148427f84e90026009c0f981ff004a131c01580371eda3d747a28f6f0b1e14ac17b817b009a1f149f690ed0cbe198c6054037800a000ca9a84ff006e1eb43da87b72212203c427804d1f823f0c7d9852b007a01a49f680dd042501360068005009a0ac47169035015a52fa026c00529c207540568e42806f0ddc0c68e348057003400281891c7e3da414d8fbb015a12fca4c4025801a00140c4802b20b6412c7af8fb505360092015c005001a062400180b52a6a059c0158f4f1eb63d8c7a1870d1eca0ac417b858f0a5605eca7080af0f8a0fec3e4880b21da01a43318a6115c22edc161812e805700ac006826f0d4e10242078de90562044ca4c402b837200342df818b0ade1eb40269125221252ac7c78f7f08ce3dd2013c00d000a000c00981890002145428f852109d25684158805d0e6a00dc3d6910900aa538401593f7004e131c70b8fdb1e8e0dc4057856f009a017c2988f76804f009c7f2405580063fa42638fde806f000c01b84c71fae06347a340379fb206347a4402b92fe000a009c00d0006000428f85210dde062400981e727ee568c7708ec91dd23aec158802582260632009c18f0026090a000c00d0dde05942cb85990b2a16140c4801300ba446400081d70f8a43d401280d91aee35540fe818d08ad009600680030dde059402e91190312165c2ca802d005625cc6ac84c7031a090c0128d28805707fc0394013800a00340c482b10396112cade4003801a00140b386ef0006022400980170056153413485850b323f3c14d80851f4207f40eb888f1e9e1f1402481bc8057003400280170026059c00180891f9e408c0f981ff03fa3e847128f4f011e0ddc3d6910903aa07640e5858f00aa231200bc1890019004e006800502ce000c04486ef002605942cb81ad00f60d3c1f480bf00d6086423d8189002e020c03782650cba038c9d882a2802f001410c858100d5004e00281670006022428a851d00d6086423d82648007001400b806b12660014006806b002e004c0018189056200ac0328d1b0d3a01c40b9800d03120ac43778163016600949fb84511d76127c7648e49006e1f0c761406583fe090a015c00d0562004c0b9801700ca0014035816700063c6c03d8219069e029438b8581005617bc19581632c760fa2032c005001a0ac40b382bd05aa0ab4780800d0dde08e46584017800a003415886ef002605cc035869d02ce05d400b82bd05aa0ab40c080650d7e09a4804821906a9019600286ef00d61a740b38329053a02a48044017800a0034035817508fe0ac400983f10d3a059c00b871700ca019c04e800b0152417c198905901724dd40df81b90bde3d847588f8d01920fe205cc00502ce35f40c384551bce04541ad40a980f6086404a409d801a00140ba818900d61a740b38fdd1aae01ec0c3808280cf001400680650562004c00b871700d605d40b386bf23da00340c485810aee08641908fdd20be418482681bb001607040e2850f1b763e3473f8c651ec10196002800d00260ac400b806b00ca1afc3954065800a1bbc11b82cf00d605d41f88173065201942cc8597093e08cc25b805d273621ec2a581b1001602a419981cc802f0014377806b02ea05cc34e82ad0302005c14e82690651005e002817500d6059c6ba903f00f6061c052401380260034002806b0d3a059c377818902ea11fc12a82d11fce418c0e280a48027001400682b100d61a741a981670dde3cec65b81ac801b001400b80db00261a7405a847f013a0834006889b00ce22d200bc01300da099c00b88b5000a004c10c858108f6099432e889b094a00340b386d70172) (q (ReplayFast.packedGroup 6 0x6242c080c705ca129425e885f244602142d3839b07ea100479281bb038205d47c58f5d0242283a007c00301ea0dac0058097001a0004002854d0312160406382e507b6386c6ce84a5173e0b6c17781bb038205bc709844d1c19002e0068005000202ac001854d031203d419a800b0b0215e448b82e5094a12f45cf834310be488c04581950bd6126c1c5800113160f32005c3090016000c2a680f5066a003c1f48bab093616042bc80c70799003e002800d0002000c0c480f50bd6022c44b91a9110e304a005c00d000a00040558003031203d405f836101c22e7c3bc8b4701a6491c2e082ab18b5000e000800d000606240058335001e006c1338475016e00844968023004a00748da8281168208a40e2863e804b008c005800f04ce006c5c5892680470034002800100060084496801b0016003c133847501560cd40c48863035617ac24a83790716008c49384d500de0c0c0c880e50ef620541cf84a916820c642c382ff05ae152c079823480470004006800f0006008451f82670016006c055833503121534045889711221e0441580e500de03ac1e582811696197413c842e8043002c007808104cd007600685170016003c13381890a9a006c05580bf01c21e0c44c808b0bd60eac1c580b3016e11d45c5814d0422032a00dc00b24d605840d581510196002c93581ab001e099c04c88e508ea0cd4389801a801f002c19a847d001e17bc1b7400f80160cd4010800f008e17bc022400f8042002c19a809500160c94007801124d60072010c00b0322008493595d100e60eac0d5838300460822010c00d00020014055800b063611f405a8189000600844968b47068601bc0ef4021927a002e0108025004e02dc00584ab02da47b2005c00d000a000401095110006009c0c880b502420624029803712422cec182901d1d5e41447eb8f5b03e207fc01c8fb1209a20143d9878d0fde03ec15c80e7050e152c81c833d00161c5c1f34037801a00140109511004e06440558189094a12f45cf834310b6217c05f806f0ac6488c117800d004200940c4800324764dd459f83e7005717ac1644027804a00849248191004e0c84291823c804f064401095d124d60a9416f807302c6112426d8375133615942b788ad03521744005844504e100960108003000a000405a8b47094a12f442e8025168247b4a8884290cba0c0c0e48b4a804b001400080b500ae2d1a010c00304ce008498792d1004a014c013892913a626dc277861d2191009e0068469031209e407f4025800a28dc51e888104350086001801f80022ba200ac0d704ba55da001c1910042000c28f802b03fe5744935802507ca06ac1f18593035a007c19084430676005433c91b4804b000c011802080070034029802b00420624012820901560134001849b007602fc005879b028e0152001c00d004a01340298209015600ac01081890006009c05f800b0f360524156402790c600dc1f34003801a014c012820903120134316800902b200841ec805f068e024c00181e5236a148c32b85ba80070d5c25580950006009a02fc00d00020624012804d0c5a014c1048021015605243cd80c100aa0e1c00c87171eb2262c175845503ca081c3954055a07e3eac7ab8ead0446201201dc1ab07c600de19184ab0886148c8da4025801a014c01581f105be5744935816100ba0b2c160802507c900ae000800d0042014c0c48fcf1aaa3d1c015800d0312355401b93f72ba211240394037801a147c0c48349040607940ac8867056e1c047f14021800200340028189096600847e78fd71e8e0bdc2898177007a00dc01d8f97040602ac74e818d0f5a1ecc3da91090f1a1fbc40782b905820524148879b018217140ec810d06fa45d43d187a70d6a1dfc1878f9f020500ee006800103123d1c7e7894d001a0014000818927ee385c1ca83990b323d1c01e81770a260bdc6a98fcf096605240ed818d1cca1eb43d985c5225604348ba87a301a6204c42c828d0db21b6c25e8fc509be04e4294866d1fc214743e64037800200340c480211e8e35547e780530057082c7ee82050166056474e88050f661fbc24182b8804300dc01081ff03e600ec02a81b90055015601b802103e601340ff82a901ae1c5c93583e4809b003415e82c1013d00ae0dd896d0812103c06a8ddf1b960a24015403b806e00840f981ff203a3d3c73789651f4206e41748f7e80430014010901d1e9e39bc04480c102d2029c0f88fa10d720762010c0051b5200847ad8e79209a0314060803b1c6602bc06a907510f21eb40e281b9224a412ca558f88807700140b481f11d5e3ec4a51880480430084015c00105721fb43f490f5221206340154021801a00140c482c10292008473f839b0f350086006800502920bdc6d484b3007635ec7b08177007a06343d685c5021a45d43d5802101560e641ca80d50412124c43c82b50db21b6c0e281ab09be03a482c4021801a3d8401e817705ee06343d685c5021a45d43d392230efe44240c48e3901ca07c4037805500421d9407c403b800a0034160804d0076087c15a83e50e2e0d6201dc005001a0e5c1c9839b0182052416084b300aa535414887c521ea1e2c0c68d2d1d2e124c2c1803b0f5603ec086917480ab003410482c1009a0bdc0c48f431d3605dc01e818d0f5a1714073810d01da45d47cd87a7030a) (ReplayFast.packedGroup 6 0x4396800680030024003800b0002004c0ba826700f608649398010802709040004011800a0bc401686a920f2217c91180170122004404980311252046c0c886ed005208d488a807f035216340e681d1017e0d9c34b826100aa347a008c00505e21aa415e8ae708ee00c4ab3400180120014003800b20f22194401817524e600040188083075a0c72000c00700022ef2005c00700164884608806715c5002e00392731822002400280070016099c03d82bd002e00c404180670ffe2484911805b0e2e00442d380850a9a4ccc29f40118012001c002801700ce248401882bd01061ffc911805b0e2e099c3fe882b043205d436e87090cba10bc2a680628017001c15e800b002249cc62c4011857a002c0338af68017001400b8027003a1fec3fe87ff102a20ac8e292230022421c608897b001500460048005000e1974938826702ea00b40d28503038601f401c841b00c9003e00381fd128d000e003800300ba0bcc1a082490bb2171c1e78605062900260908005800a0024514400b800e005c0094009800a02d45718007001202f400380090042000456b4009800e02d42f2899b006e12f4432878310ba495400b800900de04d404a80e3003605840a8814f07620864001800b24762732005c03701ba091c02a834c8013001c05a85e51336002401b84bd10be488c00b914d027a092c9ba844508fe11f410c808700060344005800f00321b74008858d12ae15ba008c007016a086400180d101660564098848309d616342b5400f800e0864001894505661b740d1400b800e0af457386dd00561c9a004c4470232045c099835d075a266c00d848b0022032c4a2802d12ad0016004800b001e001c046885901a6007c03b807100be0414002923b177a008c03a847d02750016003923b003e023442c80d300be10c4038802308fa1aa40024023843200fc001808113a1001600392491336023442e92550036447493182df010201bc0c389cd000a302a00fc007017a007c010c00708fe0bcc00d8072803f001c000804b1779006e00b80ab022a17fc04a400f801205d400740138e52016a007c00700160034000800f04822952007c0070016003400086ed00a6002410c807b05e2023442c80d300e202fc46c8a55023609ac014400da4e6001a005c0090016001c033923b1821002e003800924e60b62004c0b5096a019c0368a66800f007c00384b500ce01b400740078016001c10c80030036001c01b84b910b248b4034801e800f001c25a806d001e019c00f40078322001c1a7800d000e0d3c1338009018e11ec068808f0026498c02c400d8bde099a004c023001a0024003834f032200cc237803b1f22418c0108f67041a4b243da876f004a41941228365017637b48068027005e014403c40259b0a0094131815700ad00968158f6720c64b243d987ef004a361410480d70bea02cc067871d19e100ee0118009000e0d3c0c8803d041206d40478e8280670d3c01d8033007b0d3c0c981bb048900ee1a7906300423d9c8158f91006607c471e804d20ea1eb43d991250fde009401d82ed03f200440af403ba0ca0914a5c832524563a0a019c209016e0d5c0af82ed0489008e0068007069e361428f81ad02ca13dc338833f052d0036003834f001206447b3902b1b0e360c1069051001a169c0ff81f31c7a3ee4027803b008200cc3f68023004900ce003834f03223d9c024905080470a4414787f7031a22343d694d301dd0036003834f001206447b39051007a40ac6c38d83041a418c0448055008a008c0f88fb9031a1eb43d9912522121fbc0128291051e1fdc3bc888d001a01bc0dc80df18ba3e42006c20d0d4e15340dd808b18923e42004c009000e05aa004c009000e005c1a78fe3001a06dc7f180c708f616641348042801b35547e793f709ce3e5c388819f1fa900260038017069e3f8c6aa88a70166064418080090e2202c40064001800200cc00640638002018a002c143000902561a18004812747c4006409182f20032047c001034d02261ac800481070a4c00640819b26001203ecc3b001901c62e0800c80d704b4002406990860012033c1390009019698e800480c34814006405fa2ea003202bd0e1001901561cd8004809f02b4002404d815e0012023c3a3000901161c9800480830e54002403b8732001201cc4a9000900de2528004806309e4006402784e60032012c0010571008e1cb8004804305bc002401d85c2003200dc0011809003e0008c188017000460940078006002c07a800f0106001c19a824f0d3a266c03e80cd030e058a007c00d000a0004001833501ea002c003800f003a00b40c480c705ca221c432885f0f06488c07180bf003600146e78f2507d20e6c020401d80de03540418061018e111423e8175031e39641b0871e801f000c003800b01ea0cd4007806f01060184063847d02ea381a007c00301ea003a003c00b000603d40558007003a031c041806f001d007600681891dda006e0548174800f000c055800b01ea0cd40fd81f1001a0004002802d031202540ba800f00de020c00380c705ca1ce47928f351a4a348c7608ed7094a221c5cf816f05ee00c41c996150dd62164432804f01221eb42b491092372319c08380f702964ab4078400f800a000400681890686304a005c00306be0dac07a800b001e000400680050a9a))) (q (ReplayFast.packedGroup 3 0x104c00483410b4e17642e38013004e0a84001858701fa3132009c0050212005c00e80610ff21fec2b38487091e034c40a883501aa011a007c00700021cb4095800700020614009800b0dba26dc277824909461aa4007868b0cae07cc0ff853f0b76097c0b182df0a86034422a84c30029004e00080070012004c00d80170032002c2518001000e001448f825d1db645a409382331b9200d41014013802e0064009800a8037005c00c800b0036004e0e980128037000400b95a30eb63b6426388468033001c0c281830be605fc380875a80270004003872d04923f8c6ac81f51f310046396805a8017001c00080c30013) (q (ReplayFast.packedGroup 1 0x3c00180090062009c00682a115f50026003800f05e6002c15e8017003a1ffc91180010022001a001c001000e0014035800f05e601740f6800b057a) (ReplayFast.packedGroup 0 0x38001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41364 : (runProg 6 (evenMask 217) (s41364,get4 s41364 0) p41364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6667 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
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
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h23 h40 h64 h74 h78 h79 h84 h87 h90 h92 h94 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s41364 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R (R (R Z7740 u64 64) u92 92) u94 94),(R u1 Z3 1)⟩,⟨Z1140,Z4644,Z1140,Z1140⟩,⟨(R Z2097 u72 72),(R (R Z5568 u23 23) u87 87),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u127 Z2821 127),(R Z6920 u16 16),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u84 Z181 84),Z3813,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1439 u20 20) u26 26),Z5006,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨Z2294,Z5730,Z2294,Z2294⟩,⟨(R u90 Z2985 90),(R Z7160 u40 40),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4194 u22 22) u79 79),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5259 u79 79),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6006 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3195,(R (R Z7358 u16 16) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4408 u23 23) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1904 45),(R Z5461 u22 22),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u84 Z2674 84),(R Z6667 u40 40),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3397,(R Z7535 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3660,(R (R Z7781 u64 64) u94 94),(R u65 Z28 65)⟩,⟨(R Z1276 u26 26),Z4712,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2178,Z5656,Z2178,Z2178⟩,⟨Z2869,(R (R Z7000 u64 64) u92 92),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z232 65),Z3845,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1506,Z5031,Z1506,Z1506⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z5758,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨(R u107 Z3035 107),(R (R (R Z7251 u40 40) u74 74) u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z565,(R Z4234 u79 79),Z565,Z565⟩,⟨Z1778,(R Z5277 u79 79),Z1778,Z1778⟩,⟨(R u113 Z2555 113),(R (R Z6270 u16 16) u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u127 (R Z3260 u111 111) 127),(R (R Z7377 u16 16) u40 40),(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z4506,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R Z1966 u40 40),(R Z5497 u22 22),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u113 Z2725 113),Z6733,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3460,(R (R Z7599 u40 40) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R Z7805 u40 40),(R u65 Z64 65)⟩,⟨Z1361,(R (R (R Z4952 u22 22) u23 23) u87 87),Z1361,Z1361⟩,⟨(R u107 Z2226 107),Z5678,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2886,Z7032,Z2886,Z2886⟩⟩,⟨⟨(R u8 Z302 8),Z3875,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1575,(R (R (R (R Z5208 u22 22) u23 23) u79 79) u87 87),Z1575,Z1575⟩,⟨Z2478,Z5784,Z2478,Z2478⟩,⟨Z3090,(R (R Z7306 u16 16) u64 64),Z3090,Z3090⟩⟩,⟨⟨(R (R Z617 u74 74) u92 92),(R Z4327 u22 22),(R (R Z617 u74 74) u92 92),(R (R Z617 u74 74) u92 92)⟩,⟨Z1837,(R Z5301 u79 79),Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z6422,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3304,(R Z7414 u94 94),Z3304,Z3304⟩⟩,⟨⟨(R u84 Z1028 84),Z4540,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1994 u110 110),(R (R Z5532 u23 23) u87 87),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2762,(R Z6800 u40 40),Z2762,Z2762⟩,⟨Z3517,(R Z7631 u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R Z7838 u40 40),(R u65 Z118 65)⟩,⟨Z1399,(R (R Z4973 u23 23) u87 87),Z1399,Z1399⟩,⟨(R u43 Z2247 43),Z5708,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2949,(R Z7101 u40 40),Z2949,Z2949⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z4076,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z5229 u23 23) u79 79) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z5832,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 Z3139 109),(R Z7336 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u74 74) 78) u94 94) u110 110),(R (R Z4376 u23 23) u87 87),(R (R (R u78 (R Z722 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u74 74) 78) u94 94) u110 110)⟩,⟨Z1876,(R (R (R Z5429 u22 22) u23 23) u87 87),Z1876,Z1876⟩,⟨(R Z2653 u20 20),(R Z6554 u92 92),(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3326,(R Z7475 u40 40),Z3326,Z3326⟩⟩,⟨⟨Z1077,Z4582,Z1077,Z1077⟩,⟨(R Z2043 u111 111),(R (R Z5549 u23 23) u87 87),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2782,Z6864,Z2782,Z2782⟩,⟨Z3585,(R Z7676 u40 40),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R (R Z7755 u40 40) u92 92),(R u1 Z9 1)⟩,⟨(R Z1146 u94 94),Z4674,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z2101 u72 72),(R (R Z5573 u23 23) u87 87),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2840,(R Z6937 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R Z189 u72 72),Z3823,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1471,Z5010,Z1471,Z1471⟩,⟨(R u45 Z2306 45),Z5739,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2989,(R Z7169 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u43 Z519 43),(R Z4208 u79 79),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1748,(R Z5263 u79 79),Z1748,Z1748⟩,⟨(R u49 Z2527 49),(R Z6078 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R Z3209 u94 94) u110 110),(R (R Z7362 u16 16) u94 94),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R (R Z4412 u23 23) u87 87),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨(R u109 Z1925 109),(R Z5475 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2686 49),Z6674,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3413,(R Z7546 u40 40),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,(R (R Z7785 u40 40) u94 94),(R u65 Z34 65)⟩,⟨(R u90 Z1283 90),(R (R (R Z4923 u23 23) u79 79) u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R (R Z2204 u74 74) u110 110),Z5660,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨Z2874,(R Z7006 u94 94),Z2874,Z2874⟩⟩,⟨⟨Z244,Z3854,Z244,Z244⟩,⟨(R Z1514 u94 94),Z5036,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2334 45),Z5764,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R (R Z7262 u74 74) u94 94),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4242 u79 79),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1782,(R Z5285 u79 79),Z1782,Z1782⟩,⟨Z2575,Z6302,Z2575,Z2575⟩,⟨(R u127 Z3291 127),(R (R Z7384 u16 16) u40 40),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u84 Z970 84),Z4517,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1972,(R Z5503 u22 22),Z1972,Z1972⟩,⟨Z2736,(R (R Z6758 u40 40) u74 74),Z2736,Z2736⟩,⟨Z3465,(R (R Z7604 u64 64) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R Z7816 u64 64),(R u65 Z71 65)⟩,⟨Z1368,(R Z4959 u22 22),Z1368,Z1368⟩,⟨(R u107 Z2232 107),Z5687,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2891,(R Z7056 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R u8 Z309 8),Z3879,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1599,(R (R Z5214 u22 22) u79 79),Z1599,Z1599⟩,⟨(R (R Z2482 u110 110) u111 111),Z5802,(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩,⟨(R Z3101 u92 92),(R Z7320 u16 16),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4350 u22 22),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1858 u40 40),(R Z5307 u79 79),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2617 113),Z6438,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3309,(R Z7433 u64 64),Z3309,Z3309⟩⟩,⟨⟨(R (R u84 Z1037 84) u92 92),Z4548,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R Z2018 u40 40),(R (R Z5536 u23 23) u87 87),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2770,(R Z6828 u64 64),Z2770,Z2770⟩,⟨Z3545,(R (R Z7646 u40 40) u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R Z7845 u64 64),(R u65 Z128 65)⟩,⟨(R Z1407 u92 92),(R (R Z4977 u23 23) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2251 43),Z5714,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2960,(R Z7122 u40 40),Z2960,Z2960⟩⟩,⟨⟨(R u1 Z408 1),Z4080,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1661,(R (R (R Z5233 u23 23) u79 79) u87 87),Z1661,Z1661⟩,⟨(R u113 Z2510 113),Z5847,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7340 u16 16),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4384 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1881,(R Z5447 u22 22),Z1881,Z1881⟩,⟨Z2662,(R Z6594 u94 94),Z2662,Z2662⟩,⟨Z3351,(R Z7482 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z1091 u87 87),Z4604,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z2048 u111 111),(R (R Z5554 u23 23) u87 87),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2786,(R Z6871 u40 40),Z2786,Z2786⟩,⟨Z3598,(R Z7686 u64 64),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R (R Z7765 u64 64) u92 92),(R u65 Z20 65)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),Z4686,(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5578 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2853,(R Z6953 u40 40),Z2853,Z2853⟩⟩,⟨⟨(R u1 Z206 1),Z3828,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1475,Z5022,Z1475,Z1475⟩,⟨(R u45 Z2311 45),Z5744,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2993,(R (R (R Z7182 u16 16) u40 40) u74 74),Z2993,Z2993⟩⟩,⟨⟨(R u43 Z531 43),(R Z4213 u79 79),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1756,(R Z5268 u79 79),Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R Z6166 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u127 Z3241 127),(R (R Z7366 u16 16) u94 94),(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z4472,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1943,(R Z5483 u22 22),Z1943,Z1943⟩,⟨(R u49 Z2700 49),(R Z6706 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3420,(R (R Z7556 u40 40) u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R Z7791 u94 94),(R u1 Z39 1)⟩,⟨Z1306,(R Z4928 u79 79),Z1306,Z1306⟩,⟨(R u43 Z2214 43),Z5665,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2878,(R Z7015 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3861,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1523,Z5042,Z1523,Z1523⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5770,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3067,(R (R Z7279 u40 40) u74 74),Z3067,Z3067⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4313 u22 22) u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u43 Z1802 43),(R Z5289 u79 79),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2579 49),(R Z6346 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u127 Z3295 127),(R Z7388 u16 16),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z988 u87 87),Z4523,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1979,(R (R Z5523 u23 23) u87 87),Z1979,Z1979⟩,⟨Z2746,(R (R Z6773 u16 16) u40 40),Z2746,Z2746⟩,⟨Z3491,(R Z7612 u40 40),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,(R (R Z7822 u40 40) u64 64),(R u1 Z91 1)⟩,⟨Z1377,(R Z4963 u22 22),Z1377,Z1377⟩,⟨(R u107 Z2239 107),Z5693,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2916,(R (R Z7062 u16 16) u40 40),Z2916,Z2916⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R Z4062 u22 22),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R (R Z1619 u79 79) u87 87),(R (R Z5218 u22 22) u79 79),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R Z2486 u111 111),Z5812,(R Z2486 u111 111),(R Z2486 u111 111)⟩,⟨Z3105,(R Z7324 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4354 u22 22),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1863 u40 40),(R (R (R Z5421 u22 22) u23 23) u87 87),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2634,Z6466,Z2634,Z2634⟩,⟨Z3318,(R Z7457 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R (R u84 Z1041 84) u92 92),Z4562,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z2026,(R (R Z5540 u23 23) u87 87),Z2026,Z2026⟩,⟨Z2774,(R Z6849 u94 94),Z2774,Z2774⟩,⟨Z3555,(R Z7656 u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3793,(R Z7851 u64 64),(R u8 Z146 8)⟩,⟨(R Z1411 u92 92),Z4996,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2271 107),Z5720,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2972 u26 26),(R Z7141 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z429,Z4100,Z429,Z429⟩,⟨(R (R Z1674 u92 92) u94 94),(R Z5250 u79 79),(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R u113 Z2514 113),Z5858,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3176,(R Z7345 u16 16),Z3176,Z3176⟩⟩,⟨⟨(R u78 Z816 78),(R (R Z4392 u23 23) u87 87),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1886,(R Z5451 u22 22),Z1886,Z1886⟩,⟨Z2666,(R Z6605 u40 40),Z2666,Z2666⟩,⟨Z3372,(R Z7492 u94 94),Z3372,Z3372⟩⟩,⟨⟨Z1124,Z4616,Z1124,Z1124⟩,⟨Z2080,(R (R Z5559 u23 23) u87 87),Z2080,Z2080⟩,⟨(R (R Z2809 u23 23) u63 63),(R Z6877 u64 64),(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩,⟨Z3604,(R Z7701 u94 94),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3653,(R Z7772 u94 94),(R u65 Z24 65)⟩,⟨(R u84 Z1245 84),Z4700,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2155,(R (R Z5584 u23 23) u87 87),Z2155,Z2155⟩,⟨(R (R Z2865 u40 40) u64 64),Z6980,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z225 65),Z3832,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1492,Z5026,Z1492,Z1492⟩,⟨(R u109 Z2324 109),Z5750,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3009 43),(R (R Z7206 u74 74) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4220 u79 79),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1771,(R Z5272 u79 79),Z1771,Z1771⟩,⟨(R u113 Z2551 113),(R Z6242 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u127 Z3250 127),(R Z7372 u16 16),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u90 Z926 90),Z4490,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1961,(R Z5491 u22 22),Z1961,Z1961⟩,⟨(R u113 Z2714 113),(R Z6722 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3434,(R Z7577 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3683,(R Z7797 u40 40),(R u1 Z43 1)⟩,⟨(R (R (R u90 (R Z1356 u74 74) 90) u92 92) u94 94),(R Z4932 u79 79),(R (R (R u90 (R Z1356 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1356 u74 74) 90) u92 92) u94 94)⟩,⟨(R u43 Z2222 43),Z5670,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2882,(R Z7023 u40 40),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z291 78),Z3866,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5047,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5776,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3076,(R (R Z7291 u64 64) u74 74),Z3076,Z3076⟩⟩,⟨⟨(R Z613 u74 74),(R Z4321 u22 22),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u107 Z1819 107),(R Z5296 u79 79),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2591 49),Z6406,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R u127 Z3299 127),(R Z7393 u16 16),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u84 Z1021 84),Z4532,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1988,(R (R Z5527 u23 23) u87 87),Z1988,Z1988⟩,⟨(R Z2756 u22 22),(R Z6787 u40 40),(R Z2756 u22 22),(R Z2756 u22 22)⟩,⟨Z3498,(R (R Z7622 u40 40) u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R Z7833 u40 40),(R u1 Z104 1)⟩,⟨Z1384,(R (R Z4969 u23 23) u87 87),Z1384,Z1384⟩,⟨(R u43 Z2243 43),Z5699,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2937 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4066 u23 23) u87 87),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1630,(R (R (R Z5224 u23 23) u79 79) u87 87),Z1630,Z1630⟩,⟨(R u49 Z2496 49),Z5825,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u45 Z3124 45),(R Z7332 u16 16),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4358 u22 22),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1869,(R (R (R Z5425 u22 22) u23 23) u87 87),Z1869,Z1869⟩,⟨Z2645,(R Z6490 u64 64),Z2645,Z2645⟩,⟨Z3322,Z7463,Z3322,Z3322⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z4570,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2034,(R (R Z5545 u23 23) u87 87),Z2034,Z2034⟩,⟨Z2778,(R (R Z6855 u64 64) u94 94),Z2778,Z2778⟩,⟨Z3575,(R Z7672 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3799,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1432,Z5000,Z1432,Z1432⟩,⟨(R u107 Z2275 107),Z5726,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2978,(R Z7152 u40 40),Z2978,Z2978⟩⟩,⟨⟨Z474,Z4107,Z474,Z474⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5254 u79 79),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2518 113),Z5866,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3182 u64 64),(R (R Z7354 u16 16) u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4400 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1890,(R Z5457 u22 22),Z1890,Z1890⟩,⟨(R u84 Z2670 84),Z6638,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3392,(R Z7511 u64 64),Z3392,Z3392⟩⟩,⟨⟨Z1131,Z4632,Z1131,Z1131⟩,⟨Z2087,(R (R Z5563 u23 23) u87 87),Z2087,Z2087⟩,⟨(R u127 Z2815 127),(R Z6885 u16 16),(R u127 Z2815 127),(R u127 Z2815 127)⟩,⟨Z3614,(R (R Z7733 u92 92) u94 94),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R Z7746 u92 92),(R u1 Z4 1)⟩,⟨(R Z1142 u94 94),Z4656,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z2098 u72 72),(R (R Z5569 u23 23) u87 87),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u127 Z2827 127),(R (R Z6923 u16 16) u94 94),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z182,Z3816,Z182,Z182⟩,⟨Z1466,Z5007,Z1466,Z1466⟩,⟨(R u45 Z2299 45),Z5732,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2986,(R (R Z7162 u40 40) u64 64),Z2986,Z2986⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4196 u22 22) u79 79),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1731,(R Z5260 u79 79),Z1731,Z1731⟩,⟨(R u49 Z2524 49),(R Z6026 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3205 u110 110),(R (R Z7359 u16 16) u92 92),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4409 u23 23) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1913,(R Z5462 u22 22),Z1913,Z1913⟩,⟨Z2675,(R (R Z6669 u40 40) u64 64),Z2675,Z2675⟩,⟨Z3399,(R Z7536 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R (R Z7782 u40 40) u94 94),(R u65 Z29 65)⟩,⟨(R Z1278 u26 26),Z4716,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2195,Z5657,Z2195,Z2195⟩,⟨Z2870,(R Z7002 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z233 65),Z3847,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1507,Z5032,Z1507,Z1507⟩,⟨(R u45 Z2330 45),Z5759,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R (R Z7253 u74 74) u92 92),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z567,(R Z4236 u79 79),Z567,Z567⟩,⟨Z1779,(R Z5280 u79 79),Z1779,Z1779⟩,⟨(R u113 Z2556 113),(R (R Z6289 u16 16) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u127 (R Z3261 u111 111) 127),(R Z7379 u16 16),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z4508,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R Z1967 u40 40),(R Z5499 u22 22),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u113 Z2726 113),Z6735,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3462,(R Z7600 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R (R Z7807 u40 40) u64 64),(R u65 Z65 65)⟩,⟨Z1362,(R Z4954 u22 22),Z1362,Z1362⟩,⟨(R u107 Z2228 107),Z5681,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2888,(R Z7035 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u8 Z304 8),Z3876,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1578,(R (R Z5210 u22 22) u79 79),Z1578,Z1578⟩,⟨Z2479,Z5793,Z2479,Z2479⟩,⟨Z3095,(R Z7308 u16 16),Z3095,Z3095⟩⟩,⟨⟨Z618,(R Z4328 u22 22),Z618,Z618⟩,⟨Z1840,(R Z5303 u79 79),Z1840,Z1840⟩,⟨(R u113 Z2613 113),(R Z6426 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3306,(R Z7417 u40 40),Z3306,Z3306⟩⟩,⟨⟨(R u84 Z1031 84),Z4541,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1995 u110 110),(R (R Z5533 u23 23) u87 87),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2764,(R Z6809 u94 94),Z2764,Z2764⟩,⟨Z3519,(R Z7632 u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R (R Z7839 u40 40) u64 64),(R u65 Z125 65)⟩,⟨Z1400,(R (R Z4974 u23 23) u87 87),Z1400,Z1400⟩,⟨(R u43 Z2248 43),Z5710,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2952,(R Z7106 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z4077,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R (R Z5230 u23 23) u79 79) u87 87),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z5835,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 Z3141 109),(R (R Z7337 u16 16) u40 40),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u74 74) 78) u94 94) u110 110),(R (R Z4378 u23 23) u87 87),(R (R (R u78 (R Z723 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u74 74) 78) u94 94) u110 110)⟩,⟨Z1877,(R Z5443 u22 22),Z1877,Z1877⟩,⟨(R Z2654 u20 20),(R (R Z6578 u40 40) u94 94),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3327,(R Z7476 u40 40),Z3327,Z3327⟩⟩,⟨⟨Z1078,Z4584,Z1078,Z1078⟩,⟨(R Z2044 u111 111),(R (R Z5551 u23 23) u87 87),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2783,(R Z6868 u64 64),Z2783,Z2783⟩,⟨Z3586,(R (R Z7677 u40 40) u64 64),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R (R Z7757 u40 40) u92 92),(R u1 Z12 1)⟩,⟨(R Z1147 u94 94),Z4676,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5574 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2841,(R Z6940 u40 40),Z2841,Z2841⟩⟩,⟨⟨Z194,Z3825,Z194,Z194⟩,⟨Z1472,Z5013,Z1472,Z1472⟩,⟨(R u45 Z2308 45),Z5740,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u90 Z2990 90),(R Z7171 u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4209 u79 79),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1749,(R Z5264 u79 79),Z1749,Z1749⟩,⟨(R u49 Z2528 49),(R Z6098 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R Z3210 u94 94) u110 110),(R (R Z7363 u16 16) u94 94),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R (R Z4414 u23 23) u87 87),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨(R u109 Z1930 109),(R Z5476 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2687 49),(R Z6686 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3415,(R Z7551 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R (R (R Z7786 u40 40) u64 64) u94 94),(R u1 Z36 1)⟩,⟨(R u90 Z1284 90),(R Z4925 u79 79),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R (R Z2206 u74 74) u110 110),Z5661,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨Z2875,(R Z7007 u94 94),Z2875,Z2875⟩⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨(R Z1515 u94 94),Z5038,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2335 45),Z5765,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3045 107),(R (R (R Z7264 u64 64) u74 74) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4244 u79 79),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1784,(R Z5286 u79 79),Z1784,Z1784⟩,⟨(R u49 Z2576 49),(R Z6314 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u127 Z3292 127),(R (R Z7385 u16 16) u40 40),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u84 Z971 84),Z4518,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1973,(R Z5504 u22 22),Z1973,Z1973⟩,⟨Z2737,(R Z6767 u16 16),Z2737,Z2737⟩,⟨Z3467,(R Z7606 u40 40),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3719,(R Z7818 u40 40),(R Z87 u74 74)⟩,⟨Z1369,(R Z4960 u22 22),Z1369,Z1369⟩,⟨(R u107 Z2233 107),Z5689,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2892,(R (R Z7058 u16 16) u92 92),Z2892,Z2892⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3881,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R u127 Z1602 127),(R (R Z5215 u22 22) u79 79),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R (R Z2483 u110 110) u111 111),Z5805,(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩,⟨(R Z3102 u92 92),(R Z7321 u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4351 u22 22),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R Z1859 u40 40),(R Z5310 u79 79),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2626,Z6442,Z2626,Z2626⟩,⟨Z3310,(R Z7449 u92 92),Z3310,Z3310⟩⟩,⟨⟨(R u84 Z1038 84),Z4554,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z2020 u40 40),(R (R Z5537 u23 23) u87 87),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2771,(R Z6833 u40 40),Z2771,Z2771⟩,⟨Z3546,(R Z7650 u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3769,(R Z7848 u64 64),(R u65 Z130 65)⟩,⟨(R Z1408 u92 92),Z4991,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2252 43),Z5715,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2963,(R (R Z7131 u40 40) u92 92),Z2963,Z2963⟩⟩,⟨⟨(R u1 Z411 1),Z4086,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1671,(R Z5247 u79 79),Z1671,Z1671⟩,⟨(R u113 Z2511 113),Z5853,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 Z3150 109),(R Z7341 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4386 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1882,(R Z5448 u22 22),Z1882,Z1882⟩,⟨(R u84 Z2663 84),(R (R Z6597 u64 64) u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3352,(R Z7485 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z1093,Z4608,Z1093,Z1093⟩,⟨Z2076,(R (R Z5555 u23 23) u87 87),Z2076,Z2076⟩,⟨Z2787,(R Z6872 u40 40),Z2787,Z2787⟩,⟨Z3599,(R Z7687 u64 64),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R (R Z7767 u64 64) u92 92),(R u65 Z21 65)⟩,⟨(R u84 Z1238 84),Z4688,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5579 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z6958 u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z211 1),Z3829,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1477,Z5023,Z1477,Z1477⟩,⟨(R u45 Z2312 45),Z5745,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2999,(R (R Z7184 u16 16) u74 74),Z2999,Z2999⟩⟩,⟨⟨Z533,(R Z4214 u79 79),Z533,Z533⟩,⟨Z1768,(R Z5269 u79 79),Z1768,Z1768⟩,⟨(R u49 Z2532 49),(R Z6182 u74 74),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u127 Z3242 127),(R (R Z7367 u16 16) u94 94),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u84 Z922 84),Z4474,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1949,(R Z5485 u22 22),Z1949,Z1949⟩,⟨(R u113 Z2708 113),(R Z6710 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3427,Z7562,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3679,(R (R Z7793 u64 64) u94 94),(R u1 Z40 1)⟩,⟨(R u90 Z1342 90),(R Z4929 u79 79),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2216 43),Z5666,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2879,(R Z7016 u40 40),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z281 78),Z3862,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5043,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5771,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3073 u64 64),(R (R (R Z7282 u40 40) u64 64) u74 74),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z596,(R (R (R Z4314 u22 22) u23 23) u87 87),Z596,Z596⟩,⟨Z1807,(R Z5290 u79 79),Z1807,Z1807⟩,⟨(R u49 Z2587 49),Z6350,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R u127 Z3296 127),(R Z7389 u16 16),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u84 Z1016 84),Z4524,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1981,(R (R Z5524 u23 23) u87 87),Z1981,Z1981⟩,⟨Z2748,(R Z6775 u16 16),Z2748,Z2748⟩,⟨Z3493,(R Z7617 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,Z7825,(R u1 Z100 1)⟩,⟨Z1381,(R Z4964 u22 22),Z1381,Z1381⟩,⟨(R u107 Z2240 107),Z5694,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2921 113),(R Z7063 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R Z4063 u22 22),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1625,(R (R Z5219 u22 22) u79 79),Z1625,Z1625⟩,⟨(R u49 Z2490 49),Z5814,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 Z3111 45),(R (R Z7326 u16 16) u40 40),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4355 u22 22),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1864,(R (R (R Z5422 u22 22) u23 23) u87 87),Z1864,Z1864⟩,⟨Z2636,(R Z6469 u40 40),Z2636,Z2636⟩,⟨Z3319,(R Z7458 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z1042,Z4564,Z1042,Z1042⟩,⟨Z2028,(R (R Z5542 u23 23) u87 87),Z2028,Z2028⟩,⟨Z2775,(R (R Z6850 u40 40) u94 94),Z2775,Z2775⟩,⟨Z3557,(R (R Z7659 u64 64) u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3794,(R Z7852 u64 64),(R u8 Z152 8)⟩,⟨Z1419,Z4997,Z1419,Z1419⟩,⟨(R u107 Z2272 107),Z5722,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2973,(R (R Z7144 u64 64) u94 94),Z2973,Z2973⟩⟩,⟨⟨(R u65 Z446 65),Z4104,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1677 u92 92) u94 94),(R Z5251 u79 79),(R (R Z1677 u92 92) u94 94),(R (R Z1677 u92 92) u94 94)⟩,⟨(R u113 Z2515 113),Z5860,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3179 u64 64),(R (R Z7347 u16 16) u40 40),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z819 78),(R (R Z4394 u23 23) u87 87),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1887,(R Z5452 u22 22),Z1887,Z1887⟩,⟨(R u84 Z2667 84),(R Z6606 u40 40),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3375,Z7493,Z3375,Z3375⟩⟩,⟨⟨Z1125,Z4624,Z1125,Z1125⟩,⟨Z2081,(R (R Z5560 u23 23) u87 87),Z2081,Z2081⟩,⟨(R Z2810 u23 23),Z6879,(R Z2810 u23 23),(R Z2810 u23 23)⟩,⟨Z3606,(R (R Z7704 u64 64) u94 94),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R (R Z7775 u64 64) u94 94),(R u65 Z25 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z4702,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2175,Z5653,Z2175,Z2175⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z6981 u64 64),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3833,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1503,Z5027,Z1503,Z1503⟩,⟨(R u109 Z2325 109),Z5754,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3028 107),(R (R Z7221 u40 40) u74 74),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4222 u79 79),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1772,(R Z5273 u79 79),Z1772,Z1772⟩,⟨(R u113 Z2552 113),(R Z6246 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u127 Z3252 127),(R Z7373 u16 16),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u90 Z927 90),Z4492,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1962,(R Z5494 u22 22),Z1962,Z1962⟩,⟨(R u113 Z2718 113),(R Z6725 u40 40),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3436,(R Z7582 u40 40),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,Z7798,(R u1 Z44 1)⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),(R Z4933 u79 79),(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨(R u43 Z2223 43),Z5674,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2883,(R Z7024 u40 40),Z2883,Z2883⟩⟩,⟨⟨(R u78 Z293 78),Z3868,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5048,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5777,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3077 u64 64),(R Z7295 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R Z614 u74 74) u92 92),(R Z4324 u22 22),(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,⟨(R u107 Z1827 107),(R Z5298 u79 79),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R Z6410 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R u127 Z3300 127),(R (R Z7394 u16 16) u64 64),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u84 Z1022 84),Z4534,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1990 u110 110),(R (R Z5528 u23 23) u87 87),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R Z2757 u22 22),Z6789,(R Z2757 u22 22),(R Z2757 u22 22)⟩,⟨Z3500,(R Z7626 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R Z7834 u40 40),(R u65 Z115 65)⟩,⟨Z1385,(R (R Z4970 u23 23) u87 87),Z1385,Z1385⟩,⟨(R u43 Z2244 43),Z5700,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2942,(R Z7076 u40 40),Z2942,Z2942⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4067 u23 23) u87 87),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1636,(R (R (R Z5225 u23 23) u79 79) u87 87),Z1636,Z1636⟩,⟨(R u49 Z2499 49),Z5828,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u45 Z3125 45),(R (R Z7333 u16 16) u92 92),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R (R u78 (R Z719 u74 74) 78) u110 110),(R Z4359 u22 22),(R (R u78 (R Z719 u74 74) 78) u110 110),(R (R u78 (R Z719 u74 74) 78) u110 110)⟩,⟨Z1870,(R (R (R Z5426 u22 22) u23 23) u87 87),Z1870,Z1870⟩,⟨(R Z2650 u20 20),(R Z6498 u94 94),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3323,(R Z7468 u40 40),Z3323,Z3323⟩⟩,⟨⟨(R Z1067 u22 22),Z4572,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2035,(R (R Z5546 u23 23) u87 87),Z2035,Z2035⟩,⟨Z2779,(R Z6857 u40 40),Z2779,Z2779⟩,⟨Z3578,(R Z7673 u40 40),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3800,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R Z1434 u20 20) u26 26),Z5003,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u107 Z2276 107),Z5727,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2979 90),(R Z7157 u64 64),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4108,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5255 u79 79),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2519 113),Z5869,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3184 u64 64),(R (R Z7355 u16 16) u92 92),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4402 u23 23) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1892 45),(R Z5458 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2671,(R Z6657 u40 40),Z2671,Z2671⟩,⟨Z3393,(R (R Z7522 u92 92) u94 94),Z3393,Z3393⟩⟩,⟨⟨Z1133,Z4636,Z1133,Z1133⟩,⟨Z2089,(R (R Z5564 u23 23) u87 87),Z2089,Z2089⟩,⟨Z2816,(R Z6895 u40 40),Z2816,Z2816⟩,⟨Z3615,(R (R (R Z7735 u40 40) u92 92) u94 94),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R (R Z7748 u40 40) u92 92),(R u1 Z5 1)⟩,⟨(R Z1143 u94 94),Z4658,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z2099 u72 72),(R (R Z5570 u23 23) u87 87),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u127 Z2830 127),(R (R Z6926 u16 16) u40 40),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u84 Z183 84),Z3817,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1467,Z5008,Z1467,Z1467⟩,⟨(R u45 Z2300 45),Z5735,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2987 90),Z7165,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z512,(R (R (R Z4200 u23 23) u79 79) u87 87),Z512,Z512⟩,⟨Z1742,(R Z5261 u79 79),Z1742,Z1742⟩,⟨(R u49 Z2525 49),Z6050,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R Z3207 u94 94) u110 110),(R (R Z7360 u16 16) u92 92),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4410 u23 23) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1918 109),(R Z5467 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2681,(R (R Z6670 u40 40) u64 64),Z2681,Z2681⟩,⟨Z3410,(R (R Z7538 u64 64) u94 94),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3668,(R (R Z7783 u40 40) u94 94),(R u65 Z30 65)⟩,⟨(R Z1279 u26 26),Z4724,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2202 u110 110),Z5658,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2872,(R (R Z7003 u40 40) u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z237 65),Z3848,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1510,Z5033,Z1510,Z1510⟩,⟨(R u45 Z2331 45),Z5761,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3041 107),(R (R Z7258 u74 74) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z568,(R Z4238 u79 79),Z568,Z568⟩,⟨Z1780,(R Z5282 u79 79),Z1780,Z1780⟩,⟨(R u113 Z2557 113),(R (R Z6291 u16 16) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R (R Z7382 u16 16) u64 64),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩,⟨⟨(R Z960 u20 20),Z4514,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1969 u40 40),(R Z5500 u22 22),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2731,(R Z6742 u40 40),Z2731,Z2731⟩,⟨Z3463,(R Z7601 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,(R Z7811 u64 64),(R u65 Z67 65)⟩,⟨Z1364,(R Z4955 u22 22),Z1364,Z1364⟩,⟨(R u107 Z2229 107),Z5682,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2889,(R Z7053 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u8 Z305 8),Z3877,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1584,(R (R Z5211 u22 22) u79 79),Z1584,Z1584⟩,⟨Z2480,Z5794,Z2480,Z2480⟩,⟨Z3099,(R (R Z7314 u16 16) u40 40),Z3099,Z3099⟩⟩,⟨⟨(R u45 Z631 45),(R Z4338 u22 22),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1841,(R Z5304 u79 79),Z1841,Z1841⟩,⟨(R u113 Z2614 113),Z6430,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3307,(R Z7422 u64 64),Z3307,Z3307⟩⟩,⟨⟨(R u84 Z1034 84),Z4543,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1996,(R (R Z5534 u23 23) u87 87),Z1996,Z1996⟩,⟨Z2768,(R Z6812 u40 40),Z2768,Z2768⟩,⟨Z3521,(R Z7637 u40 40),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R (R Z7841 u40 40) u64 64),(R u65 Z126 65)⟩,⟨Z1401,(R (R Z4975 u23 23) u87 87),Z1401,Z1401⟩,⟨(R u43 Z2249 43),Z5711,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2957,(R Z7112 u40 40),Z2957,Z2957⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4078,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1659,(R (R (R Z5231 u23 23) u79 79) u87 87),Z1659,Z1659⟩,⟨(R u113 Z2508 113),Z5841,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7338 u16 16),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4380 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1879,(R Z5445 u22 22),Z1879,Z1879⟩,⟨Z2659,(R Z6586 u94 94),Z2659,Z2659⟩,⟨Z3328,(R Z7477 u40 40),Z3328,Z3328⟩⟩,⟨⟨(R Z1089 u87 87),Z4592,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z2046 u111 111),(R (R Z5552 u23 23) u87 87),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2784,(R Z6869 u40 40),Z2784,Z2784⟩,⟨Z3587,(R Z7681 u64 64),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R (R (R Z7758 u40 40) u64 64) u92 92),(R u1 Z18 1)⟩,⟨Z1201,Z4680,Z1201,Z1201⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5575 u23 23) u87 87),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2844,(R Z6945 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u1 Z195 1),Z3826,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1473,Z5018,Z1473,Z1473⟩,⟨(R u45 Z2309 45),Z5741,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2991 90),(R Z7172 u64 64),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4210 u79 79),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1754,(R Z5265 u79 79),Z1754,Z1754⟩,⟨(R u49 Z2529 49),Z6118,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u127 Z3238 127),(R (R (R Z7364 u16 16) u40 40) u94 94),(R u127 Z3238 127),(R u127 Z3238 127)⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R Z4416 u23 23) u87 87),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u109 Z1931 109),(R Z5477 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),Z6694,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3417,(R Z7553 u40 40),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3674,(R Z7787 u94 94),(R u1 Z37 1)⟩,⟨(R u90 Z1286 90),(R Z4926 u79 79),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2212 43),Z5663,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2876,(R (R Z7008 u64 64) u94 94),Z2876,Z2876⟩⟩,⟨⟨(R u8 Z251 8),Z3859,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R Z1516 u94 94),Z5039,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2337 45),Z5766,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3052,(R (R Z7266 u40 40) u74 74),Z3052,Z3052⟩⟩,⟨⟨(R Z588 u16 16),(R Z4246 u79 79),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u43 Z1789 43),(R Z5287 u79 79),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2577 49),(R Z6325 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R u127 Z3293 127),(R (R Z7386 u16 16) u40 40),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u84 Z972 84),Z4521,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1975,(R (R Z5521 u23 23) u87 87),Z1975,Z1975⟩,⟨Z2742,(R (R Z6770 u16 16) u94 94),Z2742,Z2742⟩,⟨Z3488,Z7607,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R Z7819 u40 40),Z88⟩,⟨Z1371,(R Z4961 u22 22),Z1371,Z1371⟩,⟨(R u107 Z2234 107),Z5690,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2893,(R (R Z7059 u16 16) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3962,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R u127 Z1605 127),(R (R Z5216 u22 22) u79 79),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R (R Z2484 u110 110) u111 111),Z5808,(R (R Z2484 u110 110) u111 111),(R (R Z2484 u110 110) u111 111)⟩,⟨(R Z3103 u92 92),(R (R Z7322 u16 16) u92 92),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4352 u22 22),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R Z1860 u40 40),(R (R (R Z5419 u22 22) u23 23) u87 87),(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨Z2628,(R Z6446 u64 64),Z2628,Z2628⟩,⟨Z3316,(R Z7454 u94 94),Z3316,Z3316⟩⟩,⟨⟨(R (R u84 Z1039 84) u92 92),Z4556,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R Z2021 u40 40),(R (R Z5538 u23 23) u87 87),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2772,(R (R Z6842 u40 40) u92 92),Z2772,Z2772⟩,⟨Z3547,(R (R Z7651 u64 64) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z139,Z3773,Z7849,Z139⟩,⟨(R Z1409 u92 92),Z4994,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2269 107),Z5717,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2968 u26 26),(R (R Z7136 u64 64) u92 92),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),Z4088,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1672 u92 92) u94 94),(R Z5248 u79 79),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u113 Z2512 113),Z5854,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 Z3151 109),(R (R Z7342 u16 16) u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z750,(R (R Z4388 u23 23) u87 87),Z750,Z750⟩,⟨Z1884,(R Z5449 u22 22),Z1884,Z1884⟩,⟨(R u84 Z2664 84),(R (R Z6598 u64 64) u94 94),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3353,(R Z7487 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R Z1094 u87 87),Z4612,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2077,(R (R Z5556 u23 23) u87 87),Z2077,Z2077⟩,⟨Z2790,(R (R Z6873 u40 40) u64 64),Z2790,Z2790⟩,⟨Z3601,(R Z7693 u92 92),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R (R Z7770 u40 40) u94 94),(R u65 Z22 65)⟩,⟨(R u84 Z1240 84),Z4696,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5581 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2863 u40 40),(R Z6965 u40 40),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3830,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1489,Z5024,Z1489,Z1489⟩,⟨(R u109 Z2322 109),Z5747,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3002 43),(R (R Z7193 u74 74) u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4215 u79 79),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1769,(R Z5270 u79 79),Z1769,Z1769⟩,⟨(R u113 Z2549 113),(R (R Z6198 u74 74) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u127 Z3244 127),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4476,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1950,(R Z5488 u22 22),Z1950,Z1950⟩,⟨(R u113 Z2712 113),Z6713,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3432,(R Z7563 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R (R Z7795 u64 64) u94 94),(R u1 Z41 1)⟩,⟨(R (R (R u90 (R Z1354 u74 74) 90) u92 92) u94 94),(R Z4930 u79 79),(R (R (R u90 (R Z1354 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1354 u74 74) 90) u92 92) u94 94)⟩,⟨(R u43 Z2217 43),Z5668,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2880,(R Z7021 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u78 Z282 78),Z3863,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R (R Z1541 u22 22) u26 26),Z5044,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨Z2435,Z5772,Z2435,Z2435⟩,⟨(R Z3074 u64 64),(R (R Z7286 u64 64) u74 74),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z609,(R (R (R Z4315 u22 22) u23 23) u87 87),Z609,Z609⟩,⟨(R u107 Z1815 107),(R Z5292 u79 79),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),(R Z6366 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R u127 Z3297 127),(R (R Z7391 u16 16) u64 64),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u84 Z1018 84),Z4529,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1982,(R (R Z5525 u23 23) u87 87),Z1982,Z1982⟩,⟨Z2751,(R (R Z6778 u16 16) u64 64),Z2751,Z2751⟩,⟨Z3495,(R Z7618 u40 40),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3741,(R Z7826 u64 64),(R u1 Z101 1)⟩,⟨Z1382,(R (R Z4967 u23 23) u87 87),Z1382,Z1382⟩,⟨(R (R u107 Z2241 107) u111 111),Z5696,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u113 Z2924 113),(R Z7064 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4064 u22 22),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1626,(R (R Z5220 u22 22) u79 79),Z1626,Z1626⟩,⟨(R u49 Z2491 49),Z5819,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u45 Z3113 45),(R Z7328 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4356 u22 22),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1866,(R (R (R Z5423 u22 22) u23 23) u87 87),Z1866,Z1866⟩,⟨Z2639,(R Z6470 u40 40),Z2639,Z2639⟩,⟨Z3320,(R (R Z7460 u64 64) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R (R Z1063 u22 22) u23 23),Z4566,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2029,(R (R Z5543 u23 23) u87 87),Z2029,Z2029⟩,⟨Z2776,(R Z6852 u94 94),Z2776,Z2776⟩,⟨Z3560,(R Z7661 u40 40),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3795,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1420,Z4998,Z1420,Z1420⟩,⟨(R u107 Z2273 107),Z5723,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2975,(R Z7146 u40 40),Z2975,Z2975⟩⟩,⟨⟨(R Z455 u74 74),Z4105,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1678,(R Z5252 u79 79),Z1678,Z1678⟩,⟨(R u113 Z2516 113),Z5863,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3180 u64 64),(R (R Z7352 u16 16) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z828 u72 72) u79 79),(R (R Z4396 u23 23) u87 87),(R (R Z828 u72 72) u79 79),(R (R Z828 u72 72) u79 79)⟩,⟨Z1888,(R Z5455 u22 22),Z1888,Z1888⟩,⟨Z2668,Z6614,Z2668,Z2668⟩,⟨Z3378,(R Z7495 u40 40),Z3378,Z3378⟩⟩,⟨⟨Z1127,Z4628,Z1127,Z1127⟩,⟨Z2083,(R (R Z5561 u23 23) u87 87),Z2083,Z2083⟩,⟨(R (R Z2811 u23 23) u63 63),(R Z6880 u64 64),(R (R Z2811 u23 23) u63 63),(R (R Z2811 u23 23) u63 63)⟩,⟨Z3609,(R Z7711 u64 64),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R (R Z7776 u40 40) u94 94),(R u65 Z26 65)⟩,⟨Z1254,Z4704,Z1254,Z1254⟩,⟨Z2176,Z5654,Z2176,Z2176⟩,⟨Z2867,(R Z6983 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z227 65),Z3842,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1504,Z5029,Z1504,Z1504⟩,⟨(R u109 Z2326 109),Z5755,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R (R Z7232 u40 40) u74 74),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4224 u79 79),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1774,(R Z5274 u79 79),Z1774,Z1774⟩,⟨(R u113 Z2553 113),(R (R Z6257 u16 16) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u127 Z3255 127),(R Z7374 u16 16),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z936,Z4494,Z936,Z936⟩,⟨(R Z1964 u40 40),(R Z5495 u22 22),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2719 113),(R Z6730 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3437,(R Z7587 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3688,(R Z7803 u40 40),(R u1 Z45 1)⟩,⟨(R (R (R u90 (R Z1359 u74 74) 90) u92 92) u94 94),(R Z4934 u79 79),(R (R (R u90 (R Z1359 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1359 u74 74) 90) u92 92) u94 94)⟩,⟨(R u43 Z2224 43),Z5676,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2884,(R (R Z7026 u40 40) u64 64),Z2884,Z2884⟩⟩,⟨⟨(R Z296 u72 72),Z3873,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1572,Z5049,Z1572,Z1572⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5780,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R Z3078 u64 64),(R (R Z7301 u16 16) u40 40),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z615 u74 74) u92 92),(R Z4325 u22 22),(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,⟨(R u107 Z1828 107),(R Z5299 u79 79),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R Z6414 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3301,(R (R Z7397 u16 16) u64 64),Z3301,Z3301⟩⟩,⟨⟨(R u84 Z1025 84),Z4536,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1991 u110 110),(R (R Z5529 u23 23) u87 87),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R Z2759 u22 22),(R Z6792 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩,⟨Z3501,Z7628,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R (R Z7836 u40 40) u64 64),(R u65 Z116 65)⟩,⟨Z1397,(R (R Z4971 u23 23) u87 87),Z1397,Z1397⟩,⟨(R u43 Z2245 43),Z5703,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2946,(R Z7081 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R (R Z4068 u23 23) u87 87),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (R Z5226 u23 23) u79 79) u87 87),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2502 49),Z5829,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u127 (R u109 Z3134 109) 127),(R (R Z7334 u16 16) u94 94),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u74 74) 78) u94 94) u110 110),(R Z4360 u22 22),(R (R (R u78 (R Z720 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z720 u74 74) 78) u94 94) u110 110)⟩,⟨Z1874,(R (R (R Z5427 u22 22) u23 23) u87 87),Z1874,Z1874⟩,⟨(R Z2651 u20 20),(R (R Z6534 u92 92) u94 94),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3324,(R Z7473 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R Z1068 u23 23),Z4574,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2038,(R (R Z5547 u23 23) u87 87),Z2038,Z2038⟩,⟨Z2780,(R Z6862 u64 64),Z2780,Z2780⟩,⟨Z3581,(R Z7674 u40 40),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z176,Z3810,Z176,Z176⟩,⟨(R (R Z1435 u20 20) u26 26),Z5004,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u107 Z2277 107),Z5728,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2982 90),(R Z7158 u40 40),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z481 u14 14),Z4112,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5256 u79 79),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),Z5978,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3186,(R (R (R Z7356 u16 16) u40 40) u92 92),Z3186,Z3186⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4404 u23 23) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 Z1898 45),(R Z5459 u22 22),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u84 Z2672 84),(R Z6658 u40 40),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3394,(R Z7531 u94 94),Z3394,Z3394⟩⟩,⟨⟨Z1134,Z4640,Z1134,Z1134⟩,⟨Z2092,(R (R Z5566 u23 23) u87 87),Z2092,Z2092⟩,⟨(R u127 Z2818 127),(R Z6900 u64 64),(R u127 Z2818 127),(R u127 Z2818 127)⟩,⟨Z3616,(R (R Z7737 u92 92) u94 94),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R (R Z7753 u64 64) u92 92),(R u1 Z8 1)⟩,⟨(R Z1145 u94 94),Z4660,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R Z2100 u72 72),(R (R Z5572 u23 23) u87 87),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2836 u87 87),(R (R Z6931 u16 16) u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u84 Z187 84),Z3818,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1468,Z5009,Z1468,Z1468⟩,⟨(R u45 Z2301 45),Z5738,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u90 Z2988 90),(R Z7166 u64 64),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4206 u79 79),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1744,(R Z5262 u79 79),Z1744,Z1744⟩,⟨(R u49 Z2526 49),(R Z6066 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3208 u94 94) u110 110),(R (R (R Z7361 u16 16) u64 64) u92 92),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨Z883,(R (R Z4411 u23 23) u87 87),Z883,Z883⟩,⟨(R u109 Z1924 109),(R Z5474 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),(R (R Z6671 u40 40) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3412,(R Z7540 u40 40),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,(R (R Z7784 u40 40) u94 94),(R u65 Z32 65)⟩,⟨(R u90 Z1281 90),(R (R Z4922 u22 22) u79 79),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R (R Z2203 u74 74) u110 110),Z5659,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨Z2873,(R Z7005 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z239 65),Z3849,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1513 u94 94),Z5034,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2332 45),Z5763,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R (R Z7261 u74 74) u94 94),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z579,(R Z4240 u79 79),Z579,Z579⟩,⟨Z1781,(R Z5283 u79 79),Z1781,Z1781⟩,⟨(R u113 Z2558 113),Z6298,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7383 u16 16) u40 40),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R Z962 u23 23),Z4516,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1970,(R Z5501 u22 22),Z1970,Z1970⟩,⟨Z2734,(R Z6747 u64 64),Z2734,Z2734⟩,⟨Z3464,(R Z7602 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R Z7814 u64 64),(R u65 Z68 65)⟩,⟨Z1365,(R Z4957 u22 22),Z1365,Z1365⟩,⟨(R u107 Z2230 107),Z5685,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2890,(R Z7055 u16 16),Z2890,Z2890⟩⟩,⟨⟨(R u8 Z307 8),Z3878,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R (R Z1594 u23 23) u63 63),(R (R Z5213 u22 22) u79 79),(R (R Z1594 u23 23) u63 63),(R (R Z1594 u23 23) u63 63)⟩,⟨Z2481,Z5800,Z2481,Z2481⟩,⟨(R Z3100 u92 92),(R Z7316 u16 16),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4349 u22 22),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1853,(R Z5305 u79 79),Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z6434,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3308,(R Z7428 u40 40),Z3308,Z3308⟩⟩,⟨⟨(R (R u84 Z1036 84) u92 92),Z4546,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R Z2017 u40 40),(R (R Z5535 u23 23) u87 87),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2769,(R Z6823 u40 40),Z2769,Z2769⟩,⟨Z3525,(R Z7642 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R (R Z7842 u40 40) u64 64),(R u65 Z127 65)⟩,⟨Z1403,(R (R Z4976 u23 23) u87 87),Z1403,Z1403⟩,⟨(R u43 Z2250 43),Z5713,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2958,(R Z7117 u64 64),Z2958,Z2958⟩⟩,⟨⟨Z406,Z4079,Z406,Z406⟩,⟨Z1660,(R (R (R Z5232 u23 23) u79 79) u87 87),Z1660,Z1660⟩,⟨(R u113 Z2509 113),Z5844,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7339 u16 16),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4382 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1880,(R Z5446 u22 22),Z1880,Z1880⟩,⟨(R u84 Z2661 84),(R Z6590 u94 94),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3339,(R (R Z7478 u40 40) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z1090 u87 87),Z4602,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z2047 u111 111),(R (R Z5553 u23 23) u87 87),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2785,(R Z6870 u40 40),Z2785,Z2785⟩,⟨Z3589,(R Z7684 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R (R Z7762 u64 64) u92 92),(R u65 Z19 65)⟩,⟨(R u8 Z1221 8),Z4684,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5577 u23 23) u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2847,(R Z6950 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u1 Z200 1),Z3827,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1474,Z5021,Z1474,Z1474⟩,⟨(R u45 Z2310 45),Z5743,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u90 Z2992 90),(R (R Z7176 u16 16) u74 74),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4211 u79 79),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1755,(R Z5266 u79 79),Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R Z6146 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u127 Z3239 127),(R (R Z7365 u16 16) u94 94),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4470,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1939,(R Z5481 u22 22),Z1939,Z1939⟩,⟨(R u49 Z2694 49),(R Z6698 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3418,(R Z7554 u40 40),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R (R Z7790 u64 64) u94 94),(R u1 Z38 1)⟩,⟨(R u90 Z1287 90),(R Z4927 u79 79),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2213 43),Z5664,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2877,(R Z7010 u40 40),Z2877,Z2877⟩⟩,⟨⟨(R u8 Z260 8),Z3860,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R Z1517 u94 94),Z5040,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5768,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3061,(R (R Z7272 u40 40) u74 74),Z3061,Z3061⟩⟩,⟨⟨(R Z590 u16 16),(R Z4248 u79 79),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u43 Z1801 43),(R Z5288 u79 79),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2578 49),(R Z6326 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u127 Z3294 127),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z982,Z4522,Z982,Z982⟩,⟨Z1976,(R (R Z5522 u23 23) u87 87),Z1976,Z1976⟩,⟨Z2745,(R Z6771 u16 16),Z2745,Z2745⟩,⟨Z3489,(R Z7611 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R Z7820 u40 40),(R u1 Z89 1)⟩,⟨Z1374,(R Z4962 u22 22),Z1374,Z1374⟩,⟨(R u107 Z2238 107),Z5691,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u49 Z2902 49),(R Z7060 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4056 u79 79),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u127 Z1611 127),(R (R Z5217 u22 22) u79 79),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R (R Z2485 u110 110) u111 111),Z5809,(R (R Z2485 u110 110) u111 111),(R (R Z2485 u110 110) u111 111)⟩,⟨(R Z3104 u92 92),(R (R Z7323 u16 16) u94 94),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4353 u22 22),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1862 u40 40),(R (R (R Z5420 u22 22) u23 23) u87 87),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2633,Z6462,Z2633,Z2633⟩,⟨Z3317,(R (R Z7455 u40 40) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R (R u84 Z1040 84) u92 92),Z4561,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z2025,(R (R Z5539 u23 23) u87 87),Z2025,Z2025⟩,⟨Z2773,(R (R Z6847 u64 64) u92 92),Z2773,Z2773⟩,⟨Z3553,(R (R Z7654 u40 40) u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z141,Z3774,(R Z7850 u64 64),Z141⟩,⟨(R Z1410 u92 92),Z4995,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2270 107),Z5719,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2971 u26 26),(R (R Z7139 u40 40) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u1 Z420 1),Z4092,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1673 u92 92) u94 94),(R Z5249 u79 79),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u113 Z2513 113),Z5855,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3158,(R (R Z7344 u16 16) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z815 78),(R (R Z4390 u23 23) u87 87),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1885,(R Z5450 u22 22),Z1885,Z1885⟩,⟨Z2665,(R (R Z6599 u64 64) u94 94),Z2665,Z2665⟩,⟨Z3357,(R Z7488 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z1122,Z4614,Z1122,Z1122⟩,⟨Z2078,(R (R Z5557 u23 23) u87 87),Z2078,Z2078⟩,⟨(R Z2808 u63 63),Z6876,(R Z2808 u63 63),(R Z2808 u63 63)⟩,⟨Z3602,(R (R Z7699 u40 40) u94 94),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,(R Z7771 u94 94),(R u65 Z23 65)⟩,⟨Z1242,Z4698,Z1242,Z1242⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5582 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z6976 u40 40),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3831,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1490,Z5025,Z1490,Z1490⟩,⟨(R u109 Z2323 109),Z5748,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3007 43),(R (R Z7196 u40 40) u74 74),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4216 u79 79),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1770,(R Z5271 u79 79),Z1770,Z1770⟩,⟨(R u113 Z2550 113),(R Z6218 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u127 Z3246 127),(R (R Z7371 u16 16) u40 40),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4484,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1960,(R Z5489 u22 22),Z1960,Z1960⟩,⟨(R u113 Z2713 113),(R Z6715 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3433,(R Z7572 u40 40),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3682,(R (R Z7796 u64 64) u94 94),(R u1 Z42 1)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R Z4931 u79 79),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u43 Z2218 43),Z5669,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2881,(R Z7022 u40 40),Z2881,Z2881⟩⟩,⟨⟨(R u78 Z290 78),Z3864,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1543 u14 14) u22 22),Z5045,(R (R Z1543 u14 14) u22 22),(R (R Z1543 u14 14) u22 22)⟩,⟨(R (R Z2456 u40 40) u64 64),Z5775,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R Z3075 u64 64),(R (R Z7289 u64 64) u74 74),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z612 u74 74) u92 92),(R (R (R Z4316 u22 22) u23 23) u87 87),(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,⟨(R u107 Z1818 107),(R Z5295 u79 79),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2590 49),Z6402,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R u127 Z3298 127),(R Z7392 u16 16),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u84 Z1019 84),Z4530,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1985,(R (R Z5526 u23 23) u87 87),Z1985,Z1985⟩,⟨Z2755,(R Z6784 u94 94),Z2755,Z2755⟩,⟨Z3496,(R Z7619 u40 40),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3756,(R Z7829 u64 64),(R u1 Z102 1)⟩,⟨Z1383,(R (R Z4968 u23 23) u87 87),Z1383,Z1383⟩,⟨Z2242,Z5698,Z2242,Z2242⟩,⟨(R u113 Z2928 113),(R Z7065 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4065 u23 23) u87 87),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1627,(R (R (R Z5223 u23 23) u79 79) u87 87),Z1627,Z1627⟩,⟨(R u49 Z2495 49),Z5821,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u45 Z3115 45),(R (R Z7331 u16 16) u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4357 u22 22),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1867,(R (R (R Z5424 u22 22) u23 23) u87 87),Z1867,Z1867⟩,⟨Z2640,Z6478,Z2640,Z2640⟩,⟨Z3321,(R Z7462 u40 40),Z3321,Z3321⟩⟩,⟨⟨(R (R Z1064 u22 22) u23 23),Z4568,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2032,(R (R Z5544 u23 23) u87 87),Z2032,Z2032⟩,⟨Z2777,(R Z6853 u94 94),Z2777,Z2777⟩,⟨Z3572,(R Z7667 u40 40),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3797,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1423,Z4999,Z1423,Z1423⟩,⟨(R u107 Z2274 107),Z5725,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2976 90),(R Z7151 u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z463,Z4106,Z463,Z463⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5253 u79 79),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2517 113),Z5864,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3181 u64 64),(R (R (R Z7353 u16 16) u92 92) u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4398 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1889,(R Z5456 u22 22),Z1889,Z1889⟩,⟨(R u84 Z2669 84),(R Z6630 u40 40),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3380,(R Z7506 u40 40),Z3380,Z3380⟩⟩,⟨⟨Z1128,Z4630,Z1128,Z1128⟩,⟨Z2086,(R (R Z5562 u23 23) u87 87),Z2086,Z2086⟩,⟨(R (R Z2812 u23 23) u63 63),(R Z6883 u64 64),(R (R Z2812 u23 23) u63 63),(R (R Z2812 u23 23) u63 63)⟩,⟨Z3613,(R (R Z7722 u40 40) u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3658,(R Z7778 u94 94),(R u65 Z27 65)⟩,⟨(R Z1275 u26 26),Z4710,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2177,Z5655,Z2177,Z2177⟩,⟨Z2868,(R (R Z6992 u92 92) u94 94),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z231 65),Z3843,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1505,Z5030,Z1505,Z1505⟩,⟨(R u109 Z2327 109),Z5757,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3033 107),(R (R Z7237 u64 64) u74 74),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4232 u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1775,(R Z5275 u79 79),Z1775,Z1775⟩,⟨(R u113 Z2554 113),(R Z6266 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u127 (R Z3258 u111 111) 127),(R (R Z7376 u16 16) u64 64),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z4496,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R Z1965 u40 40),(R Z5496 u22 22),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2720 113),(R Z6732 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3439,(R Z7593 u92 92),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R Z7804 u40 40),(R u65 Z62 65)⟩,⟨Z1360,(R Z4935 u79 79),Z1360,Z1360⟩,⟨(R u43 Z2225 43),Z5677,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2885,(R Z7030 u64 64),Z2885,Z2885⟩⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨Z1573,Z5054,Z1573,Z1573⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5781,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3089,(R Z7303 u16 16),Z3089,Z3089⟩⟩,⟨⟨(R Z616 u92 92),(R Z4326 u22 22),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1833,(R Z5300 u79 79),Z1833,Z1833⟩,⟨(R u113 Z2604 113),Z6418,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3302,(R Z7402 u94 94),Z3302,Z3302⟩⟩,⟨⟨(R u84 Z1027 84),Z4538,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1993 u110 110),(R (R Z5530 u23 23) u87 87),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R Z2760 u22 22),(R Z6797 u94 94),(R Z2760 u22 22),(R Z2760 u22 22)⟩,⟨Z3506,(R Z7629 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R Z7837 u40 40),(R u65 Z117 65)⟩,⟨Z1398,(R (R Z4972 u23 23) u87 87),Z1398,Z1398⟩,⟨(R u43 Z2246 43),Z5705,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2947,(R Z7089 u40 40),Z2947,Z2947⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z4074,(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R (R Z5227 u23 23) u79 79) u87 87),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z5830,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3137 109),(R Z7335 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R (R Z4374 u23 23) u87 87),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1875,(R (R (R Z5428 u22 22) u23 23) u87 87),Z1875,Z1875⟩,⟨(R Z2652 u20 20),(R (R Z6546 u40 40) u92 92),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3325,(R Z7474 u40 40),Z3325,Z3325⟩⟩,⟨⟨Z1076,Z4576,Z1076,Z1076⟩,⟨Z2041,(R (R Z5548 u23 23) u87 87),Z2041,Z2041⟩,⟨Z2781,(R Z6863 u40 40),Z2781,Z2781⟩,⟨Z3582,(R Z7675 u40 40),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3811,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1437 u20 20) u26 26),Z5005,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u107 Z2278 107),Z5729,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2984,(R Z7159 u40 40),Z2984,Z2984⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z4116,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5258 u79 79),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,(R Z5994 u94 94),Z2522,Z2522⟩,⟨Z3189,(R (R Z7357 u16 16) u92 92),Z3189,Z3189⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4406 u23 23) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1899 45),(R Z5460 u22 22),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u84 Z2673 84),(R Z6666 u40 40),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3395,(R (R Z7533 u40 40) u94 94),Z3395,Z3395⟩⟩,⟨⟨Z1137,Z4642,Z1137,Z1137⟩,⟨Z2096,(R (R Z5567 u23 23) u87 87),Z2096,Z2096⟩,⟨Z2819,(R Z6905 u74 74),Z2819,Z2819⟩,⟨Z3617,(R (R Z7738 u92 92) u94 94),Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41364 ok41364)
