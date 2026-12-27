import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s39718 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 127554087092272) (lf 57349)) (node (lf 8412526040113556504708) (lf 1080987068958376032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 990906280989769924) (lf 9371810767442782191646) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68727060930637) (lf 14966587475) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13490004103) (lf 83565232750616) (lf 90167201693732) (lf 13490004103)) (node (lf 103915460010125) (lf 123155503644696) (lf 103915460010125) (lf 103915460010125)) (node (lf 134155184144532) (lf 8855364989270316662824) (lf 134155184144532) (lf 134155184144532)) (node (lf 136905641320629) (lf 1826872) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 87970460827784) (lf 100066161614878) (lf 104457765847088) (lf 87970460827784)) (node (lf 35737953542185) (lf 1080956277062172700) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321693) (lf 123158187999296) (lf 6510321693) (lf 6510321693)) (node (lf 139105000128732) (lf 738678309214519308) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1269787) (lf 864790095440904244) (lf 1099005865044639848) (lf 1269787)) (node (lf 15369576645) (lf 1144037459110920220) (lf 15369576645) (lf 15369576645)) (node (lf 15638241445) (lf 1117002670965456968) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 10738630676) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597579) (lf 3309923) (lf 12617777260) (lf 1597579)) (node (lf 22542605918217) (lf 711652306021744664) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532717199) (lf 9298239963929923944478) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192090831) (lf 1099000914021089292) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2885804043) (lf 864780748853870616) (lf 134151425392676) (lf 2885804043)) (node (lf 1466419) (lf 1008906382290452504) (lf 1466419) (lf 1466419)) (node (lf 2023641) (lf 112161729380396) (lf 2023641) (lf 2023641)) (node (lf 8523817079) (lf 884819) (lf 8523817079) (lf 8523817079))) (node (node (lf 15944596496389) (lf 900812289282998307) (lf 13959299120) (lf 15944596496389)) (node (lf 1414197356559417370) (lf 13825064988) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 2089183) (lf 139651802185806) (lf 2089183) (lf 2089183)) (node (lf 1148555360443547838) (lf 765688905688498188) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1302559) (lf 109964250497096) (lf 15570141288) (lf 1302559)) (node (lf 57729796874309) (lf 9150341752166807830558) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 7527172407557188288576) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 81367618945044) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3375473) (lf 747687701855387684) (lf 11074084997)) (node (lf 57727649128457) (lf 86871619387416) (lf 57727649128457) (lf 57727649128457)) (node (lf 62128917192781) (lf 819754099502645288) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 1004393987374891044) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9887797112474035109892) (lf 107213658325020) (lf 93462246850602) (lf 9887797112474035109892)) (node (lf 64324987412517) (lf 9371864807339775852568) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843417) (lf 9371846803936382615596) (lf 1843417) (lf 1843417)) (node (lf 66528306077753) (lf 90169080578056) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2080563207) (lf 1008913530458210348) (lf 114361155321906) (lf 2080563207)) (node (lf 140200686117047) (lf 105565330604060) (lf 140200686117047) (lf 140200686117047)) (node (lf 876647) (lf 1116992775226589236) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 97865930522636) (lf 3211529) (lf 3211529))) (node (node (lf 15100813471) (lf 918841539252813888) (lf 15100813471) (lf 15100813471)) (node (lf 128107668906181) (lf 112160789856286) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803301) (lf 9371873836529263165504) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506491) (lf 855787293226024980) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355786375) (lf 3539321) (lf 882795691481890852) (lf 13355786375)) (node (lf 1053936882281627786) (lf 7527028270378879615000) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15101206729) (lf 8855301938875533361192) (lf 15101206729) (lf 15101206729)) (node (lf 16443662515) (lf 122607492284464) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 131948912074780) (lf 9002866885365735079978) (lf 13892706443)) (node (lf 134702322458773) (lf 100066161573916) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007691) (lf 123157382692916) (lf 1007691) (lf 1007691)) (node (lf 1024123) (lf 9127264264) (lf 1024123) (lf 1024123))) (node (node (lf 10330573028832560988180) (lf 15033983072) (lf 114356457701432) (lf 10330573028832560988180)) (node (lf 106115624304800) (lf 918844280247222300) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990851) (lf 9298167918430513791028) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 130851279847436) (lf 3293461) (lf 3293461))) (node (node (lf 29140078370853) (lf 1135017068199903304) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893197963) (lf 864791194616987678) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 9372062992111659581512) (lf 1925227) (lf 1925227)) (node (lf 3408201) (lf 765703206855852070) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 1310768) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 1135030259721961539) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 990904631520952460) (lf 9150485867354883948574) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110016824881924623630630956) (lf 122608164077576) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11342520453) (lf 734173610880778264) (lf 855787294299766820) (lf 11342520453)) (node (lf 103365704237196) (lf 139648178307096) (lf 103365704237196) (lf 103365704237196)) (node (lf 729111) (lf 9150593959243499175976) (lf 729111) (lf 729111)) (node (lf 16980582645) (lf 1540179) (lf 16980582645) (lf 16980582645))) (node (node (lf 114359947870344) (lf 878307491057238046) (lf 134148203675696) (lf 114359947870344)) (node (lf 66524279119913) (lf 11543085084) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843421) (lf 139650862661696) (lf 1843421) (lf 1843421)) (node (lf 1139548161054572732) (lf 87970326347788) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 2080595979) (lf 918841538447507508) (lf 16376103028) (lf 2080595979)) (node (lf 8412634141899923931268) (lf 1135043453861691420) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 1080976072969683020) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 738671706507608084) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3211625) (lf 12751994942) (lf 872488965)) (node (lf 57727649128487) (lf 100065758904344) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092566125297806) (lf 9372080983420424912926) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485263) (lf 122605076348942) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11476770955) (lf 918841536568459288) (lf 1044926379994775590) (lf 11476770955)) (node (lf 133602810945683) (lf 7379562404179991855128) (lf 133602810945683) (lf 133602810945683)) (node (lf 1826967) (lf 136350985551916) (lf 1826967) (lf 1826967)) (node (lf 16712130803) (lf 6051162634893771505672) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516071190675) (lf 1008898686447255592) (lf 15972810800) (lf 99516071190675)) (node (lf 139101174472877) (lf 16912449564) (lf 139101174472877) (lf 139101174472877)) (node (lf 12986944728738600517712) (lf 139653010145376) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162371) (lf 7010528436916257636364) (lf 3162371) (lf 3162371))) (node (node (lf 10551960982613777367054) (lf 123157516910659) (lf 16375513196) (lf 10551960982613777367054)) (node (lf 99135754527527676485877828) (lf 6641602572536254922782) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642281) (lf 9150485886046581620800) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244337) (lf 9932505108) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221601413) (lf 3178869) (lf 765702099828031524) (lf 13221601413)) (node (lf 128104447402121) (lf 7379409281792660979736) (lf 128104447402121) (lf 128104447402121)) (node (lf 132505178595533) (lf 8855247895680004816936) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129722695729) (lf 122608164306980) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9887797121271134789636) (lf 548892) (lf 1098971775351783466) (lf 9887797121271134789636)) (node (lf 64325255864341) (lf 9298167903037351002136) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101272265) (lf 9371864818334892130348) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543862660726840) (lf 91268592222216) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12282175639) (lf 13087703092) (lf 134152364916786) (lf 12282175639)) (node (lf 139650863194294) (lf 123157516910620) (lf 139650863194294) (lf 139650863194294)) (node (lf 1892581) (lf 7527136372163099492404) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 9395699724) (lf 3178765) (lf 3178765))) (node (node (lf 123708011454617) (lf 1080971125838446656) (lf 123708011454617) (lf 123708011454617)) (node (lf 8560262142083443769540) (lf 138549069316126) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899561) (lf 9150666030031676768320) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408193) (lf 104463537258516) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 1098968476816900132) (lf 13356032135)) (node (lf 26941055131661) (lf 94568200896536) (lf 26941055131661) (lf 26941055131661)) (node (lf 680003) (lf 7527172394363048755240) (lf 680003) (lf 680003)) (node (lf 2007157) (lf 122608297689136) (lf 2007157) (lf 2007157))) (node (node (lf 113810124955787) (lf 136352529055772) (lf 127554758180906) (lf 113810124955787)) (node (lf 1098981675319459988) (lf 927828389891653660) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827037) (lf 139650057355316) (lf 1827037) (lf 1827037)) (node (lf 16980599027) (lf 12617580552) (lf 16980599027) (lf 16980599027))) (node (node (lf 84122774184073) (lf 16643981379) (lf 15570108472) (lf 84122774184073)) (node (lf 12953551008) (lf 1135017065582231580) (lf 12953551008) (lf 12953551008)) (node (lf 7315726437) (lf 9372026952319524274228) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 738668407435853838) (lf 3424537) (lf 3424537))) (node (node (lf 88255274414891845003001860) (lf 927853686511222860) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928551710733) (lf 1008906382693105694) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960491) (lf 9372026965513663807564) (lf 7449960491) (lf 7449960491)) (node (lf 3375437) (lf 93469226172458) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 12617777208) (lf 1335429)) (node (lf 819747502366670982) (lf 1117024662070427760) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 61028331806735) (lf 8855355976573503766558) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574823) (lf 14966390792) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13490135177) (lf 774708756306296856) (lf 12617809956) (lf 13490135177)) (node (lf 62126769446957) (lf 7527082313574408159256) (lf 62126769446957) (lf 62126769446957)) (node (lf 778311) (lf 9372026945722454507560) (lf 778311) (lf 778311)) (node (lf 16712114357) (lf 122608700719172) (lf 16712114357) (lf 16712114357))) (node (node (lf 10134659219) (lf 1116982328389730334) (lf 12617351216) (lf 10134659219)) (node (lf 66524816023577) (lf 1080958476085461020) (lf 66524816023577) (lf 66524816023577)) (node (lf 2072797) (lf 138551887888456) (lf 2072797) (lf 2072797)) (node (lf 14093884496544902398014) (lf 6567779557548658819084) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671579275) (lf 1116999922052169780) (lf 12751568958) (lf 10671579275)) (node (lf 13893181639) (lf 6641584558137745408030) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 1117015865104990304) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 738671709997269012) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 1071984265401319528) (lf 1409392645)) (node (lf 31339370061861) (lf 927825091356753944) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535523156041) (lf 105564391079976) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080995317913796814) (lf 122605479493652) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13624270987) (lf 1116999920173121560) (lf 11140530214) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 8855301930079440338968) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568620961942) (lf 9150395803058917769260) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 17114783987) (lf 765699906710355976) (lf 17114783987) (lf 17114783987))) (node (node (lf 10268876933) (lf 1116985077504344104) (lf 97863783088178) (lf 10268876933)) (node (lf 138551351550124) (lf 900818886352863260) (lf 138551351550124) (lf 138551351550124)) (node (lf 1013431976714764496) (lf 138555109113976) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260675) (lf 76969572433932) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627843104918) (lf 136351656992888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135754527527676485861384) (lf 8264916051025648255006) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807456308923179341512744) (lf 8265060184905422045248) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3277107) (lf 801722104780570644) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7231862348606289805445) (lf 3342709) (lf 7010528450110397169700) (lf 7231862348606289805445)) (node (lf 1044928033423917192) (lf 9150296712871999160344) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15101206735) (lf 1008906383364194344) (lf 15101206735) (lf 15101206735)) (node (lf 13577312605488242360368) (lf 14966620196) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13758472325) (lf 13087719452) (lf 97867943788586) (lf 13758472325)) (node (lf 103915996995749) (lf 9372026936926361485336) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564270233) (lf 9150666019036560490540) (lf 14564270233) (lf 14564270233)) (node (lf 136905708437720) (lf 855758700152225800) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12282224791) (lf 1597622) (lf 12617351224) (lf 12282224791)) (node (lf 139650796011678) (lf 900825483422728220) (lf 139650796011678) (lf 139650796011678)) (node (lf 1876131) (lf 9150449850652492824628) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 12617613324) (lf 3326221) (lf 3326221))) (node (node (lf 319523) (lf 1144019869408149568) (lf 319523) (lf 319523)) (node (lf 8560262142083443769480) (lf 7379508364282998194206) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789159081) (lf 9372062987713613070400) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522881) (lf 765702107344224292) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740061028098481635332) (lf 3539325) (lf 7674647265562168016932) (lf 9740061028098481635332)) (node (lf 59926403964941) (lf 9150359763266782461976) (lf 59926403964941) (lf 59926403964941)) (node (lf 16443482309) (lf 9298059825442386935848) (lf 16443482309) (lf 16443482309)) (node (lf 68727597867109) (lf 130856849883184) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14026924173) (lf 756694358199435294) (lf 134151828045866) (lf 14026924173)) (node (lf 105015642742935) (lf 1134993975837704220) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056415) (lf 15033876576) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 114358336749576) (lf 2072701) (lf 2072701))) (node (node (lf 119307280490633) (lf 17046683683) (lf 104466221989950) (lf 119307280490633)) (node (lf 1630403) (lf 1135019264605519900) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 900825490804768832) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 12617629710) (lf 3375389) (lf 3375389))) (node (node (lf 99517145063557) (lf 1135019267223158860) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928551661581) (lf 1144014371514466334) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 9298240000213807661152) (lf 16040943787) (lf 16040943787)) (node (lf 3408207) (lf 882798996190953514) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 10738303032) (lf 1335431)) (node (lf 1035927981061849222) (lf 1144050655733727352) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100948774286038799349235726) (lf 8855446048566051340318) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503521126143666995278) (lf 122604942131212) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1138699) (lf 810737553325326360) (lf 8560226089090658467876) (lf 1138699)) (node (lf 1369155862660481064) (lf 9371756720948718764056) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 974871) (lf 98967589650476) (lf 974871) (lf 974871)) (node (lf 16443547829) (lf 1071984269629177960) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013756563) (lf 1144021518340046878) (lf 1098982770468175920) (lf 12013756563)) (node (lf 4228276267) (lf 1490972) (lf 4228276267) (lf 4228276267)) (node (lf 1040479) (lf 138552156323916) (lf 1040479) (lf 1040479)) (node (lf 140204578889967) (lf 738667311950757900) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1279072873654468628) (lf 105565330604067) (lf 13154222148) (lf 1279072873654468628)) (node (lf 13893165191) (lf 7527028273677414498334) (lf 13893165191) (lf 13893165191)) (node (lf 16577847527) (lf 1144046258962284656) (lf 16577847527) (lf 16577847527)) (node (lf 3326247) (lf 7010528441314304147476) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3342701) (lf 1310828) (lf 4630683653)) (node (lf 57728185999397) (lf 1134990677302804504) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843434569) (lf 131952670539816) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 114359947386960) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 1143997876692082712) (lf 114360350015526) (lf 1155085)) (node (lf 31339638579237) (lf 8855337958876459368472) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288921) (lf 1144014372453990444) (lf 6510288921) (lf 6510288921)) (node (lf 16577781943) (lf 6125057697579801018376) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 11544059948) (lf 1044938479589195826) (lf 1237015)) (node (lf 8523358271) (lf 1080962874132037660) (lf 8523358271) (lf 8523358271)) (node (lf 1013431976446263456) (lf 918834391621926964) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3350935) (lf 1098955282677366796) (lf 3350935) (lf 3350935))) (node (node (lf 10805829785) (lf 139651064447102) (lf 10805829785) (lf 10805829785)) (node (lf 128107132035271) (lf 98966650126366) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404841) (lf 9371864829330008408128) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178809) (lf 936830091722686484) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4764852231) (lf 3424633) (lf 801730896981262372) (lf 4764852231)) (node (lf 10994736873683535806474) (lf 6641584554839210524696) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 132506252353741) (lf 7379562412976084877352) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175186128) (lf 122606687453222) (lf 16175186128) (lf 16175186128))) (node (node (lf 43432789794823) (lf 112161125400604) (lf 855787294702420010) (lf 43432789794823)) (node (lf 134702322573461) (lf 756691601501437980) (lf 134702322573461) (lf 134702322573461)) (node (lf 761883) (lf 105565196386356) (lf 761883) (lf 761883)) (node (lf 2056315) (lf 9127198728) (lf 2056315) (lf 2056315))) (node (node (lf 31337759301653) (lf 13691543628) (lf 1071961172301299768) (lf 31337759301653)) (node (lf 175926223028272) (lf 1080969471201902620) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892515) (lf 9150503893848021368884) (lf 1892515) (lf 1892515)) (node (lf 3293455) (lf 107761535320076) (lf 3293455) (lf 3293455))) (node (node (lf 1368227) (lf 1008916278633300040) (lf 1368227) (lf 1368227)) (node (lf 5167996939) (lf 8855247890182446678046) (lf 5167996939) (lf 5167996939)) (node (lf 8855486620552901755048) (lf 9150593976835685220424) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227973) (lf 1044925284241702948) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740205152083657170950) (lf 3441023) (lf 103365099323428) (lf 9740205152083657170950)) (node (lf 59926403915789) (lf 105563317338136) (lf 59926403915789) (lf 59926403915789)) (node (lf 134155184308420) (lf 8855355982071061905448) (lf 134155184308420) (lf 134155184308420)) (node (lf 13724918087124272316468) (lf 122608297689144) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10805682313) (lf 10603749406) (lf 97863783039024) (lf 10805682313)) (node (lf 1107989974220161174) (lf 100066832744476) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1126021967398912154) (lf 17047142526) (lf 1126021967398912154) (lf 1126021967398912154)) (node (lf 1711436586065690716) (lf 6272559594774731063308) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 972865490711134356) (lf 100067638149155) (lf 1044942878306795588) (lf 972865490711134356)) (node (lf 11953940559313576148996) (lf 1117005965339246620) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564517) (lf 1080969475899916352) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 87970862792724) (lf 3490077) (lf 3490077))) (node (node (lf 6641602578041397330052) (lf 1135020366734786638) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912724082829) (lf 8265006123018195828766) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930667) (lf 9372081019704308629600) (lf 68727060930667) (lf 68727060930667)) (node (lf 3539279) (lf 1098971778305130538) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 10738303024) (lf 90117)) (node (lf 1324080283297005574) (lf 1117015863829921888) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 8117504253868195217548) (lf 7527172388865490616350) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930605) (lf 1004392885984198664) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 92919001325703) (lf 89620398440472) (lf 1071946878650089508) (lf 92919001325703)) (node (lf 846771849111306380) (lf 131951596797976) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 729171) (lf 9150512894450206359592) (lf 729171) (lf 729171)) (node (lf 16980549875) (lf 122609506680912) (lf 16980549875) (lf 16980549875))) (node (node (lf 936836692953890952) (lf 100066498166814) (lf 114354578456624) (lf 936836692953890952)) (node (lf 35737953542169) (lf 1116985074618007580) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369933) (lf 131954281152576) (lf 8389369933) (lf 8389369933)) (node (lf 139105000128700) (lf 765699906978791436) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 2080612379) (lf 878307492533633076) (lf 15570796648) (lf 2080612379)) (node (lf 13490495621) (lf 1117024657037197340) (lf 13490495621) (lf 13490495621)) (node (lf 16443547845) (lf 1135017069474971720) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 6272631656766815633428) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335443) (lf 3342691) (lf 134153036365940) (lf 1335443)) (node (lf 57727112241189) (lf 756688302966538264) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532684431) (lf 9372026940224896368670) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735783) (lf 9395920908) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5033517067) (lf 878307490654584856) (lf 93469628776486) (lf 5033517067)) (node (lf 11289920812058490978322) (lf 1116992773347541016) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1777815) (lf 113261241024556) (lf 1777815) (lf 1777815)) (node (lf 8121147495) (lf 1826924) (lf 8121147495) (lf 8121147495))) (node (node (lf 29139004497941) (lf 900812289283219496) (lf 15570108464) (lf 29139004497941)) (node (lf 11585104751532353863706) (lf 15033171996) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1826975) (lf 131956428636256) (lf 1826975) (lf 1826975)) (node (lf 1148555359906676926) (lf 6567806579146423091212) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10551960965571011592206) (lf 112163273752652) (lf 130857453863016) (lf 10551960965571011592206)) (node (lf 44535120437257) (lf 9297915704756752678942) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 7600959383852160712768) (lf 1908841) (lf 1908841)) (node (lf 3326251) (lf 103364025516052) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 7674593222366639472676) (lf 13221568645)) (node (lf 57728185999369) (lf 6641539518842936737816) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192777) (lf 7084360464600666636328) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913457) (lf 1004396186398179364) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9887797121270128132100) (lf 107213926793244) (lf 103365501911082) (lf 9887797121270128132100)) (node (lf 64324987412501) (lf 9371873814539030609944) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777865) (lf 7600977387255553949740) (lf 1777865) (lf 1777865)) (node (lf 13872496543863466164312) (lf 747672308155727880) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10268893331) (lf 1116987276527599660) (lf 127555295051826) (lf 10268893331)) (node (lf 140200686117023) (lf 109963377180700) (lf 140200686117023) (lf 140200686117023)) (node (lf 942183) (lf 1135007173736103988) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 103363488710668) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454623) (lf 927847087293972544) (lf 123708011454623) (lf 123708011454623)) (node (lf 128106595131529) (lf 123155906297886) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 8855446067257749012544) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522875) (lf 1098981673104474132) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 936838887815643172) (lf 11208351879)) (node (lf 128654337392778) (lf 8264898033328603856920) (lf 128654337392778) (lf 128654337392778)) (node (lf 16174948553) (lf 9150449844055423057960) (lf 16174948553) (lf 16174948553)) (node (lf 16577880243) (lf 14965735472) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671480967) (lf 131954482479132) (lf 104465013653546) (lf 10671480967)) (node (lf 1098981675319574692) (lf 864777994168942620) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 614427) (lf 131953475846196) (lf 614427) (lf 614427)) (node (lf 8523833451) (lf 882808890184990728) (lf 8523833451) (lf 8523833451))) (node (node (lf 10330573028832560988168) (lf 16107724912) (lf 13959299128) (lf 10330573028832560988168)) (node (lf 12953567420) (lf 927851479636181020) (lf 12953567420) (lf 12953567420)) (node (lf 1990819) (lf 9371954894725486215220) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 134149814779916) (lf 3326229) (lf 3326229))) (node (node (lf 88253503491431971867082756) (lf 1135017070347386952) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8634004080183119200394) (lf 900819991636017182) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 9372081006510169096264) (lf 7449976939) (lf 7449976939)) (node (lf 3424585) (lf 91270202982438) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 103366039699506) (lf 1106053)) (node (lf 100616656707719) (lf 1135030264486920288) (lf 100616656707719) (lf 100616656707719)) (node (lf 990906280989720716) (lf 9298059819944828796958) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 110016382146554406048989228) (lf 1044957718224109576) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13490004101) (lf 878288798956634136) (lf 936852087592583204) (lf 13490004101)) (node (lf 103365704188044) (lf 819754098428903448) (lf 103365704188044) (lf 103365704188044)) (node (lf 680007) (lf 9298167911833444024360) (lf 680007) (lf 680007)) (node (lf 139104933028021) (lf 1827004) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 114359947853960) (lf 900827138461597726) (lf 458800) (lf 114359947853960)) (node (lf 66524279119897) (lf 810742494416699420) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101305037) (lf 123158724870216) (lf 15101305037) (lf 15101305037)) (node (lf 139104597278908) (lf 10738565132) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 253979) (lf 1008905283517022260) (lf 7674728344649111994430) (lf 253979)) (node (lf 1630279) (lf 1144050653250650140) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 1117004869988712524) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 846766899831537684) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3228009) (lf 13154648132) (lf 1409359877)) (node (lf 31338833174537) (lf 864774695634042904) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092566125265038) (lf 94569274638376) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773452495) (lf 1004417075643023374) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13624254603) (lf 1008895936929988632) (lf 11140464678) (lf 13624254603)) (node (lf 133602945163411) (lf 7527136356769936703512) (lf 133602945163411) (lf 133602945163411)) (node (lf 2023623) (lf 138550008840236) (lf 2023623) (lf 2023623)) (node (lf 17114800375) (lf 630578718380752904) (lf 17114800375) (lf 17114800375))) (node (node (lf 10268876947) (lf 1008898681950724136) (lf 16375513136) (lf 10268876947)) (node (lf 139100905971885) (lf 17046683676) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401457348696) (lf 136355548954736) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3187075) (lf 765688909715030028) (lf 3187075) (lf 3187075))) (node (node (lf 105014166282391) (lf 123158390030432) (lf 105014166282391) (lf 105014166282391)) (node (lf 99135164195684672269221896) (lf 819749700784979998) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129453998121) (lf 9298059838636526469184) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309873) (lf 801722101290909716) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074183301) (lf 3228021) (lf 6567806592340562624548) (lf 11074183301)) (node (lf 128104447385737) (lf 7526983234382605828120) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027448525) (lf 9150395800859894513704) (lf 14027448525) (lf 14027448525)) (node (lf 62129722499121) (lf 1004407181514620964) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11610988683) (lf 1597468) (lf 11408900138) (lf 11610988683)) (node (lf 64324987297813) (lf 9371954879332323426328) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711950553) (lf 8265069181109560524844) (lf 16711950553) (lf 16711950553)) (node (lf 13872496542763149099064) (lf 765686706665242632) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10671546515) (lf 1490979) (lf 104466221613112) (lf 10671546515)) (node (lf 1144019871287656606) (lf 136351656640540) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925349) (lf 7600923348458071916596) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 855787292689154060) (lf 3195149) (lf 3195149))) (node (node (lf 15101075617) (lf 1116998271643877440) (lf 15101075617) (lf 15101075617)) (node (lf 7969930299079227113608) (lf 139648580960286) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108474212521) (lf 9298239982621621616704) (lf 128108474212521) (lf 128108474212521)) (node (lf 3440961) (lf 9932996628) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 11006246948) (lf 7305658333200028598407)) (node (lf 59926672416811) (lf 6641602569237720039448) (lf 59926672416811) (lf 59926672416811)) (node (lf 942163) (lf 7600959370658021179432) (lf 942163) (lf 942163)) (node (lf 68727597867123) (lf 122609505796144) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 927828394254614662) (lf 138551552344092) (lf 1098971775352274986) (lf 927828394254614662)) (node (lf 105015642841255) (lf 1008893184392282140) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810635) (lf 12886392896) (lf 1810635) (lf 1810635)) (node (lf 16980599019) (lf 855758703239348232) (lf 16980599019) (lf 16980599019))) (node (node (lf 88520954929289) (lf 16644595832) (lf 134148204101688) (lf 88520954929289)) (node (lf 565315) (lf 1144024264971190300) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 9298276004821570879540) (lf 7852597349) (lf 7852597349)) (node (lf 3473689) (lf 93468018163726) (lf 3473689) (lf 3473689))) (node (node (lf 99517413531813) (lf 1008918477656555596) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928820162629) (lf 1080963976731164702) (lf 59928820162629) (lf 59928820162629)) (node (lf 7181262891) (lf 9372062994310682837068) (lf 7181262891) (lf 7181262891)) (node (lf 3391821) (lf 801734202898137130) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 104464342564920) (lf 1597573)) (node (lf 1035927981128999074) (lf 1135039060579942512) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 61028197556295) (lf 9371864810638310735902) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574799) (lf 1004384090159480844) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13490266249) (lf 878296495538143256) (lf 855774096402137124) (lf 13490266249)) (node (lf 62126769446953) (lf 8264952076524132401176) (lf 62126769446953) (lf 62126769446953)) (node (lf 778263) (lf 9298275998224501112872) (lf 778263) (lf 778263)) (node (lf 16980549861) (lf 13154017348) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094675) (lf 1134996726899245086) (lf 130854501072944) (lf 10403094675)) (node (lf 66524279021593) (lf 1116987273641295900) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353229) (lf 139651399532616) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544365527102) (lf 738667308461096972) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 86871821664394) (lf 1135014320561684532) (lf 134153170223166) (lf 86871821664394)) (node (lf 15503794375) (lf 819747501761691678) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 1135030263614505056) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 9002749779680795328532) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3195245) (lf 15570567272) (lf 2483134469)) (node (lf 26940786647049) (lf 1008889885857382424) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412365) (lf 109962437656616) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144046262788374734) (lf 14966587440) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 11476885643) (lf 1135014318682636312) (lf 12617826342) (lf 11476885643)) (node (lf 1089970077883973778) (lf 9150449835259330035736) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1777753) (lf 9371756731943835041836) (lf 1777753) (lf 1777753)) (node (lf 16577880247) (lf 87970057486344) (lf 16577880247) (lf 16577880247))) (node (node (lf 12147957909) (lf 1135014319756378152) (lf 1098976173398360114) (lf 12147957909)) (node (lf 138551150149804) (lf 918833285130780700) (lf 138551150149804) (lf 138551150149804)) (node (lf 8302034753247350751392) (lf 139654620758136) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3285391) (lf 103363488645132) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627843104910) (lf 136352529563768) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912455614661) (lf 8855211861385427648542) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205487591464) (lf 8855355995265201438784) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309875) (lf 9002812830075578630164) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1006706695) (lf 3252619) (lf 765702103854563364) (lf 1006706695)) (node (lf 127554691580040) (lf 9297870665461944008728) (lf 127554691580040) (lf 127554691580040)) (node (lf 16174948559) (lf 1116992774421282856) (lf 16174948559) (lf 16174948559)) (node (lf 132507192074449) (lf 122606686961702) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13758734477) (lf 105564055535644) (lf 855777391849963562) (lf 13758734477)) (node (lf 103915996995733) (lf 9298275989428408090648) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711884953) (lf 9372026947921477763116) (lf 16711884953) (lf 16711884953)) (node (lf 1121531563521933528) (lf 936823494652854280) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12282159239) (lf 12886237248) (lf 134153036005432) (lf 12282159239)) (node (lf 1581121) (lf 918839882200645660) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 9298023803242437673012) (lf 1925351) (lf 1925351)) (node (lf 3162383) (lf 7674701295563557027852) (lf 3162383) (lf 3162383))) (node (node (lf 352291) (lf 1144021520621748288) (lf 352291) (lf 352291)) (node (lf 8560262142083443753096) (lf 7527082316872943042590) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835670185) (lf 9372081002112122585152) (lf 136904835670185) (lf 136904835670185)) (node (lf 3547567) (lf 90170691289124) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143286557491204) (lf 3359103) (lf 801730900873592868) (lf 9740205143286557491204)) (node (lf 26941055082509) (lf 9371720692151699734552) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832672917) (lf 9371846801737359360040) (lf 14832672917) (lf 14832672917)) (node (lf 68727597867061) (lf 1826864) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10805698697) (lf 878296495940796446) (lf 97860293378096) (lf 10805698697)) (node (lf 135802505322663) (lf 1144001175226662940) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056395) (lf 16107618416) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347548) (lf 127552476479496) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 119307817394313) (lf 17046986878) (lf 1098982775300456510) (lf 119307817394313)) (node (lf 1663171) (lf 1144026463994478620) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 918839889314283584) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 9530343438) (lf 3391773) (lf 3391773))) (node (node (lf 125906229469349) (lf 1135019269370642508) (lf 125906229469349) (lf 125906229469349)) (node (lf 100344827939109294114947140) (lf 7379562407478526738462) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846250155) (lf 9372026976508780085344) (lf 16846250155) (lf 16846250155)) (node (lf 3440975) (lf 936842191719497770) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597575) (lf 3195235) (lf 134151156957240) (lf 1597575)) (node (lf 1384489) (lf 1144050657881211000) (lf 1384489) (lf 1384489)) (node (lf 131405666967751) (lf 9150593953745941037086) (lf 131405666967751) (lf 131405666967751)) (node (lf 13503584177088541573198) (lf 1004407179904008204) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1006739467) (lf 878300893584719896) (lf 127554355527716) (lf 1006739467)) (node (lf 1369155863667154988) (lf 864791194214334488) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 103367511432038938879508502) (lf 12215222316) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9298276040563618513076) (lf 15570108499) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 801725406134829203) (lf 13087604776) (lf 12751192112) (lf 801725406134829203)) (node (lf 8254906411) (lf 12885426204) (lf 8254906411) (lf 8254906411)) (node (lf 778271) (lf 139651667968076) (lf 778271) (lf 778271)) (node (lf 140204578889919) (lf 9002749775282748817420) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1279072873654468620) (lf 105565331415104) (lf 127557308317776) (lf 1279072873654468620)) (node (lf 8486430125394151096454) (lf 7600815249972386922526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 1135043457754038392) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 765693307761541140) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3162479) (lf 15973220462) (lf 4630814725)) (node (lf 57727112224777) (lf 1143997876691763224) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192783) (lf 136350717116456) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 130852622024787) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42333143932939) (lf 1144021517937393688) (lf 127554489745446) (lf 42333143932939)) (node (lf 31339638579221) (lf 9371846792941266337816) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120901705) (lf 7527172396562072010796) (lf 8120901705) (lf 8120901705)) (node (lf 9372063017957968363702) (lf 738665108900970504) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 2080579607) (lf 11543273516) (lf 12617924658) (lf 2080579607)) (node (lf 69823350956063) (lf 1116991671687872540) (lf 69823350956063) (lf 69823350956063)) (node (lf 843877) (lf 927841590876684340) (lf 843877) (lf 843877)) (node (lf 3514795) (lf 9395634188) (lf 3514795) (lf 3514795))) (node (node (lf 106113677910169) (lf 900825489529700416) (lf 106113677910169) (lf 106113677910169)) (node (lf 114912455614601) (lf 12215107614) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915977) (lf 8265069192104676802624) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211577) (lf 81371108671508) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 90163711967268) (lf 9597689991)) (node (lf 94569476931722) (lf 819747501359038488) (lf 94569476931722) (lf 94569476931722)) (node (lf 15101206733) (lf 7527136365566029725736) (lf 15101206733) (lf 15101206733)) (node (lf 132507124957392) (lf 93464058789930) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1215988393071165446) (lf 123156241842204) (lf 103365502402602) (lf 1215988393071165446)) (node (lf 103915996881045) (lf 774706000279355420) (lf 103915996881045) (lf 103915996881045)) (node (lf 680011) (lf 109963242962996) (lf 680011) (lf 680011)) (node (lf 8523849851) (lf 103363220275208) (lf 8523849851) (lf 8523849851))) (node (node (lf 31337759285257) (lf 13691805772) (lf 12751192120) (lf 31337759285257)) (node (lf 1441187619047669808) (lf 1116998268757737500) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990891) (lf 9371864822732938641460) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 114358605185036) (lf 3178773) (lf 3178773))) (node (node (lf 1400995) (lf 1008916280780783688) (lf 1400995) (lf 1400995)) (node (lf 13893214411) (lf 9150395795362336374814) (lf 13893214411) (lf 13893214411)) (node (lf 9150634525732254580904) (lf 9298167929425630068808) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3260741) (lf 90170691780644) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740205152083657170948) (lf 3473791) (lf 855774093315080228) (lf 9740205152083657170948)) (node (lf 103915460059301) (lf 109961363914776) (lf 103915460059301) (lf 103915460059301)) (node (lf 120960776175764) (lf 9150503887250951602216) (lf 120960776175764) (lf 120960776175764)) (node (lf 13724936101522781798452) (lf 114354779979832) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14026907785) (lf 13087522846) (lf 1098976173398310960) (lf 14026907785)) (node (lf 1107986125593821334) (lf 864783491727163420) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810525) (lf 109964048269376) (lf 1810525) (lf 1810525)) (node (lf 1711436585663037532) (lf 666609713886167052) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 972861642219094152) (lf 100067639058484) (lf 13154877508) (lf 972861642219094152)) (node (lf 11953940561512599404548) (lf 1135020364117164060) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778560549) (lf 1116998272918945856) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 103364831641620) (lf 3522845) (lf 3522845))) (node (node (lf 8412526040113757855906) (lf 1080987063388209187) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 112713566560397) (lf 8855301933377975222302) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478797) (lf 9372063014101892137072) (lf 68726792478797) (lf 68726792478797)) (node (lf 3293521) (lf 11409817642) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 90119) (lf 3473755) (lf 130852622024752) (lf 90119)) (node (lf 1324114368224616482) (lf 1117015865977405536) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 936861435992506508) (lf 7600959365160463040542) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129722466349) (lf 122604673695752) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 110511187370119) (lf 83567380234264) (lf 1098968476816965668) (lf 110511187370119)) (node (lf 103365704237220) (lf 136349643374616) (lf 103365704237220) (lf 103365704237220)) (node (lf 729159) (lf 9371873823335123632168) (lf 729159) (lf 729159)) (node (lf 139104664576181) (lf 127555966140499) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 114358739894408) (lf 100066161877022) (lf 127550328602672) (lf 114358739894408)) (node (lf 66524816023605) (lf 1134999473395925020) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241755165) (lf 136352327729216) (lf 6241755165) (lf 6241755165)) (node (lf 1139548161054572732) (lf 87970325856268) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 237595) (lf 900827139937992756) (lf 1540204) (lf 237595)) (node (lf 15369609413) (lf 1135039055815114780) (lf 15369609413) (lf 15369609413)) (node (lf 16443547813) (lf 1144024268729729096) (lf 16443547813) (lf 16443547813)) (node (lf 3522847) (lf 738671705970737172) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597587) (lf 3506535) (lf 1540256) (lf 1597587)) (node (lf 31339370061863) (lf 10200776728) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092566125297862) (lf 9298275992726942973982) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192058063) (lf 9396019212) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9597722763) (lf 900827138058944536) (lf 91263223595046) (lf 9597722763)) (node (lf 100617462112403) (lf 1135007171857055768) (lf 100617462112403) (lf 100617462112403)) (node (lf 1827015) (lf 123156845821996) (lf 1827015) (lf 1827015)) (node (lf 8523800691) (lf 15973736558) (lf 8523800691) (lf 8523800691))) (node (node (lf 29139004465157) (lf 918841537642201128) (lf 134148204101680) (lf 29139004465157)) (node (lf 106115557138605) (lf 16107044892) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843297) (lf 136354475212896) (lf 1843297) (lf 1843297)) (node (lf 1148553160883421374) (lf 765688906225369100) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10551960982613777399830) (lf 123157516910627) (lf 134155988795496) (lf 10551960982613777399830)) (node (lf 57729259970569) (lf 9371702681051725103134) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 8265042170506912530496) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178801) (lf 855765297221992468) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 8560036937906308562980) (lf 10000375941)) (node (lf 92919941079177) (lf 819742003800817688) (lf 92919941079177) (lf 92919941079177)) (node (lf 12396716465226540220488) (lf 7379508369780556333096) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856716849) (lf 122606552743972) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9887797121271134789642) (lf 286748) (lf 855777391849898026) (lf 9887797121271134789642)) (node (lf 31339638464533) (lf 8855446045267516456984) (lf 31339638464533) (lf 31339638464533)) (node (lf 2040025) (lf 8265060173910305767468) (lf 2040025) (lf 2040025)) (node (lf 13872496543863466164280) (lf 747672308692598792) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10671562903) (lf 1116999921515298860) (lf 1098976173398786098) (lf 10671562903)) (node (lf 140200551833759) (lf 112162400469020) (lf 140200551833759) (lf 140200551833759)) (node (lf 942187) (lf 1144014372990861364) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 855760899175546892) (lf 3293449) (lf 3293449))) (node (node (lf 12953329817) (lf 1008911880586788928) (lf 12953329817) (lf 12953329817)) (node (lf 128107668971721) (lf 131951999451166) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789388457) (lf 9150593972437638709312) (lf 132506789388457) (lf 132506789388457)) (node (lf 3350935) (lf 12617678868) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 1044925280483147812) (lf 13355835527)) (node (lf 1417261) (lf 9150341748868272947224) (lf 1417261) (lf 1417261)) (node (lf 16175079633) (lf 9298023796645367906344) (lf 16175079633) (lf 16175079633)) (node (lf 16846315699) (lf 12617146416) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 136347495194652) (lf 107763548586026) (lf 13892706439)) (node (lf 1098981675319574676) (lf 900806791724777500) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1007643) (lf 136351522422836) (lf 1007643) (lf 1007643)) (node (lf 1040507) (lf 936852085713534984) (lf 1040507) (lf 1040507))) (node (node (lf 10330573028832560971784) (lf 16643981347) (lf 127550597431352) (lf 10330573028832560971784)) (node (lf 106115624304800) (lf 1008916274136809500) (lf 106115624304800) (lf 106115624304800)) (node (lf 8929278100447367282850) (lf 9150666023434607001652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 765699907113009166) (lf 3375385) (lf 3375385))) (node (node (lf 88255274414894044227608610) (lf 1144024267454660680) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1679437) (lf 918834390145531934) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 8855446073854818779212) (lf 7315742795) (lf 7315742795)) (node (lf 3457353) (lf 1044926383753330726) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 97867273175090) (lf 1138821)) (node (lf 127005875314855) (lf 1144037461594194016) (lf 127005875314855) (lf 127005875314855)) (node (lf 1695823) (lf 9371846796239801221150) (lf 1695823) (lf 1695823)) (node (lf 110016824868412175078228012) (lf 1071979315988381704) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 92919001325701) (lf 756694357796782104) (lf 1044938478649671716) (lf 92919001325701)) (node (lf 35737416605737) (lf 7084360455804573614104) (lf 35737416605737) (lf 35737416605737)) (node (lf 974931) (lf 9371954888128416448552) (lf 974931) (lf 974931)) (node (lf 16712114405) (lf 122608298065982) (lf 16712114405) (lf 16712114405))) (node (node (lf 1543675923) (lf 1008895937332641822) (lf 114361826410544) (lf 1543675923)) (node (lf 35737953443865) (lf 100067101212700) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980386013) (lf 131954818023496) (lf 16980386013) (lf 16980386013)) (node (lf 2089087) (lf 6272631652368769122316) (lf 2089087) (lf 2089087))) (node (node (lf 221195) (lf 1008913530995081268) (lf 936853183346114622) (lf 221195)) (node (lf 5302198343) (lf 1144052852273938460) (lf 5302198343) (lf 5302198343)) (node (lf 7449927719) (lf 1144026467752984652) (lf 7449927719) (lf 7449927719)) (node (lf 3309861) (lf 7010501419716539875348) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3309929) (lf 13959954512) (lf 2483101701)) (node (lf 57728185999399) (lf 900803493189877784) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 98967321215016) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762366017742) (lf 122605076840462) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403045515) (lf 1008913529116033048) (lf 1044926379994841126) (lf 10403045515)) (node (lf 819754100241744018) (lf 7600923333064909127704) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1630359) (lf 139649520484396) (lf 1630359) (lf 1630359)) (node (lf 16712130791) (lf 846753704886501384) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147925139) (lf 1008913530189774888) (lf 103366038847538) (lf 12147925139)) (node (lf 105565801316524) (lf 100067638149148) (lf 105565801316524) (lf 105565801316524)) (node (lf 1585320401457348688) (lf 138554572243056) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227907) (lf 93467883945996) (lf 3227907) (lf 3227907))) (node (node (lf 105014166282383) (lf 131953610063907) (lf 105014166282383) (lf 105014166282383)) (node (lf 99135754527523827993837576) (lf 7379472335485979164702) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66527500509225) (lf 9371846814931498893376) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162419) (lf 7010564470111323176980) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221666949) (lf 3277173) (lf 765702100364902436) (lf 13221666949)) (node (lf 92919873962120) (lf 8264852997332330070040) (lf 92919873962120) (lf 92919873962120)) (node (lf 123709085573321) (lf 9371756729744811786280) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129454063665) (lf 1044957720103157796) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13758472331) (lf 107214463729692) (lf 7010564482205951082538) (lf 13758472331)) (node (lf 11363716797751741530132) (lf 9150666008041444212760) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101272217) (lf 8855446056262632734764) (lf 15101272217) (lf 15101272217)) (node (lf 1121531563521933528) (lf 74770549178376) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12282159251) (lf 1491107) (lf 107764756545592) (lf 12282159251)) (node (lf 139650863194270) (lf 138550679928860) (lf 139650863194270) (lf 139650863194270)) (node (lf 1990885) (lf 8265006135112823734324) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 936852085981970444) (lf 3244301) (lf 3244301))) (node (node (lf 1008911880453079192) (lf 1135012670153392192) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8560226109437932765320) (lf 819754098831556638) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803273) (lf 9372026958916594040896) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473729) (lf 134150351650836) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1122313) (lf 3441021) (lf 801730897383931940) (lf 1122313)) (node (lf 24741897609229) (lf 819749700382326808) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564237461) (lf 8265042157312772997160) (lf 14564237461) (lf 14564237461)) (node (lf 66528306159669) (lf 127558314950704) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 9597722761) (lf 139648916504604) (lf 11409391658) (lf 9597722761)) (node (lf 135802505322675) (lf 1080950779503951900) (lf 135802505322675) (lf 135802505322675)) (node (lf 2056413) (lf 13423263816) (lf 2056413) (lf 2056413)) (node (lf 17114816755) (lf 107761266884616) (lf 17114816755) (lf 17114816755))) (node (node (lf 88520954912905) (lf 16912769148) (lf 884792) (lf 88520954912905)) (node (lf 614467) (lf 1080976068271767580) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 9372062981116543303732) (lf 7047258181) (lf 7047258181)) (node (lf 3490073) (lf 9529851918) (lf 3490073) (lf 3490073))) (node (node (lf 95119098552453) (lf 1080976073842098252) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535388872717) (lf 1116992773750194206) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846282987) (lf 9372081008709192351820) (lf 16846282987) (lf 16846282987)) (node (lf 3457357) (lf 93469226237994) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 114359947362360) (lf 1138823)) (node (lf 1035920284480454790) (lf 1144046259834699888) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 61028197556239) (lf 8855364983772758523934) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438324303) (lf 122606285062156) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 110512261243017) (lf 10939990040) (lf 104464611000356) (lf 110512261243017)) (node (lf 1369129474381414440) (lf 8855247886883911794712) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 974919) (lf 9372062974519473537064) (lf 974919) (lf 974919)) (node (lf 139104664461493) (lf 122609506025552) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013707411) (lf 1135014319085289502) (lf 1540144) (lf 12013707411)) (node (lf 11511056563710483300376) (lf 1144008871808172060) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 794719) (lf 123158993305676) (lf 794719) (lf 794719)) (node (lf 14093884494345342271550) (lf 846766899294666764) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1279038238836817932) (lf 1144013272338382900) (lf 114362363281476) (lf 1279038238836817932)) (node (lf 13490512007) (lf 7084306415907579953182) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 1144037462869262432) (lf 15638257863) (lf 15638257863)) (node (lf 3227943) (lf 90169885884436) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 130852622024812) (lf 4630618117)) (node (lf 57727649128485) (lf 1080947480969052184) (lf 57727649128485) (lf 57727649128485)) (node (lf 62127843434573) (lf 113260972589096) (lf 62127843434573) (lf 62127843434573)) (node (lf 1144046262788341966) (lf 14966816928) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 13624500363) (lf 1143997876691820568) (lf 107763280150566) (lf 13624500363)) (node (lf 1089971177395601554) (lf 9298023787849274884120) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510288969) (lf 918834391085056044) (lf 6510288969) (lf 6510288969)) (node (lf 17114783975) (lf 87970057912328) (lf 17114783975) (lf 17114783975))) (node (node (lf 12147925125) (lf 1144006675268616232) (lf 11945836594) (lf 12147925125)) (node (lf 1564735) (lf 927840484519739420) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764448) (lf 139654889193596) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293443) (lf 855760899175481356) (lf 3293443) (lf 3293443))) (node (node (lf 8191210140627843072142) (lf 138551552819324) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128106595147973) (lf 9150359766565317345310) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205353373736) (lf 9150503900445091135552) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326259) (lf 97866467393556) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2617319431) (lf 3375481) (lf 9002776810074652622884) (lf 2617319431)) (node (lf 127554691563656) (lf 9371657641756916432920) (lf 127554691563656) (lf 127554691563656)) (node (lf 123709085556937) (lf 1135007172930797608) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175186152) (lf 122606687027238) (lf 16175186152) (lf 16175186152))) (node (node (lf 918828891447050372) (lf 107215269134364) (lf 93465736577066) (lf 918828891447050372)) (node (lf 134702859460787) (lf 9372062965723380514840) (lf 134702859460787) (lf 134702859460787)) (node (lf 761931) (lf 9372062976718496792620) (lf 761931) (lf 761931)) (node (lf 136905708339416) (lf 1044909887320358920) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 6715326495144419672198) (lf 13087801408) (lf 1540152) (lf 6715326495144419672198)) (node (lf 35738356228145) (lf 927847081589604380) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990887) (lf 9371810779537410097204) (lf 1990887) (lf 1990887)) (node (lf 3211535) (lf 855760902262603788) (lf 3211535) (lf 3211535))) (node (node (lf 417827) (lf 918844288233209928) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 7600869293167915466782) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063176) (lf 8265060189303468556360) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178821) (lf 90170691354660) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205152082650513412) (lf 3383707) (lf 9002812838871671652388) (lf 9740205152082650513412)) (node (lf 59926672416805) (lf 98966247473176) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443482261) (lf 7600977385056530694184) (lf 16443482261) (lf 16443482261)) (node (lf 66528306044981) (lf 122607492759602) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14026924169) (lf 10603487262) (lf 103366038798384) (lf 14026924169)) (node (lf 855784546461073558) (lf 11274616860) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1663131) (lf 16644489336) (lf 1663131) (lf 1663131)) (node (lf 1711436586065756268) (lf 130851011411976) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 720660063086346376) (lf 17046683715) (lf 12752224318) (lf 720660063086346376)) (node (lf 1613893) (lf 1008919572671741980) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 927847088569040960) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 738678309751390228) (lf 3440925) (lf 3440925))) (node (node (lf 99517413499013) (lf 1144026468625399884) (lf 99517413499013) (lf 99517413499013)) (node (lf 100344237589254090412032012) (lf 7527136360068471586846) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15772246187) (lf 9298276029010826690656) (lf 15772246187) (lf 15772246187)) (node (lf 3457359) (lf 1044928582776586282) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204363) (lf 3228003) (lf 1310776) (lf 1204363)) (node (lf 26940786663461) (lf 1144052854756982908) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912858267791) (lf 9371954882630858309662) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503584177088541540430) (lf 1004410478438940684) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 2885787659) (lf 100066498117656) (lf 1098968476817391652) (lf 2885787659)) (node (lf 1369155863667154984) (lf 900819991233363992) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1827033) (lf 105564659515436) (lf 1827033) (lf 1827033)) (node (lf 2023543) (lf 130856849883244) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 107214598897704) (lf 13153894448) (lf 1220629)) (node (lf 1414197357364789274) (lf 13422362652) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1843423) (lf 136353267253326) (lf 1843423) (lf 1843423)) (node (lf 140204578824383) (lf 90169349013516) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10478164980977407000588) (lf 105565330628672) (lf 13959528528) (lf 10478164980977407000588)) (node (lf 1646665) (lf 8264898036627138740254) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 1144050657008795768) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 93468420816916) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 16375873652) (lf 9463472261)) (node (lf 31339370061833) (lf 6198817661073102192664) (lf 31339370061833) (lf 31339370061833)) (node (lf 53331750395977) (lf 138549740404776) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 130856850292846) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 42334217805837) (lf 107212987154460) (lf 11140956198) (lf 42334217805837)) (node (lf 64325255864371) (lf 8855355973274968883224) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973286937) (lf 7600959372857044434988) (lf 5973286937) (lf 5973286937)) (node (lf 2039929) (lf 7010501413119470108680) (lf 2039929) (lf 2039929))) (node (node (lf 1677910023) (lf 810742501865848876) (lf 855781792983531570) (lf 1677910023)) (node (lf 8523341855) (lf 1135006070465789980) (lf 8523341855) (lf 8523341855)) (node (lf 876645) (lf 1008906384169500724) (lf 876645) (lf 876645)) (node (lf 3547567) (lf 7010564465713276665868) (lf 3547567) (lf 3547567))) (node (node (lf 123705863954585) (lf 900827140743299136) (lf 123705863954585) (lf 123705863954585)) (node (lf 128107132035269) (lf 105563719991326) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915945) (lf 9150512907644345892928) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359035) (lf 1098959680723943444) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 3473785) (lf 103365099257892) (lf 10134560903)) (node (lf 128654404575394) (lf 7084306412609045069848) (lf 128654404575394) (lf 128654404575394)) (node (lf 16174948557) (lf 7600923341861002149928) (lf 16174948557) (lf 16174948557)) (node (lf 16175136976) (lf 122606955397162) (lf 16175136976) (lf 16175136976))) (node (node (lf 1216014781350232070) (lf 123158389325852) (lf 12617859114) (lf 1216014781350232070)) (node (lf 134702859460773) (lf 10603446300) (lf 134702859460773) (lf 134702859460773)) (node (lf 1007699) (lf 112162266251316) (lf 1007699) (lf 1007699)) (node (lf 8389615731) (lf 1044909887320424456) (lf 8389615731) (lf 8389615731))) (node (node (lf 10330428896601853558792) (lf 13826023502) (lf 13153894456) (lf 10330428896601853558792)) (node (lf 175926222979120) (lf 1135012667535654940) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925315) (lf 8855446060660679245876) (lf 1925315) (lf 1925315)) (node (lf 3227925) (lf 127552744914956) (lf 3227925) (lf 3227925))) (node (node (lf 1466531) (lf 1080973874818842696) (lf 1466531) (lf 1466531)) (node (lf 15772262603) (lf 9297969747952281223198) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579047833768) (lf 9372026963314640552008) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3293509) (lf 1098968479770247204) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10268778631) (lf 3506559) (lf 936838887815708708) (lf 10268778631)) (node (lf 95119232770189) (lf 112160387203096) (lf 95119232770189) (lf 95119232770189)) (node (lf 134155184308372) (lf 9371864816135868874792) (lf 134155184308372) (lf 134155184308372)) (node (lf 139104933028083) (lf 127558314950712) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14027071629) (lf 810737553727979550) (lf 11945787440) (lf 14027071629)) (node (lf 1107989974220062870) (lf 900812289282998300) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321741) (lf 112163071557696) (lf 6510321741) (lf 6510321741)) (node (lf 139105067245757) (lf 666609717912698892) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 972865490711134344) (lf 100067638272052) (lf 1044949475376562256) (lf 972865490711134344)) (node (lf 13758963909) (lf 1080987063388209180) (lf 13758963909) (lf 13758963909)) (node (lf 16443580645) (lf 1135012671428460608) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 87970863218708) (lf 3359007) (lf 3359007))) (node (node (lf 8412490009117514285188) (lf 1080987066810892384) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912724033677) (lf 9150449838557864919070) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792478765) (lf 9372081028500401651824) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359063) (lf 10737877040) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 155655) (lf 3490139) (lf 134151156957232) (lf 155655)) (node (lf 10847144904496058220550) (lf 1135030259721961507) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 990906280989769868) (lf 8855337962174994251806) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68726792233005) (lf 122604673761288) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10268778629) (lf 107212584484888) (lf 11006312484) (lf 10268778629)) (node (lf 95119165653132) (lf 138548666662936) (lf 95119165653132) (lf 95119165653132)) (node (lf 974937) (lf 8855446054063609479208) (lf 974937) (lf 974937)) (node (lf 139104933028069) (lf 14966816876) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 114359947870348) (lf 107214598815774) (lf 7248216112) (lf 114359947870348)) (node (lf 31339638497305) (lf 1144006672784883740) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389369885) (lf 138551351017536) (lf 8389369885) (lf 8389369885)) (node (lf 139104999932092) (lf 103364831576076) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 2080595987) (lf 918833290969448500) (lf 15973449838) (lf 2080595987)) (node (lf 13758931077) (lf 1144046255204073500) (lf 13758931077) (lf 13758931077)) (node (lf 15369543845) (lf 1008918478931624012) (lf 15369543845) (lf 15369543845)) (node (lf 3178789) (lf 6567779561946705330196) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 104464342941758) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 810731499300290584) (lf 26940786663433) (lf 26940786663433)) (node (lf 8191291231262545068174) (lf 9372062969021915398174) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735759) (lf 14966423564) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10403029131) (lf 918817891967852568) (lf 936839987327270950) (lf 10403029131)) (node (lf 133602945179827) (lf 1144014371111813144) (lf 133602945179827) (lf 133602945179827)) (node (lf 2023647) (lf 131952938975276) (lf 2023647) (lf 2023647)) (node (lf 8523800679) (lf 16376389748) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182836929063844724740) (lf 1008898681950502947) (lf 884784) (lf 10182836929063844724740)) (node (lf 139101174472885) (lf 16643981340) (lf 139101174472885) (lf 139101174472885)) (node (lf 12986944728738600517712) (lf 138553498501216) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9408965512754617893054) (lf 846770197829599244) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777399822) (lf 123157517459552) (lf 15972810860) (lf 10551960982613777399822)) (node (lf 57729796874249) (lf 94568603549726) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 8855337980866691924032) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211569) (lf 81371108605972) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3506545) (lf 91270471270436) (lf 11074117765)) (node (lf 128104447402149) (lf 7084261376612771282968) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912858317001) (lf 8264952085320225423400) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722695761) (lf 122606552809508) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 81000834017453136196747268) (lf 1335324) (lf 93465736511530) (lf 81000834017453136196747268)) (node (lf 64325255864357) (lf 9150593950447406153752) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777817) (lf 9150503889449974857772) (lf 1777817) (lf 1777817)) (node (lf 13872496543863466033208) (lf 8560036922513145774088) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10268893319) (lf 12080930868) (lf 11946262578) (lf 10268893319)) (node (lf 105565935550622) (lf 113261912113180) (lf 105565935550622) (lf 105565935550622)) (node (lf 106994141370981130044981282) (lf 7379562419573154644020) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 76973062160396) (lf 3326217) (lf 3326217))) (node (node (lf 15100813465) (lf 1008913531800387648) (lf 15100813465) (lf 15100813465)) (node (lf 128107132035209) (lf 136350046027806) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899593) (lf 9371954901322555981888) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375425) (lf 855765300309114900) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 3375485) (lf 90167201628196) (lf 11208417415)) (node (lf 26941055131685) (lf 9371702677753190219800) (lf 26941055131685) (lf 26941055131685)) (node (lf 8855446076609906966728) (lf 9371810772940340330536) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1126035163149394098) (lf 14966816816) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 13892837519) (lf 136347495456796) (lf 114360618450986) (lf 13892837519)) (node (lf 1098977826827436180) (lf 918821190502694940) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 104576584825608356753915930) (lf 138550545711156) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114833147) (lf 1044938476770623496) (lf 17114833147) (lf 17114833147))) (node (node (lf 88520954929301) (lf 16644333688) (lf 1099005860212703288) (lf 88520954929301)) (node (lf 12953567392) (lf 1080973869248479260) (lf 12953567392) (lf 12953567392)) (node (lf 1876069) (lf 9298239976024551850036) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 10738581518) (lf 3408153) (lf 3408153))) (node (node (lf 88255274378863047984037892) (lf 1144024269602144328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921869) (lf 927841589400289310) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742763) (lf 9298167931624653324364) (lf 7315742763) (lf 7315742763)) (node (lf 3539273) (lf 11141382182) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 11946688562) (lf 1204357)) (node (lf 127005875298439) (lf 1144037463741677664) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535523139599) (lf 7600977379558972555294) (lf 44535523139599) (lf 44535523139599)) (node (lf 1957999) (lf 9127485448) (lf 1957999) (lf 1957999))) (node (node (lf 11342651529) (lf 878294296514854936) (lf 1098981674178215972) (lf 11342651529)) (node (lf 62125695672361) (lf 7379508360984463310872) (lf 62125695672361) (lf 62125695672361)) (node (lf 679959) (lf 9298239969427482083368) (lf 679959) (lf 679959)) (node (lf 136905641205941) (lf 14966833214) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3422724115) (lf 1008913529518686238) (lf 127555966140464) (lf 3422724115)) (node (lf 66524816023593) (lf 918828887084204060) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810637) (lf 136352864600136) (lf 1810637) (lf 1810637)) (node (lf 14093884496544902529118) (lf 738667307924226060) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10671579283) (lf 1080971125033140276) (lf 1098982770468552766) (lf 10671579283)) (node (lf 6912811079) (lf 92369580261406) (lf 6912811079) (lf 6912811079)) (node (lf 108203214782563847118569510) (lf 1144027567264612430) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3326245) (lf 7674584206371291693076) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3342697) (lf 127554087125096) (lf 4630585349)) (node (lf 57727112241161) (lf 918817891967795224) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 12215189544) (lf 1712209) (lf 1712209)) (node (lf 1144046262788374758) (lf 14966439950) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 11476787339) (lf 1080971123154092056) (lf 1098969576328593446) (lf 11476787339)) (node (lf 1089971177462849698) (lf 8265006119719660945432) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 2023575) (lf 8264952087519248678956) (lf 2023575) (lf 2023575)) (node (lf 16712130743) (lf 78074452492296) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516071190661) (lf 1080956277062393896) (lf 936846584397103154) (lf 99516071190661)) (node (lf 138551351550132) (lf 864790088797028380) (lf 138551351550132) (lf 138551351550132)) (node (lf 1585320401457315920) (lf 139654083887216) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3252619) (lf 801717702841729036) (lf 3252619) (lf 3252619))) (node (node (lf 8191075032088930599054) (lf 131953610063939) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485877768) (lf 7527046288075924013086) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487820840) (lf 7600977398250670227520) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227955) (lf 7674647256766074994708) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221798021) (lf 3309941) (lf 846770199440212004) (lf 13221798021)) (node (lf 127554691580068) (lf 8855148807692109463576) (lf 127554691580068) (lf 127554691580068)) (node (lf 14027448521) (lf 864791195288076328) (lf 14027448521) (lf 14027448521)) (node (lf 13577312605488510992464) (lf 122606553235492) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11610988677) (lf 12215148572) (lf 801734199408476202) (lf 11610988677)) (node (lf 11363716797751741415444) (lf 9298239960631389061144) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 16711885001) (lf 9371954890327439704108) (lf 16711885001) (lf 16711885001)) (node (lf 136905708437736) (lf 103363220209672) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10671546503) (lf 1491011) (lf 127555966140472) (lf 10671546503)) (node (lf 1144019871287656606) (lf 139650191573020) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876163) (lf 8855301945472603127860) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 103363489136652) (lf 3293453) (lf 3293453))) (node (node (lf 303139) (lf 1135014321366990912) (lf 303139) (lf 303139)) (node (lf 8560262138234951729288) (lf 7084360459103108497438) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803241) (lf 9298276011418640646208) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506497) (lf 747687708834709540) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 7010564478907416199204) (lf 40134926082057)) (node (lf 59926403964965) (lf 7527046284777389129752) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443449493) (lf 8855337967672552390696) (lf 16443449493) (lf 16443449493)) (node (lf 68727329415221) (lf 14966161456) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10805698701) (lf 139651063988252) (lf 130853293113386) (lf 10805698701)) (node (lf 135801968418983) (lf 1116979577059786780) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810587) (lf 13691699276) (lf 1810587) (lf 1810587)) (node (lf 17114816747) (lf 8560226073697495678984) (lf 17114816747) (lf 17114816747))) (node (node (lf 119307817394325) (lf 16913031292) (lf 16375513144) (lf 119307817394325)) (node (lf 1614019) (lf 1117004865827602460) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 9372080995515052818484) (lf 7047258149) (lf 7047258149)) (node (lf 3522841) (lf 9529917454) (lf 3522841) (lf 3522841))) (node (node (lf 125905692598437) (lf 1117004870861127756) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928820162573) (lf 1135007172259708958) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 9150666047623862812768) (lf 16040943819) (lf 16040943819)) (node (lf 3359055) (lf 103365502828586) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 127554087092280) (lf 1204359)) (node (lf 8486322021408760414342) (lf 1135043458626453624) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929465414) (lf 9371873817837565493278) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438291535) (lf 1004392886252634124) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7379454317793297612932) (lf 13087473688) (lf 107763145932836) (lf 7379454317793297612932)) (node (lf 11216124835161333661736) (lf 9150395792063801491480) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 581655) (lf 9372080988917983051816) (lf 581655) (lf 581655)) (node (lf 16980549813) (lf 13959323728) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013723795) (lf 1144003926154002462) (lf 104460852903984) (lf 12013723795)) (node (lf 11511308765289616048152) (lf 12080021532) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 778319) (lf 136353133035596) (lf 778319) (lf 778319)) (node (lf 115457101795695841518534718) (lf 7010501415318493364236) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10478164980977407000588) (lf 1144021519816441908) (lf 127556503011396) (lf 10478164980977407000588)) (node (lf 15503843527) (lf 7379454321087469649950) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 1135039059707527280) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 765693303735009300) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3309933) (lf 134151156957292) (lf 2483200005)) (node (lf 31338833158153) (lf 1116976278524887064) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750412361) (lf 123156577386536) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144045712696983758) (lf 122608298491966) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7453250302387237781643) (lf 1144003925751349272) (lf 8560226090190170095654) (lf 7453250302387237781643)) (node (lf 1482805) (lf 9371810764144247308312) (lf 1482805) (lf 1482805)) (node (lf 8120967257) (lf 1008906383632629804) (lf 8120967257) (lf 8120967257)) (node (lf 17114783927) (lf 10738532360) (lf 17114783927) (lf 17114783927))) (node (node (lf 810731505810817156) (lf 11543085091) (lf 855787295239290930) (lf 810731505810817156)) (node (lf 4362592287) (lf 1008905279020367900) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976714698912) (lf 864791196093382708) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3318163) (lf 76973062094860) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140077751713934) (lf 139650191876222) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 110514274869385) (lf 9371720695450234617886) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803303) (lf 9298077853035035983936) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424565) (lf 103364025581588) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617368583) (lf 3408249) (lf 93469494558756) (lf 2617368583)) (node (lf 1400875) (lf 92369177608216) (lf 1400875) (lf 1400875)) (node (lf 14027432137) (lf 1144014372185554984) (lf 14027432137) (lf 14027432137)) (node (lf 132507124957392) (lf 1004407181648838694) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1171471) (lf 109964249595932) (lf 11408965674) (lf 1171471)) (node (lf 134702322573477) (lf 9372080980121890029592) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007709) (lf 12215287860) (lf 1007709) (lf 1007709)) (node (lf 136905574121688) (lf 74774038839304) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1253401) (lf 13423370312) (lf 104460852903992) (lf 1253401)) (node (lf 175926223028280) (lf 1008911876090232860) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892547) (lf 9371846808334429126708) (lf 1892547) (lf 1892547)) (node (lf 3244303) (lf 104463000387596) (lf 3244303) (lf 3244303))) (node (node (lf 1351843) (lf 927851487487967304) (lf 1351843) (lf 1351843)) (node (lf 5302231115) (lf 8264952079822667284510) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063144) (lf 9371864833728054919240) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195205) (lf 103365100175396) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760605869319544422404) (lf 3408255) (lf 97867541135396) (lf 79791760605869319544422404)) (node (lf 59926672416781) (lf 12215058456) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443285653) (lf 8265060171711282511912) (lf 16443285653) (lf 16443285653)) (node (lf 68727329300533) (lf 14966734898) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14027071631) (lf 10940039198) (lf 855781789896425520) (lf 14027071631)) (node (lf 1107989974220161190) (lf 810740295393411100) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056347) (lf 16912924796) (lf 2056347) (lf 2056347)) (node (lf 1711436586065756252) (lf 6051198665889813790732) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 7969714099905612644488) (lf 17047249022) (lf 936856487249707076) (lf 7969714099905612644488)) (node (lf 97926681079912863791333380) (lf 1080977167783411740) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 1008911881861857344) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 765699907515662356) (lf 3473693) (lf 3473693))) (node (node (lf 125906229502117) (lf 1008919579315667022) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827939107644646129676) (lf 7600923336363444011038) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1126030764498567338) (lf 9372063005305799114848) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3490127) (lf 93469226663978) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335435) (lf 3260771) (lf 104466222415934) (lf 1335435)) (node (lf 31338833174565) (lf 1144052856904466556) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405666967695) (lf 9150666011339979096094) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735787) (lf 1071979316256817164) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5033271307) (lf 107214598766616) (lf 11006738468) (lf 5033271307)) (node (lf 11216124835161333661736) (lf 918834389742878744) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1777863) (lf 109962706092076) (lf 1777863) (lf 1777863)) (node (lf 8121147507) (lf 134155384815724) (lf 8121147507) (lf 8121147507))) (node (node (lf 15944596496403) (lf 864783498371137576) (lf 1044949469739221040) (lf 15944596496403)) (node (lf 1414197357364723738) (lf 13690830876) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 1827023) (lf 138552290541646) (lf 1827023) (lf 1827023)) (node (lf 1148555360443678942) (lf 91268860657676) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1279072873654419468) (lf 107215270101056) (lf 130855843250256) (lf 1279072873654419468)) (node (lf 57729259986953) (lf 8855193846986918133790) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 1144052856032051324) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 801722100888240148) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3342703) (lf 747687701318516772) (lf 10000343173)) (node (lf 57728186064937) (lf 6346391613663047041048) (lf 57728186064937) (lf 57728186064937)) (node (lf 62127843418185) (lf 139649252048936) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946225) (lf 1310803) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9887652997285959254020) (lf 92369915805724) (lf 801734195516145706) (lf 9887652997285959254020)) (node (lf 29140480991253) (lf 9298077831044803428376) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901657) (lf 8265042159511796252716) (lf 8120901657) (lf 8120901657)) (node (lf 66528440393785) (lf 8560027915313891016712) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 2080563219) (lf 918841537910636588) (lf 104465550524466) (lf 2080563219)) (node (lf 106115691372703) (lf 1144013269854748700) (lf 106115691372703) (lf 106115691372703)) (node (lf 942181) (lf 1080963978207559732) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 801717706734059532) (lf 3178761) (lf 3178761))) (node (node (lf 12953329823) (lf 918839888039215168) (lf 12953329823) (lf 12953329823)) (node (lf 114912455598217) (lf 109961766567966) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608430249) (lf 9298086860234290741312) (lf 128108608430249) (lf 128108608430249)) (node (lf 3391803) (lf 9932570644) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 3506553) (lf 855774093315014692) (lf 11208302727)) (node (lf 1053936882281627786) (lf 7379454317788934766616) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132506252353737) (lf 8265006128515753967656) (lf 132506252353737) (lf 132506252353737)) (node (lf 7852679219) (lf 14966669354) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671480971) (lf 131948911812636) (lf 855777394937020458) (lf 10671480971)) (node (lf 134702859460757) (lf 810734797835190300) (lf 134702859460757) (lf 134702859460757)) (node (lf 679963) (lf 113261777895476) (lf 679963) (lf 679963)) (node (lf 8389615723) (lf 1098953083654176776) (lf 8389615723) (lf 8389615723))) (node (node (lf 10330573011789929414664) (lf 15033720928) (lf 1044949469739221048) (lf 10330573011789929414664)) (node (lf 106115691421857) (lf 1144019866924613660) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925283) (lf 9150593965840568942644) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 9396125708) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 1117002671837872200) (lf 1351717) (lf 1351717)) (node (lf 13758980235) (lf 9371756724247253647390) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052578913616040) (lf 9298276015816687157320) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3342661) (lf 11007164452) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11342520455) (lf 3539327) (lf 1044925280483213348) (lf 11342520455)) (node (lf 103915460059277) (lf 113259898847256) (lf 103915460059277) (lf 103915460059277)) (node (lf 134154915709076) (lf 8265069178910537269288) (lf 134154915709076) (lf 134154915709076)) (node (lf 16712114419) (lf 14966161464) (lf 16712114419) (lf 16712114419))) (node (node (lf 14027071625) (lf 878300893987373086) (lf 12616925232) (lf 14027071625)) (node (lf 9076653868811560468630) (lf 1008898681950502940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389402717) (lf 113262583201856) (lf 8389402717) (lf 8389402717)) (node (lf 139104664395965) (lf 81373255860236) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 972865490711117960) (lf 107214598996020) (lf 13960183888) (lf 972865490711117960)) (node (lf 112713432342661) (lf 1117015860944044060) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 1144019870683217984) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 1098966279941685268) (lf 3408159) (lf 3408159))) (node (node (lf 8412526037914533249156) (lf 1080987063388209219) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121509793800333) (lf 9298023791147809767454) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930661) (lf 9372081032898448162936) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424599) (lf 12617777200) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p39718 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11409b801d01a94c5e3768666a5b3145421e85288f071e0c96c8358a62b039c21353138a1e11f2988c37d08f14c3e22583db08054c3627f85150f8e202c43383590a5a192c37c530b8172066a984c19b260f02e40805305902a204a981c11505594c0625c92dd0a554bfe0c28198a5fb066497dd2ab0ecd4a760c1813b253a069297cd1c702c14bde09d92c0a5eb143438252b38b824aca979c60f0ca14bc6244852aa5df417416290fe8d1f44ec84882b922a91a06340868f0ac94bb637086f6a5d7187c3118564a5d3134c0bc52e18a324b82973c87510154aee28c92baa5cb148c19f92e382a206c2970c52b101621d495dc77d10e64aea958c4d325614b1e28c92c6a57b141c95e52cd8a3a4b3296fc19101be06ba96ec35725b7204c96cc8150f9d4b5e26785cd0da94b5640592d390ea21ca968c5130e0d4af619d92bca59f12e429552cd898a142429a52cb8e2221cc43a92c98f8e0d5a963c4ff253e4afc434848710d6203429552b98a3a4ae2962d1d50ded4b0e4358868a583146c19b818b03491f8643587e0a57f146436d929f0e2221a44358876a57b146436d929f10d221ac3bf88772577069424c8710a573132c95452b78b221c7a95ac6f70a5647568ea8868a5671aac29085b70aca1bbc30f871ea56305240bc46878d1a47742b2467d8cfa1a1c2b252af902a1e0a956d1d703314aae4358772a553143429a52a79026205442f52a586ae4a8e3be88750f8d4a860a486b705f14a7e36d86f6a53b066494dc77d253321d43b851ff8a3a47fa94bc6ab252b1a44949c4c50da14a460c881b083cf00ec0f3528f8a1e0df423d528d862212fc0b1528b815248122cfc5a10b3e12c2944c5f10c5d4a1e35b8720a50b156c2af811905654a0e2af855300be0852940c04501a949fe42f927d902a1db293dc4ad079549e62be85d6876b15fc1da85da84c3076c054827f04c149de6158c2d064a30c2919c29524661e2292bc59724ad49d605984f8a4e7133c258527183ba49c23cec5830d351e462f4926e840f015c0e78791040e14ec2a081e524c649ba3c8c1cf0f221e4c43188650f0e1e740f2853d24dd49c608a82d9241149be0508258a4db142423e526b8d5e49a626785d30da5499e288870490470dac411526589f2029c1fd80d4a4c7102c3c347dd90121f72930c115008a04da92fc5e70c190e561ca802686f30dac1bc525d866e2f3292dc78924660a5a92cc09b017d214626184b08e7315f42ec46d78e722142367c6cf09421b5a415c8531055495e03182188e9721943a552558f3e1cbc8fe47298e520022929c6430b5d49462f984f89097212c4298834a49f489c14e457786d615dc1bd524d83ae012c16d8200a4971d74429874ca493130c23e52478eb61eb643187ac8edf058c39ec73d0edd49162798406909f1cdc427470b8f5e214c3cf47038e0613b4385524380d212c2920c5910bb121362c885d68fb71f6c41e884ca47f182414b923da46620ca395c10f0cbe07543ea872b0f5a0a8a91dc1d7008e0a040fc52118bce074c908523980c6085291bc29b246b1d2c919c8650f4d484604e83f12421481e0eb9206a403075c90052118c1620c4395921090731ce441c523190c61e42917c1d7009e161c0ff522d8ae20dac01a882387e20dea3cac8310c151cbe39787948847151c39c882280cb0dc403284230b360e6a915c355052d48a614b92278f22218c3d2420f8aca009c1078565004e1ae4912c15305f9488e0eb85850cc2080400782b0a443198434d47b190ca1e72399c7330f61487e3d688630f7148762058748a4370dbc027858707111e6e262847e8ec3049c39bc7370ec1102e431879a800f075400343d383aa08b41e98007800e0a8a202c40b09d6101290cc3df080d485e30680c7242b20dc3a7c8090e9d484e3a687d990a61f62908c79b04b1483e0eb804f0b0e07f2906c8350f17214c3c5520b8bea02d413052098cc20aca903c5850cc20acc0078200903b1cbc40e8546a40b17c412f52038f36218c4185201855a0abc007854d040147fe28484c10a6547f60e98057040d47ee43a877ca3f316442ea51f78afe17528fac313153547ce02a83d2a3e3094c12685810ba947be05a84f89813216442d87ca8bbf177c5cb8c090b52301a8f6c85d23d721143f251e98a3a132423085328bbf177c5d085a7173d177e2d585ad183d17762ef85490bb9479e28e84c109613afe114821d1d7d0f0628e84cb0a690ed61e083b5096147962f886309c37386c25851e38be6097a8b2d1e30c9a192c8b251e3a20a191c88351e1a36e06dc8efc191004d0f4e2c58208879b0f4c24f83cca3bb17bc2f684f8a3b713440bd45b589a205f22d9c5b50a7616ca8ecc191016d475e3b991d590d620323fbc3d707e91cee39d87f6a3a704cc0bd44938932124c38851d18a3e0e441ed8447084d115628e84550a1614c28e7c3db0801473633282b2a3973b0c766822d1da918d62f882628c6718d42a98632a393058c8e3c77d10ea1d928e2c4d302f9470e28d818b0dca069c8e0c7110f06205443e51bf8d7215920bfc185063905d60bf84a302e946f60598260a377179c30451b98b1217a430c51b78296063c0db51b58afa17528d9c30506ad46c65518d7b06063502053c0a7015613e28d7c55f0a96012c10051ad822a0ac28d5c1cf03cd) (q (ReplayFast.packedGroup 6 0x75c0fe41f983ae07e210bc1d9042d08660ec821884b7076c12d45378a3a14da29ac51d0a6914ce28e85328a631474298421583b20852109c1d9042508460ec821087c70dcc1f1438986de0e22213c51f084d14e628e853887370dc41cd426383b6098a12ec1db04b9097e0ed825e8853147c21444258a3e1092215c51f085510b628f842c8e4f1484393471f8a421c7a391c5210e450ace0ee82b2856b077415a42b183ba0ac2156c1dd05590abe0ee82aea35b07748d6543b829247120dac523036906be29181ae8363148c0d841b38a4606ca390c5210e411c962908724a73f1b9c9cf543986824d5a98bc6b1262d482e0ed920a88ab132422a51b78a4646daa1bc14302ed4cf636886cf27461aa499e54358dde1bb431192b30d021b3a0dbc523036d50ce1c984b0a8630e4422783d0a85f1dbc40b5365a6ca1b1a95bc6b5256d50b6349868325d550ae37392868edb16b43b6542980da1b4c2d183b0a84f0b241659078a84b05e40be812b26d14b7e29192dea847054417c53fd8b460f2299fc50725fd4cc628e933ea59f0e343fb83ab0fc31f843f5485d8b021762409c14902f51da628a92cf1026203c40a885b10be1da49fe47e58a2a4cc23b6c06f097e0c4c42e8499092a058c3b5876d108a20543f2885f075a1b2ca10c3750cd211e2a0fc6012309507606f80e3004d4ff625f831300de16b49fe541b879a0f2c2be85950bad14ae28a852aa8331b8495a415da5fa05729cbc13b272d217625f83130b5a5064364849710ba217c42288150fca1db41d6815d06ea047423d5419897e0c4c03785ad02c649fc36454178d421b6c283867310d21bdaa0ac8570d85504e0999374a8031aaca0054118a3604ec0d2540f886e4f4295dc1d72575503628693b286b716a41ad540b823a11f2a04c11d02f1501e37586e90ac91f8e42d87e2a80b0c048aa477390d604743b992fea8071abca00c6890da14ffe40b92ff0ef71f4c3bd534f8a1a4d3a9fed3d902c54fee0a281b9012205da9fcc50d26b94fde08e92fe998b10c466253718a321b949b853f58d922154439c8750a3221cc38853f38a3a4aa23d7c8530f5d4fc695386c8a7df1abc34586d0a7db140437293eb830a0cf4970d2e127d312249f3c48723814f9635786d4a7c71a2c367534f8a3a07049a753e18a42189c38f87230d6e0d1a9efc4b70dca0cf497053158a460e442279314a73b131c9ce52878a460d1494353dd8a46189c073871f09564d129edc0d1004d4dbe28e84650a611df628d936e86b7146c1ad87c70f9621d442d877d10b206949ecc4990d914f5e1ae819927ab4aac3e453d38b52448a9e8c38d075d4f3e0e391e8a79b0474999c4c526654f2e26986d0a7931b542ca84b0a78f1aac36853c5858606629e1c66926c11cd600488090e694f062808183265b146c996539d8d2e4e72902c1db24094efe09d8160a6c314449b053bd8122118c08453bb861e40729dcc11d0331029626880910216042405280d5009201141e584ad02ed4ede8f5876aa74f1b2430993a710b94ed62ee9032a767147426681c70a691fbe43a87eea76347742c8862ca75f14340b2c51d037a133429a415d82ca12240ae53ad89ca135c0cc53ab82c24c943e553a98a2a4d4c96d91b2a74f1944421c84510854e9625184af0da14e8e35685b70d994e862898700a73f14843558720a493144434b9248a6671a24999539d8a224d329cdc1450a4606e40d7817d02f2037c9cd51cba152090c8e5539b82524da29ccc813102a1f3c1ae53978dc21a849c652a58a364a92434c6c705ef0bdc43452a3866e04ec1ab92a325814e568d9937b27274b0c3e453918a0e048c99d92fba5f605829c7c6e5271b0cf48e0c51923814dfe25f937ea5971464965538b823a057a096c135025a009a9c4c67325694e1e0c2933aa70b12b425582f8a7070f6c27c53818d0615929a8c51509fe1b6c9a8537f82c249fc36342f790d6215a17ac2f5095e0bda9bec779102a21ba9bdc6e126f319cc37b5377a6861b0a8e0d1c103494d5e35b9356a6eb05249b9c4c702f14d5e2909356a6e31a8419c92caa6df0694951835aa60f035c98352e389de13a4971536d812216d29b5c51d269d4da6043807d004d4d9e35092bea56b145425b84ff25691efe43587bea6cb4b4c42a47fd90ea1ff424d53638d621ad42b25361898e11f29afc6690d8d4d7628e845f099214c23e8c7d30fa14d6e43d87f5908a1fd29acc45d080d4d5e3738720a4cf1a5c9335355864e0da29a9c4b70a0214aa9a8c71125aa14aa9a7c4650a6d4d36099847ca69712ec9a4c5a70d914d1e164815e8a4f12d42218526a68b114c2155343892a0eba9a0c6af0da14cfe28584590a614cf62e093390ac94cee0918198a6731bac38052bb8b0207ea94cc1830db60cf40cc929925754cde0cc929910e54cd6291833f266a016c0da53358a460cfc9729291031e009a999c51108f94cc628092cea65f0a8417c52f18f8e1f3c43a88150efa204c97881a4a65b4b3c09d8817034a1e163e98784a657404481182c71fad4ca6285845b0a654c9e28084b9259e0584407932590b61da2991c6ad0d521592952d2a503494c8643588690df14c7e3e387cf10ea20543be8813034a136429553018a321404980531d8a420d0c0d884f70e414b9e973877ca6371bbc3768564a633) (ReplayFast.packedGroup 6 0x55ae95687e4aad34aac0cc5567a67e55968eb87e4aac70dcc27c54cd8ce65332ab0c33506c5557e3138424aabb062ca08555b8b224c6aaacc4af036d555e3908725278e1b5437786ed0b2215f42b2555583160cf437292e0aaa7011c10055518d421b1aaa7c54b04bd172e2df85cb0ac955363778630aa97484c1bb5549862616a436555478ba61b52aa2c34126361c82a64c18b29912c3e3008b0eaa8708cc88555418fbe1e3a315c62b0c521592a9fc19101d206baa9ec5a709761a8428c83d7071a184c20b87f30fea54cc43d84dd0e1d54ee0c181a4aa730e6c258553790ce1bcaa9ac6e10ffd54ce3f1849b075e04e4a8e5531893621e2a97d1832a5b15f48da952b8aaa1a6a3e1c31d0f8621c2a94c3df0811549ea879525a3ae14aaa91c85f2a434c14295551f90361b1aa8ec06d02f9546e0a4817caa330e442125517a5be4842a8ad4070e01544e406947ba5564b0ca3d545b8a1e4c4c23d866906ea516aa88c81b0fc6516aa87c1830331543643793050a59542e313871eaa130f5c3ff5507894212bc0bb550588ba1972a81c729106154062578178a9ff13d420353e38b9e4f8aa7ec38d28a553ee26994f98b9e1b52a7bc0e5004d53d62e786cea9e7018c10c51cf8892473a3cac8070f2953c62f287fea9df1aac36a54eda5ce14a2a75c08f02e953a637394e78d561c7aa72c08f02f9538e24f84ad02f553862e48564a9bf04e40d154dd89a605eaa6dc4af02f953663fa8810a9af05140be54d58866514aa69c3350e4153469558196a99f0d140d854cd86161b1aa65c4f30e11532619e9410a98f01241c454c5882e4d6c38754c3895e06c21d5c7e3075553060a886b7068a0be2a4cc4bd0cd212041ba83b129320eaaa5fc4f3081152f605c8408a9771adc1a28726a9731fb43bb54b78ba617241c454af8d4252baa5ac017026d52ce18581612963126436354af8c261c3aa56c043007a1012a55c3dd080152a635982a70ccd529e20b84e10e1d52962728710a533130494c54a3897e0c2ca0b54a18db6527e350870ea93b007409b411b829a046aa4dc0af2409526624b86c102c5525e37294958d421c42a05c669281510868ee842107c5524e1c88426a9231a849a8548f87ba13e2a46c4cb0a7149be0a9926ea917132c29854898276060c0d154878a0214ac0c19485901647ec0d15483a536068a423c093108d50c696a852a908f133c2e994308e77105c327873b108d1f861d487e107e552060a58026a8ff1a84a3ec6db0e2151ee9d686f6a8f301b41d554778d2e120208dc2a5023551d62c18388a4b7496c8d5547387ae1062a38c14b023551be2ce8218a8db120490d82e8a8d71b9c39148058e6a2012a34c6b70e41519e2bf8388a8cb141c976546381e60224432522584164892a2ed3850795516ea2e86c2882b10543ff545990365164a2d83750cd21202a30c04f0b0e0802a2fd2a70a5d517624a83a8a8b7169c36554598fc6206c2d383a9092a1b22a2bc6e70e3d1cde39b87aaa8ab50b438f545387ae105aa28d2ab10a5513e2809446a89b1fbc20b542588f211f409a8388a7c31b4c1ba85a307514f7e02683888e5b1cb406153d387b6109a9cbc613082d1cb6396874ca6a71abc3695345823a4c4a99dc03f008611ea99ac153264f0184258531f870a11e2978c669253b047423f52998a1214c2937c14d004d1a1e33f8686a423131ca1251f5a7ba4f828f9c151266947862839298a38714549934ebf8a2a4c7a43ac51b253921ae28a92f08e570af439548658a464782431c18b272d216e0c593de90b30a4c9e948538a0e4cea422c271242120fe19e91c2907b147c9a241e78af6079a41dc507253d20ce28a9352905f074493748238ae6208a412c30f23e920861138ebe902b08bc8f947d3898e474a0d3c51b034d080e0e882028a5f145429742a383aa0a8a102c1d1040909660e9825886ef0dac1bb437b86d60dea0f2c1cf03c9106628b84188a5b145429647118a321c420d1c51b034506a628d81a88e271464389470f8a321c3a38bc5190e2d105e28b841683d3073c0f441e3839e078a3e1c7d30f85200640a88008ef320543bc472d90a61cb23aec8530eb91d0e42987429007219440147d790ca1f5a3c4c8650f11207e43288328fdb21143f6449b90b6126a40dc85b10b11ede42d87b68e6321ac39847eb90d61faa3ffc8750ffd1ef643a87bc8f8b1f1441f48098f8a20ba3efc7c50fbd1fee40487fa8eb320243ac474590121d123afc83d0ebd201e43188068e53218c394481990c620ea3a9c8630ea5163e412858e8a8f207c2a348079032151a402c8210a8d200e40d854689cf20142734801900e139a3ffc80109cd1cc640184e689371ffc24d40098e620022396c72d0011512e350938d8dca062c9c654498b1608260e882088a4f145429341a58a360692a23c4b90a531454294544584ba156c12d9443803a0aca988c4c30a1e4c42a20c14503611c5628c8714a56f148495b53298a3a4ca29f2c4d327c94fee26893faa523148c948543f83964daa981c1dd26054aa629092a88aef00e42bb525783b2495a3c8c1d30f2148e60ec9238a517076c945520983ba4822903c2d7240d488e16b9222a87b16748f251e383b6478a8e6c1dd239918d60ed86348403075c10041ff83ae07fa8dec1db237907ee0eb81fa83fb))) (q (ReplayFast.packedGroup 6 0x5a7e2668534a11f134c36a4e6d858a423a726ce4d1cda08e47224e4d846208fc726569d82d256e2060c03506ee484c060569b805a46aab4cc5752d2e48343055695813a5a52b4bc03323550efe1df921aad2b17a414c9693ab320962b48c51109f15a3e02b968ea46b0a6491a80c2ad1f162cb46c299244e0822b45c53b0a82182ab44c0752d0f1f7c3a35329813a0962897c123060e470a83ec4cd038e4ca220cc38d086e1062838c4cd039205e27dcc4af0e3e1c842ce82f104310ac633082b09f1f3e3c7dc907d057e44ba7d7c2c5057641627c7cf8f1f5e0b148384f8f85720aec7c75685ad0a0b1415d9072ad0b420415f9130ad073e047ef82c520395a0626285110d1211e2312c625072e1092b3fc385080159a62698133262659a423f567d896a10dc294567b822602b40135679896a5882b3bc4b50a5d59d624284970a524b9c0d2567382a20cfc0df81b4aa2312ec2d39510ace310ec30996710e1e121c24a852929b2105ab38c87b10fa1fd49828417090a14a2b37c4c7010e04c40bb566d8a0259ae96e852aabb3576412e56698d5e0524369817b22c3010c2bf83c3071140d68b091030c92457a802d035200a1924818566784fa011c06a566591c6169c46b5663873a1752899cb670b522bf2761cb010b4e2bf2624cc490b4e311275ccec3046a08a41208eb89d8744cc11d82231d8545c68b89114a26744cc75d5171a12209cc7a850d98042004c06a4f4ba2e243641388f4aac3328142d389da93ef58641b149ed93ee27b44ee844113a927b6221843d13d927de50089db087227dab30c1bb0361597e2d39182acbb07249f9565b8b0a07eab2cc04703f1595e2f88260acab09ac8985653a1fa442c15e82bb057244ac7d495b720d5593e879910106324302b0cd6192c9e50e40e58cf0a5f712dc185813b25f5593e9cf943919ea50e458c84b70a0214ac40692ab030a5934b0c81990246593ab28c1d703b6415ab27c1c5287229dab26d439064e335a84ed055213a09ac834564b9e36427413b9068ac8f41ac78e8277213d5866b0c83290dce1c8cb1d9646ac9307841849086ac8358fc18c9640ac8f40a418c8ffaac8b0c2c80e564385723f7ab20d15b05724252b1fd0d70572415a871d0e32c7b446c1359190ac7717c412e53f1ac12042a899c22f207d41d625b85a920db4fc4295504baaca4e1a7d9d0fd20ee09d48a34fab9f563ecc87c826720e53ece135826f20b13eae86790bf04ea412a7c3cfab1f6641d41648f869f670b1c1628fb29f5744cc7d582cb20d9450e89a91490d82450aa79d4f31e22099c7975619a8720c9cb0c900ea9e709b41349058833f1674a794195832a13640cf5639896e14aab1bc5110d261c02b1ac089021558ce27e8528ac630d0c8ef562f8cba107c32a562d80961202b15c04b009e11eab14c5570aba18c2b13c5510022158c09b869b08f958962ea854b0c61588e1be904ea8bf0cd49e05349896e110ca2f9348ac4313fc29454d1a9a21dfa0b0c4bf02c1587e26085090a69529e309838d294d58762708416ac374b4c387561388f2584c23e5619855e19943318720ac2f143c240561588fa11e408a9613809a04dab08d1b7029e06dc43284f50732109a0a7c4ad029e109cb07c3e1004d58362158429095a13d40db528f89864a3a0f4d54103d1582e2a985d4ac130114024847aa3bf57b48ef5607a80e1c1aa0ec25f241649428efd41d2bda06d40d9814f23bd58169b18724ac07022403f8026ac0312e429555ff8dca5612afec4f3080157ee25184ad079d57e622b83ccabef100427993a0abeb0e640728426abe7024c1e555f184ea4142af7cbd308662f52827c093209d57b60c7814b036157ae407852aabd355041bb55e788c6042aa38c18f28e1579600e825eabc704ecac855e18b6201d43a2882cabbf20343f252fb8246140497d55dd831e13e297dd2fb270d576e14295d9851602a41315481829e52029cbc43f07ae0e349cb55c58a165712aebc6a1169d5756a6185352ba71284251931ca98713bc2768343298657461a18720ab9f128439055cd8992118429c55cb88a218c2ae4c1832821571e40d86c8ab8b116c29b55c38c02570637086f8ab7f0f8c27c55bd8ce65062434c4ff10d156ee400886ea0bb181c37c504f8ba2118c1e648698ce621a278acf1520ba413c861505d84ce09cc793504f84da3cca78ad05d209e09a478a55b982220552adbc04b2b6b161410055b3867a2eea97cc13b25f25042ad8c4d70a5556be96a8528878b0f141dc84b0ab5b16542c984b0ab5715f438155a9a312569e89d82c121215616ac28528ab4b148c2908350ab470bdc94f53658ce61b6c9b28710ab434c14294559f8d8e4a9c294559d897e206c99286c909320582acdc00d04bd553e054954e90d321a49bd55998f621e9aacbc1850a0e066aacac4b72a49543e280950eaaf71404abd8832ab2705242da55918246470aac7c6950e05563641c860aa407182c9018258ab17183c32a5589a5fa057aac3c6af25ad5616439880aab071de43e055818a261002ab4c1852ad155fe26785cd079150d63558721286a1c92abec597043155ee40692ab2a1d55e6961877eaaef21bc3bc8852a71f1a840c1813b271d55d63608f5caae7132c9a055718cd24f1aab7c1230616470a3eac8070fa955b640692ab267d) (q (ReplayFast.packedGroup 6 0xda2b65c01300420354b64c45d2b015b1e15c96c5ad86435413a90c0ad87099c1379106ad8314841b896af8d6e5aba4f4c42f2afe56044ebc9e9086610f44eb49e993d210dc4ea558186de0dccac056bf86de0dc404884d107955af622996b8ad773cc47a3826b1e495ae61b983712abd5ade1958702ad6b3ae476a9065044242a2abfc36f06e255fab59c4c508f55ac626983710d5e5abe0a484b0ad5b051497456a9a89e475c9c356a782a20bf2b52c1eb04a95a8626993c6ad2b09d487f55b986220582a70c1eb05c50f8607083e1084d4fae284847aa4c756e4088800b026d48ae2de94e0a3a716442f685648df7132c35595568deb1bd426b86fa9d4713349544e9f8a5a4b9c0d34e9d89ae13949964e958016003407548f392da25bc2b248c39186224c47993c112813a1e02b968c902b074440a4e1f86a61484291834d1c3d399e0ed825f0aba009a724ce871cce09d47244e1f9c3e3a3a748c0a904b539ae2c08e1b808e07f2254ce4b094a129c254849d1cd6386a73ece6304ee39fa73cc597042539c611a827318551d763ae879e9cdf1604125804103f9397e1248e5e9cd709e47464e5584d25a52729c5210a46274c19e89089c8339047318e45043e394a720ce6b1c8208c472a4e6b844a087472348458ae6211272fc59700be085a703c5e704b100de29185211d160c941a680371cbe387c25384a91c06381c16882f89cbf148428e85231636340468493ed177939765e493ed165139663098d1e9caf16741094e338c262c82717c0630421081e70f82069c5b178c3054e29867633aa70fc5210a46386619b83391795382e19e8adc9c0f086c7348e79044a08f411f8e0b1cad381656e95551655380e7268e031c0e398c10f82371c09380e726821b1c8a391c112823d1c8238247014e078436087411882331caa38247034e05843639347298e091c09384e02f82149c17084c108859700be382a708c05f04213836acc829a9c13017c642c597042931f627884e90e0d30d628f8521187e184c61a4c7981fe196a63bc2a505f100de01b8e8a97371ea43c596a0840f14842918bbd067a342201bc03703d65aa20f1c3370dca13fc9704071869a0be202dc5070dc24faa01bce5100b600dc0ef80b9050d016e02d82b704ca00dcb50878d0e8a1e1c918803303be0c940f182071ce215e472980711cfa38a2038c51d0a46014c0388157039a38ca2bcc05518fd081e2908523040e0d34734420780da321463b8c7904a1078e15b8265006e078cb50405b806e0adc13296a100b6078e3c487a71c19016e01b8033056e0994b50878d0e9e078c702805b01860fbc73580ff1c65016e04c809b00b638a20f2c05f0b3a08520f1ce6f056e099401b96a10f121e9c1328b9b1c123a7201bc265056e31f42bc832503c6384c13f80370a42148c7164037856e386472f82b7006e1e1c20581e501da38420f2c1e51c5d00de0e7803683cb0adc103851f0a4238c43c885e10a7a179c0f28e9d1cb21e242ce87a70c5a39fc31c922a9c3338147378e5d01da15d42f38e2903ca498c7184e1384ca386470987890f4e09945cd8e091c3d2e6e1328b9a9c7b1e9c14c4e31814209620f1ce7318fa09942bc83250a42148c0f18e2d869a3a3a0f1c2b7005a078c3c487a7052a0d547404e0d84ca147c29082990c723a8c3198ea497373a8c14c457984ca39cc2bc8b9b056e31f401681e30f121e9c7064e2780aa082270ec3a70b61383614c96a71d49382628f85212d4a0a625cdc5791ce631f45cd8265056e0a2c70687890f4e382202dc51f0a46016c0754e0d83ca15d47434e0984ca0a64b538e0d01f238f22bcc26518fa39cc71382b70af2387470480fb1c59387615b857904ca3874716c2990c8a18fc74a4e1d856e099401681e30f1a1d142bc8e1d073a03c414c80750c7e014c7164e1d84ca034c70e4e218bd2096270ec51f0a3a119c31c8298990716242d84579839e09943d4878b006f079c0f181e5006e15e42ba8c829c27078c0f285791c4215ec70e803708ee384a715c05718fd38562908523069932162908523187e0cf45c74c839c623a7c23b8e909903015c1044c7f8b1a082263ecb9b1ca131ee02b944898f3147c29085f12d5931de28f85210be2164431b4c6d815e18d25cdcb9b04fa389a635c1830a02065a5cdce270502399c70a81eb23a631b45cd8c7718d61a8441f4c6b83d631ac0698c7898eb13f4aaa4c6b8a3e129c64180fd01a603bc63a8e2d1c56192c21e8c6a98f3129424e80f901fa03bc7168e2b0c9610dc2198c6918f631e42e683d098ef147c2908c8501fa034c0778c7718f92e6e28f8523173603f406980ef173231de2198e2a98db474c70a81eb0a3e1294290851d093a323463f80f901fa034c0778c771c5610c421a8c6d190e0f442e68c890d42148c28e8b9d0a4220fc64646818daa1b442db868098d7320496b8c6aacd31a44b3451d39c2a03e472f80a11c2a099428f852123a60d4c71a82950bc215042f385e90f523a7439791fd1cb25ab62ce8636a3a7147429181cd095212748e956ab90121e62b54c5210a3a148cb545693814238d6b4982949c2b38541408e34ad5330fc5c78c3727da2bd2b53c51f0a425a9631c8632ad47167491c56a18066078a751c63f1d4539f628f8523015e018c0754e4d9c9a39f473182351c8d) (ReplayFast.packedGroup 6 0xc445455805866e46caa39c43328e55fae18497ea890b0f5c1498484b007351c1848c58b00316a42d38c58a8671ae4a1957ffa67605ea1dbc52102921adc42883b723b55ff637397fb868e1c82bfcc1491a795fde1d6806d02e95fd60a4809523b55fce1a59028afe30d2c89f8fc9057e425234ac6950d0a1592bf7c30503160cdcbf6848925495fb619b818b060a46cc95297e70f95547e1829370a71b1a84b81938d10f21224a8f57eb8b521b12bf4c33b15115f9e40d94b0ab870cdcae143f7afaa0fda936c4c124d90e561b88394afcb4b0c37a57e3873e126abf0c30b1a6d5f7e26096092f115cee350973aafbb1d2c3a0542190361f8c365942107515f6e975871eafb31adc38f57d7823a19a493657d586ea5f4e33496eaafa3512c6aa57cf841a0beabe6c1eb2f0d4176281905caf970cec6ca57c99a460a4465257c78cd25522be2cd23052630dabe1c33b1a515f06be08026ae5f47ec969972eaf8349bc105807f01ca5efe1cc806aaf7b512c6e357bb81260f42273c7f509cd5ee61eb87ef0ffe122ca2957b7866e0cf46e357b58aa25ece2b1869aaf63042c20f8100af5f0cdc68057ad8a965eae1318286af5301bc0b157a7808e5daaa95c5492a555e9618892a2a25b41e489682bf1f6d1f0e3e192ecaf47153c2b0869aaf431674129579f8a9e155c2eb579d8a9e155c2ea442d8aae0dc42ae837308595e6e709817caf3315442ac81d903ae1754127579785fa0bd435982b2abcf0244af357958b5240cabc9c5ad0d421b9419e93f4af23012c0ff432383a60754191578f83d60ba2bc6c11505655e2e2ee90168423084410980670b3d5e26260926d28ea4faa05ac0b504c53a9690584f8986b30d4752578780fe082c126578583ae076c1415783867a3652bc0c69728d95dfe12a824d0b2e46d2bbec1eb0515519e1de9466aef70c4c53553778976169c21f9376a6ff128425182f8a03304ec9bf4f7d868251a275ad0191efa056c75a577985ea0bf40a682b2ae97093cba582549f630ae47d857778d6e1c92a9bc6e12a6a54da24ec49d09f15dd6330974eaa6b146ca9a57738ce65d4abb8c4332c6553de07094f6aedf1edc167576da45e0f32bb5c58503fd5da619e8d28a6cb1a849b2576788a610a2bb2c6e70e0d5d8e14286eb2bb15d86350973eaebf147c1c88850aebb4754976575b83c24242ba6d74d10cd5d661a08362a0bb1b8482e5757867a525abaac54904315d4e25b852b101e206c99294b2aea30e441f0574f8b0a1a6aba6d2d328fd51b623e84c328d95d2e02f8218ae9310f4ac257478b0a1c22affc33d2bfd5d1699d8176ae870bdc3625741852229a2b9fc13b27195cf61ab92a50f9213949619378ab87140cae1939306b15cde19d97372e6347ec9699730ae770cec95284e525955ce60c583370ef95cde18892c8ae6b19ccb99c6010de95cc619d972fa92a1394a0851c7866e04ecaae91c725195cb68fd92d3034e1394a4a572b897e0c44364572987ae0e34b8b57278b72171498d572583d60932b91c25f0a960802899c37109612dd65ba843316c53b0e89985ad1d855c8627e8526a86f032c0678026a24b131c095943696eb10c421e8b749ce3421c88591691ce23d22864d15d22da0fc47a4509da13a432413a826721d54326892826f21915bce2a585530bb554062509500ade307ec2c287009def3bf477b82751df55b6e0ee81d905f55a660a496f302f9513604896f12db54e9e19b9698908323444678026890b184c9d38651090a513442053a78d424e9ab8fc13329d501ee399854680f301e4000807a8d8b1b1424386caaa6b062ca9a571d82925392b8dc903120e009ab8cc913122a009aa49c44f29255c5e35086e50c26531239dc6010b4e10fc1eb838d0e755c56300860717655c4e19c8b4eae2311f49f5866906ea1b2c8f683a8ae1f1144299849f0946109cb86c4f5035d5a6619c8bf0ad1f09e4b4c516584525a3a81ad16520695c2e28195c2aa9312fcaa44c35986a30e2b84c269265139b61648e6ca57b060c95e56f78a425bdab7ac3272de959860a296609f73019c7dc569d80ba5a72b33c0a92ccd5c1e057825aae0b132c9e354cf82a2533a0f3c1cf03cd208e01a8822a7d713049f5565d899a5972aeac1c32ba956de17095b6a9171434a4557038dca0ce4a4a441da3ce4a6420e80650b36117c318570185420c8412b828905a20a1a838c14920e15b5e18e87c10f7e4abc43b96d6ac1f10ac21483992c1d5bfe0e4961e8d631ad4358931b25d61c8ab7ec437071a105a210d1fb0a361b84960818b091e1ffa058c4f901621082b7dc061076e0e6ab7cc1b9028a05f496f936888330f5c20c56f786e2134c35584b0ace31b94b3856e786de0dc42ab854f09865b9ab7ac68b0e055bce25082faade3155c2a785db1d72175ab77c08f0bb15bb622e8402ab43568443756eb8982142423c56e986de0dc42ab854f09921184b73c3c90796024c2eb56e5864a0da2b71c6ab211d5b8622b96beadbf0dbc2b0854f098e11ec23c81330d353ef60b484b09f273e1c7de82b91f2510b6317842cadbb13dc38356b59162169c4525619ac32280275cc4632d7d208675c96b5104241141198ec6adb70dbc1b884d1079d57eeafd85b4adb358a4a7356d783165b5619e96d38e225b4624c81a4ad9f173c12956cd8652)))) (q (q (ReplayFast.packedGroup 6 0x1af422e86cb19f6143c263971f026611f423d83751a0219a425d8323303a203ca0b85ad1861505e3f1881b09761b0c24a97f68d974a3c0988133282d0bdea6f907d0646340435e94df08ba504c0a4966f282e1b2c25d82f7303a20349559878af672034955950ea82f4c44afc98230afa5eca365c2f7098e5c74a0994df20fa0c8c6d29803096e1b2ca0b42f7829259bc263971d2826537c22e907d064661f44698b2f15f613fc339982316a20bdcc185823898e143c947837d01221296c11812b079612941ca80a707be6182a6fd61f29bd067605c819cab270244ac9581780c6085aa6fd81730250e3e0c1838f064612dcc0e880b101a203c8fd92ab10362a6ca6f84c7011e53ac0be811d027260cc6355879a6ea61de08e950ea9bf141c0c1987701224db4a6f9878b0ef34dc3398c4f306235c2a0bcdad282e351a365c4c72e3a052419185210d6e12c41c584c7096e607440787e31036203496192ab0a0e543c08e988502ee620403686cb0b5a4dec62146cb8d9661dc1d65881a6f6351ac0bd881071e0c8cc4198171aed621e22983e0b0f70e3cc3d58178646605c6b95885901a4aac40591fb0a0e060c048987902ee537e06b94deb1070c8ca098a78b1030e3c191987d145612dcc0e880d258613fcc40937b165d6206a098b40a76f4edc9e8438fac3e0e3a9bec50726f95eee25584a10ba25eea1c7c323071e34029bec60730964df437c587d86462d5a1c7c38f30fd4f4e22593d2a61761c467d438f864661cc0c185010fca2034955987d261604ec40591fb03464b0c25f851b310238fc785809b310640744cc899d1af2506499f86e10cd21afc338866b023e048437c93110ffa17e46b88059071e2012c41c32330e661f4c4081830a021f9440692ab26164f0480e988327da3422c41c7e5101a203c99287e325560cd435b872109da13cc6819419267e618408e815b19f6110ca4c5881830614043f2880d25564c2c09d880b23f6068c06b9842b0ff0c8c683587d864633f4c399817896e607471f9816b0f70c8c53c587988c64c2c081587786ea61d6334847eb02f203495581830a361b84c0b9596b0e70c8c58d58718d7a1774819986f8b4e16b4630586daaca565ac35c30918a161a61a08366b0cf023c0855831861260c2bf2c6032fca149ac32d6bb04e209dc8605863870e100ac30c45706fa100ac2fc86f30bb4c14293532d89fe4cb2c2dc13b289636e217bc2f725d9616622e810aa027169c516407b80f60a8a1a7c34f2025615e09d8aa4b07760ec0cd5855ab625252c29c2350d910c8ec29832319ed614ec0a9413203a0c441918a86b0a3023c0be8255049a051cabe584f852630f2c26c8071091612e28280bd03356126150831cb08f0cdcb365845901647ec97b524b824e492c06157e783165b5a453c45d08091c2ebf383568647587c3858cf1114e0c8a3b0c10f0ec11c2ec0a82b70e1560de09d928d00da60da191c6f3064560fe34c8729870a1202191c3232c3e605415b872914661c2e25b981d102e1f4440692c310161ef48fd84ff03161c2a394c507030618e4c0a983f096e6074abd880b101a205c3de92ab25861f440cd80310e520f9419b86e12cda108418f83590df20c3c04f82712469610e22e81068e5312dcc0e880b23f6203415b83370dc21ca2c1fd61f15011cb615082e686471bcc512983f06a6587c812833104ca141c0c183e5150212dcc0e957b101620348fd87bd2556066c01883370dc20c8c21092c106da027c09f81410e59610608e959cafcb5f94406583fb07e5e9453e583fb07e61043009038b0835e9451a583fac3e605415b8507030638fcbd2983f033629f4bd286e10306146cc0b98391501605e405880d2586605ac1fc77b10e24aac3e487710f7a47ec28381830e170cdc37092ed08424b0418f81a706b20c7437c866b0bca04fc05082a304d61c2ac0fc4cd3015229ea0998148ec31d843d94729a5864aac28d81830a0e066cc0f81a5034e1be404d8031091e04fc0a08731024e0db41f4875b114e1ca2beac29106b91bce188901c87e70fccbea86f2b07b0e0c99d96092c5601423c1c783034960ee05c8106a9fb0c4454154b9886253f2923c127248e0a8a1fac3d729720fd2c12c80b304a4702c1cc4b73039607e0c1981eb06f060cc1ac19b30674c1c0d158318b5a1b12afcc37d012257e2040c37d09860e5404083cab05f4c441be809108ae506ac16c3db0896101ac15c11d2af560a61888a74b04f0e14b7543ab8756203ac12c4d90a55608e27984ed30430df4200581f8a0e0662c0ec4ff0a55567e25b959eae7b19cc18283570f96206ca58973d09b24a92a58c48929615f9ebf392a4b03721c4a32581985461c2e3858258b02f140c3ff83e90df1571e24c95c68f3b11ec3ce847cb02b0d4cc09c32f2049604628186f909c20fcac07d37d03355c46231865ca84312ec28484c128425c42c06d40903315f9e3e584892fcd5c46b88877527715f5e3bd87f8a71b060c260830523664a943e487cb09324aac40d86c72fae0662371c5a70976206ca108495269519d6244973a8cdb04740bb412585260d7205dc50503060c14350833b271a5cec8d992cb0cda19d409f81410f8e1f243e586e325a64aac40d87150332066c3648589024a02eac05c4650a7102ee05d8804b0130cec6745807860a) (q (ReplayFast.packedGroup 6 0x5dc25d8b63254a0d5c2d181390f921f3ca8292ab260a20cc6c384c70a0a60323becea30dce0cd467887212af60474a83453780124fd424b439fa77600261cf8305062229d43be8537073e0c44bf48009116b0d643e3875fa5a65c0a004c2f70a6e00241cf875f06225fa40d0834d2e820cac80f477d8a6e0e7c1888a888ebf0c449b58a82873f0bdc00485371d66060c0bb84bb066e0e7c2d38b62873f0cdc9b584bb0ebe0e7c54a8ad10d424e34965439f830612ec1cf92f9024635a23afc33726d62a0c0c184bb25f20474c3c40098efa0c445408eb30a6e1df418897e9030620cc40591fb034a04fc0a083112e5a20349558501060a4fb497f88b51172066c018809b00121d7c093477d8a6e3acc3be97c31502060c09d92a48efb20cc40b87d106ae5fa4419880f264a2034955880b23f61404c1b453782ee0e7417b86bd0dce1df431c85a70a6e14348198d0ba56e46d438045378a6e342c29b81770efa3acc98494fc8a6f05dc3be85a70c720bdc373839d0d7a1adc979850d0a6e40cc38f8451256e5892979c77d05ee1b9c759817726920c4454086b70b4e060c25d85011066110c405880d101e20448fd92ab0fc6210c9799675034e0ebc06b806d30654bce19a835525e61c9a9a4c1770efa169c759818309764f5a984c5a7030612ec280883308864d24405880d101e126424a91fb25561f8c0d183af01ae01b4984477d85ee1df49b597a5150553f69518aa08efb60c43be901d1a170c4453b477d9d6605dc3be94fd1a151df635b8eb310662034955880b23f6140417b86e703061c8438f833527824ea40d281a70272035c80e96db3076194c81986c1207a1a5c44d942c89bf50dc080439f827612ec28d86a106765cc43be88550eca137c272839f0d9159deace87caab8f0a441ac5531888612ec2889458aa5b09e48014c4988863122a91c86b06b14f66221852ea4ff49fc9a54eb3892e4074759830527b22cb49fac4c72e394f6675993bba73a0bda946c253049a17141004eb3a03a32461888a2498d32154c2a885e873f4a34a4a839f2a61312640596768ceb1f143cc449782ee125c63493bb0cea0bdc7598c9127b20c141ce939d18914f661ce86bd276932469ec8ea3066e060c25d8b630b4e4dc464853d9830612ec64385a727af0cdc5b14eb3a77619d417b8eb3060a4f5c9ce8c40a7af31a433a8501106620349558ec3a7ee4dd2759cc691a1605da686c33b06ad169623d947508f9125e17b936b277630dc63493bb0cea05dc17b8d0b060a125c9f6939d1899125e17b8c691066203495585010cea068424b97fd25fe0474a80449785ee1b9c0bb93bb18d220cc40b87d1101e1f8c40692ab101647ec2808639030619d425d86b7066e4bfc960871f034e066c1ac811d092e050431180d7017205d4083806d00fa10bc1d78215207216947f382772d19342e25d984698e7200c71e4c69a7762bd2622c80b101e47ec40d93d903492d8e5b1835696cf54843e74b63a54a571c3e54b618d422bf436484d72a452bf635093f49247144c069982c9243012c0fc477d862204ec25d851b0d425cc419d91c110aa1d94a0884dd0d924a34bf187808ceb4074187831114ad1216182830f062229620bbc2f72a5a05dc2668ea30a1a47a4242808f2e3a05f409c944b1b0912160bb82f70a1a47a4a96939d1a1654b417b939d02ee41f4751936b0a1a47a42668533085e114424281830efa021cbc4811d15fa442c5b086748efb54b417b939d02ee41f4751936b0a1a47a42668533085e114424281830d7a17740ba811d15fa0cec33a901702fa3acc09c82410ef919d6490892318d2311433a80ba96c30a4c6864afd98e6375c6ee850505264f5a242cb6b15fa2d9c7618b6116c60c3c242587b896e61eac1ac179027260d2c40c4d1026260f2c3fd3b908f961ee3e387cf30ab4b4c98298549a170c141878c44986707740ec82fe82ef54b4619987b01220bdcac98b4902ee4e746854177866e062c26892a506ae04e43e487cb02ee4aac40d811d25fe52c428286692622361ac3ec7c925564eb2c3dcc332a5a024417b818b066e61ec9ce987d2fde60149d4866910d613f49888b44b0fb12dcc3e8501165961f619b818b0a56202c40691fb2556069c59680d7306561eeac9952caff321ac1ab4d0b860a5fe49b64c33a03a342ca96830f163a55ec08e94eb186554b617b952d0a1a47a43798a7aa6d714349b5538d89ae4e32c3cc69724d961ce334926caa5b54b4c18c6f31501608e0c1812325f115e61138578ae5b47ecb9681a7030628eabf6c3551ffd54b6379952d30465fb4bfbc30514e95fb619b818b096e611c51398312fda21ac33484fd2fed60c6c028a74b04712dc17b9823101620348fd92ab03160cdc0d380d730620c3c52b8093144a60ce2809308b063611c5125823896e20cc29584fd0d2e5fde9888a2eaf2b1444bc0552daf4a29eaa6fc6e727414c2e8f5881085ef0bdcc3f4c598a02060c04893b902ed1ee683e8d00862b1ee418a42f785ee61ea1c7c11d267d0bdea6f83230d7a0bdc1c78c591ae24c2c19186bd2f2a40f4a9690330b4e35e2bcac67319b14c2e191971f30e1316635e94df071e0bdc26383232e3a4c2a365c6bd0bba369cbca8c58871f115c36542f7a9be41f419182f71aee5fdc17b838f30e55fde19194df20fa) (ReplayFast.packedGroup 6 0x2184350907d1b4a12dc6228b5090c3131c4e88dad01220df489283cb08020f7c1ca464f88ba560437386b70e3e537c1d4942d0032007c4dd80eb27790ec60048d471ae621846a382f70012065c6a583b123fe11448ff842f1d46131c6bf8d792a7a35d21d8c3b10c9d352e1d88d4705ee00249b58d769a8f0bdc00481970762351c26385112e3a21846a58db118b63a8c9b591ff061236e46d9842f08a21a843718daf0fe621e4a534d4b85ee065c26388612e3a00241d88d471a96371c6c491ff085e11446848d032a7a33fa6c4c4bb1b11371e6a5819705ee131c43084bb2e3a00241d88d4726d6362662f8dc706125e4a6a5c2f7032e00241d88ea31a01218617b80090a2221848f48cfa9a8f131c288939d1a9a3524751936b23d247fc6aa8d4f1a8e10bc228953d1a9526fe2d683090d910ec60048ceb032e131c17b852510c214dc25b80092e3a26fc1d88db91a92316c5a986a10b5a0c24622c50120d90ec627e84b70012065c292886105ee0524263971d0a6e26fc62283b10d4210f4294880d25563624184817930ee2bea6c4c4b70a52203c40d880d25561444364959f0b5a19a46c48afa876312dc27e843d0a52203c40d880d25562d7c63381830b5a0ec424a9036988b065c00489811306310c2d6903720320e2c1c69211310e352a4dfc4c7029212dc29086b72d8212c41c59007206e26fc6a48c5b16a60c240c185010a56311440783351d664f5c2218db2a06f12dc21e84fd0a523acc40750078dce14442d385ad123e3184a2a87009d671f8c263951d075d370e2888d89b0ee11f2430c64f0012065c430809119f52186430800919f92a3629492a72fd521860cb8175023a13f425b80092a4e2c6a3bec30920391dae98b92ea8ecb1284a6d464f8012340229bd3bb032d125e3098b5487631b2436182c90331068e37392d0832f0ec40d195c5032d068e24b839f097e04ec17b8197030600243278537261235346e3830b02461a849df8d890eca1d9c6e191fb255611740d180d7020e02e40ca4537827614dc6d28d4d1b8e4c4418581230d421df229bd56f1a8e26044c1928f0b96047429b91c28c9f125c09d819700120bdc34b9311151a5ef4004839f092e14040c1813b0fca202c8fd81a301ae203495584bf032e146c327876b1c7e40f480e84430d7e40b43fe844b071a2182327c45d3075125e24b8009073e4c246804497892e0024675449780120bdc0cb839f092e193c6804d3f81a60cacbbe464f8d6e1a5c3738513030614043f293c1101a204419a92ab10861c9c3078d3f0b4e110c328864f0e120cac0cd8277193934fe15b8d3f1a05125e0cb800905ee1af424b8cfb08ae4a3c98896e70d2e34ec2e58eb29a7700440118136892f0bdc3738197073e002424b96372c4634ea6e0c43f2e51362625f830b024649fc9df4197ac3e065a430d44b1b811fde0048cfa8f030cacbc743b1801229e21d4c6e723e9065e0048a79073e065c0048d0102760024ab78cd905ee1a5c0c1813b0fca202c8fd81a301ae203c99287e3101a4aac1d4839d0a220024c2d950f087a4ddc08e848106ea486c3b583b100da52648038fdd206e5e0413a832b19391dae9f68dcc876310f43f2880d0fd614040048101021202e422987f727da37021d4c13b00125ef409d80092ade336409d87e5101a4aac00482f725e62a320cbc39f1b1212fc09d818300120bdc98389c7138a36c41d48d4d0616048c9df92f90ed61cf40cb833523d6218403693d71b86169c21f934326950ea617b8009260e36c4282938d0d2e0adc28884bf0306047423e848109420dd4bd794110f02206c3f193f51b86169c21f83a9092a0ec40ad86c8a7eb068469f97fca6ef10f499287e31036144408e953102b652649bb53d78dce58dc358530782761f9440692ab2ade0bdc004950f19b24f0419a86970a221b9c08e95cf08f936266c4839e832f14140c187650ece47ec95581a3260e065a984c13b2ade33626c4c0091b120bdc9848db11b4a35342829249023a4e36bd78874a61300246c482f70fca20349558cfb19b24bce28081832772492280cc39d30e13ace336901c9b3319a4aa84d89897e04ec18581232b224efc6d887670a0a4aac9c3449785ee0e7c00484972c8a34fa24bc497203934fe37396370d6e1c8438f83352782271c4e28d4d285a52a49754d3b9b4a26f44dd93c1066a1ac22e5c51308ae024c988837d0d060f34a5585ca893710fc9cb861307ae0e343f994c509ba126a5b1c47d0902130c90d46b18d621c82546d44b1b5926be1c38480935b1efc18f477d8cd24062336c53714ba0c24546453786160c4c6214497904a313a1cfc009163505de7ef821d1fcd00260bb877d0b4e0e7c0048eb30306125c25d82f7135a14dc336850d20fa1334299842f08a226bc19d8b63060a34e4a9e8d3a935f060c6a28d8d1b1e0c14282838d284126b675981770efa0e7c24b800905ee3a8c9fa92f3261233c23bec39f00123acc24b817709760bdc3be85370cda41f49b58d891b3234fc4d689af017519b6047818325e64e349528357027212643e7930510663654263866d26914e360c197cb0a0220ccabd880b101a04748fd92ab098e60d29a4d2cb117361f41ab477d8a6e33cc24b8eb300120e7c17b8ea325e6023c3be88b8a5e70c14a75982b1a7922e675980090306))) (q (ReplayFast.packedGroup 6 0x31ae0c1948318d5622e04881c50216118408080d70b6a5ce409c81491776622c67a49d1896e2742c45ccf11632622625b94869d3f060c74f5887838a5b32bd9c1c5012205d28f4c1c123d13ff67fe97b2b10b30dc1468ca48a8748c43d68e270a860a8ac41c28903f14a9e25b85a70a4e4a9c361531d83760514355931cb0fb0104c39c58103fd61c6a75808f249a0932c2dd1230d8244aa320d85b22461904890585b8c8a190c8cd5745898e04c4ba258558cc20aba9c0c5112c6e4e04380579185c25e42c20c053307b00a403a583b815e098aaacc0b12ab14d36263934cb06f070cb0f5835898660f2c19c75f306521ce36d833b03061e0c1ac849910e560ce25b852e8d8f12fc18886c6b063141c95592c3267e6034976582f8ee2219cc12d33f28ca603608e987286cb0cfc1b2555786821adc2629556b00f005410a5803ad661a6abf4c2d104f6594c159801d2e455f8e13d825aafc308d4b4b57bd8136030abddc05f048a025a83fd05b20fe08a482057b39fa63f5411f8fd8af5f0c1c1848a70af1f3e2416190849ffb3ff411a8231202d3ff680082391ff95e2e2cf9538af031b9c97a575186a6601c8d845f38be60972ba0c12310e95ce60a281bb0b695cc628b84fd2a115cb628886e70e015ca67e6916f058a4282b87c113026d122e1a980088827122c2098730adcf1adc39356d58fca205c3e8880d2556202c96987bd0a0212e43728339030a1c4c18f966d06b2066c1868e54ad1b039ca8381c109d613bc2139675895a06ba3afc75f1015594e007800d04f6097c2ad82b2ac8b0e941bb548d88ca52329cdd39b031e5be2b13c6ab29f5589619d830306ad21a625b8868ac470714b8e55f98a0214aaaf5d1cd0e41526608e815b293156c60c58337034d06a619d81a8ab3f266caafc1490d5e5b6aaa2c347273d171e2e385bb26354fa60c586e527d214ba0d4d2d323f606a2a9ec4ff0a5954ce40692c32a4f13fc6d2531f8d1a4c7aa8ec1dd03b20bd44a6531f898a4c7aa8cc3032545541e0e0970e8beb118cbdd40b58bea02d2a7ec4bb2a65516e25d945aa8b312eca2c54db8046589aa59c4bf2965532e2888700a9570adcb29414f8296053aa53c6b72a894b3e21892cea8ab13fcbae981ca85b1a249885403898a500aa10c4ff1b75506e0c592d323f61b94b6a54178b821b4a0d4c1a70352139424953f58b760e4c1e453bb887614b2439c8730f8d1c568fd92d30e261c5427296d09d7f0cec3e387cf1d7e4b4c98295b109254e3635686d4a5cf4b9c2965383a45609529bbc58126bf012c1004729ab6a1ca4100535986e60dbc20453478db61be298bd34702c54c268ee862ea60f131498952f3827606a293fd7e1153549ee96d852e98d312dc63451f59d3a04ec25b86a12e5e60928f6c13902f547ae2279750a2bf113c08250b7a6f6352284cccad03d630fa836c4ff26f502de1ef80b6a06f101c1ee80b50511406609d83112e71401e35b9313070a128c619931a9f1f12c400c839a9ddf05240384eb389fe4a7a751c3db0851371e202840708ee532a6e1c6e109fe60746ddd1d50df136c619b973c9b4b1b846cbc6030df13626301918488930f6c22484069af3147c9c14d4b870e11ea6a3d28f24e24c4262ac4b70b4e4f64221880f30825162622c7d7105126b618990748f7301b4b5245378cd6108a223c3db088e54621d8c6b706821c921d6c4532abd0e7e07e865c85ef31542d48d9680131af417b8009032e0ec483e85130c9e0e7429b839f00da023c4d689c7138a353462f85ad06121ee41d68169011e48441ef8c592f150eb683e8c5f061241f462f85ad0a26131c989847b0cd20dd41d6838d1b760f6c62c90188f73023c83e8c5f061216b44e289c700da033407d80ed26d2131c095931308f619a41ba83fb075a0e2c1c687b8935b193c0048d47188a04744d68b40988b00240cb83b105ee144c32784bb0a6e0e7c6a3808f1a96131c0438179262611ec0a186692ed60ac41b783751af261bc6228b409af3117462c83db07be35e26a5cd89023a05a46a54d89810e023c06981f901da03ec06684c702f24c4c23d84ad02860ac41b783fb084e35e69b48981138610dc7c74d47832e0e7c04785370c9e12ec17b83b1001205246a3811d1a9640641ce86bd08ba3164ac0840507b60f7c90883850ab2260448f89c30bb616b4184843722bd352e05c80cd0d96235446992109a8f4dd40cb4c598a264d62622d4170a0257aa1d5c437075659f21d6c4bb0d8a47b41d649d18a025ecc29449bb9dde426411090b68f73109c6dd439f832e0ec400487b9073e065c0ba811d0c9e26b625d88618a02549a3fbc9ad10ed1b2e280952518d5193e0cb83b100120bdc35e84c70c9e1b2c3fb80912dc2115c988837d2836266c2e546cb8c9e065c26383b10d7a5c74c17864f032e131cb8e80090d95193e0cb84c70762117443080090c9e35c2430c09106fa49ec9b6464f832e131c17b939d00120524b8e864f26da600a327c009032e0ec417b851308ba0524b3781a10c9e218435084c720fa26ec2d195f91b4a12dc5a885010a56203440792ab10364d7c6e149bb8012065c1d882f70a2611740a4966f098e41f44dd809126220df489286690796100436283df10ae0e5495589c518b2234a4ddc009032e0ec417b851308ba0524b3781a10c9e) (q (ReplayFast.packedGroup 6 0x994ca98fd1327e3c0c0238fef32823fe42bb87df0e8e3fb40ad872b00f23fac1d282d11fea1604aa9457780560994ca98fd1327e3c0c0238fef32823fe42b883790aee0e943038ff50b0208047f682b705a2056c33d8fea8fb7654c7e88265008239bc7fa8569327e3fa478186491fde65047fc87db043609147f08fed0b161b042d78827246232040768f648fb7099402099411ff264fc7818e6f1fea483c0fc8ff1056e0b4416d8feb1eee3fb432f80390d821f6c1d080fb1fe508262c580570411654e1378ffab2a309942c29553329f64fc7815947b28e3c1aca6c58b0411652e7f7826d1fad65263608fecb28f40841388feeb28b1b047fa594385a24732ca0c2dd2b6964fec9f827704e23fa2c9fcff704d2400a781cf051e1209ac78151c5811e4712c9ec1c7001164ee1819590aa47060c2809522b273483c23f471586761c52249c8770efe1b9424992c0b26f0ce4b365547899e1abcaa359358af60de4aa0d54103cd58b6027962cb2670ca438359318d5e134c9f287390da164be35b82fcb25b062c3c1592b898e05eac94c08f0201649e0c1878306b212643e387c925a64aac9d68710b24b1ba4a545923838a53aa0cbc1cd032d648619d93c0b23f559497f591d83960f02270c13b03060cec8e043f78eee1dec3f688710df21bd427083f6b2370c4496e5919837e0d82c8bc0f7036d64560f582e6aee7141c0919772b2275594a875911823a6432c87c311296256e2c86c691260d642e2e998f4a4d31aac934590983864fcac83c12d08f9078e0c181e2b20b1434344968127961b3c35699038afe5452c80d1fb2a7563fe0cc98fd8ee24aac969880d0e22121c29558fb838e4ae2c7cc4d3273563de0c1833b03361dc48fd92d32a761264a3e408d811a05eac45c69126994e66419830f273161862be95ad0bb14da60a281b925be622c9b4501f8692407a1bfc18b265902061bf84f509de115c9479861094a044cb8780cd010204b21bfc4f509de115c1bf80d1080563d626783d0af23107c31956ab8b0a5e42b22c1dd03b20bd2821c56d2c8920be918840b23fa150441749bbad56410c11789baad57077c11d89ba84130824b5585aeb043143cc10521f857a487ac79c14302524ba2c78cf1505063272c77d6f713a54b7696e87e4b1db048c33994b2b1d70474936514585724512c74c337177501ce3ef874700e55abe29096aea64f051c99358d984e24122030c3bb00c20e6a652cca531b229a4c73c1c72c3d63961989154b1c70cec0c186db2596638624c92a4b1b3329458498db193a636465484cb2c3e07045d398e531c63264c708c9ab1cb13ec282853108b63282c71c3372e81638635786910da1637e3579294b1b7072cb0f58d9ac3e072cc6c98db195a326cc6ec1510d6e4a1c1a284f70dde5ddc20e81b6b1b762ac64e58d9993a0c449518ba6b1af13340e3971cb1ab17ccb1d871ea4e717642eb86af24e5634e0739672b1a34554848821f2165509e8c486c123053ede7db942722a557ae1a086b72bd64a82bb6d08f0afa5a82410c4630b9a5db441058cf89a6551a90fc317243e1e62b4bc57504f25a5ac66c7ef25a6514c24a870eb1971abc17c58c982920be26cbc5071b2d4ab608e92acb18f12fc57e58c5896a10f482e9633a3aa58cab6bc6e503160cf4b6b58c389a60524357851d2ae607248388539211e50ec93883c50afa56b417d82490bb1559e0919566b1834abcaae58bf824655aac5ec6e102fd524625b949096cf2d9c1ac5521890e5482c26c303309a19e2c5dd465023a0a8433482e6b1730a2416d8286b16f01a410a58b58a0e4e1ac59d7d7270d62c695986ed29cd529618081248f871b843e15431896e50c4b814ebf8f8e3afc43592d3090e5292c57c6a106224b2ac56d185212209bc86e53e9a7d2506c405527b860612e493d8356b1570c449b843ab896a0e341d558a9a6761692c53c4332c665cc440557eda03e5fb48084e2b852e1ea43978e2aa4ab495441758a58d561c92c51cf7b20460b248084e318bce38c2c50c3eb07460dda29cc4cd0a711f6e1bc87db0cf1111631e84110889627e1e19890b13b18fc716589b8c7a38b2c4cc10f024d1e6632f82a28f2302843c880dd0eb21e82002c7990f4608240028258b12f0544b73989589ee06dac49c1c12b9962462bf85da872b11842648530810b13441ca8027010a0f2ac47c34313ed622e07a9881831e06ba990c55505651fc630085070db64e5c99087f0ad3f0724b4f43f58a0a49b4b75811d06ea0fd40ca568d88a25a32252c09109a2143c1be928f08ae62042525739850239aa427c26f24bd19ee087865f024e213c33d5699ad320b1415f9134ad333efc15c8fb48443088411990aaa90b42447e282bf22754ef677483a522f531ae16c91ac9263190c32491a691e3044c0c945b583065214296401f838a0244892988b03ba076447895e7277a02e406b89310b6a05d4b9c96990272047400f8c6b119d007e008801f00325c6a498c1c5311657344af48f18122622cc4681c52b9a23c4498588d83ae0764126493183ae07642ac85511252175c41048f181225ce4c4581c50122075c0ec85590aa213442da8175049a12b408e85d707a2208421788f11262274445f588b89a2622ca26962312a1622e0e28091224a622ca1b814726d9520e28285071bcd) (ReplayFast.packedGroup 6 0x94010801b2d025c623cdc1570f3666d445e479b8a4666ec3cd815133451e6e00980250042006c420836f0a0e66c44d589b9023a0ce43cd92c6b35f1a7435789b906721c4248ac157335e670445e9973122a66d6cda880d0fca66b448759b586de4aac96199b4b3830dbc19b99b9337666f49e099bfad02282acdec36f2d0223aacddc157335966e60ab99ad336f062c19b932d25ee1dfc96192ab06de2374cdad33f28ca04743cdc6690f3566ce0378edc824b0c3409259b180260094010801b1356647c42059af8d561314290913306de5a040ab83530026009494b8137065e11ec276902503561c82cd6c36f002600949f596eb33571a4409b59a98306669e97e93beb3231abccc859a58c7e4d1acd1c4c50d5e44cacd0c4c5331d667e262869108fd66763489958b3370474cccc4c708f5665e28496deb32b1b9c65f577d864a5df2cacc4c732b1664e0c285012b2a06627c9cf871f260aec15f9084b32314742659132b0fb092cc3e598f8d5e5b7629181512265503e27884b0a41b12d4a074f298bc615d4304920d2d35187630e827304da431230ecf3504ce3ca230dc4ef2db9150630d85410c39663612391c2b3171404b54598983c2416acc3c4bf06161eb2cc2c3090616299acc1d62b30e566062888478b2ff143429851c380960b6c0fc50758a0241d424c91c2b2fb45ec1f88f50aa271f940919512a37f1984c2a92092ef200948df597b84f60b44b91597981e60da2b84c5e72e113c967988f1304ce3c92cbbc69d25294dce0999372a5ab1b94a4a92d52c7165d60918ce4b2e70dbcb405971b03a121ca3e596db2da0cfcc1b8cf0b2df06fc812596db2da0cfc53b997119ae65bcab38b18b2df0cfccb8996f19ea65b499e8cf6b2e30cfc0df997126aa33dacb8c33f32de33d4cb68a7709720d0c67c86e50a2a0cd427f8b1926a214ac0c2848d101620343ff92ab25864cfc0cd94650df2047433483e9260e33bacb7d96d067e29dc1a18cf90dca0cd4a4a887d260a1f9458c596d837e051496f833f12a225349084fbbad0a3eeacb5c231215555f6126957d04a947160a291c4b2d3039c41e59678b9e1972685c6e71a15659626593eeac3b0e3421c86132c3a527ac92c21f22091a163429924b2c71b94bf350318b4e40c2cb0c6a1060a4d22ca9c6af32a553e635794f8b2bf13d4200595d801a0802cadd1d703296566099847eb2af04ccc8659558a5612249605953899653e2ca8c69124d965260c192a4b28f10d430086db268e184cc668866b28b19a49a655bbab765c2a45ac339116952360e0948cb27f0d14bbb58b182b6066229cc4510a715e6eb1595b4af175c3c00688f0aecb1494652573983b2075c127572da4865e2ab16c0111a765e22ab1c5cd2ac54a6e0c1950f25360692afdc6af0961558e34486ceaab70beca72c2491c11473e28991ce9fcb052493882fa98d719846354fcf9fca08e47e754c782925e6aa53c6ad0b6e1b529c8c2dd2cb54cf628896810d124ccc367929306de15fc69d86ad2a2949962aa86b923fb0acc17c51c9837e0d9a821c06f1db53fe619e97409feb1444262868926793fce0e283689fe300bc8214fef838a53922fbc61f0bed3fb634b972c9fd70d04bbb8623294d170e2e1865c9fd3006c012815522653f8626286d48b8f1aac26785c70da93f46856823521493dde0e283669ecb1aacc52955b0e413c0e35598b1211d3ac68e494c8998b141cba04cbf804200940c995629977596c3814a5f83064e423efd65b2c5a07e23edc1bf299d14e60e3853888b3116494c47ad830604ec9c8479783064be23b1c46525311d6e28897648e8f117c94c473f8e7e10dc662473f997e10cc65d472b80ae47f406d87590f2d1ca61fe94668b67012493245778afe531a03bc15b005601da039c053005e15cc1d1807331410f4e263847886f3014c03a4039807209ac80440399fda0f4c7f885730aee0e74ca98fd104ca0de42d98ff91fde00e40fc81fb009601042c08f771d6257ec7fa82c9048619ee0ad8a588b670994ca88585007207f4023994686f33fbcca98fd107a63fc42b98577073a00e410d8265327e3fa4781804732823fe4aa985811fea192436085b310521f5c33d80931d6100e61bc82db00723dda1e9c577073a654c7e882650b0e013c907820104360adc7f687291d6239bc1228ff51fd23f842b486490b1616c47f7882732820b4491887ad1ff23fac32f83d28e533fb4ca98fd1009e09943948ff932823fba394d9531fa209942c3920f043615dc1ce87291fc2091c7f48ff50c921b047f785b3249a20b47bb874502b601e2394d9531fa2013c132858704020adc907821b0aee0e7402a87291eee00ac0ad80770e7e150c7f582d11fdd150e08785428e53654c7e882650b0e49347f7437985b63ddc1bc82dd1ff20b447f5872b1fd915de3ed8eb132a63f44132993f1fd23c0c0238fef0aee5ce490781f91fea3fc416d83a504823ddc7f6817502b6297a2bbc26532a63f44c9f8f03008e3fa47f799411ff215c43ed8eb1043615dc92685810b0e3fd47f883a50c9219ec3ee882d329216ca33dc02f074a0de22bbc21b04ca654c7e8993f1e06011c7f799411ff215c43ed8eb11eee00ac2bb8ff124360ffc39482b705a23fac7f6810f0cbe056c093875b0ec6150c36b8fe10cf2091cca245778436))))) (q (q (q (ReplayFast.packedGroup 6 0x49e31c896b11f612d4bb8880d255613f40c2819b25fe00c4c2588170fa2202c8fd8337308e4bdcc0292c106b20c3c09f82990e6e049a729d77110164b4c37283390e221234c534a1f92ba287c4b04e0faa06182a700d0dd222a09ac8c24a1f886e287c4ad855d0ac2155c2a796c911e5287eb3c880d2556232c1b795970172229c4ad4a1588ba034c2024a138a1e5b7a4f4c371098e5aba4e9c1c12b89271e9f595b72dd526f629281cc923b0d14c4b491b8dee4b0ca0a48c18a42143437393af197d227e1a2928702a2625222fc6370ca9105620a8a1312ba227c48d845f1176283c47781851182513cb54880d132e4aac0cc836f023a667a460c4370876279c4608a1488bf117c20a8013004a247494b813693070d0c8e4491d8d5614841b784c508f613b439095d106823fa2267cf931f0e0af4160978e88bf227c22f89d3082a117c4518a13138e257446a891b123a26f426788c10fca203495592c31306273cb1494e893070dbc99f92f128c924761b78437289e5aa4b4084c5101a260c4e792ab0d2224724e0c80b2ee1227e44f88fb3342254248ec38f08fd227e44f8a1312c20cf40c584b9265a50448fd8785101621fc4ae879b13d214ba44fc415112d187630e905f20a209a478b44159426117c4ae889f082a246c4e0892d1eee258c19a81c500260094010855700363ae44d189a1108212d421b891d02720514b8d89b9a9da54ea48eceb9134212d42ab801b042e247426980130a9e5bdc4dc86e5143e07fc72091330d3a561250fc36f3339276e2ec86d2925b134cb11892d19e5270650989609347134c35792b1298e3f949a0492d89a653ec2578fee9237270446e85073361105648d89c10829246e4968a131236283a20ac41510164eec4ae492d882a202c509855d0aae18e44ae845f113e0714269870d0c2618b449689c10a4e59c41eb89a30292663c9b6890b27da235a4d1c9a12dc2268a496c9ab0c72071426985570a9e0524b58962326da24b42ec89db0b563a6220aca1309a6257496984151236283c3cd89ab067a663c487491b9426134c1b899b4882b257448d8415138313fccdc491ba5a6134c3cd833d12a2663c47d4415942618e44ae845f113e1054b70891b0c72134c2ab89b92c4664c248dc1c509a60dc401085570a9e006cb5096e3263a5abcb6c85d90dce023ca75836905be03acabe83330502040220aca130aae18e44ae845f113e0714269836f06e2008400d997312124c74b7b96af252e2704b6c84ed0db25accb4e836706d21c7419980eb043204041409851082a246c4e4c2211392421a20ac5171c1e3abc20a8ef4939308f411590aa9383062c0c288bc921310ec4fa8a1f335e23bc0c297312e16120cb19489f86de227c4e389c913825b844de84b5086e235448484ff0a5220344cf92ab071e4ac2484c1b91212267c0a4805b31dd27264e384ff07ae23540c289c91c0206e4bb88909101647eca9a848f133e54ec72996b093931b844e38483096a5cc44de88671d725c2c4e44e0189a63804484998f133d38061eb84ff2ee2202ca9a8e012d62267a509d9ad038e4b3244fd681139d17a6b7f99ac88bf0dbc2f4845f33865a04459484b8d565fea22fc84b2e32284c2f4895d3386227c265845f1152223e285845b0a61117e1eb850308be22bcb85860110ce3a84a9a445f866e062ccc881390026006c22f995308ca22944478097086264b4952823d1de16716b82866928c9670ec73884ab36f1b842839597267e1be4018809d0186487470359b5ad5e26aa425c5e9109622b4cda89aaae33212c2f49719336e148cb5889aab383123c40059b7837a587acd7c6e50dc2287ab8cd9ad115947160dc91c49427212c2f48013004a008400d890f11161474b58971a90972574cd799c110960dbc5099718a5c30ce43cd4a1392ba66bcce0884b09a60d4c1b88a1330321aacb7b96af02724b048fd880b33725ff4cdb4a13866e2574cd799c110964fa421d89e993d2284a425c6e109fe212cce1833703164b84cda89b8b387004c012802100365c6ccdace1f2d61212eb7b81390d5613fc35e884b336a203496192ed0cd24f2acdac4ff2cfa14b4cda890a909713fc370833703164a94960992d0efe47ec3df92c310164c3418e831f0df24bb4296865f057a179c1358571086619e4425860ab38317a444b59af8bd266bcc9b8896b37710ccb98880b2a7966be2f4895d3376225c370852309a6051489999c1335e202ace0c4d30a46051489986e133821dc4cd7d2d3335d670629196b109a666fc27f967d0a460514899869d06de4bfc296811d085e670419c9875257d6706b5f89e6b37f004c012802100362102cddc5230bd265cc45996b1136966e628099bcb36f2574b3e89e30a5a66d621796beb26f0514b7b49e992ba10dc21789e92afe278a509c36f2d02284a22fc45f2afd245628684cb26dd17a648a85e912b92306231957e8f371b9430987128bd3055c2f483370f364f04cdc99ad33611e6e2f492f70f0a21fc19b8013004a008400d88ef0dca1c4c420861311c666f495199b7061a654c46045e991961e6c0c298190dca66eccd884b9326e1f942808303101a4aac97f819b023e17a2c0cc36f2d02287a2f4c8170fa2202c96987bd030a0ce418e831f0e261c441ac809d0bd21a941349818b3630dbccdf57198026) (q (ReplayFast.packedGroup 6 0x3aa48cc919024e07a4456852508ce144c49288bd8a4222f2492c8ad12ba140425b890b087614a440592d3121e25da48cc12712ba22b4485843b038a40b2487c6e5295d242e0f489628ffb1f943fe880c91d34facb7588e3823a2306334885e8ffb141c1b78373255652f40cd474786de0dcc47441e983d225843a3812712ba232c3fe88c111bb148446e48c1ad92225c28084b7118227d421997712d52202c4cb91fb064e238ccb7891891c75584aae48c1ad92256c3728185096e629c71f81bf11811ff63fe88b30a02061425b836f283260e4334880d2556238c0cc88a9023a585a3fec7fd0fc923be08e928e91d3143cb7647fd901a14043fe88e902b11ff6955818506de0dcc22e819b0172143c20141598a02203495593872586202c25b851706de157401089f313121b84a0c9597267e19a437c80b9023a11fc26189d5071a1da4492977d04be24fc13b986504e2396c35f81590ff923a6280880d255606140cd8501101a4aac9c3836f096e238c4c9880b030a02f4655832511d25cc4cd79759136923a6280880d25564e1c1b784b711c6264c05e8cab064a3a22471d2c3255614040c286e12b2e629c37c83f11d25237628888bdb11e66523a3c8cb115a049c4ae8747117a23064bb93ed11f522f6093895111770cfc8e4474791621d1c1a18f7691630714c3447479d72004c012802100365c6c4d0843713a204742638746915b07a44b0464f90b625da20cc3432cc107a6c6d812783d2049c4aa841511621064261864f337e06144198501101a4aac443c199023a1d1e1b7847b08fe144433494191369193e20c87471355106675c8419098614941ce88ad110e0c4445d86b72dba073432788bc917712dc1b7837111de0ce45b0846327f922b61b7818510661404405880d101e50c48fd92ab1036066408e88ad06224a8c47d96dd0d3a61d436348ad9176148435b91332dba04e4960888a883323043a384190d6e22b426183112dba4a8c48744198832283cc5588ac8833118c1b7837109924fe41e5841900da62ac8e398931231230646e888709920c4495188bd0382602a458c1e9024e25544ae8013004a0dc4010801b11622304471843b108223a444384d12d5e60cc47748e9802600944ae8955024e07a445888c10042006c471843b108212dc1b8852f3066202c47791fb0a421adc97b88bd02a2214246bc139258123062808185106620349558199023a0dbc261847b08fe1444334941912dd22c620a81272dd2258227dc1b9028a4db20f4c12712aa10544ae836f03d228149f596eb023a19a427d8a1711d2217e283933f0e231dec43892ec89f73abc28493ce83d3130c0f484fb142e284c4f784332a7a20349618eb92e16284227dc36f11d21404288847b023a4bfc3b892ab25a620344d989e9143614ac3728339090e1c420f4c8b109860dbc009802503d2047427d85111d4211e227dc4b9142e13fcc0e93ff11d107a6261836f08f611fc47484fb0a2219a43f2975d142d049e20a895d06de049c0f488c10a22263c42f8a0513be10ec25a88d711624f6440692ab11d21404b5492ff13da264246bc4b506de131c474847b0a0204749ff93d890bf257420a8955024e07a4460898f0a220dbc46b84c7273a11e4334890b096e10ec42f897f0b4e26844f4983313cd25fe36286c3060a1a844cb89e912fd217e00980250042006c42a885f25a64c14b81883311de27a4420490b91ae105409381e92f3a58644c689e91355235e4aa812703d223044b0895d082a263c25b843b0a5e257420a898f08762034955889b023a235c452888691af14441888c5511ae229628092fe9137203c288836f090219a434b889b06225164407932510361444c87890b11ad226e288836f09021a5c452889b060a54c2485c1231215263e288836f13ba284450084bb086e275c457852f101a4aac47185012d524bfc4c789ed823a51da4ebc36f098e238c23d818510661404956498d8aba155c500895d141e18b430991a2918307a4093895512c610544ae88c1140a277c50b843b2cf213fc40692c32e1636944f789450a1e2616069935891831054bce836f118226342878a13130a275cb0c88ad062245a24ebc50710665064406866925564fdc2404985930a22ca4c6c185082a5e744ae846713da3a5c8cd96190b4e278c4ea86e13375230620a979d1182143c46e966513ae119c8cd48c191821054b6f888691831054bce88c0930b0c445058c5513c5242e188898d18aa2612460c31112ba237446b9665086e466c62a850f08cd07a620a81272f3a25544ae836f002600944858e53118225ac75793eb2dd604dc17082df056e07a4b3288870622453a0f4c1e91d0b0c448aa41e9830a0dbcb5a88b3211a453c8bc8e850a0e00ec2bd830f1d3207a41bd4ef58b4e45a2757c36f002600949f596eb1d431a5c09b4e998dc2145c1eb95ba9ca7284472988c19182665a729c8af06220dbc009802527d65bac09b82df22a9242e0938963082a25ac2ae81270aae18b420a979d12aa257450f8e530c26242cc5596b52345242e0e3993d2062242a729c9192f4a64f445d4a1f8382587a39bc96b001223ea20cc8b11166141c1b788bb11660ce435097d3257d049e3b1895712aa10544ae8961096a287c46581851ca625dc25a977110161fbc20c80d72972183c093891d12a1) (ReplayFast.packedGroup 6 0x3c94212905b04d24132212c27304da430215ac021024e114c15a43ad89fe16d215ac0211d2e25dc093837106e6109430782b512c20eb42ab896f09fe15744b585b5896e56bca50455d80423a5c4bb855712de1b6c15a8961075a049c1b98371084e039c47d84250c1e035cabf89572cf2202c969870f093216d4465455786de155cb40896a8aaf0ad44b080212b02256c27e812706e60dc421380e711f63a5c32743ad824e0dcc1b8842701ce23ec01080d7056a258431c855d0ac2155c2a783ad11e656044ad843d12ae22ccabf813b12d6622446543ad824e0dcc1b8842701ce23ec0108e9712ee109430780d7056a258436d83ad12d655fc4ab84b5119657e4a43880b0932586a1d6c2b512c2008474b8977024e0dcc1b884250c1e12dca50887d260a57e4465402180420ad609381a988a24a62010c963024e0dcc2ae83710aae25840108955056a18bc2168977084a035c073844f11f6255c0d48c48856b258409383ad01ae039c47d8897024e0eb407388fb01ae25840108955056a258c1b983711196060ccb9896b0e6e20ccc4480f71016203c4088499084a24948fd881b1086183c4ab81a70886169c9a583550ca10eb61d68963004225544b082b5113623ec09383732926255cc22866c91372584093837329260dc4213844b12b613f421788cb12a225844ab866d101a4aac1b792ff023a5a0444d896a92a306e40a281b5068a254215ac96f12c62584093837306e20ad447d80e7262a109c4ab842f089659e44c7895a856b00844aa896312c2049c1b98371056a255c2218c7512b6112c21388cb01ae0cdc4c64c7592c625844b782b512ae110cb3c898f901a2376961970a856b049c1b988dc804325840938373004223ec15a88dd889e524cb5f80d7112f225c25c813b290e232a15ac02111f6155c2ae8961024e0dcc1b882b50c5e25dc212844b18ea256a15ac96112ae258c221802111f6049c1b98371056a112c21388cb01ae16d409d83ad912e27a44a842b592ae23744b1896112b65c8440692c312de18047f44021824e0dcc2ae8561004a0dc401080e7037e59cccb68427085a0ad4c47826312de263c093837306e20eb422589630c02256a7f4c96109fe570275fc33b1d7d1246c748cea882712442094fe5837e58c22dac5010b693f8619b93e893cf00ec4f34fd18a0e4d1a4dec1a1137917de37785f69f2700ecc9a4f87829264ba780c1c532513b7635b98d49dab15ccc504ecd8d565db2427c575109d283e13997e08af715ec5074e3184d638c2763ceb932f53b1602097ba9d730b44b294eaf8a02520a191c6f1064510b621681269d43039ca834e9f8a1e4c7a74bd6b9024d3a4eb5e81269cb70dbc803420fac8a083a24dc5190935394eb8e98509b8f14446e34d4b8a2e5ee24dfc4bb137d2dd625f94cc876f04cc1db4b618a4a2dd250dc0d3051519b625a93d8890b12143364a178a125f7a508c2db009604da507c03b06f525264a4834119ad2526355976d2dc625244a38f648433569410c80672485282e3568597211d281635685bd1fc1280680e9009047a280472f8eb69403402480e82251fcd26e628089b893eb0514b3791de93e70c9c67449ef84f209b486349eda72264e24f3c57b2bd2079a4f1c34932da0d424efc5752355277616a81192411275e94291dc93ab09d413b8f009383143c6a549b5a10226ce13b8f12845f08bc4d991cb047e08f476349b3845e3b148528241215908be4d9822f044e08a476e422f93663b34117910493670894116822b1da908e611c89b320fe08941169064847326d47e88231047242a24dad041207e08fc82249b3843a088cc9249ab83f607e42a5959a932f5c1c4cb49a18aea5a6a321d005134218fc321902e9343400c31d9000932f06cc0c8825a93270544bcb4991852e489c102498fa04e403418c8ff6931b140474f4985811e53724bfc1c7303d2576013814724210a361469398927f05242638fee919b0dbc334867332b22332499d77123ae612a3f9c7f310f2587248cd7a3026e1202487c36f0026009409b97a308fd242e09197529213060c0d348ef8a06651a45ec50b03820f02459c89712c63ae44ab48ad886613f424384950a525364a2948a98122476a443c4b529721fbc4e047fd8b564f423dcc36f00260094262850f08f266ac20ac50f2d6507a636d8dba82b351444064127882a25ac465895d024e22b425b81850a02242c21d85291016203496992ab121e221c0ac8897270e14041b78199023a144445e84810d2e265a0acc95d115a049c0f4890b110e140425b843b0a52203496184150ffa1ee4b85815911511ee63fe8501096e10ec294880f10362034955818506de22cc4f99387132606640cd984b023a02e465587b92efa130c49997c708fd224e18990748ffb140425b843b0a52203495581850ffa22cc44981988f7312dc21d8529101e1f8cbce89e30b4e1da490687b91265224e2878501096e10ec294880f0fc623bc4f185a7241a056c62a47fd8a1e140425b8529101a4b0c0c28da50ffa2614449488792ba22b44858501096e10ec294880b25a6243c20a8919110e284c4844887915a14044ae84b7121610ec294880d255627a42638501030a221a492c4d106de0dc41e483cb012a5e7a48cc127082a008400d81c512321344b708091003e513486c992929ae))) (q (ReplayFast.packedGroup 6 0x77415791cd004a045c8ba8345039a3ccc7c584cb2b5a1592141c6e706a60cbc1288e97071e12cc355868f05063e2c1a294228507409c34786e706a60cbc1288e97071e12cc35586ed0dde14847b28d3b098a4a4c2b286d5140a56b42cb96ab029a04dc006804504c60a0c78a98d11855409e3738353065e094474b838f0966009400981371ec91a3e3738353065e094474b838f09661a3c7b2500d8afa1b527c5c6ab039a3ccc2be97049ecb44ec8aa8f4b85763f12347c6ab0dda1bbc27685211a7613147ac92930d1a159436a95ad1eca06ac93144b38d561bb429084d309661c7480282af1e96059c9e5908f2dee56b42be931b03ae1a3a7a5c6ed0e3a401415786ab0dde1b9c27696a1211e15f4c01836f290a075c7c544b389663f047a591730592452a7a5c6ed0dde1484269914b058a0aec844913703ae161415791bf2d6205242cf85648967134c37686ef0a425e340b68167226e452cb7b82bd057245cc84481d72d56161491585650b3e094a1c7c4b304a23d2c1c7900d06ae1f249558b27316a2a12806c38f1e960c0c542438f9e96094425986e706a60cbc59391550db2141c80686f710de1de437686e709da0e3c7ad500d85920af4803d33f2b0662f27a5c6e706a60cbc7a550058a42557cb588c749e3319cc9bc886f10da49f440d94b29db719cc42f4907866e2902128c35304a21b9cc094251920e1adc19a86e706a60cbc37686ef09ee3b6c78c8151036e30cc128983b05f24734012922b01de03cc1449383240e1b3a128c251066a241c35b8f1902a230cc27b81b71db603dc74997270cb9094678c83530dce0cbc19a890704a2054427b81b70dde03dc0739777222a45fc318864d0b22460a128c9071e32054419a84f7036e3b6c10d86b70dce0d4c19786ed0dde13b4bbb8c6d01de03cc07386310a920834a95859105fe09448e6978d001e08045b1826507ca3ba488a90dd1f8a3d44015809d24693c96260879c883b5ddc0a884f7036e1adc377841c9e330d4c80281cd09820d4c80281cd09da0cd448397771db63c6435b86e70a4214c49b784511e4a54ac2cd84b1029a584a792c3352a9a5dda78cc6ef09da654c26597770a622814ae54edba00a241c19a86e706a60cbc37686ef1e323b6c0ee91cd2f1a00740078025022e3c948db826301de620c1448f1516113c9635b833506a61bb437781cd24da4fac8f385830aca166cbbb4edba00a241c19a86e706a60cbc79281cd1db64fac91794849e4b13dc0a88f25036d3c6619b86ed1e32401c806978d1db70d4c80281cd120e1adc19a86e70dda13b469d84c11db666b437d4edb86a60cbc17c814d026e584c01f86691db60c04182830314c940361a986e7065e3f12803c1c1066a13dc4838151036e401425986e706a60cbc37686ef307603bc79291cd2f1a003c7d18289200e559cc424f258d6e3c9278cd00502463c645205007b1060a2478a8a689e330cd427b890702a206dc35b86ed1e325de2802c9070d6e0cd437386ed09da3f0c7ad86ed066a241c35b8fc3029230cc3738353065e1bbc29084d32d625de40bd859f0aca1a34800c6d330fa15727f4c6ed0d6e3f0c0a4852109a65de40bd859f011e384a7e1c1491f6f5e3417c4f5b898e1e72483c33509661b9c1a9832f0dda13dc36c84ed066e241c7ad8fb728822b845f68673256a217c5f4811d099a1e727dbd75120213d6e48384b31f6e3d6c3738353065e12cc37684ed098e1e740b68cf5060a19cc76dcedb22a611dc34d974f0afa453483c914f22a20e9411d96951f253ede48386e709661bb427684c10f3a04747db885f16313ede3398cf4920f1aac3738353065e1bb415786ef09da1314483847906de253436995a91f1748ac917490789660cdc4838669163229dc0c2957728c93d6e58c8a772ace33c27acc02500260dbc09b96b2920f25347ac9937120d3d6634684c50d560cd498d98e9028a503c2cd98a49e5734eca424f0d8a0e1b6427692ab25860664a0586f69df348bc2c298029cdb012cc39471baf1a0bfa259cf0d1df239b43738353065e2f2419b8f2b0dce12ccbbb8cf689671b9c5e4833703060ad44b683530dda1bbc38d83471e9634c463a922b150e1b54181812309664be27a5c30522a93cce36a908f09960732795c71d22e93c363738353065e1b9ca028c3c9df31b9c1a9832f0dde13dc74b8ef902a20d140db983b01de3c32792c2ff1e335a8cbbb4f0d8dce0a246558f4b11960d544594f038f920d6277cc6e719ed3a5e37398149cdb1b9c5944c758dda1bbc290814909a64f942e38f03245656b4c984c49ae5a0bf24c7c33b2da251f24c6c63f1fa125de372833912df0d5c96595210f9d25ae31f85e307e2182a4b1c22918f52586006826292b71d3c3d9495784ca58ea4aac59d042a005431a4925849e08e46154787924a1e1a2b5c5890ad608fc360925292a3091470949258816381a47dc50f080d23ce132826b1e4e493477c48cba2223ccc13890c291676194b5d826921a9226ec329106912f225c139827704d2414a44bc8111e32099c795481184d609d47864737858e4512327c827105248c43a594490002031a317c30d189518363068f59232a0fbc8cc460d8c1a46741f68f5e8c1b0fac1f88f5a8b6b0d1cbec834c8abb3edc7368f8b058e3f0a2abc8390c1914bea10852e884b) (q (ReplayFast.packedGroup 6 0x1c4426585311146353c22d941f1a91228e276936e8a6b0584373832f04a22aa45ab88a31142409429a81cc96af09445548b571a013e2e10682fc96af0d54ab384189553058420c8355030a2aa4429877b10e26712554c161099613b429886e7065e0d5412887631562116ca0f8aaa8e231c4420c835504a23404ab38a7893973c34aef45358dda1bbc27684c50d562d5c2b285210e3214d49e4471184a2336229ac1ab31490b3e006949c82c31b9c197841906aa0614283825109ee13cc36c84ed0a6a1c4416784a302c2272c6a68f8b0a2a20348128e8925564b0c39881cd03361be405c83e91a6e35242038345322d272e0918aaf27122aca0b0c25106aa106429a8711030a141c0b042cf8e221b9c1288355083214d40c285070dda13b43ce811d02c30664955880d1f1605846e295671565058620c83550a0e06140cc8775264a1edc373832f04a213dc3399419155e0584cc3830b02722fe41678d77299e0d14c9f81b703be31b407798f08e231b9c37684ed1eb6131cbc684ed0db21b9c376825106aa10641978535205e5b040a486b7030a141c2908f5b023a0664955880d1f1640fc4e587110cd22aa423c5041857a4072388c35508321b9c283818509da1bb47ad811d0e22066281fc507030a13b437386ed1eb604740cc92ab101a3e2c818c77b10e24dea554caa90b3e56a42c3931aa05f06142838f5b023a0664955880d1f1635dc9c48d7a9f173544c1c8d4c8a6b13b49d98534955305247c545358ec61b9c20c8355030a141c12886ed09da14d46a792991e4a04740cc877b10e25c2c22d8d488a6b1d8c373832f08320d540c2825109da13042988535089a2aa48188d048a6b13b4373825106aa106426085310a6a1d8c19786d908b640ba818c8530eea4c9440d98ec95532acc5548ab10ce6169ca979188a05f141c0e0902f148e2aac5598aad156219cc1eb86011d1254da817c1850a0e214c3b8877b10e240c48178dbd330e2fda818d0b71b6940be28b818507ae3a243ff500589da4eca7c5cf5b2f1a0bea799c4c516af273434686cc88332c647c5834108320d9a4b6cdbb0a51171e376834102924a84bc6817888332c5c2e390051f160d5420c8b57068225b25abcb4b2b7a2d224b6c6b70b8e1b9c20c84ed0dda12ca37dd72704291066276896d0df61064aaf88ce8df713b47c586ed2dc625b426986ef06820d7c467922b15f2660c73c98d08b8f171c51245e98d561bb429082af0e3231d22e3c2510bd23ccc58b86e7065e0d542e38b570972235446986ab02ae1bb437784ed28aa19a426286d308f25854915922f2b4d171e46a88d30d561bb437784ed0782132c2e385310daa2d449158afb01fe0c1c82145e9963240bc7998b23068259142f486faa05f0d5425c8f3328aa409e334900d8d564a4a799d0051e662c8a802d8db1f17094458d4f33962e0d5459386730db24ad23edc4f70fb5274627b84ed036257b42519612939f40349a044198dda6294b718ecd23a50d563738b2909ee3ccc1aa84191f150d56373835504a23ccc68386e709da5a7c69343558dce0d545e449cd8afe15f423c43559e660d5437686e709da27344e898a5139e1adc25949cf93a2629437389cf255620347f4d5f9096e366a4e7d8a50dda1b9c27689ce93a31b9c1a08cf6939f543c08e8f5a939b060c28085151e660d5412886ed0dce13cc36c84ed139a273c6be8fe9066a31d46e78f5b023a543c4e8929b0ee210bc24791fb0ffe242420780d7085236fa7f4c6e704a235f479986ed09da3fa46e7982b1eb53cce8138f332009409e3738f8b31b6349a802c6e7150d1c6627b84ed098a4a4c36a85910d0d0d5638c86e706aa2a1a7b2c2c520dd25b61b796f702ce5aca38cc71d1eee1c62487c1b928811c6612886e706aa2ad438e8d7d1fd21b9c376871d1afa1c6427684b286ab0d543738f331a4d0d5612886e706aa4a64c6d84511b7d0d5627684c102ae25b437386ed1e4a243c2a4961f1eca1c64307835504a21b64290840d1f8611dc8029027039636da813c4c109e613b422a84092c1204dc00b81112a7140160c285051a961dc49c34fc38a9213b4b098479002e04441c09538921f13b437394db121e1c64376869b2636584c2cd8111281d25b60ab8f8b09da3d64373896d2aae33da7c5c2510dce341a7b2cf330dce3d946934161861605827b2c42f25313cce1aa8e978a02412a347c1c52b250d563738ce684a31b9c128835519cd138e2718198883b48ac847435586aa094466b4355883a0d541288ce489673f0c7ad441d8d1e13dc25994cf02a20d140db82510dce0d4c19786ef0db21074c1d80ef222a141c6708833101a4aac96195970df209dc1448c98883b12cc1a2841c896712cc347c251162d12ce1aa825119ca141c25982510db21a3c95587bf258662f437b8e9702ae4bfcacb8761821e00c43b087989d2f3a5c521831125ba60c45eb4e9786a60c8cc1881cc8d1f09443478bb92f4a29d2347c80d10660d4c5dc993d19c112ce12884b2871f07348124355871e1b9c1a9832f222a0d548aa44b3866e2ee21c7c6e706a60cbc8ba8e9704a21adc1a986ed0dde13b438e8345200a0734265853108a2049c7998a75128e0e3c915830d18590e3e53a92a317710a0e2cf821884a31b9c1a9832f04a23a5c1c784b30d561bb437785210506) (ReplayFast.packedGroup 6 0x27da548d1bd1d4927464e88a9121f60ae48344a91858e0af482c49d1a212416c16090f2912b062c19b97f88fb7477499147b78a0e51ea3d8d6eb27be49b23abc1bd2d591d5616b976a8e3318ec716469b8ae600d41bb45458eae1d543d787b10546151412c45e98a26101a20ec4c50961106612396a286ab09ac718959905310b3634c847c84a313cc276967e824304844a38251024234ec20c88950246075c0ee96991f2905863de832082430b342f4812104a20584276841d0fb62a04128841906aa061428386ed0dce13b4792811d03321dec438937b150910762f4825114ed0b362f48121059a094420c8355030a13cc36c85250d361edc2628cf3083a10bc2208443153e608454e469b8bd20484128816106aa13b43ed869a8bd3048420c83552ace09440b084ed0e3217a43edcf592aad17a61aa84190242061428385e92aee4dea2f4c3550832058409087190fb617a4c6d8c1a8fb7661c15a955731b6349238cc12106aa10642838719270e141c3bd887126f633d238cc41902420d54283900d0cd24e1c3bd981a8bd30484128816108320d542768521068657542f487190fb5273e1858d248fb7559c38dc507270e40c4692469bab7a2a122f4c16104a21f6c53b412184a2058420c8355030a0484aea85e9098a33844e58a748bd304840b095d519c204840b0834308320d540c284f70bd2272c25181bf036117a627686e704a21c6c2f4816106860d5437684f709e62a5c0df8fe5096e06c44e88aa909461a6c2c18a912c1210222f4c1612baa0d0c166825108320d542838a951aba1f9440692c325da19a40df89d08243094453a82cd02c210641aa85070bd2072c0908bd71cb61f944e7880c8243061428386d90276338c7ad84b915521f94a43880b101a1ef495592c30332066c6d292ed336e048408f809b0642030c4adc95b0f313d6e0e58ce09cb7061428386d909da2f645ed8bd7097e2aa495a983917a619a4406880f26224aac3f1932517a2066438ec443293231522f4c5e9059a09440b0841906aa061436c83410e3a33cc66d8a751cb640ec31f90389cb7141c1af9155230e191431f917f0df203fc4378ee90ef262c266dd00906be44524e7d2c3204e4bb24bdc3192c7d252637686b72ef20ec42ce8215002e054c8fe4919830a141cc0794648f3b1304b0947198d5662947ac8718859b05844c182cc8df71bb437792eb2c0914d62449900859b0b34128841906aa1b6429a86fb0f3a1edc48c998719e924665f6977317d11ede551938915411e76276943f02c11c6e012801306de246237dc2cd19ad14d6166825108320d5427686ab1e663d642628cd70dda1bec29a8cc5066a6294a8e92ea8df71aac376897b0da914d629a94ee807700ec92d45358dda225495942cd82c20d04b22816107623a4c35b86ed0dce13b497582cd0946273c3ce816107621bb474992eb0d6e0b3425189cf029a189c12886e709da14847e18137139a5d3c01f825502c20ec437686b7059a054c3118341042a5de2166c16106821adc3768fb7059912ce00594b4859b148427686e70dda1adc0b083410762189c749853525d60b3437d871b0966188c128841906aa1edc32e842f1292661ccc58d2492932a14ade8a808f6f13b42909727076a15f4240471b82c20d0435b86ed0dce13b438d46fb8a6a05841a086b70dda1b9c27686fb0e37130c7db879c8df714d40b083b10c4e188c1aa83410d6e1bb437384ed0a4212cc67283b10c1e0d0435b86ed1f6e33842769419307219a440584810fde336c66f8e5b29723372166c2cd177114d60b083b10dda4bac35b84ed1e650b360b0825108320d540c28bc70762189c1a086b70dda1b9c36c84ed0a424e241668a4d26ba12ce2608f252e5a1c6a166c67302460c2c42987750f6e4cbc166425182c214d412886b7068205246198e930df5094612884b30a6a25241aa497b91ee4aca4a4c6d927123a4c67a86ed2dc6253495942518966058420c835512920094af5825092930d5420c8161096625ec37d82519292094237dc1610a6a1b9c29086b7068205241d895eb1fd60d9c7c392a10c46189c00b81150df608541b197f506665cb40f7817304a909460c282511a8125ee01195eb12f5171e06984068967058429a84ed0dda1b9c2e38f5b0d6e0d042594f5b9eb6058277cd74328c9171e276969f0dda5b8c74992b32abe269a29ac161038a3be429a84d30b8e3d6e276969f19e114d61aa841902c214d477c81c509da5a7c37686e7098e171c7ad811d1db6364277cc3550832058477c85349e1b421c15d90769df307140c285070dda3be478696a109a619a42e3901d28ca0abc437900f0ef20aec0cc4f0d830a1b649c498691362131c20e84430882362e6c084a51b153be60e28cf3098e171a554c4412c665c2a29ac161038a14d42f4c36702c114d61aa841902c2071438e853509da5a7c28386d919c2402481d86450c7e36ec2964535868233ca128c4c704a260e220ec5070a5a0946786880c82c32aa40b0853509a61aac373832f06aa094437686ef09da567c2f48d77133e3ccc2b28ef9281e107462793a514162d5cc684ef98d5616541c986cd1ae219a463ac4b528a92d5eb558ef89553401429a45e98a425ac42f448a3aa4e1c46b8599b68bd317a463a871d254114d6128853502c21b9c197835509da)))) (q (q (ReplayFast.packedGroup 6 0x3e476c426186be0ca41938fad04c24e8430e8a3f038a03e498c87c104ea08c4775867b1f8d1f067688fa5046e19ea30ed09304f2445a130c35f06521bac13082730f823d5405491e284c3445c13c826f147e0984862431989520d7c19391bf0c3a0a8418c897b037e312c1188237222e3b4413c80f9147d312e5c881cb188e140442d8689189528fe7aa8f3492f70c9c19e8737038a06fc5218bcd0626500c5ed4737837e2e4230ec327065246fc37e86ff09521b941af861d1f661cdc19e897b13df08c4616497ba37e28fc4f7897b04de3e9c13681c5037e03e4521815b1dad28fe9058e73216d25ee79081bf01f22e4411b8eca8e6f1cdc85b920b0f82445c13790c48f8309d486f47379d1a09d4734461d823a49c43e0831889531b94254811d0c3a1cdc938831912f646fc15c87c19f56095c0c283210f821de40ca827304f243e24bdc4a90e6e49c437e86ff0c3a0d7c1948a3f2c8e394483b80a712f645cc7524a3f9c963eb239bc73720d6144439b84a90c3a46fc19387010dd21bacbc68a3f057a41cc7d5827704c23c4251fd09d04c2592a39bc4a90e6e1872511c0a925011cdea6583270dd21cdcbc6827513a126ce82d9081210626ca39bc3270dd25e3439b461d89520ca41938c2b0c3a288c8b7908722160b0411991351dc2045451e4a23953e288c8359077047a04547608a3d82da00fc09b4a23858e08c4895461d865230ac254835f064e1bfc37e9271295618748ad8231212918769388c2b067a18748438e81226a08cc4bd8ee1241605b401f970f09f112a61af83292392288c2548c2b202e1874843910b1ce2087411990b11c123b8230ecc2b23b60c240dd8bb528062eaa254ca2323921bf437f835f06521874254915a8c3b288c8e486fd0dfe0ca451e861d084a482c85b916a8c3b472419e861c947b47245118a3d067a187473e4a3d9dee591c16291331e6118760e281bf147a0c241838a5128062912254cf650c3a12a48e64a23a3921b941af83290172472c51f8f8d038a072c0df80f923b647f451e818b063a1f043bc92af2992288c5318501033547f60f0905f047a3af28edcc2b0d125eba7f1c25704ce431a51fc33d065247248e581c5037e28f41838a3f03c20ca48e486ff0dfa472c7f18f95213e394415d826b1f66415c8e6c9dd1d4928f651e830b0d122e828e5d087237e30ac885823301f23b828dfd1332215420e82d9083210209ac8df4161830a0b1c1648f851f22065413581610ee14726b9491bda37a471e16382c91f2946feb2b904ca37b3efc1659086a32b510c12f515386320c9c9819333064e0c64156800f003a0abc332832921b24804c2a90ad06be2cb45868b4b22a6464e9d080d4a2a71874212833d06162b840dd8a2886330c6458c50e39c9656dc871509384e609dc849513f8b024932898d19322b60af489f50f7a2624402871cfa5057643da725cf6521c6417c725909304ee454c7aa920b015245cc27c50e3857243dc13a913c86330d7c18c86fd0dfe42b419490e2a2e706fc4784f89860e3e228b5d4ab226745b413a9086a1c744cc8718b08a1bf099c86f515384d657c28a7c5852aa5438e8718e8f228b482c8a1d27504b544ce0df8e0a9f5b44048ab827520f53d967c68f651f593e3615c82bb1f194446adb8f9886330d7c8888319164d44c688c82bd21ed0c661938b1706520c645844fcda9563ed686b826b22d90c661af8329064e0c647da913522de0b0c1608fbf2262421a7dac32906be0bd47e6914322920b1c1648fb5331a41da7e6c329064e0ae415e82bb1f9a4284898d1af04b90c668989133295609ac8a382bd0632463a89bc247257544ce86882bd21e144c6b27910521ad44469d298caa20b09acb2a831922ad43ee02081f8a1b30abc156855b2bc91cde39b9131058245aa86ac1df21aa0b1415c8f8324e23eaa863d0c1058a3e5c1378fa6a1835b0c86050c3a0b63e147228faf216f277427c4f839f363e5c13a8f82a15b2a5459550178dca0cf47e497e70576456a7f1cfa929560b14164906b240e44aa7aacf5504ea3c5a321d64704ea09cc7af462d8c5a190a7ecc2cf2e1e56fa7c3c3411f0d3f3e7ec8fcf1fc53f668569017043e3f62856c223045a3f52844c11d23c1408e0998174a017167c7094c71991e169c6384f7b9ef6402c99592712151402e8448f7ba022402c15c82bd0576408c7eb96ab1ef542a68088fd7058a3dea844d089314648240078754a113012cbc6854d03fd3f068a5908921520b1c162917324e23f02854d14b21120ae489b4949929251a2852c1850f85264eaf68151036a264c9329238a0ff04847be50758d6e41a2837c6ab20d304843905053838a021c0ba50518a1e131423c498f88ae10123cac5710f29179619d947d0d4a1a9c24686db0a32141c0c192bd10e6263cc7b877f25861cc47e885e50ae209dc1f48794931f060c4c7504b89fe5c2c220950c9097048442550458a1e54a2821c38908fd40fe0e2808f30e209342c08252a063196432e8623313d40be67b939f19f1198e15798550cc64f2a813c6e310d94036261808b08c64fc2802d96d06cd3f0ecb691c89f6f070495c46df8dbe53c437c4f5b8d5e4f2a7acc4c526a53cde28392fd2b7109b644b9067218e09b479b4e5b86b21f1c3e78e2da5a64c14cb84a9f85720af48504a9586be) (q (ReplayFast.packedGroup 6 0x1dd2746d46102462a9c28884c72f3639f273ac3270652009473a9461240e39fc73ec511090139d6012835f06520c9c73a937f1cfa1bfcbcd4e7d86520c9c012946108fd39d6193832906be0094a3081d72b6e012c926854f1cea05bccc04e75859e144423c926f09420be2730c02506524934adb8327038a03f498c825127412a2e13b90be91671e1c4598a8a9c9f0b247a449b3936609a41388fa693673bec1358efc916722cc012835f06520c9c7388e8d1cea26cc7278e6122b639f415d914f1e793a361af92071cfe39f6738915b1cfa43841648f989cfb39f47304e7fa49a1534bc64e7da2b60b2488c826b231d39d68ad90cd057a0aec88890e09ce3097412d8e698a966572459c1bf064e0ca4012835f06320cf462581cb1166306c5288e9715dd22ce19e8a4103960cf45e18e0b0a0256549c3489b9166226a625d46118952a2e54581c51cc706fc19e91530f0e29140e58e9717d1393eadb90f704d6393a730cfa504d63f1a725d461138d312e28884c72f3611e2545ca8b037e454c1948327004a51840e28a4503962a84280885b2d022a8a545d153030a1b94625878706be048c545819498970d7c3c38329064e00949008c4b04ee392c727d13d22ae0af48c74e4b804a0d7c194915b2b6e3f1c15d913c98970d7c194910121ee1bfc37e90e2936709a413891168f0f0ca4193802528c22a543c389b32d023502545c7710f7a58f418f49b39a8a26cc19e81bf179926ce0e281cb037e2a2c69e91f517991e1e1938a95004a0ca41af831919ca2c5c674878719c2140442d81bf17711e1eb2e81c314ea4e3c5dc4665a3ea289a18cc665226e0bd490383188ccb1abc36786d5240e128cc6543198d5e4e9417e402586520c9c0128c9906320ca4332867b1d2243b413a90568cf7099c135909e8ccb190c18cd127063219ec835426d84da199413c98d88ccb3c3c1378f2086330c6483590cb04de449a18cc3291d210986b628664804b098410d8329064e0c644d98c4b004a393c72590d7210e45bc938920922da3efc08b878702463d2407c8e609c97009418c8e63058a0ca4652850119364bfca018e4a9cc7393c194802518960c6454a835f214249c47ca8123195a29a480b81bb174d3986c958a689c9f0ca40128c4b06320c9c33491bd023a5e3498186b3194a140497f92931c974aac654880d2c7101ce78d826920a900961938c4b03ba26cc130832900e6225c0b086651c2e16cc164909d0dfe1bf4330920913ba615400e800f004a035407c824d04aa08342be856507ba13e4721ce4f04d6390a70bd27109511996826826b210116ce7c1826b1f2112a6bc6831b8cca532a0b0c2672d8a09d416390d521d501ce62589b300e65b1486382c724e24272039cc4b054226cc18c835f064e417c82d9067209209c418d84a9038a16cc03986fd0dd24274bc681608b67312c15089b306320ca419385130dfe4c640b0909c80e739148338c4b06320ca4380927113ba3e142d9812301f203bc07e90611d763da403990629897312c4d9835f2c823eaa625c9b304c2086c1af832906a61bc4a55964120ee434462585e70aea48fc32591410f0e03f47a04787813a1e1cb4b49b386520c9c12d825d003a156c1598c95038a0b3a39bc7371366385a723c2752d0a3ec47dd4c95ad323c347ca4c4ba2da0ae48a34a6b84ea3cfc15c8f46936726cc13a8e75057239fa4d9ce630572398239bce7d0e6e393c13b8e448e6f0ae413c8e748633071418c8327267a2c9a18cca2506520c2c8df8b0884c32a54194832704c242b40c283190e6e32cc62681bf051e2f7c6b481c503962a646b18501267a35b418989b3033609dc1399080936712e409d8775264a058c11989b28e6f09848568a950e6e07145338123039606fc646991317491cde0e28736947f134c334934091ff56b42ed473791fe0c6413090ad152a0ca451f9765037e1cda51fd0ad152a07841478a6b15a24ccc51f89b294d7048c7c449b3a10226cc13b860f1e2627be07e865891ff0c6413090ad152a0d7c194832713de007408a811311fe29ac0e28511039606fc39b81e1220a391ca0e904c94d7071499e8a3e91ff27bc1308a95064e04ac47f89ef04c242b454a812b14ce072c0df8c8d2bc62e924f7c31904c242b454a8329064e28f40e281cb037e04dc99e80450e6e27bc5338c8d174a4bec64a49ef864e4cf454a89ef147e078413b9080947f0c1c1848ad493df27bc78982331d5527be118823d1d5125ee2cf95ad04710c6613090ad152a0ca4193897b06310afe4f78a3f1f420afc8794a3f858a0ae47cf49efa0b63ebc7c2497b838a072c0df897b0e6f1cdc5db497b92f627bc5338c8d0276564447fd98511fd27be0f0905b330a0c1c99e8ad492f729545d28307331123fe99e8c948e6f333c5398c2b0c3b04ec89744a99e1e3cc415c82c7058a3cbc79c92711df50c661308327152a33a2130c26120d612a41938c2d064e0ca41af84a904c2326418c833d20f608f475e80f906be424c78b4319864e0ca42548c99051e0c9c0df88ff17b223f47fa81c517b6290c18991be84c312a4194832704c25d945858c2b195e4fb45d481bb14d64cf425c87e51962203c35083131036614c885426189520c9c18c8261067a46fc30e873704621f06893867b84f23cea30ec4a9237e0c9c4f78c2d046e) (ReplayFast.packedGroup 6 0x39a430d95ab08be554c465461b9cd20da40df81d72b565d94288870506c60cd44618c7d1d56186c3834eab83ae56ac9339795026a501c2dc81fc9cd3117c7558f152eca004c1b48363037e0cd446185111d7630ac73480f31cbe0d4c66d8639053e1e942058f7121ba38c441790bc9d773aec73a8e5f043e442c10e90b0843f087ccb54ebba10e41ac11e82251d82397c8234eab88be0da4b6580f9315a14447348ea998563a5673a908720d608f47604e759cea3b841188ed89ceb08dcaa14e69ab5616e412681d92c0d39862cb8e5f302e042230dc1d70c3607ea6acd0ff1e8609dc8a8449daf062fa222fc1df13de117c0ef80251392118c37f86fd24160c9c665849c88bf144422f87069997117490586592516316265ec9d502ed127624e825a93df144499c825c93931964a4d9657020d127600680b3059e12742d2445f8be6077e009832906d206fc1b1875b06a1004e22f8025002614440ef839f2ec664ca1cfc5f30e0d077e22f802500260a140ef81cb037e0d8c19a8cbd0e0a1444a1c87030e0e1a5c34986eb13de15941cf8f1513e6330c07f8ccb0caa16e42cb91db185627247704ccb8b2216744924cc38cb2164432e439f81fa0e7c2c8865893df15646ac863713de45c20efc45308be00941b183350a22004c0df81cb0e061c1c34b8693197a077cc568d58997b5b2c78a88c28e0b144437486830e091cfe39f8ccb198610f465e4e4386e222cc0934d5983ba3cac49e4c7da5a2117463e950499774b545e34cb7aed22f0a63ed1d30cb1004e22f80250026262634b87028c3716e4a03401383ae117c0129439002631f430d87030b0a26241cf80ef01fa19642c885113266477427994070c6e0dc4459498988be004c65980250e060a244c4976b001a18942318cb70c6a195265bc0250512098ca0196f2995f32bc87f4cb381fe61f432e498988be00940098289016a1c0c2c2861b18fa075ca1c862508a6049c4c486550b72501cb484caf9f460aec87a49898be2194cbd086368c4b041463686588027117c012801283bf13cc3129406802732ec0eb87032b6a481c2c280130a22077c38384a109465f3ca0348cb91961ace359898904d23d3a4c4d0db0d6709dc1358f2688bf50e49aa8caf06d20ca4359898908be022473782010cba19542a4854b08a618da22fc1090202114caa985490a96160422f46b386d20ca49aa8b0b06d2103c19493550d66511474885f30e6e14448a246b38d660d9c1b4832926aa32bc19f826d2d9632cc69d82cf2632385c47880450a2249bc22e9505021219642e285b929ca1c5c17d84a723b932ce194826d2d96098420785b3196e0b1415d86ff0dfa3eac0ee82eb13ba1984126824f01f617142dc86590aca17bc8ee8e432185242600e800f01a916ce7c18fe30b663e12359c36906521acc4848266995f0d9c657826519665c1c13347179a761c5a66fc2c91fb932de8e3909c82c30afc1308fab02c20aec2d94cb3867e50e41b48327196632dc2298cdf2aa658d41004cdf8b0258ba65bce950402160465986550cba03d4129820b041a03ac734863699674aec0fd86552c5e15242a58636995f5b341b48b91864e2c2a359cc2b1fbe4024118901c8557158c35980270556199a0bbcc2b20123f9c0bb8229257640ca0bbc17720112c2e64c8b0914d23a5c65249f3995e32cc58593ed1751262691d81f9008204024c3d0570cf641aa484ce9104b65c1c0838101002a003423180969167114c21340a588c60292130c2611ce91c5ea039380881f22cc1938bb9004a2e449b5832719c227dc0c28cb713e60c9c280885b081e066ca878987023a4ccc54b440f8a020cf40c286e50a321dc495591fb25a620340d289090912123c24c80d70a521ffc38b842f07aa103c307842919bd261e4f989f70a02216c5c8802506520c9c05c80bd1cc2261c4c48ff51ab1398622e950530ce4aec4ea4b91864e22cc4f989f7196e29d4b2e8b911cc235725c8c327196e29d45c8965d064e33825c8c9f7030a27cc37288b3004a0c9c28093ed20120a3c5c894eb06ce047419a98fe9d4b05c47de4e8d8d1e5c1cb1d8e9104ba1954780855313465bca4fbc327162d0a0e4fb94390dce14840128329011e40fc3b28fb9098e0a0a4f9d64d13e539feb2298d3024e477a73ad0c120b5398ebcb82fd022a5402730d3ed17b136760fc91c320a5333e9bf9312996f0c9c0ab933d196d099e01c8ccf04ce400a667c0391fed099e1338fda996f0c9c672832711662ee4bb08ce92872335a54ac02506520c9c7388e9113ab2a544ea8fdb04e63c2254acfd32a5a3c12459d96d1165225e073976684db225c13649c7816606ba459c02506cd1e1e07681ae86330cfc1b341df8a225184bcd9980804b0ca4193802528c20d7c3c3831903be56dc73f91313302131c9bf8e6283bf0ca4193802528c20d7c0ef88b322a5077e18c832903be5d944e38cb727da06fc5d549c786520c9c012946106be22ce2888e7d08f6481c9bf43198652077cbb28787064e0094a308a9506be42b46678cb90a020c6466a8833101a1444955938725fe666c53941df8f0e0ca4193802528c22a5445990ad1cea077cadb913f009639843678d9d3302131c1678aa72e460c2c44d41df9d1a51840ef85112d02271c73e979b1b3a365433484c70a022a9c97f830b2ede))) (q (ReplayFast.packedGroup 6 0x114c082817700d62c2c14280cf0c6a583a0d9c0f92c0645c4145893c82e3114c32e40a581ce114c1d480a482d3088c03140a581ce05a425688b309e613d40a8817103660f6c27586210a4602920b4c45301ce17dc0b481710c4e01ac0d784f5116612ac0da96db06d20d220bbc0e70bee114c0dc814502e206bc0da966f02d265b427a88b30956189cb6d834882c352144a3406b81ce01ac0b084530bee085c0bb81690753042401e8106855b17dcb018108829f039c08280cf286e053cbdf42839d7608e2130d5f507b61c1210fc75f106501ae0b0821702ee039c2fb8453065a01acb08960d019e18d40828041050d01ae0b0832d0372085c0bb80e708a65a340d5821f00d60a04659810484471214181830114c901ae1a48635065a17dc31c828701f2033ca1b81372f820e6403582eb192a3a546268a5918862bdcb6a8c46843f114c32c421787520cba0bbc161042e05dc0ed81d7050e0cb20bbc1b903ae076407c824d2d1a0cb40698177130227144698e97114105de31c821f02ee220c4558899116e1404180897682ef07641868177131628344f588db2a3e1414091818514060574410806f13b105de1868177132a3a5c476417782ee236427e897682ef3a5c0bb421f923e24d4494888d2daa22fa10bc16101ce085c2568151116613d41a481b2842f039c0d781b509ea0d2445984ab2db505de4c0898b132a14044bb416181ce17dc22981bf0212041c01e816102d105c60738453085220f427a967482d3039c013814f2e1a57d20b0d8d31299029627c83e30c4e278a031c485152e18bc6a8401380263fcc00981c5065205840b885132d921174a828659198644fc1b380a502d2023c81f988d30ce171408480d1019a501c0cf8063067e59ec6bc80ea814b0ca40b88ccb02c2541489f8013038a4d5470b8fab081e117466186590a26029413082bd213a11dc20091cf07ba5a0410b817682e3058419480a500260714378821f02e2099c51189d4843f004c0e2816106524d5489f924d1b3a46bc32e86550a92114c10bc2830c6d05c61a9863902d2086c04782550b8a4f7c0b89097213e41ac2b9829f0f4e207c8dd860920ae178412e417182e20a7c3d4878b03ce3bb44d0919882e3449c76c857513423ca43c79129107258ec8dd90ca82d307146158e9500fa05a40b88223055a442c739821f12f6531c10b42ad84463a54118821d046a3a04858916912f6531c72f42239d2a421c835823f044a426ca72904680e701cc89a9077058e45220b0c01332460ca40e2935502c2195415682232cae26ac72b8cbc88bf3c4482c827720e5088e15681610caa088c0098329038a4d54c9181c51b3a05d472b80fb084b09b449242ad82c2088c0099923065207149aa965d28723a346ce836702ea0cfc07d826d13e624941758c9482c3004c0e293750026088c3298453024e05840ed81c506ce05d4a8093691185058600981c526aa0ca4c9192bb084a058486c9855055a09b2212c1c526aa0ca4c9192bb03bd088e0099923065202940e2865d1986272411181770bb615342be935506524aecb2e836702ea5404a7284252872052419f82fb0566242413691c913e5109619492bb03be0abc0b04223a6aa0ca495d92b10cc6077c0b0c161081d077e75d8c2a82ef144c2ed98910afa57da052c013038a579c05280d326aa118c2e1955319961a3ca8285d11cc2099c0bb40a5aac6004c0e2801f0149004e0ef801281573d2c89d40138156004c5c84073953e421c160916e802702ac2078223064e117c009807330aa09b47d5865b04c20aec2d940738c3602ac2078223064e117c0098a6f0a224ce403996cb263211749d08cc304a21c5a039d30329e6109403989d094df02ac2078223064e117c009826d099e0ab615682ae80e70ae415e80728c37088c055832708be004c136861b1f560abcc2a82ad855a1ba400e800f2325186e055822308be09b4207861b0cb63e0c15d82608cb702ac37f86fd2d960c9c98c84772c6e11742008cc307ba1c5a30dd09d057a0982111c0ab064e117ca3082230c364aec0fc91c32a0a010432d461b81560c9ca308223004a117c30d80410096616432dc02518fa3e0481c8f0b1d6e407481583f102b629ba30dc0ab064e518482782230026009422f82010b02195432e861b1d8a03d401286390cb631f463d903298fb0094ca74c7b9ece45947f3465b804a402230dc101033e4a32111c0ab064e004c023923b2aa6160432a865d2a0a03ec06a801528de4a32055c0130156541430d8223008e31e4ac781fd06d203f407c865a98f356d4381465b808e196c06a8253002a51ba127d24f18f5088e22f80130156186c12798ad04451c16005801501a908ee02a858b2bc1088e6158c7918fa448c111823b21561c1476c4c7d846a08cc10e8ef30e0a42ea63cd09b20d609041148ec1208e1c1607d805f28de196a127c0130156093c1b4461b8156117c009861b1e2a0da4492824f1cae30ac32d80ff0d6739d484d8ec1048241aa127c24f04aa017ca378c788c371c0c2c289890402010400992232b6e117c30d8caf14ea3b3c7d1815b21fd186e3598c9a8bef0dcc72140ab8e0a0d8c7348369037e075cad5845f0026186c73580472d9616e4a0392d101aa02ac2fb87029187515c1a845f783ae1a542fb83508c37186c22f88ca8e0b) (q (ReplayFast.packedGroup 6 0x6520d5c1ab098a1ee43b9814503724b7c67c86af2dba3bf6aaf92108ee734a428087730fca3c1456b8ac3a51e238c9884773901a4b0c3b993070cd255a477e812315111ee622e990d0d2204d4cab811d26221ee4c6f8353069234a44b98f0d1586039cb084f199b2a3c5e5538e971a892b0e2808ac315764bfc8eb967c9e1f2a240918ce883573c3c74f84c51d261aac291929702424f1cc0a906f29ce4f7433f81ab0c464bac0408f8e8b37166c269814503723c3c3788f0930324cccb37812b1e26557cb7c4f1386a60d244b991de9e1f06e4cab98148b37166c7879333285a3c2408e8f1315953c3e999811d1e123c346944f09898a5002782c5010fca14ac25a8aba8b373c245448f091e0a34a428087e5101a4b0cc6f859b0cd21b36ab4812325da35ba2cdd8df098a1abc29181510962143c98896130d9a005c0c795ad0b360e6a784c5231e122a0478c8121250e131478b86690cfe02045528c7598ea2a72040c50f1d3e1ee4262928f06fa3c3c69d85650102523a78bc50f1e2e11f278cd90d0d223c5e08e93111e27140497f92ab101a14ac25a8a7a9e23047433493069e131ee47848f110242131494387e5101a4b0c95585011e2619a4ab4812328ca350a789c5010a1e4fdc23e4f118f723c24090928719e13c3e22b93f49e131314355990d0d2204749888f09030206447878cf10a0255aa787c52302a20d146198c99025a082c5014f09823a1aac7848cf11e1b1404c8f4f098a4605441a28c99036e039cb964f059b2a14043f2880d25564bfc08e8123321a351277ed4651add3bee9fb990c8b37148c073844b152e3a8c2cd93089def023c65e45178a2e5422779d88100d53bbe08e8ed69ddb1abc26985cf1dde1b4c330978d1dad3bae048846331e93b5e04788129da3078cc908aa49d9f0cec5e14ecb98a20c0469e4ebd8be20a1a75bc1450a4654fc99380269d570fa43ca47e98f7e4b0c3f449d1856a009a3f4c7e913a207ac19844238c2a185c2114ea9a38a5f123f4c1850dca0ce43f492fe9d1b1abcc644e7594060bea739c5132a290226044957c9cd302e414447e9823a1fa22a8c6e50aa139860a3807d02f9396608091d90112580ca4098809c870caca704e3b8a264c3a3acc6db0ee21dec3ac4a038962167cc5b4551afce0a84777454f89a606e40a29025302a4ba416f94d727961b3c35688210a9e1544c7c498d8db6061419c8a028eb34b4c438898d0e251ce636887390da9036e3ac80da9c2f176411c4d798ef621c4b994a3f9a4e2a0451f92bc99971744b884cbd9a560a4c61d4af7a5561efc57b4cb38dc2260413b86f8995f15242e2974a811b04bc04648bf98660be445f825499331adc1a296a698fb06b40854c7b86022e4a4e3c63518da271a638c017028654e22e0c2852f4e0a222dbc6cf0b6e1704959931b295113763558151068a30ccc9f84dd0c4e049a623d2c530392e463de98bc96170a4c5c74af7a586274254fc4ef035d24a626991c5037264dc9cd84fb0aa215640ec81d7125217647e74711830a228c370832089c70cdc370818506b21f1c3e487bd25564b0c18f8da50e21105e2718416952f039c9e94a6f854229961908a5984e266da0bbc43902ed280e451831e93d70cdc0c1819910be401c3b892ab23f61f24960835706b204fc149921e93b319a4b9949d1b17a62ec99f49c98b8a19724e2c3033045268e28381231e312656ac594a0931714342994981830a066a3aec09d1c0e1d74c4c496dafaa4f54c2549478b465a923afc7bf0ebd24f62838da527265f523b7c17700de1dbc3f349358c66469a48fc2b523bd23b60e296e489cf38ec27348db864a1bea461d07f064a5d6245fc2a52c0522de0c2984a9167035c780419d85ca0a2408e819c8df70cfc1b146b18df61ac22e1c33f2c8a170a455c2570511228627f86e112d922660a484d328761abc958908f0da249c4aad48918a46557cb5898f8911b06e4441d4cf09ee4a1a3b0c7c70ec21f2241ec771255647ec406995490430244b774805a7ca173c26994a713451ff6b8082e68fd36124172479b901620343b0c7bd25561d7e96181888e0b5c0417c4677867216ca337c12129cd196e0dc944109ee1c82317c30506b9188640695f88c3703349ed45e1ae020b9226ed43520dd088e26e82228b8706f4266951b23e600fc8384189830a62f42839465267e565c9e28760821f043c923418782760cec36d96250cde19dc18187c70f921f2c96592a523f61c549619325090e1a9c0c3818925e64d1c98b93bf0bc6014c01588048b671b6cc5784ff09724b1cc0e93511016203440b86a50d4e4b4c96187d10e264d1c1ab85710bc6613226dc795268d126e0c286e126f90fce6388c9287530cfc8ef42f38976126a178c2f105e65cb2111c4db2989085e30986db0a0618041eb98cd0fd2219c1f941b3867a1e6a0bbc4bd00de1ff20b8ce591a69053e400886f26f50296aa0857a80d702940358171029e114c32c817701ce114c08281b30c42576c1118ea88367011cc39417781f228f4c3e917105163264a4292090ab9053e0b880a5037e05dc03580e70bee053c07c8a3d2c0661f48b8828b03ba06cc4488c9d060644b20a7d88d01ce114c08281710b8a17dc10b8247029e554a10bc0e708a60414035821704470994c56920b251610a210bc0e70bee) (ReplayFast.packedGroup 6 0x280c17e82fb066a0a841ac8b910f8d27fe262808f102604744608f5a93fb0d4c42549f982622702421d2db0cd91f36406866d177d19463e687cf10864c14328866d087630142528c0e810f040c0108087178627f46ae89f91be127f601081031396021c5e1815713fa27fc51f8df893ff021c4e5810300422f0c4fe8f5b0cd24af469449fd83065f2c6c985071a7a3654c7192bd10e60b243ac8198810f348c69389cb0042040c5e18cf102920d4c19786ab02ae131467089fd023a26140bd97c5010e4004bb592ee93fb141c4f549fb93f62a1cc90813b327635ba4fdc1e3151204ec9e0993b301127e64fd89ff134e37ca4e5c0210206279246ecbd91d2e293a3abce9717a514be19a974089c70c0c25e87ac82071a4425584e30042040cc6f852f0eae22f655299211b3d1d5ec6f81e3154e078c28084c50fca203446e92ab1b1a1c9ec88950e82070084271852f02061d5c54341038042138c4fc84c50d224d4c29786ab06a6073428081030e4e0cdc41e879b2b2e4bfcafc852d0172047425a842f021611fc1e18ab88e4f140426288bd13d6644453e41038306140425c813b0fca4f044e59487101a0cd4a54872701ae4aacb22950f0336047405c931308fe0dbc2bf91610c56040c1de846693f314bc3488cf70eae33cc4fc9311209629f24fcca9d066e1e6c336452f97921a442978a4f2096292c988990d14920474ab6866c8a5f2f143f2880d25861fac95584b9098a1a4429785011df62f02271c69113f212ac6938d231502141c19b92f709c61dfcbe48af703d65f12255d3a5095527e60108bc293cb0d4c0e6981493c3204c4ecc11d0c43543c94d92ab091218824d3c5070306638c95e85e505924cda3abd8450fc90eee22092e680c306f40a285092e8a47fc3ab84cb0a461abccc8955f256250ec8f3812b1d6e0eecb96806126420bea4bec691065d1d5e099875692f327343674959a8ce1b3a3f4d333023a16823afc66910be0aec3e146cd898a1a44c8346779e1234a2255c69102666674cab94dd22c21b3a1a4cad71d2e35ba0d5c2c90f85008650f8021035612ac999811d0b425a041b7870d0a460d4c540814503724b7c36689a7069227d22d0c3390a021b94c7e92fe895716842558523028a06e496f86cd06a60cbc0dc870d06a60ce480f45a192b212ae5408a8707c31b6c28083390f3663f4cb8875f10ed06ae01081ab0a021f9440692ab07c24fdc99943e183561f9440692c307c212ac494866910760ce4980830319cd12ae74b897d12f219dc6a143e1b1be13140d585010fca20349558691090e205c3e8870d07c21684b6a43e186a60d2434884c507c24a540db81b10956038c06f80e701e603dc093988d2afa642c77d812d03e607c4821448789de0604c3f41ab8356121c999811d0672276426e4487890e33c2356d6810d12144494a93e30d9e1ab44fe9902890f13149f741ab83561fa46b086e50672121a3f4c3390fd219a441d88710fa20d5c4ecc30319c11fa63f489298d5e4a4a3f4c3391a7a1b9424341abb1be364c19c85190a0e1b6c0c287e90b360d5c0d592cb0f8e1f2408e848d0ffe4aac961990d13023f441f48d868fd3141c3488353252a1a74a3e887725561fa245cc6af098a49ac62445a1824a30ba1f0c4af252901ae1f0806a89bb22e40d5448782460c0c0d5d2cb06ae126424393aa8043287c01081ab0de2606469493332d02013426e814503724b7c77e8f1289bb4ccc08e8f0d151106ae01081ab0a46137449485a1028a06e496f8cf90d9b557cb5892108b4313147578f190d5e34a44ec89e115121b3433485a106060c3462645a182a2148c50184b107164b7419a82ff2c2a13bc0db80d701ce16824f0c6af0b9e1b4c3348a890d9b1f9440692c30d9924a601098df19f116863f2880b0fde51cc690454f844e42ca26ec1ab1d5e008426284dd1a52153c4ec85a1125235a4ab38dfc93b3356c74b8ac08ee711043b9852c89bb00840d58eaf098a2564c6f84dd1a3623765538d9f19e61f942208773901a4aac3f592c30ee5168645e8ad089bb34a4010cf09004105864f0888713f100861a9802109ba3a4c94b8121065e6054a7381b9098a4f1c33f868d30aa4bac0eb8d3b02c100860d58eaf098a00842d0888d11ba27644f28929141a3a5c6b34a0daace338a494c7e5101a4b0c3f592ab097224a474b8ce693b329f468c956719b9237668a8a811a46349c0c2970b10de1de44298ce08b4306ac0108353065e131475785a111ba33bc67984c5088222f429691c50372203495587eb25861dccc278ffe91bb2a048e28ea91d960d743e48d151a46237469345a18b4233c43f284b919e6203467b92ab0fd64b0c494c9d90a5d16866c38e971a71008626286ab0a461a440108151068a668c61984b119320be436985a100d2280c15392690b924c6c1cd862b2dcd00864ac84c51d5e283449489e5004125660a281b902664ba2010c02114fa25649cd492992522a02506c691098a33c46778cf70fca203496187eb255612e42978cf293cb2a0c45ec4410a5a203495587eb25862a1c3b9d7330cd218043b986f88f73109c093452f888218042978773b0224eb41ba929c8b370c346284381870211fa0d5c8bd0b3606acb648f090d124ccca1684c51d3e4e849d1811d09e6501c62c8a0d13ca02e428084b52a4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28142da81930d0d17d628299a68b370134ab981aa8103008402681ab09c614742cd86690d2219fc95e85f51e1e4af4283818303321dec43886f72e661b645448d1b19d20c0c3d684bd0102344a2fac6f109c60d4c8379299066a0cbc22d91850c0229f46628cdc8b37013401081ab09c649b408e81830a0e06643b891fb25ee27aa1dcc68d0cfe0ee2271c4e317890ee6357814923ce1474b58955f2cd2142426581210e3e4a649f293c90c5618c41dc972d13ae0bea2a8c5072149138e27195730d122f22274c50925320e54799845b0f61138e94c834f08b61bc41a9832f230a18045e044dd8a1249b43ce961502220bea0d5c04d31ce06aa20bc7c70f921fbc95584168357013401081ab09d24cf467989fd19ee060c27184dd0cd24af46a28aa71b1a35e442944dda4da5bac08e837509b9138e2718669257a351455383030276297c25e84551b09138e283818324da4c4408e8199095e351455384e31b0913a61a7804c89bb060c28381990eee4aac3bd84af0fda1f244388aa71b1a04943008c57302210d421f84dc895f0cec3ac8872869f1a4493681352dd6132c94c888f12b106ae0108bba810f5bac228846108b61ec4a3385490a9618b2026c021010e013426285110d124cccb40933927460dbc0d586af27de3d6c39c871683574ccc08e81ab069e3c242fa89b703c50d3e48181e3ad020dbc7fa41aba666047434481e3273a53d47848ecb03565f2c2578d9483c706ac99e8353039a5a041b786390d5a55142cd9783069d06aeb40836f121a3fd2026c0870042078c02681ab09d24cca0d5d3331e1204742d08bca809b06ac33b8bc3009a0d4c78497b70d5e1542026d3331a765a041b7804d059e49bc3448511098a585478486af06a601c2274c11d1079078e0108087035633c40f19333023a13a42fac33b0c4113a62808f09266604746798d452a1e4aac3e4880d294a14b43368c57087613766c288471b1d078e78481e2895f060cc7093488357637c0d59297273a078c25793c127da2a9a257c6f1066a0cec81741e38fd22fc20d5d8df19e1040e3349344810f00841a98087020606ac26e84e9095e17d44258eed0a023afc0f1833b06ae339c1808c3c9097212c67086391a4e638c18089271256269a425c10306a63bb22fac4dd02060d4c2fa8eed0a0205240c184c5109621ac1ab8ce9060230fa425c6af066a602417e8c3f14060c0474045f5820634a2257c4e90042021c0d584dd0206212c67c88d7095e261408e85f49097021c27481ab109622f446bc8d703c633da46bcecb31c6349a45ec4c50b9e1b4c33492bd19ed212e0108087020633e22fac33b0c421a7419d81831b26141c99b947c89d3008404381ab0bea13745e1884b0d5e1ce40a48157020613141a9832f069a3bb445e914b066a0bf45c78a0309d2380cb1581fe917b0f845ee83011745212e0818bca908712d42954739898a1a34a0b45f5804206ac043810317d200842fa465188ba171a2fac5f517964e9c5e48501179a1b6c63d896e8beb13145e5833917de173c96386690da61a742fa9351096a2f8a26ec1030ca21ce426e47cda45e11fa39cc9290cd227ec0c18739257a0cec5648d610ee704ec18192a48e735f0c39c44dd82061944494866909ba1dcc5e48eb310de4c142d947738a0229545ef9513185113765eb8a4d183a048c1818ecf09b919465dd86511da22a9c09d993b1a891ce66b18acb198a37e2328d7cb1b262a846628d3c8357637c0d545b38fca29020d5c021010e040c0d5813332ae667475783750b66194439c87732aaa367a3b9c18303c636146c684b5087a6074405880d25561fac961819b30220fa4210473997de055c1f08bf08ca302442e694e31dd516ce08199570b662fa2255c691095516ce75786391b265f2c0c1851b1b2a26944d48d870db61794c7b887710fa4b0c9578fd12a760fa4ce041ab8042021c08181ab0b661f3445e45b397de040c3288bf1148a241448085b28ca3040c9d341ab8042021c0818be932ee06aa2cdc59b154106ae6c98d9515421b6c27041039d264a5c08189e52abe3d6c9f2867f2565040e1a992971095021e01081031396021c32881ab0e7234b40f18d2e8e73210c3b985011a6a0cec75f8359309e551c39c8d108ee73d6c346866927ca557c0a484c506a6078c3b98a3f1a362084252817b1a26047433687b71019210e67b87cd83c633e239cc4b5088619b44dc880d02724aacc3b89848357008408189cb010e194429086ab0e7205240c18501098a1f3441e811d130a280c17e82fb066a0a8443583570356323c1808d668357060c28081ab19c520f6280883d2a1d1f360c18501098a1f3419b883d10d60d64a878eef309d1f360c18501029213143e6811d130a280c17e82fb066a0a84435952306ae0a4c0d58c2c8f9b14040ab89ea8e73194467984c519ee1dcc39c8cd7129a33bc61784a5294a210c6764739898a1dcc4a68cef094a33b4336880b101a47ec955950f023a235c4c2465193fe2f141a98bbb147e4f942d1955f02921abc26287cd0e7219443b98bc8947f4f940a486af098a282cad6859105fa13c42da47cd9eb619a404788132a8e04745e487b70f991946252975f18262f4c5cc8c0f052652943098650941b0d2c9d391748ee714043b949ff978a27f45e481490d56148426289ff1616) (q (ReplayFast.packedGroup 6 0x5cf492547838a0e63da2a1c22b0a851cae050872a8d1b01b44dd4493867a124a2d4d93d17910fce2d483f28147028cb0f467fa6e206aa316d28f05be4c422f5d8ab035515160c18bca8a2f591444e44e7867234d2210c305305103a601380e910c9028e3b180a287ef0cec0d5830532c246ccca4811d0f961224936881b1b31028e0e380a282830c145e6413f8982223a051c0a30282139c5678abd0a0e07040c286e1305e293c28b937d23f61ef4210833707ee4b0409f95b089cf07042738141838217ac0a08a8687ef06acc0297ef0f9219a495593f724d905062f580a30c5a0adcc1787bd23f61b840c28507148229f419b851708424b04ad8860107ee04fec5e831f07b204fc0a0854501b918b60d58507120e4e5453a45eb814607040d5849903560c44316893d2f4a14bc1888b8f174e2f040f5970b10da1b142d185a704aa024c5df452f862216a409286c50f95028e0518a8301460704273c1ab2f4a2f12051c1c101462a1c0d58499af4a2f22051c67f09ce028c5618a7a81470adc28381ab0b4e12ec0c286e1305e47ec3de8a410a5e0cdc21092c1052262f418f85eb0146126409f825912361e7c3d787988b4363a41ab44e789ce168434644e783560c441f2928f06fa4c4408e82e10cd20b7c27387b7229a41e43e497d501491a360d597a5177d16860d583110a0e169c34686c50f961dd4436835d0c961be42d086f48d8b206cace980d0d891a360d5850909820c44371886d0eea609233fc62d03565fdc0d5862d158619fc2d38a75035619cc77c467f949236c4547462d835613942f2d7a51771168633498eb2759139e18885a92cee0492272c1ab062219cc4d1812309ca1edc79b8857296106ae0d5862c895f04d44e043f78a0e02f41fb984a835706ac25789d30022139c5e3452f866e60c478144e789ce06ac25780111a6241f454298310efe4bda17fca0305fd12be0d58011095e34cc29798dd178d14be0088d1703561d8c19b801109ce34c469581ab2b8660c433f877f2b922a12257c4e7035600442978d31178e25944b4850703064af4334926d023a06643b884af0bc914be50f81aa89cf06ac260888f09ce00442978fed1a6514be2d0868d09ce00445428bc71a66345c67293570a0a14ba346c4e7002250ac69944e78b4206ac260801109ce4cc43e18a850f0606ac0088d2b06722f1c0c1941123f61f1cae397650d1a1dcc65e8d3f19c91f0e0d589d309cf06ac2d0801109ce0ce45428bc71a2e060ca0885050efe4aac3c1819889cf1f0c3868519035614340088d2b1a2e070475091e90a0a18cc68e8d0f0c264e5c1eb81850dca139a3e1d34f03551e0e08e987932ea2a123acc39b002a064a346c0110672649c5e3467fb1ae32f22d0d40d03550f8639c86b72db506ae1f081aa893f0b342b243e1802233d433f8149093e0f840dc966f0b423a4c35b83451866477a2d0c67f07c206e42638149281200442d08d3287c300445e380110eb219fc346814902ae0f8409988a91a62343c3cd878287c300443ac867f098e1a341f086b70a4206140a48501112a20f408e8ed71cea0a8467282c906021f0c64943e1802219fc280815707c25554699468d8022127c3468e9312ce1ce2346c67f273a131c0a485010fd2555434647e98a0200445ed8c270b4225dc08e830102f6023c5d043e1802230941f08c268f5b117490c4517a3f6145c24792c08f0712d4c0e47818c1e196233fc0110cfe2a123bbce971ad919fe33f849f0c7206acb6a868c8e731adca2b86230c3e1b9c9c0467f8cfe18b40d5942b02a20d1435b8501002234c454287e5101620343de92ab2586061474b86e11302339437c80b905f20a84b80832104e232a22cdc09f07d2383a24fc49f0b361ce431681ab0d1a004419c85010eee0ce41ac8ebf178d1dde00884c7197a023c4f08bc68e73004424f862d098e06e4b8e8cbd201118ae37397d92c6e18ac34194ca8b37004424f84c70c5a052444681850356140439c811d0eb2166c43583591dee05ea3acc337178d1ce641e859a8e2f048494346f7828a06e49b9449f893e19fe0d5867f0fca202c8fd92f70b351ab619b87828b3700445e3449f8356127c33f80111d2e339224fc1ab0022166c24f8a848b3700442cd81ab0cfe1f94405880d0f7a4aac96186ad2daa37ea356c0110d1a2634698468d802234ca33fc0111509127e00886970a2214043f2880d25564bfc08e92491cfa11f41ba849f1a5614043f2880d25564bfc08e88170fa200440928d0f18761e0465488b72faa345c0ad8a970756347233bc32b24cd18b60088cf48b37004467a84e382a264fc1a29287077313dc37781b701ce18c42ce8c98835700446924081a4ca384a010c6ab0e721a4433f8020809b1554bc64011809a1d8c00840218d560484bed4011809a00840d580110b360ee40a486af09960d4c1a682fd0a1214749e785392e590046010804d0356138c2848353010255cc33486910d1219fc3168d2f0782004494c8b57065e03f41459171194d18b60c1833b257a2b3c3b98d668bcb4b4c2f24081804201340d584e3030602042cd86910d1218b419d8a870ee6339a316c6890d220d4c69a8011309e0cbc88a40118d2266b4284851d20de04840089299072a28142da845b2c5a5e24bc586868023003c008800d0d22142428e906f0242) (ReplayFast.packedGroup 6 0x28c0a08c2d035612dc18798468283028c008851b102e1f44c0281aa814705040fa8bb903ea2c2c008851b101a4b0c40592d303561e0c19a82b5178a5c0c83680a31791050600881ab0a36205c3e8862f108e30b2086c4c71dad02ee008851b101a4aac40591fb0a0207d40138353021a05740a0925d27da4bfc96080bb1a8a047409c808f02f61284bfe415d8022146c405880d25864aac3de81f5028249740c48d42828300440fa98e90f050436008851b102e1f440d581f50282168205dc51b102e1f440d5878306ae0c3c6204011804e02ec04780110a8a01360a487d2802306ac00883050a5d00460138011009a175205dc1ab01760c3c0438c36817719fc008404d809a0cec0c181ab0d424d24385811d2785013619d810d030606ac0438a0714123584ca499610e16122408e8669098e02ec9898de68023009c36285450baa138c1a383e1010e4e74670808702921adcb6d89e9098e3b5c098833702560474b578511273a023c290818303560c140bf97c9002253dcbaf8399124650dc0ae886d020a14143e5842f1bca1b8c6ea4011810e0cdc08e96db0306004402685cb1a2a14140ae404dae5a0bec02691f082ff052435b96db13d2131c76b8337023a14840c183590f8e1f243de92ab03324eb4282862b010e0cdcb6d817f05420be417d82f10b9634521f0c02702923a4c1f043478e0a021cbe2818303560cdc1ac87c723f6069424497c5186e0d1c6914705810e3a4c4af87388d9310fc37146c58d8a021c2a285d51a4e009c0a486c9011e1f4a364c1ab010e0cdc61b830f0ec20d5a362c4e30a8a17540438d270d6e048404381ab19c2534cb9e45f7810e2f0a2eac087178607d62ea81f50bed087e4ca81aa83eb087c0d5405183ea01422fbc5d50e1a009c0a281b925be10b4043895f242110b609380e70bee10b232dc859186d175601385d50d8a223428d880d2556140401392ff023a06ac407881b096e06e49fd8ced29d630bc18785ad2cda1b2419a869d0cb51b162ea802719f21c143628335056a25cc43947058372504a362c78319d1175e4e685d68bab009c2a2888d09c5127e37784ed13d2131c099849e8a8b021c678452f810e3382271c0871a510a3622e8656804f0d4c04385d5035614bc53b8a892856021c3628a810a36203496192ab0a02009c6598a86804f138c3628a77010e2a04544889f01ce049cb8380df01c606ac2a2835306620d140a886b718660a3417c82a5004e3ffc0778f1503e2295a362ca6909c706ac271852f843e14ba271c4e3010e0d4c2eac1cd0356122c52043c5878a1752271c6c50c722a242718a7687734a1c1dc993e8d8b1b1404383530342073400481aa8d8b1b143828a551116293c444873914891c1653b942b15111b1e06998588d8b29dc2a28a890a5e29041a286b702a22a1c0c281ab10662034955880b0f7a1b84acb80b90e0917d624686a30dbe3aac39845e5a44a054445f825528c64b7a2a2c52f150e06acade8a748a5f021c54044178cd204d41fbc50f135d0d6e685965e868f0c3c1ad414f8dc2053a0aec19927aa21b2051c0a31795021ec738086814723dc9eb408787ee17ac0d5841707ee0c44051834730f204740438fed0a8a346c282818525464bfc297815d12da1dd45d2806d2eca251c362454581460d1c0438fed0356105c1fb831130f2047434b9311113a1f2cbea85452ec9021e20b8347014661e409a86970ec63fb40e0808723fd105e1fb85eb01460d1c3b18fed1a5d0fde1fb88bd068e028cc3c811d0d2e06ac2f284170cfe0c3c0c286e52e060ce443b92ab0f7e066418e85050542390c53045e587ee22f4051834730f2105c2a2c32b08b6034c6e34417aeca0a4441e43f7868e028c7f68a88868f0d1c2848394868f0fdc1a384170bca06aa20bc3f70bd60d1c05184c103824aa4674434787ee17ac0d585f511ae0fdc188813f0ec6028c2608509002215143738d0b0a6258dc480842f08a21ec433489050a0a0d1c3738123035612fc18897d926ae183c19a89c50d8e0d5c6028495082d0d1e1a9834731d2456a482d7a5180515160d585f511ae0fdc09183110a8a227625f93250d8a4efc2d38c0c8a8b04fc68d850502461dd42a281988beb235c1fb8123035604fc3b18905113a17d2482c8d707ee06ac25f813f0ec6028c26085090a6211443738cf32fb24d5c3078335138a30446038c150a0a240ec5994b88beb06ac25f83111846346c0c185f491af028c26081c127e50fde53a88d712060fdc520490391ae06ac09f87630146142400888bd15121b9c68596370f6219a448097ef149124060d583051de9235e53a876303560c1446b8a8314f607048ff842f2d1a130428486e30fe629fa46bc0a3098207049548a88917b1d8c541489dae6e2f12363c35718121b1a439c1b913e916362c6861890db46cc0d547ad819a1eb20b4c35302d11c662b4871890cb034c4c7481184ee2042425d1c313d9150e15d8542908f4e640d5483d916a06aa3f6c2d326051fa613f8a228d370fc434d42d785ae5dd23e1c02f1da915be2b78a0e8f074ea40d54729898e27e2024c0490e51146e41981aa80231af400844e18c46187c31381270ac9043636d850703560ceca3f887725861be43c1851b03061a848e0848f0e620fa4439887d255e069c9558199006209dc04d84e1021a))) (q (ReplayFast.packedGroup 6 0x274c17f91e900220e646d0968d1b46085e21a821687335a340088d7500221fc46b9434780c207241a380111aaa374c6e8867302461edc42b876729650d1e0088d052946341a092d403154101860308125068e0e645e181bb028a131c288974519e20cfca8d964523e6250419483608733018409281c2868f01845408125aeca0e6409242238d42184c1a3838d04450e66b2e8011275e2ef21a3c6a10a32169c3f9838d29f90bfe0088d02824b2904013832902490596008899a80c306240308a81038605945e1421f8d5e052410f98cb22b60a8480382c90aa1087e0c2850706be4f2c3af915482cb06ec18c4061843e01840e48165177107260088cd880c301840b28bc903922f1c838811d1db507260e48805318505960a485c33322665a030c011177a00446838061027a05940dec0111a0905960de81ab066a4b8c0b2421f804e60dc5204189831233c20e1c0111a0106260c496ff14ed06ae339815c83130044675417f80222a6a0aec50726cd04f60088d08824b070c812408780222ef2013ca79002306ac043801102ae0d4c01381cd0de5009e092813d02ba05fc0c4942b002206ac188802706a663920c4c1890d2e062428d880d2556537c45b8cee831300440d583110a36205c3e8835d101a4b0c9558501196633da0bfc15d004e326ca15802702ba326c28d880d25864aac1a98331195605fc6538edd114643720bfc1ab004e05740088cab283219a437083530662326c0a886b70a362034955850125fe047440b87d106220d7496e83351302061449d8939126e203c40d880b0a2a18e40c4972b0b4605fc61582f92fda0ba4153821f03e613820bfc6e10022146c0c2880f264a140401381ab097e0c443b48241193e058c561975f091e3284c538ca282bb146c40692ab0a0200440d5831102ba4b7419a817f02a2009c00881ab06220bfc0c081910336096c05c889a85ff06c40db970701de226a0fbc6b91f1505fe00885eb19f1057601380110bd632b209ec125010e0574678942b010e057409e8cf102a20d1435b818512be0ad4013801103560c441a983311a4e1b849be8d1502fe621417c9225054a186c6ac417f862243fa09ec027194904961a98027065a05fa013c1ab027a009c19580870022055c1a98125039a0c44808413d83ee00440d584bf0622611c09e42f1a4de5d7a09ec13d024a2ee209ec13d03ef021c67081250356004425f85f7066e2712092c027024a0cac0bfc1ab1d0a004209ece9700210496013813d285605fc092801103eb3a5c674417f827a009ca15815c824b17ac0084027824a009c0d584990021009e09e8151024a05fc01381f5066a0ee427341f58356646c0084125810e0d4c0d580110622055c09281cd2039049609e81510356009c008831125ba0cd40fa81250d6e1c94390888309da1b6427984f7256a06dc3348c6d01ee03bcc5c81f7050d049600880270a36205c3e8817f101a4b0c955880b0f7a09942f5933f28ca34bc08e8669024a1c4484c872c83eb06ac008831125ba0cd4bb985eb20ea33a20bfc1f5035600440bf849883ef101c5b141f58356009c008831125ba0cd428d88170fa20d740ab81f50c72203c992881b101a4b0c955880b0f7a140428a813d04ca021c1a981f702fe073419181850dc24cfcacb946511f223d408e80b90cd20624b80972b322a1adc29084bf171e1da41208bbf02c6130c09c82fe82ff07dc09e817f03e9087e48e80f70cad07de0fa813d0d6e06ac013801106224b7419a906883eb009c0fa81ab00220c4427392dc83eb009c28d880f1036203496192ab101606ac280801103ea0614acb94650dc218e428a826512ea25c40c4972b0b461954307865d2e2211742298d131a36221c69041f58356004428d880f1036202c96986a1043e168cb95402783ea0574013801103565e940438bc3027a021c0d5993f068a0544943888309ee1bbc0db80e701e618c42ce85911a465c9432d41f582ba009c09e80110356021cbd28bc302ff1adcc9f834502a24a1c4418627186613dc09386b1036e03bc0fb80df2f59057600885eb09c504f600885eb0a8a3a5c67c8cd7027a057467b413d8022151428d880d2556140497f880f264a1f8c96181ab283204f4679970b19de2b0c287871d19d904f60d5854500225064338851b101a4b0c28086e10df24aac97f811f030a066c018880f264a206c25f8311129e252c405851504ca18e40c4972b02fe058c247813d0dbe166c39841898cd64b0c2fa86f882ff15140d580110622146c40b87d106ba14040c2880d2556066c05c8e9719ae1b8440587bd2e02506433492ff023a0904c8a8c2e82bb1b9c33b414183de32ba051d5cf090d009e008808719c213946934011804e028c9ce80108177183cb7340118176004428d880d2556140401392ff023a0434008851b1016203496192ab0f7a07d467b98e9031102ee01380a3273a004428d880b0282203496192ab0f7a06ac0ae830f017630f20aec011028206ac25b98468283004428d880d2556140497f811d004e05040868027028205240ae83350022146c40592d303565c0c0fa8bcb0d6e0bf470f84c71405057601381410022146c40692ab0a024bfc08e81ab096e07d4b36830f021a2e3a0a0c1f5177502ee19b81888147004428d880d014602ec9558501004e4fdc08640a38022) (q (ReplayFast.packedGroup 6 0xd6e1ad8b230382409224bc49716bd18aeb898b408bef2c6c2f5c3391655170e9de91828b43461c2cdce3316550d6e1ad8763164515465ad8a2b2ec22d7a297d7a514490d6e29785510b360e3c286839506b617dc50684990bea168431597a51706409409d818b25ee5e942f5877f0f0a2e2c3df887f0dca0c7c2e187128c5728dc51a8a2f147628b46e0843f146211448bf45f594422bcc57785f506721b9418898c68bef0d6c28683952f021a242868d0b230617d42fb8a352f4a2e0a2fbc5f72f4a2c9a2fbd013146d17d65768aef0b4e2b921adc50d072a28ac571835b16be33acbb0849916b50d6e28697810d122d445ac835b16b517ae0c586ac8b870a44970864522fe03dc07f8f711dd2014c3c8459b8a5e2c8c2cd850d3239166e2cd855115ba28942e18b2a8bab2e0c3098b788b8704eca258b268b3714bca1c8b188aa315442cd8add069a45d42d0c3371635166e29786e71646143438345518a5e5974591454591de2de2297cb29164a507c58f451bae1655e497b451997ea18045ff44e99a360cf419c8bf489cf139c5888b6d0c0e2e12273c4e72eca18145b844e78c062c3a272c0b524a1138e90e8e2089c30b7416d8b62843f004428285071b6d04f601c902080c304f403098db19c1018609e808700c200440d98d4c827b018409e8157010e048c7e29115043e424413a9184843f0b3c13291af04be38020d9c2651c964a64b0f80fd22e104e612f8038810f018409c8087081e072209cc139010e00940d9961f280604f44e7901c8367018409e81390366055c043933d09c2009480e4219844e411a043c08700c106ce2608087004a4fca09cc13900c10626132840f066504f609e8ce1036604f40308265043e071427184d304320624a1d962321f65d6c61b4219843e06cc27184d3038a0184132889909ca40fc0478a0b0eca08647bb44e5827a087c27181b3038a018413283331132004c6ce8c5103c233cc147906a89c706cc10f81c506d206cc10f84e3127e06cc10f84e30d1e01841328333002604f46ce85dd09ca37bc6ec8c890b560784147906489cb592461b44e3827a364403081b304ca0ccc10f84e318960994c919303038a0d9c0478765207e0954039859708de0862271c2651b3a61ac84381e118a112266358fc4868f380c501431d898e5184bcd83d2843f04f454041b3838604f6c6d813c82ff05fc5678607157905fe3018605157d053615c8f2e828f051c30186051b6d051e6e586071b6504f6c738026827309941964125819a48440a181470c35021e132833280c301840438139024a3384244813d19ae500c673413daec23392092c13d010e0494c6d8157029a4cf4693414d80c2021c092813931b6048c0d08cb7139e05fa09ec061010e049409c98db0306331442999870ef621c441d86691a4a13149a0978282730494c6d8d28824b0184043813d024a070c0088cd9029a004424c81391a0d05fe09d818310ea1e5c26b93e68273055c0a685090996060c6628853066a1dec4388139107505360088cd902460cf409d8183002221d426b91c10d42341209cc6690f3a58540a698ca824b01840438011027a35dc0088125027205fc08e81232666354a0bfc183002235f4286948b122a0e542288cf31ae2116c6ba8d730a0a4e5cbeb81988273004469b8e291989049609d8011024a5f446a841258022048c1a38d7b097e38a43cb4087994a04e40d9808700c205fc0928d29034232dca018d27043e4224958421f843e3382092c061010e04e46948a93024a138c564417f8272021c0308aa1063a05fc8aa8663227634f415e8689231105fe0bf8d94863b018404381b31b2a0ca40bf41ab9d7630ba0bfcd932f0605fc69e4139827232920cac0b9116504e60d9808700c20654670831d02720ca426381aa863b34a418e8df509c70cf40bf44ddaf2e499410a431d9a521a8409c84c7038a007cb119375023a506c8f088551bb626fc64541ab838a588c7bd41399a7a131c0d583291b2236548aa830918a2512c09c8fee83573644bc18d951a7a06ac6c9419595962b1c3728183067a5d5c43b87bf063e095c18e8a9303562b2419492ab22aa0aec73481948367021c0e1417fa3c2506ccb18867058620ea0b2c0d33085021e03084dd31b6021c24c813d004e1434008907d327a36d40e3936b279e14e42718da91b7a4e5c9ad81b2810f021c0bf816532e66412271d93d1b91021e008808685630ac405544dd80c2137427196ff09122a1a271c06109ba5bfc54444dd827a0ee4244d41b305d021e54d993d1af501860308087091213745e18061010e122426e8ca519e20cfc194836289c30c2c6c844dd89ba1304c848bb889bb055c99e976509ba1304c848bc689bb0ca4185915489130184043848903851266357868909d1123e681861319fd12260088a1f180214340ab80110ec62fec1ca9299267a2fcc22d845117fa2fd46e08bf6868f055c18591b0810f021cc6d834719c110d61508cce880f0cfc0df8992873304749834347810e636c693834700c2021cc6d839887c302e44554089801607b4044439999e2131409188c126810d1e030808731b61c6c693408780c20d1c0e1808703920e641dcc0111a0d0e66284839923d21abc265801107725a3467f43b982a2048c28e8157081a5cb442f866909b90e6609e8509291a) (ReplayFast.packedGroup 6 0x46142b4865d0c723ba4331971108ba486c8bd93bd047502aeb5587551f8a455489d80ab02b6150c18a46639dd246142b4911507d7001c008909104ea00b6016925a800744548c2800700221f743fd80031dd203242c88653313e45fc8bd83eb053219da064d185222a1fec31c8007002219648c38e2b0cc5000e3fd8c2b0c7201542c69187053e1ea43d2878b0e86102c4d0909101920e7406e80751ea2000c13e8e0721b91fee132827704ea3d4473590908fbb104488a47d380825daa11dc02f04751f26914881489df13bccaf47b780aa60f23d7c697245d1e7627692448f2f13b4a5f4793802236ca3c1c4ef29fd1d86630801116011d7e680873980222c8a398c06724e51cb62c09240874f1cb48bc83a71dc51cb61d083a31dcd1c6e2428169060e2aca2f9c5f30e451c362c585ae8b835dac4b085c08e0b17c48f291eb04c51b7e078865c8dab143c4e645998b22166436a40c98b2216042ed40c5818a000c064458da45215e21c4c39d0711138e0778368818f182c90a80c6883f179c1389254818f027413880c681bb0e743a1983c81334ca404e86df0f4100ce04e84e3018d001e003911501ba0f948c280330b1a460c324870522fe02647a882770e1a461c20f90b30e33459433bc6771ee11c362b487190e1a20dc00186df8e9e031204cc70522fe46142c691830ad244543248033000e03741f28099083e42cc114858b0dbe0a642b78f7121ba09f4a4d4099a30a1c142c6865d222a460c324800701da0262382d1850b1a460c88a86490066001c07d8f5104ee1c148c3841f216603d48b28f708e0b461406e80070b1a03ec7a8911504ee460c1f28719106e1d3c06e83e501ea3dc404d80c48dbf09949458e008d8b09f4945458d800e00cc12591151c1242cc20880070066092c57a435b878e0d6a208c22522a900ce88a8411006619748c2917f0c962c922b7c5e70a7f56340024411a30a4454019917f0c96037484882750aea0f9429f90b3043a10448c382991ee231b486e85e70c1620c441a840b0f16381c00189de8533192c7438299247a5a2a208c21d04ea15d4c4d8831106a48c43c58c7f0002277a04cd18722fe03747b88ea30d8900ce8c29115212209d406e83e508223d4414580330b1a42cc29f91830c9208d42b7968f0f1a178c2f3874f230e4374063809924091636019911504ea001c10e873113bd14fea728006882303ec0034077843a0292003c6df1dd2445406e83e5230a10447a8802904ee03243a687490ea21d3c3d7882b0e5e1d0c20588390f565c2486e858d22fe10143258587009e5a2c0038077230615a41208e1c80ef3d4413b802901ba0f94064875110721d243a6872f0e9e1eac205970921ba16348bf864b2d1601dc85982271c4d01de2f88591048e601c1314007a2fe461488a91870cb2626c2bc87190a7e15c485991832312165c12396ab2ed61d542ec91551f8a0adc89d839d047a001c03b458d87ca09dc22291870b1a460c32482410531163632985910c5e3dc4029858d2166089c101458d8b221604a1e824723a21762222d89d0af21c642b985712166460c8bd91890b2e091c02783bd31221a44bb54411a30a1b7c88a870504ca38049458ee90e5a45fc32580dd07ca461c2f1871b241e086c20891830ad20e9c3a9882d0ff6111439c4411848e42cc2c684110e735c1c7b8472d81ba0ff43c1871ba2f615cc77480dd07ca1c6c8c18241277a3fc462287528e3700bc2b980dd07ca39ac12390b30af21e4c3eb837a8e0b2c2406980dc8dbf3ba488a9091046600b406e83e5230a09d44ef878d0e9e1b7c0648f508dbf44548c2909104ea3ba4016823313be1e243d386df22fe192c14c46df9dd203741f29115230a424413a802d0466277c3c687dd07fa15ec8bd467781e6409232dc3f122f610661de921a81bb10647a8918501ba19dc8bf40dd81ba1c6c774435b8ca60d6a06ec42f08323d448c2911504ee1c1406e839d0e5a45ec1de918304821b7c39c8f7081bb10647a8918501ba196a382cf510052461488a8277212208ccb4b878d0e9e49647b886df81ee409220cc6df222a4614774875f2cce4374356917f0c9610648c1824106aa1bca20cd1151dd2106411e91548833461488a8ee90ebe599c86e8e010d5a45fc32583551ee21d8420c90b300aa1c1414c839d0f521e943a1840b00ea000c7034761a30a44548bf864b0cb22c923afcee9222a4614848802d046609d44d0878d0e8a1ab43b0839d0ebd1e46710800323551e0e94591868eeb08fc8aa476787d6279a382d21b0e0a45ec01796890f8519d62c585b1101200122c6c5790cea16323b0d17f0e0a1d7e1bc86f28ea718ec641473980524964bee83788e631e343a792590cc50fb601a83ed2a960322396c03504ee0fc434d921301911c9611891548e3703fc812441f848a07921adc5910496217206ed17f00520d6c29282770ae60fc4064874d0e921d443ec875310723fc44b59183230e194c233840d083e3dc4029809b01b903061d080c08e1b032490a989a81830fb42b680c08aef45fc8c2865d07d615da382c3a70746460c2bbc57722f51bce7b880ef20491b7e07c90248d8b10445bb46ad81fa409233fc0b9230a0a2c1f8865a8cef0fbc58f466381ea3dc232dd21b22f5061e0c3929f27265892322c3570e2a1f1a317c41f23c9)))) (q (q (ReplayFast.packedGroup 6 0x9d44aa91870c7e001c008803a8093424439291148077195432c8049007645ea016d1851d16000c016863900be44543249183005f091c017405f805a18e486e800700224614001909104de4454142864b0c9218fc64e917f2306461c02f821b06c603747b8925706825e4202fc725185500b686e80070022461400180ab0192086c0168245222a3804774836901ba3dc40778f51013a00a414f87a70e96030c1f780f722fd00b6064821b0156461486e80070022000c848826f0aea445414281d3199a14041049187005a095402f836328de1bec1a08bb32aaa334a016c0070022437410d918504de15d4016911484130a5c3d487a50f16102c3c841d38006461486e80ab0192424413791150aea074c32e825501fe0da20e9c21b01f7001c008802d849200b477440c9a1ba001c00891850006445470080c92d463dc471880fb0816460c3d28775052d03268c290dd222a380406485e703a6001c0088e89230e03ec8c185690b120824643892f247e0a5c3d487a50f4e20ac40e8819103e16c436e91b9030a627425a98a684131dd488a40fb800608240648e8b005d03267009115041243740038011230a000c11980c90512445432a86590b2e03ec8aa8ee9247208f406e8f70846744548c2800700220324907917b230a195473588451ea100be2c0802f1cf108268c290dd000642441379115050a30ac11982351dd253948c140ab800e0044055821b1c02327406e86f3051102ae86e80070022461400191151c0202ac064d6a31ee2383471840ab800e00447008c9d051245540038011222a000c0558c61047e08f48c18e091dd102ae356865880ab091c2cb85810bb6397cc3e80ff1d8a4ac41708f5a805f165c64280690e61000e001821b000e46148598011005e445402a80ab1ea209dc06491830c920c547b89979053903268c291151ea209dc0038011043608247b880af049e092c77480c90c6a461a127d185222a3d4413b800700224244145969729361e248c387a70c7e0a5a104c277000e004410d8057052a1ea43978202815742cc8c280ab043642cc88a91830c9208247b880ed04a508260038011049d02ae0549115230a086c055863f0c96461c8bf85f103a21b1488a804922f6001c008820921210746132825e8157445405584e31ee1015688a800700224614001821b21ba38042f380551ea2027471a4055805e000c10d836901ba03bc7b8402f800e004485991850006086c01791830b1615a488a864900aa3d4413b9165193a3dc414581eb053a07446a79155053e1ea4047882b15620c2c2d7429d800e00443e48ee880ab00bc8c19185222a192400380112166000c10d805501da093c7b841d181ea197202ac02f04a6000a017c00700224614001821b005e173c2de85d3222a015431f864b230e45fc0e88f5104ee32741458289049618bc7748f7100520a543d3874b2f7a08ee1f2867e83a3461488a80550c9645fc31f91870006086c14e86c50476037688a80070022461486e8e010bce5a4a02ac003005e173c03a402f800e00448c28003043644540178f5104ee01543d4829480ab001c0089115216646140178f5104ee000c10d8c9d0516092c77480c9230e164402a828901ba47c43298624805f44540038011230a000c10d81d10c7218fc325918722fe1644024917b053a092c77491f1073a08ec017857306f21d043a287d70f560ddc3028294853b01248bd9115000e00448c280030436424413a8209a466079a0e8d1152166461437980ab800e004410d80ab2122092c774835521ba0a743d4872f0af21b148c340ab800e004413a8575052e1ea43d3878b0e5e207cb4d81e719023ba48bd968b07ca458203ac2ff1649000e859800300ea460c05581d1222a4614324871883a342cc0018075230602ac88a918503a201041328e0104ee07f4aa78f5083a3445411491850c92001c008909104ea30ac14582970f5203b439789631ee102ae88a8229230a192400380111dd208241ad8c2b0192461c055828922ca15da055c229185601548c28649125e15a42c581d1008e09f405590dd0e0646242f38005191e14dcca6435ba22a46141328e0104ee0a667a8954f1c35082677491850ad2445432483ea80eb42cc0019115230a104403a8ee9041230e4325863f22fe0d6c8c3420980ea3ba48c291150ff6000c2088c2b21220a2c10480fb22fd08263fd864b190e08241ce83c30ece45ea104c64b18de03b421e82991ee101d60018007222a10448c287fb0022082403a917f0192461c396839d077a45ec2a18f510f6e5a1c34d454380ea45fc00887fb082230ac13e90dd0bce5a4c11dc0f11ee101d602a84110ff600443258c870b1a0a7c8c387a90e5a1d0c06e839d00ea01e4015995b0fc908268c291150ff6001c2088011212248cc4d040c98c7e1632001d115230a18e400186bd0192460c32e858b0ad208a410485af1ee2209c91880f5102a3ba2064d115230a001c00885cd0ff61044615823b1dd20324329917f0a863d4414483ef053215de6368f708a8745fc88a918501da3dc414c83e50aed08ee2e684110ff618e42c691870ca645fc14f87a90f4e1e2c39787d9103e26843e1909122f6486c1f2968b1c4d000e31c9115230a000c8c1865d0b1608a411d80fb1ea209dc07a8e871ee10c5691489628477445400191830452) (q (ReplayFast.packedGroup 6 0xa6614c961e853b0fc481c42998382072c1278ae284fb1a5c38c4071ac3e072c03841878dc206143ff4071830e149404380710d2209f4265813f0a1225e4a12427d80e24a64b7583bd0d9d061e038818704fa12645a7427d80e2061ca45845109963edcc7d850d26de0e5409f827d16a628ac5718b5106e62d54a5c87f90f0a532213ec071030e522c22884cb1f6e63ec286936f04fa1264119833905324b22119c23314510a665708715074a33ca13ec071030e4ae4a4580fd1f6e6594195834b0c565d947ab911b04ee46420c3cb2b163609f414c8071053a071c0c3429d838e57344bf84cb0a3a4f947ad814931ae618214cc97f027e0a640e9427d84fa28a413e8763143e04fc5a68cf30c4a2b8213ec07131be0cba124c6891eb508d61f8911c84670c0c596418786725fca07dc13f163d01c6c6d8071037a1494038806101f60cacbb28327027e061c05e92992c3e03f409f872481f7636c07d852500e20184008813f2532587c28484e108c2119407f8e95042e319a07dd8db0a4a01c403080fb31ce004409f92992c3e1424270846108ca070407f8e95042e08cc52e4217aefe10420c3c01119f903ee3508071002204fc6db92992c3e118423284510382071c6d58dcb042e1ab414e867e80e304fc0388235171603ec28693b3146e2cec94c961f08ca11440e085d515de061cc6d8b5a830f0c0c19d864481f72dbcc6d8b890a062cec5c588e711ca2d6c07d8a37030e587c0e08aee846b636c0388a1f046a14349d9839525321d8c228824916be15dc13e8a3a84931d8c09f86a104922d4c5718b5114562d645aa829d82760bca124c421053d08d609f8071143e08d494c961f09821424217845108ca11840e382491a362cfc5c38b6b0aee409cb9a4249827e149412480c9074e0ddc30c42358b5208d2038c071164d03ee4bf85390a8a0122038d8db00e2287c09f92990a121144230846501f62d4c1b98b5916aa1cec5a840fba76603ea038ca1f00e24e742d44071943e08d4195976500e21544571407180e228ecbd28af280e314341ca807126d6122c2fa4071853a4dbc25084a3315601c211ac23516b91cc61938b888e5b05b4c544725a53261e434b81352dd63d8c7a494672ae91c66b1b87b08e171abc0a482fa8de75fbc5984071944228ecb6b82a100e228a207dc0fb04751b765c480111b9d1ab65bd80111b7d1a6e6e58011170919fe5ff801115e119de182870a8cc74e9c22244978b3644a21b9c49716b10a7e0088373053d196e3018607182118be372831e81f71b6c008862f01f62882317c33b315e032211ac23514710dde0d083768c4b004428d8b1e8c33004457388ef15d116c60088b168b5f2fcc0088ae48b1b35241858db4842f2adc55a8aab042e2ab22c4c61b080915e693f91b08013291c0048ab28aef2cfc1858a3a8a875d84578453797160cf4577452f8a96582a247c48f1a11138e37287f6888b11146bf44db867a2ef2222ce2917c110660578e6685e347ac1784411add6095412683bd0b2e47da1f5c01105222c221e3c353078e64f412743c7802214bc12742f985a60be21e1c61314610dde0088add162e23144648376874f004447088df167228d41bb8aec874b184c5a3429980222cac14c835b2d1a00444778b2086f30dd43f592c330210dde19d818709b21dca1b9c6a12e0621e440d934b16390dc600885ea86b7004458f42ffa6e2346a14ec01103820a7418898ab25462bca14fc01126e22e1a14ec011146a28ec14888b485330044592427d80224a8c2fa426f8eda316a124c6a100c22cbc515824916a5097e26d929e849f004456e42498ce62dd428195a28477004459540fb80221b6c07d98ae846b0c440088b8d15e204ecb9d423390c62e52104c011164d074e0088b2881f70cec56e40dd80222c62064c011144902ae0088af480bf004458e4055873a176a01dc3a7007501266e48011170500ee8be8ee5074a45da016c14b310100a61b883730f71001eca58f068007000c0039185002200b401d91150092086c123824523063ba432480550d8a3d4413b829f0f521e9c3a1874b18da3dc4b1d8029222a461413b98412f7a0e7411d4055a30a00ec0018049048e460c88a8649000e195402a836906c60cd4691996d038a03745e240558076000c02482472306461432a91150c920bfc0034049800600b44aa803b005a000c8c28055230e02ac13e8f510092445431f80070022017c8bd922f01920cd4cb68d23178a23b406ed3c115050326001802d00760d8c02a40aba22a001c008920f22f60a6402fc5730c7e09dc4b5923d053501268c29115230e18fc00380110caa19643fd80491dd20a6c3d487a70e5e207c22283e52cce1064cbe405592aa44540038011230a461c31f8d03230a44548c3863f000e004432a86590ff6327413e8f5105361ea43d3872f103e0124774844507ca196a024c3c700a900ee016803b0be2576201dc03b043642448c2911504ea15d40038003230e18fc02491830caa017c14580b90b12178c31f82750aea004414b923f1a461ea43d287a70a0e1e2c4158819103e26840f387530c32627425a92ce80bf000c84891850aea445413a803b230e18fc0248655194d012610d80fb222900ee8489185222a09d40168003009230ac145803b222a25548c3863f187100ee8c291150aea) (ReplayFast.packedGroup 6 0xb6c3904009993a13fc370813f30722034955959701724cfc08e86bd283219a40c28049039a202c3de8515032e00241d88b950ed22fcc988851917ea2fec1f783e908c638e40c340a38d7a09f40518b1a87ef1adc1a281eb244a53041529437327e227c0dbcc6d050d028e35e83430146055c27f983910162034955933f030a066c01887bd283219a4370813f056e06dc19a98bd0eba0c7a0dbc4ff2556131c243890e81471af413e80a3068a33aa051c6bd09fe0614c1c880d2556066c05c933f023a202c3de86e1283219a413e8343193a0fdc0a88c990762104405181b688235a8cc9f43f78d7a09f454d9839101a4aac99f811d09fe06140cd92c310161b8409f8343193a14541fb8c4f104a1da46b8928f1ae65c2c1f783e919e6061c2318e7a87ef13fc0c29839101a4aac0cd80b9267e047440587bd0dc2506433483b183d61ff21b6c36d08d2061a051c4f701450c8e4de8322874f117432c438189fe00e409f437789fe549c21d95a0868709f41a741978342065a173c32519510b7680e9009140208fc81942db89da1b64ca292b485a733cc0c286e126fa141ca93886f260a149c4d88d8a853f149c5a1427d80520c9429081c51162131cb8f8211185e212c14142518a1e6512014c02904a20c94584425184a200a44c18adc84a300a45128029165200a41288b271d261b84192823309fe09f409f835f0c0e2c644638b1f05a63faa128c04904a22e0c5bf952709fe4754b00427d89fe1b840c5813f265a00e419a829e84a31b8411984ff027e180c592423380922c8a014c325005229a41928029195609f4119832504a21f9440692c32556202c28a85070dc24cfcacb94650df2047433482db0172141c71f83a7030e0f541f48baf08ba23ea16dc325037e2e9a128c3250092260c5d842339d26141c1928049030608cc3f293c11016203419a92ab2a1e047449c8c9b0d621b841d882510d320e04307862719421cfc6a58ca284fb0c940148cab04fa0b7425c87e5101a4aac96182db128a250c6688bb51fca2aa499f9465198e047433483f685b70c9465587e5101e4c943f1880d255612e428386e128324cfc09f8669023a0b6c6538939056a2aa47f283f719410b76014823285b72eccb8a8baf0c5a143c38e8bac84fb0c940148cab195208cc3f2880d25564b0c40587bd2782543c08e83350306141c19286e128ca04fc6538c9b114619a43008321086a3282119c325194900a61198029150d08ce014823304fa0b6c16e83670686290216ece93037e294444481850dc20ddc9be8a4a85b709f416d8a8530720d9c19a879a85b70d7c7498a850dc2060c9be851706ee29f2119c02900922a0454286e10a0e04fc3018a82837b180c09fcdbb307100a6119813f00520d9c1a18bc8827f00a40de945f06cd00a60df8bc9064a0d7c14f813f19ee1adcb2282d30e421bb437782db04da03f407780cd01a200a49378c77041d0b6e16e82db05a2333a09fc1bd064a0d7c14f813f0e421adc67b413f8306140427684e104da02e409f42d38a1e0b4a119c23302b60b9c1b3834119e90b9e11982e702b60d7c0c28e930972259c35882511a2e24cc68e8627076233d2128c45d04a10b9e0ad80711a55056ec1c880d25864aac40587bd0a0e0c940c294190dc2565c99f86690df209c408e827706420a84173910b30b6056c7378ed88467126c11943a7a986574c23e4233874e01241198411068210860248cf088231174749825112be1ac2128c50f070a1a6412895cf08f10e9e2838049074e02e4acb877b10e2369469143a7874e3c2c2088cdb04ee40e2208c325053e0f1e01c9038874f1b84192835f074e180c6cb886f0ef2565c14f912704d243b21d3c0491a450b4e1c2869908f21204169937e874b475c45b438189860e021bbc6e1030a141cc1c941910162034334850f0f7a4aac9619597267e1be408e827109020c7c1c283350d6109f60248a8084df143cc1f42338092345210bc71d02b64d0c95341bd8092349a09fd5650335048e7a4910b04ee45b2038d5330fc90126c6d80490466085a024c2170a1a4ecc10b850d009201c40de8011027e0e5494c961f08a2070413e85791a6e09bc2828d7b00222a6c25f812333522f8213ec12100224d5cbec83350c1e072413e8505004e5d042d7890317ed09f60088aab1b6a2fd425f858d304509be0088d72842f0cbc0dec071252e01240de8071027e142413e876300921af4b0f9299085e142409f84e109820e940c18011043e071c1ca845101fe085c2ee826f074e0ddcc008e951d363a6462e43778d7a17745588da718c261bc1bb43a78d362ad46d586ad18ca12fc09d83130edd09be555826f1b410e963b18049002204fc28484e1143e4ecc5fd85092c3e4a6435e8a47072a03fc2d782170b4e2e542ee8377862666ca1a7c26506610bce2da946a8093636c179804904673c240384049963601c43b182f30a1a0e5468593b3009204fc1bb8233069d0dde09098dd26ae0cd456e8b25164e14341ca93b308420d5c3e59299098258dc3d8842f0cd21b8c379434f99e62d0c77a8b4a85e70124197429995ba406451242359e7608d48934049ac3e01c47f6804884fb1b9c1ca827c81f70a4403a4049869e071c0e5876305320bcc0d080fb16360f1c024851b146d0bce5c48b5d2f4a28e214fd63b0be5))) (q (ReplayFast.packedGroup 6 0x631453e849b08ba618a0aed55515b900a602480291a4e05740048049005234a20aec029037a05fc0148049064a070c60c8ccd16fa0cf416f8ac5078a37bcbab815d10ee094496181b4878b01240e1802902fe0b7c2558ac485bf01245be85071832062c19e8325199a572443a88630efe04746f792ab321a612c6f241c3864a05fc0148049038507de5f495c91541070e5918507194a3694433941b178506f6024875e836b41746f2417f805208cc02480291f86070a0b8c35900f71f1c75f91fb25a6136426b96d2805300a403d83b9165101ee014800900f605fc0b88dff1bfa04cc0da417182e200a472e41b5838a648cbd983f3276905fe255807a82e30a9c03dc0291a5a00a40048d35005205c403d817f0e62150c51c417fa7da2f220b8c00900f600a41928cab0a4605c45c68dff15ae14040c28833101a203c0df92ab10361f8c45b81991bda0474316826f1bc61da422185a7192e367ca2d902d2066054419f81f709420f120b8cb290dca002454387e510164b4c67b8d31293e634c0b8407b8052637c67b402980f601d40bf807b037a00a419281b504fa1b6c27f955508f2307c09f92b504a2196a0dac4a305bd05fe03d8075064a01ec0de802909fe5554c6f817f183e11e4576815b149d05fe03d8325194e00a419f8151037a01ec19298df0db613fc0bf84b9303a20349619347037e06d4b83803882ff0cfcb2284ff115e2b3409f92b502fe105c1d4c1bf0751128e1af8f5b05aa3a3216fd2b105be3d6a24dc33f01a239fa03dc02931be06f427f807b05cf00440bbd431164d01ee014807b05a605da13ec1bb282505de03d81bd0db600a427f80092aaa05dc5fe84b729224ad4554825109d105de36d8d0529224ad419a994503724b8a03dc1bd02ee0c9403d86db09fe2a1409f860314d101ee0de84ff0972607440692c3268e17e42ff952710164b4c9559455064a1b6c15b82e70cd6527c308807b161105de53c8331037a13fc25c981d101a4b0c9a385f90bfe202c969880f0fc64aac3de94550db60adc0bb866b293e184458d807b8f7a12e427f851506da061424388a30642047c0ea807a82ef12e4a2a866915522d6c6da8185090e18b428780d3023a36a4c1683b11b7a05dc63141bd837a00a40048b8704fa126cb348ad0893700240de8b8704fa00446e683250932334a13ec009037a00446e6832519a600a46fd815b05a62b420dec009047609f40de4469962a111c539427db1be00a20dec029001206f413e833105a70714a09427d837a0c9413e8dd0837b1b8427f82d3064a11a453981bd15a911a625c8aa928aa6074406880f25861f8c992952719aa2c5466484870c5a143c38e8cc085a72d7c6e88ab7096e1f94a0c8aa9090e203c6dc87e3264a18b4287871d1b5900a66798029001208ec370833908d20b4c27f955500222b8446788d131f228a2234c4ff097260745b3930d101a4b4c96199a50e250b4e16984ff06ef55540088ae085a70ce43708011169662bc37b8a28853f580440692ab0e4d00a601482d3093633cc14f8325095613fc234952710de4c141bb849faaaa2b821bbd3ed0fca291214fccf309560c9427f849f14522c3425c952715520ddc4378b45168e4c1407391d1053d127e24f807114ed127e1928a6d09721a442438aa9073232d224dc00919e60c942558b4f088e2a9a24cc1850dc212e49be9455090e3c446f4448b823a121eab6981c888f061427f84b900e21f945549455101a332433492ab0732066221acbe127da2d02169c02919e62d0416984ab15350b4e0c284ff09721f94554880d1ae64aac9dc990c805300a4004843505a611142238cf288f32c449f68bb2888f12dc19286e109fe2aa423483772a4e219c43792d3260a5d5ca4f852717ca2f9c307844717c511a658693ed175511165f693ed16950b4e19282d3096e2d3c16d8cb885a72e2c66a8dfb00e20b4c56a4435801200a42228d7f292235ea187c1cd205100a60148fc30dee2a6a153c14503764dca13ec4b7155236e425b86e104a21042014c02919e601c458c402999d60c9464d4009801201940144009801212ac014801104fa2ca406480110972607440591fb25ee2b7213ec02906a60cc4004827d02a232643558521076e53041688151068a07dcbe694c1054e0a94b2286ab056a1794a1b85c924564c6c75e94ba84fb03740144009805200440048b2680530c3c13e84ab0051106e3cd95f8805300a4187441189fe311a1fbc6b70b6e4e94b6d43b7898a280a187d297061d0d0e15a922a86471a447ac430f80123412014d29700510b6eafc880d2586549c67941d9856a4c6a051c4c527c24142046c6e1030a1f94405880d0f7a4aac961933f2b2e519408e80b90cd21ff2032c0490e710026032804900121ce2032c0490d7a09f4680800980ca00240e940658d7a09f4683800980ca002427f86bd04fa02340088b1915ba2254099830f021a2bd2046c01106462b72032c009002213fcc1c880d2586028c9768669119a037464c83452c8a1adc0a28521098e656450183b7041a0d1495082a70d6e051429084c7093e5abcb96808d2976019420d96108147002435e827d0662037464c82b503b21adc0a880110a420fdc50184c3144a004427f8af50ed22c72004c6bd04fa2c6c05186bd04fa0d0cc1c800902ae1e6c19a84910d6e) (q (ReplayFast.packedGroup 6 0x2417242e380120ba216fc00905c50b56004833285a3002419642ab80120cba153c00924750a664ae813684fb09947e6426f8a46556212fc4a70fb509464798810849f0d044a4423b8ac20aaa107c2b71ef5077e2848f2483a71b843f2880d2556202c3de8009030a61b499f80b9023a17820bbc6db001206140bb98bc833b002408e869105d105de94f831f054219a412b819c825f0024cb740fb86ca002602480fb00120c9c3af411b81665a4207dc009273a046c06e80fb001204bc08d801128563a4c0bb8a25164e5e9456e412f80124e7408d8011025e074c107880b102e4b4c3e8970303be0d5a107c4b70236004429584d7041e62bc595420f8192046a0e9c1d30412046a0efc3111475074e004811b31be03ec00886f1337a233c7fa412f86e2046a07dc12f01f505c619d817081f7046c0088b1900120c9c0e9832b023603ec00898df053208220e9c1d30d6e0024193832b023605441a2939f05f2082492480fb0022077c3e7930500ea19b458e41df802232441ae41d380120c9c195811b01f600440e98b2731be03720e9c0110bd60d64c3d8b2a81f7004407d83eb1621046e004811b064e2c6a0bbc009064e1a2c35583f72ff9046e08d812fa73a002208dc11b00120c9c7f68d08823706140bb850100120c9c1958c9d025e29e43f2880d255622dc0cd81990172047400486971cfa0dbc28883271a0a33ac67e92d50d0a11743d68c5904de0e1c19a878307ba046c107417780120c9c03a8177030a14040048327025e29e43f2880d2556066408e85110d2e39f41ba880f1a0a110c99287e30e3a54420bbc1850a0200241938a790fca20349558199023a492467d412f80120c9c280818514f21f9440692ab279a0662014c6e705e5002601480491a4e002409780291a6901ee19d807a825f05dc09780291cb9070e0e2880502ff0d447bb412f805205fc6be82a7025d05fe0148d0704fa04ba0bbc01100522ca2097c02903a604bc0148cf6825f00a4c6f81771a0e00a409786a1150e5cfc5e4412f80520c94655812f150e2ca43f283a51a3104be19f96450a1e04bc15a83a882ef00a4698408d897e0c4cbd44029811a012400480291a51056e069845d0f0500a6014815a825f04d4257838726fe0b54240402980520a9c00481c528260d441b34029825e00a40468009009232dc0248d2528fe21f454098c1178504be04688bb0841035e6bb8011169100a6014808d046500a606b80290386056a06bc15b025e141c19e941b0ee2219cacb934704ee035a0adc08d037904be024808d04ca0cc47e18bc281af336c88d408d811a002411d800901ae3424046c4ff02b6004419c9555025e0234a488aee811b04bc04684ff06ee056a046d669011904be097815b002213fc0bb412f811a056c0a281b9112263cc974812f09a6535c0a2801125be01f4420415b81ae13fc0ad817f2aaa2b8a0bfc0d702b600240bf808d01ae056c46a88d331f1056e06b805b02b6077c5fe84db2921077e046815b01ae59a421a415b8dee023627f8009011a077c0ad801114762bccc22960082b700240ad81df811a13fcaaa824f09fe035c04695551779023604681df001208ea0efc009011a056e06b8d08811b023427f82e701ae0234004815b02ff2d6c2fb949082b700a406b81df011a29e425c9455303a202c3de866902b61b8415b818530da121c05c811d076213fc25c981d10164b4c682817f2942118c3c0417f9a0a49dc3b48cfa811b056c37084ff005218e40468011067225dc9638e5b02fe4d1c2b8825109720c34c0e935110161a9435392d30e26178c46488c518e5094600882b7145200444408885258e13fc0bf93470ae2396c35e86390d5e4b5c51684b5303a4d44405880f092a1a9435392d30fc61c4c2f1825f100610f43dd8829062e15ac11e83ae811b1af406b86e109fe145401482b714f212e4a2a981d0cd2202c40692d325864d1c2b8808d168226644ce986d090e0474262990d08fa35cc27585fb07d2061c246846b0e1e19e43078849112e201c30b8d74811b035c0ef8a7901ae2c6c3578151006e02340f582d1076e0bea0efc33101af056c192800903be06fc06b41c3864a637c0e140d782b60c9400480d703bf32b427f9555174d035e0ad80d7064a002465640d78052056c0ef83250c72326c19286e109fe012419f92e52ce6634c73f92e30302035c09a9835195212dc1288529075a24ec49b8ca31016203430a84130c2e506409f87ef28e619ac3ca4251a5ca13d419f92e31cfe634c217873f0936618a0efc319064a070e34884c529ea1b3c42581de82b70994198815b038a070a0f4c2130505070e0e1800906ce40141a841c3a826056a0ddc6430f82591a0dac1bb2009057621b920d2616511a0adc34f09fe1b840ae8009036a12e4c0e880d25861be4208857110161ef4595818530da121c138811f0642197c15b815b0cf21b5c3da8798836b0024544815d84ca0574198417f90ce38b4437415d89fe05747e1849f0dc2016c0c2817f09724df4208848717ca19a41cc815b088905fe02d8a4482bb057427f9555036a2b720aec029037e070c0bf84ff02b9070e0bf81b5b1be016c520815b178d05fe0bf833f31be0994370899707022c9a0bfc33f04ca265c0bf84ff0fca00e40f4417fa5ca13d419f92e32c8a0ad41d4900d14f6) (ReplayFast.packedGroup 6 0x1c441618ce4830f2b3474b8d64815b001c03881851a622b0c3708d0f030e1b841f285011a1e12d4afc84871016203408e87bd25564b0c172959714de1be2038d29720de04847be86ab00e25b8c95b96a1068a143c2908cbf066a539c74f80ad0327071441089d902e902b633487291d3e143c1a280a31226071441084a50d0e04948929241032602b478040a3868a1404a328beb10de4c142938be3319e30bc0ff81e880e34a5c837833502423df403893c1150e4f045618621023a4c1c3348c7480e34a5c0908f7d068a028c1f44007800e01c40e184c703a637fc50c84a51bc212d4081d4550206121a0e9c00700e2070c509850f068a4fb448881c517da05243d692108387001c0388639038637fc56a8e97053635b20e1c00700e2069e1a2863927da30945288e9705362f6a038c345038601c412e81a715ae4f0474b833505e635ba038c34503864fb403841878cd212d42084071868a01c41f498df17dd01c61a280710147083c5224071898a0d142809587268219a4a32886f260a1f944218a48800f140400380711bfe37ec5618de1096a149c221848728aa202c40688a1023a19a43de92ab2586180c989871119aa131c1618ad503a635b2038c00727da0eba003c501068a001c038829f0146143cc458e9f063a2874252818708410c76287988b1d3e2b0c0c38ac3068e04749838669063a51521a3c487063b12d46c24187838a061c9ba833513b1028e2878c231852245c06981c5094a303425a85270886203440792c30fc660b49768c170cd20e3482880a306ea51e43b2429f80e234d40d3cac3041e2aec25a81a684bb0d14614820f14a901c69f68070830f071426286af0292588c7469375022a49c493289da80e33a7c262850f068a01c4c45872904ba244c5f784a50d5e0524b118187174509761a2829f038a097214fc68f17750976394850f31163a7c262834504ba33cc49686af0292061c5cf425d868a1404262825d096a149c221880d101e4b0c3f192ed0cd241441ba8bbb0d5e50a4a8d425d8e52143cc458e9f098a2f8c35781492c462e5c0c3c1ff1c060d1c4bd8e1680e30d145e483450a0201c41d48ac3041e290c52484b50a4e121ca2a880b101a0b0c0c3420f8972069e2438f1128a901c61a28691321a4c4408e8487096a12e45244007834e01c416a84c5068a14940038cab19a6097423489f3038a083cb118cb8800f069c03882d504ba0a7c0038ac30835001e287831d0e521314c0c8a1d1ade07147308125041e42a40038f010256106220dc41b1ad20714496820e88371404a93886f260a149c689429f84ba0a7c5618348853f0a7c6fe841b15ae35bc221998a853f0a7c24c8ad0853f1404a93844710de617455d425d8a02655c348990d053e4c4408e8ad7157612d42434071868a14046118c29122e2edca93807110de295498284a50a4e30320d3d3ed034d05660ac87e4834f0d145d38435088a07141a28bc9086a2ee422282d50a02069c095825d0cd24bb44379305178a2eec29383a484bb143c18e95a90566156c12e98ac834f143c18e82d5068a4c1c94793750cd20d44ad98fc1034d11161a283a907d201c45204435b2ae643408e93ed086a1dec4524435868a205c2d94421a7da367a20dd3ed1bc5105e6ef885b1bc50c369388f5a834f0d142808bd917ba2ea4bf28bd0832b07140c19923061a047419a86cb032a069a209d3ed2782106c56b43f7ad561f4c0ba43eb954a4e1c6a143e9868a294c74b8bdc85ef0bdc6cd43e1868a2f221e2c33506824f0420d8aa487630b1c7ba43af868a2f1a0fac1f515310ea61a288dc874b1a3c5df4399887a59e21c3c1452a2d0e06220843b138612946d74345868a009c0a281b925be06d4008899f133648421a2c027036a05140088381098e04ac1c383450d6e5b046198872870f131c21689532df10e0601381b926e90dde0ee81d705bd05e6b21900e80fb01f4263921102f215642b1839b0d763a9200bc00b002e0a620dac1b5004d0dc605a84f886df46dc15943598cd24a4a195c151067e148c26286af29f2097e1db82fc830f1ef495592c30e21052ec2f937a80d7114c0c384ad029601aa0c3c0e725be3bca013c027030e097c0088e9719b1097e0088a79030f061c01388bb1d2e335a0c3c8bb14ed056e262815b074e3a7c287825f23ba1a02097c0111af5009e013809f80122622013c2b7001204bc1ac80270fca203496192ab10161ef425c82650a0214540088d070dc261b4243946500621be4744811f030e027c1f480c312b60caa1b3d21b05150d9674483e9030d0d7625a848a86b3009c008812f193a002428087e5101a4aac4c0911504ee4612013c12f004d0d5e15a812c86730be469a4333a84e455214dc0090a021b843f2880d25861be4955880b0f7a12e4243811d082219a4c3681850a2a004417282a1064209c404e99b71c0e0fa420581870f4a0a6c73243318dc2525443b8177a5561efc9618176865f0a84172432dab2e02e4bbe432b830a565c37083e106410c9e98d96e70be20a120c3c507030d04fe27f813e864b131c396431f8c72123a18ac22906290c6610d871a806709a4019425184ee094218bc00928d90c46ba88578831300240c440878012021a0d9c04903650c36004836085f30024bac42f380120d8a174d39d18950b9e004926685cb))))) (q (q (q (ReplayFast.packedGroup 6 0xd04b22805b00e220cc40692ab116e32ac00480071a5a0ad40288c3d03d6026caed4051856a591435b8833101e206c2808769135a55244498d110cd2047402883171a3e13b405d88ac815b5584209408b80b6001c68c407180ae34c402dc08b00b60d1403895bd1771022e02d800700e20024c1c880d2556565c28a880b0dc204fc1b2810e80e3016c1a28057178d0146baf91eb05e2054c096808b0706033c028405b815a055402b800700b601c467a805b80b612dc243811d038a4dd202dc05b0dc2060c83f8deb26fa335400f81c51bc20d749ba40ad815a055402b8071030635040ac8aa2815b016c0aa805720fe02b4ade81f4815b1ddc56a40a38a4a000a04dc54b0aa60c9a02bc34501362f2404d80ad252e0484a73860f0d56001c0518e932a16056c02b92d702c227c20adc0ad252e048404d906f066a3df428098572a761dfc099d2ab07d5028e04d80ad252e41bc19a81211efa001c05196e31d9a4adc0c940a3a7821404c2b8acf157e0eeca9d409b815a001c94b81211efa1aac1a2813301365a84b718ecd0cd24adc0518e9311ee015a051c0a30262414a04dc1330dc24a5c09094e70c1e3df435583450136542c0ad8a45030a0d142808e970fca57bc5ea8d4b1015056e1a287571495026e1d483450136412c3ab4133a52e41bc19a84c52ae25194a2a853510cd036637a8669023a0de423f40ad81b24fb40568d3481b30f84056c0d9000e04cc0ad8639015a24b40e282dd185d02b69f68525015a3c5a0adc00701b204cc9f68d8d209633ca099d3ed0dc2061426285010a2a04ccac393410cd2519448c945510de120c25a93051002375c1f3852c82674fb40ad815f02660594825868f038a058c6ee41658d1e07146eb816386ba4ac20afc4b91d2e35a45548d5a82b74fb43708185098a1a44b348323026612e43f2986d090e202c05c811d033a1ef423f82e5009e52dcb80920e82672b448258ac0821f0d145e040d9800e0d1406c8155021e04cc0bf8a4482670d1474b8bcc821f13141a29587268219a4a32886f260a1f94087811f838a2012087ca4b0732292206cc0d9068a2f14087811f1d2e026c1a28133096a2aa45e04133868a0e9208fc34517a62f6455484b509722f345e8868f1485043ec6f80d9868a2eea04dc3451496412c5274071ab7a335a02bc0212d4100de069845d142a0e9c0b29867245e06da018c34120dd008e22e800901a600dcbc28a1b142a1d1c0ad81eb0cba330c1be9890800f001c35e8023098e12dc2878501030a015c9f695f90206203495581c50062117402c8d9f25fe066c08e80b9324611ec818985880b307147614031896e57e440787e31036203495584c702064fb435e850100b200c40388cf31b06169c22192ff023a516a038c1c52c46061c64b877d1add01660e284b72bf2203c3f1881b101647ec35e850f269a04cc0ca9413204619a494782f719e601b43618d8308864d0a02bc3451792008c2638007096e040a018d3112f6a1292011c0711d2e008c01893ed19ce0ce467b403187c2008e03887e5101e4c9440692c32556202c3de91fb260a3a5c0c280230c72001c25b83e50a021454370941930da121c1b6813f0ce219ac018811f021e4fb409d948914b2026c19081d505461ecc3da87330e9e1cd43e297bd01b2014c02c80570a8217f40b185470d7e1b042c7410f800e12dc0388487023a143ca0c866909020e14c3680b926b2008c224811f0cd619c428a87e5101614041b68ac31d2e0f941a281ab0542043c1728bcc821f075415082a30f6a0b9447e8bd117aa3fac21b8bdf08460eb2038ca87000e12dc1f286e12bf256f4a0c8487027e203433592ab021e565a011c07103a63a5c67b8ce70046074c03893c1066a04ec00384b72bf2203c99281c309864a3c1be931108ae04740af41c3800e34b425b95f9101e4c943f1880d2556143c2808d110386543a0e9ca8700e3008c00384b72bf2202c8fd880d25864aac3de818500e20f943709597020656f4a0c8487027e00c41e2866b021e522408f8a5906420a8415187b30e9e5ef49bf82da821f00c4370880d25864aac40587bd030a29640878320804701c400383450046294c1f48bef068a3084287834103a6130c947837d2622115c08e82d911264e14af98ba283a720cc40793250fc620349558345184206142808c0b0332070e22185a718aa12dc10b4023800e12dc287834503860ea441995bd1586008ca0c41c3800e12dc1f29419090e19a408e832f035706142808833101a4aac0cd92c310161ef43708a65027d01c600384b700e24fb4afc880f1a6a4c943f184b70a1e1b84ade92b51586121c0aa8a991ad21c746ab4071800e0d14280807107d230a496a833505e501c637084b70a1e0d140aa83a9106656f495a8ac30047121c4078a4317a21f8c992871c800f0d140038071004605540908f7d19e9055629280ad8012000a011c6ab252e3a4c090950b1efa006439496a12dc6589cbb581aa803319bc31186ab1d3e148428780ad0032008c69d8155251e0e6c20e40ad8cde131401096150ed501c60038071015a131c0e181871b35070e2638ac3020612d46c081878a4205247c386b72c46280a0afc15f05b201b4a2e40ad800e01c4056818703862b4c74b8d6a83872b0c6878501096a149c2439455101620343de92ab2586) (q (ReplayFast.packedGroup 6 0x55200fc01b0026001c00c81c5011e1d94a7d801f311a1b1c04481cb012e2e245b48b7111d612dc35084fd087a57fc1c38af0812f006449f801b002600640e2808f0eca53ec363801f000e0224468809700320714047988d070e2b8204bc1cb0db613fc19e80968113006c00c81c5011e1d94c4686c73246148474988b102420da438f814101121fb43b5847508de04ac73084df2cf602c204bcb4b16862d1425b95d72e9100de6628be880330064c6d8097118600dc0308b36806f006c04b98db0032230c45d8cb701d6004c01b8c8b14c605fc57f40378032025c4618061003600dc04b9587118603ac00c98db14662bac5c08b65060e04ec25e806f1d61025e00c8071b1b633c200cc01b0026001c7e1801b00262ca400c84ff027e13fc00c80eb144a025c1838070812f2b64aaa8b0680e3006c01b8b190d5e0d6427f9587003203ac0388a2115ca12e4976806f1d0221bc77084c5260a4cd41cc9621012e2b9c21794ac80e313fcaaa81c28033006c0098007165200dc00d8013049e30bc3378e57032a168c35592d70c4e001c07584ff0032289c5988b3500de057200cc01b006e19bc009824f185e395c0ca86530c3e001c35580eb06b205840388187032600620b0c3071451006600d86ab25ae19bc3138013000e260c7498071202a00640108b6111b103ae00d8037038a058440280eb185d00de0db81a700c200da0dbc1a731b6093c67841a7806e006c0098006806f636c01b41598292398c17a4037806e2c8a03ecb7f097e12ec519801f16c901c68579109043a089c11490851dbe61f48b3403780e2101c00d801300fa00dc59481a702be04cc0ac415f946e14dc1bf8aee82b306dc14d40718036004c03e803700e22ca203ec01b049e30bc0ac821722a900de00d8013038a007c119807d0292131c9ba8e610256137419a803702bd04ce7058b2a80fb08cc00f81c50036131c03e95a503ee0d4203ec4c7003e071400d801311a204cc291806b028a535c948807c826730bc0ac813284673fcc4618c2f02b2006c10bc63901d60a9c13d922f1e92435c8b6820f908a45720fbc06b028a10b4a6b92df00f9057e0e586e5164e525443e930502be2cf459883991665057e372815f036e2c120afc4b70612057c57e85ad16d1072e5c68b3f17162dac5b984ff26f647541cc4159965a0c245a5401b80360564b7a820e82b3006c0e581f702b234920dac9e3323105660fb801b039606d40ac83291a52085ccb78bc2842f5d84540420f841e07dc03081b5836a006a107c1f700362c8c0e5c1cb2d9907de00d85250652000a0dac3290eb5066e280890b15a25fac533417d82763a748e04159b10e006e0ac801b05b2021c080815982fa22ec0ac417d8036001c02c4165b2da05920acc17d02b206d458c415982b205f600d82d90092021c5a44159800e2d3400d800702a5052e0038b188037006c16c80491a4e083c00dc2d9001241fc00d410184660b6200dc01b05b20024090804902021aac83795d1066a052c5a4835928ca219c8fd81f68297001c14f410185b200240248cf1000e066a075c2831c223a5200dc2d9001204840e2801b29ce134c76696a12dc64c747308599104205d40be84ad028611dc075924102c21c141e5844f050e049c318855f286d03ae2698e610092174c72982812f62042c0808467208a03aa00dc8b1003e071416c80090296648c047979905ba0a04065957d0036005a0a5c01f05b2002402485dd185e052c0ac910b22d208a4120821682970b640048007164e052c13142dd803e07140048121011e3c043b2871f033e47c495b825285b7060ca6895c882ef0cf4a6481770efd0b661b481cb0005016602c8e048547524451d837f15e50a7e514837f15c10a6e56f8b370cca2cfa131c0071659052e5a68cf3168613fc0a5425f8a22581a12ec4c7245e58acbb583d2845f58acb04828a84430bbc501421986164d9210bd0b11c223b820acc1591b21083e0038b2883eb139413141d58c8e443a0e9c5bd2719070e51d84b928a906deba6906c834f069c5c54071969e2c9c58b9839101e28a440d807083571314a7c41a7ab7a2cfa0cec2e3022a0b7a0cdc15516590656367822f0fa608e20c9c00906be41ba0c3c5c12bb505fe6628b9c82cb021c1b041639596056c564416189a60fdc36786d130fa1d920afc30926c9056e283833082b30c2469e415596922d2cade8b4c82a72b8427f9555169d04fe59f955515bd04ce5a48b4b096e575c0998869169904ce59f8adf2f262cc2096c6890e05043e1a2806081772ca458b95bd164d026e2138429072e4a22045c09b0116088410c40ad8a4a018204dc08b1d820874764408b9db2088483540718d422dd202dcc89068a2c0a02cc4ff1651015e357825e80a312e409d942f2c01001e02d83e100b633dc02d800700e241fc280808b10b637b425b805100ae016434792ab082e203496c408b80e241fc02d805727da37fa038c05100123fca028c05b00ae0144038907f1fd21404099880c80e34fb41a4405180b633dc028805b05f2140442d8d3480a3016c02b8d9b00ae016c02882f9034e37fa028c05100b633da028c34500b62f2402b805b00e2140442d8051098e1a3cb1181c50bba061c6fe83f320650146028807100b62a1c09d956f19cd01460048071096e016c04580ad150e) (ReplayFast.packedGroup 6 0xaec4da415d803227bc16a415b80924bd20acc4b9060659aa0aacfdf201e0b0481e415382a600444634153827e254a075c1db03ae5e14075414b850a62b405d413f829604fc00c80bb081e075c0ee81db04fa52ac7d582b90cf659420a5c13f0283006416a413f803202ec0ed81d7315904d627695fc82673ed4885401783922c5a00ac1c50032648c0478015026655f4baa935e802b0ad400a80168267094c9bb824c824f0cd439086b70921047e00c81bb017503ee4658289017503ae78a80ba80f701ec68640bb8176326a074c33d09c6525a05dcb09002232740038ca4815f08b438640298d6e0524b6d8028805f35341848c5e805327a400f86e70a22131cb5786b70a424a1ca2b938123ba18a40148c710eb100a637385110d6e515c4f4801f28724e0438086690a4247740c08721066a4a1c12480b1273a00a458d8add005e2dfc33b8b36805f129458f84fd10d62c9c8d98b1680531b9c28886b728ae27a426396af003e50e401493810e0219a429086290e420cd49438249016202bc0a480bb0bae280c9ce80e9002234049ce851104ba00442638621023a11ecb7d83b3070200bc61840e980222fe45e78bf717fa2e54280843b096e2a3205dc0110d6e515c4f484c72d5e007ca1c86e7270218a43079287049202c41c5810d023a129405d8bf917ee2fd45fe94d529b220ca05dc0110e420cd43108d0081631b9c28880490e0d02be4f4801f005250e403a40298dce50e4a1580290c3e4e02055c16d2049028e06683df0bd1025e5ca801115b101c63209129234619348cf401f8292131c9ce8511003e167c2ce820d0b2e09747268070811302ac61840718caa30d200fc07102921ae42aa939d05fa0becbc6937506be385403886b9029215549ce82fb2f1a4d8437e82b3003a131c288847b0aa6007ca1995ad216e16941fd8089012e3b5c12e40978aa65eaa044c51105d22a4421240718d7215542a98149098e4e7403882e901120bec04b95ad124a4654c5640978292131c0448e411c9230ac047824c81133a2c2cf40718a2201c4278870680e3154caed84c70292167cad6939d0a2201c412e4081868a1d7a038c08f04a500be3468ef0803f14440a4802e80370ec47bc4007800e50e400d88bb003e500c49f8071004a0d8c19a8089012d01c600d8081127e0da40c48009003201c473883c6812f2a249e08bca811314049f68cba80e30064b418267059e096a00fc00728722cac038801b127e22ec00f8adc810322ec00c800728722c245d393ed195901c60039403164d006e00d81bf067e03ec4c9401faec2289200dc0a3000e50e400d94030012006400f8051a41e596c4908e7c803f27dc0128019003e30ac58a8adb16260cf4a25830918d25b5ca5882c11fa9007e4fb8025203a3f7c0f082b9160e5b5c56c401b800e004c00c8009000e14443ef9403004a50e400d801f03763a44133401f8a0214944f98c2b003e01440388fd5101a0b2cab4401b8032002400385110fbe500c0129375023a006c19a86210d1e17742ef91692246426c1188b8e8037001c01284c72a364dd40958149001202040ac4007800e006a03ec1e115e901c6615805100e2203c40d807c8037006c594407d896e55440cd4071868a29c430e8bb4806f0b1c81e402f898e00da00dc07100121bec03882f9003600bc169815f02660a8a038c6f1000e006c05d406b815e507202cd46108ba229c32e85c52aa5015e13890ca80a31f944198a70806316048fc401faf5e5dec658401b80360cac01786af00364a4c33498df098a53e483f9587023e007c27f84110db628ec5798b3f160e2dac183806f00a1007e25c84b51459006e00d8031005e007a01bc1312ffd00be3788006803f2c9400f802f0c062cac27f934710de4c14293868f163900be00c8b08803f2c9400c8b090c062cac27f934710de4c14b008a2480371314357869106460ddc00d8523067e0544cc798cb05fa12c4152806900ae00bc45c82e3026a03a200dc6f1000e4a5c02c4019806e006c00998db1a4e006403898df0036004cc6d8019006e01c4461806b11b6141c65b801f00fa02240ad817718350226c6d8019001230746fb955d22aa1dfc18992ab065a323203ec163158d01c601b807080d7040401bc019001200dc0df898301f606d201bc01b0026001c00d80131652006403598df006d01ae035801b0026001c578818b1712006403e88c3171a1a8419e817d05a628e203ec06b0036004c0038b4c80d7006c0098007006e230c035815f00fa382ca48407d8036004c4618007165501ae01b82d3003100de00f801b0026001c00c800906c60cd414f401f91da006600f98db19c2006400f98db0036004c69340198032260c00f80610201006600f801931b6006c035808900fa06ac24e8037169101f6044806b003e636c04b806131b62dfc03e8aeb067a086204bcb81183a661c6fb4089803e636c4618cf080d701acc6d801f150101ae00c8089003e636c030893f1691007e00d8013000e2c5c00d8013000e2ca400f801b003206ac04b80190036007c2e79739002628140038153037e01ac1b481272e9609ec14099670caa18dc2f78e5901ea067cb6740978032006c00f85cf2e7253d4010ce930041007e00d8013000e007c04b80b11176006c009814a816356f40af40978036004c00398db1186))) (q (ReplayFast.packedGroup 6 0xe34b8b8059ad022d6a009c023002a009c1a2809f00264e8414081d7005a1a245ad4013850201f40eb86e90dd61e5c2c3922f005a03ec5ad86fd06861314009402d896e2d7c028837316aa527c21d887b10fa1fd4982852909aa0654b7e8b50804f008c013828103d61c0c02886330d2e043c2d040278a260a1c0048282802b008c0168633037e00540d080510202009c2cd903a805b06fc011844b01ce0f6c54b95f5013600b405b829f095a2a7a011c45d00b2017403e810500d6017413e8023245d01ae125865c80bb117402e806b114e1e74083406b80ba075c22e80a300b204f40db80df01f201ac07685870212038c09f410980ba03b4083c2e704f103b622e805d00b204f403581d7014606dc06f80f90a26473c200813507ba03b438494df001208042a485810c6e0a32076c1d7050a070c071c5b903960a32035c5130462077415381352e8d017602c845d03ae01ac0df802d020e042402e80df88ba01640eb80de80d70d3c03589571c0102de0668191016d037e06f81af046213ba02ec05d03ed01ae22e8059027a075c07680df037e01aa06fc45d020e033406f406b88ba075c02c813d01da01ac0718125019a037c0e08b23165213fc58d8b2b28622c9c2e78656824b117402c8124827b011c020810481c7117402c80e3019a0496082825b0cad03b60ee85810cad038e22e81d700b2037c0e0808081bf00b4156406b88ba196403581d701a206d4066861f03a20d3c700406b88ba01ac11688fa80d7117402c8107037e0d3c07d40598a1e0164035829b04fa01f41ee922f001260ec07d406b80b201ac007845d03ba160432e406b88ba075c07181f701be2744027840480b3037c071845d03ae01644e8804f033501660eb845d00b2195c2dc858100d60ad41ee811f04960afc10d80df01c6003c100807d051606e40d68263003213cc31c946b0d0608ec05a8311021e17dc8699159220239547a2406b81c6037c0f081f103ae27440c7852300d6078400480fb01de04f202cc2bf01ce037c071845d03ae0a8c02c800903c207cc0f8824f13a203ec07681cb0c6e047c09281d903460aa41528666839716e4bd0405988ba330c22e82a300b205f407381d70c6e19740e5987d035a0a2a131c2630583006415542bf88ba659a15ac45d053609e420042a381be038c2f785ed05450a9617082d728e10a8e29195dd053f075c4e881f7009e100a132cf411dfe0b0c7b14075861a4c0a028c07500a2001c679408784ca021a035c26500d502ee2e380ba845f08bc05d405984ca016214dc6510175008e01180ba8033006405d429986ce02ea147c26509cd0a2e36380ba8513099463c426184ca0982143c265073d0a16132914e850709947384281924602ea13fc865017509f650a80ba84f70994ca0427984ca5182139c2652aa5099e13295b484c740dc05d4189831202ea12fd6b70175096e1328e6e84a30994735424f84ca526a124c2652955090613295b684670994945423184ca483a116c2652415089e1329206843309948f141ed83da02ea100c265040107f614080ba83df09fc05d41eb84f602ea0f0c1eb0175077613281fc81ab099406a41a7851602ea0cfc287017505f60f780ba82a3099416840cb819602ea067c0cf017504b6024812c81a70544a19407d81a602ea028d8db1a45004e0ee86d280170024012805100fa002c00c80bb081e012400a801302fa067c03e801302fa069a0cfcc5117262be462b8a5b0a023fe20bec025003202ec20781e11fa60a3c6794087a41e59640cf407d804a006405d840f0012014483f8007003202ec043807d1fbd014600c80bb2cb226acca7400b80a205f40128153001665b4af681f68017054c012800b32da247a028c01900120144012801913aa02ea074c18b01d1085e8108fd704ea3ffa0b2c5f1023d0406080808731b6085cc6d8be9037e059210bc6fb1785083615a825e83f70ad41c341f9856a1b320fbc2b50c35077615a932283970ad435841c9856a0a620e2c2b51ce5070e15a8694836f0ad4a4041b5856a3f92042c2b5010906ae15a9380832b0ad42e54189856a50da09fc2b5280d04e615a867c824b0ad49b1411f856a159200ac015038a006405d818906d1005615b84c7023e0714047988d2e3a005208fc1c5204a0ad40ca81c5027e00641748139024a047a0d3d439185d067e3cb96f083370ad42c4419580320b547f94193861235ea0c3c39d0bb106060e696828037006c0c082c519bd060680d82cb1fa9006e00d8f7e82830504155417fa35a01ca0b4c48502d2318a0a6c14d1d01058e835910b057243f20b0ce811ca20ae473b414d9ca20b1c7534037a03a00dc7ef413980320584004814d03f200340fd854b02c604e405d417d829a00640048e7102c2006405d803902c505de0bb817d057609447cb417d95163c8a0bbc9b304d609c415d8f2e82bf226c0bb82bb02bd05de87c8f3f04d2433a0b1d03902c300940a0415f93663e6a0a6c14d02bb006405d840f05a9053608f814d0012006416a89090566482418d414d829a006405d8fab2d8e261a0a6c15d003202ec16a86ff0dfa05340b081631d22006405d845f02be3e520b1c0190176482c3f487372285058600c920b1c8a450a0a6c1610fd2058c0bb8279029a3cc20bbd0f90572441a0b1c27314d5058672382be82bf) (q (ReplayFast.packedGroup 6 0x4ac09895ad01c649e42318084807f005400e803f030101160a081810dfa005400e927102c21bfc059402d802a00740a0818124e2058437e86ff0166012400a8019028200740c09271003e00cc022816d049a165c0b7816702c21bf437f857d02a623c4341802d023e5e1c03491dd0b6a12c439186ba808b005401fd27101a1007e00a801d0282060493881610dfa1bfc00c800902a601240c2803f008a029c0b181b7003e086c041810108ee11bc069806b2b5a0e748da401f82a605e40048153003a00fc00a8141030249c40b086ff0dfa029c02281b702c6012400c81850afa12cc076801f0d0611dc237908703a656b474a821d023e4a0c858403f803a06049388019002a058c0c5803f010603b423b90872162432403b915c8107002400e814103020054938816103221bf437f8153016600b201fc19f0316005400e8141030249c40b086fd0dfe00240a9824d007e02cc08989d1010604da089c6fd0dfe044c1b8418b802a00740a0818124e201240048019030a058437e86ff0afa054c2cb818b043606c434184770166047c0e9802d0a5e04041ce806a83a7005400e8141030249c40b181610dfa1bfc00c8153016600b408080d28363002400e819182a605e4259418b8b2e15f400485db190a13ec2594185821e0d14a6080d68303050400e8015001212a403941199a020d1458d4117830a062c571402d826200b2069c639210e45740f387891c7901ae8438f9322b900ce0e680d0803b005400e91c8803f002493c80630bba16542c98e8110a100762be800902a601ac91086610dfe1bf4157801d0a424adc01997d8803b0064035857d0012488433082af0566045c00f80150092060403589dd0afa002491086ff0cc20acc08b800f003a1bf429181f5216e067c06981190986351c23d95ad0bae519c1da8659032209ba08cc5db0bba164466183f90231034e035857d0012488437f866113ba148c1598117003a07d40cf80d3001219841598117055e277412682eb06de03bc0d8401f8dfe007cccc84c702f60434c4f41d1808e160410040e996be2d6c0748ae28167029c05941198a4613e42a9859532d20f8a059c0b3033d034e291801d023207d40cf80d30f0d04060808b5b061628aa0e5c0350ae60fc490b413597fa4fb46e8412381be1b7202dc10f0212016ca8f8b06801b190c09a81231ea2002400a800d1ec60744100854d2fd2072a09ac27704d246148768015001a46a40e9804b1d7204d20e9c277230a002400691a9002a09a487682010a9a5fa48a382bd22d9074600a804b1d7209920e5cf49057a3d02059c0b323dd07263498683003e047a0e1c7d91045070662f801115fd06fe26981d2810f1c04043813e836b01a403395fb042106ce0a38011051d049635684390249064e0c98301060a314a0c9c193189d04260848c5e835f318c63380e9172904d68a382c31f950486265888f2e0a0124290850925321a441ca93b3035e114409081b3026a03eca73822f0be23f620cec19d031d06be26583c101fa14c20cec5f10295036e0088b7080a738c402980db0f41066e5928293163500e601c819d022a56a40034195878628ea01cc2e30071064617686ba80731574003401780723ad2003c00719c216c4c6d8cd8800f005c0038cd6827353a49e385990c5204e20c7d5d9029505e60dc81fa820f076c083417784da067a0b8c26b0add05a6114867482cb054c0e4415f843607a20aec59b00a104f68b881a6826b142402493eb142e5e2490d9171045d04965b480111b55018e076806282130d1457d400d821209ec0068009050a005412082272fc6057a084c125021200241428015048216141138176824b09ec0068ec7021200241428241002a04d413b8124826b092400a41259e820aec77f41239e5a09ac7af410980120a1409141078b220592080c011060a0c0c51b40ed856e0c640b440e38afa23fa06fc6f1058103760c18501317e005206cd6ab0fa605ea069c0f9033d03460bc901c819318fc8cf40b78032028e34482aa8137081c71b40998012043c58d40878a46034a03dc3a10ada0fb2035cc950029019656c803115f5017633197f080b301245ce803118bd00ce4eb811e806300c406e8353055600a400a9519019100c60088b2b06a606841a680dd00ca062c19b801500923f8403d817109265b5c18087bf05420aec9c2862f26fe40a4747830f1f9246440b384b10c961a741aa883e805b04ac4e84027802228ea011d2c30882180406c401582ba002400b4013802a004c4e982ab0005004e4e9802300a2009c28986f1002600b4140809f006248bc0194031805a009c04f828100fa004c008802300a20f9401880590c66125a02cc01100b23d7c062809d0e92102c710893480b318fc2f3863301323d82018c023219643b432586490c7e439c87490ef08ae00c48e2933c806701f429183e5081213d402c8033219643b4324863f21d24ec48774033802203143a4840b013a00cc703919880b313d479d8f5f0c9218fc7ae93b11ec100ce06280350ea220e402c9127006624d202cc57324bd00b600a81510005004e00980150ebd004e00a834516be1b9404f8513002a008c0eb801304f2021c01680d102a20a22016c3451c7600b402c4013813e00541a28b5f00460144289807d05022d5421d8013245e09fc2048b5107aa) (ReplayFast.packedGroup 6 0x402481c90332056179c324803507e2031a02bc02d0082002400081ff0ace48bc05c800d30fa015c02d82350c1a021407f829c80b7027402d8085006a030c3a687d906f50176324922d2349016e04e9127223a179c01a80c302821d44378855680af02e4004987d001a0064000922f0022016c07f900900ae40aa02dc65d080a18346d94057802200b40048001245e02e4006803500ae0fc430680ff2071015e04e9237018500b60208009000207fc2a4922f01720034c3e800b21d243b4865802d21ca192402b805b002203d47b5831512a2428a02dc0c503861d3202bc00b219643a4876864921ca006405c90e70cba10143c9807a800302e4006800930fa002c122800121d243b486590a30c9245947b580f31ff500b600590ed07ca0fbc1f890e7077e4392000c0b9005a091410d800d001261f4000805d224642ac893858b0bce015c2b4805b0a7d0176122800121560024c3e91230b16086c893841f0c8e3db407a91208003086c004987d04d20174032800101061924326919d052a1e944178072810709a404e91a10bce38d2000c269013a0044018808323425c243cf87a10e5e1d3c1018001017d020e324858b0c9a1cac8ce807381ea3dca032c05d04d2027405c802d04360024c3e801500ca46848b2858b1ee6026412c853d010601cc07a860c81331e7c39782048107162c4c88011060a193c057407387ca024c90d406580ba09a405c802d048a086c004987d00ae5c243cf87a30e5e20e4102853b00b65a2a02ec269013a02e40168245001261f485d90bd0c9215a42f380572406016e2f3827107ca0fbc90d83bf073a466c85c81692241015e004987d04e2005410d8245108a44748cb90b50ad25c243cf840b10561e940578305052d00b600580092216435c134819f22da61f48b48649005a48bc107402da2da15a432485e704360914858858b02d205c41ce83e52436432200fc0151c9e3bfa006c00b001a449c02b8f3a80170174016805b003e002c04181eb003a08e40f280aa80bb00b402d808303d63a52016c01f0016020c0f5801d003e00b40a280ab0372271a016c02d00ca01cc00f800b010600640048061026a00b4032800900e6018428080830282006408b801f03d60054419880d2556066408e9361021a615402e406580e6007c00580830032095c074402d80e6007c005802c80b701cc00f800b0106006412b805b035e0044032405b81060064024801f001601cc00a800900b501ce0a080730dce148405a811b0c6901ce0a086e72fb2020c38f86b5003e002c0f58019003a057c32a80372e961d8200fc08300320024024809b003e1c5c03981851631007e04180190146026c00a8009009202d408781010bee02643af8a250106050405181ef002a056493d84fd085e17a400f40998106006404c40ab8caa00dc028409b8106050400c80090092073405b82cf11e21444055834d013607d2055c1410a2202aa05bc049010600640e681eb2d060052039c08303d60024c2a8072815714840fa4037806e468c8d0863f2245029601a8823242602fa041c151152a050203ac65d0cb227240834073802a00240399303239100de49891270c761924894401b8036012400581cd006e050200dc0490016073400a801b00ea4ccc7c0834f016e40f4164901c8037012400581cd002a020c999897d0035020e024800b039a3f7c10d84c5002a0024041902b2d020d3c05b80a5207205541f892611e1501d6024800b039a0024508804b022a403c03a8267016d01d600a9041207900de262800b002a002434485112d0258549178154801f003c051800f0022018c07680370292131c06c8c9500ea11ec37f814080eb0524263817b26ea054c2c184712442072445480f901fe0c940dd83dd017500de031800f098e005401b87cd239100de031801101da052400780150092047403a8073029a00bc631803702da0884045402f80220c2401784b7021221845ca4075801e48bccc08140801f00448aa800f00c603b40a4800700ea034c8c482c91f8a39b48c1833318c6090c0558ee881a7131c06c4075801e45540039091058a034c7e2400f800e035c2928345071e455403a800f23124f2c15e82c90d5244ec8d68fc4801f038c848976b2d56003c15840e385720b14244913a80eb035c2928345071e134c8aa8f5b0292036484882b9058a44ec03a8fc481af3a2c8aa801100c204843558d4d03820c1c06b8aaf1eb6052426980d914066342069d0911d164554008806301a6018407686b70292038c8c482c718863534c6884cd140503b60c98d3681c745540318e8b02921adc9388e752276133415c802f1abd034e0318011068a40940b68ee9046e318cabd8b948167003488a40a38016002499e8140810711dc239961502a901de36f81768017002c0518082801701dc00540a79ebe19247ae4085a33219248cb408380ee3d6c2698009002a4f2c36793a50d52020c736817e81070054004817b30fa0abc267407782821a240a081bf02a61b3c2e4813f299501ae035864b03a901ae8be8649221901665d1803118c9011602c8065012e00c406e8a5c807f02742f381ca806700440248bf933262ff2016c03100220054579951f15dd007e00882ff16dd002e0058140803b054c00a8049003200740c0927102c2007c019802d008a00fc0b3816f08ee)))) (q (q (ReplayFast.packedGroup 6 0xcc2bf83ff23ee027c0e8802e813f007403580630b22180c0a981f90d2209840e28113008a0a4402e4033801600ac03c805e8057007c005801d00061154264997f0065007e0058005008e00ac03c801f00be000482782508017002c22e8047800a005e00f96670025002e002810901fa007402886030c0a002c06480db01aa005c04f82ce802f03b406a80a9002d002e00280470015042600280fd003a000cae293b30a1a00ca06dc0db0211032622d800280c70324325863d00c50326064804480030f34000412788c6017a092d87d1cda05ea091c39100bd022604486c2823f132402f40f181e2004457440ed945e0044076411b8c1a04661ad80e28003000402f4033806606ca08bc0330771044e0198124821f00cc18f410d8066087a084c033028d041e0198490820300cc0e640fb80662fd207ac033155903c60198bf681db00cc55540eb80662a6a074c033156d038e0198cfc81bf00cc68040dd806629e206cc0331779035e019834a81a700cc68440d18d6601da015c02b000900be119802e805700ac01783fd04661962015c3fd00561962063c03319fd0246048805e818b08ac11e90a681870f3402f4095812a017a060c2090175015e2d3843900ad02fe0f0802e817700cc6824031806600c2044c66902b5017e02f803319f501de0198088807f01dc1f8803e816f00cc08c407980f200241d180188043054c26286ab00421b42059c033016502d60198cea80bb00cc683403b80661d7a00dc305003500d60198b1a803f007c01a805c8003000401d406b800201aa059c001071d00e60008038815f00040ce40a780024b42052c0010b85028e00080ea81430004117409d8002083204dc001034d02660008298812f00040d14087800203ea042c0010eb5020e000813c810300040c7407b8002423203cc00122f501de0008ee280e700048bc406580021c1a031c00122250176000909080b7000489c405980023a0a02bc00122f9014e000910e809300048c0404580024432020c0011e9900fe0008eac807b0004845403780023b9201ac275003900ce00082d8805f00040a5402d80023a2a001c001000500ae00080b30d8a3802012c01f0002153c004401f8002445200ec0012309006e0009154803300048bf401580023622009c0011c01003e0008702801b0004812400b8002085a004c0011dd10016059800180020034007811d006a001400d81fd001e003400c80010016002402480a300261c5c188916d1dc2435c7a485e70056027412c87a10ebe1d3c1a280be8027001400c80130146003400a8009021e04042fb915a8027001400d81fd001a068400c800100160054004801d0e2e028c08780130282040488586f122da3b8486b8f49005a0094917921b1ede007c1de8c7c803b001400681a100320004005800901460c44885916d1dc2435c0128f6f035a407200dc0a3005e003400e8345003500760518005003200540198101003900d60dc8174801f028c007403183362bd200fcccb00a200dc31980e722bd003e017800d0012007c38b800f000a00640058153002a00cc080916d21ae3efc00e81fd00263d2404e80a522ba05042c3847308ee11b4043921a803b00340d0800b21ae00148b680011dc200947b78035003a03c403b8030806700340a98178806340d4592402f801a054c0bc800f000a006400a8101221500960508052803f003c58c401b800a00640de400f800a00640248081001b001400c801b001a2b740028019001a00c458d400d800a0064024875f001a00440028019002a002406f800f0cfe14440198e97023a291c12e810d17c1003e007800d028212dc430811d0306001400c8049032e20cc40591fb0022000400484c726c2144437e825d021a4fb46bf91ed024e0692007c00500220064024800e801b0044002801900920034007cbfd1b8a03740918ab327da3744014812e801b0034002801c801b003400280190002002c00a804922da3b8486b90870d6609542f385751342025c02281c10f1a1e3c41992fb01be1d1441c880f00b201e44278609098e1444364400d8022001400c8001002a0024024801d0d6609540078c63023a00ba002c1510282009400583c68003000400f80f9001a001401e80150012032c0b2811501a1007e0028001002a03e4b41400d80ae0542002c001001607f4099800103fa0024142803f002a0b2400f8005001200040fe828500ae00547d4800d0491007e00a800103fa0024142803f05920af402b8fcb228e00361a781153286532a002c015000207f40048285007e0b2415e82730a96152402b800b02a609ac7ce90d1069e0454ca181aa8003015c000800b002a00247118e251e5a3d2402d804130fa3cec0068f5d1ebe029c0028f1f048a5dac7b186cf003e018c0b68f0a800b15a42f3823f0b16026400281711c0e20e440483d9031a18240578503029d016e0008f49002a002478e82c505723bfc7a08115147a3c2a02bc057001a006202bc019001603e41e3403f801643c48d4826b225500d60058176805b002c8b690d7007e4572000c0010172002c13680010172002c0cf400181720024020987d001a00040ff976b245e159c016809d00ae019402e805b006a1832032c09d23424664060919d006b03fc01a405d814a447202dc5e7018a1d343a887d91072182c02e8084806b) (q (ReplayFast.packedGroup 6 0x21c4ab802e800f015c00f8009000e005a004c54b0b020202003c009003e008c0038077004a03e402780ff0235001e00f802d00ba030400d8007017e0784024806c805b007c2a685550ac600b4022805d03c20304003803b2b7a02740684045801201dc012804f003e00242a6802301fe03e408d402d8ab60202011c04f008a458404d808b019e01dc1c481088013007c2cb8059042a384c03b806700a204f40118055005a00240378063006d019e00f859700b208540348e1300ee03f4033807d00aa15fc03c407d81b6045c0228e9480cf00b42cb821500ce084c35783b680b3007c12380af010603f402c40518b2e014491c8e1302090146123809a803f014400f809f00a3011402880ff01a90146052805080f718e40c340758c72598a039c639025d0146061805080db01d402840118c720042032c6390bad018631c884c80bb173c02840598cb20142027c0c9009e01f402c800a80b702a40488116809f013c202405981f20032027c04501050136022800d009303f404140458b0e013c0018041008a116c1c44045808200ce019800280834a64001402181d60332007c021001d00f6054811f020100c60628ed28023004401840398022065201bc011144900d60088b2a8053004456e40238b02020a010c0c9014d005e01a80118042004429280170182048403040178042005c01180d1007200dc47180288073008c06886e10a0e008400b8459098201441f285a7097600e42b398270daa0e142c2801d0cd201cc03d85f912360dac0e7857b0d461a7c3ea40398022008c35e8021002e116406884c10a16147401c96632b5a1554a9581df023a0444b09806510bd00e60118021002e116402885a701a2004435e80070ce6012477c922100b60aec42f4023802e025c01140178042005c058802380420044056401781a20464011801700a1008e3b18020802f180400e40118042004401992988023005c02680210072071c0118011007a0014005810d00da03e407f804101f603b40c1813b097a1304284933b2b1204749f582cd0711010605e8431008100f6010803d008a16ac02bc76300a1011601c804d007a00840e3801101ba008c06c813b002e038c2188045018201bc25e93d10fce654439e938a808b01bc25e85ad276e023201ec07703c2013400b80210072071c00880dd01c610c42608509003e020c05080b9019600f434c83f4807b00440718505004603640a981e100420e249f5811d06ae093416d820b020d007e07c8082802f008400b812101821164028804d003e10e402c807d08b60adc00880450082015c097821b03c20a545cd803c802f00840268459003e014421c845b081a18cc00b919e80b3008422c8051000a0054068404d804206a4023403f8c2601aa01cc021007e00cc02c8465009a0344228842f09824aa401c4059804200fc22d8118809b008401f845b0022038c010803f08ca10bc019845100a218042838021008e00e41eb838d0242030425d85a70fc20dd4474403fa3fe008201cc04707ae0144010801101a6005c3f880d1257201ac060403782265baa014c11327d5007e00f80208047287c010c12b0022037c05b80d901ba008407184c727da034c011809701a1008e08184b7096a0304089905111c61052010c12b0022037405b80d901be008c2178441087a10cc04880510152011c091805f01ea02ec01088328047004405b80d901be140409580dd0a5a2034955802300ee131ca87811d011e204c05a40238022037c28080b70a5a036409580dd005201b4011802180a22034961880b0022506c06980b50042021402680bb00ba41b400340238022037c05b80228053004409580dd005240b410d8059006e05ac0b9900b007100a600880df0a0214b440787e302a600a4028812708a6003425a804701fe03f490683ab0b5a0dd406081e300ba00fc6e140298022037c28080b70a5a008e40692ab101604ac06e80d92a1e131c011941b01a2034c01480b4825700ec1a2815701650336066805e814f04dc27980a682130424028410f8246043c08b40138256004c02f4141a57203fca454133823e04ca09fc123021e10aa061c127018504f609380508273134c4094137800a01f42f44135824604aa099c0330a6504c60918426825f0e742ee405f87a2017a095c3c900bd045e1e5805e82270df402f410f889e017a084c5d100bd03d62e6805e8127024c02f40eb8b7e017a074c5bb00bd036e261805e819b0e4c02f40ab81d60044514409981ea00445184027804e03a2044c439044501fe8f4805e80d71a841c685a709761fcca62881b0db20222032c509328a19cc003404389a604e2007c0432436003c3d7858703ae0192021c00f0b0e486c0eb8043245e01962df809c8087001412f4039a242458c11290b8801f003c2c381d7013a004c3d782530b3a02aa017c65700d5005e01780508027004c8b0801700ee00e407c8ffc8073004c041401782a6004c0218005012601fca3a809900720622009d21b01261ebc0074005800a004c2888017019a086403240d58cba0142068c1171651031e226805e8153134402f409f84aa0342038c5950b2210aa035c07100a1018e26981b4808f2c8400880c68067118402f402f82ba0044087402b879e017a00fc45500bd002e00e80050016007c015805100c601ac2c88047019a) (ReplayFast.packedGroup 4 0x74000800f01a1000600481a10002013400e80d100be042a000c00b27d60002002c07700ae0042000c1a102020004091805a80030684080800b000a004403b808f000100460048017004a00bc00f911e800b06840808581000a03cc0478071009d0016004802503420404051810501c20394002807700ae004409c8030800b00140f689d1028664aa005c01d0012005c05181a10a3e012c00280d100c2002c0129299020205b40b3816f020a038407289d1022a04a401e817d0002091cad6805900861c2c70c80d7005900f603b81250022007c029400b803a018406881a1007a043c09a80f30016024c2c0813f02820122030c01d001203440d0810b205a009402fc00b023e262a016c009231646341f88f52803b0024016801c806303cc07b8e2f0062440a026c025205900ae054809500be0134015405d81a24ae40604015823e031c02e4005800a0054068405d8246004a003c06b000d013e03d8006807f00fc0034013809e004a02cc075000d015e03980068023004400340398072001a02ac089000d014603280068093018400340458fe6001a017c293000d00b63008006804b10fc00340238882001a00fc5ab000d006e2d38006802b0054003c0070019002e04880b28013013c08c4007800e002c07c81bb000e002c07c80ff04b6))) (q (ReplayFast.packedGroup 3 0xfa00ac00f0a1a04cc0e38036802702c40074011803a0172007c01d01a10036b95801680130f5c004400b804a0022002c33b002d000600480110012001409884eb000201fc00780188003000401440058002039c0144001803a000400f80d100160014006850d023e005409980ef00e20142006c01d003e002c002812301a200040d080b30152016c00680130afe03bc024813e801700740048017003e01dc01780d10342522c059800b09a6048c02d80130afe03a4011401fa53200740d0801f0246034404980b30152016c01580210afe008e0a9809c803f0024008c0250031003e011803a8017009489040018106) (q (ReplayFast.packedGroup 2 0x11407880052e5d000e0078003025a0302004c0090069002e0d480028013004c0014007943e000a000c003000213340d4800680030054009800108a2001c0e38011008e015401a4007801e00540058013004e00e404c8009000e02aca0180c08003003c00580130a1a0004299948b038e030401380990012) (ReplayFast.packedGroup 0 0x104019800b000e0004004800300361a8400688551036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39718 : (runProg 6 (evenMask 217) (s39718,get4 s39718 0) p39718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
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
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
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
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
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
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [15] [40, 46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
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
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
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
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h29 h30 h64 h72 h78 h87 h88 h92 h93 h106 h118 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s39718 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R (R Z7338 u16 16) u88 88),(R u1 Z3 1)⟩,⟨Z934,Z4696,Z934,Z934⟩,⟨(R Z1990 u118 118),Z5276,(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨Z2748,(R Z5890 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R u72 Z174 72),(R Z4049 u78 78),(R (R Z7449 u92 92) u118 118),(R u72 Z174 72)⟩,⟨Z1138,(R (R Z4974 u23 23) u87 87),Z1138,Z1138⟩,⟨(R u106 (R Z2206 u105 105) 106),Z5399,(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,⟨Z2976,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R Z4205 u27 27),(R (R Z7644 u88 88) u92 92),(R (R u72 Z400 72) u88 88)⟩,⟨Z1424,(R Z5084 u78 78),Z1424,Z1424⟩,⟨(R u45 Z2333 45),(R (R Z5546 u23 23) u87 87),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3205 u118 118) u128 128),(R Z6917 u16 16),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨Z618,Z4430,(R Z7789 u30 30),Z618⟩,⟨(R u106 Z1771 106),(R Z5186 u78 78),(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u113 Z2552 113),(R Z5677 u27 27),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3463,(R (R (R Z7187 u16 16) u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3773,(R (R (R Z7366 u16 16) u30 30) u118 118),(R u65 Z30 65)⟩,⟨Z992,(R Z4904 u78 78),Z992,Z992⟩,⟨Z2038,Z5308,Z2038,Z2038⟩,⟨Z2816,Z6096,Z2816,Z2816⟩⟩,⟨⟨(R u1 Z206 1),Z4082,(R (R Z7488 u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1254,(R Z4997 u27 27),Z1254,Z1254⟩,⟨(R u107 Z2229 107),(R (R Z5423 u23 23) u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3005 43),(R (R (R Z6697 u64 64) u118 118) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z470,Z4277,(R (R (R Z7677 u64 64) u88 88) u128 128),Z470⟩,⟨(R (R u29 Z1491 29) u30 30),(R (R (R Z5108 u23 23) u78 78) u87 87),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5571 u23 23) u87 87),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3260 u128 128),(R Z6959 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z724,(R Z4480 u27 27),(R (R (R Z7845 u64 64) u118 118) u128 128),Z724⟩,⟨Z1849,Z5205,Z1849,Z1849⟩,⟨(R u113 Z2617 113),Z5753,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3524,(R (R Z7228 u88 88) u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R Z7401 u92 92),(R u65 Z64 65)⟩,⟨Z1008,(R (R Z4923 u23 23) u87 87),Z1008,Z1008⟩,⟨Z2063,(R Z5340 u27 27),Z2063,Z2063⟩,⟨Z2846,Z6296,Z2846,Z2846⟩⟩,⟨⟨(R Z269 u8 8),(R Z4128 u78 78),(R (R Z7568 u88 88) u92 92),(R Z269 u8 8)⟩,⟨Z1316,Z5035,Z1316,Z1316⟩,⟨(R u107 (R u106 Z2269 106) 107),Z5480,(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,⟨Z3067,(R (R Z6792 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u43 Z530 43),Z4352,(R (R Z7722 u64 64) u128 128),(R u43 Z530 43)⟩,⟨Z1605,(R (R Z5128 u27 27) u78 78),Z1605,Z1605⟩,⟨(R u49 Z2495 49),(R Z5595 u27 27),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3352,(R (R Z6991 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u72 Z812 72),Z4560,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1877,(R (R Z5227 u23 23) u87 87),Z1877,Z1877⟩,⟨Z2665,Z5773,Z2665,Z2665⟩,⟨Z3595,(R Z7257 u30 30),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R Z7427 u88 88),(R u65 Z118 65)⟩,⟨(R Z1093 u93 93),Z4944,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u72 Z2093 72),Z5378,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u113 Z2928 113),(R Z6452 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z330 72),(R Z4175 u78 78),Z7610,(R u72 Z330 72)⟩,⟨Z1353,(R (R Z5061 u27 27) u78 78),Z1353,Z1353⟩,⟨(R u45 Z2309 45),(R (R Z5516 u23 23) u87 87),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4404 u23 23) u87 87),(R (R Z7755 u92 92) u118 118),(R Z588 u16 16)⟩,⟨(R (R Z1672 u88 88) u92 92),(R Z5157 u78 78),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u113 Z2518 113),Z5645,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3418,(R (R Z7035 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z894,Z4614,Z894,Z894⟩,⟨(R u109 Z1931 109),(R Z5248 u27 27),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,Z5815,Z2681,Z2681⟩,⟨Z3653,(R Z7307 u16 16),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u1 Z18 1)⟩,⟨(R Z960 u27 27),Z4703,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1994 u118 118),Z5282,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z2756,(R Z5996 u30 30),Z2756,Z2756⟩⟩,⟨⟨(R u72 Z179 72),Z4054,(R Z7453 u30 30),(R u72 Z179 72)⟩,⟨(R (R Z1145 u88 88) u118 118),(R (R Z4978 u23 23) u87 87),(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨(R u43 Z2214 43),Z5409,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u106 Z2984 106),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z4216,(R (R Z7650 u88 88) u92 92),(R (R u72 Z404 72) u88 88)⟩,⟨Z1428,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1428,Z1428⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z5550 u23 23) u87 87),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3209 u118 118),(R (R Z6928 u16 16) u118 118),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u45 Z633 45),Z4440,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u45 Z633 45)⟩,⟨Z1780,(R Z5190 u78 78),Z1780,Z1780⟩,⟨(R u49 Z2576 49),(R Z5683 u27 27),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3489,(R Z7192 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,(R (R (R Z7376 u16 16) u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z996,(R (R Z4909 u27 27) u78 78),Z996,Z996⟩,⟨Z2046,Z5312,Z2046,Z2046⟩,⟨Z2827,(R Z6124 u88 88),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z226 65),Z4092,(R Z7507 u88 88),(R u65 Z226 65)⟩,⟨Z1290,Z5012,Z1290,Z1290⟩,⟨(R u107 Z2237 107),(R (R Z5428 u23 23) u87 87),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3028 107),Z6716,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z488,Z4294,(R (R (R Z7686 u64 64) u88 88) u128 128),Z488⟩,⟨Z1560,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1560,Z1560⟩,⟨(R Z2457 u16 16),(R (R Z5580 u23 23) u87 87),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3317,Z6963,Z3317,Z3317⟩⟩,⟨⟨(R Z749 u16 16),(R Z4495 u27 27),(R (R (R Z7851 u64 64) u118 118) u128 128),(R Z749 u16 16)⟩,⟨Z1858,Z5209,Z1858,Z1858⟩,⟨Z2646,Z5758,Z2646,Z2646⟩,⟨Z3547,(R (R (R Z7237 u64 64) u88 88) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3842,(R Z7411 u88 88),(R u65 Z68 65)⟩,⟨Z1025,Z4928,Z1025,Z1025⟩,⟨Z2078,Z5348,Z2078,Z2078⟩,⟨Z2853,(R Z6316 u30 30),Z2853,Z2853⟩⟩,⟨⟨(R Z273 u8 8),(R (R (R Z4135 u23 23) u78 78) u87 87),(R Z7576 u88 88),(R Z273 u8 8)⟩,⟨Z1323,Z5049,Z1323,Z1323⟩,⟨(R u107 Z2273 107),Z5487,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3077 u64 64),(R (R Z6805 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4372 u23 23) u87 87),(R (R Z7732 u64 64) u128 128),(R u107 Z548 107)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5133 u27 27) u78 78),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2506 113),Z5609,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3372,(R (R (R Z7000 u64 64) u92 92) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z822,Z4576,Z822,Z822⟩,⟨Z1884,(R (R Z5233 u23 23) u87 87),Z1884,Z1884⟩,⟨Z2669,Z5783,Z2669,Z2669⟩,⟨Z3615,(R (R Z7271 u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R Z7432 u88 88),(R u65 Z130 65)⟩,⟨Z1098,(R (R Z4952 u23 23) u87 87),Z1098,Z1098⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5382,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2946,(R Z6464 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z341,(R Z4180 u78 78),(R (R Z7626 u64 64) u128 128),Z341⟩,⟨(R Z1359 u92 92),(R Z5066 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2313 109),(R (R Z5520 u23 23) u87 87),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3137 109),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z593,(R (R Z4411 u23 23) u87 87),(R (R (R Z7762 u64 64) u92 92) u128 128),Z593⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R Z5163 u78 78),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2523 49),Z5649,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3434,(R Z7070 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z907,Z4624,Z907,Z907⟩,⟨Z1953,(R Z5253 u27 27),Z1953,Z1953⟩,⟨(R u49 Z2694 49),Z5834,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3671,(R (R Z7320 u16 16) u88 88),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R (R (R Z7353 u16 16) u30 30) u92 92),(R u65 Z22 65)⟩,⟨(R Z983 u87 87),Z4712,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2006,Z5288,Z2006,Z2006⟩,⟨Z2792,(R (R Z6028 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u72 Z185 72),Z4062,(R (R (R Z7460 u30 30) u64 64) u128 128),(R u72 Z185 72)⟩,⟨Z1216,Z4983,Z1216,Z1216⟩,⟨(R u43 Z2219 43),Z5414,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u106 Z2988 106),(R Z6640 u118 118),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4242,(R (R (R Z7656 u30 30) u88 88) u118 118),(R u65 Z434 65)⟩,⟨Z1432,(R Z5098 u78 78),Z1432,Z1432⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z5557 u23 23) u87 87),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3234 u64 64),Z6935,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4460,(R (R (R Z7814 u64 64) u118 118) u128 128),(R u109 Z659 109)⟩,⟨(R u107 Z1815 107),Z5195,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),(R Z5699 u27 27),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3498,(R Z7198 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R Z7389 u16 16),(R u1 Z40 1)⟩,⟨Z1000,(R Z4914 u78 78),Z1000,Z1000⟩,⟨Z2050,(R (R Z5330 u23 23) u87 87),Z2050,Z2050⟩,⟨(R Z2836 u87 87),(R Z6220 u118 118),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z233 65),Z4112,(R (R (R Z7530 u64 64) u92 92) u128 128),(R u65 Z233 65)⟩,⟨Z1304,Z5017,Z1304,Z1304⟩,⟨(R u107 (R Z2241 u105 105) 107),Z5440,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨(R u107 Z3037 107),(R Z6766 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u106 Z500 106),Z4302,(R (R Z7693 u92 92) u118 118),(R u106 Z500 106)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z5118 u78 78),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R Z2482 u128 128),(R (R Z5584 u23 23) u87 87),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3323,(R (R Z6972 u88 88) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z773,(R Z4502 u27 27),Z773,Z773⟩,⟨Z1863,Z5217,Z1863,Z1863⟩,⟨Z2651,Z5763,Z2651,Z2651⟩,⟨Z3559,(R Z7244 u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z87,Z3849,Z7415,Z87⟩,⟨(R Z1038 u88 88),Z4934,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u72 Z2084 72),(R Z5358 u27 27),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R Z2865 u64 64),(R (R Z6348 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4144 u27 27) u78 78),(R (R Z7587 u64 64) u128 128),(R u72 Z286 72)⟩,⟨Z1338,Z5053,Z1338,Z1338⟩,⟨(R u107 Z2277 107),Z5503,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6821 u88 88),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4376 u23 23) u27 27) u87 87),(R (R (R Z7737 u30 30) u92 92) u118 118),(R u107 Z557 107)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5148 u78 78),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2510 113),Z5614,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3380,(R (R (R Z7008 u30 30) u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4586,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1888,Z5238,Z1888,Z1888⟩,⟨Z2673,Z5787,Z2673,Z2673⟩,⟨Z3619,(R Z7294 u16 16),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3879,Z7438,(R Z162 u8 8)⟩,⟨Z1105,Z4963,Z1105,Z1105⟩,⟨(R u106 Z2198 106),Z5388,(R u106 Z2198 106),(R u106 Z2198 106)⟩,⟨Z2957,(R Z6484 u88 88),Z2957,Z2957⟩⟩,⟨⟨(R u72 Z383 72),Z4190,(R (R Z7632 u64 64) u128 128),(R u72 Z383 72)⟩,⟨Z1403,(R Z5071 u78 78),Z1403,Z1403⟩,⟨(R u109 Z2320 109),(R (R (R Z5527 u23 23) u27 27) u87 87),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,(R (R Z6873 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z606,(R (R Z4417 u23 23) u87 87),(R (R Z7772 u30 30) u118 118),Z606⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5170 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2527 49),(R Z5663 u27 27),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3451,(R (R (R Z7144 u30 30) u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z923,Z4642,Z923,Z923⟩,⟨Z1962,(R Z5257 u27 27),Z1962,Z1962⟩,⟨(R u113 Z2720 113),Z5864,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3682,(R Z7325 u16 16),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R (R (R Z7358 u16 16) u92 92) u118 118),(R u65 Z26 65)⟩,⟨(R Z988 u87 87),Z4726,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2018,Z5303,Z2018,Z2018⟩,⟨(R Z2810 u23 23),(R Z6056 u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z194,Z4070,Z7474,Z194⟩,⟨(R (R Z1224 u8 8) u23 23),Z4990,(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨(R u43 Z2224 43),(R (R Z5418 u23 23) u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u106 Z2992 106),Z6680,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u65 Z449 65),Z4252,(R Z7665 u88 88),(R u65 Z449 65)⟩,⟨(R u29 Z1477 29),(R (R (R (R Z5103 u23 23) u27 27) u78 78) u87 87),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5564 u23 23) u87 87),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3248,(R Z6942 u118 118),Z3248,Z3248⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4473 u27 27),(R (R (R Z7829 u64 64) u118 118) u128 128),(R (R Z694 u16 16) u30 30)⟩,⟨(R u107 Z1828 107),Z5200,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2612 113),(R Z5704 u27 27),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3506,Z7219,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,(R (R (R (R Z7394 u16 16) u64 64) u118 118) u128 128),(R u1 Z44 1)⟩,⟨Z1004,(R Z4919 u78 78),Z1004,Z1004⟩,⟨Z2055,(R (R Z5336 u23 23) u87 87),Z2055,Z2055⟩,⟨Z2840,(R Z6269 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z247,Z4119,(R (R Z7556 u64 64) u128 128),Z247⟩,⟨Z1309,Z5025,Z1309,Z1309⟩,⟨(R u43 Z2249 43),(R Z5453 u27 27),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3045 107),Z6779,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z512,(R (R Z4314 u23 23) u87 87),(R Z7700 u30 30),Z512⟩,⟨(R u29 Z1576 29),(R Z5123 u78 78),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R Z2486 u128 128),(R Z5590 u27 27),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3328,(R Z6980 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u72 Z808 72),(R Z4512 u27 27),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1869,(R (R Z5222 u23 23) u87 87),Z1869,Z1869⟩,⟨Z2661,Z5767,Z2661,Z2661⟩,⟨Z3581,(R Z7251 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,(R Z7423 u88 88),(R u1 Z101 1)⟩,⟨(R Z1065 u23 23),Z4939,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2089,Z5373,Z2089,Z2089⟩,⟨(R (R (R Z2890 u88 88) u118 118) u128 128),(R Z6388 u118 118),(R (R (R Z2890 u88 88) u118 118) u128 128),(R (R (R Z2890 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z318,(R Z4158 u78 78),(R Z7597 u30 30),Z318⟩,⟨Z1343,(R Z5057 u78 78),Z1343,Z1343⟩,⟨(R u45 Z2301 45),(R (R Z5511 u23 23) u87 87),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3105,(R (R (R Z6828 u64 64) u88 88) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z568,(R (R Z4390 u23 23) u87 87),(R Z7745 u92 92),Z568⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5153 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),Z5629,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3388,(R (R Z7021 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4602,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1899 45),Z5243,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2677,Z5808,Z2677,Z2677⟩,⟨Z3635,(R Z7302 u16 16),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3883,(R (R Z7444 u30 30) u92 92),(R Z166 u8 8)⟩,⟨Z1114,(R (R Z4969 u23 23) u87 87),Z1114,Z1114⟩,⟨(R u106 (R Z2202 u105 105) 106),Z5393,(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,⟨(R Z2970 u42 42),(R Z6540 u92 92),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u72 Z390 72),(R (R Z4199 u23 23) u87 87),(R (R Z7639 u88 88) u118 118),(R u72 Z390 72)⟩,⟨(R Z1409 u92 92),(R (R Z5076 u27 27) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R Z2328 u105 105) 109),(R (R (R Z5531 u23 23) u27 27) u87 87),(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,⟨(R (R Z3182 u30 30) u64 64),Z6904,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4421 u27 27),(R Z7777 u30 30),(R Z614 u92 92)⟩,⟨(R Z1755 u42 42),(R Z5175 u78 78),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u49 Z2531 49),(R Z5668 u27 27),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3456,(R (R Z7178 u16 16) u92 92),Z3456,Z3456⟩⟩,⟨⟨Z930,Z4666,Z930,Z930⟩,⟨Z1973,Z5272,Z1973,Z1973⟩,⟨Z2736,Z5868,Z2736,Z2736⟩,⟨Z3688,(R Z7330 u16 16),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R (R (R Z7339 u16 16) u88 88) u118 118),(R u1 Z4 1)⟩,⟨(R (R Z957 u23 23) u27 27),Z4698,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1991,Z5277,Z1991,Z1991⟩,⟨Z2749,Z5972,Z2749,Z2749⟩⟩,⟨⟨Z175,(R Z4050 u78 78),(R Z7450 u92 92),Z175⟩,⟨(R Z1142 u88 88),(R (R Z4975 u23 23) u87 87),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u43 Z2210 43),Z5400,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u106 Z2978 106),(R Z6580 u30 30),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u72 Z401 72),(R Z4206 u27 27),(R (R Z7646 u88 88) u92 92),(R u72 Z401 72)⟩,⟨Z1425,(R Z5085 u78 78),Z1425,Z1425⟩,⟨(R u45 Z2337 45),(R (R Z5547 u23 23) u87 87),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z6919 u16 16),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R u45 Z622 45),Z4432,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u45 Z622 45)⟩,⟨(R u106 Z1772 106),(R Z5187 u78 78),(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨(R u113 Z2556 113),(R Z5678 u27 27),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3465,Z7189,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,(R (R Z7368 u16 16) u30 30),(R u65 Z31 65)⟩,⟨Z993,(R Z4905 u78 78),Z993,Z993⟩,⟨Z2041,Z5309,Z2041,Z2041⟩,⟨Z2818,(R (R Z6097 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u1 Z213 1),Z4084,(R (R Z7500 u64 64) u128 128),(R u1 Z213 1)⟩,⟨(R Z1278 u27 27),(R Z4999 u27 27),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2230 107),(R (R Z5424 u23 23) u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3007 43),(R (R (R Z6700 u64 64) u118 118) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z471,Z4279,(R (R (R Z7681 u64 64) u88 88) u128 128),Z471⟩,⟨(R u29 Z1492 29),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5577 u23 23) u87 87),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3261 u128 128),Z6960,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4484 u27 27),(R (R Z7847 u64 64) u128 128),(R Z746 u16 16)⟩,⟨Z1850,Z5206,Z1850,Z1850⟩,⟨Z2628,Z5754,Z2628,Z2628⟩,⟨Z3525,(R (R Z7229 u30 30) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,Z7405,(R u65 Z65 65)⟩,⟨Z1009,Z4924,Z1009,Z1009⟩,⟨Z2066,Z5342,Z2066,Z2066⟩,⟨Z2847,Z6300,Z2847,Z2847⟩⟩,⟨⟨(R Z270 u8 8),(R Z4132 u78 78),(R (R Z7569 u30 30) u88 88),(R Z270 u8 8)⟩,⟨Z1317,Z5041,Z1317,Z1317⟩,⟨(R u107 (R u106 Z2270 106) 107),Z5481,(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨(R Z3073 u64 64),(R Z6794 u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4358,(R (R Z7726 u64 64) u128 128),(R u107 Z542 107)⟩,⟨Z1608,(R (R Z5129 u27 27) u78 78),Z1608,Z1608⟩,⟨(R u49 Z2496 49),(R Z5596 u27 27),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3353,(R (R Z6992 u30 30) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z813,Z4562,Z813,Z813⟩,⟨Z1879,(R (R Z5230 u23 23) u87 87),Z1879,Z1879⟩,⟨Z2666,Z5779,Z2666,Z2666⟩,⟨Z3596,(R Z7263 u30 30),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R Z7428 u88 88),(R u65 Z126 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z4947,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u72 Z2094 72),Z5379,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R u113 Z2934 113),(R (R Z6456 u88 88) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4176 u78 78),(R (R Z7611 u64 64) u128 128),(R u72 Z331 72)⟩,⟨(R Z1355 u92 92),(R Z5063 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2310 45),(R (R Z5517 u23 23) u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3119 45),(R Z6849 u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4408 u23 23) u87 87),(R (R (R Z7758 u64 64) u92 92) u128 128),(R Z590 u16 16)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z5158 u78 78),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2519 113),Z5646,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3420,(R (R Z7036 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨Z904,Z4616,Z904,Z904⟩,⟨Z1939,(R Z5249 u27 27),Z1939,Z1939⟩,⟨(R u49 Z2682 49),Z5816,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3654,(R (R Z7310 u16 16) u92 92),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R (R Z7344 u16 16) u30 30),(R u65 Z19 65)⟩,⟨Z970,Z4704,Z970,Z970⟩,⟨(R Z1995 u118 118),Z5283,(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨Z2757,Z6012,Z2757,Z2757⟩⟩,⟨⟨(R u72 Z180 72),Z4056,(R Z7455 u30 30),(R u72 Z180 72)⟩,⟨(R (R Z1147 u88 88) u118 118),(R Z4979 u27 27),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨(R u43 Z2216 43),Z5410,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2985,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z4220,(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),(R (R u72 Z405 72) u88 88)⟩,⟨Z1429,(R Z5089 u78 78),Z1429,Z1429⟩,⟨(R u109 Z2357 109),(R (R Z5554 u23 23) u87 87),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3210 u118 118) u128 128),(R (R (R Z6931 u16 16) u64 64) u128 128),(R (R Z3210 u118 118) u128 128),(R (R Z3210 u118 118) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4450,Z7797,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1784,(R Z5191 u78 78),Z1784,Z1784⟩,⟨(R u49 Z2579 49),(R Z5684 u27 27),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3491,(R Z7193 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,(R (R (R Z7382 u16 16) u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z997,(R Z4911 u78 78),Z997,Z997⟩,⟨Z2047,(R (R Z5313 u23 23) u87 87),Z2047,Z2047⟩,⟨Z2830,Z6148,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z227 65),Z4102,(R (R (R Z7511 u64 64) u88 88) u128 128),(R u65 Z227 65)⟩,⟨Z1296,Z5013,Z1296,Z1296⟩,⟨(R u107 Z2238 107),(R (R Z5429 u23 23) u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3031 107),(R Z6721 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u106 Z489 106),Z4295,(R (R (R Z7687 u64 64) u88 88) u128 128),(R u106 Z489 106)⟩,⟨Z1563,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1563,Z1563⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5581 u23 23) u87 87),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3318,(R Z6967 u118 118),Z3318,Z3318⟩⟩,⟨⟨Z756,(R Z4496 u27 27),Z756,Z756⟩,⟨Z1859,(R Z5210 u27 27),Z1859,Z1859⟩,⟨Z2647,Z5759,Z2647,Z2647⟩,⟨Z3550,(R Z7238 u92 92),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3845,Z7412,(R u65 Z69 65)⟩,⟨Z1031,Z4929,Z1031,Z1031⟩,⟨(R u72 Z2079 72),Z5349,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2856,Z6320,Z2856,Z2856⟩⟩,⟨⟨(R u72 Z276 72),(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R (R Z7577 u64 64) u88 88) u128 128),(R u72 Z276 72)⟩,⟨Z1327,Z5050,Z1327,Z1327⟩,⟨(R u107 Z2274 107),Z5489,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3078 u64 64),(R Z6806 u88 88),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4373 u23 23) u27 27) u87 87),(R (R Z7733 u30 30) u92 92),(R u107 Z551 107)⟩,⟨(R Z1621 u93 93),(R (R Z5135 u27 27) u78 78),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2507 113),Z5610,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3373,(R Z7001 u30 30),Z3373,Z3373⟩⟩,⟨⟨(R u72 Z823 72),Z4578,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1885,(R (R Z5234 u23 23) u87 87),Z1885,Z1885⟩,⟨Z2670,Z5784,Z2670,Z2670⟩,⟨Z3616,(R (R (R Z7289 u64 64) u118 118) u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z139,Z3875,(R (R (R Z7433 u64 64) u88 88) u128 128),Z139⟩,⟨Z1099,Z4953,Z1099,Z1099⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5383,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2947,(R Z6472 u88 88),Z2947,Z2947⟩⟩,⟨⟨(R Z352 u87 87),(R Z4184 u78 78),(R Z7628 u118 118),(R Z352 u87 87)⟩,⟨Z1397,(R Z5068 u78 78),Z1397,Z1397⟩,⟨(R u109 Z2315 109),(R (R (R Z5522 u23 23) u27 27) u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3139 109),(R Z6859 u118 118),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z596,(R (R Z4412 u23 23) u87 87),(R (R Z7764 u92 92) u118 118),Z596⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5164 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2524 49),Z5650,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3436,(R (R Z7106 u64 64) u128 128),Z3436,Z3436⟩⟩,⟨⟨Z920,Z4630,Z920,Z920⟩,⟨Z1955,(R Z5254 u27 27),Z1955,Z1955⟩,⟨(R u49 Z2700 49),Z5836,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3672,(R Z7321 u16 16),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R (R Z7354 u16 16) u92 92),(R u65 Z23 65)⟩,⟨(R Z984 u87 87),Z4716,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2008,Z5291,Z2008,Z2008⟩,⟨Z2795,Z6036,Z2795,Z2795⟩⟩,⟨⟨(R u72 Z186 72),Z4064,(R Z7464 u118 118),(R u72 Z186 72)⟩,⟨Z1219,Z4986,Z1219,Z1219⟩,⟨(R u43 Z2221 43),Z5415,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u106 Z2989 106),(R (R Z6649 u64 64) u128 128),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4246,(R (R Z7657 u30 30) u88 88),(R u65 Z437 65)⟩,⟨Z1433,(R Z5099 u78 78),Z1433,Z1433⟩,⟨(R u109 Z2363 109),(R (R Z5558 u23 23) u87 87),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3235 u64 64),(R Z6936 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4464,(R (R Z7817 u64 64) u128 128),(R (R Z665 u78 78) u93 93)⟩,⟨(R u107 Z1818 107),(R Z5196 u27 27),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),(R Z5700 u27 27),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3500,Z7200,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,(R (R (R Z7391 u16 16) u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1001,(R Z4916 u78 78),Z1001,Z1001⟩,⟨Z2051,(R (R Z5331 u23 23) u87 87),Z2051,Z2051⟩,⟨(R Z2837 u87 87),(R (R Z6248 u16 16) u88 88),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u65 Z237 65),Z4116,(R (R (R Z7538 u30 30) u64 64) u128 128),(R u65 Z237 65)⟩,⟨(R Z1305 u93 93),Z5018,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2242,Z5442,Z2242,Z2242⟩,⟨(R u107 Z3041 107),(R (R Z6769 u16 16) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u106 Z501 106),Z4308,(R Z7695 u92 92),(R u106 Z501 106)⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z5119 u78 78),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨Z2483,(R (R Z5585 u23 23) u87 87),Z2483,Z2483⟩,⟨Z3324,(R (R Z6973 u30 30) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z774,(R Z4504 u27 27),Z774,Z774⟩,⟨Z1864,Z5218,Z1864,Z1864⟩,⟨Z2653,Z5764,Z2653,Z2653⟩,⟨Z3560,Z7246,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R Z7419 u118 118),(R u1 Z89 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4935,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u72 Z2085 72),(R Z5360 u27 27),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2872,(R Z6356 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u72 Z289 72),(R Z4150 u78 78),(R Z7589 u92 92),(R u72 Z289 72)⟩,⟨Z1339,Z5054,Z1339,Z1339⟩,⟨(R u107 Z2278 107),Z5505,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3102 u92 92),(R Z6823 u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4382 u23 23) u87 87),(R (R Z7739 u30 30) u92 92),(R u107 Z558 107)⟩,⟨Z1625,(R Z5149 u78 78),Z1625,Z1625⟩,⟨(R u113 Z2511 113),Z5615,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3382,Z7010,Z3382,Z3382⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4588,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1889,Z5239,Z1889,Z1889⟩,⟨Z2674,Z5788,Z2674,Z2674⟩,⟨Z3620,(R (R Z7295 u16 16) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3880,(R Z7440 u118 118),(R Z163 u8 8)⟩,⟨Z1107,Z4965,Z1107,Z1107⟩,⟨(R u106 Z2199 106),Z5389,(R u106 Z2199 106),(R u106 Z2199 106)⟩,⟨Z2959,(R (R (R Z6492 u64 64) u88 88) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u72 Z384 72),Z4196,(R (R Z7633 u88 88) u92 92),(R u72 Z384 72)⟩,⟨Z1404,(R Z5072 u78 78),Z1404,Z1404⟩,⟨(R u109 Z2325 109),(R (R (R Z5528 u23 23) u27 27) u87 87),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3179 u64 64),(R (R Z6877 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z609,(R (R Z4418 u23 23) u87 87),(R Z7774 u30 30),Z609⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5171 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),(R Z5664 u27 27),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3452,(R (R (R Z7169 u64 64) u118 118) u128 128),Z3452,Z3452⟩⟩,⟨⟨Z924,Z4644,Z924,Z924⟩,⟨Z1964,Z5268,Z1964,Z1964⟩,⟨(R u113 Z2725 113),Z5865,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3683,(R Z7326 u16 16),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3767,(R (R Z7360 u16 16) u92 92),(R u65 Z27 65)⟩,⟨Z989,Z4728,Z989,Z989⟩,⟨Z2028,Z5304,Z2028,Z2028⟩,⟨(R Z2811 u23 23),Z6072,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u1 Z195 1),Z4072,(R (R Z7482 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R (R Z1225 u8 8) u23 23),(R Z4992 u27 27),(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨(R u43 Z2225 43),(R (R (R Z5419 u23 23) u27 27) u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2994,(R (R Z6685 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R Z455 u105 105),(R (R Z4260 u23 23) u87 87),(R (R (R Z7666 u64 64) u88 88) u128 128),(R Z455 u105 105)⟩,⟨(R u29 Z1481 29),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5565 u23 23) u87 87),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3250,Z6944,Z3250,Z3250⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4474 u27 27),(R (R Z7836 u64 64) u128 128),(R (R Z695 u16 16) u30 30)⟩,⟨Z1833,Z5201,Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R Z5705 u27 27),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3517,(R Z7223 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R (R (R Z7396 u16 16) u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1005,(R Z4920 u78 78),Z1005,Z1005⟩,⟨Z2057,(R (R Z5337 u23 23) u87 87),Z2057,Z2057⟩,⟨Z2841,(R Z6281 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z256,Z4120,(R (R Z7560 u64 64) u128 128),Z256⟩,⟨Z1310,Z5028,Z1310,Z1310⟩,⟨(R u43 Z2250 43),Z5473,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3047,(R Z6781 u88 88),Z3047,Z3047⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4315 u23 23) u87 87),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u43 Z519 43)⟩,⟨Z1582,(R Z5124 u78 78),Z1582,Z1582⟩,⟨(R u49 Z2490 49),(R Z5591 u27 27),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3337,(R (R (R Z6981 u64 64) u88 88) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z809,Z4554,Z809,Z809⟩,⟨Z1870,(R (R (R Z5223 u23 23) u27 27) u87 87),Z1870,Z1870⟩,⟨Z2662,Z5769,Z2662,Z2662⟩,⟨Z3582,(R (R Z7253 u92 92) u118 118),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R (R Z7424 u88 88) u92 92),(R u65 Z115 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z4940 u27 27),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u72 Z2090 72),Z5374,(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z6401 u88 88),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4170 u78 78),(R (R Z7601 u30 30) u118 118),(R (R Z321 u8 8) u23 23)⟩,⟨Z1350,(R Z5058 u78 78),Z1350,Z1350⟩,⟨(R u45 Z2306 45),(R (R Z5512 u23 23) u87 87),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3108 45),(R (R Z6839 u30 30) u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z579,(R (R Z4392 u23 23) u87 87),(R (R (R Z7747 u64 64) u92 92) u128 128),Z579⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5154 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z5631,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3412,(R (R Z7026 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4604,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1918 109),Z5244,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2678,Z5809,Z2678,Z2678⟩,⟨Z3637,(R (R Z7303 u16 16) u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3884,(R Z7445 u92 92),(R Z167 u8 8)⟩,⟨Z1126,(R (R Z4970 u23 23) u87 87),Z1126,Z1126⟩,⟨(R u106 (R Z2203 u105 105) 106),Z5394,(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,⟨(R Z2971 u42 42),(R Z6545 u92 92),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4200 u23 23) u87 87),(R Z7641 u88 88),(R u72 Z392 72)⟩,⟨(R Z1410 u92 92),(R Z5078 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2329,(R (R Z5542 u23 23) u87 87),Z2329,Z2329⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z6905 u88 88),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4422 u27 27),(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z615 u92 92)⟩,⟨(R Z1756 u42 42),(R Z5176 u78 78),(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u49 Z2532 49),(R Z5669 u27 27),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3458,(R (R Z7179 u16 16) u30 30),Z3458,Z3458⟩⟩,⟨⟨Z931,Z4693,Z931,Z931⟩,⟨Z1976,Z5273,Z1976,Z1976⟩,⟨Z2742,Z5870,Z2742,Z2742⟩,⟨Z3694,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3738,(R (R Z7340 u16 16) u88 88),(R u1 Z8 1)⟩,⟨(R (R Z958 u23 23) u27 27),Z4700,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R Z1992 u118 118),Z5278,(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨Z2750,(R Z5984 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z176,(R Z4051 u78 78),(R Z7451 u92 92),Z176⟩,⟨(R (R Z1143 u88 88) u118 118),(R (R Z4976 u23 23) u87 87),(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨(R u43 Z2212 43),Z5402,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2979,(R Z6581 u30 30),Z2979,Z2979⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4207 u27 27),(R (R Z7647 u88 88) u92 92),(R (R u72 Z402 72) u88 88)⟩,⟨Z1426,(R Z5086 u78 78),Z1426,Z1426⟩,⟨(R u45 Z2338 45),(R (R Z5548 u23 23) u87 87),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3207 u128 128),(R (R Z6920 u16 16) u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4436,(R (R (R (R Z7793 u30 30) u64 64) u118 118) u128 128),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u106 Z1774 106),(R Z5188 u78 78),(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R u113 Z2557 113),(R Z5679 u27 27),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3467,(R Z7190 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3791,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z994,(R (R (R Z4907 u23 23) u78 78) u87 87),Z994,Z994⟩,⟨Z2043,Z5310,Z2043,Z2043⟩,⟨Z2819,(R (R Z6099 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z221 65),Z4088,(R (R Z7502 u88 88) u92 92),(R u65 Z221 65)⟩,⟨Z1283,(R Z5000 u27 27),Z1283,Z1283⟩,⟨(R u107 Z2235 107),(R (R Z5426 u23 23) u87 87),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3011 43),(R (R Z6708 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z476,Z4284,(R (R Z7683 u88 88) u118 118),Z476⟩,⟨Z1556,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1556,Z1556⟩,⟨Z2435,(R (R Z5578 u23 23) u87 87),Z2435,Z2435⟩,⟨(R Z3262 u128 128),(R Z6961 u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4493 u27 27),(R (R Z7848 u64 64) u128 128),(R Z747 u16 16)⟩,⟨Z1853,Z5207,Z1853,Z1853⟩,⟨Z2636,Z5756,Z2636,Z2636⟩,⟨Z3545,(R Z7230 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,Z7406,(R u65 Z66 65)⟩,⟨Z1018,(R Z4925 u27 27),Z1018,Z1018⟩,⟨(R Z2072 u8 8),Z5343,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2850,(R Z6304 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R Z271 u8 8),(R (R (R Z4133 u23 23) u78 78) u87 87),(R Z7570 u88 88),(R Z271 u8 8)⟩,⟨Z1321,Z5047,Z1321,Z1321⟩,⟨(R u107 (R u106 Z2271 106) 107),Z5483,(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,⟨(R Z3074 u64 64),(R Z6796 u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4360,(R Z7728 u118 118),(R u107 Z545 107)⟩,⟨Z1617,(R (R Z5130 u27 27) u78 78),Z1617,Z1617⟩,⟨(R u49 Z2499 49),(R Z5597 u27 27),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3357,(R Z6993 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u72 Z820 72),Z4570,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1880,(R (R Z5231 u23 23) u87 87),Z1880,Z1880⟩,⟨Z2667,Z5780,Z2667,Z2667⟩,⟨Z3613,(R (R (R Z7264 u30 30) u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R Z7429 u88 88),(R u65 Z127 65)⟩,⟨Z1095,Z4949,Z1095,Z1095⟩,⟨(R u72 Z2095 72),Z5380,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R u113 Z2937 113),(R (R Z6457 u30 30) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u72 Z333 72),(R Z4177 u78 78),(R (R Z7617 u64 64) u128 128),(R u72 Z333 72)⟩,⟨(R Z1356 u92 92),(R Z5064 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2311 45),(R (R Z5518 u23 23) u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6850 u30 30),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4409 u23 23) u87 87),(R (R Z7759 u92 92) u118 118),(R Z591 u16 16)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5160 u78 78),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2521 113),Z5647,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3432,(R Z7055 u16 16),Z3432,Z3432⟩⟩,⟨⟨Z905,Z4618,Z905,Z905⟩,⟨Z1943,(R Z5250 u27 27),Z1943,Z1943⟩,⟨(R u49 Z2687 49),Z5828,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3656,(R Z7315 u16 16),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R (R Z7349 u16 16) u118 118),(R u65 Z20 65)⟩,⟨Z971,Z4706,Z971,Z971⟩,⟨Z1996,Z5284,Z1996,Z1996⟩,⟨Z2759,Z6020,Z2759,Z2759⟩⟩,⟨⟨Z181,Z4058,(R Z7456 u30 30),Z181⟩,⟨Z1212,Z4981,Z1212,Z1212⟩,⟨(R u43 Z2217 43),Z5411,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u106 Z2986 106),(R Z6616 u118 118),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u1 Z408 1),Z4234,(R (R Z7654 u30 30) u88 88),(R u1 Z408 1)⟩,⟨Z1430,(R (R Z5090 u27 27) u78 78),Z1430,Z1430⟩,⟨(R u109 Z2358 109),(R (R Z5555 u23 23) u87 87),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3211,Z6933,Z3211,Z3211⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4452,(R Z7804 u118 118),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u43 Z1789 43),(R Z5192 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2588 49),(R Z5686 u27 27),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3495,Z7194,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R (R (R Z7387 u16 16) u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z998,(R Z4912 u78 78),Z998,Z998⟩,⟨Z2048,(R (R Z5327 u23 23) u87 87),Z2048,Z2048⟩,⟨Z2834,(R Z6156 u118 118),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z231 65),Z4104,(R Z7526 u92 92),(R u65 Z231 65)⟩,⟨(R Z1301 u93 93),Z5014,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z2239 107),(R (R Z5430 u23 23) u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3033 107),(R Z6722 u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u106 Z495 106),Z4296,(R (R Z7688 u30 30) u92 92),(R u106 Z495 106)⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R Z5115 u27 27) u78 78),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5582 u23 23) u87 87),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3321,(R (R Z6970 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z758,(R Z4497 u27 27),Z758,Z758⟩,⟨Z1861,Z5213,Z1861,Z1861⟩,⟨Z2648,Z5760,Z2648,Z2648⟩,⟨Z3553,Z7240,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3847,(R Z7413 u92 92),(R u65 Z70 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4932,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2080,Z5351,Z2080,Z2080⟩,⟨Z2859,Z6332,Z2859,Z2859⟩⟩,⟨⟨(R u72 Z277 72),(R Z4140 u78 78),Z7580,(R u72 Z277 72)⟩,⟨(R Z1330 u30 30),Z5051,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2275 107),Z5499,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3099 u128 128),(R (R Z6819 u88 88) u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4374 u23 23) u27 27) u87 87),(R (R Z7734 u30 30) u92 92),(R u107 Z554 107)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5136 u27 27) u78 78),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2508 113),Z5612,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,(R Z7003 u30 30),Z3375,Z3375⟩⟩,⟨⟨(R Z826 u78 78),Z4582,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1886,(R Z5235 u27 27),Z1886,Z1886⟩,⟨Z2671,Z5785,Z2671,Z2671⟩,⟨Z3617,(R (R Z7292 u64 64) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z141,Z3876,(R Z7434 u92 92),Z141⟩,⟨Z1101,(R Z4954 u27 27),Z1101,Z1101⟩,⟨(R u106 Z2196 106),Z5385,(R u106 Z2196 106),(R u106 Z2196 106)⟩,⟨Z2950,(R Z6476 u88 88),Z2950,Z2950⟩⟩,⟨⟨(R u72 Z380 72),(R Z4186 u78 78),(R (R (R Z7629 u64 64) u118 118) u128 128),(R u72 Z380 72)⟩,⟨Z1399,(R Z5069 u78 78),Z1399,Z1399⟩,⟨(R u109 Z2316 109),(R (R (R Z5523 u23 23) u27 27) u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3143 109),(R (R Z6868 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z602,(R (R Z4414 u23 23) u87 87),(R (R (R (R Z7765 u64 64) u92 92) u118 118) u128 128),Z602⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5168 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2525 49),Z5651,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3437,(R (R (R Z7117 u64 64) u88 88) u128 128),Z3437,Z3437⟩⟩,⟨⟨Z921,Z4636,Z921,Z921⟩,⟨Z1956,(R Z5255 u27 27),Z1956,Z1956⟩,⟨(R u113 Z2718 113),Z5837,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3675,(R (R Z7322 u16 16) u92 92),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R (R Z7356 u16 16) u92 92),(R u65 Z24 65)⟩,⟨(R Z985 u87 87),Z4720,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2012,Z5294,Z2012,Z2012⟩,⟨Z2801,(R Z6040 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z187,(R (R Z4066 u23 23) u87 87),(R (R Z7467 u64 64) u128 128),Z187⟩,⟨(R (R Z1222 u8 8) u23 23),Z4987,(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨(R u43 Z2222 43),Z5416,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2990,(R Z6660 u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z440 65),Z4248,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R u65 Z440 65)⟩,⟨(R Z1434 u27 27),(R Z5101 u78 78),(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5561 u23 23) u87 87),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3236 u64 64),(R Z6937 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4466,(R (R Z7822 u64 64) u128 128),(R (R Z692 u16 16) u30 30)⟩,⟨(R u107 Z1819 107),Z5198,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),(R Z5701 u27 27),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3501,(R (R Z7201 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R (R Z7392 u16 16) u118 118),(R u1 Z42 1)⟩,⟨Z1002,(R Z4917 u78 78),Z1002,Z1002⟩,⟨Z2052,(R (R Z5333 u23 23) u87 87),Z2052,Z2052⟩,⟨(R Z2838 u87 87),(R (R Z6260 u16 16) u30 30),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u65 Z239 65),Z4117,(R (R Z7551 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R Z1306 u93 93),Z5019,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2247 43),(R Z5446 u27 27),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3042 107),(R (R Z6775 u16 16) u118 118),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u106 Z505 106),Z4310,(R (R (R Z7696 u64 64) u92 92) u128 128),(R u106 Z505 106)⟩,⟨Z1572,(R Z5120 u78 78),Z1572,Z1572⟩,⟨(R Z2484 u128 128),(R (R Z5586 u23 23) u87 87),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3325,(R Z6974 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z775,(R Z4508 u27 27),Z775,Z775⟩,⟨Z1866,Z5219,Z1866,Z1866⟩,⟨Z2654,Z5765,Z2654,Z2654⟩,⟨Z3561,(R (R Z7247 u64 64) u128 128),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,Z7421,(R u1 Z91 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4936,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2086,(R Z5361 u27 27),Z2086,Z2086⟩,⟨(R (R (R Z2888 u88 88) u118 118) u128 128),(R Z6364 u92 92),(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4152 u78 78),(R (R Z7593 u92 92) u118 118),(R Z298 u78 78)⟩,⟨Z1340,Z5055,Z1340,Z1340⟩,⟨(R u45 Z2299 45),Z5507,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z6824 u88 88),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z559,(R (R Z4384 u23 23) u87 87),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z559⟩,⟨Z1630,(R Z5150 u78 78),Z1630,Z1630⟩,⟨(R u113 Z2512 113),Z5616,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3384,(R Z7012 u118 118),Z3384,Z3384⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4592,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1890,Z5240,Z1890,Z1890⟩,⟨Z2675,Z5791,Z2675,Z2675⟩,⟨Z3632,(R (R Z7297 u16 16) u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3881,Z7442,(R Z164 u8 8)⟩,⟨Z1108,(R (R Z4966 u23 23) u87 87),Z1108,Z1108⟩,⟨(R u106 Z2200 106),Z5390,(R u106 Z2200 106),(R u106 Z2200 106)⟩,⟨Z2961,(R Z6520 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4197 u23 23) u87 87),(R (R Z7634 u30 30) u88 88),(R u72 Z386 72)⟩,⟨(R Z1407 u92 92),(R (R (R Z5074 u23 23) u78 78) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2326 109),(R (R (R Z5529 u23 23) u27 27) u87 87),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z6882 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4419 u23 23) u87 87),(R (R (R Z7775 u30 30) u64 64) u128 128),(R Z612 u92 92)⟩,⟨Z1731,(R Z5173 u78 78),Z1731,Z1731⟩,⟨(R u49 Z2529 49),(R Z5665 u27 27),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3454,(R Z7173 u16 16),Z3454,Z3454⟩⟩,⟨⟨Z926,Z4648,Z926,Z926⟩,⟨Z1965,Z5269,Z1965,Z1965⟩,⟨(R u113 Z2726 113),Z5866,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3684,(R Z7327 u16 16),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3769,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u65 Z28 65)⟩,⟨Z990,Z4730,Z990,Z990⟩,⟨Z2029,Z5306,Z2029,Z2029⟩,⟨(R Z2812 u23 23),Z6076,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4074 u27 27),(R Z7484 u118 118),(R u1 Z200 1)⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z4993 u27 27),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u107 Z2227 107),(R (R Z5421 u23 23) u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2999,(R Z6692 u118 118),Z2999,Z2999⟩⟩,⟨⟨Z459,(R Z4268 u27 27),(R (R (R Z7672 u64 64) u88 88) u128 128),Z459⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R (R Z5106 u23 23) u78 78) u87 87),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5569 u23 23) u87 87),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3252,(R (R Z6945 u64 64) u128 128),Z3252,Z3252⟩⟩,⟨⟨(R Z696 u30 30),(R Z4475 u27 27),(R (R (R Z7839 u64 64) u118 118) u128 128),(R Z696 u30 30)⟩,⟨Z1837,Z5203,Z1837,Z1837⟩,⟨(R u113 Z2614 113),(R Z5706 u27 27),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3519,(R (R Z7226 u64 64) u128 128),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R (R (R Z7397 u16 16) u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1006,Z4921,Z1006,Z1006⟩,⟨Z2060,(R (R Z5338 u23 23) u87 87),Z2060,Z2060⟩,⟨Z2843,(R Z6284 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z267,(R Z4124 u78 78),(R (R (R Z7563 u64 64) u118 118) u128 128),Z267⟩,⟨Z1311,Z5032,Z1311,Z1311⟩,⟨(R u43 Z2251 43),Z5474,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3052,Z6785,Z3052,Z3052⟩⟩,⟨⟨(R u43 Z521 43),Z4318,(R Z7708 u118 118),(R u43 Z521 43)⟩,⟨(R u29 Z1588 29),(R Z5125 u78 78),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u49 Z2491 49),(R Z5593 u27 27),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3339,Z6984,Z3339,Z3339⟩⟩,⟨⟨Z810,Z4556,Z810,Z810⟩,⟨Z1875,(R (R Z5225 u23 23) u87 87),Z1875,Z1875⟩,⟨Z2663,Z5771,Z2663,Z2663⟩,⟨Z3589,(R Z7255 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3862,(R (R Z7425 u30 30) u88 88),(R u65 Z116 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z4942,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u72 Z2091 72),Z5375,(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨(R (R (R Z2892 u88 88) u118 118) u128 128),(R Z6404 u88 88),(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R (R Z2892 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4172 u78 78),(R (R (R Z7604 u30 30) u64 64) u128 128),(R (R Z323 u8 8) u23 23)⟩,⟨Z1351,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1351,Z1351⟩,⟨(R u45 Z2307 45),(R (R Z5513 u23 23) u87 87),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 Z3111 45),(R Z6843 u92 92),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4396 u23 23) u87 87),(R (R (R Z7753 u64 64) u92 92) u128 128),(R Z586 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5155 u78 78),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),Z5643,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3415,(R (R Z7030 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4608,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1924 109),Z5245,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2679,Z5813,Z2679,Z2679⟩,⟨Z3639,(R Z7305 u16 16),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3885,(R Z7447 u92 92),(R u72 Z172 72)⟩,⟨Z1127,(R (R Z4971 u23 23) u87 87),Z1127,Z1127⟩,⟨(R u106 (R Z2204 u105 105) 106),Z5396,(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,⟨Z2973,(R Z6552 u92 92),Z2973,Z2973⟩⟩,⟨⟨(R u72 Z394 72),Z4202,(R (R (R Z7642 u64 64) u88 88) u128 128),(R u72 Z394 72)⟩,⟨(R Z1411 u92 92),(R Z5079 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2331 45),(R (R Z5543 u23 23) u87 87),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3191,(R Z6913 u118 118),Z3191,Z3191⟩⟩,⟨⟨(R Z616 u92 92),(R Z4423 u27 27),(R Z7782 u30 30),(R Z616 u92 92)⟩,⟨(R u106 Z1768 106),(R Z5183 u78 78),(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R u113 Z2550 113),(R Z5670 u27 27),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3460,(R (R Z7184 u16 16) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z932,Z4694,Z932,Z932⟩,⟨Z1982,Z5274,Z1982,Z1982⟩,⟨Z2743,Z5871,Z2743,Z2743⟩,⟨Z3716,(R (R (R Z7333 u16 16) u88 88) u92 92),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3739,(R (R Z7341 u16 16) u88 88),(R u1 Z9 1)⟩,⟨(R Z959 u23 23),Z4701,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1993 u118 118),Z5281,(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨Z2754,(R Z5992 u92 92),Z2754,Z2754⟩⟩,⟨⟨(R u72 Z178 72),(R Z4052 u78 78),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u72 Z178 72)⟩,⟨(R (R Z1144 u88 88) u118 118),(R (R Z4977 u23 23) u87 87),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨(R u43 Z2213 43),Z5408,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2983,(R (R Z6588 u30 30) u118 118),Z2983,Z2983⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R Z4208 u27 27),(R (R (R Z7648 u88 88) u92 92) u118 118),(R (R u72 Z403 72) u88 88)⟩,⟨Z1427,(R Z5087 u78 78),Z1427,Z1427⟩,⟨(R u45 Z2339 45),(R (R Z5549 u23 23) u87 87),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3208 u118 118) u128 128),(R (R Z6923 u16 16) u30 30),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R u45 Z631 45),Z4438,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u45 Z631 45)⟩,⟨(R u106 Z1775 106),(R Z5189 u78 78),(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R u113 Z2558 113),(R Z5682 u27 27),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3488,Z7191,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R (R Z7373 u16 16) u118 118),(R u65 Z34 65)⟩,⟨Z995,(R Z4908 u78 78),Z995,Z995⟩,⟨Z2044,Z5311,Z2044,Z2044⟩,⟨Z2821,(R (R Z6100 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z225 65),Z4089,(R Z7506 u88 88),(R u65 Z225 65)⟩,⟨Z1284,(R Z5001 u27 27),Z1284,Z1284⟩,⟨(R u107 Z2236 107),(R (R Z5427 u23 23) u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3016 43),(R (R Z6712 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z483 u42 42),Z4293,(R (R (R (R Z7684 u64 64) u88 88) u118 118) u128 128),(R Z483 u42 42)⟩,⟨Z1558,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1558,Z1558⟩,⟨(R Z2456 u64 64),(R (R Z5579 u23 23) u87 87),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3263,(R Z6962 u30 30),Z3263,Z3263⟩⟩,⟨⟨(R Z748 u16 16),(R Z4494 u27 27),(R (R (R Z7850 u64 64) u118 118) u128 128),(R Z748 u16 16)⟩,⟨Z1856,(R (R Z5208 u23 23) u87 87),Z1856,Z1856⟩,⟨Z2645,Z5757,Z2645,Z2645⟩,⟨Z3546,(R (R Z7234 u88 88) u118 118),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3831,(R (R Z7410 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1019,Z4927,Z1019,Z1019⟩,⟨Z2076,Z5347,Z2076,Z2076⟩,⟨Z2852,(R Z6312 u92 92),Z2852,Z2852⟩⟩,⟨⟨Z272,(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R Z7574 u88 88) u118 118),Z272⟩,⟨Z1322,Z5048,Z1322,Z1322⟩,⟨(R u107 (R u106 Z2272 106) 107),Z5485,(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,⟨(R Z3075 u64 64),Z6801,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4370 u23 23) u87 87),(R (R (R Z7729 u64 64) u118 118) u128 128),(R u107 Z547 107)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5131 u27 27) u78 78),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2505 49),Z5608,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3359,(R (R Z6997 u92 92) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u72 Z821 72),Z4572,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1882,(R (R Z5232 u23 23) u87 87),Z1882,Z1882⟩,⟨Z2668,Z5782,Z2668,Z2668⟩,⟨Z3614,(R Z7268 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R (R Z7430 u88 88) u118 118),(R u65 Z128 65)⟩,⟨Z1096,Z4951,Z1096,Z1096⟩,⟨Z2096,Z5381,Z2096,Z2096⟩,⟨(R Z2942 u105 105),(R (R Z6460 u30 30) u88 88),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨(R u72 Z335 72),(R Z4179 u78 78),(R (R Z7622 u64 64) u128 128),(R u72 Z335 72)⟩,⟨(R Z1357 u92 92),(R Z5065 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2312 45),(R (R Z5519 u23 23) u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3134 109),(R Z6851 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z592,(R (R Z4410 u23 23) u87 87),(R Z7761 u92 92),Z592⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z5161 u78 78),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨Z2522,Z5648,Z2522,Z2522⟩,⟨Z3433,(R (R (R Z7067 u16 16) u64 64) u128 128),Z3433,Z3433⟩⟩,⟨⟨Z906,Z4620,Z906,Z906⟩,⟨Z1947,(R Z5251 u27 27),Z1947,Z1947⟩,⟨(R u49 Z2688 49),Z5830,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3660,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R (R (R Z7352 u16 16) u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z982,Z4708,Z982,Z982⟩,⟨Z2000,Z5285,Z2000,Z2000⟩,⟨Z2787,(R (R Z6025 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z184 72),Z4060,(R Z7459 u30 30),(R u72 Z184 72)⟩,⟨Z1214,Z4982,Z1214,Z1214⟩,⟨(R u43 Z2218 43),Z5413,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2987,(R (R Z6628 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z414 1),Z4236,(R (R Z7655 u30 30) u88 88),(R u1 Z414 1)⟩,⟨Z1431,(R Z5094 u78 78),Z1431,Z1431⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z5556 u23 23) u87 87),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3232 u64 64),(R Z6934 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4456,(R Z7813 u118 118),(R u109 Z657 109)⟩,⟨(R u43 Z1792 43),(R (R Z5194 u23 23) u87 87),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2600,(R Z5692 u27 27),Z2600,Z2600⟩,⟨Z3496,Z7196,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R (R Z7388 u16 16) u118 118),(R u1 Z39 1)⟩,⟨Z999,(R Z4913 u78 78),Z999,Z999⟩,⟨Z2049,(R (R (R Z5328 u23 23) u27 27) u87 87),Z2049,Z2049⟩,⟨(R Z2835 u87 87),(R (R Z6168 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z232 65),Z4108,(R Z7529 u92 92),(R u65 Z232 65)⟩,⟨(R Z1302 u93 93),Z5016,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2240 107),Z5438,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3035 107),(R (R Z6747 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z499,Z4299,(R Z7691 u92 92),Z499⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5117 u78 78),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5583 u23 23) u87 87),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3322,(R Z6971 u88 88),Z3322,Z3322⟩⟩,⟨⟨Z772,(R Z4499 u27 27),Z772,Z772⟩,⟨Z1862,Z5214,Z1862,Z1862⟩,⟨Z2650,Z5761,Z2650,Z2650⟩,⟨Z3557,Z7242,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3848,(R Z7414 u30 30),(R u65 Z71 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4933,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u72 Z2082 72),(R Z5353 u27 27),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R Z2861 u64 64),(R Z6336 u118 118),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4142 u27 27) u78 78),(R Z7584 u118 118),(R u72 Z285 72)⟩,⟨(R Z1333 u30 30),Z5052,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2276 107),Z5502,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z6820 u30 30) u88 88),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4375 u23 23) u27 27) u87 87),(R (R Z7736 u30 30) u92 92),(R u107 Z556 107)⟩,⟨(R Z1623 u87 87),(R (R Z5137 u27 27) u78 78),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2509 113),Z5613,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3378,(R (R Z7005 u30 30) u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4584,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1887,Z5237,Z1887,Z1887⟩,⟨Z2672,Z5786,Z2672,Z2672⟩,⟨Z3618,(R Z7293 u16 16),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z161,Z3878,Z7436,Z161⟩,⟨Z1102,Z4958,Z1102,Z1102⟩,⟨(R u106 Z2197 106),Z5386,(R u106 Z2197 106),(R u106 Z2197 106)⟩,⟨Z2953,(R (R Z6480 u88 88) u118 118),Z2953,Z2953⟩⟩,⟨⟨(R u72 Z381 72),(R Z4188 u78 78),(R (R Z7631 u64 64) u128 128),(R u72 Z381 72)⟩,⟨Z1401,(R Z5070 u78 78),Z1401,Z1401⟩,⟨(R u109 Z2317 109),(R (R (R Z5524 u23 23) u27 27) u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3145 109),Z6869,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z604,(R (R Z4416 u23 23) u87 87),(R (R (R Z7768 u64 64) u92 92) u128 128),Z604⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5169 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),Z5652,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3439,(R (R (R Z7136 u64 64) u92 92) u128 128),Z3439,Z3439⟩⟩,⟨⟨Z922,Z4640,Z922,Z922⟩,⟨Z1959,(R Z5256 u27 27),Z1959,Z1959⟩,⟨(R u113 Z2719 113),Z5863,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3680,(R (R Z7323 u16 16) u30 30),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R (R Z7357 u16 16) u92 92),(R u65 Z25 65)⟩,⟨Z986,Z4724,Z986,Z986⟩,⟨Z2017,Z5297,Z2017,Z2017⟩,⟨Z2804,Z6044,Z2804,Z2804⟩⟩,⟨⟨Z191,(R (R Z4068 u23 23) u87 87),(R (R Z7473 u64 64) u128 128),Z191⟩,⟨(R Z1223 u23 23),Z4988,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u43 Z2223 43),Z5417,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u106 Z2991 106),(R (R Z6669 u64 64) u128 128),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4250,(R (R Z7663 u88 88) u118 118),(R u65 Z446 65)⟩,⟨(R Z1437 u27 27),(R (R (R Z5102 u23 23) u78 78) u87 87),(R Z1437 u27 27),(R Z1437 u27 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5563 u23 23) u87 87),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3237,Z6938,Z3237,Z3237⟩⟩,⟨⟨(R Z693 u16 16),Z4468,(R (R Z7826 u64 64) u128 128),(R Z693 u16 16)⟩,⟨(R u107 Z1827 107),Z5199,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),(R Z5703 u27 27),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3505,(R Z7215 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,(R (R Z7393 u16 16) u118 118),(R u1 Z43 1)⟩,⟨Z1003,(R Z4918 u78 78),Z1003,Z1003⟩,⟨Z2054,(R (R Z5335 u23 23) u87 87),Z2054,Z2054⟩,⟨(R Z2839 u87 87),(R Z6264 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z244,Z4118,Z7552,Z244⟩,⟨Z1307,Z5020,Z1307,Z1307⟩,⟨(R u43 Z2248 43),(R Z5449 u27 27),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3044 107),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4313 u23 23) u87 87),(R Z7697 u30 30),(R Z506 u78 78)⟩,⟨(R u29 Z1575 29),(R Z5122 u78 78),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R Z2485 u128 128),(R Z5588 u27 27),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3326,(R (R Z6978 u88 88) u118 118),Z3326,Z3326⟩⟩,⟨⟨Z776,(R Z4510 u27 27),Z776,Z776⟩,⟨Z1867,Z5221,Z1867,Z1867⟩,⟨Z2659,Z5766,Z2659,Z2659⟩,⟨Z3566,(R (R Z7248 u30 30) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3859,(R (R Z7422 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1042,(R (R Z4938 u23 23) u87 87),Z1042,Z1042⟩,⟨(R u72 Z2088 72),(R Z5362 u27 27),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨(R (R Z2889 u88 88) u118 118),Z6372,(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩,⟨⟨Z300,(R Z4156 u78 78),(R (R (R Z7596 u64 64) u92 92) u128 128),Z300⟩,⟨Z1342,Z5056,Z1342,Z1342⟩,⟨(R u45 Z2300 45),(R (R (R Z5509 u23 23) u27 27) u87 87),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z6825 u88 88) u118 118),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z565,(R (R Z4388 u23 23) u87 87),(R (R Z7744 u92 92) u118 118),Z565⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5152 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),Z5624,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3385,(R (R Z7015 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4596,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1892 45),Z5242,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2676,Z5795,Z2676,Z2676⟩,⟨Z3633,(R (R Z7298 u16 16) u30 30),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z165,Z3882,(R (R Z7443 u64 64) u128 128),Z165⟩,⟨Z1111,(R (R (R Z4967 u23 23) u27 27) u87 87),Z1111,Z1111⟩,⟨(R u106 Z2201 106),Z5392,(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨Z2964,(R (R Z6532 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R u72 Z388 72),(R (R Z4198 u23 23) u87 87),(R Z7635 u88 88),(R u72 Z388 72)⟩,⟨(R Z1408 u92 92),(R Z5075 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2327 109),(R (R (R Z5530 u23 23) u27 27) u87 87),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3181 u30 30) u64 64),Z6902,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z613,(R (R Z4420 u23 23) u87 87),(R Z7776 u30 30),Z613⟩,⟨Z1754,(R Z5174 u78 78),Z1754,Z1754⟩,⟨(R u49 Z2530 49),(R Z5667 u27 27),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3455,(R Z7175 u16 16),Z3455,Z3455⟩⟩,⟨⟨Z927,Z4656,Z927,Z927⟩,⟨Z1968,Z5270,Z1968,Z1968⟩,⟨(R Z2731 u118 118),Z5867,(R Z2731 u118 118),(R Z2731 u118 118)⟩,⟨Z3686,(R (R Z7328 u16 16) u118 118),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3771,(R (R Z7362 u16 16) u30 30),(R u65 Z29 65)⟩,⟨Z991,Z4732,Z991,Z991⟩,⟨Z2032,Z5307,Z2032,Z2032⟩,⟨Z2815,Z6092,Z2815,Z2815⟩⟩,⟨⟨(R u1 Z201 1),(R Z4076 u27 27),(R (R (R Z7485 u64 64) u118 118) u128 128),(R u1 Z201 1)⟩,⟨(R Z1227 u8 8),(R Z4994 u27 27),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u107 Z2228 107),(R (R Z5422 u23 23) u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3002 43),(R Z6696 u118 118),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z460,Z4274,(R Z7673 u88 88),Z460⟩,⟨(R (R u29 Z1490 29) u30 30),(R (R (R Z5107 u23 23) u78 78) u87 87),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5570 u23 23) u87 87),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3258 u128 128),(R (R Z6958 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4476 u27 27),(R (R Z7841 u64 64) u128 128),(R (R Z697 u16 16) u30 30)⟩,⟨Z1847,Z5204,Z1847,Z1847⟩,⟨(R u113 Z2616 113),(R Z5707 u27 27),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3521,(R Z7227 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R Z7399 u88 88),(R u65 Z63 65)⟩,⟨Z1007,Z4922,Z1007,Z1007⟩,⟨Z2061,(R (R Z5339 u23 23) u87 87),Z2061,Z2061⟩,⟨Z2844,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R Z268 u8 8),(R Z4126 u78 78),(R Z7567 u88 88),(R Z268 u8 8)⟩,⟨Z1315,Z5034,Z1315,Z1315⟩,⟨(R u43 Z2252 43),Z5476,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3056,Z6788,Z3056,Z3056⟩⟩,⟨⟨(R u43 Z525 43),Z4340,(R (R Z7711 u64 64) u128 128),(R u43 Z525 43)⟩,⟨Z1604,(R Z5126 u78 78),Z1604,Z1604⟩,⟨(R u49 Z2492 49),(R Z5594 u27 27),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3351,(R Z6988 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u72 Z811 72),Z4558,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1876,(R (R Z5226 u23 23) u87 87),Z1876,Z1876⟩,⟨Z2664,Z5772,Z2664,Z2664⟩,⟨Z3591,(R (R (R Z7256 u64 64) u92 92) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,(R Z7426 u88 88),(R u65 Z117 65)⟩,⟨(R Z1091 u87 87),Z4943,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2092,Z5377,Z2092,Z2092⟩,⟨(R u49 Z2902 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4173 u78 78),(R Z7608 u118 118),(R u72 Z328 72)⟩,⟨Z1352,(R Z5060 u78 78),Z1352,Z1352⟩,⟨(R u45 Z2308 45),(R (R Z5514 u23 23) u87 87),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 Z3113 45),(R Z6846 u92 92),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4402 u23 23) u87 87),(R Z7754 u92 92),(R Z587 u16 16)⟩,⟨Z1654,(R Z5156 u78 78),Z1654,Z1654⟩,⟨(R u113 Z2517 113),Z5644,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3417,(R (R (R Z7033 u64 64) u118 118) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z883,Z4612,Z883,Z883⟩,⟨(R u109 Z1925 109),Z5246,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2680,Z5814,Z2680,Z2680⟩,⟨Z3641,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3886,(R Z7448 u92 92),(R u72 Z173 72)⟩,⟨Z1129,(R (R Z4972 u23 23) u87 87),Z1129,Z1129⟩,⟨(R u106 (R Z2205 u105 105) 106),Z5398,(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,⟨(R u106 Z2975 106),(R (R Z6556 u92 92) u118 118),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u72 Z397 72),Z4204,(R (R (R Z7643 u30 30) u88 88) u92 92),(R u72 Z397 72)⟩,⟨Z1412,(R Z5083 u78 78),Z1412,Z1412⟩,⟨(R u45 Z2332 45),(R (R Z5544 u23 23) u87 87),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3203,(R (R Z6916 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R Z617 u92 92),(R Z4424 u27 27),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z617 u92 92)⟩,⟨Z1770,(R Z5184 u78 78),Z1770,Z1770⟩,⟨(R u113 Z2551 113),(R Z5671 u27 27),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3462,(R Z7186 u16 16),Z3462,Z3462⟩⟩,⟨⟨Z933,Z4695,Z933,Z933⟩,⟨Z1987,Z5275,Z1987,Z1987⟩,⟨Z2745,Z5872,Z2745,Z2745⟩,⟨Z3719,(R (R (R Z7334 u16 16) u30 30) u88 88),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39718 ok39718)
