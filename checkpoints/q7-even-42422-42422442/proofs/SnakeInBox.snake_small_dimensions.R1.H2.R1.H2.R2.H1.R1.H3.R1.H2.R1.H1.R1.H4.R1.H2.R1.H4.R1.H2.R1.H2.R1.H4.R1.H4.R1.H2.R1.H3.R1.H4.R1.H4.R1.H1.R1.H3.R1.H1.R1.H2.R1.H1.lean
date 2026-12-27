import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s35383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 1062939679261163556) (lf 57349)) (node (lf 131404458762415) (lf 8264961083723387158552) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781650092566125297806) (lf 864791189114060854) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438094895) (lf 116009885696042) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 11879440521) (lf 927848735823216664) (lf 882798990016872490) (lf 11879440521)) (node (lf 34638441930791) (lf 92364077334558) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023623) (lf 954865384040333370) (lf 2023623) (lf 2023623)) (node (lf 13724936103172250681444) (lf 17181597756) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1810581) (lf 864793393975787578) (lf 8707746006181656166450) (lf 1810581)) (node (lf 35738356211759) (lf 113258154016798) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843423) (lf 8855446071655795523656) (lf 1843423) (lf 1843423)) (node (lf 141303956119745) (lf 6567833598545164107784) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 57728186064937) (lf 1080980471888609364) (lf 8781695128555888640080) (lf 57728186064937)) (node (lf 13893181639) (lf 92367433072680) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 1004396184519131144) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309873) (lf 8781505941087655018510) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2617368583) (lf 3309929) (lf 8781713118765142343716) (lf 2617368583)) (node (lf 4362477615) (lf 864774696439644184) (lf 4362477615) (lf 4362477615)) (node (lf 12396716473473078755400) (lf 1080963973643862070) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856913489) (lf 1071979318270083114) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46730922074117) (lf 107214597963806) (lf 8707908131370195288106) (lf 46730922074117)) (node (lf 1107986125593821334) (lf 95665967710238) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564368585) (lf 9150485886046581620800) (lf 14564368585) (lf 14564368585)) (node (lf 16577781943) (lf 140753059438696) (lf 16577781943) (lf 16577781943))) (node (node (lf 352291) (lf 954868685058244672) (lf 140751447654456) (lf 352291)) (node (lf 106115691405495) (lf 6715398561528040243240) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990885) (lf 1080980466318344268) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 882780298319200264) (lf 3326211) (lf 3326211))) (node (node (lf 1044931881915941000) (lf 123158389571680) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 48933166948361) (lf 1080956277868068904) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835915945) (lf 950352989393338382) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522875) (lf 792714902036152340) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205143286557491204) (lf 3408249) (lf 1062940778772758566) (lf 9740205143286557491204)) (node (lf 12953460905) (lf 927825091357147160) (lf 12953460905) (lf 12953460905)) (node (lf 1728659) (lf 1080963974449463350) (lf 1728659) (lf 1728659)) (node (lf 141303419363561) (lf 1062946276331118640) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3691192343) (lf 10939760670) (lf 855780690384879664) (lf 3691192343)) (node (lf 11511308765289750265880) (lf 1008908577555300382) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1007691) (lf 8265096213702441074752) (lf 1007691) (lf 1007691)) (node (lf 141303956185305) (lf 6493920521460625080328) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 100617059377319) (lf 109962102145096) (lf 140750642249788) (lf 100617059377319)) (node (lf 4362575929) (lf 819747499614322728) (lf 4362575929) (lf 4362575929)) (node (lf 7852597349) (lf 8855446074954330406990) (lf 7852597349) (lf 7852597349)) (node (lf 3293455) (lf 8707800026287440527368) (lf 3293455) (lf 3293455))) (node (node (lf 7315365931) (lf 83567984230424) (lf 7315365931) (lf 7315365931)) (node (lf 8560226109437932765320) (lf 7600923345159537033262) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 1062965520469164052) (lf 7449976939) (lf 7449976939)) (node (lf 3408201) (lf 747687702123823140) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2885804043) (lf 3383707) (lf 792726996664057898) (lf 2885804043)) (node (lf 102816619585683) (lf 954846692342661144) (lf 102816619585683) (lf 102816619585683)) (node (lf 974937) (lf 8265042167208377647162) (lf 974937) (lf 974937)) (node (lf 8892402629997261095088) (lf 129757338239032) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 84122774184073) (lf 1008913530592428078) (lf 8707800048277673082928) (lf 84122774184073)) (node (lf 138001260109995) (lf 954873077803057182) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056347) (lf 954873077803089992) (lf 2056347) (lf 2056347)) (node (lf 16846250171) (lf 747672308692598792) (lf 16846250171) (lf 16846250171))) (node (node (lf 31338833174565) (lf 116561319460940) (lf 9002893917958615629886) (lf 31338833174565)) (node (lf 1613893) (lf 864783495753891880) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 1117009264277127252) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 8707610878401625505806) (lf 3195173) (lf 3195173))) (node (node (lf 25841409253391) (lf 756688308603781144) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124504285802504266) (lf 8265096203806836424750) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 8389533805) (lf 140751649669156) (lf 8389533805) (lf 8389533805)) (node (lf 3342673) (lf 7010555471708161441828) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1153025969217847332) (lf 1204359)) (node (lf 105015105904783) (lf 819738703521300504) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523156041) (lf 8855301946572114755638) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192058063) (lf 950363986388828202) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1712265) (lf 1080953530968047640) (lf 1071950177185005610) (lf 1712265)) (node (lf 93696104730989123407855638) (lf 1080956277062172702) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 1008908579568877626) (lf 1777753) (lf 1777753)) (node (lf 16712114405) (lf 1062972120357503038) (lf 16712114405) (lf 16712114405))) (node (node (lf 4228112407) (lf 954870335869190202) (lf 127550328635448) (lf 4228112407)) (node (lf 69823350956079) (lf 116556554731550) (lf 69823350956079) (lf 69823350956079)) (node (lf 12986944728738600517712) (lf 9150666034429723279432) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303889002688) (lf 7674638242969750470664) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 92919941079177) (lf 116559172321364) (lf 1153051260938453072) (lf 92919941079177)) (node (lf 13893165191) (lf 927833890537193512) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642281) (lf 116007604027400) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277107) (lf 8781532962685419290638) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10134560903) (lf 3342703) (lf 6494019617145101828134) (lf 10134560903)) (node (lf 62126769446959) (lf 8855301930079440338968) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353743) (lf 9150512902146787754038) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695729) (lf 950357389721616432) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1243039678253408260) (lf 109962102112286) (lf 9003074050948594499626) (lf 1243039678253408260)) (node (lf 35737953558553) (lf 100060658843678) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711950553) (lf 954868679756578880) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543863466164312) (lf 140753326932051) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1400995) (lf 1008911876090257472) (lf 1099008059235991608) (lf 1400995)) (node (lf 864796144299327662) (lf 7600842277067709333544) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1990887) (lf 1080987063388209228) (lf 1990887) (lf 1990887)) (node (lf 3514795) (lf 1071931485487333384) (lf 3514795) (lf 3514795))) (node (node (lf 90068884532267569981440010) (lf 131949717749827) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99135164195684672269221896) (lf 92367433465896) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835899561) (lf 122605076414478) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473729) (lf 1062930883168108564) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740205152083657170948) (lf 3506553) (lf 1044926379994873894) (lf 9740205152083657170948)) (node (lf 1080969475564880040) (lf 1116976278525280280) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 102762089264516544363790356) (lf 100064014860342) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419347177) (lf 1098994319367241776) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12282175639) (lf 13087260702) (lf 1062946276330930224) (lf 12282175639)) (node (lf 34638710399019) (lf 102263037575198) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827037) (lf 954868682575216704) (lf 1827037) (lf 1827037)) (node (lf 1121531563521933528) (lf 6125057697579801018376) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 127005875314855) (lf 1008916280780783688) (lf 140751447654460) (lf 127005875314855)) (node (lf 141300197744817) (lf 7822257249148155150376) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315693637) (lf 9150666037728258162766) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 8707908112678497615880) (lf 3408153) (lf 3408153))) (node (node (lf 7315365925) (lf 1116976278524903448) (lf 7315365925) (lf 7315365925)) (node (lf 1663051) (lf 9150449847353957941294) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 950356289404665892) (lf 15906726091) (lf 15906726091)) (node (lf 3375437) (lf 1153012775078117412) (lf 3375437) (lf 3375437)))) (node (node (node (lf 43433863667727) (lf 3506559) (lf 7674638261661448142890) (lf 43433863667727)) (node (lf 16443138213) (lf 1008889887871205400) (lf 16443138213) (lf 16443138213)) (node (lf 103367511432038938879508502) (lf 927843783054819386) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8255348851) (lf 122608297689148) (lf 8255348851) (lf 8255348851))) (node (node (lf 118757524684948) (lf 107214061682734) (lf 8781695110963702595632) (lf 118757524684948)) (node (lf 1126004372998013082) (lf 109959484866590) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510321741) (lf 109959484899400) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675347548) (lf 8707610875103090622472) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 26940786663433) (lf 136350381572172) (lf 8707908142365311565886) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 7822320299542938452008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 1080987064327864416) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 8707628892800135020558) (lf 3162407) (lf 3162407))) (node (node (lf 61026049810447) (lf 783709903146827800) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028331806735) (lf 9150593962542034059310) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957302051044) (lf 1004399485067329574) (lf 131957302051044) (lf 131957302051044)) (node (lf 3473749) (lf 8707655926492527198244) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1409359877) (lf 3195235) (lf 1153029267752779812) (lf 1409359877)) (node (lf 131404458746023) (lf 7600896311467144855576) (lf 131404458746023) (lf 131404458746023)) (node (lf 62127843434569) (lf 900819986133090358) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080995317913796782) (lf 1004417077522071594) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3422724115) (lf 83571205496856) (lf 7674728333653995716650) (lf 3422724115)) (node (lf 105015642841255) (lf 819750793317302302) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385241) (lf 1116994970491748410) (lf 5973385241) (lf 5973385241)) (node (lf 2023543) (lf 1062965523690389572) (lf 2023543) (lf 2023543))) (node (node (lf 6509813785) (lf 102265521143866) (lf 1062953972912341048) (lf 6509813785)) (node (lf 69823216705591) (lf 123153624596510) (lf 69823216705591) (lf 69823216705591)) (node (lf 1153045214564942040) (lf 109959619510344) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162371) (lf 1153018270757289992) (lf 3162371) (lf 3162371))) (node (node (lf 128104447402121) (lf 1117015865977405536) (lf 9003074085033454960744) (lf 128104447402121)) (node (lf 57729259987013) (lf 9150539916047970631720) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 950373879711924232) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3506487) (lf 8781713106670514438158) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 792724797909237798) (lf 11208351879)) (node (lf 62126769446953) (lf 900803493458673688) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101206729) (lf 9150539923744552026166) (lf 15101206729) (lf 15101206729)) (node (lf 13577312605488510992432) (lf 122607358148656) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220755) (lf 113262784528414) (lf 96761050234928) (lf 1220755)) (node (lf 66524279136281) (lf 1116992771199516702) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711884953) (lf 105561438388288) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543862660726840) (lf 6272532570977943535624) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15369314469) (lf 1116998271643877440) (lf 1062953972912341052) (lf 15369314469)) (node (lf 105015844192430) (lf 7084369471799921393704) (lf 105015844192430) (lf 105015844192430)) (node (lf 1925315) (lf 1117024657037197388) (lf 1925315) (lf 1925315)) (node (lf 3227913) (lf 8560145008904202862600) (lf 3227913) (lf 3227913))) (node (node (lf 128654538793122) (lf 136352529105016) (lf 128654538793122) (lf 128654538793122)) (node (lf 114912455614661) (lf 819750798149206062) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835670185) (lf 1004417075643023374) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195205) (lf 8707745989688981749780) (lf 3195205) (lf 3195205)))) (node (node (node (lf 92919001325703) (lf 3375485) (lf 140748628918310) (lf 92919001325703)) (node (lf 11289920813158002606098) (lf 8855364980474223640600) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9003002018649834406084) (lf 7822284280641524072506) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419347121) (lf 1062965522482430002) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1253401) (lf 1008913530189774888) (lf 7231979457584931782704) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 954868679756480542) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810587) (lf 1008911878103760960) (lf 1810587) (lf 1810587)) (node (lf 8523849851) (lf 738665109706276872) (lf 8523849851) (lf 8523849851))) (node (node (lf 127005875298439) (lf 1117002666804314179) (lf 1071986461069115452) (lf 127005875298439)) (node (lf 140750441922736) (lf 837761898123837480) (lf 140750441922736) (lf 140750441922736)) (node (lf 15906709733) (lf 8855446078252865290324) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 1153051256106614792) (lf 3359007) (lf 3359007))) (node (node (lf 26941189349415) (lf 6715371531134182948888) (lf 26941189349415) (lf 26941189349415)) (node (lf 128656686538946) (lf 9150485876150976970798) (lf 128656686538946) (lf 128656686538946)) (node (lf 16040943787) (lf 122606552842276) (lf 16040943787) (lf 16040943787)) (node (lf 3490125) (lf 7010528450110397169700) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11745222791) (lf 819744752580083736) (lf 1153018273038991402) (lf 11745222791)) (node (lf 16376021156) (lf 1116976278794076184) (lf 16376021156) (lf 16376021156)) (node (lf 2023641) (lf 1116994970222952506) (lf 2023641) (lf 2023641)) (node (lf 9224480056519836713138) (lf 122609505796156) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269787) (lf 927848737836482614) (lf 9003074054247129382960) (lf 1269787)) (node (lf 68723839311931) (lf 131948912148510) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369933) (lf 8855365006862502707272) (lf 8389369933) (lf 8389369933)) (node (lf 14020088509751603462204) (lf 765686707470549000) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 57727112241161) (lf 13087260748) (lf 8707800059272789360708) (lf 57727112241161)) (node (lf 125357748953282) (lf 900812292772921384) (lf 125357748953282) (lf 125357748953282)) (node (lf 6912794663) (lf 1117024657305698416) (lf 6912794663) (lf 6912794663)) (node (lf 3326247) (lf 1153018271159943182) (lf 3326247) (lf 3326247))) (node (node (lf 97318524510375) (lf 8855220865286147522584) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644900102929465414) (lf 7084387493895012302902) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906717924) (lf 1004407181648838694) (lf 15906717924) (lf 15906717924)) (node (lf 3408215) (lf 936838887815708708) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 4630814725) (lf 3178857) (lf 1153035864822644772) (lf 4630814725)) (node (lf 8781442908838841073806) (lf 9150422813661565763608) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192781) (lf 900819989488533558) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 1062965521945559082) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 89620399243288) (lf 8560226092389193351210) (lf 12013756563)) (node (lf 135802505322663) (lf 954858784151683102) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901705) (lf 7600959383852160712768) (lf 8120901705) (lf 8120901705)) (node (lf 16712130803) (lf 140751650029648) (lf 16712130803) (lf 16712130803))) (node (node (lf 158336117375006) (lf 105564055633984) (lf 1098986069003108408) (lf 158336117375006)) (node (lf 34638307647519) (lf 131949851967518) (lf 34638307647519) (lf 34638307647519)) (node (lf 942183) (lf 1117005965339246668) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 936823494652919816) (lf 3260675) (lf 3260675))) (node (node (lf 792726454291169416) (lf 123158389555296) (lf 9003083094431732973676) (lf 792726454291169416)) (node (lf 57729259986953) (lf 9150593959243499175976) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803303) (lf 1062965519663857672) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277113) (lf 6494019607249497178132) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7305658333200028598407) (lf 3195253) (lf 91263492096038) (lf 7305658333200028598407)) (node (lf 132503030849705) (lf 8855337958876459368472) (lf 132503030849705) (lf 132503030849705)) (node (lf 696403) (lf 9150593966940080570422) (lf 696403) (lf 696403)) (node (lf 132507192107241) (lf 950373882396278832) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295441557) (lf 131952334995486) (lf 1044931877552980016) (lf 14295441557)) (node (lf 66524279021593) (lf 900822184887795742) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007709) (lf 8855365002464456196160) (lf 1007709) (lf 1007709)) (node (lf 141303956300009) (lf 7674485120582419595272) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88858040197222780681601030) (lf 105561438314560) (lf 1044942872669356092) (lf 88858040197222780681601030)) (node (lf 4362592317) (lf 7822239234749645635624) (lf 4362592317) (lf 4362592317)) (node (lf 1597603) (lf 136347898544204) (lf 1597603) (lf 1597603)) (node (lf 3457291) (lf 8707745983091911983112) (lf 3457291) (lf 3457291))) (node (node (lf 4094042155) (lf 819738698689265688) (lf 4094042155) (lf 4094042155)) (node (lf 114912455598217) (lf 8264979110216524578862) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150634525732254580904) (lf 1071979316391034894) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342661) (lf 1153051256911921172) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13490135177) (lf 3473789) (lf 8707908129171172032550) (lf 13490135177)) (node (lf 16308953267) (lf 8265096191712208519192) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 864793391358541882) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132506789224625) (lf 122608297689144) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3825410069) (lf 878307492130979886) (lf 8560172052492199690288) (lf 3825410069)) (node (lf 138001528610995) (lf 105561438289950) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056403) (lf 1116998269026631744) (lf 2056403) (lf 2056403)) (node (lf 8523833459) (lf 8707601867903835865096) (lf 8523833459) (lf 8523833459))) (node (node (lf 8486322021408760414342) (lf 109962102554696) (lf 140753863868476) (lf 8486322021408760414342)) (node (lf 581699) (lf 7822284270745919422504) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 9150666041026793046100) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 8560027918612425900046) (lf 3490079) (lf 3490079))) (node (node (lf 34637904994319) (lf 7822176175558769311768) (lf 34637904994319) (lf 34637904994319)) (node (lf 59928820162629) (lf 1080959575597350958) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 1062965521542905892) (lf 1941613) (lf 1941613)) (node (lf 3457359) (lf 8781415881189735350308) (lf 3457359) (lf 3457359)))) (node (node (node (lf 113261375774854) (lf 864780748853870616) (lf 936842186350592042) (lf 113261375774854)) (node (lf 16375906452) (lf 819747494782369822) (lf 16375906452) (lf 16375906452)) (node (lf 1728663) (lf 8265096210403906191418) (lf 1728663) (lf 1728663)) (node (lf 68727329415253) (lf 129756532932668) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269907) (lf 1080963977066709046) (lf 882803388063350834) (lf 1269907)) (node (lf 35738356244535) (lf 954876376337989662) (lf 35738356244535) (lf 35738356244535)) (node (lf 794719) (lf 8855392028460266979400) (lf 794719) (lf 794719)) (node (lf 14093884494345342271550) (lf 8560054936911655288840) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 31338833158153) (lf 1117005970372755534) (lf 9003074065242245660740) (lf 31338833158153)) (node (lf 5302198343) (lf 1008898681950797864) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 1004380791356112904) (lf 16040911047) (lf 16040911047)) (node (lf 3457325) (lf 936826793187835918) (lf 3457325) (lf 3457325))) (node (node (lf 105015240155303) (lf 7084369463003828371480) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644899552838074382) (lf 9150422830154240180278) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574767) (lf 1071979318001647654) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359067) (lf 855774093315112996) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 1071946878650122276) (lf 155653)) (node (lf 105015105904807) (lf 8855256894083166552088) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781650092566125265038) (lf 7600923349557583544374) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110620845065368920025317422) (lf 122606955462698) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14026924169) (lf 954852741401444376) (lf 936842186350624810) (lf 14026924169)) (node (lf 31339772698647) (lf 927833887449874462) (lf 31339772698647) (lf 31339772698647)) (node (lf 1630359) (lf 8855446063959214129210) (lf 1630359) (lf 1630359)) (node (lf 13724918087124272316500) (lf 17181696060) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14765211796) (lf 878307492936286266) (lf 104457765879864) (lf 14765211796)) (node (lf 35738356211743) (lf 1008922871206674462) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827023) (lf 9150593976835685220424) (lf 1827023) (lf 1827023)) (node (lf 141303419248833) (lf 792708304966385672) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 57727649128457) (lf 1117009266760155220) (lf 1153049061915164752) (lf 57727649128457)) (node (lf 15503794375) (lf 8265069178910537269288) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 950356287525617672) (lf 1908841) (lf 1908841)) (node (lf 3326257) (lf 7674728318260832927758) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4764852231) (lf 3342697) (lf 9003074047650059616292) (lf 4764852231)) (node (lf 7583703087) (lf 7600923333064909127704) (lf 7583703087) (lf 7583703087)) (node (lf 123709085573321) (lf 1116992771199696950) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913457) (lf 1098994318964588586) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1243006692703223812) (lf 102265520603166) (lf 9003056036550084984874) (lf 1243006692703223812)) (node (lf 1107989974220062870) (lf 837769590141796382) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885013) (lf 900825486912454720) (lf 16711885013) (lf 16711885013)) (node (lf 1117028513516142774) (lf 1071986468652433516) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 417827) (lf 954870336271843392) (lf 1062977062656868408) (lf 417827)) (node (lf 106115691405487) (lf 6862972514117985091624) (lf 106115691405487) (lf 106115691405487)) (node (lf 1876163) (lf 1117009263874179148) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 936823494652952584) (lf 3350935) (lf 3350935))) (node (node (lf 1400875) (lf 1117024662070427760) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 1080956278002286632) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803301) (lf 1004396184921784334) (lf 136905372803301) (lf 136905372803301)) (node (lf 3350935) (lf 792714902304587796) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205152082650513412) (lf 3424633) (lf 140748628885542) (lf 9740205152082650513412)) (node (lf 132504104607913) (lf 954846689524023320) (lf 132504104607913) (lf 132504104607913)) (node (lf 1744981) (lf 1080963974583681078) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 1062965522348212272) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3691241495) (lf 8322048030) (lf 882802288551755824) (lf 3691241495)) (node (lf 11511308769138242289688) (lf 1080966172666970142) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 614427) (lf 8855392024062220468288) (lf 614427) (lf 614427)) (node (lf 9445854497302812360920) (lf 666607515668217864) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 96218610196615) (lf 109964249628744) (lf 1044949469739221052) (lf 96218610196615)) (node (lf 4362575921) (lf 7084387486198430908456) (lf 4362575921) (lf 4362575921)) (node (lf 7047258181) (lf 9150593980134220103758) (lf 7047258181) (lf 7047258181)) (node (lf 3195157) (lf 8781587002582412951560) (lf 3195157) (lf 3195157))) (node (node (lf 4094042149) (lf 954846689523646488) (lf 4094042149) (lf 4094042149)) (node (lf 8560262138234951729288) (lf 7822284274044454305838) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960491) (lf 1004393987374891044) (lf 7449960491) (lf 7449960491)) (node (lf 3424585) (lf 7674593222366639472676) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9814001136677396004875) (lf 3408255) (lf 792726996932493354) (lf 9814001136677396004875)) (node (lf 133603213631667) (lf 8855446045267516456984) (lf 133603213631667) (lf 133603213631667)) (node (lf 974919) (lf 9150485882748046737466) (lf 974919) (lf 974919)) (node (lf 9445818464107209818288) (lf 130856044576824) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 119307280490633) (lf 1080971124630487086) (lf 8781587024572645507120) (lf 119307280490633)) (node (lf 855786745484361882) (lf 1008916274136809502) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9224371956932425629850) (lf 1008916274136842312) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 138004951548090) (lf 747672308961034248) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 22542605918217) (lf 123156241842252) (lf 8560226103384309628990) (lf 22542605918217)) (node (lf 46734412161093) (lf 864783495888109608) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 116556689277012) (lf 15369543845) (lf 15369543845)) (node (lf 3260709) (lf 8781397854696597929998) (lf 3260709) (lf 3260709))) (node (node (lf 61026049810471) (lf 756688308737998872) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124504285601153092) (lf 9150539919346505515054) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584194637) (lf 140752454975524) (lf 7584194637) (lf 7584194637)) (node (lf 3375445) (lf 7231916400593078714404) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 7674728330355460833316) (lf 1597575)) (node (lf 131404458746027) (lf 7084387477402337886232) (lf 131404458746027) (lf 131404458746027)) (node (lf 53331750412365) (lf 9150449851752004452406) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192058031) (lf 1004407181917274154) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1712305) (lf 1080971123154092056) (lf 1098971775351881770) (lf 1712305)) (node (lf 93696104703966975552176150) (lf 1116985074618007582) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288981) (lf 9150666026733141884986) (lf 6510288981) (lf 6510288981)) (node (lf 16712114389) (lf 1071979319612260414) (lf 16712114389) (lf 16712114389))) (node (node (lf 4228112399) (lf 1008908582051905594) (lf 129749620326456) (lf 4228112399)) (node (lf 69823350956063) (lf 116556688949278) (lf 69823350956063) (lf 69823350956063)) (node (lf 141302345441489) (lf 1080973870054113352) (lf 141302345441489) (lf 141302345441489)) (node (lf 141303352131776) (lf 8560081958509419560968) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 128104447402149) (lf 116561319805012) (lf 1153052360450097232) (lf 128104447402149)) (node (lf 8486430125394151096454) (lf 927833890671411240) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129453998121) (lf 122604673794056) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359031) (lf 8560226076996030562318) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208302727) (lf 3375473) (lf 765703200144965670) (lf 11208302727)) (node (lf 4362477609) (lf 9150449835259330035736) (lf 4362477609) (lf 4362477609)) (node (lf 15101206735) (lf 927841587118587958) (lf 15101206735) (lf 15101206735)) (node (lf 62129722499121) (lf 116010288349232) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268876947) (lf 109964249595934) (lf 1153051258388316202) (lf 10268876947)) (node (lf 66524816023607) (lf 954863182198259742) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101272217) (lf 1008911876090331200) (lf 15101272217) (lf 15101272217)) (node (lf 13872496543863466164280) (lf 140753327775852) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1466531) (lf 1008913531800387648) (lf 140753326932024) (lf 1466531)) (node (lf 105565935583414) (lf 8264925063722461151272) (lf 105565935583414) (lf 105565935583414)) (node (lf 1892547) (lf 1117015860944044108) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 140746615652360) (lf 3547567) (lf 3547567))) (node (node (lf 129205167055019) (lf 131954482577520) (lf 129205167055019) (lf 129205167055019)) (node (lf 99135754491495030974873608) (lf 6863008546213539004462) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 136905372803273) (lf 116008006680590) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522881) (lf 882786895388966932) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10268778631) (lf 3539321) (lf 1062940778772791334) (lf 10268778631)) (node (lf 1466419) (lf 83571205832728) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 7379562422871689527354) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856721) (lf 1099000916437008432) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282159251) (lf 927833893154439208) (lf 1071953475719888944) (lf 12282159251)) (node (lf 33539064487979) (lf 900825483422728222) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810643) (lf 8855446067257749012544) (lf 1810643) (lf 1810643)) (node (lf 1153058410315186392) (lf 6272631650169745866760) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 100617059360903) (lf 1080973874818842696) (lf 1062977062656868412) (lf 100617059360903)) (node (lf 12953567408) (lf 8264979106917989695528) (lf 12953567408) (lf 12953567408)) (node (lf 7315693605) (lf 1117005965608026190) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 8781695088973470040072) (lf 3424537) (lf 3424537))) (node (node (lf 1351139265060618276) (lf 83571205455896) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 5302231115) (lf 864786794288775214) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 1004399484933111844) (lf 15906726059) (lf 15906726059)) (node (lf 3391821) (lf 6494019616045590200356) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9961448981879698046982) (lf 3539327) (lf 8560081977201117233194) (lf 9961448981879698046982)) (node (lf 16443138197) (lf 9150666008041444212760) (lf 16443138197) (lf 16443138197)) (node (lf 1777875) (lf 954865381221695546) (lf 1777875) (lf 1777875)) (node (lf 7852679219) (lf 116011630624828) (lf 7852679219) (lf 7852679219))) (node (node (lf 972861642219094152) (lf 864791194952532022) (lf 9003056039848619868208) (lf 972861642219094152)) (node (lf 1126002723126591642) (lf 109959619084318) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389402717) (lf 109959619117128) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347516) (lf 1153012773199069192) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 57727649128487) (lf 136352529055820) (lf 1153051259730493502) (lf 57727649128487)) (node (lf 97926681115941660810297348) (lf 8265042157312772997160) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 1117015861212676192) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 8781415869095107444750) (lf 3211559) (lf 3211559))) (node (node (lf 61027123585063) (lf 7600842268271616311320) (lf 61027123585063) (lf 61027123585063)) (node (lf 61028197556295) (lf 1008901982364893230) (lf 61028197556295) (lf 61028197556295)) (node (lf 131957302051044) (lf 122606687027238) (lf 131957302051044) (lf 131957302051044)) (node (lf 3490133) (lf 1153018272636338212) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 2483101701) (lf 3260771) (lf 8560226089090658467876) (lf 2483101701)) (node (lf 131403384938639) (lf 7822257240352062128152) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192783) (lf 7822320307239519846454) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080995317913600174) (lf 1044951123436044330) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10134659219) (lf 89620399226904) (lf 8560172049193664806954) (lf 10134659219)) (node (lf 105015642841239) (lf 837765192095219742) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288969) (lf 1116994970625966138) (lf 6510288969) (lf 6510288969)) (node (lf 8523817079) (lf 1062972120760156228) (lf 8523817079) (lf 8523817079))) (node (node (lf 6510092319) (lf 107214866972730) (lf 936856480001851448) (lf 6510092319)) (node (lf 34638576082975) (lf 123153758814238) (lf 34638576082975) (lf 34638576082975)) (node (lf 1153045214564942032) (lf 954876376337989708) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3187075) (lf 7674647250169005228040) (lf 3187075) (lf 3187075))) (node (node (lf 97318121808009) (lf 123153624596515) (lf 1153051262549065832) (lf 97318121808009)) (node (lf 40136939708425) (lf 954855488301465640) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751456828358694338600) (lf 936823495659749384) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522871) (lf 9003074035555431710734) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 8560081975002093977638) (lf 13355835527)) (node (lf 11216124835161333678120) (lf 7600959361861928157208) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16174948553) (lf 954863184882860086) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510795824) (lf 1004407182319927344) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14295408787) (lf 116559171977246) (lf 855780690384846896) (lf 14295408787)) (node (lf 35737953443865) (lf 100063880069150) (lf 35737953443865) (lf 35737953443865)) (node (lf 9150593986187708924056) (lf 105561572606016) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 13872496542763149099064) (lf 639585917903945736) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 125355601207458) (lf 1116999922857476160) (lf 1071961172301299772) (lf 125355601207458)) (node (lf 1581121) (lf 7379517376979811090472) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 131949717749836) (lf 1925283) (lf 1925283)) (node (lf 3260681) (lf 8707718961494147710984) (lf 3260681) (lf 3260681))) (node (node (lf 128655344099490) (lf 13087260796) (lf 128655344099490) (lf 128655344099490)) (node (lf 128106595147973) (lf 7084387489496965791790) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063176) (lf 1044957718626762766) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227973) (lf 8707800032884510294036) (lf 3227973) (lf 3227973)))) (node (node (node (lf 110511187370119) (lf 3391869) (lf 7231979452087373643814) (lf 110511187370119)) (node (lf 11289920815357025861650) (lf 9150512885654113337368) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8117540287063797563540) (lf 8265006138411358617658) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057660081) (lf 1062972119552196658) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13745439023113) (lf 1116985077504344104) (lf 7674701315354766327856) (lf 13745439023113)) (node (lf 94905178124558541550600218) (lf 1008911876090232862) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056415) (lf 9150666030031676768320) (lf 2056415) (lf 2056415)) (node (lf 8389615731) (lf 7231862342004387381256) (lf 8389615731) (lf 8389615731))) (node (node (lf 6715398561535624495238) (lf 1117002671837872200) (lf 1099008059235991612) (lf 6715398561535624495238)) (node (lf 140750441922736) (lf 7379562412976084877352) (lf 140750441922736) (lf 140750441922736)) (node (lf 16443580645) (lf 9150593983432754987092) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 1153055654153191432) (lf 3408159) (lf 3408159))) (node (node (lf 26941189349391) (lf 7084306412609045069848) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388921925) (lf 900815591307804718) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846250155) (lf 1004407181514620964) (lf 16846250155) (lf 16846250155)) (node (lf 3359055) (lf 7674611236765148987428) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13892706439) (lf 878301993096364056) (lf 8707664936990316838954) (lf 13892706439)) (node (lf 16376021140) (lf 1116976278928293912) (lf 16376021140) (lf 16376021140)) (node (lf 1777815) (lf 102262903504954) (lf 1777815) (lf 1777815)) (node (lf 2007157) (lf 127557509644348) (lf 2007157) (lf 2007157))) (node (node (lf 2080595987) (lf 954870335600754742) (lf 1153051258790969392) (lf 2080595987)) (node (lf 8389107771) (lf 136347495530526) (lf 8389107771) (lf 8389107771)) (node (lf 15101305045) (lf 9150512912042392404040) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902529118) (lf 7010528434717234380808) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 31339370061861) (lf 954876383787122766) (lf 8707908145663846449220) (lf 31339370061861)) (node (lf 1026937276696404162) (lf 900812292907139112) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040927463) (lf 1117024657439916144) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 78069352562702) (lf 3162411) (lf 3162411))) (node (node (lf 105015240155307) (lf 783709906368053272) (lf 105015240155307) (lf 105015240155307)) (node (lf 100948774286038799349235726) (lf 837769591349788726) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16108069092) (lf 1044957720237375526) (lf 16108069092) (lf 16108069092)) (node (lf 3424599) (lf 1044925280483213348) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1105927) (lf 3211625) (lf 8707908128071660404772) (lf 1105927)) (node (lf 8781505959783715618958) (lf 837753101896597528) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192777) (lf 927841584031563830) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 1062942977796333610) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7748434236364146507923) (lf 107212585287704) (lf 8707800044979138199594) (lf 7748434236364146507923)) (node (lf 855784546461073558) (lf 1008901980485435422) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973286937) (lf 7822320312737077985344) (lf 5973286937) (lf 5973286937)) (node (lf 16712130791) (lf 1062977069569114216) (lf 16712130791) (lf 16712130791))) (node (node (lf 158336117375000) (lf 107215269232704) (lf 140750642249784) (lf 158336117375000)) (node (lf 69823216672815) (lf 136347764326430) (lf 69823216672815) (lf 69823216672815)) (node (lf 106994141370981130044981282) (lf 113258019799116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 1044909887320424456) (lf 3285391) (lf 3285391))) (node (node (lf 1044931881915957412) (lf 123153758814243) (lf 1153052362329145452) (lf 1044931881915957412)) (node (lf 57729796874309) (lf 1008898683830009896) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 1062972116733624328) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309881) (lf 765693304271880212) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1122313) (lf 3277173) (lf 882796790993584166) (lf 1122313)) (node (lf 12953460911) (lf 9150485864056349065240) (lf 12953460911) (lf 12953460911)) (node (lf 1745107) (lf 1008906380411404342) (lf 1745107) (lf 1745107)) (node (lf 141303419363565) (lf 1004417077924724784) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1745045) (lf 131954482479134) (lf 1062946276330897456) (lf 1745045)) (node (lf 11511056563710617518104) (lf 102259682131998) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 761883) (lf 9150512907644345892928) (lf 761883) (lf 761883)) (node (lf 141303956283625) (lf 8559928836122088685576) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88859811120685952419553314) (lf 107215269625920) (lf 1062957271447273532) (lf 88859811120685952419553314)) (node (lf 35738356228145) (lf 8264961092519480180776) (lf 35738356228145) (lf 35738356228145)) (node (lf 8929278100447367282850) (lf 8456732748) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162383) (lf 8781532959386884407304) (lf 3162383) (lf 3162383))) (node (node (lf 7315267627) (lf 837753097467183128) (lf 7315267627) (lf 7315267627)) (node (lf 128106595131529) (lf 8855274920576303972398) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579047833768) (lf 140752454795278) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3211591) (lf 6272640672762163413028) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13490266249) (lf 3506557) (lf 8781713119864653971494) (lf 13490266249)) (node (lf 12550824083) (lf 8855392002071987912728) (lf 12550824083) (lf 12550824083)) (node (lf 729171) (lf 864793391492759610) (lf 729171) (lf 729171)) (node (lf 141303419117745) (lf 127558314950712) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 31337759285257) (lf 900827139535339566) (lf 8707746005082144538672) (lf 31337759285257)) (node (lf 105015911211163) (lf 105561572507678) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728667) (lf 1116998269160849472) (lf 1728667) (lf 1728667)) (node (lf 8523833451) (lf 1153011673687425032) (lf 8523833451) (lf 8523833451))) (node (node (lf 8486322024707295297670) (lf 109964250038344) (lf 7674728344649111994430) (lf 8486322024707295297670)) (node (lf 1614019) (lf 8265006128515753967656) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 1080980467123880020) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 8707601871202370748430) (lf 3522847) (lf 3522847))) (node (node (lf 61027123601455) (lf 8264898033328603856920) (lf 61027123601455) (lf 61027123601455)) (node (lf 100344827939109294114947140) (lf 1116988373153185838) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742797) (lf 1062972118612672548) (lf 7315742797) (lf 7315742797)) (node (lf 3490127) (lf 1153014974101405732) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1171593) (lf 878307490654584856) (lf 1062942977796014122) (lf 1171593)) (node (lf 1499191) (lf 837761893560287262) (lf 1499191) (lf 1499191)) (node (lf 1827015) (lf 8855392020763685584954) (lf 1827015) (lf 1827015)) (node (lf 68727597867109) (lf 129757338239036) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1532059) (lf 1080971125167358006) (lf 1062947375842525234) (lf 1532059)) (node (lf 35738356244527) (lf 1080977167783411742) (lf 35738356244527) (lf 35738356244527)) (node (lf 778319) (lf 9150539933640156676168) (lf 778319) (lf 778319)) (node (lf 115457101795695841518534718) (lf 8707628889501600137224) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57728185999397) (lf 113262784905294) (lf 1153051260133146692) (lf 57728185999397)) (node (lf 6912811079) (lf 1080956277062467624) (lf 6912811079) (lf 6912811079)) (node (lf 16040911015) (lf 1004392885984198664) (lf 16040911015) (lf 16040911015)) (node (lf 3506477) (lf 1062927584633257998) (lf 3506477) (lf 3506477))) (node (node (lf 97318524477583) (lf 7379517368183718068248) (lf 97318524477583) (lf 97318524477583)) (node (lf 113813078204559) (lf 837769594571014198) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856700463) (lf 950356289807319082) (lf 62129856700463) (lf 62129856700463)) (node (lf 3391835) (lf 882795691481989156) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155655) (lf 3408225) (lf 140748494700580) (lf 155655)) (node (lf 96218744414351) (lf 9150404799263056248856) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092016033906830) (lf 7822284278442500816950) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110621361574202983892762670) (lf 116009885728810) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14027202703) (lf 954870333587488792) (lf 1044928579018129450) (lf 14027202703)) (node (lf 65424767508519) (lf 954855485616750622) (lf 65424767508519) (lf 65424767508519)) (node (lf 2023575) (lf 9150593969139103825978) (lf 2023575) (lf 2023575)) (node (lf 13724936103172250566740) (lf 1004417078864248894) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 4228112411) (lf 900827140340645946) (lf 107756703416376) (lf 4228112411)) (node (lf 69823350956087) (lf 1080980466318344222) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 1008916276016054344) (lf 1843297) (lf 1843297)) (node (lf 141303889133792) (lf 792708305234821128) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 57728185999369) (lf 1117009268907638868) (lf 8781713142954398154832) (lf 57728185999369)) (node (lf 13490512007) (lf 8855364989270316662824) (lf 13490512007) (lf 13490512007)) (node (lf 66527500754985) (lf 1004399483054063624) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162419) (lf 8560172033800502018062) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4765048839) (lf 3162479) (lf 1153051257985663012) (lf 4765048839)) (node (lf 35737416622121) (lf 7822284261949826400280) (lf 35737416622121) (lf 35737416622121)) (node (lf 132505178595529) (lf 100063880249398) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856716849) (lf 140751649718314) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182981044251920580612) (lf 107214866432030) (lf 1153049059365027882) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 864791188308672542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368537) (lf 900825487046672448) (lf 14564368537) (lf 14564368537)) (node (lf 2039929) (lf 1099008065611399276) (lf 2039929) (lf 2039929))) (node (node (lf 1351843) (lf 1008911876090232867) (lf 140753058463800) (lf 1351843)) (node (lf 106115691372719) (lf 7084333443002902364200) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876131) (lf 116556554731596) (lf 1876131) (lf 1876131)) (node (lf 3449251) (lf 1044909887320457224) (lf 3449251) (lf 3449251))) (node (node (lf 3959808043) (lf 131949717749795) (lf 3959808043) (lf 3959808043)) (node (lf 57729796874249) (lf 1116985074887098408) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388489) (lf 950356287928270862) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375425) (lf 8707655917696434176020) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79791760605869319544422404) (lf 3449251) (lf 882796790993616934) (lf 79791760605869319544422404)) (node (lf 16174686377) (lf 1008889885857775640) (lf 16174686377) (lf 16174686377)) (node (lf 64327135043605) (lf 1116992771468492854) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363537) (lf 1062972119417978928) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10268893331) (lf 13087244318) (lf 936845484885508144) (lf 10268893331)) (node (lf 1531963) (lf 1116994970222805022) (lf 1531963) (lf 1531963)) (node (lf 1007643) (lf 9150539929242110165056) (lf 1007643) (lf 1007643)) (node (lf 1153058410315284712) (lf 7674512142180183867400) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 127005338443943) (lf 927851487487967304) (lf 1062963868517138492) (lf 127005338443943)) (node (lf 4362543153) (lf 7379535391378320605224) (lf 4362543153) (lf 4362543153)) (node (lf 7047258149) (lf 1008919574550937678) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 9002947931467330224136) (lf 3293461) (lf 3293461))) (node (node (lf 7315267621) (lf 1008889885857398808) (lf 7315267621) (lf 7315267621)) (node (lf 8560262142083443769480) (lf 8265006131814288850990) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 950352990869733412) (lf 16040960235) (lf 16040960235)) (node (lf 3457353) (lf 8560036937906308562980) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1171471) (lf 3441023) (lf 7010555475006696325162) (lf 1171471)) (node (lf 8929061901273685835922) (lf 9150593950447406153752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 581655) (lf 900822188377571386) (lf 581655) (lf 581655)) (node (lf 9445818464106941382832) (lf 130856849883192) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 84122707067016) (lf 1116999921649516590) (lf 1153035865627951152) (lf 84122707067016)) (node (lf 1126004372998078634) (lf 1080973869248479262) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810525) (lf 1080973869248512072) (lf 1810525) (lf 1810525)) (node (lf 68727732084797) (lf 7674593206973476683784) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 57727112241189) (lf 123158389325900) (lf 8707800055974254477374) (lf 57727112241189)) (node (lf 55531042086981) (lf 900812289551695912) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 9150666047623862812768) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 6494019603950962294798) (lf 3309861) (lf 3309861))) (node (node (lf 34637770743823) (lf 7084333434206809341976) (lf 34637770743823) (lf 34637770743823)) (node (lf 12249124504285802504260) (lf 954858786836348974) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 8389501029) (lf 950352991003951142) (lf 8389501029) (lf 8389501029)) (node (lf 3391829) (lf 7674638258362913259556) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 8560172045895129923620) (lf 1597587)) (node (lf 131403384971407) (lf 7379535382582227583000) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843434573) (lf 864791192335286326) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507191861423) (lf 950367284923760682) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14027202697) (lf 1116982327987077144) (lf 140748897353770) (lf 14027202697)) (node (lf 93696104730989123407757334) (lf 92367298560030) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 1080966173472718906) (lf 5973385289) (lf 5973385289)) (node (lf 16443547861) (lf 140752455188542) (lf 16443547861) (lf 16443547861))) (node (node (lf 86441664369572064459407374) (lf 1008913531397734458) (lf 130849266171960) (lf 86441664369572064459407374)) (node (lf 34638576148527) (lf 1080987063388209182) (lf 34638576148527) (lf 34638576148527)) (node (lf 9445746397716005191888) (lf 1117002667073142856) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 1157561459784024256) (lf 8707655911099364409352) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 97318121824393) (lf 1080987068958376032) (lf 1153055658985029712) (lf 97318121824393)) (node (lf 1646665) (lf 8265096200508301541416) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 1004407179635572744) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408183) (lf 8707800029585975410702) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355786375) (lf 3408241) (lf 8707628905994274553894) (lf 13355786375)) (node (lf 7583703081) (lf 864774699660869656) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 8265096208204882935862) (lf 16174948559) (lf 16174948559)) (node (lf 62129454063665) (lf 122607358115888) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268876947) (lf 10939367454) (lf 1153055656434892842) (lf 10268876947)) (node (lf 31339772715033) (lf 1008906378532012062) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711885001) (lf 1080969471202000960) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466033208) (lf 140753327874156) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1351717) (lf 1080969474624847936) (lf 882809985133166652) (lf 1351717)) (node (lf 105565935583406) (lf 8855220874082240544808) (lf 105565935583406) (lf 105565935583406)) (node (lf 1892515) (lf 123153624596556) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 7231979435594699227144) (lf 3178761) (lf 3178761))) (node (node (lf 102266259726498) (lf 131954482593904) (lf 102266259726498) (lf 102266259726498)) (node (lf 99135754527527676485877768) (lf 7084369475098456277038) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803241) (lf 122605076447246) (lf 136905372803241) (lf 136905372803241)) (node (lf 3547567) (lf 1062930883168141332) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11342520455) (lf 3187075) (lf 1071947978161750054) (lf 11342520455)) (node (lf 11289668611578869858322) (lf 83571340050456) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102762974708232082422267924) (lf 864793388137316410) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507057856689) (lf 140752455073840) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12282159239) (lf 927848736896958504) (lf 1098975073886765104) (lf 12282159239)) (node (lf 67624059232299) (lf 105558217064478) (lf 67624059232299) (lf 67624059232299)) (node (lf 1810635) (lf 9150593972437638709312) (lf 1810635) (lf 1810635)) (node (lf 1153058410180968664) (lf 6493992579054663139336) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 127005875364007) (lf 1117002666804314147) (lf 1071984262045827132) (lf 127005875364007)) (node (lf 140750441922736) (lf 9150422822457658785832) (lf 140750441922736) (lf 140750441922736)) (node (lf 7852564549) (lf 1117005965742243918) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 1153049057083326472) (lf 3490073) (lf 3490073))) (node (node (lf 1351139265865973796) (lf 83571339673624) (lf 1351139265865973796) (lf 1351139265865973796)) (node (lf 7181279307) (lf 864786794422992942) (lf 7181279307) (lf 7181279307)) (node (lf 16846282987) (lf 122606552809508) (lf 16846282987) (lf 16846282987)) (node (lf 3440973) (lf 765702100364902436) (lf 3440973) (lf 3440973)))) (node (node (node (lf 9961593105863866925062) (lf 107212584501272) (lf 8707655929791062081578) (lf 9961593105863866925062)) (node (lf 16443023509) (lf 1080947481775046680) (lf 16443023509) (lf 16443023509)) (node (lf 1827033) (lf 1008908577555447866) (lf 1827033) (lf 1827033)) (node (lf 16443662515) (lf 122608700391484) (lf 16443662515) (lf 16443662515))) (node (node (lf 118757524684936) (lf 878307492667850806) (lf 1153049059767681072) (lf 118757524684936)) (node (lf 9224227823600260169882) (lf 116553870311454) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820749) (lf 7822347338732888768584) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050675216444) (lf 6494019600652427411464) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 31338833174537) (lf 10939760716) (lf 1153052359242137662) (lf 31338833174537)) (node (lf 97926681115943859833552900) (lf 8855337967672552390696) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 1117015861346893920) (lf 7449927751) (lf 7449927751)) (node (lf 3260711) (lf 792711603769704462) (lf 3260711) (lf 3260711))) (node (node (lf 61026049777679) (lf 7822203197156533583896) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556239) (lf 1008901982499110958) (lf 61028197556239) (lf 61028197556239)) (node (lf 131957302051044) (lf 116009617293350) (lf 131957302051044) (lf 131957302051044)) (node (lf 3539285) (lf 90163980468260) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 4630585349) (lf 3309923) (lf 8707800041680603316260) (lf 4630585349)) (node (lf 131404458745999) (lf 8264979098121896673304) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750395977) (lf 9150485880549023481910) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080995317645164718) (lf 1044957720505810986) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12013707411) (lf 83571205759000) (lf 8707746001783609655338) (lf 12013707411)) (node (lf 135802505322675) (lf 864786790262095902) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120967257) (lf 102263038115898) (lf 8120967257) (lf 8120967257)) (node (lf 8121147447) (lf 1062965524495695952) (lf 8121147447) (lf 8121147447))) (node (node (lf 6510092313) (lf 107214866989114) (lf 1044942872669356088) (lf 6510092313)) (node (lf 69823216705583) (lf 1117024657037197342) (lf 69823216705583) (lf 69823216705583)) (node (lf 1153045214564909264) (lf 1008919572671742028) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195139) (lf 74770817679368) (lf 3195139) (lf 3195139))) (node (node (lf 128104984289445) (lf 123156242071648) (lf 9003083092232709718120) (lf 128104984289445)) (node (lf 57729796874311) (lf 954855488435683368) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205487591464) (lf 1004417075240370184) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3178809) (lf 1153051256509267982) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11208417415) (lf 3506545) (lf 8707655927592038826022) (lf 11208417415)) (node (lf 106114751783081) (lf 7822320290746845429784) (lf 106114751783081) (lf 106114751783081)) (node (lf 16175079633) (lf 954863185017077814) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488242360368) (lf 950367285326413872) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1253525) (lf 116561319460894) (lf 882802288551723056) (lf 1253525)) (node (lf 66524816023593) (lf 100064014286878) (lf 66524816023593) (lf 66524816023593)) (node (lf 778333) (lf 7822347334334842257472) (lf 778333) (lf 778333)) (node (lf 141303956300021) (lf 7010402333927667777544) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1368103) (lf 105561438289955) (lf 140750239547452) (lf 1368103)) (node (lf 35738356260921) (lf 819747496258879528) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990851) (lf 131949851967564) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 8781505937789120135176) (lf 3293449) (lf 3293449))) (node (node (lf 1053944579064422562) (lf 756688302966554648) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 110514274869385) (lf 7600896323561772761134) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579048063144) (lf 1062965520066510862) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260741) (lf 8707908119275567382548) (lf 3260741) (lf 3260741)))) (node (node (node (lf 110512261111943) (lf 3416479) (lf 8707745999584586399782) (lf 110512261111943)) (node (lf 12550856883) (lf 927825094444171288) (lf 12550856883) (lf 12550856883)) (node (lf 9003002018649834406036) (lf 8855301948771138011194) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419314385) (lf 14160461880) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1677910025) (lf 1116999921246863400) (lf 8707718983484380266544) (lf 1677910025)) (node (lf 94905178124557991190806554) (lf 1080969471201902622) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1826971) (lf 1080969472007602240) (lf 1826971) (lf 1826971)) (node (lf 8389615723) (lf 7674584199774221926408) (lf 8389615723) (lf 8389615723))) (node (node (lf 8486322024707362447522) (lf 109962102538312) (lf 140753326932028) (lf 8486322024707362447522)) (node (lf 17181450416) (lf 864783492532666408) (lf 17181450416) (lf 17181450416)) (node (lf 15638241477) (lf 1008922873085821012) (lf 15638241477) (lf 15638241477)) (node (lf 3440927) (lf 6272631653468280750094) (lf 3440927) (lf 3440927))) (node (node (lf 26941189316623) (lf 7379454317788934766616) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162635) (lf 954858784151928878) (lf 59928820162635) (lf 59928820162635)) (node (lf 15772246187) (lf 1004417077119418404) (lf 15772246187) (lf 15772246187)) (node (lf 3408207) (lf 8560054952304818077732) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13892968591) (lf 837759151089598488) (lf 93462515351594) (lf 13892968591)) (node (lf 134152365310100) (lf 83571340443672) (lf 134152365310100) (lf 134152365310100)) (node (lf 1728711) (lf 7822347331036307374138) (lf 1728711) (lf 1728711)) (node (lf 68727597867123) (lf 127558314950716) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 2080595979) (lf 1008906383028650038) (lf 1153052358302613552) (lf 2080595979)) (node (lf 8389140541) (lf 8322121758) (lf 8389140541) (lf 8389140541)) (node (lf 1843421) (lf 927851482723237960) (lf 1843421) (lf 1843421)) (node (lf 14093884496544902398014) (lf 7231889363602151653384) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 26940786647049) (lf 1008919579315667022) (lf 8781695121958818873412) (lf 26940786647049)) (node (lf 125358554259650) (lf 927833887450169384) (lf 125358554259650) (lf 125358554259650)) (node (lf 15638257863) (lf 131949852065904) (lf 15638257863) (lf 15638257863)) (node (lf 3195179) (lf 1062927584633225230) (lf 3195179) (lf 3195179))) (node (node (lf 97318524510351) (lf 783709906502271000) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465358) (lf 7822257256844736544822) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 1062965521677123622) (lf 1957999) (lf 1957999)) (node (lf 3473751) (lf 1062939679261130788) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1006706695) (lf 3228009) (lf 8781695104366632828964) (lf 1006706695)) (node (lf 1450033) (lf 837753102030815256) (lf 1450033) (lf 1450033)) (node (lf 12396716465226540220488) (lf 954863182198439990) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856946257) (lf 1062972119015325738) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1220629) (lf 107214061027358) (lf 8781587021274110623786) (lf 1220629)) (node (lf 1107989974220161190) (lf 1080959575597105182) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901657) (lf 8265042170506912530496) (lf 8120901657) (lf 8120901657)) (node (lf 16712130743) (lf 1062977070374420584) (lf 16712130743) (lf 16712130743))) (node (node (lf 303139) (lf 927847087293972544) (lf 1044949469739221048) (lf 303139)) (node (lf 69823216672799) (lf 136347898544158) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892581) (lf 113258154016844) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 1062924286098341896) (lf 3293443) (lf 3293443))) (node (node (lf 8560081976655523119240) (lf 123156242088032) (lf 1153055660864077932) (lf 8560081976655523119240)) (node (lf 44535120437257) (lf 1008898683964227624) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404841) (lf 140752454746120) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359035) (lf 765693304540315668) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 936839987327336486) (lf 40134926082057)) (node (lf 132504104607919) (lf 900803496679899160) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728707) (lf 1008906380545622070) (lf 1728707) (lf 1728707)) (node (lf 132507192107217) (lf 1044951123838697520) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237015) (lf 136350381572126) (lf 1071953475719856176) (lf 1237015)) (node (lf 11511308769138242404392) (lf 927843783054671902) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 680011) (lf 927847084676726848) (lf 680011) (lf 680011)) (node (lf 141303956283609) (lf 8781289765007005958152) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 88859811084653856798556166) (lf 105564056043584) (lf 1071964470836232252) (lf 88859811084653856798556166)) (node (lf 4362592313) (lf 9150404808059149271080) (lf 4362592313) (lf 4362592313)) (node (lf 1876069) (lf 9150539936938691559502) (lf 1876069) (lf 1876069)) (node (lf 3244303) (lf 1153029265873731592) (lf 3244303) (lf 3244303))) (node (node (lf 4093992997) (lf 864774695634059288) (lf 4093992997) (lf 4093992997)) (node (lf 8560262142083443769540) (lf 837765196658720814) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052578913616040) (lf 950352989795991572) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3293511) (lf 6494001601647080685604) (lf 3293511) (lf 3293511)))) (node (node (node (lf 110512261243017) (lf 3539325) (lf 9003074048749571244070) (lf 110512261243017)) (node (lf 16308986035) (lf 9150539907251877609496) (lf 16308986035) (lf 16308986035)) (node (lf 778329) (lf 900822185156345914) (lf 778329) (lf 778329)) (node (lf 9445818464107210014928) (lf 129749620514872) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3825410057) (lf 107214061273134) (lf 1153029268558086192) (lf 3825410057)) (node (lf 138001528610987) (lf 109956263641118) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056395) (lf 105561572999232) (lf 2056395) (lf 2056395)) (node (lf 8523833403) (lf 6272640657369000624136) (lf 8523833403) (lf 8523833403))) (node (node (lf 1384489) (lf 113262784528460) (lf 8560172060188781084734) (lf 1384489)) (node (lf 1630403) (lf 8855301938875533361192) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 1080980467258097748) (lf 15906676901) (lf 15906676901)) (node (lf 3277089) (lf 1153011674090078222) (lf 3277089) (lf 3277089))) (node (node (lf 61026184060943) (lf 8855193843688383250456) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249052440094493458500) (lf 95665967956014) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7584194661) (lf 1071979317867429924) (lf 7584194661) (lf 7584194661)) (node (lf 3211601) (lf 792723698129174564) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1450127) (lf 900827138058944536) (lf 140748897321002) (lf 1450127)) (node (lf 34638441930803) (lf 864783491727163422) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023647) (lf 9150539925943575281722) (lf 2023647) (lf 2023647)) (node (lf 68727597867093) (lf 130856849883196) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12550627475) (lf 107214598537270) (lf 1062947375842558002) (lf 12550627475)) (node (lf 35738356244511) (lf 1117005965339246622) (lf 35738356244511) (lf 35738356244511)) (node (lf 1040479) (lf 954873080487510088) (lf 1040479) (lf 1040479)) (node (lf 141303956250849) (lf 8781415865796572561416) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 57727112224777) (lf 113262784921678) (lf 1153055658179723332) (lf 57727112224777)) (node (lf 4899528711) (lf 1116985074618302504) (lf 4899528711) (lf 4899528711)) (node (lf 16577781927) (lf 1004393985495842824) (lf 16577781927) (lf 16577781927)) (node (lf 3178801) (lf 1071934784022216718) (lf 3178801) (lf 3178801))) (node (node (lf 131403519221927) (lf 819738700165857304) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125297862) (lf 837769594705231926) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438291503) (lf 1004399485335765034) (lf 69826438291503) (lf 69826438291503)) (node (lf 3440987) (lf 936838887815741476) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 8707718976887310499876) (lf 77978150488493595035746308)) (node (lf 131403384971431) (lf 819738703387082776) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712209) (lf 8265006136212335362102) (lf 1712209) (lf 1712209)) (node (lf 132507192090799) (lf 122606955495466) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1450121) (lf 1008913529116033048) (lf 1062942977796046890) (lf 1450121)) (node (lf 34638307680295) (lf 1008898681950502942) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002143725928598) (lf 1008908579434659898) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712114419) (lf 1044957721847988286) (lf 16712114419) (lf 16712114419))) (node (node (lf 2080563215) (lf 107214866579514) (lf 114354578489400) (lf 2080563215)) (node (lf 35738356146207) (lf 1117009263874179102) (lf 35738356146207) (lf 35738356146207)) (node (lf 6510288977) (lf 1008916276150272072) (lf 6510288977) (lf 6510288977)) (node (lf 141303889133760) (lf 7231916385199915925512) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 97318121824421) (lf 116561319788628) (lf 9003074071839315427408) (lf 97318121824421)) (node (lf 15503843527) (lf 9150512894450206359592) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642313) (lf 122604673761288) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195187) (lf 8707745986390446866446) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 1153052357497307172) (lf 9597689991)) (node (lf 62125695688745) (lf 8265006119719660945432) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027448521) (lf 100064014467126) (lf 14027448521) (lf 14027448521)) (node (lf 62129722695761) (lf 140752455024682) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1243039678052057092) (lf 107215269134366) (lf 8781713122063677227050) (lf 1243039678052057092)) (node (lf 35737953558569) (lf 900819985864507422) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272265) (lf 927847081589702720) (lf 15101272265) (lf 15101272265)) (node (lf 66528306077753) (lf 1099008066416705644) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1368227) (lf 1008911880586788928) (lf 1071986461069115448) (lf 1368227)) (node (lf 105015911309487) (lf 783718699239850024) (lf 105015911309487) (lf 105015911309487)) (node (lf 1925351) (lf 116556688949324) (lf 1925351) (lf 1925351)) (node (lf 3482023) (lf 1062924286098374664) (lf 3482023) (lf 3482023))) (node (node (lf 7181131819) (lf 131952335093872) (lf 7181131819) (lf 7181131819)) (node (lf 99135754527527676485877828) (lf 1116985075021316136) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388457) (lf 1004399483456716814) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440961) (lf 81367887446036) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205152083657170950) (lf 3473785) (lf 936839987327369254) (lf 9740205152083657170950)) (node (lf 16174817457) (lf 1080947480969445400) (lf 16174817457) (lf 16174817457)) (node (lf 102762974726248130400632900) (lf 1116992771602710582) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363505) (lf 1071979318672736304) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268893319) (lf 10939777054) (lf 1044931877553012784) (lf 10268893319)) (node (lf 34638710399027) (lf 102262903357470) (lf 34638710399027) (lf 34638710399027)) (node (lf 104576584825608356753915930) (lf 954868682440998976) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153058410315284696) (lf 8707529810309797806088) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 100616656707719) (lf 954873085252239432) (lf 1071971067906097212) (lf 100616656707719)) (node (lf 11806208975238779568176) (lf 837761894768394280) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852630117) (lf 1008919574685155406) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 1153035862943596552) (lf 3375385) (lf 3375385))) (node (node (lf 7315365937) (lf 1080947480969068568) (lf 7315365937) (lf 7315365937)) (node (lf 8560262142083443753096) (lf 8855301942174068244526) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 1004396186398179364) (lf 16846266603) (lf 16846266603)) (node (lf 3490121) (lf 8707610890496253411364) (lf 3490121) (lf 3490121)))) (node (node (node (lf 25840603750407) (lf 3473791) (lf 7231916403891613597738) (lf 25840603750407)) (node (lf 12013838485) (lf 1008889887736987672) (lf 12013838485) (lf 12013838485)) (node (lf 974871) (lf 900822188511789114) (lf 974871) (lf 974871)) (node (lf 9445818463007429755056) (lf 17181696056) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 972861642219094152) (lf 107214061666350) (lf 8707908134668730171440) (lf 972861642219094152)) (node (lf 1126004372998078618) (lf 1117002666804314142) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321749) (lf 1117002666804346952) (lf 6510321749) (lf 6510321749)) (node (lf 68727329366077) (lf 8560036922513145774088) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31339370061863) (lf 131954482479180) (lf 1153035866567475262) (lf 31339370061863)) (node (lf 46734412128261) (lf 7600959370658021179432) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449944167) (lf 1080987064193646688) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 765690006005432334) (lf 3326245) (lf 3326245))) (node (node (lf 61027123585067) (lf 7379481339386699038744) (lf 61027123585067) (lf 61027123585067)) (node (lf 1695823) (lf 8855446057362144362542) (lf 1695823) (lf 1695823)) (node (lf 8389501005) (lf 950356289538883622) (lf 8389501005) (lf 8389501005)) (node (lf 3424597) (lf 8560081973902582349860) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 106663500726406) (lf 3162467) (lf 8707745998485074772004) (lf 106663500726406)) (node (lf 105015105872015) (lf 837753098675372056) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750412361) (lf 864791192469504054) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080995317913796814) (lf 950373881993625642) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 114361021612168) (lf 1116999920173121560) (lf 8707718980185845383210) (lf 114361021612168)) (node (lf 93696104730988573316399126) (lf 92367432777758) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120901717) (lf 1080966173606936634) (lf 8120901717) (lf 8120901717)) (node (lf 1117027414004498644) (lf 1062957271447396420) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 4362330137) (lf 1080971125435793466) (lf 17180360760) (lf 4362330137)) (node (lf 34638576148511) (lf 1117015860944044062) (lf 34638576148511) (lf 34638576148511)) (node (lf 1013431976714764496) (lf 1117002667207360584) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1157561459784024256) (lf 8781442887394336833544) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 128104984289447) (lf 1117015863829921888) (lf 8781713156148537688168) (lf 128104984289447)) (node (lf 44535120453701) (lf 8855392010868080934952) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751488355205487820840) (lf 936823494854443016) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424567) (lf 8781695092272004923406) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134610055) (lf 3441009) (lf 792724797640802342) (lf 10134610055)) (node (lf 7583834161) (lf 864774699795087384) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353737) (lf 8855392018564662329398) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510992464) (lf 116010288382000) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 117108257235091) (lf 13086851102) (lf 801737494722134064) (lf 117108257235091)) (node (lf 66524279136297) (lf 1080963973643681822) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564270233) (lf 1116998268757835840) (lf 14564270233) (lf 14564270233)) (node (lf 113643491687329514818043960) (lf 140753864745076) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10773348921001831055364) (lf 1080971125838446656) (lf 936853181466918972) (lf 10773348921001831055364)) (node (lf 105565935550638) (lf 783718702595293224) (lf 105565935550638) (lf 105565935550638)) (node (lf 1990891) (lf 123153758814284) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 7674701293364533772296) (lf 3211529) (lf 3211529))) (node (node (lf 1053944579064422562) (lf 136352529088632) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 99135754527527676485861384) (lf 7822239238048180518958) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789159081) (lf 1004407180038225934) (lf 132506789159081) (lf 132506789159081)) (node (lf 3178821) (lf 140747420958740) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13490004103) (lf 3219847) (lf 1098969576328626214) (lf 13490004103)) (node (lf 11289920815357227327522) (lf 7822347312344609701912) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 134704470204565) (lf 7600923351756606799930) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347153) (lf 116010422599730) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 819738705199775878) (lf 1008898686447255592) (lf 140749300006960) (lf 819738705199775878)) (node (lf 34638576115755) (lf 927847081589604382) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056413) (lf 1008911877969543232) (lf 2056413) (lf 2056413)) (node (lf 2056315) (lf 738665109437841416) (lf 2056315) (lf 2056315))) (node (node (lf 127005338427527) (lf 1117002669690388552) (lf 140753058463804) (lf 127005338427527)) (node (lf 17181450430) (lf 837761897989619752) (lf 17181450430) (lf 17181450430)) (node (lf 6778560549) (lf 113258154393678) (lf 6778560549) (lf 6778560549)) (node (lf 3522841) (lf 9003074032256896827400) (lf 3522841) (lf 3522841))) (node (node (lf 1433647) (lf 6420223625954293252120) (lf 1433647) (lf 1433647)) (node (lf 5167996939) (lf 7600959373956556062766) (lf 5167996939) (lf 5167996939)) (node (lf 16040943819) (lf 116009483075620) (lf 16040943819) (lf 16040943819)) (node (lf 3457357) (lf 765702100633337892) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9961593105864873598982) (lf 878297595049787416) (lf 9002803834970951778346) (lf 9961593105864873598982)) (node (lf 11946721428) (lf 1080947481909264408) (lf 11946721428) (lf 11946721428)) (node (lf 1777863) (lf 1080966172667117626) (lf 1777863) (lf 1777863)) (node (lf 16846315699) (lf 116012436029500) (lf 16846315699) (lf 16846315699))) (node (node (lf 118757524668552) (lf 107214598144054) (lf 8781713125362212110384) (lf 118757524668552)) (node (lf 4362575931) (lf 123151745384478) (lf 4362575931) (lf 4362575931)) (node (lf 8389369941) (lf 8265069196502723313736) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050138345532) (lf 765686707202113544) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 57728185999399) (lf 13087244364) (lf 8560226106682844512324) (lf 57728185999399)) (node (lf 116561655931074) (lf 9150485872852442087464) (lf 116561655931074) (lf 116561655931074)) (node (lf 7449927719) (lf 123153759043680) (lf 7449927719) (lf 7449927719)) (node (lf 3309863) (lf 8707655914397899292686) (lf 3309863) (lf 3309863))) (node (node (lf 61027123585039) (lf 8264925054926368129048) (lf 61027123585039) (lf 61027123585039)) (node (lf 61028197523471) (lf 1116988373556199470) (lf 61028197523471) (lf 61028197523471)) (node (lf 16108069098) (lf 122606687060006) (lf 16108069098) (lf 16108069098)) (node (lf 3359063) (lf 855774093315080228) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 4630683653) (lf 3342691) (lf 8781587017975575740452) (lf 4630683653)) (node (lf 7010555477762724118670) (lf 8855274908481676066840) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418185) (lf 900819989354315830) (lf 62127843418185) (lf 62127843418185)) (node (lf 1076488969238724782) (lf 1062942977796235306) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12013723795) (lf 107212585271320) (lf 1153029268155433002) (lf 12013723795)) (node (lf 105015642742935) (lf 927837185984806942) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288921) (lf 900825483691229248) (lf 6510288921) (lf 6510288921)) (node (lf 8523800631) (lf 1062972121565462608) (lf 8523800631) (lf 8523800631))) (node (node (lf 158333969612824) (lf 900827140743299136) (lf 1062957271447273528) (lf 158333969612824)) (node (lf 69823216705567) (lf 131949717749790) (lf 69823216705567) (lf 69823216705567)) (node (lf 843877) (lf 1080977167783411788) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 882780298319167496) (lf 3219847) (lf 3219847))) (node (node (lf 128104447385737) (lf 123153624596547) (lf 1153055660595642472) (lf 128104447385737)) (node (lf 44535120453641) (lf 8855446054063609479208) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751488355205353373736) (lf 1044957718224109576) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211577) (lf 747678906030800916) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13356032135) (lf 3178869) (lf 1153018272770555942) (lf 13356032135)) (node (lf 11879702697) (lf 8265042148516679974936) (lf 11879702697) (lf 11879702697)) (node (lf 1080987069898670280) (lf 8855446061760190873654) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13577312604388730732592) (lf 1004410480854859824) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14295441557) (lf 123158389325854) (lf 936845484885475376) (lf 14295441557)) (node (lf 66524816023577) (lf 864793387331960862) (lf 66524816023577) (lf 66524816023577)) (node (lf 761931) (lf 8265069192104676802624) (lf 761931) (lf 761931)) (node (lf 136905775554793) (lf 7231763262812585050120) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 30239724216359) (lf 105564056027200) (lf 936856480001851452) (lf 30239724216359)) (node (lf 35738356260913) (lf 7600878305864728363048) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990819) (lf 136347764326476) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 7674728314962298044424) (lf 3326217) (lf 3326217))) (node (node (lf 3288686629) (lf 783709901133430808) (lf 3288686629) (lf 3288686629)) (node (lf 128107132035269) (lf 7822257252446690033710) (lf 128107132035269) (lf 128107132035269)) (node (lf 8855486620552901755048) (lf 1062972117136277518) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293509) (lf 9003074038853966594068) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11342651529) (lf 3441021) (lf 8707800042780114944038) (lf 11342651529)) (node (lf 12282388627) (lf 927825094578389016) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 9150449853951027707962) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419314353) (lf 14965768248) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1677893641) (lf 878301994572759086) (lf 7674728336952530599984) (lf 1677893641)) (node (lf 105015911276715) (lf 1116998268757737502) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728715) (lf 1080969472141819968) (lf 1728715) (lf 1728715)) (node (lf 8389615675) (lf 8560027915313891016712) (lf 8389615675) (lf 8389615675))) (node (node (lf 8486285992611741450374) (lf 109964250021960) (lf 140753461166140) (lf 8486285992611741450374)) (node (lf 565315) (lf 7600923341861002149928) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 1008922873220038740) (lf 15638241445) (lf 15638241445)) (node (lf 3473695) (lf 738668408241160206) (lf 3473695) (lf 3473695))) (node (node (lf 61026184060967) (lf 756688305382555672) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551710789) (lf 1008901980485681198) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 1044957720103157796) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440975) (lf 8707628904894762926116) (lf 3440975) (lf 3440975)))) (node (node (node (lf 113811198697607) (lf 878304192119652376) (lf 855777391849963562) (lf 113811198697607)) (node (lf 134152365310100) (lf 783718697226534942) (lf 134152365310100) (lf 134152365310100)) (node (lf 2023635) (lf 9150512904345811009594) (lf 2023635) (lf 2023635)) (node (lf 66528306159701) (lf 129749620514876) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3959676955) (lf 1008913531129298998) (lf 97860561862706) (lf 3959676955)) (node (lf 1564735) (lf 8456339486) (lf 1564735) (lf 1564735)) (node (lf 1810645) (lf 8265096218100487585864) (lf 1810645) (lf 1810645)) (node (lf 14093884496544365527102) (lf 7674611221371986198536) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 57727649128485) (lf 1080977173353726030) (lf 8781713136357328388164) (lf 57727649128485)) (node (lf 1630279) (lf 954855485617045544) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 136347898577016) (lf 15638257831) (lf 15638257831)) (node (lf 3391789) (lf 882783596854083598) (lf 3391789) (lf 3391789))) (node (node (lf 131403519221931) (lf 6863008534118911098904) (lf 131403519221931) (lf 131403519221931)) (node (lf 100949364644900102929432590) (lf 8264979114614571089974) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574799) (lf 1062972118746890278) (lf 69826572574799) (lf 69826572574799)) (node (lf 3490135) (lf 140748494667812) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 2617319431) (lf 3260777) (lf 1153049058962374692) (lf 2617319431)) (node (lf 3288719401) (lf 7379562404179991855128) (lf 3288719401) (lf 3288719401)) (node (lf 12396716473473078771784) (lf 1008906378532192310) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856946225) (lf 1071972721200316458) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46730922074131) (lf 100066497314846) (lf 1153035865225297962) (lf 46730922074131)) (node (lf 1107989974220161174) (lf 95665833492510) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272277) (lf 8855337980866691924032) (lf 15101272277) (lf 15101272277)) (node (lf 16577880247) (lf 1071984262045827155) (lf 16577880247) (lf 16577880247))) (node (node (lf 319523) (lf 927848738507571264) (lf 1062963868517138488) (lf 319523)) (node (lf 69823216607263) (lf 8456732702) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925349) (lf 1008922871206674508) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 140746615619592) (lf 3318163) (lf 3318163))) (node (node (lf 1044931881915957384) (lf 123153758814275) (lf 1153055660998295662) (lf 1044931881915957384)) (node (lf 57730333745221) (lf 9150666016837537234984) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835915977) (lf 1004392886386851854) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391803) (lf 8707628896098669903892) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740061028098481635332) (lf 3375481) (lf 1044926379994841126) (lf 9740061028098481635332)) (node (lf 16174686383) (lf 900803496814116888) (lf 16174686383) (lf 16174686383)) (node (lf 1990867) (lf 9150666024534118629430) (lf 1990867) (lf 1990867)) (node (lf 132507192107185) (lf 1044957720908464176) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2080579607) (lf 136352529055774) (lf 140749299974192) (lf 2080579607)) (node (lf 11511308769138242404376) (lf 954865381221548062) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1007699) (lf 927847084810944576) (lf 1007699) (lf 1007699)) (node (lf 136905641238745) (lf 6272559592575707807752) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88859811120682653817520134) (lf 107215269642304) (lf 1098986069003108412) (lf 88859811120682653817520134)) (node (lf 4362592305) (lf 819747499480105000) (lf 4362592305) (lf 4362592305)) (node (lf 7315726437) (lf 954876379156611150) (lf 7315726437) (lf 7315726437)) (node (lf 3260687) (lf 8560226073697495678984) (lf 3260687) (lf 3260687))) (node (node (lf 7315218469) (lf 900803493189894168) (lf 7315218469) (lf 7315218469)) (node (lf 7969930299079227113608) (lf 864786791067549742) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925227) (lf 116008409333780) (lf 1925227) (lf 1925227)) (node (lf 3375433) (lf 747687701855387684) (lf 3375433) (lf 3375433)))) (node (node (node (lf 900812294652502150) (lf 3359103) (lf 1153051258119880742) (lf 900812294652502150)) (node (lf 16308920467) (lf 954846692208443416) (lf 16308920467) (lf 16308920467)) (node (lf 729159) (lf 7822320309438543102010) (lf 729159) (lf 729159)) (node (lf 9445818464107210014896) (lf 129756532932664) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 84628054252196339615170568) (lf 954870335063883822) (lf 8560226095687728234544) (lf 84628054252196339615170568)) (node (lf 102816351084699) (lf 927851479636181022) (lf 102816351084699) (lf 102816351084699)) (node (lf 1663131) (lf 927851479636213832) (lf 1663131) (lf 1663131)) (node (lf 16846315707) (lf 6494001586253917896712) (lf 16846315707) (lf 16846315707))) (node (node (lf 26940786663461) (lf 116559171977292) (lf 8707746012778725933118) (lf 26940786663461)) (node (lf 1663171) (lf 9150449844055423057960) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 1117009264142909524) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 747675607495917582) (lf 3178789) (lf 3178789))) (node (node (lf 34637770743847) (lf 9150341748868272947224) (lf 34637770743847) (lf 34637770743847)) (node (lf 12249124497688531386436) (lf 8265069182209072152622) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 68727060930637) (lf 1099000915631702052) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244369) (lf 792723698397610020) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1712271) (lf 107212584878104) (lf 855777391849996330) (lf 1712271)) (node (lf 31339772796967) (lf 900812289282998302) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826967) (lf 954865383906115642) (lf 1826967) (lf 1826967)) (node (lf 66528306045013) (lf 134154579509308) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1269909) (lf 107214598553654) (lf 8707718984583891894322) (lf 1269909)) (node (lf 69823350956091) (lf 113258019799070) (lf 69823350956091) (lf 69823350956091)) (node (lf 778271) (lf 954873080621727816) (lf 778271) (lf 778271)) (node (lf 141303956250817) (lf 1153014972222357512) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 31339370061833) (lf 1008922877850550356) (lf 8707908152260916215888) (lf 31339370061833)) (node (lf 98531217785703672605851654) (lf 92367298854952) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 950352988990685192) (lf 15503777959) (lf 15503777959)) (node (lf 3244337) (lf 140747018305550) (lf 3244337) (lf 3244337))) (node (node (lf 105015240155279) (lf 7822239225953552613400) (lf 105015240155279) (lf 105015240155279)) (node (lf 8191291231262545068174) (lf 7379562420672666271798) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 61029808201775) (lf 950357389318963242) (lf 61029808201775) (lf 61029808201775)) (node (lf 3490139) (lf 1044925280483246116) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p35383 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x147c0d842bf830e049409081231dee3c4c0f881330a3a147c0aa8255057d0e7e1648f22857f07c40d742838a8e02940c391d71e6e0a0c7a28f19024a04cc2ab855d1e7e3d04353839f057e3c8a0efcf130cd6077c3418785078f213441b42bf9d8a11142a68f19066a1b9c34288390e2e1e5c8d082be873f15747a0851d014a061c092827b02aa07c477b81c11e450a0e0528187049b04942b08132814b029479141df81220932052c39f1e5e02947a281df058e0a0a0efc1df078e3bda389c71b0f1119a607d82e6878f3b9478c839f1e5e0a040528f450ac2047c2a38ec5024a04cc0ae819504d23cfc789856b012209343c387170ed604ec0e781eb23a1077e78c839f1e5e3b9414080a51e8a158408f85471d8a04940ef82c9026605740ca82691e7e3c4c2b580910276478c126439f873e3c8c7a083c703823bda1e3c0a51e8a158477285471e3204940f9813302ba06541348f3f1e2609fc7628f13012215ac08f8d911b2a06c40d685310baa174416282db1e8609343c387170ed604ec1e381ed00363ae4007809b09060ff403c439f9e4602947a28561024a0e7c77b813302ba02947a281250ac209a478982cb1dca047c78c827f0a8e3b14048824d0f0e1c5c3b58133032a3cfc2b5807d23a518163c2884d0f290e7e2e581f303610a0e1348f12814b3b9409280a505063cfc0ca91e685073c64791811f0ad605bc14186e71e823d1c2ae86510bd616fc2e285cb1e863bdc0f1807d1d7201848e6876b0e2e1dd417981a885073c640b7856b0d4e15042a38ec50e8a164c1c687af0d0a20dc38987691e321a9c2a085471d8a05bc2b587450b260e343d7868510761c6c3da858f050a0a0c14085bd073e3cda2dec35b0ac60dc21cfc5471d8a0e343d78f1902de15046c98d8f06ae0d8400b839f07220db423487f30e4a1f5c43285bd0bc63d022dec825101e18642b58541023e364c2ae85ed0b7e17142e5851b1e863bdc2de8669239a1bd430283cb07e51ebe22184451e6e1e6e1ad856306e51d1678c86a70a82151c762881b0e2e20e43428443088a3cdc38fc35b0ac60dd2053c5cb0365029677285471d8a3c64052815d032a3cfc2a086a70ad6029c22184451e6e0d6c2b18373071a164c40f871b0f321e6a053cee5014a065479f856b1e321a9c2a0815d0a8e3b1438f8f3706b6158c0538593071a0dc2053c11f1032206c38987170ed21d0c1e38001014d1c7e05281951e7e15ac78c86a70a82057408f85471d8a005c38f86190b1e206440d87130e2e1da43a183c7014f0014053471f8a8e3b1400b836106ae02940ca8f3f0ad63c64353854102ba047c38f87130ed204ec3cd87970e2e1ec441c836b0e8a1a123cdd1e51e311d163a28f410dce3c8a3a2c55d0bd617142e585bc8e3f0d5c2a087af103220dc1b6858f0e3e1a12052c5471d8a3c648eb8f3706ae153400b844523d23cfc353856b02de47ac34280a50ed21c4c3d7881906da163c30c871f8bbe17bc7a040a59e3205bc2b5811f1d8a04ec1e381cf000a1c7c30c858f10361c5c3a191a101491c7e7628f1904920ccc15e91a10f36029438f8744a3d705bc2b5811f106e20e438987170ed21e5c40d813b057a163c0e783330c3209228f4c12523cf155c0994773909a1dca8f2d1a10581151e78c81250a8e3d042ae813302ba061c0ca826704da3b9479f8f231e263d1408f856b04fe19ac7a386510bd617142e58f431dee078c165813b049e478e3b591e1909e1e1a2a3cf19024a099c1368f231e263d1437381230cd6151c8f181330a3a147c2ab8f3f0d4e1a0441b87130ed21e148f08ee523ca093c16282cb03663bda8f2c27b04fa05540fc8f2ea3c3048c0b7827f23c1478e33581231e3205740c381951dca3cfc13f86a70d0220dc38987690f0a47861e3800504a1477e34e82a108e61b228eec4a123b713dc22a47b3907a1eca8ecc1f30359475e0928563026547562ea81b2a3a7473475c51d19e86473e2e881b08be713cc24f850e8bdf17bc28f85f2a39b048401081e102791d464308750a39715cc2d949d1856a0aac15b89d0a33f0abc15c89f89de73bcc8cb4f35882e161c8bf4efd803e15ac09e4ef3a33a186c8cf4eb5833e06642ab85b29d6319b42a9868e836b172c0da47c58f8a3ac475e81e51df93ac60f781e71d611f167798eb503d23cd2394c843108a1e9a393c84710921c9c39487c50e9a0eb423280dea393211c8e3c8330f893cee28084a70862143a2dec5bd03c63d0c1cd8f3a8b7b3bdc1cd8ef48b7716f428e85baa38b140425486fd0a2146b628191aca38738dc71a8486a383174c0d851bfa37e18b43159122a37f42e431390baa37b0bac8ddc6e10dbe14ea1e3c56b027d0f061e3846f078146e61ad844f0abe0dd22e6c5cf0b9a138a8dbc0f9001d46d625780eca36720142cbc8550fc916562cb85170b2946c642a8804a35f0f2c1ee47db8e521f6a8d6c381080546ae76f8f0302de3c2a30ac5d10369184e30a85270c2546a625880ec8fbb1d64406886881df06b40d880fb0ba6175427140e581de11cc0724421873a0da421082e58f62213c3ee42e385ca138417151a78426056a8d2c5530b65468e24e82b10d592726310861d229512d625a8ad7199a044451544b593922c3c0878a6488bb10e422e84b50895272608a81131391468676280d91e31) (ReplayFast.packedGroup 6 0x1c863dd837e80c71ce403140078e42001a38cc719000d4aee2b5813f823e04fa916c4f924591be627e86f8a3471a548d1528989624a2238bc1270e2d3cde0948f36836b04a40da51c18252470230ac1290c290dce1ad83728ce310fc338409b8882026a0acc12702b1056e093815a835b04a40d645138a02144a287c5010a1d1436280850c82af049c0ab4155824e05520a9c12702a5116621d845888a710ec22944578876115a1e8c35f07a10dbe1ad836e86e30d6c1b843ff8a060ffa28ac5010a290e2e1ae838a835f04a40d741b1825206c2200c50308010ff628183fc8807140c20144058a06101276ac0a51da909960958264a57303248d440a78252029a6c7c1271b1d475609491d48157003c05580c501cd48ce27a92328a2313d428084a70a214ade28084a90a214ad627a8501094e10bc2874455894613dc21d80bb08a94ace8948445222d4ac620c85df23114abe1c08427078911563458454a55b490435652ab8aa61a3c29485b4a55313ac3688693251d4a9e27b921f02054a9624280e8a547140c1c08486a54305c47e040af81d203b40579250a53f216c3e8c80d0fa14a763f5885aa5370de48d783a923cb47943e55299a3ce0e9a94bc43300b2039c24183c4a51f12549475295855e1a543565293853a1bb2948c5010e0e1442947c8530dd94a3642086a88e531ca41a347c3908a1f0a945c6b1107e217e43084fd10be1bd28d8c6dd09fa0c4434b86f48f3f46c43cf52898d3a1b2a919c50124654a1e15792858d2a1ac2224c43908914a0e2808510a50320ac31a527f86f20eb22bac6cb0aea121a93ec363074d1c7600388010e3949ee2a8853aa4f3475c1e05277847e10cc0475275830a3b6a3f5c80d0fd51f4e43087d2a4e313f434992709b2704a46c95273863649aa938c5f90c6a1be4937d1ff105520c64198830a4db058c78151aba06606148d5526b826e0a32934c4252359214e356829d853a214a933d2530d5948ee21d84f7017648ea3f2c4ef0fc90a7642a884085370a6c242829c8fcb1b443498439091e19f43f25221a4421aa2932c0b7019212940745263899e13441735261887219f4225525f80e2023a92ec4ab24b70324912525984aa09ca92bc05923694956280870324651f9622587e50fd62154406884110c6216c35486f30c361ba2929c59710814946025800ea49f091c1aa524d8d26474a8eec43b23b91e3614482d10f1a492e42a879ea49310e41b18446a48f1b448fa478b90c21e2a8fbc4f723ed491604380e4a48702c40075241a3fe20fa91fc3790fdf21843f78468a47b092c14451db8876476a91dc4a508a91eae3d687aaa4730274081523790ce1f6641987d8a46b161c8c95233886a144a908c4fd063e4842918c321069548be05a80e4a45b124c20d8508a45710fc27152298aee16da913c04b0155489605a80e8a3e7140425491f2a44710b4201522188c60eb2412c43b10491d6e3d6875a8f1f21143c7474b908a1d2a34dc5df23391a6634d86990a75487e059800ea43b10ec22a445188761142405c80d101536562e286391b29486e1c284868d0f1a1c344853aa433095417152178dae0bc4376521584aa0b9a909c4b101d148462fc86f6a41f12c47a2520d89ea040a3c9c7ad0f25482e25685ab0d95481e25880b5240d48268d887e4a40f03a4902c0c52407031c00751ed8a0212a48f65201900647fe430885ea3fb095414f51fb89fa1a5c18286f4a3f302d408151f7816e040a8fac4fd0d2e0c7437a40ab8156003a8f9c4f50a2147c61c083c4a3df215442947e78fce1bb44228856a3db13d43808510a3d70ebc8f3c7e523cb21543e051e3908a1f9a8e9c4fd0da23cfc37a91d190a646c642a8862a34346c44294f45819203a23acc80d0eb13d0e405880d10913cfe36886ec8be714042f94f37840e473a3b4c0430aff1da4426872c8afb15fc2be84869e33174430846cd824e15fc3664f138a66149c01581569dcb15442f8474d901a1d32762c5510b6906ce09481b2825f18fc2f5411d823a04ba6cac5510bd1364e2e581b09b2319342f74d8f83f615dc0c7871690772c8412a8b22904b13cc22a47af814a3b543d78f4103923c8a3dbc8010f6d207e2a3875e8f5f1ebc2f786511e8d20761c2800e902f0d5c222836a8f6b04ac293852f02b6002413247af9e12029476a81c31e451e5e25084868d9b00dc0ac46c58d8a11c436647958efe1e2641e881c8f0f17142f5478581fa003a3bac5c50c7217b23aec205006206c4293815a8e9f03f4173424f823e09fc12747158e2a001a392c55d0bd502960528f090e4a3c8c0528f09038e3d040dc872b1ded1d16311858e8e57172c2f84283850608ca392c55d1e82071c7914723909a1e1238dc72b0e9d04ce092855d02650dd61ad83748e2f00c40ab4711824a04ca341c51b0ed6213c4084547909a1da21e3c51b0e46205a1cfc8270eb90afe2e385c909c50a0e3b4884d0ef9077e06682a2814b02940c382831e5e07e409281330a8e3b142b08f45014a061c8eb855707821ebc78c8f3f0d4e14f428e86851dee0afc79b801706ae04940aa8157003600c475c806103be0e7c79782911e26024433580070d060f1c38841df84f6151c76285611e8a02940c391d70aae0f043d78f191e7e1a9c29e82bf05063cbc14881de8d0b061c09281f10266)) (q (ReplayFast.packedGroup 6 0x40a9b8c4ed06c64dc29f9c5e70ddd4fc62d793ef88660f029f6c6950d2631229f5cac71436044464353e9836e07140e19086a7bf06f40df90c8a727024c06747ed8fda4e4c18f831515454e4e548831717551fb638d8311063a2a4a38dc319061a0c6c56446af892a4f7a226c439089a1f8c3f685970fde1c6c42080df07321aba96ec0650219212e03a808e88bb0de496e444d8872117422693e901be1d1c38d87ef10964e4a9f4c39307461fbc41f86aea7cf04444ff53e58df24f8e9008508a7c30fbc37d53df891e127452c53dd89da112a9edc4e708954f6620b91eaa7af122c248848d146d4f56537811116314f4e0de81c320e14e669cc80de90bf217c28453d189ce4cc29e7cead0dce3aba9e6c36308914f2e94e8f3ea793482492353c7822229829e2c4ef09e2348a9e1c31d063e2eba9e0c6d1255a1bd29dfc9ff02222aaa9dec6930d2a30d29ddc80b0a114ee635693b79e8614229dac6930d2a30f29d9c2e723820b8a9d8ca7102222c6a3c9c79310d54ebe247867d09de4cc2003c3c7004a001a9d6d1ff23614eae1c0842507891436237850ca7530dd41de485f90be200a9d3c67d0d594e9625685ab07794e8e24692f4a74347bc37647258b961c929cfc55703161c423abc75707ed4e7636e83150de94e6e1af84e2a73300ec1e053978ac21a3a9cac6d10cfa4c329c9c3910d5d4e461b1913683bf05040ef829b04c2003a8fec47308e20c848fe538f8282066a9c6c14303314e2e2e2853aa71305040cf5387853609c49c2c68505c54e0e2d886caa70306ac174537f89564dd29bec5ad0d894dee2ad8370a6f3157c1b884f31e754dde1c58486a6eb13d4941537390a21ba29b8c44725e20f92413c82707c14dbe1f0936d8fa221a29b5c44724a7494c35453698dae1fca9b3c5df26bf1f241f040bd8f861ef41d680bd26bd4d963dd884890bb030c92386970f7a21923d0c7a110b94d8e3ad884aa5a702dc25292d2a6c312041e2535f807603b29aec38107f94d6e3ff87c324e54d6602c80e4a6af0f2c3f943738abe0dca9aac37924454d4e25893518b5a1b2a976c4e7091610541b192eca69f01cc00742538062094a9a6c58d250d4d2e02b80e484c7098c33853498d2e4b822d4c5a90a754d1e1b19170a68b16bc219824507821c7c0d053438996040a758c26f1d6209e29a0c7d910114cfe2059222a67b15541ba533b89820f8299cc5830d514cde0739335818e02aa999c7d910ce1be28f5c36309da47ac2245331a4ce112a997c0d90d594cb605d8452a657111c994d29d0dd14c9e3e583e4a64b13f406086970f7621a4379532387e248dc3795321900e1f0c1d7531f894e143a98ec3e109821ba20a4c1490d42160298cc6d10d264c623abc7d90ead486e017921aa6371b4437953198bee1bca98bc4810d954c5626086f2a6271b44988c6930de54c3e17084e2a61b47d492091a2a617154c8d292d58a521a3a065c0cb25a94c2636e93078d261bd2942c2b125094c161c083fea6070de41f9530189521bf428a52ff89ea3cea97ec5c50be120e60668838a5f712a437e850ca5f31b4437451b3a366111a957c05b095a16c495752f7a46e0fc297ac36308924bce1ed92f18f9e1fa2977c3f7246e1bda976c4490b2e4bae4028508a53313b41b1929908914ba63fa88688fb71f6c41a52e781761a3a972c7cb235d4b8e34992e18da21bd296fc4ad0b62467e8cf83c2a5bb1ef443286faa5b7013400752d98e0e145296bc147001d4b5612b809aa5a713dc229921d25a3157c1b852cfa4a6111a966c5fb07ed4b2e25492c989ea143a963c237011d4b16273867d0a1246cc22552c388b216f413c471d8e3a1fe2960c37f0ff14afe2aa8370a57b050415141df828e077a939d2730d514a5e2e881b2a51f19f48d1527388c60e9a911c3cb07e1473e133818b0541469e12a829aa33f12043644efd86361be2430c5f707e121562d883c0909f1b44908484d8aaa0dca422c13106e9210e1c083bc907b0334016c02d090d20e6065800e906710342ef882987b60fc4413c7d30f9102be25280ae88430d5c210482389d64a3a393c49b0e4d03be09480ee902b12bc94b48138d2e49ca408c50324451d76094875c901f04a48e7480d856a467a3d6c1711df904e608f813884a7049c8d34251824609420d4c12304a504f608f813c8277047c09d4121824206a21b4c35706d10dae1ab836a86db0d5c1b6444d887211321f9c4fb07e5112e21c844a888f10e4223450989f2142237ac4fd0de9043627f810c8def13f437b46f389fa1bca37dc4fd0df50fe627d83f887ef13ec1fb43f189f60fc21fac4fb07e91e863d687a08feb20343fa47bb901a1eea3e3c80d0f8d1cc641e87308fef213c3fb4715909e1c52400c84f10711ec642787b08e87213c3a14761909e1d82031c83300c51f3e41987ce8ef320cc3bc47bd908a1ef23ffc84510851fc642a87f08f9721543e5477790aa1dda3f9c8610fe51e76430879c8f471e8c41447fd8f46208a3f0c7a30fc11ee63d187b886ff20041bf474190021d0239ac8010e691e6641387988ff721343fd473b909a1cea28dc8130a351fee407851a8ff3205428d47f79022146a263c7fd098d1fd63ff84c68fe71fe426347f18ff6131a234c7f508d11ef63f984688f771fdc23447398fe211a21bfc7bd06fd) (q (ReplayFast.packedGroup 6 0x1354175820b293a5342a5dc47d08fe52ea6cbcd971b9a361c0be8e5aaa2b1cd43b2551388fa140423687090e16195c36455118a02194438554f58af6056231cd4f50c71543e281850107b2346c696840f19d13b163248ec49af7543c6bd8dcb02f236126bdc17f02e635eaa87ce2d1b9a05d46c3550d85ee0d2aa85c47f08da03a2a82d5051c5a37a40b78e3eaa130c941a5550788f611fc0a5807100715416a828deb02d6396aa82c167030237caa81c11110f5053e295814f001d54066e58d8502fa38faa54d501068652a2a80ce31068a395aa7fc02b004e0862a7ecad106c62b2aa65d4d329fa532ca628adaa9fb534c5528c0f29f70c5c5f854f9a9ee38b46e581611bd153dea7b8dc302e637aaa7bc16702be3732a7ac57729c700ac0ac54e18a022fac54f811113e552fe23e847f05460a840ed9498a97335ec0b68dc29b67057472b8dd102c205ec0bc94e31bdd36a6a5394b9297e53226bcc15d1b52367c0bd81791b6653846bc54f388fa11fc15154f18062054aa5cd4f1294f52e4a5354f1a9922adca77c31f18b553aea758de91b0a058c6e554eba9d6057c0b48d7aa9d735f40ba8dc2a9932f34a6494e729d553b655085f7152d53aea748a95060a2a42a74c30b063a2eb2a53d4a7177a0c2c54954a785fa0bfc5504bb18fda2a84a538bb0a9cf135426992149b2f365c0c281791bad365e6cb817b1af553362bb94cca90b5214a7594e91c5a05840bc94e6a9d752140ae8dcb1b9a059c0bf8dc329c235eaa74c15d02be05cc0ba8deb29c2361aa73c15d290a37a4a708d84a9cb00ac0ab54e382aa054c2bb802b1b2d538601594df8aee055a9e7d3cf1d055376a6e94df1b8605dc6f954df82d6057c6eb54dd9b9638fc0b28de8a9b7140c5948b2f0a062ca42fd8b8a965317e42fb8b28a9b3140c5d194d7965a18045c24b21803a010a547ca8f29ae29dc18e8b20951f2a3c59783191681535e18f831b14f15296a5294c3a9860c7c1898b50a9872a3c18a8a7a903f0e3421b46398c72086a0f5c81f2959076e16b832c83b30764a6181db03d5530ea618e3283b336e474581d91c8d53562498c9aa9a7534c185830505fe2a8aa69d4d317fa0bf455a54d385f20c0c56454d189aa134c23e847f05ce0a8419754cd82ae002c29d54a3a946533453e94cf862e2d8aa66c2fd05fe2a3aa65c31d06222adaa64cbb3152a0c5c5e65487840a521aa63c01f293d53161878c5a83d7073c0f781eb1b4e521c6f454c3839e07740eb8daf290e37c2a60c6c90e1152fe189831515b552f62bd8156a9770cb419581f9054152e6184830705f62b22a5bc01f027d52d6280870aa967009c03c54b18c4652be2b38590a95b00840f6949ea933526419754ab8056003aa54c3411c59529e1878bbca94b2c8c597831714ed528e5a18a7b06162d4231cc5730a06171431c860ea943037401f549f8ade04f2a4cd4990659527628185d10af6185aa4dc6450c25526626a84d304aa0baaa4bcb5b16ae52562058b54a9271cc43bf5491827a523e2c8948d8ffa1dc2a45c267020552262bd8716a90f140c0188078a90b521472d8e2d02ee3732a42d4851c7e05ec6e5548582e606046eb5483895a12c402f444f84e2113c1375481840a06c2a3fc03700620ffaa3ec20d036151ee02194798f721cdaa3bc6010ded51d61bc840f07e551ce0888113144951c64b0895f001d51be11d834a99e333c4672840f1a2d337e20c8cde99c710342088ce299bf104c20d8cde99e3102c20a8cf081c300a4070805ea8db0d8c20b917087770eec426519f895a467aa35c059102a039c2d2848306ea0efa9b8c48d26e151a6249840f0a11519e249946589d61422a31c4130bee5184379846108c614249a083f0a8c3219c43487d910160fc422f8508a66717dc430869726654cde05b84f7094a114c90e855f06e2016499b545f8aaa0eec1b850b7a23e42dc314911ca7ab4f546b4545d83ee06c2a2dc0b708a55166a2c8ff31f8a05b476b5459a8b205840bc8ee6a8b33c6c0b1903ea8af20c44045455871a16caa0bc415282d514e1cd8ce4a8a351448428fff036e431aa28d4510372070c7ea54519fce06f4835544f84f20254132544d80fa022c1ff544b892a10649dc5449a14a06f480f544782ca05ac7ef54458222222aa21c9dd02222a227f0d0651fc206f48605441a882510c80381c71ff1510e0e181c5226151067f090d503924302a1fd43f2882252c20c8942a883106c20a8966a87f26344a4841112e9094e2bd8252a87b13cc24f9282a87716bc9d5543989d21422a1bc4e908321422a1ac4e9082a1422a19c4f708a150c608f8123051550be27b93f4a85b13041f8536d879617dc1f0936d0de550ae21985af078950a636886ad24821bcaa13c5c907a1509625083c4a84706c42e885cb0cc5508629385b2a5ef18041bc83cb25ee1beaa0fc55103394a9e8db92a6a83b01c4007541b80b6023aa0cc11d0b221ff43b3541786c6139c8d787cb25d5505636e885ea82701348db5411811e10cc1b7540f88e6120c1e1540d871201cc1ff53f180b64fc2a05c6ad053a1bc2a04c591280f010ca02c7351041500e1e583f490c3105c1e5837910c150062158512a7ff123c24c8a34a6cb4d9435853fd89f648fa9fdc6d70bbe1bba9fcc6d126194fde1e884e28eaf1d5c08653f581f6) (ReplayFast.packedGroup 6 0x7e40888039015628ba4f5cb8304b2076c26a84d303fe07d473482e918b60bcc66e425980fa27ac5c18bfd0a06096465f850119a2076c11f8cd70826022c6d849eb97062ff45da825997fa096417b81db1706140c26a84d31af207f40fd81f105d2368c71089eb17620c5c7138acf0cb60fa47084d7997fa0bdc0ed8b830a0613542698d79159e3604a658aa505d207dc6c389bd046e08fc53e8ad5055a17dc7324d87816a542a6c0c2f729e535e65fe82f703b62e0c23e847f05460c7417b84d509a6532c17481f703ea35e411f8c089af30c742818c030bee042c6dc425984b22ff611d81da84b3135426982f703460ba423e847f29960a8c5c181db09aa134c17b81a305d209640fe81fb0fda27ac1648e7d047e2ec45dac10b15b52ec62818317159e17dc56a49eb82162ada3f6cdad037a07046cf81331b6d096617b847d08fe08d495e94ca83b7135426981db13d60bdc1748da9048227ac26a84d303b60bdc1748da90e3653cc3f6812708fa11fc14f8259294a2ec46bc8bb51c06371c0bc8e1d02f6360470a8f130aa253325dac4d509a60bdc17494a503ca54440438d97176a06f46c581791cad2ed62818dd11bba07041648ddb177a2ed432685f717752ec64f584d509a6076c17b82e90e3611f423f829f0992522a3f6c0810482529438b8d8f0a3a1c446cb471b8fda2ec4a68871b06262ff24f5c9eb1b0e378c03e8dba9b0f01f46d749eb83b627ac6d98d871cc237e26efc1870e21361e4f581db0a06184c6c38e1d1bbe382c12394989bbf078474481c11bde377c6e84e899b0e37dc6ed8ddf830e377a6fcce211cfa07840de81c11bf237747518187026536ce0ed8de31c1636cc28186470c25378e0ed8349293127ae0ed951129c2378c4f583e91d1217dc74686510cb63a5c70881c11ce13a260ed8b8309aa134c7448bcc9d1b076c5c184d509a62f1c744c24106920ba4a968e6893d7140c26a850109922a5c5ef811123f227aa6f1c1db1d1a3a0c7138dd7293206f47448de2aa23140c3098d870c8e375aa70c1db1d16388473e9499037a07046ee8ea31d13157412087109cc307a47134e5b830e47a26efc5030af654a430b4db383d23a2a0edcd9303b6135426984c9020606b417382671b6639a474481c91ba536ce0ed8e5b0992135408184d3035a0b9c133826b29ce01f440780b50a0639846ef8dad1cfa36cc0f7810b151e2a8454b82430bee2a72730ce611b6e3a8c0f7810b136e2a441568241151d377e0e48d9f1bba377c0f786e729c153465d8871b0fda2ad2a5fc26705cd396e0ed84d509a613246c981ad05ce52fc72d810304d65302a5fcb8309aa14042648103016a09aca43d3cf1d5f333c56c81111459367666d86011975361e281863f0c25076e5c1850108fe11b40ed8d870d0a36741a48e5b010e03b46cb8e6794fa2d6c08889d29b3b361c3428de303b604a45c1847f08da47640d895271e260c840768d9d1cce37ae0bc8dcd81ba274a6c3c07d036214c409491d905ae135423f80871bd602c404d41db83b60904a8d41db83b60904a8c41db88fa11b40c781db06921b2c09491d903620b5c28f852f04de4b9c13841db831a521c0ed953304de04a4a8881b097070ccc6c3953729523abc5c18dcd29a252d411c832f29320954a5f8147036209bca88c53124855346a9195249b9b3abca5483332a262e0ca5481871d5e361c19994b504d208e4a684b839d5e52a41999513049a0ccca548eaf1706396c0438d9697073abca5483332a2252a404580871d5e0ccc23d846d2a26396ca5a83c50c8e0934a54807d011637346d68e7d1ce20fa45c14dcd868237340e48e609707140c2808b8316ce10545ba553388f611fc01c9533028e0cbaa9bc4d509a654d6095812905d5387670e8e07037e39ea70ec1bd039238723d6c11f0f5954ce23d847f028600e2a98c25b01353ab66f18ead03923a0aa97c255065d549e0aa85270361541e71d81c31ce152ee08789da936b04544da54b98aba17c26e1c1291b8606caa51c1b71ba1361e19994a3065a361c11b94a89d5f3a0c1a08e669b0f361ca544ea19cf638c40e28dd09bd711ec23f95209b0f0ccca51832d03e6361c6f58dd71cb7195ca5a4deb9b0e0ccca51832b2976095c095832d0c9a154404395070bda370e298800e9b0f0ccca5194bb065a07cc6c38dc31bd654447418e27037a378a6f9c4d50992040a6f5d4a306660cb40f98dd7047e52d26ebce831c4e07047564dc3866611f4236871104d2157436495131d424f3c7338eaf0d4e2e926c3c33329460cb423e847f08da52a4a5d81f91b0e370c13482670d9203a4a5c4d87a9460ccc19694a903f247a46becd7d010e37ac6e681631b0d370e72d8dc31bae05846f94dc382de05ec6e14e5b9bd6396c0b28dcca9475494a51815d2a4e54b6a968e89014e382c0de81331ba554b60e081c91c16374ca95c1b32a53147c388552786725496734833d1cad528e199847d08fe548c7348da929964af4a51552386720d0472c551f838e06e4a8f5515aa2a0472a8ec113140152e619985010e1254747334d7da9f2021ca5c817902c235f2a90c039001d547e74480a71c15547615a84b4aa3707cc3429519a97e0cba726ce4d1cce060475048cf91a2233c92854178932505aa8bc557032e1c42a60c47d0a0211b4a60549d89a6)))) (q (q (ReplayFast.packedGroup 6 0x148c2dc8dd50b69391e9dd885a8fcf122c277867d0fce112a719c4f12639389e2f385e112cd388605a920e9c17218c703d1ef0dd136ee206936c929713dc6dd4443862e4b8a084c325043503568f68ddd06b614d429184ff1c0e38446f880d512ee268c4b3894b135626b420483cb06f21a4c27884990da24c8c30088e31c3a1a3c4c084390cfa0d8c42e844711f61f8c19287ef0212458206ac52b0a6237c430785231c2216cc27f8e0b088625ac4a1897112ba161c3498499082217dc1bc93191d3e4604432850b0f8602f43de927f01aa21fa221c52b0a62183c29185b306b6177c2218e271c6226144a3898b12e6161c7104e31893e13cc2284e278a460d6c29a8e150d1d38862fb918e888714d429184430d1e38826f8c35f0a620d74295842b1be20ffa710c5df0a4614ac2d9835b0a62183c710836322e645dc2c389b10bee25e2710c95312b6251433e85f72331382e7088e1d12de382c4c34e1d86b6385624f84f3265938461ad835d0a56148c2538431077a0efc02d85b49c1726cc4d7835b0a6214ac29185b312ae105c1b1858722de10ac4bd860f0bee45d2703c35b0a6a14ac291943d0a221a3c2d98e071c1626bc4c3896f12ae161c1b185e322e5382e006800b1c1625aca3889430b0e19f48cb4e0b8bbe382c708894712a619f48ce4e118bbe0d8c91a89849c170d6c8bd4e078a4614d4347835b1346259c4a589ab13020d8c33e917c9c070d6c6dd4dfd8cfa2d8a6fcd17f21be187c8c04df38d2650526f8c0750c220ff26f7c611080937a692d88f69bc7064c3884ddd8a62148c2f64ddb89d2512a6ebc22324e137562198db29ba70d6c1ae84af07853746a22898c9b970b6c271424384860d526e3cdc7081610544a24dc792ba103c4a14dbb894a516a6dcc7cf101136ce1ad835d00b212bc1df4db188124e426d7c4af28d536a61ad835d2749369e0ca91e89b4713dc2294d9f8222225a6cbc4b1087a0d7434e80c9090d3636088888e9b0f04444534d81821e22da6bdc32306a135e648d836312452ff64b8895b06c6262a5dac48b0a112d8e27793290895210e212884293d713cc22946f182820c9c15145a98b4216a2375c6eb09721bc23f6c5e10c6518e624a92c489931744a3e425984b20d2a23fc47f0992381c0e18dc6899306e4a51447f9c62372c0de8dfc84b3364c19180a683ef147429385f083b33a840ec81c3039239120eccdcb038e376a0a7c1d9029e076c5c181f71af20964a9b84d50992040c05a80b10fda003c23f802b29ed11fe0ec81db03ee35ea0ecc1db170607dc6bc81d90a022d6c2818b5708fe52545da447f970635e40ec850116b629f423f846d011204444e980b501cd053e0ed8b8303ee35e40ec85031c62372c0de81c91bfa39146c981cf029e080c104820b1bd2369c723856f004218e46c294eb00262d8c5ab813d0bee0fa43b58b5d176a1d84325811d0a8a38fa31cc1db170607dc6e58e31037a37f40e48e451b26053c1058e470412369c6bc81d90a0627ac5ab83e90c7127ae0ed81f71b9638c40de8dfd039239146c9814f040653e231cc0891769053e0ed8b8303ee372c71881bd1bfa07247228d931af209640d5953703b2135426982e717fa096c12e89eb1b02003c038814f0c7200aca6e414fa9d654040a7927a9b032d8c53e831d166135f62ad83749af3076c0fb8d7d1c62372c0de81c91bfa35e47224d7d83ee35f46e881b9038e371c6bc8dda9afb076c0fb81c3036e3a847038d799b26029c19394e683b3076c0fb81d904b30caca658bfc83b32e0c0ec82590256096c0078df3016a1fb24f5c93f114e0c7447641d983ee2e0c0ed84d509a601340cc814300620cbc5fe8da929920ba479b81d884b307dc5c181db04de09644f58129065e080c0cc8057009a1fb49214bfd9ba639a40e18e32976b541c6ea4bb18c16181c29d4581865a0504150425989a6135417581db08fa11fc4f58bb105420caa0fbc58103ee04945c181db09aa134c23d847d08fe11b46f980ed04ce09b405882590316473c3f689eb065e0cac17582092a4127ae26a84d305ce27aa3f6c5010fd909660ed8b8309aa134c0cf82591762364c053820305cd2ec60ed84d509a60bac4f5949902820caa4f5c47d08fe0a7c4f5458183ee04c40928b8303b61354269847d08fe0624a8b8df304da02d4133858105d60a8419589eba99638cca8f8e688b0311f4269867109aa11ec28082590b96029c173949d0b0214ec3f6c92b2a06229a12cc5012982521a0fbcb8303b61c442ae85610aae53049e78e4d16c1076e0ed823b047e07dc0f98bb10fda14048f482590e221c342ae8dd68fdb076c11d8bb103b607dc10081ff03e607e45c189eb17fa1fb45da808b1af12ed62818bb49af338440de8e708fdb1fb46d14bfd9706076c0fb81f303fe367c10089eb176207e4281808b1baa2ed61f48d7d16ad2ec611b81da93d739f471081bd1bb9096623e846d296a1b2a0fbc2591cb2076c11f89eb04b2076c0fb8e8b1af217dc11b8b8317fa09640ed8503176a2ec45ab4d7997fa09640ed8b83046e2ed45ae8bb183e22ec46f841f783ee08dc5dace6909aa134c174952c93d7076c11d89ea976305bc0b0816d1d0e374ca8b8d8c93d727ac5c1825903b6140c65f850119a224f449f8adb08f611fc236823f0116021c66b84131d0a) (ReplayFast.packedGroup 6 0x286aaa7c1112a7e29d2997c67d265e4982aa6c2f327e5552e8a4909f038246229dfd3bf048e552c0888ab52a922acaaa5ca09140e5526274954510a2551e8ff950d25c5551633e92f98bce4be2aa1c06526095506559953f8bce5172a9dc5e707c152d621294b4aa73102c65c54f78d26310aa3ec8f911f6003a0a8c15119aa0544a7b947d199654e4a9d553d8da2217aa3ec67d28fa1294661553b892a13a464f89a725a6330aa3ec6730cfa51f46615539a9ee0544497892d266e02d402ec6a500ba374aa7bc15119962b540888a2882a34e140a853d5895e496a9cac059245d4e1605a80e50d4a4ab63829257810e0d521ebd1ef0b2e13c4247867d088e0f5c28d51b38bce39a24d3c41506c646cc284415182a2495c55789a70d4a1c141a783212559495e4e389a70d4a4f5438286d124ae2c14a2592ad958617bca7b92aca4af13c433e928f108247bca7b86e882a305444d386a524ae1c141a783210bde320c2f392ad85e6455292bca63134e30dc15892571906512c9ea93951aa1495e2f785e71c9b0bcc885437ba3fe4b8a0a8c37b134e1a9408888891116546492b809d016202ec52d863925da101c2058a3914a2140c1c08839001e013c03994c91c9a46b4235815101fe04042e68610a4af17bc2f38705255a45541798a16a43b495c90e52ad864209541a6829b270a09ba1ebc3d70dd10dee0888a030222269c35285ef0bce0dec52d944b142e0bcc382915486f7269c0888695092a1a9433e870527aa0dec9569246a4af1284961511d89e2179c98e49a79ace2c5c27484952a7229b44d380c924ca356c92b8d0b082a4bb41b18509013a201c072934b0f8600ec5d0858d075d269e62089a713561a9405a934b2a4a03945d08d0b0b76022415784150b1a4472a9cc1111acd54de2de8458aa671b7420a885eaa5b44bc928552580b212bca91d48b0155374e25780592916374c073552181f202d402592512982547e092826eaa37013c1e05519864a51ba4eec38529910dee157837b06a91c76191946e879f0694169437d809e0f121bdc24113b9028622480a1013e146c3de8447079a0f3c1be837b0cfe19dc38e5513848248c2a88c147033d542e1a083452192022c8a25403947a28cc4f385df00d217eca0187db0c65500e2fd9402aa0f19cc33e93fb176d47c6253842323e1540e04e80bb275e2d227d9d1871f6611148b8482d905620b48ff87cb0dea4cee25c933aaa030c9c8d354f9893a0adc35854f78bce178c58b50ff8d520a7614e86e88f7f0f2c1bc87bea0e710a4306850f08de100a7adcfe924f641b2167cf7b1eb606f47b442c98592423c87f82cb22610b261649087058e41ca164c2cf059243f2a79d07b0d4e42a2a75c35d087a121aa74c5e30c65539ea7090ed0c9643caa70c6550c9e439a99ac4732669537612d94d8a1d725fc08988b4a14743ac8c881bb2145536e28f85270b715366062809a9fc7430c7f181c921b54a9623892a4a9a3031c01c4dd39ba612bc02c80ab0a4a14b41ba85b5281d533611f842d109544be09581270541434e86190cd088a3e8a868d0d1067e0ce486190c507b24322868d12f0686434c86a83d921a144be898912d07b244ba85fd0bf06820d1486750bfa17e0d0c88750b3a1660d0419e8345218142cea6690b30686440aa66c33f067242c2726c3850071374e02c8e4d1ba553261e2933d077d530607c812b04ca14d48db442fa506143c21787068a3710e427687f0809302e49a540478e26146a000c04700020122359c0c901d91aae35584610d6547ae20b858723d552d6306935ca46f17dc37c923728054b3e276848f0b0e0d8c96786b2a6d303dc9b454a38192015c0764dfd891e37f2a4ec27904de19b41325499913e2284007549591822314007548b818e014c073548781f647e202ec05d01c951f605b91daa87f0bfc178943ea8eb1a4c18591d2a8d719f42478693061650fc97183412559517627884950a122014a2dd1ef0f9619f4719544b89ee03eca22c0bb02054c1621393048f7f1a4c36e85f726450e9e27f83cb06f20e9c3df87d30fde041c1f9543f8d2613b433e91d28de327843788a06a853129c211850ea83713c41b18ea0a82b19cc9fdc4f527f5500694e8446a7ff11bc28751c9a43a27ac33983610d6647241d353fb893e02ec90e53df8866506a9ecc4fd23fe1fbc25f9306a79f13b49e653bb8b5e016c0cf50b7a37e42da9d2c69328514cb627893faa65312349ec51eb891a47aa94cc48d25314b162ad85f0a57b536ca6c5285863e53a2678ccdf19e1338e2098ce2a4f706dc9ef4721893a4a121acc3590e410dfe1ac837ea4e313d4a004bb589ce2ed28fdc6d123f5499e2e8945ca46b12749ff51d9825247628ccc4fd0fc927ae24f89eaa32f1b7417f9306a30317dca1686f6a2c3100c1c4800e9e2748b420d8809106218da3cbc43b0f2d3a8633e9267088d3a7e207837907e13a3634988531e7d20a61e5882890670f2c27888329d1709e4137866d0d1d3a261ad84f726593a1e1e594749d0b1b74a314e7d85e24fea734d09b21c206e48a24e6586b6252c1af85310a6a00341ae8523016a03949ac934b010e01ec04487110be20d541a583ff04de09e434791ed241e1bfca1f82651cb2451480a82d7037a426a730c2470dfe0d5272cce2712de178c4d54e4d8a56)) (q (ReplayFast.packedGroup 6 0x551451a4777947e555c53045db89ee116227cc4d502a221d427c8247139a272c27485db0bce552436889c30dd250bc42893ad1375176e339867d23ba270a27cc38d0d2a125427c82b101822264463923d2872102c77e886310ca1ddc3ff878f0e42468ca1885410ce6477458488c3158e2c7c21c867706221ef4144828d004a15c4125837f04ee20843fc812d0b22176c0d3816b039548f640191ff1dfb2b1c8d88b1e918f10cc06082b10d2a125407d93f52aca13342678b1f118e4e64a1c840b15fe52d49ae8efd153e203c432831b05d61e3c91e539981820ac434a849509d2200c402880723fe1f2c3ff874b0e42160c77e8aff25f2102c8d752f986c211149cc4efda96a4d7454f85f51df9231e06082b1092a13a48d1883f108221243c585971016111ca1c836108164fc457f8a8d296a204c54f489989d2226446386730cfa477455f93e710a247fc8d88b0a918f13a48d1883f108247fc8f788c723625562463d3e7159122662198247092a03ec9fa942f099a133c44c867d116a22cc58588c72872102cab48af8918f1b4421986951006201c8ff87ff26921bcc39082f70bea160c931866104b635f4a8d800e9133125427491a3108221248f7880b2872102c97c84331192231cab48b0090eb1a5424a84e909f2030c0888875113255c433991dd143629d4aae8a5f061e03dc36e886310d2217c28d875908160f24086954314a955c644c8875048e044413d84952ae220fc40192952872102c1a58a5513c20cc402d94ccaae3044443a88992adb47fcaaeca1b236229d244cc8750866044424a80fb27ea13342678897112629d444c88032872102cab48a5494af4a54223955d13c1226618e80c30d2a1d448ff93d923ea1be426285f5021a4d741f78a5490eb0444274889910ea19cc33e91dd2ade29844fac85123fe491a43ac4e902222264ab6849509d2558ca1c840b0186287452b830f01ee21d44fa82af299a016c4f15563900620148ff91ef248e4f9c50e4875871a1a5424a84e909f21ab441f884110921e2c2cb91ef10160a2414694390816558cab784f709423a2408184df27ce21d2ab7d3e71425558e21c93dd088e1fbc0488367004a15c4051874306b1226621981110d2a125427480fb27ea50bc26684cf113219f44428a6111060c74368885f081655a45274899892a13a4ab1943908162264ab6d2470da255ae43191ef0bce1ba244cc4331136226452b9569a60a52d49ae8073101e003cab3c25b05d5558e4018805100e47fc2cb87ff248e4a54530956313c55596a178b088fcf03643f35563888e55761b093f0aaa70dec42853bf87ae486e43192e294230f4c3f58446936f0bdc97144d582a24efc50884d5137213dc4e584e9139a1a4c9fa9519137626dc9f391d1273913565088151277e13dc24a84e909aa091c9fa810301e2486ca8c92c3069619cc17b95532aaa218c43491ef10165564a1c841527ce2ba290dc4e9154e2a8c7238ab289ab4efc27b843b092a13a425091dd0ce6091c9fa8433020603c426a80f9243654641a582f72aa61a4caaa886310ca47bc3ff86ad057255649f38a8d292a556e0a393baaab34be4563555395922c7c55086d72a834f9c17981a52aa5486e24a84e915662a8ca4c921b27cd28460a893bf09ee1254274824727ea040c0788a11022227dca8c92c3069619cc17b89f52aa2218c43491ef101650e420a8a3d27ce28324fbc4e913f627dc5038e47882a391c9f3c6d72a99284627b810309be135407893f5048e125427484a123ba10cc744867302224f9ca8c834b05ee27d4aa8886310d247bc4059439081621d436e954d1126550452a487590ea2844aa0d2a700e64c124faca1d13ea29d42f382f30dae0694aa986eaa7cf1284744843b092a13a44fb8871140e1b5c953954d2437013c1c28857011e0f143ff921b0b061a4435453c781f2032a9dfc49509d24efc9e393e715c22aac20a8509100647fc123923106962c2c17b9554a7cf4f1c9df849509d24f9c34982472a8248c41a582f72aaa218c43288690b2e1ffc4059439082a26fc9978ae8aa832a9c20a9540a7cf2ad4a8c8247246206b4aad53c7a77e1254aac93c7048e4f9c1a582f72aa221a440581112872105451a53e7a4624f9aaacd3bf092a13a427c955d048e558c088834b05ee5544431886923de202caac943901ee1b7420a83d71479558e24a84e9246204444fd954f140d55769df811114ea28fcaabc4152a7d553e33e89a6a77f13a49df82472a3248c41aa834b05ee553caab955d16122c2c55f9561a5c61b44aafd1d12a9955760d682f709d2556c349955510c621942cb91ef0ffe5574aa289caaabb10cc24a84e9265e2304462955d0ce609e413982570522003c9dd804f23d249e2aaec6ad01b24f72aadc495159227345508b1f034a19f436b85e705e641d406c8b62aaaf13a4aab93c72aa2218c8f7811114be284c368954caaaf102c0d68433092a13a427c95572aa2218c2cb91ef0222556407b86dd07ae146c4f98a5507920f541e981a526ba111c320863b0ce653cea7990a0aab3551450d555789d2044453a89f5143a1b5c17980f7034a5534aa9c7a105a5553e24a84e90a12200c8ff954f2aaa554c5855555a60e4b8c36e8ac6aaa754fc58f554f892a13a4284880323fe5544aa793c6aaa34c1c97181110dba) (q (ReplayFast.packedGroup 6 0x1d2c9e684490e42037c68283610b0600ec9f745698176355427684391ade0c744c9899701f6030c27f809d23ea1be426286cf0db61c742b48beb021a17f430087530eaa1fdc2cb878f0f7a4f34146802506b115a62fa8065247a1e443dd83770ad148f6144828d049607b4173832317d5282618e849d01861a548d1930d107e13143a891ff27b2043437c837700ca17d42b4c3ef102235121e6c15105aa001c1ea809d017635bc6aa8695056213b424e93310cfe19dc21c831d018613fc4cb8993190e03dc36e91b110c621942cb851b0ffe1e3c3de93cd07960f34390828d004a15a496043d5813a13c41ea8a69248e218c2cb80bb09ab1abc9308a5887ab1a5404e82b1275e127406182470176355c18e924710ca1ffc3a5878f0e42037c146858302e200ec09a819f17190b5600382d5022213545038111092a13a427f809d14121b4405d89ff24c20dee1ea87e3020a0dea1eac49509d20f5226ac151000e0b5491e84d4987b101c20a840b18794c16039808ea5870a74356523da23a054226ac11109aa125404e8a750d2602ec2748a7509fe54644ce8a1b14be27cc17b80f70dba4e7442f88630b2e146c1e9c3d3089130f651e8a55140301cc027808e89ab044424a84e9013a02ec26a899d05ee5544431859723de4984ab744d5892a13a427f8a1d14c203dc36b83d5887218e49308dfd07aa478c26342d5800e0b545008a69013a135450a80fb064202ec12a8a5905ce299c367899e89ab13fc07b83170dba4c1c43180bb14b20f5c53342d582a2001c16a84d5048e48c461d44d5800e054405d82d5093a027427884d497731b444cfc5e71bf913561239231069630f461682f709a90b5616a8c871ade02ec05f849d013a03dc5dc86dd260e218c4348759021a267c032859709fe2fac6aa806909da4f3428d8d451a0a0f249824bb9862e35ba4cfd51918750b5605d82d5118f13fca37951905ee2fdc61e8c2d01ee1b5c9df489987ae218a16ac0bb09e2127404e828b05aa322463c84d5a5c6482493042d589e2231a145c28b062e0c7c5dc428b99120c4c5f6400789aa0b540038b11138a2c4c278828b285e2c0c33e91a3108247bcaa2428b95822c4c06091b106220a2a003c2d509aa054444c800714d2299c923886323de13c4a17954514b1001e00393f5099a35bc18e824701861a5491e834b0eaa219419191f50df22fac26285f50c0204346a28065085a10024cdc4f723ba54da423c5590d1d001e06193f5285e133c003831d248e0a2e91e8864800f13c4158849d01f60b1406184ff0d2a267c4cd8d570bce10e433e8ea12662468c00b8365013e20fc42088470f161fbc8f786e9098a130436986d5000e018e144828d035215c4023400781860bdc08582e705d2092c0d1828b00c615c400348999132299c64392c31add48f615886950ffe1e3c8d182890ce648f296ed08d20e2070c7ed52c3861e0ac4061869523621b7498688650ce61e3c144923d849609ca44cd23d142a29a42788898a4970e24202523da47a3224368930d0ce619f463c84f7243948f62788899061e030c158849d09e21a542f382f327ce502c42886730cfa1e2c6ab8289121713dc8ee8459049616f413b42d589aa054416a8aad12160c8412a926327e9242e4858b10a3a313dc271490b89e22b04123834b16260bdc9f391d12aa90b5626a82d51402299c0a8890b223b0c844cec2470695242e50a8a690dae23d627883172abe4b8a3bbd1ef2a9913e6306807508010b5605f84d502a213e43bb8c3b278e091ca8c9231069626644ca8c8717d635bc17b81a501ee1a4c36e800f273a218c434924b0eb20b54086824b00ca01a4139826f1a8a15842168711009a023a3bbc4f10eee091ca8c923106960bdc42288c781ee558436b84f12a822fb2422c4f11912211443ac6d12ad64b8a422c6730cfa231c63c4777848e13c41a582f7187a4b8c43191ef27ce55145fb942f185913e605f84d502a213e461d93c7048e10cca8c9231069626646b78995190e2fac17b869301ee4e740078869009e1d6496e808e89f3127426a815109e2091c27c8777278e5464918834b035a0bdc422956117da214e17981a520e92116486890b108a2ee4007821f009e3e8406b8f028eef13c43bb8bf727ce21448ff844318791dde278942f185a30f49da867d10a6551227cc24705720d2c17b84f9278e48c4422887525c62e744d0899d0eed21d62788874918747bc9f34845921a242c5a58777aab6003a27cc8f711ea2cec2d793f100b64f7c0d0819f108a00c4953407780ee003a26ac4d5092a13a40a884f90eee230c4df84150a1220143e591ef13964474339867d1386231e27b92c29187125412388c3118e50e420a8ae8918f091c46182b1100e48f43ff942f2aca468c574836f25da1114a0b841515fe10b488948c3892a230ca1c8407082a102c45488ab15d62b7caa48ae109ee4a9c081838900e6137c1ff48c384f6200c40391ff0ffe468c9478673118613dca178459020616f41b880f904ee148413248c3961654349a44777892a04443bb88c3118e50e420a8a3c918f55b440148c389d2558ca1c8415147e283444cd24710eb47449f347778d2a1254274942f0eee29d451e8a5f063a10541b1850910be201426087cb07b91dde34a849509d21ddc18e92470da2217c431841523de) (ReplayFast.packedGroup 6 0x468c51f47498ab617242f447478932161c20b9220873300642a7836b0f6e1d9408e4007813a0ccc00388990176211489385ef09e213fc4cf8749017e31ec33e8fb71aba30bc5c78c430bce0c749238e5d0e8e219443487bb01be1ffc35892ff073233e263dc09d017621143a48899133e3edc6218c7a8e9329bc36887489f6f0c849188255270d267e2789345133d323e4ec82af13fd226635280bb04d64be4339809d108a2262621c2b1185e2ee46214c7b971e4ebc52d8d5d27f230ba504c47108e60a7a44cc333000e13d44cf80fb17760d2c9188a09064606c417586cf0e920ac444c4bbb811608ec28981b106920b8a504c0fb069648c41918b8f03624ebc1758a5b1aba30bc367930c933f13c42f38c8f1bfa357463d831714ad22664cf8c2e8e93267c52d47478e8e1d248ff859725c649846ae489588e611c4150912f25ad211619988449123226444a8a09177622442f784f527ea09cc125827909ea040c07885df09e24bfc1b78fb70cfa42dc3538fb52ade298450988510da20bcc18b879d05a13ed6758951701b23ed285bd10b216e231c1798a12a16f0224a8b8087216d3ede91a85df09e245e47db93630d261b4452b90ff062e4da252bc6d114ad4da62c38a0ca6c729841b18a3ea68b19f463d8d5d062e55825ddca09112a22642f384f5020603c49fa889109fe17bc9a2823b00fa022c043851306922eec7588b22a68b22442f784f527ea13c41a582f7191e4d1433e8c7b2ac235729a2c6e910a23edc8ff92e314dd3ede7db80d922514cc634a869316814be628f852f0d1d449e247849d14b52e3e34a94f69413225427a86a51132040c07c889114024fd4504824125560934745826f171e148413285df224d4b0636b86d116a1449e10e84f50206137c97f951900fa022c04385130a1e3cd41a4846f164651347588a33081a500a5c7ca0909ea2e3c1a48f758116144a5ddcc8f14b6285c53789f107ae1a4c431939c971f1a94745852109ea040c07c93f504de099450480f11122280427f951900fa3dd49608b8f062e0c7c5dd4f758bce2c8a758c0d901ba3b1a591d11102163dd2504c4f50d4a040c07c889114024fd41a591270bbe3ac4955824d0d4a3a2c137851d0a3e14841328325035e184488e8a090b12406c0b990e694133d6c1118a0916453ac697f8eb0a24f1a941a582f709ea040c078889114024fd427f92ff1d622e3c12686a51d16449c28f81b2971f323c27892c125c6218c8f783d72ade0ae45c752c194de0ae45d151278bce449a91ec6932835449e85d93e91fe93ac675881250ac21a3c2948535234a46dc026819f028e050c1984eb19d163ac40d085230a4a504a88ed0bb2246188c8934fa9810e43ca77ec55f06e928065008846912b0ccc03385df1132224435285ef112a44ac7dc80d914b219f48ce83550482276c95585892325382e24e80bf0d5a4d8c0864c8f8dae1b446474293852a0a4c2434c3d8dae15b49b94a579c164b8a527c46d09c5282617993e920012806290852f0bd1231e7d480d71e39226644c88b3a7f64de470a4899912217bc27b93f50666019c2ef88951f72455444c80d9225522661798a14912b1a94382889186661864422c0070db313d492a456d89fe4da21e6c56d0d2a0f349a59359133a0bdc42280f70dae224415788950db219cc33e827919ee47a4179858d22112256247849919ed224627f8b9d171a226492346d989e217f62f392c28adb0f3491792a5133a3994463833101924f1ca9643cda6b24b4a003c151000e019c1e6856d139615b436c88910d2a13a404e8247163e02ec58492ed01622ba4219899d05ee0c8c54f85fd15fe224e1e5840b0c02518437c4891817603041588695092a13a404e8b0925da4f4457484331dfa218c43285970ffe1d2c22487210b064be236cc6d9048e48c45594727870a0f1236cc0b10176125404e8b1f0d26091c2748ac716121b74976899d15d20bdc219885f08162bfc2feca01292915b624a84e9013a15b436c80bb138649843f191ff133a26dc2fe46d98d2a1254274809d05624ebc36c86d1017602c4123872710be1fde17b899c8e4f22d44598407082a102c57087f715f11b6634a809d05624ebc05d8b0a8adb15b439386d891071284a1d4727892a13a404e911d01762aac93087e323fe26dc4ce46d9848e48c455a456d8ada1254274809d0176267417b955510c6165c8f7926127ce2afa2b6c0bb013a2b2458586d7133d0f4e40589e2879b2c4404e8b130da202ec4cf8b0285ab16343934067800e054416a83cd11060f4c04e8111092a13a40618695048e22544488a75063a02ec0588a5f25da28f4449850910be200c4028807098a1b6c36c875123fe4f642cb87ff0e3a043437c8a5713e6019c2b686010cfe4b02449c893112e30f400743d382a2001c16a83cd1106027408884950d2a29d45048439063a13a427f8a1b2aba03dc36e886310d2217c3fa859707a5282605d8a5e93c7102ca1c4883816202ec04e8111092a13a434a82470bfa0c7492386d110c6217c2cb8407082a102c9308a35149e220c44287f79402003a2fec695013a298497693af147e0abc4f1856980b64d121ead1ef2add0f3616a800702a20f545338151000e0b541ea83cd056212740618695013a35bc50480bb1aaa13b433b867f0ad2218c43285970ffe))))) (q (q (q (ReplayFast.packedGroup 6 0x92c4638b9b133a0bdc4d2867f0cee2e8461d80c3055e0a243c8878b0f1e1d643dd883f10ca1ac498386f90b1a161426286db0ff2043401183ef06fd2e8605a922f132a4f1c22749a585ee02d4917899513492e4e202864507fd2da63528705074e35bc00380b5245e08d46aa89950ce6231c5cd899d05ee26964d293070dba321c4f6c0fb29ba113a4d2c4ed091e218c43285970ffe111c94a836318764f5468248c7816a4d2a1d3c6a5074e1c121e6c19304990e9e00380b5245e08d41d380fb29ba0f34139812b089f399492843cd8d4a4be405a899d0646521c26780fb29ba48bc07d8e650096003c0d8812b05d50e9e00380b507990b5627f80f70dae0f5a11ac007016e50bc27b8e03094a252c11a92d3000d08d6a4591f724ca4cdca608125089d001e11a92ff000e27b411a82d514ea1a4c52f848f0872269430c86a5147a161c20b836306de231c2dd916f074e10ac52a48c7800e27b411a82d5134a297c1b78a3d0c3209041a582f7118e10ac2f185ef28d9231e51e841714ea231c52a92312666281a16ac9a516d24bfc120836f0c3217bc35285bb09ea0b545d08b710b120ae42f1912285ab2e4c15c82d496d32da44d242d5893a2e4c67e8d630b1200f420b8693173a1ac416a8c7f013a4fd25d0c58706c62ebc88a4b69a5fe18641a582f7174233f46888bb718ca48c41918c170bde2f4c1588b68976f1a4c21c80bf093a13fc07b86dd260e218c43288690a361ef43ac83c907960ddc0868cf500ca10ac1ff4ba1a5fe0dbc5d083630c3217bc2f19117175f036406e91ea9743105c2c3834b05ee358c5d78c7f06462e825d7c4170b0e0d2c17b849d173a0ac461995191743375c5f249a5934a2e841238a6c974326945d786a5048e4bfc6ad8ba10b76342c15c858d06c60dbc88a4baf848226964d284f524aa29b24d4c51b10c5131e3de84c6934b02fc24e84f509fe495497f89a51ab626a4685843909da0d8c6ba8693175e323407b80a18dba0c5c983886310ca165c0504bafa46231042f7836f056242d488b81c722092e7634986dd062e4a2a31bc5e30c6d2e56213884a971f03e41324b8da89e09c25b4c5e3044642ea5a8c51f0a421b8a591c673140313dc05d921c93db22cc11a49eb82a6055401a857c87e7042c1f94825817620921dcc3b906e1267e07f84e2918f29d450d8a3d0f7e2952412c49f104a4b444f54891893a02fc06f4845870a1e5a3f2c1c320491f1e026938c87cb01340a3819887bf0f7c25b83e48f6f3ac4463474788e211cc15046e5834206642bb91a4846b001c19980670c321a944cf8c2f14ce1c145cd85e3057244aa003c891046a211400387b685a3323c15c82b11671001e16880070d4a4bfc30c86e50b7613d42f785010cfa19cc2ef8fb70e8e022c03e85131e6a0d245b48a3505722c8a3a3c67d0c3217bc2ef834b05ee0c8c3e386a70e8e323c15887e48dcb186427a85ef25fe140433e85df0482544c1a582f706461f1c3538c350fca0ac44f686e514691f9660986e5175d1f1e72f910b217603bc0dc907a8dcb105c6eb42d198861b9400392ff0d4a18642dd867d0bbe0b4411d87c70d4e1d1c8c987e5069245a23e3d1232216161c3e347e5862e0c7ca8346e5800e310c12082d186960bdc97f867d09e21b941688a612aa655ba168c6a725fe19f433985df05620b446408c5f17ea105ca8c8dd72a0d0b4607b86d709e20bcc9f3914b10a203743ce8f2705a2545c12582708dcb19f42ef84f122161b943e38417223e10ac1798c8118ea1a4c9b647c785e6317a3dbc845046a19f43398891000e177c30c86a50f6e2e3c5c685ef1f6e0edc8958c2d04760d245f0831922211ede11a88450cfa224400385df0c3231e45c78b8d0bde39321dbc70506a90e661db92be846b22444228b9d073208d400385df013a13c462191290f8e1edc52b82f702160d2c03e8f928f6f13d404e8fb70f6d1f1e2ef84f109fe1f923a3cb95057229821ccc23509ea001c2ef8619013a13c435291b914024aac97c826b04da1d1c3e382f70642295c3db91230b0e162499883988f8f2eec1a547478bbe027427887c705ee295c3a391230b0e162497f8b728f8f177c04e84f109fe1f1c3f2c7470fca295c18b8a1305722d223e3d10b222243ec89182c70b122d443499502846b13d400385df013a13c427f87c7188644a45db8fb70f6e1f9452b823527851ede27887b6976f177c278874714ae0c5c5db823585ee08d41a54747a5fe48d43a347b7986a123c9308dfd0fd2165c26087cf10820f8c1f08363080e4c7c3db4d5d891e49823e3c0070c3202743528a0104d609b43e382410d4a4be430c8a010bbe13c41a5923105ee0c8c52b80fb0bbe35740d882eb0d9e37f461aca61056230d23e3c24118f60bdc27885df14ae4bfc2ef92351aba1d1e3a385df09e2130436b8c8118ce105c97a47478bbe13c46fe86e919fe298442d885701ba1f1c3ff87469abb442c85d81c31fe931ee120834a976f13fc3f28a57063e2eda5cecb9d1122001c2ef86190d4a31ec382919c98f72244621c007185f18642f74b8d94b20ae45c64b9d971e211444880070bbe186427886a514024aac30c86a50e0a0d3c8c982f70b12295c5ce4b8f9122001c4cfc619133d0e6688b8ff5275e0e624cfc6a511331c141208354908b02ec44847b79832) (ReplayFast.packedGroup 6 0x39202ec06312161fa45dd8bd3016a2edc02e47e9800e018c493892b0fd22eba5dbc00700c6242c5db8bbb17a602d42198dae97a73414683946b19ed2eee03180b7a5a602dc9ac4bb7924e24ac5d7cc9d174301642578b69816a548a485c6a5000e1c24031838d0fd24b4c05a890b1aaa4d2c1b1836f17360ad488d490b92160c2c97186d110c647bc50ac4f105ea4fca485c38d1aae0d8c1b782f522811fa61c68ccf19a213c434980b525a64d2c6608b5b0cfa0d8c2c686f1891e4daa372c22f29d110be20b927c80c7001c21780628db71834200442f9272028435292ff147a10bc33986db14da4fec52f83630bde1c1c1b785e322f51b6e217893901424bfc51e87a909ea13fc3529233086a29d4390850f0616297c237843909da0d8c3788a1b01ee1b9436d86a707920f2c52a88f507fa0dbc196864122b91bc697f8a3d0d4a1c8452f836309da13d421a850f08d629d424c80fb0206027422487e30fd247fc3e7930709821b3c1ee8a15081223d452a46e589da10e453a830b09ea13fc07b91970db621ac1e587ab14aa23d44f982ef04420d1a217c93901424bfc51e84990f521bc45368587082e10bc15a89e10dca297c2768363105f111c3f48597238e210493946e594da4bfc51e84170b0e1264352849f0be64fec70a80bb051a0d842de83b926b61b94417821d0c6d10be97f8a3d082e161c24c84f5259e297c24f890b017610bc52a46f19272028497f8a3d09321ea427a86a5086a29d4390850f0d260c2c52f846b08e211cc2768363088e1f8c2cb91ff1082465c98386a90d5a286c367858d05561bc450a4a6985d2265e2ea83d092734bfc49c499386164b8a49cc7a9014220942f384f112720c2c36892e310c647bc17a86ee927348d4278936314c20bd433e86eba8021baa3e8c85b0fa20f823d4c0a125fe287c24c8a2d09e21a945178721144a0d8c33e844723c6215caa247798ef21ea2494ce7f1c92071c7524921894e0e0421183be903b0d7440e40a1821e028244ac7cb23de4c72303c36107bd028697f80a10c3213d435285e30e0e17bc289808907e73d4406e912a81430fcc05044b9828254021f9c0fb09ea512c081809d01620fcc15c82b1112a127430389210cfa12e244ac92319862d6444a8c04924324ec66a8b61181a225621a8255112a143a25cc4f10bce12e43748b6310a2248c4908cc916b230148ff800f25c6051c12a82f705350fce07d84f502060274a2583f30c0f328c6528bb919350fcea2584f501f6040c04e80b1132602fc24e84ff07e6337466a8cc70d2610d421c84ed279a143c3f1846b0fde28541bc88f512710fce27f80bf289613d407d8103013a265c05889932a6a1274494867d07e610d449184d7001e285411f88f500e2023c1e8802b0c0e175410c4a1581f613d428089a581de069a4cbc49d134a265c25cc4c10972179c3688cc906c6357497883e2932712743678a151946326c33e8992942b137436780bf093a13fc4d283f3127624dc66e8cc7001e1a4c21c84ed279a1fac3f1923f12710fce05f849d09e2179c33e89231242332400786930fd624e41e5837908120f843e487d307e64f624d2c49d1326265e66e8cc70d2611324c9c4f10bce4b0c5b18693199124e665e8cb5177232fa49ac4230702129c9d440a1821e028247ac07520e5110e3068660885f0de48e440a1885e316449c893525fe328c4598cc719ba0d8c276843901ee02fc24e84ff0d260282217c42f0886036433f85e71bfa332447a8c508fd710aca064443885e127497f84430fd524a666b8cc3247a327a3f5cc5118b648f462544438cee0bcc428885b23fe1fac494867d08863322494c4f11d1a33249248ca4885f38549fd868d093e13d4352842f06e124961b086731c61242e21585f28ea306dc8024721a87a17cc36ac4350e0d19fe36886d718b5018e0318a67000e018c513867f28962964a358a688da719cc485467f80c628540038a2714d2465c43191ef0cee299a33dc3cb0a3519de27893e6845308a45f38231165508a61128229172d018e08780628ceb09e42ac8e8a8bfb19f437643c786160c1c5f643658cfe003a031c00700c60ac460382b916b6333c33b825519a20d9417b831f053605045e24365932613c443a41a785d654bc174409f810e3cca031c007199e17f460383c7000e069c629869509e224a449280bf093a13fca258cc1087219f49d78ea1013e468c1b2883f0f161fbc2f392c30da61b5403143c7800e17f4603831d19a10a3634691da834f1a5427880071252249405f849d01ee1b5c18782f30bce4f9ca05885110ae19cc33e867b0cea1d443c5879d0ffe3304086828d05a61c8405d856b034e47741e38c9d0ee216348e645fd800e333c278849d0cee095466886930da217f44c9c6730cfa330405d87f9933609da33bc007199e314c3bb88630dae19dc9838cd08cef001c33b47918dae13c4aa047778dae13c43bb4759884e46b236dc6dd25d2465a33fc839028e01340398389007119de33b8c530616322233bc2fd062e33422c2c10f1429008e968889508a5001e003802307df13d4255850f011248ba1d3c5df1c650dfe291852b0b650a26295835d0a620d7c6f74235a45e3994a904023800e008c92b922e8047001c05a8235074e355424784391326265c27f86a51ade1c143498b6904e6)) (q (ReplayFast.packedGroup 6 0x13fc1ea8a2f013a1b441bd93dc81e3008c1d38a4500460e9c27580f10da6283c4fe8a43149a1b5c33e82f305a6491a369ca4d141e27f450086d1248e19cc17982d3a742218a078c4eb0e42008c1d38a212a3203c450789e9148603dc36b8313034a0bcc33e82d281e302ec27b810301e2283c4f48a010dae0c4c0d2867305e60b4e16987a10dd90e9e01180650e4213c402e84950da6019c20c85df0a12517440287cb23de0e9cab746d380ba12542788a0b01ee1ca451286d313f220345fa830f13a64f9c3c8805b10b6279440582370a122e542058a228e53125427884390cfa0b544028bb50bce4f9c61e8a1110b51b4e505887b10f21254278843b01764f1c5fa93e723ba128442d88570ce6202c3ff85090832102c0a88a231072003c951804f0d224ce49d5402380ca1a9415880230da6249c3038111183d0b4603386070c3210642ef83b728ba090416843d584aa512c07d93f504e6133c93192f905d60c9c0d8402380ca0ae415886a50da6249c01181110e520ae4a8c87f9013a347c1ea8c2d0fc647fc9718d2e8ff34f1c0d6896312ca2de46368bd7001e0694179804d01ba3bc2011c0bb09ee040c07c921d0222258c4b28c1f16f24a9c1208147076e0f949dd826900450f5617b834b28de09045938313168d0e9e1d38a0080cb1c84352806507aa512c35787f91442290c303867d13fa1a5468347f987aa512c35780650e421a94278805d0ff2019c30384190bbe517444c47f989e2512c3578a250cfa28bc34986d118810f5603287f9148a0f5403287f9182602ec8ed8673141e214c52247f980ca0f5439084f100ba12543fc80670832177c284945d100a1f2c8f7956f01760e9c8ed47f980ba12543fc8a0b00ba02ec8ed867305e64aa451740658e421a94032944b0da6264c0888d1f0cfa181c6448c1e8c0f0c841bec99d0e0a0d3a032c3d50da62fcc08880650e510a3640e837c80cb2fcc39080bb09ee3a248ed828d08a619cc655810306e203c460f8c6d12c61a5418791b705e6382c02789f700ca10cc123808e87ab122430383d5191a33dc4fe8a430d2a19f4683c6ad107e47fc9238a4c99ef1c8430383d5191a1224278805d113233dc0338d058832177ca2e4cf78cfa13c44fc86951d422f841ec92c30da228ba44cc05d0e421a9451289ff00ce1a5430c84190a12201c3ff86b10b1222644ec4c8f85e6208a646c3d50c0e1b4c0888c1f1a3e19f4644d1a3107e47fc9238d2e8e53307c6368d1f0dae13bc33e82f32526468a1eac60709121c8439483d523fa28bc5138a21144a1a4c36884eb0cfa31067508be107b24b0a1eac7290c0e0f545228c139486283c33e885385e64aa452643d58e52181c244872109e201743fc80670832177c284945d07aa20123fcca0b144a19f416a88410d5a1a4c51747298e421ca48fe86d313251ca639086d310a6264a369c11100b9181e244944b017613dc25087290c0e1fe408180f1148a283c4fe86d705e61a54061830f10461b4c3c647f98912128405d87290c0e13dca2580bf020603c40888c6d183e1b5c1798695061e1e341258d2f261a19cc3fc49f78bde34a42f0910a8c0f13dc05d944b0e4213c402e811113ee1a545fa80670832177c6ed85090ce6201422c87cb0c0d2fd62788a1f1c8e282a394c4a128961224390872917ea29145268a01141e13ac33982f31d192fd6a258bf3924e214ea8c81ad022231b44298bd6924f1c844c94729a89613c402e8111124e512c50f8a3f141a1ca418b921a932704446554927882a142440291ef0e5219dc5054729a3de1f2c0338a0108320e9e33983a68e431c8426a811309fe13d400392ff124e02d4255925d2696143c5bf896d19d22ebc612842b056a163424c8d250d2a030c3948d1a924f044c00384d5021e292a3d3c027001d1c8626a8113000e34b2355c48f274d135608984d50d561a9419987a70e42043c49346aba4ba1aaa493c00718820bd46098a4289ab1e9c4c988630b2e043c0898927013a02d405d8a5909de1352493c113000e1e9c4c9886b0f560c2c644934b16f20bd415a89268dab19f436a49398932506a3d3c939191e323408986ab895613d42878007016a310c97f934b086a4b4c5fa8bf305560c0c17a86ab16f62ddc1178cf68d5708ac15583470d561e9c33e87ff19fb330c6704bf3966a30845f98c1d056a08bc17e82f119ef19f43554cc389324d32647c939191a044c05a934b000e2de460f8963056a0c0c17a822b068e1e9c3ff8baf1a3e123c33e9294991b24e492e8113000e34ba620c6730cfa4fec62049399912043c199893914993226087811318ff001c5224c79817e030c503412183d2048207ec0fd29b931d6a9481b08b03160414f4bab860e2eaa5f9c00717e5310e27a94869883001c5214c3589ea4fd2492c3db124a1ba2619c40926a930b62778d5c982713bca3a43ad89de0de424c80e901da027401d8d5d23ce0eb2394c37908724d92355c7290d552fd65fa8ce50b1a2dea5fac5890b0e2d925f2c4eb17c312549dc47db8c6a1f6c1fb4bd3845e1fb2417c4330ccd1b5620b882e80c70c74a7d400780ba018c00384f50956143c9bf86a50da92eee1b18bba905f13b41b18587105d2eee24784ed088d2ede05a9258905f12644174baf92960d6c99b492784560d1a485c381084e53223f4d3c724a2) (q (ReplayFast.packedGroup 6 0x166e2cd83c086f7399405a837a8c6f162431b4927a68251a216ac41105a9226611b925e912b161c7894893a4a6112a3eec7dd02192246274889290f31064a9c4875813a1122429c31f178920fe20b88610bee0f2c1bc87d7264612fc3de42d584460b52411c41b0832325a3fcc111143d1fa60a88cac8fb703eca9a47a9813a224231bc22d0c6d018e03194c5181d1e8e1b18a588f1b12aca51478b828e00e2394c30317551bd623783fe8de31e8c3b846db800e2de2369c69325151ace0038a4c81fb02b407e46af800e28c21eac5af0e190eb60b494c6874f487c8ee42af80b64b1a082c12b02520b8a024c10f146d008e3908105004624ec49b8a2d0d5e12ac0248b6100ae4d2c07680ad240501260828721004628b435784ab074e33541ea8ca30b0e0eb4606869501860124663848f08721a9427f82af26ca0de465e842b25b11abe3908023074e33541ea8ca3075a30340248cc7020a28b466784e7245a201c3ff8cc30d5d0e9e3908023075a30340248cc7091e10e40828a2d07aa328c1d386af918e2d821d3c695018613fc66182af0b1a20fc9b2878b06ee0de41d38cbd17961a3603a860d10210f560828721004628b42578059126e24ec5b443ad80461c840828a2d075a12ac49b893b0d66489c7a243ad820a1c840118a2d0092331c66793d51946139c24780b5269603945b08cb10076163420a836326421422024c1050e42008c5168937175d008e082872109fe008c02483d5144232a425584390cfa123c97f8c9707d632b42c383ad1802030c34a86a9107e1fbc1bc8ca7089f10ac96443ad995a161c25580c9259212ac203842b075a329a1f5c4ab086a4b221ebc37908120ea2024c023020a1c841ea8a210be610c464b842b194e0de424c8435195a161c20384f3093e012493280b916aa300415791c887ab008c1dcc505000d0e9e061831924d50b561bc80690bf61f6a082c721020a044466780d10f5232c2082c72102220e9c227867d09de041416a8023093a001c97f8c970b0e178465986d10d2643fa1d3c0230be610ac218840709e6127c3908111020a0b5424e8007192e329c2c38379074e044401185f30e42041416a80d901ba4fec70a80bb0bc21a341dc85ef1d8d0e9e05d91c885ab001c65642d3893a0ac434a9364820b044401184350be61c84227867d020a0b54368930d07a904163908111004610d42f9844f0cfa127405f84ff05a60b5436886930d5e4b8c3798105063e0f5c35682b901b20e9c5dc8bbe87af17d42778439107e21043f787f307ae0ddc1e483eb07fa329a357c4ef093a1aba169c7210222008c21a85f3089e13bc24e80d105a61b5c16a8693062e1bd4357c86310ca165c3ff932e889f001c65443d5800e30021d3c00709722d5216ac0a119650b4e3d48c4c84970c4c5e6405d82222882011c2d505a60174011896512c602d49a5922f074e2de4025844f010e31b417991b7019653641a580f70dae307c12582f70d2a030c157878c85ab1c84169805d19550b4e01180b505a60b5401180fb27ea133ca9a83a793da48ba16ac023272a0b4c01183a707aa4e1427584950d5e1424401880723fe1ffc24a934b1cca267417b837b25c60b545c09295184d1abe203934b245e39944ce807b05ee0b54357840f06f608d41988103099a1b6c60d8b751a3a31a434a82af0da2323a1bdd3c706f51abe917804b1cca25045b28ceb18ba46dc22786930da20bcc0658823055e304216ad22f009639942758495134e179c52b895918ce2dcc8db844f05aa032c42092951831181e43287ff0d510f56969934b245e3994025808706960bdc275849507aa1424401880523fe47bc9718c8127ce349a1eac4eb07aa10544af8c6b16ee51c469391b705e6032c95482af18390f56670887519fd0e9e27586a50ce619f491792ad048e48ec24a934b245e0d2c13c82731cca012c04482f7024a1c448f4800f0aba095c33093bd066217d430683a70a12200c3e991ff0df233fc6938c331a7d0e9e1d38ce1081633b21d3c415081e344a1bdc0c901ca4a94a9642d380460b4ca2580fb09d6125439086a509fe02d49a593f501fa1334267953506f60e9c1ea8c01123632a45aa869501860abc94a9251266a10e45f08ea1107e039c3f784af071e325a1eac4eb092a1a941ea89a72a7e101c20586071b5e374a303cc99122e003c9288073071251fca6843d592462d646029251266a1a5415780e717c212bc20a8c9a874f02d41ea437b816a03ec9fa84cf2a6a03f49a584eb092a19cc33e8bb71952248c5ac8c0524a24cd407384af193610549db8cc285a7008c39080b709d6125405a934b05a619f41bd8919123631345aa86d705e61bb442b87ff252a1fa4600437b8cfa02d42758495134e1ca49ac8c4a85a702d49a584eb092a31446548b5927ce216c42b880b0ffe142420c841502a2326c40a84af0b063d149438c0480cf13ac24a80670bbe1064284889510090b469719209185903c61bc92cc80cb0bcc37740238e421a9427f8065004603c4a2586af05a229145108a4309d6181c21c867d13fa1a5415789d704820edc1a5856905ee293451886d110ba217c1c783950de10b46078944b00ca1c84352805d05a2017427880f128961abc01180650e42289433e89a7143e0b4c40689d30ad234140a842d38e42512c512867d0d4a) (ReplayFast.packedGroup 6 0x3e9e27d8e0788120de421c84ed06c64b9439c4be590822f941ec8e069d874b647d380dd1d854b6606c80d71e294b5e2fb9202a5a309142d68666a59f219c3ec8c32a59b0de420885f7285a4c42683c4ed1a0d4b1e0b090b8a5871a749a84457886a17ca05cc0b908ad4ab625590fea557460421a8c20a54b10342ef86d1191e17dc9018850a54719ac341529f81b238a269fc697063634fa0fac1f503594a6e34e84868baf133c2eb5295818e03b2945c32506a5204e060881285db06ac17640cf8016003406794eaa50f40fc0bb902ea4fb056c0cf527b816a2e52939d0311eda07848314d7b847a35ea935c42526b9341e1b18d06a4c313d4289525f803a0e8c02194050b291d063a0876e825f1714097525983fa52f2745c56b0b2252348e64b4d82e22d3262ec5e718b92d362b583a3002a152474587ad0bc6523a40bc017102d02460488b4ca4af007c2b58171027d49560b2856b00425242929c27b04c91b0e24086c2a49b164ca028044a47f02ec4cd523d8a5e17c291dcd3b09aa2bda91bc4ad0d3a4e0a61fcc3f0f6948ae30092ee896f125434984c1096e217a714c67d0d264f026f3ce2b1c5209fc6f34e499c5e1b9c7245229809e003a8dad4690c02200c3e991ff262a3a7a7c7c0bf0f7930fe3f187d318651bbe94f86ee986f0b7c9874c098b623e3a557c701256d173e254870687a3173c1e84a0381fa003a47cc8f918122abc089810f186e0fbc5014c218e0e4dfa47cc8f914062abc6108111186d30868f68c3f0a0a2abc0038c2091f713a420591b491f32abc610922911f223ec9035229a45230dc8f68007187d48a661f8505022605446105091862a180436e86fa9f1f12b41e24f898256049c14d4f83827a52342c74eb99d723e2a75ecf8f1f120e8c75e4eb99d720e8c7c14ef7a1220e8c77b52278746402a912d157211a078c828521389de19f492640ad818a02b4909522186c60f7a90ec9ab117613544d1460584fe1812394c4f12a750c06394830115460bec548430185f20c04549472985fa1ca25d6d2d306dd0c3e5d98a95061e2eb290dc6fd26fd272690d89c92286186c8a2521ba28e453431391509f9f3f3c9f4927b20c53f3e7ef900103763f3a40dd1590d4e453a302c2c10c0a2e1a1b5c0110a820e8c222836b1036164a901c7d323fe488c23186f2a3d7032414f51e78d0a0d2a8eec32104aa0b8c8d381f10695476e0c794de8f3f0c541e7879f2739472624984150cee471e8d09438879f1b5c17983cea36b18041e5946128ed469601b8156a30312ac964516f816a484a029c0c700a646d28b4d155200a06fc846511b88f211ac0754f358d12154436243f7881650e41fb8802974f06c419181b2974b08142bb8716973f0f641ce8368973318741f4841c9723149c2db41eb83d604725c3c66b04a12df62a2811c969b09fc79a4a8b82c20472469cba713be234c5af810f1515235618e93328eaf219c3ab48d395162e9488d8b9909ea49545cf92ff16de23544698b7d082e177c8b484df236e1fac5c383cb169a20945c851698206027405d8b9106c61ed497883dea2372e9c4ef90cd82222a2a5d3d11b17322a2c0898b5f174e0dec59e4ba7a2362e645458ba5219a2e9a893c48308de4892866d0cd1722122c21c84eb0da21a5c18e885d10be0ddc20390cd16fa10545b78059095e5322646d1ff0fa617dc1fa810b19192d361b184ef08724e8c1ed809d0f924fd42b68b4ca23713d454584ab0a1e101c5d28f3b085610d45be8b6f170e2e7c27883cb0bbe43345c8843906c60f6c3e4856d290e2d3287fc4350e06145287dc60d0cc50f763e583dca19b234c46a9336a16f103491b40a38122028a839c16302ea40da7f9cf2b07464502742c3cb1d093e4ea4980009e87109c9824f358a8e1c8ca5b851904a13cce2a183a3000251e41b44f13892a161c9168f430d510f761b183dc9d8f03dc061830f02193a2e2a187ad06d21ec43b54e7d89ee511272ec5d303653936885827f21f90fd63e991ff07e91ab624e82b70d59391e25886c69c6b00840ea813c9c6700ac0c4805e9c173f747f9816b1f7d0fde27d84e926ad0fd61fb83f508c64c52701c2d70c2937be21a93009bb717540d84bf397e609ca05ed323097a02f26ebc0c90d3a44ba6e9cc5b0bee31526d7c02f272535be27580649ac7196ca704d5d81f653025bcc48b27b51a7e2458b7884c71a7c13147b5891a4f3a24cc29104060b5c3da81ae817b126405e4d5789da4c9a0efc32703bd113624d844c919f015c4674d3f88124bda42ec4fd10b9341e204929a884300542104d0589e239f267fc46f262d33de17382eb04120cba64dc58b1e2505160a2819e991f1b4437747578dee1be4262846708c61d5a646c6f908c64602644c5ad2711320636886f690270ab44094c69964a01a45ab47c7846e1f1a633c69d04e21b14363855708e612b415091cf2451312e2d583c0988338d42714c3d8dfe0d32616cdb907bd306e0e190189833536c3304c1388e60a92608c31317e1303e18f92e297eb10f49cd4bf3a72e09ba5dcd153211606ec8664bab89d63cfa5cac12b2a3d2de6273844680cb1b5c2f0806496eb050c0cf4b69a21e44ac0e0907c964f120401c481b8f62206a508c839054527de05893c693db19f435449938a7646ec9154959870e20424a0c3810d19)))) (q (q (ReplayFast.packedGroup 6 0x1b9248fce1113191d6e22d849505f2176c2338881272a1d6c48f89e30826259a48fc495287225e22edc45b08ce0be444085db1baa12544bd45db88ce0be42ed92ff1b02221a3f8c4a12865176e6ea846684eb19f413a445b821a0be42ed89911102119c3f8845b130a247c6ea89a2923f2644209891e8bb74bfc233c2f9021a176c233497b8eb6278c4bcc11510fd1d6e40191ff232e1d6a4bac10f110d247e5da880323fe25f44d84873822a222a3a9c43723050b4e06082d28bb714142ed810d0ea622ec4d1800712cd1d4e17c810d11021d4c4a989b112fa219c3ec886112d51d4e44080231156232420887bf115d176e17c810d0bb610d43a991810be621cc447810f117d21ce01188b5118a50fc464475392d6008c45745db85f20434233c88108ce254c4a4849512b6465c434880b13c6250a233c4670bb6220417c810d0ea611923f8c115111d1d6e08a889a8ea70454089886d282e0d6c4a580231169176e440846705f204342ed4739a11a433c0dd91548bb7103c1ad896b0bb6200c5da811512c2252c43f45dba3fe465c91d456d822622ba24bc0bb0bb5119e0868991004622da232c113117d0be608682f91265116e2508e88862319f449142f98046229a13ac6ed23de4a320d7c48b134d0436086856d05f2226c4d081111191043613a810d114e15b413a810d10f60be4088892a821b2204006800b021a116c23281af0622227411d8353292a1bfc27588bb1d0a22ba188c00d001622741929498835f116c0d78465092e220418886970dba22bc20584e910bd119622d82f9116d116e0d782f91102116c232811108cd146e278899888cf25944bc83cb0d2e02fc18b80f70dba13ec21c84910a361d4c431873927c23b1a232c2f9022223da22dc1af021a0be4088951911c106be086856d0a6214ac437823b035e183c37f886d08b64a2c43941af8ada21bc0d7887310da116e2b682f9110e1b7444080f7112e13ac923886310d2202c43f84fb0796116c4f141af847615b44408325035e17dc61e888a835f15b443683170ada0be444383250dba1bdc8b688630dfe47bc44b8d6f111504364408601021a14ac29881cf0c2e0b140d7856d1102002c436807900d206947b5410d91020be423283150dba043408888fb115d043618a86dd116e03dc034810d0eb621aca3b44658c02119423380bf212222dc43387d9267e22ba22dc45b0fe115b617c8275110239942b648f39156103c42f456d9276246c495835b1296248c24584390dae0fdc07b88a685f309d417c91ed114d0be613a888105f247b41e580f709f624ec2b687d51bde24bc97f891710c224fa2b6c6d706b6146c17ece1512450be613a92f5123509d64ba856d112e0be42b682750a02365c47e42f98ada09d417c80f705fa25d4440827b112e25bc1e584fb06b64dfc4a586fd130e25ec4d989a9123d15b613a8975110215b443f82f109e237bc44592a5113515b613a88810ada23ca4c0cdef11f123ce17885011b2e0d6c9bf894b0dfa23cc47c88ff09de4a94477456d84ea14046cb82f906660b14440856d06562f949bf86fd05e20bf429885230bc217ac898456d8dae03dc27d83cb09e2260421c851b0ada218c42891fb1a0a4dfc37e89ac93030bc41ad937f0dfa252c278898b254a260213ac2f904ea25d4440888717ea26841e584b101ee13ec1ad86dd129625fc28d8863133247ec6f44bf584ea25925f2cdef12cd25ee36e86d713650be613a88b712ea21b490d800d001614046cb949905f20b14a4a82f111760ccc44085310a562324307832b0bee44ca13ac88112f609d408988c492fb0bfc478427589d612c4162835b0a6a003408988c905fe252c45a897d04ea496c132497d90a2216c8ff880b11e251a45da88bb1156101c6d442758a46485c33980b5118e1c4413a497b92ea044c436497988aa25fa4bac88112ba0bc44ba810f022a22dc6f788bb115e25de27892a492eb043c4644973886636a24aec10f1189251611c8c88923f46c447c88f18dba17dc37b48cd822a3602458c50109ea03ec5fa488191e22204466891f021e22c2478c97d11622f944ba835b12f223c48c0894b080e25cc97f8435128a25744bb836312f6491c2ef8d5710c538c607d832a92f323344588be512ea14046cb802312f12f96466891f022622c2466c97b1c6225d497b897909d60d6c29a8523119a49744b9868f0cfa44644be86d10d2625745f286aaa4bb38c44ba835b12964a7c44048cda4ba512c718897525ee25e4275849512e619f44ae89a7128a4c3c97b897906b639949f8888105722332987ce3112ea4bdc4bc895d12e619f429a85230d1e14c44bb83b70bd210642ef808b230d38c692e92f712f20d6c29a852309ea4fd44be809d25ce38c44b982d123320bdc4bb93058e060d3a92ec8b125ee003429a925d04ca4c3c4409305022225d2987c35b0a6a252c05a8bf2a60b4bdc4bc8505000e257292ece65110249744ba929f822222c205cc4a50171497692e835b110238544b988b112f64a7c1a7870301a94a7e97b8979093a0bdc4be929f05a14bde8f68975116204447328880a5eb37bc06a52ef8b965202974ccbf0bf62f32972c1fb0e2d4b6624885df09e20f2c206837907530d8c9d183db0f9a1f0c06b83a890670de41b188328fe713ec1e587f326bd27b6246858713d9) (ReplayFast.packedGroup 6 0x220420886a506fe1d4a231c463013a043448781070d4a22041ad85350a461444486841312264b9c31c87f11211118e0868463121a041c11e86a506b614d429181111bba21dc4a58e5912121a3c8ce917b088a3ee2231c0d50479114e33e93a488a3114419e834521a9114685d833f22210fde3eb886525990bf6228826d08a50be63ad8946847b2324083800d0016118ca4c869507ee0bf417c88b7092a220446284eb0da208f444e831b1baa23ca11ec10d114a041c17c82fd001a002c23194990dca0c8c11e834a8dcb229c4628305055622dc24a8e29289643aa231c3f7021a22940838bb70d4a14d429192650d1d0fde08382f9021a2294440800d001622dc43688c507ee52644b38463123e4fd2231c4eb092a142440191ff04aa498c4db88c887ef13ac24a89670a12201c3ff835b251e468c45a8673092d0bf644082f9116e22ec2098107092a232446284eb27c64c6217cc8c51c3a041c17c88a7021a229445a867d09de14d435285230d1e22c436788c90d260bf4355884123de0bd437642fd801a002c15582b729322edc43642f9821a22940838e1d09ea22d49fa88c5013a2324168919905ee4c1445d410785f2041c8f6810d05fa229417c8107095222044538def117623242fb88b10d9e23149648407115e480c4288a1485fb0fdc17e893f020e47b417c42fd820e13d41fb810705f2220423186e50dfa24ec497850105fa365c79d88ed122e235448d42fd86b60bf443d92ff122e4b6448d46e585f24adc083446385f22abc08343f78dca0be408383f70a02365c23147ef821e21da372c6e505f2041c28083f71b2e043c6f7888a8dcb041c17c83f70a02365c3f7810705f212a4440830b2592101c2fb86d10dee219c4188bd287ef0be40838881001a002c1fb8def28fa23fc18585f711fa1b4437b886323de285447743f7820e0be4086888107ee245418184a909ea143c8e28431121e2414999890687ef0fdc3f7810713660be444088b126fe460436786fd080e47d44d588670bee20c4372896e8fdf043c44b43f7820e0fdc6218463821e226a1fbc107188647ec433883105f2041c254888109ea043c8e2850f1116101c121c5f717a5041e08389a1020e1fbc495846328de118c298852b0486183c1fb8107116e220400588e100f201a44474463820e090c4c687ef125622dc086890d11020bdc191832111c223dc0348697216e2592121c3f7020e1fbc495810d121a22dc17c88810a6214ac00586ff08c60c8c19088e100f2185c47b815b00d23d8c09b824311a1118e17c81070fde118c495488f863e3e021fbc1070fde24ac086890d05f222042fb8601131a0fdc47047ef820e22dc17c87ef1706365c4ba47ef916e23dc087888712ca14c429188c7133223442f882a705ea179c8854463848e30f21fac86f11c6375446d4353881613a423084630a124d049114107820e0d4c1fa811102261fba1fac10706a60fd4089892f0222399444543f59102102c1a9835b07ea0444089887b127e252c646892310062ed2442c11111090fd61a983f5022225f21fac88108b6044449343539176220445788c908b62312083c2f9021a22044b98dc707ea041c45788a51192180444e897311560d4c45383f78dfe35ea1a9c4e907960d6c08a886d28d2252c40283dd1169041e440810d05f225cc6e383f506b6044408987ef079613a4447849307ee041c1a9887b12964ae44918d7900760f743e083d686a7091c37f832106a5041e0898111020e25f449f410792e60444089888f0fde1804083488f930a245a3f7c91b1cca21fa083c49306f213ec44786ff12f6200c3e98e87020e1fbc6bd88d68fdf47fc34b91f5097e1fba447c4930226044427d835b10f623b44a580c30d2e381c49143f592e622fc1ad811102260fd448b891b10f60f2c274888e87eb04444be83f5130b399443e497d9cca226a1fac97b10061f4c8ff83f51d3e042c26086f692f7124ca1c946712dd249e7328896917f25cc45788ab09d2249c619488f9866252c3ea83dd12450fde1fb88768de713a41e5946124061bcc40184610a111dde46e836311b5119e25683c288b713a41e586d128c50fde73289028753162c93f42f985f20ea44c888bf230210d406a8c2087530be445f81131cca24ca17cc88105f226444478111117d0be6447896b07964bfc4d78e1d12a64f144c285e706f2102424d83a8821b116c08688bf08b6043417c8991135e22046c680f70dae0d6c4a589850872122c1fb896a85f3043422d877708ce0be23bbc6d905f1119e06a88be88b70be44bd86d908b6268c233445b892a116c23388810222225c43f89e30eee20124bdc97d12f60434382497d92f6119c4be89a3800e25924bec97b1102119c22d8dd101ee12546ee8111112e1b5c43f85df1d520fda4bdc46701aa0be2461c98b0cfa26ca3adc67d12ad119e17c888106b6119c461894b116a123c3ad4967881622ba48fc09d017618e445a48c388ce21b424e82f911021d6e46288af09e21b6445b89e3118620122edd08320d2070c7e94467821a119c70e88810a6214d42958523117622d4462868f0cfa3844455837f0b0e183c46485f72329119e44088b71176125446486dd0bee4c44434880b13c622ba22dce6505f3043417c846708b6176c3ad88811c22247c4b2840d1342465c2fb88671062)) (q (ReplayFast.packedGroup 6 0x35fc06d80051b8a10ec8eb8e0d088a27640b681851bca396c709429f8ad638d213ec54502ca15ac2c841fb89b64d0a0fcc1d7075902162b98084831b132c235808b0a1d00167008e05000a1462042c43f087a15449c54005800a3794093843f087a021470f857b0c7235fc0098179031a0ccc46d85c50a7614f42a88559023a384c71187630d4e1e6406e82c2831b38141a080051bca021470f86391afe15ec093843f087a11d423b846b11b6171429d85510ab2156c7098e230d9238341e186a707463282042c0051bca06340fc8d8f25ca384c2b2817b010a383c31080810ebd07e60c6827d03f617d40fc8e05000a379426b84751b4210141638e130aee53946bf8179053d0b1e23a84d70bea10146d0818d04fa07ec0fc8e0502f60a7e1a08c68831b00146f2815d031a063c6bf8e130026159c5be875f0eca188439a8e0f010a368400e94a084fb38940fd81f9000a379426d84d906923824174810b1b42363c709817b048211dc23c94f1298609ec14f8b2f062e20ea0fdc47509ae17d413e81fb03f20b1c71283bb1afe05e45c58b2f0bfe17ec5d1875f0cae384a1ddc1fb058e38940fc80051bca53942bb8e1302f638145c58b2f0bf60eec5d142c7800a37940c68d7f03f611e423580ed01ba27320fdc5f509ae11d413e81fb1c4a07e470280051bca0b1c709817b0ace1c8c3b385f7109a06341a08b24909b05ec3afc54508761d7a3b3c1f91c0a0d045e04723858e384c2b3817b0a8a00146f2843b0c0217e4391818d0ebf35fc0098b7d0ece1ff42c785910d4e0e341d18e2306e63832391c17b1c0a0eec5c242c783f200146f28577031e195ca728d7f02f22ca4a6b41fb83f638241a48e2483f717d40fc8e0509b6136417b82e91c4a07ec18a82c7152e17dc54e83bb8ca22342163c4d708ea09f6202808507f907ee2fa84d708ea2a4c30085f9157a2b0c32d83fc83f308ec70280051bca07e4704833509b6136417481fb1b4211d426b81fd080a387c21f844104fa09940a0810b14fa2b3c56d817b0bee384c712865715a909f6704833508ee11e46ff829f058e09f45f842518d4e234a022c3a316dd001621d88df11ba1d9439a80451c1a0064002827f1bfe04ac1dd87a71afe007c12843bb9c0a0eec0438519838637ea1ddc8dd008a383400c8da100421d9439a8d7f04a30584a50400591ba011470680190eca1cd43af87230a8e05840028d7f003e04e41dd8da103aa37ec0458250877735fc706807f04a3010c1ce8e0e800b021c6fd800503aa2362002c13b02721464002802104a236846ff812b0f4d01163b387fd0eca1cd40b0843b11c6383c4708e13077621346bf838d0026007c06e804491c710ec1cc8e131dfa0dbc2b58e23071a1a9c2c948e1887635f470c856b0c4e16442c7838d0d4e0dcc71148dd8876237421d88df8a9e152c7068d7d1c31237654580191c1a35f446dc8d11c09236603d8da08f4f10f422087a691af23446ec81c11b8923460e481bd1c3110766df80db1b110da62358a4e85cb0da4172841c888f0f6422346f18ade52b4301c6f10c0523162bf803e8123024439648bf90de32ca458c43b23a12276246924887f7140c23a83fb09c521be91d8d388fbf0e349bd47b38d3a0cba3bbc2dd1b9518e60c68638888f224c1ce87b30fbe2e621a6c06710de10b422388e1069a22c21fac4eb0eed0d36474806706ba0d7c1fe85f5088e23841fa88e709d60d344728777892a4f8c989434d90de23a447386d1088e23841fa806706be0d7412383fd0bea36a437f88db28ce200c8ff86f705ee0d321fac44711c221bc44e861902220fd420a88dc8d5319f45dd444780ce0d741af886f08520ff42fa88e90a464c042f988e511ce237c3499313091e19f4277886310ca165c3ff84470d52160c49a877690df221443748b19162236245dc09d25d922c6089889c91370e8c7a0486f8a5614c4470806706ba0d7c30883fd0512020c44e8111245e21ba187c301061d226600a8f32846b0dec11a47f189de1fc2449c549173d223e0278f42835f13a40d7451b89d2146a40bc54d102d222e1058e0285130a2403348859be2019a41fc4fd107d22062478892846b03ec11a484189e255123dfc40d0f7d1fc62478ea08fdf13b49d1475b80b650aa3a9c04d11310a8e0a682a284c71b7c13146ed81b60112372c4f706e918e601592588c2b12ac258870e88c735f4a12937a8427084ca44437f86fe118c8d5818102fe3b9a231c37f1dc240bc0c1903e86ff0dfc231816902d63c6a231c37f1e0605c485c437f82ce05bc0b68f0a82e705cc1bf8e0b02ce05bc7f3417388c64a1c0b9817b2065118e7df8fbd03023f121bfc15f02ca4b1a11ec23d20b607747b0423d83ae07547c8410da06a43bc0f68f6e820f083430a40d595b22b4433e8ad680cf118c086944b020e08f41bf8e6501aa019c6cf867d1109019e6cf833300ce044443f437f81aa08f44d1810681ab08f436c80d4821b08f4083810d06fe118c35286390e0624340888e6510ed18e606a870488c708f4011810686ff0434231837f047a2434481937f0fdd118e086837f1206044c11e437f86fe0434231890d047a18e44828dd5022221da31cc107021a118c4868495047a0d6c08888771226252c27589072a9e2422231c6d906ff08f406a8107021a243c23189050b0e) (q (ReplayFast.packedGroup 6 0x1b4e2f385e31ab5162634e8e46893b262c4c4800e861f01943d083ce81e301a4078424384420c3a118c5570ac21b2205ecd930ea102361188aed011a02f41bd8c1c817b023405e8c6b1a4e0c5c4b0895f0d2e349497088650ffe02d4463920726b22ddc67e8d22817b2bb4046896112be03f4928922e811b023405e8d1e846332a41218aec817b0444521408d95da08c4654808d148612ac87f8d271a421274691808d148612ac27f8d250da21a4c97f918119c2101c2158587017a344a24ec23123da32a2046c231195202348f68d22811b1e7c5bb8231195212742888ce1007a1a942c686d909ea16ec2c48513011a3d322c4c49d0a2233843cf8b770b1a1a9469085bb045a43b224ec79f16ee08c46548d250e021c0c6938d231a421b4424e82b90b121b4c5ce831f063a31ac5ea91dd18391e7e1188ca91a4a090436c91ed25fe34846918ce10b0e127469386d10d260d2c17b86d305623074192832117aa31ac3c6c0f70f3d090e11881131a3d08c61188d210e4237bc69142319a4e08c460e810f148634948c091fb080e10ac4338d131062090a118cd25121e290c576811309aa347c6918def23021e3497f8d21080e10ac5bb8ce11a2608c42c585f7191a4a02487c10f15d91c8e39189d48e2f083c38b490d8bc62dfa484c9970eed0bf62de82fc817b0fdc2fb83790179241e0038a88920b0c7c034922a897b4c8c25e9324920717dc36884f10bbe0f2c90187c910a22492478c31711e10ea624d803d07511efe3df8afe91ff18244ac48fda5423b42112c225219d23ce0b2903891df3cac802817d229d23a640b824525b6023a46fc41526e1237626882ea8bb7176c46f81bd11b9237e46f8ffc91cf016425780ab175e277214fc16b05070754141829e91cb007c2b5940891c73c140de8eec91c3005492f481786be205a3cac7950465237e2ed81b91fc9237684181b721891d4696e88dd0ea2433a46ed3d303723faa46dc35d06be0ff403348d99f9e236446d81b9038e3f5a46dcfe903823f2a46ccfcf27d207247ad474f84b61d3a468c35d06be019c216889d913a0ff2361c46f0d852276264860d1bb60ffa426c4ed1139212e00c854f03d520ee41d8fed20ea06dc858483b907641840e18fcc907706f40dc8fdc9033198c2b98666902f0d7440c8066808b0a0c022467b8c1a019c5d8428b902e0a2c54d8315162513ee27d867a906f07548154819885a0ffa40bc28b1581200620b92208ff71fec06b80d91ddd1fee75f80dd1f351e9e24a85088ecf05fc7fa476587961fba3b1c51d25a91d7e07480c529391d16137949d020600246ae472393ae0d8c4ec46ef84aa052c14d467184ba19c22e7c50f0b9e144a376c05b25bd1a0e3398baa8d034c6c335d26f0c5d0c3e117822b16590c3627786d1056e1a4c33e92930d550c06180830f0cd60c3418c8ab68cd7304455246398afe274415982a7140917fe11283468b2710a4980457f8afe274c4e889de8aff15fc59882b116bd15fe15489d11679159601f857f298d14f668083631aa11466251848689af03744f244c5895a0efa261c4c3098a1bbc1f0443f8f820eba21ec419238e4cb21ddc56b0a8a3e0a1d6d1a10dd10dae24a848b1abd0b1e2ae941e849f10ac425404583ae01120cace9b1d4a1a9c72f413f82d60a7a09dc5c50ab217aa091c38d102d03ae2b3854103021a9c3a24085841e53c2023c18929c901162b7813a800b00146e281fb04da388c1338dff0cd6380470280451bf6049421d813f02ba011c0758d7d1c1a153417980850f4e545c0c48da11c26379414f86a70ed6200434040859afe00146e281fb04da388c21d80eb1afa38342a68357027e04c41338dff0cd6048c70080451bf604940ca86a71c2638940c580850c92379470f85eb0ade07e42df8682832b065409f80471c0a0bcc0fd8e01016a037453841959c0a04fc02382f3000a37140fd826d1c4610ec0758d7d1c1a15341ab82671bfe19ac0918125087e10f423b846b0d4a1b242d48681031602142df88371bca387c2b787fa81d7381402280eb1bf504fe0028dc51c0a01146fd813301d7071c70c4047808e00146e281fb04ce37fc70084d909b60bac23b847901d6062c8e78de504fe2fea075c0051b8a07ec700826d1c4611dc23580ea808f00146e281fb1c0209b47118e0508ee11ac3738e190266011c075ce130d921a9c0028dc503f6380426c84db04ce0bac6ff847708f202d450c80dd1afe06246f282a104fe2fe2023c0051b8a07ec1368e23087638143738e191afa38342a683570aba04cc71282671bfe19ac0918e01024a062c04286491bca387c2f5824f0ade16fc023409188f211ac0764045800a3714022824d010e35fc0028dc5008a09b46de801102ba061c0ca8de51c02384c00f856b012238341d186ed0e5a151c09f827f04d237fa048c01f000a37141368dbd002210ec3cd838d04d21bb40488dfe808b021c0028dc50876388c075804502ba061c0ca8de51c02384c2a086a70e3e384c2b58d7f003e00146e28e0d0746164c40c8547027e09fc1338dfe808b00146e28e231afe11d423b846b23ae1c447068e010aae384c36483c30d4e061402240eb9c02021c6bf8dbd002200146e2843b08f211ac06d80eb058e05740c381951bca384c00f856b0a821a9c1b58e0d0f360e3492642c7810e) (ReplayFast.packedGroup 6 0x8e48a0801528f6224a2ffc01f221e433c1cc807f22823dfc1aa801503aa42fc06e803f14421cd42f187810465160600f876903f1152e2a58575a00a433c0e291548a974014795854b02f2443a2a5d155200a06fc8468f2b0b0215d41c681bf211a499c8ab854b0026101c03e8f7f235a00741f480430e5a1cdc2a387e10ffa52b45cc84a320a2179c8a7818f171116062ba926722ae04a48aa84070c3a08e446d858122820dc41b792bf0a3e19740d88b6d0ea64a9a2c0c23922ae455430e83d916ca0914672457581164522251c61b295d0f1e3fe94b122ad0ad62f08ce884730e941ce914f257e4502040c2812575018e0318e811d06020427a923325fe49c4289808b0bde433c6088c89067e44d4484873884530f648a042258bde2ddc8aa413d8d5e26fa040c06317ca33f409e8081047e42fa09ec22515a604f434e82b4827b33441148caa804b15c4012813c8453301c6678c8f248d0896040823f219e08941148327123d08a6040823f044a08a407d823910d616040618697152e008c8fb8057132234ac4c78d53299a32a46a18d03052f12347d3423996262c3c4bd944b1606484c5884229a19e33e43908ce0844b08e45694081878e17fc11482250f66020491b92c326fa4d4c25183730f45020615a90bf1d023a0c887920b010215d432c84f7094603bc3658643244a0a5c2be4659821e27422bacb2b056627ba040d20b096203249448dd7241e4ae42ba8487107a257c32c8643012a0204545838a856b482c22a836f157908962ff8239044a091485f4225987a08e436d82250db608e488782b3056a299405a92448bff0f1c5778a9b15a608a42ff8b0f13122a1c88782b31c4227122ffc5ff150e091411090ce8bff2c4c34982f70bfe1e948ff92e1162133f69278be4991f218c8f785e718d530f65eb800717d108a619783c6844f08a45ad8ccb044e2f123d1d1410f46043c429ccab19820d8c64e43c7a26a30f41e3885319a130f61e38ad297db3fcc8a74bdf93ee003a5c5cce319de105c68a49d186de1e8c8a046ef8dde17e45c546ef9a8e17ec5f640638dde323c03146af8d5e28ea3d1ca450f4628da4c4d23725864df457184a306e62622435cd2f000e35b22c0cc1f000e30e211cccab000e3332031d23304722f7c031823f1c4242fc03190cf0d3a2f7c43585ad25864df49c7847304d21602435c69d16b6443c905817f02ce21aa031c9d100c62b4a55eccab157a3272435cf2b20a21eae015805e847308e401184b5131e264499b8ca9187a0dbc8a0423997be2b4c5898b0f15820bfc8cb886b0f5642fc10e8239068e0ad45434cf9999a08ac4694ce195a608ac5434ca98866239a647d24f0ddd1b6e36d88d2931326245814c3d9a56354c1b18d0280c70cac0319134924f2bcc4938b0692b3256455f4c1d9442001c5154abd9312330254bc02309691bbe377937f17c91efe574836316111bbe5f28c1d287a14446478ca926ea49c42548c3d0f7e1bbc5828b15162e0c344e347bf952e2c2a377c7bf157a1bba3dfcae9158e1efc58d46ef89e225dc377921315f130f657b8c3d15e62bd4909808c9953008c0878511287a4dd41b784a9228228ec524836314b9323e2888c89a87a0dbc644914100462ec2644c511287a4dd41b784a9228232846578363198931ae2788c8e957b25dc17f8abc98d3036c8874c3d917e30f455d82ff1599310e18b830b18b130f61858317189930765f28c1186aa2fd627a8f7497cb17bc8aa8ba19742359c2f18d2c97bf0cb4145913497ab17842f38d34952f2a5c58e46e38ba61b8a13ac6930da209d25e9ccd900462b625ddc02313792ec6a7e8acc89f71b7427d886311e12e8e6288c570cfa31625d0c5e10bce34a25cfc1691f912e2e2fb8bde8d43148491e42a38d420a8a5c1cb8314da179c5234b838bc2178c525484190824a743544b7796ee17842f18cb096ef33542f38cac965f327c1b18cac965b13342004b29965217e42fb8bc0965332e43008bc695db374c6274aaf8da21b5c64944bd8822126c34b84bc934f0c544d84903881a240a25ec5f706f212f2230c461134e214254bcb1f16322bdc36a8aea92fb0d2485843c7878e25f45894a918d4e431a2ffc2b50bfd1bce20586f29517236c8b04639866618e2223c015088d2a262478e288ce31b7c338413b8c7604ea449c01511250f7627683dc949f0d6c5d04a438a8a49524f1c81d07891bc61f481ed0de127562dc81728ddf2c7457992a515f90bb61e589d484c70c9c7c48262828f03340a382a084c7098c19395010dde05343c282552a020c9c09382ec93bb019c21688da93ab102498149d18656534c89a49b786063122262c381098926c630092cf28ed26b634e86c893530ffc033490f8bbe243a4d3d1ff25c1262e033941c93130d8c8a0498585fe0c2c562497d86120c2c54d49678612259a4bdc30506162ab24bac595280a0002421c5ab095a210a4b3c333060a4a1454849618d3a47aa4afc57d054103b6063804b01d9256655c8363157515f6243857d2349112e9e5844a928f162c994492786c62b9a492c37908124a6248fd1350676443a078c41101e1245600480c526ed244e87b9039050e440a1d4c4110751243e20c86328c63177c31847a18a8e1eb23cfc4af00b2242a380c419082a33e2176d1bb05da14ea27cc42d09f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4544dd4dfb82262b1a6f8c113162d37a67d290db088a43c26f2c223045a2c92676c48b29a91fb65da94570fd90f3e07b83ce90b704544e543d3a39219dc67683d310b50f3e18983ce90530d8c27688289baf0d8c50f4d07891a341a1f1c5e707c520a61bc88289bab035c1eb4dd3885249826e8ccdd1962316466a8cc7197a13ec56c4d1f89de347a6e5c42b22e1371e89794ab0eed20364068a709a87350c5354dc58bc2179c5784dbf91ea0cb26dec10f14912fee37b86f90da21b7434b8bfa939b28a437e8a2a89f703dc27d46b38d662732406c9cb000e292a156c0d1101a0ab46054da996be008c53e4da1977628aa6cfc0d71e19269e36e89a69b3b0c5c18a8a949a27344c66d4d958a3e5082594cb2925d12d0e53e94cf1685364665780231599310e6218cdc9b1f2b6418e8c0c9887310c56c4d8d94160c5c4de4d8181ae3e8242bc7b50fde478c2608857142935fe33e808c9adf043c5624d279a4e29aa6aec10f1631351e2ef8c6a860b0c141858ab29a87043c58a4d4180ea10ac67e4d27938e001c5234d25962e001c6994d2390a23cfa690c37910b91ab692086ac9a3f13c4046444b891e19f4277844a9a2b20342bf4d1395b6001c6594c1d983a26f2685d415157d17f627785fc99fb33f42014cff8da20c7c4d84cfd880211bc266850e99f336745e44cf1959e2b6c3008a9499c317cc1b74c3d89de19f42478e8c84eb123c13a4a97952e30f25a9c11516a5337e1de805e991f09142f74b99973210542058c9899132f9c54e811113e131a66788d011a5210246a04c3da2863c8c1d191369717510c5cb478799be2e2a2a8c5510f0d30467909139074a44da4d4c35d06be26a21ddc021077530262e594b897cb08fc6c94bdf82ce05ac8844b99993a102465b46cb8d96431c85881851e09197e32f8fdf1e0a05f48634b2783ae1704207854a890b12145934b898e761cb2014c029005907460e89272883b107472a4b2ba0ea442c0df8fec957b33fc6044a9ba00606fc8444a97952e44e41d28f20952f0e6c1ce8f2492f725ec8a54a439da23c9c0df8ef091df23bc8a249efa0fe3fe40df913093a305544c7c51d0e21262605d871e907b20f4825497b9ffe06fc842491f9eae06fc7b3451988761462477d083037e3ff241ecfc1037e40aa369c6d301190bf624f82fc906f4be43b18616905f097417346c5837641d2344d1e90e221a2436241d1905e3d9c0e88f5e905f074c41b47a5974e0d423d1c3a316411e0e170866f04c91dde41c82a083c7078c2a54775a09e41142228f968e57170437847259cfe39ac2228dbe8297052c5ef46cb8d963c940bf91088d97060c0c08f148d5f07148a5465f8cbe3b440c18ffe8cbf05dc0ba8f248cb3075ca4f4603840617fe3bb81ac84730e8c11c454b8ade180ca6344d7825246ec72e422984661dfc39894a0825f03747b9406380c608a4043812e845304bc86782290266545c0ae8189229e4144044807b22923dfc85f82838c5a0a0a114d0cf025e4014044914900f63dfc114838d0a9636548a7862d09ad152e02d807b1efe452480290cf22ae46b431283e9078e453c3328177170908a6097807b1efe02248a49005219e4dec8a082291b2a453c316839b09af1d446c98f37039e290c8284229878e19942f7412f9e5608a426b81331b4e15740c3914f025e4144887915701164524310807d118e091411b8f7f01ba07b44f844d784523cac802801309ae45242a5914f11de0e942a2807d1efe00742bad5150085152e6c8822889af022c11443a7a8ae50da114c229074e452479584d70266231c2ae92fd219e45248a7862d1e56199432c44d7826605742ae90cf031641443ba91570c4a07e40eb85470efa42fc11943a78266231c0ae855d219e3cac03f8f7f074e453c26b91570a9616f421985ee8a973cac8a08ff30471135e31e8786874f1574099864b03161c943c3910f06aa42fc912821909ad08e600a854316425014a584229a19e3cac7408e83200a004c0ba822922920f1c8a7862d074a15144729051024e08e41e0835b1afa156c23186e509060e0c1c2881d236e487c1d382bf013619b429d4239878e453c7959005002608a48a483a5219e05d42a2862d11ca41449bd82391efe4bbc3a843c78aa21cac3a842299e56433c8028175002601fc7bf8229229e151411c855b26f60e342198b210f0e0f1c39b4239a00a151479590cf02ea004c7f98b210e5a1cdc3a885470ffa04fca5890511e6e455a114c5510c9617b42e5875080c7018c0438063219e15d41149517229e06048874229a19e455404491490c56545c8a786670472016c8eb822916f508e62de914107b2514a112c57b040e3c62031cf2b0a96018c6d3914f044a061488742259b4e04947959155044a022c1e0835b0e3e128439392a6844b022c03e91491efe007411c40638a963cac03190cf044a05740c191e9229d089686781251e56455439c85ff229e18a429f865f071a20bc72c82250782239c38f8b83017631a47d74225a19e01fc7bf86af22ae203c105913506a20cfc11246afa962077441087fd0e6a1e0c00081150465197e8aa914f0a7e433c31487391e5616f48a08ff3002a23948288f370cbe33942f38d0a8bff433c8aa91e90316231c828801f0bfe452431582390b5e19668878355217e037451442398b7a) (ReplayFast.packedGroup 6 0xc6406782f9130e12743878336893b0c241a6846580ce0d74346430985f20c242d984648613119418484d5115d0c26295831908ca1254273806706be15b446d926b080e142440191ff06120c64006800b093a230c0d7895a86130c24971456d8a56119417c80cf0bea1c2426a856d07eb0c6406785350a461a3c033835b22fa17ac8c683f5084a2ff22f5c35b019e14d4291868f22fa14c42c9c3d90be24672295c1cf0a6214ac3088592874f0e9c487459388ca0be42c985b3801a002c01194948b27236c06782f90e1e148c29885e908ca14d434780670a56109c2d9921d00463bcc2b6c67d1169119618c80cf08c9139e27384eb130d0be618c8531019e0be429185eb0e0a019c1af853106ba51343d2873886d71a9c87842f986d60d74033868d069a27742fa881711a2091c21680cf0a62148c2f8807b0ada0be44b5808d12e222bc4a184950cfa1f8c1fa831f0d3e0e6c30342f989d6179c17c8415236515b64688067085a2774291835b27e20f0438886410ea114e620a934685f3033c4a9895b11560be472d436b819e019c006835d001626bc4c3836b09ce26cc349853913ba1a344b785f5069a525418f811127ca225c20a879f12ad14e64c380cf0e0a0cde4d585310a4617ac033835b1cb225bc8bd841906c6462421389568633033c4c889a3116d04de9388066819f0d7c1ae8067289a033c09b8ddc8513164c1a183452215033e0678319026e019c1af8531001a14e41ae82890362262c2028e590e16082c87991551f2a45ac19b810b114d0a26033852311b21c4495788c708aa15b40678319051217b4495891b122e248c70988011b7248b22f6c22f0b2743241a090ba8adb033c18c82890bc6246c4bc89648513033c18c8137125e21cc4c640cf80ce0d7c1ae944d026e033c144807f1c09033e005800d0e3a370c29c898b13520224033835d06be101409b85310a4617b4281873911b21c444638c7b2a3208440cf86c10d72033a28dcf0d0746436a18cc885026f019c2c98319026e39846c3892a863304dc18c8e6112550c6628d813706ba019c346834d085a140c1ad856d1b2e252c730832f11da246c6bc841522b60c64453456d8a3604dc033842d0a62148c43f887b082a1bfc2f888970bce462228dc13712e6398448b413792e604dc4a48113115504de09b89a10226232209bc8cd06660d74033868d069a0c2409b856d066623341ae80670d1a0d341848137092627742fa85030a36105408993e510da1a5c6cb88a0872f124ca1a413789fa0d74033868d069a27742fa842d0a060d6c006852b0016221c45b8d971296266447b8efd02b60cbc4bf896501861bec21c8363091a21a4829915b0f7604dc1cb88cf1e59266636889989e370e6c7984f1983923faa74fd1031fde06f483b47399d3e1ce483881c121e53bf647b869713413bbe13282729dd71a9c4704bbd9dd62a4c5de830b17653bae775830729dd3bae5648309156d3b9e38f8efd04f137ce24a8df29413484c1a08a8884c70954138832704c6282411843ad8916139c1d647e3aa8e1f8a770c1a709ba1faa763c31f05a13afe3da80d9222d0d964fb83649d5313aca9e4e8d843a3a346fc4ea1838e06ec842908b0d4e41d274fc7390372071c8554a41a2d2290481281c11fb529060de81c92155188631090df21ce187487446219482189c31090ee948329048704df99bf21894315918e9d1b188c31691849d0f07047aa4e859bb60b7c1b447fb8ff61edc0e08ec29ccb06b446c4e5b863e295a5cbc55723951e4e3c98a6a86372f9c47c831b172d391e2068c690bee20ac317498b80ea262a71ac111149116862d081449c530a441384d479aee001c69d4a119f122842174c0fb05d128460a58a1088c3351c230843c9c4b410c77581791f912c7658e8af30de62bf21d6c5df075a50da711c627218d387e33e8a568e4f0154393405180a24a5204ac279012a09c270cd12921e2059c82e4e1582c23b6a589d01f224a05e47a646078d2619f430392e290d721ac5894e1389d2139c0464e1182a22bc2707cc851582001c6364b9b951a2e6c08889e098ff1a5c14b4b9f87fe10041c38f1894cb31fc5329073173d114e24784529c1b1a4c9d746b38d6629ca705c4a7299131fe5328edb02be3baa532cf1120e63faa4e2ca6518fe2712409cb111a5a001c6b546db8db62a1a3c9c151148d1aae34986d10cfa0a74355431b90260c6c3c993489c13376c79b84049c0f17143074e058a5614c430888da9c0304ac0928270900f200c40391ff0ffe46c46bb8ba919863442520c61b21c5104e20984191c01104e52384131481131621384c49b6710cc331481b9036443a634c40d25ad2ca630c8b28885f12342174829881220a2156c2b3055924563c38c6885fb13cc17e478b848247a211cc1830471128e29f84a2819b03343c54745a7ea1d123afcf450ebd239e220891491cb05c447244c39b66239a25dc4bb0985380e37093809c03102c5284abd8b622af2366d4cd09f21a3403a860d00ae4754366821887db12341f64dff821e2bba22ec68d299a0e2402f43ed81861a5c21c84fd07da11726cec1131bfd1ef63cc87328eab04540888ada83ff07fc10a8660898f0bfc6ce43ed818610e407b848d06f21ef4263875507da3b1a3f3c6d10fce30f23f4c7e919a52fde7108bf69bff)) (q (ReplayFast.packedGroup 6 0x4b2469a8a4715e21a4c05f848127fa348a14bc50511661b6413a80ed00a635d46998b1714da1a4c05f829686f7141445986d904ea03b41bc80531a3e19f41bd8d35148e2bc4368930d120a23e4a8c8bd886f70f2c42683630bce4bca13acd5b06f60232076c6d901da2bec36c91ed01da345c1dc8d4881db1b648f6827501da13d4459850500a610ac9648d27090235c46b9835d1a622c546ac82f30206322c04e91fd0f6a4f2447c44819a4a0bcc1bd808d1a6a2bc4637867d0da247f498688f886f7001c5828841163109d697f8505046b3424672800715c903b607688b30db247b497f836f0bde054c28280531a4e349411a824106960bdc13a808d1a6a30f406c844a84eb001c2f38b05016e2c6211ac90716f503b697f91ed0db205742dd88b306de14142f781530b1a34940768bd52295054e6b88d311ab20d8c2f3913a81db17bc2c68d252296347c13a86d281d3105c2f1917e818b0ae435540b789de387a029c0b501ca021c029831101d9014e00580e500964d649a5852900a60dec8938235016e0d2c93d8103011201ec903800f05ee133427280c501361b6c1ff80e9091214b4240813304d2234c99885350ada19f40a9808c8adb2ee41798b49168a06bc5a3453597522d3c5bf953316e114b613c867525f22e9c46c4529801602d407293f50096133c3ed8a02895706e4a79436ba1ce0dac85d40ed801612ac96480ed011202aa240c4810a3e2e9ca3781b08903231c3884231890208c20b0c1c90a523c740b08ee88a5305e40b19040894b08c4388405380a648ba1e9c3d3203606f485043d3839207047ea437f86fe05ec479437f9f8205bc7f64053810e014a17ccb1305f205ec0be8f1e85f349d47fb429985323ffc35790c685330a640e181c921cd0a6680d81c71fcd019e0dc8eca80a705741aa834b00a61c4428f855d0aae019c5d380e3010a0a6483581c1218d0a6614c81c1206205bc4be4299a0c205bc8144085a176021487340e381c6059c5ef816b038e448a071c0e320b2060482040e3838e06ec81540b98382419a042c16f2069019e029815d0e2214740338047245d019e029815d0e220d2c28e83250109014e1a5805302ba019c46c8ba70a3e149c05c85b502e6080c0aa83211cc902e60058129240d019e2f7805386f6091c0ae834b249e014c388851d00ce0216a71922e80cf002c123815d0696493c02987110aae0dfc02c804b2a0a021428e855d06621b3473085210d4615848eb80b9024a0bdc95680890cc217d410580b5236e003c08188e709ca1224033808d01c6054c14c8d5e82a70f4c8d9841518bd038e58180071aa5019e0a980e300ce0a64179867d214638642c68c5c85334fb414c8c9518ca31cc20a93e48533057414c8c491a22353c403946885334c2436e829919d21bcc67a429990d2202c43287ff198651a46154067853235dc58d8d0d188a32440338d4a85332abc58e82f317f2318c6498c7718e2030c63f41539c1e21ac36e8bfb10c647bc40982f30cee17f469540e3a1a62f7c3ba408580160574123834b249e014c3888557024a03f438e89d124a20dfa029c6ff00a60c840649519290a06b446c883b0c9251440b9818502f6060414882991b923b344af94e5094a038c2948bf280a71bfc029805902a61494296812713a9014e37f808505f22e9c29380530caa05cc101815480a72e9c2ea85d1011e198410494db24d6014c03c40858c92193c0b98085011d054e005805900961bfc0448531018a02bc0a982f9174e174460c41538dfe19240b9815902a61474294876306460032298c00b24a114ae16b834a8a4723e460685df1801139e11f88d885f30be446c424b898e092c56d44bb88ee1b1a236c46d08fa1b1a24ece25093a05b470a449d9e3e058c7fb4465848e17ba1afcdc506bd0fd63de82c287db23e42f185e118490d7e58b85e315e90d766b882f301f6322a1adce7709761fca1a6c08b25910cde094812b05ee0b8c18582ff11450c661b4850e862314cc09481250a4a0c262f888d885f30d245204221801604a40074137a892453a067c00b240d019e36e83ec801b1c445c6400b8016019c70e83188017019c1ad894b1d121284005800d10fa21fc8e4944b10ed003600580671d12128408888ab00ce22bc8e4944b1149002e033835b1296225c006800b02225252033c06705f249c409b82f90a6a033c291868f00ce0d7c298835d0be20c24214889d11b618343238641069a24d4110918106220cdc17a85e7093a2ee219bc13712ba225a188c13706b6438487390db21920e6c17a8956861304dc19980cf0e0d04de17c8309127604dc3818884826f04dc17c4309866e0c2417c870307e90c2618480cf062224ca1fac2f91ba6019a184c309066e019c17c842911b6183429a80cf0a461a3c298891b0e0606c42f89159215a07048ce430986120cde44282f886130be406780670852236c2fa8309066e1c0c4998923127e245c98992090d510cde03382f9085214d406785230d1e0d6c298917d0b264632184d2b505f3033c033835f05f20c64184893b1266248c48d867d035e245c19b926b0e1217d41fa433785f20c2449d80cf1266248c33e891b0a6a148c34785310bd21c3c34d892e86130c241a68465066d12760678d7f12d50cde06782f90e1e148c29885e9066e389c17a9154866f) (q (ReplayFast.packedGroup 6 0x14c5318d670b520bcc641944b1aa212445d085ef1a3e34a4586827b066605446b28d690e3a1b44923831b10c6165c8f786e90ce614f41b088751dcd14f62c98d5100a6298c3768d010a7a3afa2d4cba1161a34a46b38d6913ea31aa2c9cccb1ace0bd438580628ae315c40298ad48ae30ccc45c870b0adb033c610453b86ba1b220dbc0050a7606e40db8dce8a7738bc0de8dc88a6b28641798a708a5b09541384529a2161a9c8a5450b8382419226bc50b09ae439a285c1b9038e42821b5c36b0a1607045dc8a912161142e83790610d4e41aa27fc1c11dd9139657881111a51135e0e0906a89030c8490c91e7234d1176080899e889345147fe81c5218910464a0845c87ef1744079400b80165492131c00b04c50ee60058a1080ef002c03b43918016371a1c7c00b1951052e005814a86f7002c92143678016135a1b2c00b0eed0d76005869886b3002c96d434d80164d3a187c00b24510b96005920485ab002c4c942d38016504a14ec00b26690a5e0058838851f002c2d4427580161e1211ac00b254d077e00581de8157002c05540af801602ba0d4c00b0d0d042600591b681eb002c8de40f3801614ea007c00b001d0316062806501e634b4084823481e708d4079806501ea34a457786d10d2609d460f82b1063a4c3454481a884eb091c4ce9231064a31b43c68bd681eb08d4079806504ea0ccc70882470fee4b8c431886523de1ffc07a82f30fce06a45d540f5957603d4918808d251e2aa213ac111046b03cc0298a470fee014c0328a4514964b8c43191ef046a09d4046423580a6292c971886323de165c0328a450d261254754840701e6291c11a85e50bb21b44123867d0c0e17f45bc869f0b06071c0e082f306c2005c1cd8661141e28c4172871d101e0f041f394b313d23d9403489c084eb014ca258a0f14020bcc341423589d61fdc05b8a5703532c8c04640f38d4a019402986190e0a17bc06280f314962e0c8aa82f3141e512c04680b705ee0df2079c0c50c321a94032870501e6178430c8109174103ce0798d2d0213044457a40f38c3217bc8aa82f301e603d6a258c6d02222aea079c08d1a3e466406c86aa818b01940298a4d1a5e044457b406580a622cc36c91ed25fe0dbc07680c501e602340328a4d1a72161c2f78d3b0bc219f407a8d1d0856042412081a92616461c8a9917921e20e740e18f4f2a2e408a0d4d17f23220a648df826d1f69042669c85bb17020ae489140f581e647b40328d39116602340768af709fe03142c38053149a10e41bc82d505a62f74a8c8c2680cb13f406288b301e60234246843901da47b4029806501ea0de40848af51a6e292c3498f8f07ed04261bc85f708220234246843900a6178468f86d1035229245799325120a308ca8c8bda81eb023468d8d190bc2347c0d44065916603cc04680c501da47b421592c901ea178468f81a915e6019434b8c2323fa31c4a8c831701ee0c3c5ed4065801647b4459808d0bc2347c0d48af312d20194431884f248e4c6c5ed8c230bea08ec03a814b0211019600591ed116602342f08d1f03522bcc4b4842b2592123421c84f50b2e47bc0328c7127ea47f404e80b1184611249a7885d071e0e4467e85f50d0106a636886930cfa0a744f640f589fa031445980f3011a123421c80ed09ea47b4282805315ea203469b80bf0b0e1a4c0d48b9d0d624d94424874d01ea31cc1c987a927e903d6079842b259247b42828053101a34dc0d480ed018a161c45992ff06de1b6407a9113222a18ac2dd8241216906a6005896d05720ac45bf8365184903d669b847308e217bc89d91730b76090486d911703860ac406c900f184a473c7d840f3818a03b445992ff06de1b6428285e3082e03cc1b181530f8203d436a8587085e0de400385ef1b962bfa07ac0ed018a178c07981530f820d8c20b88b325fe0dbc8f686d900a603d453981a91a9a10ac2f7917083530d8c24684170bc637543b240f58bc6054c3ea886106c6105c2f188b325fe0dbc8f686d901ea17bc6e58d4a82a71f2c40040f591664bfc1b791ed0db21b442f7913b22f645c4179842b0a1631dc57e834d2462355c614886323e903ce00580ed018a105c2f191ed0db222cc0798d61160e260c2f78d5f1a3e1b4407a8d3d08564b248a282f318fa30d48fe924318621fac8fa83c926dd03d620b837911aa2414618951917c503ce07680c5116614140798007161503ce2c384170bc622cc2828693000e2c2436886811c8e17d42fc8af91a822a62062d2ff23da22cc28280c519f602340038ae0818b03b497f91ed1166014c0798a3119ce33a467585e11a3e02dc06282f718f62d92079c0ed25fe47b402984ed0bc603cc4df8ae715d22bac05b80c505ee31ec53f40f38a0a001c00584ff01da178c27686d90bde10e497f91ed00a6343451d894d1a1e253c4a886d1092202fc0a98c63186a0274058800f16c6006c33986791f6e305434b91f5063a21746dd886310ca21a467985970f1e1fac22483c906ce1fd407a80f30e2a1c641ac87130ae206a414741538bc60c5c179806501ee1e44898885117a20c948ff9349182903b697f91ed0db2141411a80ed11664bfc1b784f523da1b6413a8d31081235642f78d7102a6179c1ae92390ec909d607692ff0db222cc2828053246a09d421c82971a3e19f41bd84070812) (ReplayFast.packedGroup 6 0x1d921fbc66f0dc50df60938698866f04a41fb4335825619b4079430d824a4dec6be84a1026617bc3ad838508f613dc2ae85f10b9210ec2e3810909c5052e032837c8293049c0a540df8c120522060d2330dfa0cd41868505086a0fac97f92c908de030409483370fb60c2436784dd047e51342cb88bd021e2232060c4f5066a10d4964846b01f6040c280837b0896030448480ef047e42ca060c4f5066a03ec199810306f6112c21a92c901820da417581a7284e099c27340c189ea0cd407d810306f602c404e8435259212241f583330dfa0c3430c85050d9e1b842c6823f0eea262c3a982ad0e2a023c85994b9007653fc17b85f505121bdc2f38865101a1d2c08780df01822aca2c6c6cf09ea0cd407d86fd02060dec2258435259211cc23785f325fe0dbc1f5830d0a0a1634122865100fa021c01c86ad05ee165c3c78639220e41e40e0911e8c7318e4346810f081228ea3c7c8d306820acc52e8a3b1b62294a356c3332432259c15689d11d3d16362c682d92165163627a80fb020602c4964847308e20ccc171858d065d1a360878a528c732b9c2048afc8b2f001c983886323de285457f8ae913622a7a2c6c2a1072200c4047444b86661bcc47a8ee0866b0fac37e843525fe17cc19a830b05fe26144dd8ac712b22afc34982b70fe10cd61f5830d0a0a112c003858d066a26ea2c6c6930a0a0c3400384350be64bfc1b784f50dfa465c43188650b2e1ffc31c880d11822ba458487bf29f21ed42c1858d013a2a3408182d305de304231cd19710c647bc36e8a150619112e21a92c908de17cc97f836f061a1bf4199844b158a2c6c5738b07124e0bc48968db1065a1a3457e444b87d61bf4282844b0dfa0c341f5843525fe17cc1b7863909ea0ccc178810f14ba28ec6d8836314a636fc8964639821e286219ac2b70a0a001c56383351512342a22bc4cf11b90cd634986ad25c50c361f5830c86131494092853306110c3622b808d0dfa0cd45798af513820bd4186433588ae023437e833506161414504844b821e203219ac6fd1b790b46168844b066a38322bfc8e31d990ab668a8639055a15fa3c6c0050f1a06e40e08e428f1b38bc0dd8e78855b0ab451546ab8d563c1a3c2c039001d1c5638a883a8eef2cac3bb8fcd039241ea3bbc1bd03823fd2371c2e10dc51dd619392188ec71d8c6e48dd9038e373a3b1c7630386072472147639cf20714717474d91ae001473c81bf1b9d1c562bf86391a2a1c5238ccf2b1ea61b9c7a84715855a273237ac4cd0de91c4e32085128df706a433846d98db22fba34fc69f07f91bce28084290d9a13d46ed80ef08ea2272376c42919f91b66550800710dd1b36214860d00ea33f21bfc6cd21c10586a2c837f0db205840b881851f7d1b660b094591d9e05bc76446c78db21bb43638ecc8ddb07140e38ed08db33c3476c81c31e4d1b360e48fe48d8f072478246b18852192493046af83864032355c1c31da51aa60e1900a82930e1c2ce81488d3f11bc964444d8aba113234dcb25139e043c53b41218b86018409046998062003a343c9f702b51a0e13a82ea828b16740a246819d3a3a6c27146799b0a360c27146779c6e310233ace3d1c7e138a310c47118250fde2b983f68c0f181c312862b2335181e8c4861f231503861c6805e805b017c070802c8bfb10542058ade8bdb10542058a328bd7105c64e45e9813e21e465645e5813e0444076405d80ba32aa2dacacd0bc62b522d9c9c3022a2c0a2d4caad022a26e22c9cd9d158115b626a8c388a7b0afc96244b180b212c42138381149e0efa288c09b001d0cf6275869323a60cf4954450b8a22142c86a81b9211d142e0e3850a8a2344c483f81bb218112463108e8d0c5237e2240c6610cc616b4384444d8aae19821adc197011d0c762a183a311c9053687d942281db29bc18d80ed1452271c089809e81db29b452380ed11f2271ca8c89f1063e053450b80f70f210536076814d11f103b6076850506661e4c5c18a4709d61b44444831d0826105451c84ad138e491c43191ef08aa19dc374890b142e19cc027837b001e096c139431d81da14141998793138e1a5c27586d1063a217c245845514b505364e385110dc21134444835b035212040a695008903095407d849106424eca1adc44d04aa09cc1388c6709021c2c1ad8a288a2303ec248832124291246514811304c511362268a2901da14143c9444d8e4229aa18dc50504c703b404f831b0952113497f92c9080e10ac1ad8cd7195a327c66a8cb907960de43688ad5120a2f1c66a86d1195a13c45bb87290f921f3c8ff8859248e19dc37488f918aa19cc34e826286b712a4964842b080e12445378a6d148e294436884f10bde0bd45c1835a892335740878b1709524b24368842b080e2bec57885e709e228541e587d0889b027c076927b0ad9034e204836309da10e468391af0f921f349fe91e301a61ed218dc0ed013e0c6c6928d7086371c1c226831b00462c62226ccd31842350a18dc31b004630844e3431b8d261444011831b15ca2b5457882b712710c6ea1e8b0481db03b404f43178cfa11320a8c3212431027e18d8a6302a223e42c98b0d1ad20c5c190871d24622f9c2f78ba1063e444406e809e862f164c0a888f919060c5ca8c8be6862f35a4586831701ee359c3c88d288637014c2c941518b26)))) (q (q (ReplayFast.packedGroup 6 0x2d48b78b9505c90f960c494e2879f03b4511840d14410dfe224837f038e070c80a407780ee492c00743cd8cd61be21ddc6ad059607040e48fd8874f290c37b81c9037a3bea1a7cd8f19b90d267408de103923aaa173c2e720090cf68049135039245aa198c2ef05ea2442175d07d037a3fda173cf7f229e0eec82842cb95361ab215ac4cd0bad059633782cb02fa059415a42cb85960b9c0b886f71da10b9e7dd81c111fa05f40b28ee285973f1c80d81711db1094640d81fb038242920fdcb6903eb46743539192832b3f74936902e81d317442e288d881b7282433e833906790246013800e807303dc84880690fb9001626d84cb0206099c128809104da03a47408039032a07d40e080048123021c12880db01220b2c0fd826d04ce00e40ca81f5000a0704173865b1d010b9e21d84cb08d6143c04685e714be355408a8cc6859707ec12880db087609b413380390da6065206dc0db04a3323c09940db81b6099c0fd40db81b600e609284db09b2110423a847905d60b9c342851f001e378c03e803883271a9c73140db9b4e10ec184879b08ee11ac0fa800501b609b43648195038239547358e731cfe1a9c19881a50596064c6c483a3169a2dbc0c38dec832739546d38e73059611dc235826d0d92064c12842cb830a0b2a198c1f5000a070472a8da71ce61a9c21d83090f3639ac63183a30597021c6c4419588ee11ac6d386c903ea001421d8e51032a39e475282cb19220bd45d180e91d55036e0fa80051b4e10ec184879b0692446c1a78e911cbe37047288e9b1b320e8c06d8331059628321a7c1c106610d261e6827283eb049434281b303ea147c6f187648663369c21d83090f3611dc23c8e550e4a39ac7278e730ac20f346ef911b1b1210741508ded074609fc4fd42e789b6136417582e703e606c2184c309061f10ec38f4309824a11d4235830900fe02243b2939f07850c2623a846b077e0ba6a8b83bc8593277c86686da8527150c74542918a6617c2145c3c11afa118c1c2823484b302c44c540678afe070c0338ecc805f00bc2f7420f8696052c1a7402fa49e052c12c8053133a493c35081f70c9e1bfc31d864902960a2c700802f247e04cc2b4829100f6067c018820f0d0e0df2148c8e9011e27dc0588e3317e60864148428b8ab21a842f7828b1cc24b9a145c5590be2172c29985ef05164be427b829302960544324864f02660a5608180f906b223a41be819e8527493c2f7428b9cc217ba0b0d4830112337a0a8c161051607dc0a8429184b60cc2145c16105161bfc31c802e82a3052c0b0847f005e05442ac85f10b92171c45841b78be213dc15f415189be13440a581610516193c2ed86490dfe1c0c017867308fe176418486a102a203140db8415081603fc11a940d0e8a0a5c1f2899d04de0a4c148884502e62d9a0dbc161005e0a2c37f87030ce61764062881310d613c43fb8a5682a3014c0db82951ad635b458784f10da21ba4428879d23fe47d461c8151190a0f3ca8c8be8852b105420584df01f208d4a068cf309420c3c4f141b79a5638d4579402f829609e407f810100ca014c0db847f02c20d2c145864f0dfe19240fb86a10a7a380473e837b04e20a4c14a808f078212cc0174295809e12cc0144293852a1a8a017c02f0066121c14986a2851717bc0b0c8d9029708741a4823b01d2091c029824100ca052c23287770dc6021c045807d0e2a0b3c0b086e300fa0b3c085808b05d2139426e86e1070e184c356849703de2a720b0c05305165294283828b0216139437d82c902c20c540f78ac715760e9c5614161953e0bcc549414b848e17bc0a580650482091c074823b0692021c045807d24ce06c428f852702c216dc36081ad025203ec9d986091cfa5322304c25b103905868e08ddb173e06b402980fb2766058430488b1257a1394751460986ea0f0448a87290f5e139406e872282c3058412a952682970d240a544e586be2e0c0888ba0870f0ffc20083870c8e184224bc6e3059e1ab408581ef29d90b2658f82f3159103a612380e8856b3ba477181c11db9079e7a48f2503823be2074c2410f2208ec1a491d700a601943c581330e22158424b91d7043a021c04583c103ce03a415a8b8b0c121edc13382e305922d145a3853916910ad615a8793007a1ebc20a84e48f27179457242b5825a1e4c15a87b704ce0b8c164811115711e4e20d803d1da903a68eb83c11742027c3db826705c60b245a58c6101d231b20f3c0ed1706079c5228a3713b603a62c580e883cf384c0f3841b19361c8e391917083cf28f44f38a31146a10643f6916503ce426a3c8c23b048231d2128ce5504a239fa006c1b30a3e14bc006478fa02607248bf47859cba138a3b2c47908ea11043c2474b88de11cc01c4729a20e447c0e48ff08dc716344f742cf859e247c0e486e28e2b23bc38a81c103923f4a38ad09b037a405237dca4302f2400237bcecb03823b62371ce87059d1b3e8a58f27030a442a356d0a722a206f4810469981ba3c9a346c82526150ad62f182b48bff376c2ff466f87a625ea31cc6a1108d18262f0890c8b2f070c7e8458d8b1a07040de90068b1b3f440e4908e836b06d4732455d8f961ca229dc7b525e2200229bc5370df5034e24d80d289cf380429d448985c23a12141c16b05050c7600a831c810305bc040444b8812) (ReplayFast.packedGroup 6 0x362c73a80f781ba0a4a061cdad038e36da05bc929016e038c07b811b018636d40e38daa823736640e38d8881ef3a6c0e38e7281c73a440e38e6a8187238411c8192816f38f471591c30cf23bac6d240418296023a012c065029600bc46c84650666014c13580252a2e01ec0448e69008202dc02d804f0e221844007851d13ee234c0ac808581c6021205bc8d92a2e16f471984ab09ae030c8368f6f206a436c0428543073602dc6718e8a8083052c0448e6900f62364a8b805306661bfc0208e33122a12ac1f384d70186021405b40c3837218b47b4829f205902de8368f6f206a01840f080210ad601b43a091cc8083545c02d804f095a1c448eb823102c10096135814b005e0d2c46c8465066601041c68295004a188c8648f2701ba05fc00087330f3202dc0328704804b052c017846511b2010414a838d04d6019401281b920f63bec25f817f00021ccc3cc83330e0a02de35282c2804b052c017846511b2010414a838d04d6014c1a58065066614ac85d8f0d01da03dc0008733073e046c01284190826275c95783b6804b0e340a588d901ee000402980ed20da39041998e6900fe109c7b78061003a02dc061802481ef05740c291e921cd030e030872d0e661dcc39d839f024201ac036811b01ee0b342fb8a4d09d21fca012c01d05ee43bc319882b29361f4c108903502da000439685470e7604e43d6802500da0a141e69223149902de0e781e90c2643ba020c26b029600bc029834b05ee019446c85bd016e13fc061852b20da3c3486d80ed002a078c5188a37083239a403f84371ede0f9c030801d00821cb439d806d03d206943198a0d246228fc4fd86971059078e46c85bd21b6005483683a3073a439c73491e9031601fc21b815d206a3dbc1f3801f00c207840f140c3829623642de8053096e06e470d907b1c2e3bec25f817f002a03b4111850907460e741c983a1214239a48f4818b00fe10dc8168f6907ce007c01f872d0a8e1cec09c865900de030c142862f106211a2284c05305ee0ccc28444ff8296014c17b83330c46432479380dd02fe03b411184ff0a13000451b89e70e661c743cc8a3f141a0b0c51884e9083237ca27fc8d90b7a44ec00a908707460e748a58e6923d2062c03f843720963dec1f3801f00c2078e01f8b8900d902de135814b06960bdc032802f03c602dc25f81b90d32188a25fd07b01ba3bea25bd13b092706e484a40b78dfe09ac0a5802f00a60d2c17b8065138a031405b84070caa10b42498a3b14e2294ca3383cb0aba2012249c4e9092a0dac2848673100a1f2c8f783e126761ba425b8a74816f11940478e69082a17b451f8a3b147a01cc05b82351469078e37f8619029623642de80530a5642ec8368f0d21b6271406284e90926439c6b191e90c82062c734815d21de40d420585c303c5124e0c283a312ea1a9c51f8a57147909ae0a5802f00a60d2c17b806511b2119431484e50dfe09ac31384ff138a0a5406285e7147a13a453889cb14ea124c20a83971be61a4c335880327d6217c2169231097e295463c93fc818b014c0628a48852b10cc14a85af23d10a561e0871f0ac61b948eb80bb0529189e0a5802f00a60d2c46c8465038e06ec3118ef101ba05fc313838d08660004841872f0f62224c840871f23ae08d425085af0e4d189e2de90810526421432a9083073a0f64518429391320e8c2f38a3c84d7014c0a584e50dfe2364199951700f609ac7198293038e06ec7b39085053e40aa149c14b0526189a135c14b11b2545c029805b0e221844469851d0ac209ac9d8881285270224335807b11b2545c02985bd1c661a1414981c120ce0f640628ce68527418c81890c31eda431c0b782928d0b1a14343d0c30736431a342c1c109ae0e6c833466ba0d20704862462980ca014c30c84e489ff052c31380dd09fe3c12313c14b0c46070483042df838e07047cc426585be0992311d10b0d8a25f2308c8d90e2247a42b0836a8c1306e477d452b9e1a037485d45299f3e06e47d244d189a218ac71144d1a28618a486244aba192452c7bd828320950eb6864914b0c4645421b5c36b05be3a84255852884cb2ee413290f085bf2ee40e381b9215109ae0a5826b05be07044be90c70d9605bc81894e3064a011a16fd0630dce41ba135c1c7037642140c0907484cb070483741b585ae50bc5f941518c4e18b48644099836a09ac0a581b50cda054401781d90ec6026408184f509ee0d2c0a581b50ce62e9c16b849911164be435d86ff0d7a05cc0cd875f17161394248911d01123ac44eb89e113b6276496083ac8133134404c82df01de542413241b5805e052c46c852b029623640da81b30a5e54245c645eb90b62c422ebc38b28e633022dbc5e715dd16ce2648660868f10642f541cd839a1de41a34593803e0e8c00a831d0086088c3d0872c8967007c3b4925687f7164c55b438b8b662b42019c5af0b3a12cc243803307150f562d883d487170fec1c5457fa1e63c64867453381aa2b345658ad1035e2b4a283c4b500462a1c4da8da889b71b442ef8e468997082c407431593ca282c18a8a2e898f03b404f85e5022a2b52152c2970549125e5cc847f80ba2b3223cc3cb0bee10344139222885f20048f2842e85f72ef412582fb098e1b6223ac037006a4a6c4f54465824a04a446c444994d2138a20ed2ab05cb)) (q (ReplayFast.packedGroup 6 0x400486484651e4e06742178f370866454411c913b06e2504428f8235028606c205bc24503f2236403d807f016d094e32a915483f30914864861903f2452c1298f2700f606247bd904b05120a7a129c1f922961864236913b063a094c825446d83f20914232871f0b7a10cc25087270469094e0fc914b048a4324129807f22aa3dec322846884a700540fc914b074611b412290c902ba18643308f37210e10dc7bd837d13ee094a21bc1d3086d11b6122828883f30914864815d0b5e545c0c592bf1e4e412c89d801f002a4554320865522a245140fc839d0ed111a611c9150886f08cca498b20885f004c8a28619229619841d2854511ca3cdc825404582ce0a0402243e587ca06244c744058e721d441f5c5c529710d560128354879b043c57d43b78c9e18f43258089074345048678f7f229e455c11c8f2a87273f840dc85968487364c0d3421f848637945e3821f16b90c6607f8318871301f4043874a837b40648a481bd213d0da68468f7f22ae2a5c0f483e9179d0d5e264808e86a301ec596810286971c243a841618a66008c0b08cc48667203c5204325802a224ca3c94a084530d141144323848a021c6d3927882c3336466684b5126202d40058caf1942179c1cb841506c630b2016c08708ca0224a8b837f11b20c8c9199423006620643319297041635eca20802d0afe0cfc0b085a5173236420b0d29701f6082c33d8367105d00b604480870646198ca8b88d9284607643b184650b564b4400685a30d7e1adc33d80cf005a0582191c3230d760032191c0250e121904a8b808703b223643b1808900f61bf427a83eb25fe17cc67e80ef132e0b6c0d98909043606443d542db8ba60b3697c845d04f10a5603d80870112545c14a88d924c2027c5d09155059a203c105835128820ce4569810b1f290b36303857e852b009438580872a2e0a54232808925964bfc2dd809506b10a5601286bb0e1e4bfc3464293804a1c2a146c7f915950a1611a80b3051909ae37f86fd04d624dc0678eae84d71bf413589951622043c0678a6684d71bf408985eb1182033a12ecd47163d08f607d81ac84430ff41c48220829b409c0e4919a806710b40a6400d8b32168c2d68e0123d209e400686b90cae076446c876306ce03fc080845d0066175429b80f2801b11b42d691e904f208f446c8763001a03fc080852d006500362d691e9047a23642cc85a306ce1d8c23682791c020034138825d01e6175422e423d8b5a47a413c846d012a08fc11e82711482376c0d687830202117424484ba847b08fc2968231835a29020f1cbb110a604446eb947283c33d448bd9193063a417a0dac47126c106968a381c9202d064e7a487af0c3a3d2a0b0c66d04dd056e4db8b1e8243489c76a411f864e258208dc90105e624da086c10d02363cba052c10d014a046e8ad83a322c504360868f2d074a4572086c39d1e3503161ef83e1079632d41b18c9881330094384408382162b52019d1d50f0900960198025029600bc0418ba70a3e174c2ea87110131020e0a5834a806700cc012814b005e0d2c062951701060c8c105806500a6016c08680890cc2179404f8af115862b948e48b16821b02242484083804a203c012814b069600cc062811b04da047c16d82691bb600bc232810d004e52cc00780830136120c1fe410d82960d2c01980c50312046c08f802505b609b401985612a2e00bc0a58ba70a5e39f461a868f0dfe014c04484e509220434644411f835a009208dc025023606b2086c23d0219046e012803302960d2c017846505ae09cc07bc0b106b10316012814b069600bc5d385d50ba60262061c6bb04e102de2d9808e8067052c0178033004a0d2c5d385d30baa052c04cc76303b20264028c45d04dd010602081750ecd010685d81791fd100ce020814b069600945d3851f0e22067c0198209011e195419183250b0617442ea805300ca0bdc01784650e0a13942d88455086e10141bb838906f61edc0768051016e284c52f8a6114b20bcc23040b788724f5c21789fb147a28fc42e89be80a3023452589c113fa293421c93d710b900ce0a5834b004a06b40208ba70a3e1c440cf8065005e014437f8655011e0d2c5d3852f0642149c351819f0b5e0b5c16d815d0ba217542e985bf0a3e014c232944b036a04041bd837525f236bc00d80b70066030c74a8df51d2236647288e5f073a09fc06e89fa81870314071811b038e39540618e6e818b392433c86771c72379c1ce8c16816f02dc06281c71c9638ec71b86e72a1d03167388e6d1b16395c061c3d901ba031205bcdf71d263a9c7228e531d46047c32c856f06ae1534951405182960d2c01281ad05ae01045d3851f0e22067c032802f08ca1c1435d85b104e601443b2808f020210dc28185fe80a30194029814b08ca01fc08080b109ca0d3448a8e971d2a17fa020d39f004a052c1a582031bb612645d381ad238214bc16d804106d204040da86bd04e50106012814b0696080c0d68321174e149c2978499008211dc23e86a30bfe1ad40808272808300940a5834b1e6e080c0d683210eba2e9c293815b18ea014402080371c1200d428f82db02ba14bc8e08ddb093200bc73e80650e3e0f0c21b86190dfe2fcc3478101016e180c0618e45238619d433c80f71c59030e06181210d02366c74982391d4504860e38e571cda) (q (ReplayFast.packedGroup 6 0x5282074c0371ef6011c8a894ad0a8e1df486481dd051208ca037d0c9273e452c0f58047273e0eb48a580371ef643248a8806f01d23c9c11c85bd227503a60008089031245145b691d7073644ea037c047273e0eb48a59151219200dc7bd80010eb201bc8eb8b8522760fa411c914501123c9a037c38d008e0eb48a580371ef643248a881dd0002016c0a08f27221623e403782ab05623e4c119406f92ea16541548794808f01bc82580e9273e452c074806f209615ec86480371ef6000408b8089008e45148aa82110c5a00948988083867e020a08bc06f20963cdc01b8f7b210e018486481d31e4e007408c821122620cfc085806b0e7e0e7c88580dd022d046686480e9000201bc8258f37210e3c9c01b808f0c26060c01b8f7b003a01840e983e7084e01b42de873d22761cc400a87a281d301bc8258001044a2362037c119219201bc0b4815f1e4e545c800406f8232432401b8f7b000201bc793951711b2203c044820b228a45548988025067e042c56a8a7d00b62b2c20d829480df046401b8f7b004200ec0478399227600540378035007d01be08c80370076023c1cc913b0ae63dec86481d500420004396873b02462364074880f041644c4085806f07ce183a091c0371ef6008486481d50e5a151c09c87330f321cbc3d8803b026a00048f4910b0512037413f813f058643f47d686a504d23ad4091915282cf154c19a413f8aae05a401b8f7b03aa0084000826d04ce454c87e827f02721dac3b6876f23c21e6439a8b87057a000c3529455164104668a5811911b204fc0448f272192452c0b581350b2644ec0cf91d6827f432401b8f7b000204fa08cc119229504fe8a29155050618b405b82628233432408c833f04f9046601b8f7b027e1db41cf8001101e455410580252262042c08c85050e1500de03f803682a319f427786ea806f00dc0a892ff19c105468aa802500021c3403e9155004a4514000815102ce0a241a381f882cf027c05b8c9f082a32b20a8c03700fa45540129145219211940008151229618b404f80b7033505468aa802521921194a2f85b11e4e442c1448a4f01ba05fc4e9403780fa45540129145219200dc312815122a2452c0e681e9040e16c4109910b0512412c0b38b5508322d6a103c1cd22aa0094000870c83d307348a2807d006e44ec8aa800103d107e64118caa83d30094232891500e608d4144882310a507368a2807d006e05448a590c90c4a454400092ff25962e5c26488d8806f01f48aa914508ca000401b92ff004a027c05b87e9033717a425884c6816f044c08a857101d900de89d807d22aa00948a28465000200dc04f84c70ae2044c6568b2f175e1c0201bc001063500d606e910a80030734864807d033602dc01b81cd219208fca5e915102ae149c01a81f90002476c1e08f27227645141ce8f7b11fe0fa45e781e90362421a0e6c1f91e4e00d489d8001228a0e7401b8015033602dc10e82531ef60b6ca6f82570cc6081c0e642db9e4e007410e913b228a0e7400a861922960f043308183297a2c840e78211040e1cb4898908716e61cec0308437061601aa12bc01d0c321904a6f9151039e0fa416d8b210e5a1cdc39a873b0fc21e04037841f022608ca129c21d0002066c05b82130cc22e940e6d1e911b1000601a913b03f23c9c05b84350866094c8aa914b0cb619141d18543219245440c18b6b2962208439a802516a6000201bc035227607e4793819b00623dec01b825322aa452c32d864508d2432201bc19b006207e404781f91e4e00d489d9145073a066c0188f7b006e02dc10e8247047e455432b864722960f048a8881107d22d9c5e78c9902fa06140f781cc806b07e479380b7063a452c01a91d700fa022c8008f7b228a004c0be8545003a0e942ba40af86e2147ca2581b2806b07e4793831d229643240c1819b016e39ec12b8037006a02bc2289001085e2362228c5bd0e3e06d43cb40afa21607e4793819b024e02dc203843306de455401280af2a16373212bc25729ea0564330851d08660dc212bc12723ae003c04a91b904ae09ba18ec1f91e4e066c05b8577257e16ac8aa86572192442c0bf831d0e2e00942288da8863b07e412991550cae023a16dc17f221507e6043808903f200b433041f9a192066c01580b7297a53d4108820722622364044833f2a2e452c3338775004a2d0c0f5c1812215066e05b86192096066c79381f92276517c8a581eb21920224330807b1ef60a7c8eb833f11b209f6265913083d707ac82541f9a096066c79381f9010e452c0cd8f27219209f403d8f7a84fb05ac2a1856b03363c9c30c813f0ee21ff42c8839b040b02248a241f9a096066c0168f2683d7066c0438f268337066c0b4816302e243248008da72295066e0fc819b071a081489d85bd20024afc8a583a50a8a45148aa864522a201fc0f58f7a840b186418e839d2296094c8a241f9802a004c008913b200226247d6419b803e186402187370ffa066c8a5827d11ca12cc800854122a609a4726419ba2aa190432b91510b02432205bc24503f202dc8a585af0b4e0dc489d8253228a066c793839d200200642d688d9219211940ae8e791cf6023c26491510b02412c10280312902376c11a82da833702dc016914a816f09140fc8583016e022433088d91e6e066a05bc583016e3dec12281f911b2) (ReplayFast.packedGroup 6 0x9420e819b030e2ebc00581968337009461d8aad0ada301a0cbc19715662aac55395571561065e01281130323008c6054187804a2aa46008c2309aa30920c2d0b1216652a471585ff107604cc074417f821e28120bec11113f105d60118c4682e32cfc0b88b3b02fa2d04254817511f24bfc9648b33166a10ac59b85f7120620cc59c417d804a2cf40118a7882eb00940b88b3b166203045a04171804a2cc40898a7882973c1486380010cc2432c219807f0b7a3db4861801d002a0e8c0a59407094502be057836e829b0b3c38a83e9077504fe2508284824700940918101010e29041a48ead025203bc11b823f03e607c40318081067a127406783391b51048e04380e501020914043826f047e290411881b105ae0954293833d02aa12745474081804a2fd4043808b00c6048c04084e5098e1edc895902523123d441a0817913a6289c55e8822824700945fa8a411d5a0d24043806302021394077912b204a3d4411b83411bd502060128bf5010e018c27284b522560d043db8bba80db17bc3288bf5004a17bc12286510c9a021c0368f3505f2141a036c08b010e17bc326806505164dec11f8d9300fa18fc12286510be2172420081bd06d2009417c81bd05d60d04a4b40658a4a0a42029c02517d610744f94051804a3aba017c4cf09c2040a012c355048e01941aa805104760904012802f00a61a24043808b00fa290475683330692018c6ed91c1029a2e7c22e808109ca3ee48c48f5101ae104a028c1db047604fc0178025041e01b452083491bb60b7416b805080db021c032813f041e0c8411d8241004a00bc029878b13a2093463a81230592139403640bd817a04620b5c0190231057e28f8b90823315fc08c815f2009046608c87e482971b2c07484d7030a04da091c36b0296206c0fd8b6902461a9c1284169851e16841ae853682bf0714000413f805e0d54123835502be04fc0a58b6902d6021c0b4416b86aa369c0a5803b01ba018c9178241049a1a245c181f50a6905a60318eff03823d420afc13f06aa052c520413f86aa08ec0d64135826a00047ce81bb1f4504e683a81bb216104de09b86091e1904de0e081c71dd904d616f85288247070485640e981d207040dc90ba8233071c78c40e9a0c2071c83d40818dde027a037c2f705c60c0200cc3c70032020405e81cf0ea2029c094802f0c3248cc074866500de1324306808f023a05cc08c9496823b03f429841199736141c17a86a505cd03a61e380190c7a022408b807f14ca0edc07490dd1fd63dc481b884b21e901be037914880331d442e58ee50ea24bbc79b86650112045c00c83a0822f10cc9bd40198ea23cdc332808925de03a43a88f370c32176486e94e71fd643d42a780190112159c788817d07465062040c751014e172c09480bd0102050c2f8855906f609dc12d800e81d3070c8088edb203e409c11c8f5c8103029c2e58129010201341ac85f106f6096c041c55904ed020616385f080df306c872406d9ea2464c0b8905e80d701841ce8eff03723c42030d0dd0372425a023d0e50372427a022cd93017a06f43268137074a0e6c79e4037a88e431c0af8ffe806b00943834021883a03b2001c1d706760112000c021010e01846d386cf0042021c79380611b4e452c0008003002200547d6913b04da099c2b1910b22a643f46ef80350d4e181482540018042022c8a280871e4e01846d3914b074a011c01b8f7b003a0004021872d0a8e01ac8eb82490782073c5b687ad139207f4825406b806e3dec01080871e4e0074045914500c2369c8a583a500861cb42a381872216412c259856b010209fc8e6913121fa421c16b91d880c30184010910b010e3c9c8008013006e3dec00e817929421cbc3b0872d0a8e2df408e914b0a2e063c82594ad239a4544933908680c301bc010910b010e3c9c80080130116451401b8f7b003a05e4a50872d0e76073c041908700c201b403583e90216454410091308107008488580871e4e400400980371ef600740bc94a10e5a151c93381f122a252b4825406f808e00840008248808f00840a591548043020c03780210332020c02391512192045c0744021810605740378021209501be1aa811900de00dc7bd90c9008e45440ee800105122f1a08cc0371ef60464793808300de4324023915103ba39e473d83ad22aa062c46c910b004a0a2406e89e52696376c8e0845c8233020c0238191075a03a208bc6250409020e03790c900024554012821e80df01bc800804701060eb48a890c90c4a45141cc913b0a9e02247938175006e3dec00e90010026442c06e9515007d020e0378083200203a47938013006e3dec00e815d2192011c8a881dd022d03a60239151006e3dec0008057011203b48a2915507d200942638cfd079a32e2041c06f2002011c8a890c9006e3dec0008083229605dc074914507d22e143ac840308022db423784cd16f61054287809e81d340048648177008e454401b8f7b03ba022408c408380de400401b8f7b2192011c8a881dd010603a408ccf27003a004c08bc229221503a60009155004a2d7405b8294810701bc46c9001219200dc7bd800102be412c101913122aa0094041406fa19201bc825802102ba05ac8f4914a804300dc7bd80212192011c8a894ad0ede1cd40748625075a47a48a2819722163c9c1cc913b002a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f021f6c02514450f9e0128b56879b009462743b9804a2b3a1dbc02518050eb60128cb687430094664439f804a31421c4c02514490e1e0128cc086e700946624369804a32f21b3c02519a90d760128cce86b700946634355804a33621a4c02519610cfe0128a7c867b00945ac433b804a2d7a198c02516c10cbe0128a20865b0094515432b804a28b2194c025144d0c8601289f8863b0094517430b804a274a180c02518ad0bfe0128bf085fb009462642fb804a282a17cc02518a50bde012870c85e3009449e42eb804a3372173c02506590b7e01284b485b700945e542d1804a2eca164c025177d0b1e0128bc2857b00945e242b7804a2792159c02517910aae0128ad685230094569428f804a2b52146c02515490a160128ad08507009455b427d804a2a5213ac02515b1095e0128ada84a700944de4251804a0cba123c02506510906012832a8477009466d4239804a334a118c025199908960128bcc843f00946684213804a316a108c02518b1083e0128c06800b00942148207047e083c002850101f62692100c025024a03bc0d384df0401083e26e86e107fe0e1c2864207840e10a437686470a25081e0fd81f90852198430692fb035a009428282fb065a142a0fdc1fb2852155c21492fb11fe16e4122835a83f710a4389842900e6143c23783fd09be04940cd41f98d6210a4930863b0ca207e48f8842926f607ec03394b90b921a7a0fdc6cd1b2507e621481f90c7601ec67e41f9885201ec28a86f50a25046e0128331023507d61d38715074a19ba0d4c025048a134c26c81a903ea1c2433341f58b3a0d9c0f841a9848a11942d686610b9a139c34581a906e615e43ad41f1804a1c2439c41eb89c6053e012814e83d3016402441db85ea00020eac44b187e186c492406780ce074e1e08048839b04940f841b7804a532c195850a827b4d74024406d97da193c54b4049804a04f403681cd0092107451f810f036d07360368113036d06f62f782f5037906de575813d804a01b40db81e9039a141427a85cf027a12a49418263031b178417a818d000104f601281b7039a07a438381d300da043c57381cd287a04f20e9c025083a01b451d84d503a504f609e80fb039a13d4081809d036e01b426a82d115c1073603681db03f207d20dbc95500da06dc02481db1a1a033c0fd41b7804a07aa09ec1b703aa141409e8d0d15d2001c674413d804a0754282841d036e04f40f48707287a01b41038ae715722b74a1f8ae0836f00940f481d509ea173c10784a9036e01b422781cc836f009420e806d0042283451882f112ee10ac0db41cd821e0732107c02503aa07ae20e806d147a043c57441d5809207ac036820f05e2075403681db041e0b940368d0d05e2318a107c1e900da076c024820f05ca34246868c6305fe1184673420f80da01240f48115147a075407682ff08c228c20f5c20f15d107a60f482e503d507a603680c10092076c0f441eb80da03040f5420f822601b2010c02501820082103c10f00d9081634e8327077101b6012806d1942008c565406d840a0b940364205804a13d45658c97040a06dc1e58207194a4b2c8e28ca3080e327c64684f126cd081e012841d143e325c56580a1194108160128acb08564b2c0118ca084070bcc0004201a81a09d20edc0490226076c57441eb83d601220fdc115147907e602482e503d7044c0f541f5809207a60898ae68093009464e8ae300920b943908d02839b073457381b703d22b8c6f78aeb15ba2b9417a897683d3073457382e503d507360e68ae309d607a4570867d03ea2a9c155869517c217f456e41f5839a2b8c08a89bf115207c64fb80b50a6203920f4c1cd15c607a40f5c115137d07a64548bae83b722a406d8ae1022a2ebc4df41d598c2045450641cd839a06dc0e982b715c22bac06084530bee2b920e9c025083a26fa0e6c025093e13cc352929101822baa0dec5e7000106de01281b719de10745198c99021e2b7a0dbcadf004a044c64c41978c92192c0be4195a18a3c141ce90c2832300dc81881771f81063632785ee80cf176ca2883a500ce2a5a0c3c0fb171d06163508559036e211a0bfc1b311b105f68a08f2b073a45220bac1090a2101b6012828d193900f6012803d030e01b4552817d180d01b60c3803d0b52061c01e810f2a3900f60c3817125fe00f401d88b300da05d447c817b02fe2acc5548aab154e1b54558417f8e4205fa0bdc089259505d60128def018205d455a406d804a4bfc5528bff13f2126c602806d1bde0642036c02518020d8c47c85230b16105c0a9843e807b4bfc0c3806d104a00940c2817117fe27e401e8c0106de30141b18ed31e2e05ec06c82ad265226020c2c02502e22ffc4fc803d18020bf43cd8c0506c63c5c06c82ad1bde251c47c406d832e002427a806d020603ec0c287110a421584777418580da13d43a2406da5fe05c40c38197104a0274115818500da04cc0c692cb032a03046248ab509aa311a0cac02509ea173a0c6c43501160fb485d4185804a4bfc0c38171055a0acc6f792cb140e27f44ff89fb07da101c42b406d89ea14040c2808b00da06349648777071207c4077418584560614859883b040606520cbc187032e04240c3819709ea066e1bd8102832f00944758871021e227a0c3c0b5004a1074172819b030e23ac089889e830f) (ReplayFast.packedGroup 6 0x142201bc6490c7604cc10e865f006e06040bb9049024e00ac03d800f28a2029c08e8158830319240998fff03023fb20cdd2ff00b204cc28384c70b5605120cbd105220e0e6c88441618d0e43120a2c0870032051495a8161015105163d585ef010e01ec31d81450b96364c05385f10436156416b827082c301942f7808700f60bd4027816b001e18ec0acc37b028f04cc0fb89f702b205142e58d93014e17c410d82d70105051610c81d128a206442a6406d832e01b2083c017020613d4072c0ab00020bd4054c5eb021e02a205cc01708ca006c6cf40ab8156043c08a85b70bd502ae05485e708862912054c4a714cd028e23f85e700a1006e08184f70e3e13d40008343003619cc134856101ca1edc388847f0712094c1948023065a028c46f8048814716c4233940f070a05d200dc0010686040c27a84f704e6000438f80e50f6e11fc13b838904a60b5c12d82552566008c190832d0036009403bd19f0b6247a200dd15f02160a047c3837d20a9005e23280fb047a04240d9851f0e2202ac00b83990ea5005e07f80fb0366147c388922f047a1194084814302ba14bc00d81cf252e03e403b80b9002e028c7d081071f45028e05c80110146041c81785652179028e81890cb293e1dac3a180a3015242bc13490d2820f0d0413b40179e0e3c3c76f8ec11e0a3c0ca4f801706821dac3b687430f32028c15d92531e0102e605c8ec101b23c0a05cc0dd1b0101de07d81b30a3e1c44055922f00ee01242d785b101721edc0e38ec2817303b4117852880ef03ec0d9851f0e2202ac917823d08ca04240a184df01f24a5c03b80b900021edc4c587530e96368c08380ed045e07cc29541078b5a195485f8528817303ec11e92970366147c388922f01560e340e384650212050c07c898b0ea61d2c10d84851b4613fc14b82a11d862e0c21a800d0caa42fc0b040ab81f606cc28f8711047a1194084814301f24a5ca88898b09fe086a04bcf29227a0e8c8a64093a18602e486d4079848e1c6c285406f824a01bc4c5807101f2066c0378079042a08240928071046a1c7c4c5807b00fe13d408082b5012e05d408380930e720f0417b885523d1024e48a80932a9612dc0554107842a04940ff844d04be47a40a280f2812f0824092898b052e025c22b8240812724542728e6880f304940378071046a1c7c4c580f900f601fc03c847309060a5c049809725920efc0819263036e041ca95852709022454149916680f304940378071046a262c07c807b00fe01e40ba810309ea0b7203cc12504b201be03d807f00f200c40a381f101fe0a6ca5f81ad00dd0a6e8e0806f8a16099c14d806e83e300bc0f88669289630d416ec2690e3e42cc072847f00a2179c3db83ed07120ca42058fb283e306b4917850b21661fec18a41eb87822a5c024414780f200c417380fb028e040c26784f704a20b9c0928255034e06c4297836509762fca0a3c2e701f6094403c803100fe0494080814703d60b6416e874706ca4b2425d81f083d707ac4cb81a6828f11dc3c68c7505ae051a253c1130bd5110e4e08113065d10a63de803e854309a415043fd886601221c0c7110b3a03ca033c8d90bde19246be806684ef0cac0f9c2f305f5079e09985ef03ee192493e4193a3ae022c043813300fa0f040248a970326079c1ce91731f0a07048498c7524ce07cc11f917522ba187413b41e7a3ae021c04583c100922a5c03e813322fe3e2c0e0909918ea07cc11f810d02160ce42a14193a3ae021c04583c100922a5c03e813303ce3aec63a926703e608fc0c98f3104ef042c19c828e830f061c13b434d83b223643b180ee80ab0154024420787020122100c527048251020fdc5e103b507e6253804883eb4204841839d07363bc484295170c9207ea002c42903f200140fa81fb0d9a4b24407846f1bb60ff20fdc08711b107d637984290be610a40fa836f0702382a0fac00503f2236421489210092374c32b81f4800b13d400241e3847e110a002c005024a01cc1a681090162040a002c1fb03f210a400286610c1a081c280880f0f1a080426e93ff07fd009601281e282c300940b04553804a175a1a5c0250695090e012824280df00940374347804a0d1a1a7c025069d0f5601283d4818b009406243fb804a0fea283c0250a0d153e0128e66871700941c54497804a125a263c025098d0c560128314879f00941e7447f804a11fa2a6c0250d350ab601282ac80bb009402e4543804a16d2240c0250901150601285e88a6f00943f4424b804a092a29ac025177914ce0128da88a630094676452d804a1d52295c0251ba114a60128da08a4f0094a654523804a310a290c0251b19145e0128b288a2b00946784513804a33e2288c0251a2514360128c1c8a130094a4b44ff804a38c2279c0251745139e0128bd2844f009411340d5804a0352270c02516ed134e0128aec899700942e744bf804a22fa25dc0250f6512de0128614896b009467b4023804a008a0d3c025034d028601280a08967009433f44b1804a51ca255c025126d128e012892c893f009448e449d804a2d6a24cc02512610926012824889130094606447d804a32ca236c02516a911a60128ca688a700945664451804a32ba227c025180110fe0128cac886f0094655442f804a246220fc025197510760128cb48837009465f4413804a)) (q (ReplayFast.packedGroup 6 0x403e808b031e048c05b90471ef2007c0f68146816f15241ce83d90c3a111c0248421025e02dc261819a803b000c03e808b002244f48a38f7d003a018c0ae82371b264434192800080db01b40a24147a08e441ca4f80dd1189018e0a38062828b051400182cb011600040df800300220e9c841807d0435051600880031da23fec801806d028a052e0458714828b0004223807d1ead045e008803f000501b600985ee807f022c0f540138022000c329864d03d500460088003002608fc12291d7011608547408e830666290432e85550dca03ba009c01306de004400092ff00c60bdc17284e48027000c04585f3052a018a008c003002217bc329864d08c500469bd8003070a0e0c1d983b10bde08fc3288013048a055a001c003002235f421d937b0bde0c4401f806d08c619242d791e902d501b60018117002100fe2ad86e508f60e14084853c806f0f0c0244011800617bc001806d009210cc2cd8c4b028a4fc40f58ec502d5000e001803f006e16f40f5801100c5000e0018063042a4bfc0a592af05ed052e01f800300c6052c97f8097013e0dfc05b8540829700fc0008063042a4bfc1ea84d0800700fc001814b0cc619842d782148297052c46c803f06ad052e001803f08ca0c240a2871f23ae158c44184a10b5e053c330872725fe1b9408483d10352138a0a2c1eb27e247a2001c03f009200dc2de800302f900de02486c706fe00dc1d292bf053100fe01f8433028a23640b580af0005051601f8435086600042de8145053647a20a2c03f086601240018bec8273073c075c159088500fe9178181000100de363800103fe0652008c215000600dc10a818b00060044075807f02ba00042ee85e30272430c7b690312162005400e80dd007e1cb439787330a8e1ec43cc94ad06da432c5cb86a50d760b04869827f04ce42ba09cc5570006000430f8145027244345cb8337252e1aec35c8670828b085400180eb01ba000430f822f037608540c5800301d605740a29081211240ac00a8b97003e00fc35283f4828b088c000861f045e178c2f082150316000c075815d02960514164414b83664a5c6ca904d227a1a9400f801508520b0a0a2c55708ca06ac0b484e681d700042328f050d8e06ec2ab8ef1006e187c0a28f28806f231c01b401180060124000819500223c8479183d90c563c541a2843e802300040248195038a00440f9837e80230124000819503760044001821508ca155c0758145043103ae2ab8049000206540dd80110006085423280eb028b2e5c40785d102d24a5a075c2150006062c0248001032a057418d809f01d644dc89e8b2720890046840839d2105000e0248215000218640018435000a07ac0ca8641038a00440758ffb012f01bc047401182ba0004768818b00de0a02001c619009208540ae8001002219543208195038a06ec0fa809701d644dc89e8ffb0b82062c882904503ae152c00186f10812103c8968f7704122f5a075c15d073a00548a3837f0316441c823801f03ae08a204bcf211e460f6478a88c7068a11fa008c619009208540ae800103d6051403f8645038a025c0f8814b002e00447928eb31e2a14fc2b381dd068a08cc3bf87890b1e1a9404c4011809205740089109227239f491780dd068a0094197401187463ddc882801d03ba0d14114823300221dfc7d5878904da03ac89f429588aa0bda0a5c001029606ec14a8ef08537231c05141459e0a05148634295a10a0e8c8404013802601248a78f2b074a4522009c38d03d6186412291d7229e401479590510a8a004c47242819dc63ca4791872b1d65073e0e78a4484bf097c15e4263822652ea054c0a900a1097e15b811104f909660b9854e84330864315861d2195086610c90c4843742042238f668433187c8a34215828e02ac10a80870cb6195c0f58bad016a205210ac00b08ca02ac0a38001071e2ebc024836f042a00b4044866102c206ec0fa811d252d085691780aa83e31b1c14c83a31ff502ae0a3800b000202ac0f88501256a4c0427a8005259217cc024836f08d611c410a81eb010e1eac232866102c206ec0fa880f252e082c07d844907ee0a9401e82ad122508560a3800b0002195c01691e9032a1b1c0ffc37f038a07ce1ce8ffa83e3002c05180008157051c0058001086a028e05580a2828f002c000818107de051c04f80b70946033c29b4147801600040a3818107de178c0f888ad053a46a417b41f183e2002c00085e3028e06040118113085e114414e91a883e3002c00085e3028e06041f7896315de0a7401191a91a55073e6ff843682b314140e74147801600040ac81470a0a131c2f18443039f045423f414780020a540a38262833703b40c8c5e3065d06065c1835f021e13820acc3ef17420d7c08984e0828f022404384d08017002c2f741458746430a093c04908da127419e81530a62384c97540378636131a005c6490c9e1944005807b006e4dec188828a806f01b40e9400b8c7619243278651001600dc047812707de0164024937b25a60b9429986db02262a0454284152721049e099814506160cfc299811125961272005c159011e431c09981910056049c11a800f1afa05841bd80490016051a0acd0c51eda023c86583e902b211b429983e725961d640bbc49d082a01220acc619026605140cd8bad02c20122053c5332596) (q (ReplayFast.packedGroup 6 0x2a417982f500ce0296141811105f1024e38f8139024a545c1ac804f00561c44012851f222e440482a9173036206cc0b7827f2a0205c2037c0a300020fcc00fc293003700c4032801e802f139400b8e7d0e3e068c09c812d020e01140548025003643cc7d281cb1e1a0bdc06b877b098a0f3c19483891016122ca32401b802e1394092801b05263ee2022c017008a436a036c0171cfa1c7c09c84330062028c05482f5004a45ea032c0430866022403f842d080e019409b81390b7a0124036809d017603a41a080dd004a0fb41c48093038e112a036c137027216f4024813501ae028c054806705ea512c3ba80250652094c1f6831d06423a3c2988d2080cf02a417a827680cb04e42de8125132e005c032952b1cba39f40338107014609dc01280b91f61019e0a7845d06f6050c3b24065802e04e42de8049014602a417a84f12896009406290db0f9a478c022809d0f6a154a022c12500c9007e018804300ce025c037801f008a01b200fc12500b6013c00f800f02120dec04d89f704b606da037c0310086019c04b95170cc201bc092861904164a5c07d80a5055e013c00f800f06f654c2052d5170b7a38cc042c139008a4344051905721c245fc14f8f8c80cf5334a8b81e28063010c01880671b26021463a880f0901021603380311bb6010c0ec8763101e04e411e81b1238203bc33080a30152147c45886e505ea01e401285ab013101e603c8fe280cf00c402184330c9e195402480670532022436380af01460e8c00980798386403a033c6550c9e10cc01880430b7a01246ed8089035a005c8e0944b00ce028c00940678b7a01240e3807900ce04e41a1802522e501e679c813906860092033c14f02520e8c071845d00cb006c7d84031808600c4219864f0caa012446c84d7011216f409b83a3012606e40e390948063010c01888d90bb604e431d831101520bd4179806505be1154033807b010a01e410f82bd05f20c7c07d83930486094425d82d9052e27dc1c840798222102c20a807907d90216148840b082a0ee403cd2690091019602186a5069500c6021803123ae04cc8f484d700ca0f0409b8049074a01b60518e6880cb010c01881330e22113428f851d23d2475ca7281390c2203a416f83410c2e028c421808502ee39a2018c12500860194018807b009a0b4c02d8359046a040c02489f7099a133c052825b00f2091c31d90b306a201b402840a584e605d4341848300f20b9c5c98639216609ac036c2f309660b4417e83cd042634fc17f403180ca010c0478125008600c4007810913ee040c0f384cf2ace01e2018c043006201cc0cf864900dd0196092804301620dec1ac88e9006201cc0cf8649012d018e08883ec808b02a417a84968087010c32d86570c8e194411f824500fa0854022806523ae018c036871480c704a403191d880db01f40218647047e194432b865b048a021c10a806523ae01b40248759036a05343a680a506ea12841e2848308f60e142be8165119608d2052c0430ca2091411f86470cae196c03e821500ca475c0a6808700da01243ac80450a3a14942af80a502ca029c54192ff0986098a052ce2902a901b61c683710a3e06c41d38715074a0f4a032c08707820124052806d18ea01940c940a5810e0f0402480b718ea064c77b81c1014902de1e080490f1e02940e48120814b226c8b8406d80da0e941cd8ed303923ce2036c06d0392403480e8ed7088e3d62036cf49073a45ca032c3a507363ce40e08ef4808b010c122821500fa021c32d86570c8e194411f804500ca0f0402480b700da064c07a80a503de1f140f283a5213903d61e080491d720e941cd8eb6816f01140218245042a194432386570cb6021c03e8065047e31d419c8ddb08020f0402480b701ea042c0f78453077210240d2918481eb08fc02186570cb60914043807d042a01943238ddb080202dc19c83c100923ae475e80f507720c7c20d40f58c02102423e40b786720f0402480a50592104c2048eb8814b0ce4085827c80cb010c122821500fa196c32b86470ca208fc8eb806500db0b3c1dd810b03de0ce413e4045848a021c021865b0cae194411f804523ae1b8c032c129035a018e0d8851f01f60dc41ba86e5027e040a022c10d03a5010e11f8245008a0b9c01f9135010e022c0d680630b1a475c8f4804280c7011411f82e7007e022c043913502361934145804926f60432022c045047e018c07d81a7099e521c0458245010e48cc520954b23d209341918193015201241d2871880c7011411f824518ea048a022cbe5048a04cc11f86530c9a03ec0a781a7099e136404380650a7a0a2c0228048808702940e9403fa94e092c29a401f890611cc8eb82e8803b07dc03285f10b9603d200ac3fb1b3a1612009c51b21cd004686b83a321bd000e00180130022369c01f40138022000c0098015007e07f4321818f04910056001801324ce045c32185510296000c0099267022e190c2a883a70022000400e8015107a007c1ce88930f721cdc021815d00c500767fd81bf2101004e08b80110006022c03e801d0026195c00091411e5645247bf844722ad0076001807d011601b4031815d046e063c6c98001003a0a04794861d1e45007603680030116018c11b81b10b7e364c000818f02ba01f40948011003a02dc89b8f77208a187437840b7802a) (ReplayFast.packedGroup 6 0x1c1a44129829e0612053c04903a60674053871e823b010c2f7411b83d24ae208ac667004502de05b802281af13d40fc850e805300a40704081885a008a03bc4910cc2008a00dc2070186035a00ac077002a006a03bc08100ed029627a8092802b005408a80a4821b02c401140a5814a005203bc077042201dc00a810f158d01de00a811b023a046c0868023002a03440608076821b186400a811b1ade1354086411b86020a0c00a82fd0222001a010c4ef2655005608d82fb002a04a417d8021143904a650d82fb141e18640de4125840e030c2014081810213d42548def0a1e47cc011811b021a06340878a1a814b0444141408182360bec14180811bde0492040c28308aa0e7c08d82fb014a04941e6802309ea12a428784d30422020441982fc814b0294093c4f5095210ac28740a58236029417d41258222006a091c3fd004504866f7802282370fbc00d922f0242012c0f4808706222ebc00789f70236044c1cf82fd09e606ba08dc28302362a8a090d27b009602b4007411b803637ec17a811a81cf00b40f480e6823b045400d411b82360a9c154801b022626ec4638a7a823709ec08d85272205046e13d82408233031408bc20701b1006e08c82f9002a383c5fb82f915820c0c13d8b4b022e010c120801b0456430208bc2f9022e31b208cc2f90036000c02b8014822f06f4643410d958e06f455d410b810a041e04d820700910416024933d01ad03d610383fe80d70494035406180c24502076c101063103a6247815081cb19241e340e382b60baa01cc3130071036e1c6836e80930f1402440d9877a012206bc3bf0091031621280488187109c02440b9876a012205bc5af009102c62d5804880b7016c02440af8b3e0122027c04f0091029e2508048813f0e14024409b895a0122011c31b0045025e17a80028047008c06884c68047026c04b809f01da008c08980a7015d008e1478023047102be08988b9175e2c12053cb1901b62c5204dc09f1be20d9a04bc2e5098d024e79d8048810b16c402440818862012203cc47502ad01de28284bf0d662b240508c92807f00fc173850a80df3bdc1cd83a51de901b684c9093073a3be2008c3c1009201b403780111e1101be1cd83a51e0d01b61e0806d009101961e08049000601bc0328077073a3c2c0e18ed680ef1abc86c406f87820124001806f00ee0e94354801080ef1aac001406f87360e8c3d7406da1be3c2c1ce90d880d7155c1c04065a026070c86f405f871612c452c810f070d016602c8fc302da3fc202cc17902c640f2023c5c9080101161778002808301ac001403d808e4522019c423009100c6282850d01821aca00fc03f05ce0e4a00dc01f003500b62578048804b0bcc1aa401f85de0bd4643401b86ba0bcc17c400988ca0024084837b241a007c46c846500120dec084804501120dfc00d805f05ca04740bf929729b60d4433089148037119402c8025014602a40ed801a803f1194004800f13ee08042328009001e03f40184009805a002401880a30152013c00082f500ce512c00f402d80120b94020400988ca00240a788d90ec613d4077898b25fe20941b7804907de0114032802d00061b1c0478033086a01e41d182990b76030c8f9402d80ca4bfc412836f008a1d8c46c814f011200ac965806d01124b2c27a850f06fe23643b180ef25fe01241f784cb082200b44848299288218841cd803d055a40ec14390f880cb1194004814f11b21d8c27a80ef13164bfc412836f07de01140328089259601bc61b8997000a132a037c76311b2053c036c17f1cba4754166406580921d8c46c80030d8e093c0478997006610d461b807902fe0e8c0af8298808b1d8c46c814f118e0114026803109ea1f1c07740318006028c05482f5003600c2022c8c708ca003c084837b020609bc27a825b0146019c000404181320462019c0a3086a0602018c0170d8e00c4232826f033204041bd8143069900c6020854e804b013c1bd826e803f00040538138802f0394051800100ce1194a25801f00624fd4266871f01f604e413985610e22005ca8b807b01120d6402d81890136009424191731f0e436c8b8905507fe1e1c14f40178e3e04e400b80450ad20092018c0b100de024c1bd401f803e1ce200dc01b11b2028c134826700020994074899b026a1c7c06c83891bd21114249401b88ca006c6ed823d1cfa028c000806705ae096c00780b704ce01dc00b803100da508a00dc4650066028c000806704b6006c00740338152131c2f0800100ce0b5c149811904ce01dc00b401b825600244c580a30002019c07d8e7d05ae1864019801b010202bc266802d0112013c015836f09f20212019c0a30002019c019816b00ee019404b40b78146000409c880f0362147c1ba80b700f2009405c80311b6502e61498118816f010c04584c7281a0a4c28b919a8103028c000806705c2096ca2580fb020a053c00780b701020d3205bc0a30002019c0d587c7016e02060218293010102de09c876327ee104444784c7004a0dbc1a38127045a3f8a057c139000649dc053c36f004a01e203bc0fb1cfa1c7c09c812500ee040c04484cd099e1d3c007804f281a009424b917080ef03ec73e81250162099c1718093001d01be13680bb013a01bc051800101520bd438f825300460b7c03b8389065204e4976804880cf)))) (q (q (ReplayFast.packedGroup 6 0x3ec007837b027e040c05c80151812020a00bc3110012005c09f800e805700a417981710046017c09c80a301f600ec02183110056002438f801704ce09a409f81031f66003c266804f281a341c20a83ac8057010c011854f001a07dc0a7813329c605ca014c0230152028c000814f042a0004011813900860c44006804d00b604243ef8e7d00be10e41b1848d226e44e420a83950522083c42e821e8047010c188922f00ae012c00e800f042a02b40d680fc803b010c0b580890045003600683ef008638840e6809902d5003600e8043062200a4017809d001a01040b580a305be04e407f80390056048c05b805506f501060148099001b00a4017801d00860c440208047029205ac0068258808f1a74133814906c901060a08157271e099c13691de805f00740218311005e01040ce804d0212032c0074041805e00a400e805108fe010c2f381a705e6085401c816a805f00740148043013205ac051802f0073010c8eb91e9026605240f08089022900be01480d9003a010c18884e7027227dc096800f239201c4026809e8053007402183110a0a00c409084f524c2143c237801f0052040c07d8109005e00e2014c0310a0a048428880d70be6001404e8029007b00f4020845300e60aaa020c4fd017e00fc2288349011a1a4c15c8316807f02841aa841f06e6179c225403d88da0cec050833e807302ac012c2f302560092014c03109ea143c237801d005200be038804d019900a6021831106f5007600e82c900860c4416d8029175e0fbc71082c7057a0acc33e8099035e0382014c01d056e097c00e82c90062048400285f301ae0acc0698224803b00741a4845300860c4401c847d086e0c7c36884eb0052114404c8693092a044407080bd10be0cbc2038baf004605bc06d80408053007401c84531c420172013c311061a003c0268010803b010c01c8029003a041406c8099072e105440187d323fe009c040814506d20ee4607841a804f05bc01e401d8052009c01780430d4a06d4031801d02ae01b401f8047080a04ba023c0df02ae010c1888091008d00fe021803e8123056418689f700220244545404782ae010c13782790342236409d8559066a01ec023401d805e010c053801d02d5029e0998c75007f00fc053401d9c4200bc137801d0346376c407814b0441007602180ab003a029e07d817e805300e4021831102460a5c0708099014e1a94710810d0136018c083806d0232140c05882070052146406240e18086048c05e816f0e72101409980b7025d01ce12b82750bce1b446fe8284804f00e4021831100e6009a06cc1b1052101ce04e80ff020247e4015c0a31cfa1a94273805f0cfa00aa013c04300c606d4013808f00e60dea013c043020a388403181b5007203dc013402b8152017c24692ed16c61b4410f402781c2009c015940d01fe13746ed81d100ce05fa031c1050072036424f83ad0772018c08883ed175e483c45d841c80c7046c03140d9836a00e408281b9021a026c06c81bb0a5a046c18e41bb881613a41e5860106a6518498d8891063e09d206cc3cb0522087c1ae831f00d218042788c8110c6219c3e587d907f20ddc06c836107c506e62048379028a1f4c40183970522087c1ae86d1120906d601c8081024606d4148821f06ba33fc1d641b582460204082839710061f4c0a283b901124ae4031414585da30cc0348514820b00e4118823b09d204140408123083e144c1a991b4820b00e411d82ab063e1264118809906aa1b4416f88fb175e107c1b98105082a06bc8b38673028a05f2082c207005a07a408240398a0a00c4090800509ea0fbc2f980d7003e144401c80fb020602740da80d306aa144c20f8373036f179c41440d381421a4c1dc80d3050906d6229845106923b1c0464039836a114c2288469017e1a4c01c41b5934e0ee4003841e836705740a780108163016c05840e581ca00220d8c437000e08c20d6c2f309cd06ae2648076801b053c35d800c813f027c06641358c32381a011c135004506a630c881e816302c4011403f858a00fa035c06b0045046608c8022806310d4011401f8062008a00cc01900450076162801e802b007400a4067858a019a0d3c205002905ae0b58022834b0b140db400d801a008a072c0e50045047e08f80148183030401140df81be008a0d1c2c50359067e1629296833b2514011419b8c320d7a0ccce0300290656162852283270b14290418f8c32089a0c6c61909c1062e30c84ca831312d400a418585aa00520c0cc35002905fe0d3801482fb2edc00a41798c321d220bbc2c516a105d6a43801481fb03f400a4171a89600520b7d423004505b60ef801482d31b8400a41658dbe00520b1c2e10029057e32a802282bb193c011415b8c8a008a0acc63b0045055e2d6802282ab182c01141518cc6008a0a7c649004503ee07d8014829b095400a414b84c2005201ac6190069051e30c8292828b0b141734143864e005209fc25b002904de2f08202826b015ca8b813480db364c40780768023000c00881b900d904d6333813302d504be332802281c70d3c18280e2818b35f446c40a78d3a026202ac09f00aa050c05340b988ae0052021c043004500a61878487005202e2037c3ab08be0eba013c02701c101b60e9806f00d902c605880c5020d04b625c8014800b0014011412b84ea) (ReplayFast.packedGroup 6 0x11c13a84ab06d202fc03b80290086017c24487d70fa61f6434887c31056219c047807f06620134018816d05b5011e007802309e2035404e804700a2115420e4051801e0de405b4047801e008c059403b801e00741aa800d083e008c06a943d079602743f783728043003c00e803300420034044402181a200840bd8050804300ec023802108aa0152010c00f0da2008c24d801d06c602ac01087c1100a218c33983d700de519c8fa83ad0b060edc25489ac80ab003c20e806d02f60e1a023c00f077201b40148291036e02041424035801e026c061801b00aa011a019c033006900e6007804b06a900d600a800b01a20b7c054800f0046005402784550072016c2a780351f5100e6061809b00364cf40834033801e034400e8025001602240548023009e0fca012c4f5085601ca00ac03301ad003e00a800f0691005600a800f15e9005600a810f001e34b41f7800f14950056007811315e9003e002842f004a113c02780cb002a0cbc1f78baf016a03f421b808d1a3e003c06780c708a2039c34a867d00c5005602780cb004a113c0b8808d1a3e015c21b84f50126035401c809d08a21a5400a806b1101015e06880ea8073009422784f50126049c23e84690da20252012c025065e013c065922f02fa053405a8057049a09ba012c42f00e2126c06984f501aa02740278025052e02ec046847d00e61b4401c808b16c61144004867309521a7425291cf1359035627a8103009e032c07d40d381a204e2038c0d1014a04e2035c6730cfa4fec046404b809603640118099009e017689583410001012e025811300d6017424a807080bb006406a805d0096026404480d302e248bc25840d580ba01ae00c8099011248bc16f405d8226012e278801901be1e9c40291ef0046017436b804b0dd219cc50080d480bb13c400c80df0f4e2024418805d0132008c002808904fa013c035912b067e04b414682b1245e094a02ec05d01bf0014155405d800a008c00c84f10f4e2024418805d0bea00c400b405d8132006401184f1009e00c48c4919b00ba004c06183b881a713c400c87a7100a008ca2d407185e601c2066c08107110226044804f012e462202ac55b00aa4bf409e4003826a000a065c137000503160d480028183064400140bd83aa000a05cc4db000502de23c8002816714ec00140b18336000a056c461000502ae0a98002814f31a400140a3831e000a04fc4fb0005025e0c68002812b12f400140918c62000a047c3a90005020e07880028103240c001407f91e2000a03bc8d5000501ce0c5800280e310f4001406d88b6000a035c6370005019636a800280c73c4c0014061991a000a02fc83f0005017644a800280ab05e4001404f985e000a026d4e90005012e6828002808f4ac4001404390c2000a020c84f000500fe9168002807b48440014039a332000a01ac22d000500c61118002805f08bc001402b8bf2000a014c5f70005009e2f18002804b178400140238bbe000a00fc40d0005007620b80028033106400140178c66000a00ac5870005004e2fd8002802318d4001400d806a000a005c147000500160018c2f03f5000e001800b0a0a00c4090800507de17cc06b80c10d6612fc12e82f501b6043c5808db11615002e0218003001a004c04b82f50112004405180010016055c02d87df02c20d140cb4013801a010c18880cf01510036006801300060bd404b801105bd004e00680031636044c6b5400d8006003404b922f01510036021831100060034054804b0022003c17780fc801b010c188800305ea004409c80a30002002c02d87df009a0034084800f00be110427b80b302521162005c0430266002c00c401180ae085400e400d8bce0d8c07440038022003400f800300460144179817080230094006801f0046010c38f8015004e0044091815b02be01fc051805f0026005c1b18138802f000c03380a31e72005c8b991771f0e060c2a78b7503ba097a008c023003e003401280150e3e010c04780110e3e47a40ab80b701b2014409c85e70a72017a013c0150e3e010c39c80a30272017c8bd8363024603840a8820d011d005638f800300860c440998c090366018409c805f00ce0d8c00a812301c202dc02a4025801a007c0018023008605ac02882f302e20024072815d1afa0192006c01f0006003402185050062048427a92610be6035c047802501b603ec08180270012053c032402784ce06240b48165297201ac008c1ab0021007e0118043062200340148031024213d42f980d70a1e11ac00f80270012545c03b8039005e099c0c0802b034900e6021800d004600a401380310242001427a85f30a1e11ac004951700ee0f9400f807b01ae0c441368837020600ac27f8216805f010c00680230052009c0188121000a13d42f9850f08d60024a8b8077003e035c188802b04e609941b5809d01aa00fc228402b800a0f44282851109ea140407785d1033e055407d8103030a0274098803c804f00c427a850f08d6010c93085f3000a0484280831103ee1a840a78639284e009c01580f3005e138c0bb809504e2003c0b1804d055a20ea017c0ff030d00ae27a85010b8e0afc0768186804f13d4287846b0a02302409994b9004e03e415f4029808600a40b59517011204541f5812e80530224011805100520bcc0118043062200ac0268017002b)) (q (ReplayFast.packedGroup 5 0x1400183ef024e0082014c029001201f467e800a805b0294015c00b0053002408e800f0006009c02e4023801e047401391888037003c0018023003a006c8a483412241008e00280a5040e008c024802d0151008e04380088037002c27a80728013000c00780050036013c017802721c2007400c80a5000e35ac004809b23ae47a408b401b801e0014001801b0a0a0fbc09380070043043c538401b800a003c001801b00b6042c0108813003200bc872402180b6042c04c401b8006003c00e804f005e009c87040178682447a00ac10f000500361448002800b0014001c00d08aa005c001821f05d60e840068003024e005420d4017801e003400b809b003213a40018021176a20143e5809707be0f841b083c90796106c061801b00f603d2010c00d000611541d04017801e13a401f880500060bc4175802301560e842968baf0639005600780d5014a027405e400d802a14142888003801e003400180170042094c01485050a1a049c1f6809f019900a60078021000600340c980170652019c0564021801e00a400e802080530fbc0058089245d005e007800d0dba000c19584ab032a0fbc5d7800b06ba0d6c27480190916217c6f980890d2e00e495c8488801b005c13a802b07de03ec00b800d001600cc01484e68067003c00b802b07de0d7400c80fb23ee0d6c5da8803001a122434b80e300c20da403a800f00322ed4402848b09da217c9f284c10bea0f7409240178006005c172802b801e0034001832b01821b4400b8253034e0c848fa886310d2115440583890156029419480191769005e0078017009500a60648143023e162494481990546059a00bc50507de1432006c00f001a007400b800b011248bc007800306560adc1948253072e48040204017801e003400e800307de0cac15b80c104a600c4015801724de010200ac029001d0036006800f014a00a2006c00d014a0054010c1e9245d0056007800306560ca403683ec801b030c00780150016000c0068107011200640f48328801b003c04280af0b06140c04d800b001a006474c80790112006c7a3803523ae0164198400d801e0af41ae80a300561b44048882b23fe00f41484003801e000c352800d004200a602584e68043003c27a80a1287a4a0c13a828500ca07e2001c021014a008401980d1007202a40078003077201b41484003801e008c0058003080e00dc0448028806f04441d64029801e1b44278802301360f2c05c80a70b061f2442883db0dd20d8433986c3006d000e007800b02220eb400f80292312462c0fb80028043003c019801d004200ec00580c51e8e0374890403b801e126c00e80330076) (q (ReplayFast.packedGroup 4 0xec019804d024e00e2007c015009e009c0008003001a13d4004807302e2006c024800e801b00340688054801b003401680410025003e004808b004e00bc02780db21b50036014800c8017002c007801124f600a4009c0cf00a100460058054801f002c006c017008a002401f8805008601545d7801b004e003a005c00d00160094008400b8062002400e800a801b0fbc2828009003a001c00a802b004200e4041801300d21f643ab803a8017011c1bc801307e21f4c415804a8013009c027800d0012029400c808b0016008a00cc019003e00f2002c00500a5015600280a8801f02ac0074051800a204a026c077001d001e003800e80970134007404986c6003a023c3cb001d0116274800e808700144604041800a2652001c2ef000500be0178002804f009c007401f803e003a00ec01d001d006600c800e807b00146a2403b800a29d201cc00514a900de00289ca806b00145384033800a281a016c00514cd00ae18380028053044c001401b800a2c2200bc005162100460028afe8013030c001800500220294004807d010e03d402284cd02ea02a2004c00f000a004400480a516220064001804f005e02c48704011801e000c00e8009009e02c400b80008013003c00d858300120874016801d005217d4008883510160e5c003802b0043) (ReplayFast.packedGroup 0 0x4800b001a14141f78027009e0004001800f000a00dc0038035034e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35383 : (runProg 6 (evenMask 217) (s35383,get4 s35383 0) p35383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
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
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 53] [40] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h64 h70 h72 h78 h79 h90 h92 h94 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R Z7457 u94 94),(R u1 Z3 1)⟩,⟨Z1183,Z4997,Z1183,Z1183⟩,⟨Z2046,(R Z5664 u102 102),Z2046,Z2046⟩,⟨Z2807,(R Z6410 u92 92),Z2807,Z2807⟩⟩,⟨⟨(R u72 Z385 72),Z4096,(R Z7598 u94 94),(R u72 Z385 72)⟩,⟨Z1365,(R (R Z5200 u79 79) u102 102),Z1365,Z1365⟩,⟨(R u107 Z2238 107),(R Z5742 u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2968 u26 26),(R (R Z6598 u64 64) u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4514,Z7714,(R u78 (R u70 Z715 70) 78)⟩,⟨Z1577,(R (R Z5297 u79 79) u127 127),Z1577,Z1577⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5807,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3309,Z6818,Z3309,Z3309⟩⟩,⟨⟨Z1007,Z4680,Z7834,Z1007⟩,⟨(R u107 Z1815 107),(R (R Z5396 u102 102) u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,Z5980,Z2626,Z2626⟩,⟨Z3550,Z7149,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3799,Z7483,(R u1 Z100 1)⟩,⟨(R u22 Z1203 22),(R Z5013 u102 102),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R Z2075 u8 8),(R Z5683 u102 102),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2846,Z6440,Z2846,Z2846⟩⟩,⟨⟨Z474,(R Z4208 u79 79),Z7623,Z474⟩,⟨(R Z1410 u92 92),(R (R Z5234 u79 79) u127 127),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2270 107),Z5758,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3045 107),(R Z6688 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4566,(R (R Z7758 u64 64) u92 92),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1599,Z5328,Z1599,Z1599⟩,⟨(R u113 Z2508 113),(R Z5824 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3327,(R Z6849 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R Z1041 u92 92),(R Z4708 u127 127),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1852,(R Z5413 u126 126),Z1852,Z1852⟩,⟨Z2663,Z6118,Z2663,Z2663⟩,⟨Z3596,(R Z7228 u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3859,(R Z7527 u92 92),(R Z163 u8 8)⟩,⟨(R u72 Z1244 72),(R Z5029 u102 102),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5703 u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2871,Z6477,Z2871,Z2871⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4246 u79 79) u126 126),(R Z7652 u94 94),(R u43 Z522 43)⟩,⟨(R Z1437 u26 26),(R Z5263 u79 79),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u45 Z2309 45),Z5774,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3095,Z6752,Z3095,Z3095⟩⟩,⟨⟨Z967,(R Z4590 u102 102),(R (R Z7781 u64 64) u94 94),Z967⟩,⟨(R u16 Z1637 16),(R Z5362 u127 127),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2524 49),Z5843,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3388,Z6870,Z3388,Z3388⟩⟩,⟨⟨(R u22 Z1104 22),(R (R Z4929 u79 79) u102 102),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1886,Z5544,Z1886,Z1886⟩,⟨(R u49 Z2682 49),Z6218,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3653,(R Z7402 u94 94),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3881,(R Z7568 u92 92),(R u1 Z206 1)⟩,⟨Z1292,(R Z5046 u127 127),Z1292,Z1292⟩,⟨(R u43 Z2213 43),Z5720,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2889,(R Z6556 u92 92),Z2889,Z2889⟩⟩,⟨⟨Z593,Z4404,Z7674,Z593⟩,⟨Z1510,(R Z5279 u79 79),Z1510,Z1510⟩,⟨(R u109 Z2327 109),(R Z5790 u102 102),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3151 109),(R Z6796 u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z991,(R Z4628 u102 102),Z7801,Z991⟩,⟨Z1731,(R Z5380 u126 126),Z1731,Z1731⟩,⟨(R u113 Z2557 113),(R Z5861 u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3489,Z7091,Z3489,Z3489⟩⟩,⟨⟨Z1160,(R Z4950 u126 126),Z1160,Z1160⟩,⟨(R Z1967 u6 6),Z5572,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u22 Z2749 22),(R Z6346 u64 64),(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3696,Z7426,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R Z7467 u64 64),(R u65 Z25 65)⟩,⟨Z1188,(R Z5001 u127 127),Z1188,Z1188⟩,⟨Z2050,Z5668,Z2050,Z2050⟩,⟨Z2819,Z6418,Z2819,Z2819⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),Z4106,(R Z7602 u94 94),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1383,(R Z5204 u79 79),Z1383,Z1383⟩,⟨Z2242,(R Z5746 u127 127),Z2242,Z2242⟩,⟨(R u90 Z2987 90),Z6616,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u16 Z730 16),Z4532,(R (R Z7736 u92 92) u94 94),(R u16 Z730 16)⟩,⟨Z1581,(R (R Z5301 u79 79) u126 126),Z1581,Z1581⟩,⟨(R Z2456 u64 64),Z5811,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3313 u126 126) u127 127),Z6823,(R (R Z3313 u126 126) u127 127),(R (R Z3313 u126 126) u127 127)⟩⟩,⟨⟨Z1018,(R Z4690 u127 127),(R Z7839 u64 64),Z1018⟩,⟨(R u107 Z1828 107),(R Z5401 u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2646,(R Z5994 u94 94),Z2646,Z2646⟩,⟨Z3559,Z7155,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,Z7489,(R u65 Z116 65)⟩,⟨Z1210,Z5017,Z1210,Z1210⟩,⟨Z2083,Z5690,Z2083,Z2083⟩,⟨Z2853,Z6450,Z2853,Z2853⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4218 u79 79),Z7628,(R (R Z485 u14 14) u26 26)⟩,⟨Z1419,(R (R Z5250 u79 79) u102 102),Z1419,Z1419⟩,⟨(R u107 Z2274 107),(R Z5762 u102 102),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3073 u64 64),(R Z6697 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4571,(R Z7764 u92 92),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1619 u79 79),Z5333,(R Z1619 u79 79),(R Z1619 u79 79)⟩,⟨(R u113 Z2512 113),(R Z5828 u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3337,(R Z6853 u94 94),Z3337,Z3337⟩⟩,⟨⟨Z1068,(R Z4715 u126 126),Z1068,Z1068⟩,⟨Z1859,(R (R Z5417 u126 126) u127 127),Z1859,Z1859⟩,⟨Z2669,(R Z6132 u92 92),Z2669,Z2669⟩,⟨Z3617,(R Z7253 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3863,(R Z7534 u94 94),(R Z167 u8 8)⟩,⟨(R Z1249 u86 86),(R Z5033 u102 102),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2177,(R (R Z5707 u126 126) u127 127),Z2177,Z2177⟩,⟨Z2877,Z6486,Z2877,Z2877⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4252 u79 79) u127 127),(R Z7656 u94 94),(R u107 Z548 107)⟩,⟨Z1468,(R (R Z5267 u79 79) u127 127),Z1468,Z1468⟩,⟨(R u109 Z2313 109),(R Z5778 u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3102 u92 92),Z6779,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z971,Z4604,(R (R Z7786 u64 64) u94 94),Z971⟩,⟨Z1660,Z5367,Z1660,Z1660⟩,⟨(R u49 Z2528 49),Z5847,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3433,Z6874,Z3433,Z3433⟩⟩,⟨⟨(R u22 Z1113 22),(R Z4934 u79 79),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1890,Z5548,Z1890,Z1890⟩,⟨(R u113 Z2713 113),Z6302,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3671,(R Z7410 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z320,Z3885,Z7572,Z320⟩,⟨(R u90 Z1342 90),(R Z5050 u127 127),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2225 43),(R Z5725 u102 102),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u49 Z2898 49),(R Z6572 u94 94),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4420 u127 127),Z7679,(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1516 u94 94),(R (R Z5283 u79 79) u126 126),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2331 45),(R (R Z5794 u102 102) u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3179 u64 64),Z6802,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z995,(R Z4638 u102 102),Z7808,Z995⟩,⟨Z1754,Z5384,Z1754,Z1754⟩,⟨(R u49 Z2578 49),(R Z5865 u127 127),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3498,Z7103,Z3498,Z3498⟩⟩,⟨⟨Z1164,(R Z4971 u102 102),Z1164,Z1164⟩,⟨Z2006,Z5578,Z2006,Z2006⟩,⟨(R (R Z2781 u102 102) u126 126),Z6356,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,⟨Z3712,Z7430,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3767,(R Z7473 u64 64),(R u1 Z37 1)⟩,⟨Z1192,Z5005,Z1192,Z1192⟩,⟨Z2055,(R Z5672 u102 102),Z2055,Z2055⟩,⟨(R Z2835 u127 127),Z6428,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4113 u126 126),Z7612,(R u1 Z414 1)⟩,⟨Z1397,(R Z5223 u79 79),Z1397,Z1397⟩,⟨(R u43 Z2246 43),(R Z5750 u126 126),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2999,Z6638,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z784 16),(R Z4546 u126 126),(R Z7744 u92 92),(R u16 Z784 16)⟩,⟨Z1585,(R (R Z5305 u79 79) u126 126),Z1585,Z1585⟩,⟨(R Z2484 u80 80),(R (R Z5816 u126 126) u127 127),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3317,(R Z6828 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z1025,Z4700,Z7844,Z1025⟩,⟨Z1840,Z5405,Z1840,Z1840⟩,⟨Z2651,Z6006,Z2651,Z2651⟩,⟨Z3578,Z7167,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R Z7503 u94 94),(R u65 Z126 65)⟩,⟨Z1219,(R Z5021 u102 102),Z1219,Z1219⟩,⟨(R u72 Z2093 72),Z5695,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R Z2862 u64 64),(R Z6460 u94 94),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4228 u79 79),(R (R Z7643 u92 92) u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1423,(R Z5255 u79 79),Z1423,Z1423⟩,⟨(R u107 Z2278 107),(R (R Z5766 u102 102) u126 126),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3077 u64 64),Z6735,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u90 Z924 90),Z4578,(R Z7772 u94 94),(R u90 Z924 90)⟩,⟨(R (R Z1624 u79 79) u127 127),Z5353,(R (R Z1624 u79 79) u127 127),(R (R Z1624 u79 79) u127 127)⟩,⟨(R u113 Z2516 113),(R Z5832 u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3353,Z6858,Z3353,Z3353⟩⟩,⟨⟨(R (R Z1091 u69 69) u86 86),(R Z4728 u127 127),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨Z1864,(R Z5531 u127 127),Z1864,Z1864⟩,⟨Z2674,Z6148,Z2674,Z2674⟩,⟨Z3633,Z7274,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z175,Z3873,(R (R Z7538 u64 64) u94 94),Z175⟩,⟨(R Z1278 u26 26),Z5038,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2202,Z5711,Z2202,Z2202⟩,⟨Z2881,Z6518,Z2881,Z2881⟩⟩,⟨⟨Z565,Z4296,Z7660,Z565⟩,⟨Z1489,(R Z5271 u79 79),Z1489,Z1489⟩,⟨(R u109 Z2317 109),(R Z5782 u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3108 45),(R Z6784 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z982,Z4611,(R Z7791 u94 94),Z982⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5372 u127 127),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2549 113),Z5853,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3460,(R Z6880 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z1149,Z4940,Z1149,Z1149⟩,⟨(R (R Z1939 u69 69) u102 102),Z5556,(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨(R u113 Z2720 113),(R Z6316 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3677,Z7415,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u72 Z332 72),Z4074,(R Z7577 u64 64),(R u72 Z332 72)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R Z5054 u126 126),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u107 Z2229 107),(R Z5729 u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2942,(R Z6580 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z618,Z4488,Z7683,Z618⟩,⟨Z1523,(R (R Z5288 u79 79) u102 102),Z1523,Z1523⟩,⟨(R u45 Z2337 45),Z5798,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3184 u64 64),(R Z6809 u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z999,(R (R Z4648 u102 102) u127 127),Z7819,Z999⟩,⟨(R (R Z1780 u66 66) u102 102),(R Z5388 u126 126),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨(R u49 Z2591 49),(R Z5869 u126 126),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3506,(R Z7117 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z1175,Z4975,Z1175,Z1175⟩,⟨Z2017,Z5653,Z2017,Z2017⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),Z6372,(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩,⟨Z3718,(R Z7447 u92 92),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3793,(R Z7478 u64 64),(R u1 Z45 1)⟩,⟨Z1197,Z5009,Z1197,Z1197⟩,⟨Z2063,(R Z5679 u127 127),Z2063,Z2063⟩,⟨Z2840,Z6434,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z449 65),(R Z4118 u127 127),Z7618,(R u65 Z449 65)⟩,⟨Z1404,(R Z5229 u79 79),Z1404,Z1404⟩,⟨(R u43 Z2250 43),Z5754,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3028 107),(R Z6670 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z4558 u102 102),(R Z7752 u92 92),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1589,(R (R Z5309 u79 79) u127 127),Z1589,Z1589⟩,⟨(R u49 Z2496 49),(R Z5820 u102 102),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3323,(R Z6842 u92 92),Z3323,Z3323⟩⟩,⟨⟨(R Z1036 u92 92),(R Z4704 u126 126),Z7849,(R Z1036 u92 92)⟩,⟨Z1847,Z5409,Z1847,Z1847⟩,⟨Z2659,Z6014,Z2659,Z2659⟩,⟨Z3585,Z7215,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z139,Z3843,(R (R Z7522 u92 92) u94 94),Z139⟩,⟨Z1234,Z5025,Z1234,Z1234⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5699,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2867,Z6470,Z2867,Z2867⟩⟩,⟨⟨(R u90 Z501 90),(R Z4238 u79 79),(R Z7647 u92 92),(R u90 Z501 90)⟩,⟨Z1433,(R Z5259 u79 79),Z1433,Z1433⟩,⟨(R u45 Z2300 45),Z5770,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3083,Z6742,Z3083,Z3083⟩⟩,⟨⟨Z957,(R Z4583 u126 126),(R Z7777 u94 94),Z957⟩,⟨(R u16 Z1628 16),Z5357,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2520 113),(R (R Z5836 u102 102) u127 127),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3366,Z6865,Z3366,Z3366⟩⟩,⟨⟨(R u22 Z1097 22),(R Z4925 u79 79),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1876,Z5537,Z1876,Z1876⟩,⟨Z2678,Z6160,Z2678,Z2678⟩,⟨Z3641,(R Z7289 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3877,Z7557,(R u72 Z185 72)⟩,⟨(R u90 Z1284 90),Z5042,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2206,(R Z5715 u126 126),Z2206,Z2206⟩,⟨Z2885,(R Z6540 u92 92),Z2885,Z2885⟩⟩,⟨⟨(R u16 Z577 16),Z4384,Z7668,(R u16 Z577 16)⟩,⟨Z1505,(R (R Z5275 u79 79) u126 126),Z1505,Z1505⟩,⟨(R u109 Z2323 109),(R Z5786 u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3117 45),Z6789,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z986,(R Z4618 u127 127),(R (R Z7796 u64 64) u94 94),Z986⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5376,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2553 113),Z5857,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3465,Z7077,Z3465,Z3465⟩⟩,⟨⟨Z1156,Z4946,Z1156,Z1156⟩,⟨Z1955,(R Z5562 u102 102),Z1955,Z1955⟩,⟨Z2734,Z6334,Z2734,Z2734⟩,⟨Z3684,Z7420,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u79 79),Z4082,(R Z7591 u92 92),(R (R Z352 u69 69) u79 79)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R Z5196 u79 79),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u107 Z2234 107),Z5738,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2952,(R Z6586 u94 94),Z2952,Z2952⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4498,(R Z7690 u92 92),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1573,(R Z5292 u79 79),Z1573,Z1573⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5803,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3236 u64 64),Z6813,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1003,Z4664,Z7828,Z1003⟩,⟨(R u43 Z1789 43),(R Z5392 u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),Z5960,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3531,(R Z7139 u94 94),Z3531,Z3531⟩⟩,⟨⟨Z1179,Z4992,Z1179,Z1179⟩,⟨Z2022,Z5660,Z2022,Z2022⟩,⟨Z2796,Z6392,Z2796,Z2796⟩,⟨Z3733,(R Z7453 u94 94),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R Z7458 u94 94),(R u1 Z5 1)⟩,⟨Z1185,Z4998,Z1185,Z1185⟩,⟨Z2047,Z5665,Z2047,Z2047⟩,⟨Z2810,(R Z6412 u92 92),Z2810,Z2810⟩⟩,⟨⟨(R u72 Z386 72),Z4098,(R Z7599 u94 94),(R u72 Z386 72)⟩,⟨Z1368,(R Z5201 u79 79),Z1368,Z1368⟩,⟨(R u107 Z2239 107),Z5743,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2970 u26 26),(R (R Z6600 u64 64) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4516,(R (R Z7733 u92 92) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1578,(R Z5298 u79 79),Z1578,Z1578⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5808,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3310,(R Z6819 u92 92),Z3310,Z3310⟩⟩,⟨⟨Z1008,Z4682,(R Z7836 u64 64),Z1008⟩,⟨(R u107 Z1818 107),Z5398,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,Z5982,Z2628,Z2628⟩,⟨Z3551,Z7152,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3800,Z7484,(R u1 Z101 1)⟩,⟨(R u22 Z1205 22),Z5014,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2080,(R Z5684 u102 102),Z2080,Z2080⟩,⟨Z2847,Z6442,Z2847,Z2847⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4210 u79 79),Z7625,(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1411 u92 92),(R Z5247 u79 79),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2271 107),(R Z5759 u126 126),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3047 u127 127),Z6692,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4568,(R Z7759 u92 92),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1600,Z5329,Z1600,Z1600⟩,⟨(R u113 Z2509 113),(R Z5825 u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3328,(R Z6850 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z1042,Z4712,Z1042,Z1042⟩,⟨Z1853,(R Z5414 u127 127),Z1853,Z1853⟩,⟨Z2665,Z6120,Z2665,Z2665⟩,⟨Z3613,(R Z7229 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3860,(R (R Z7530 u64 64) u92 92),(R Z164 u8 8)⟩,⟨Z1245,(R Z5030 u102 102),Z1245,Z1245⟩,⟨Z2155,(R Z5704 u127 127),Z2155,Z2155⟩,⟨Z2873,Z6478,Z2873,Z2873⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4247 u79 79) u126 126),(R Z7653 u94 94),(R u43 Z531 43)⟩,⟨(R Z1439 u26 26),(R Z5264 u79 79),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u45 Z2310 45),Z5775,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3099,(R Z6755 u94 94),Z3099,Z3099⟩⟩,⟨⟨Z968,(R Z4592 u102 102),(R Z7782 u94 94),Z968⟩,⟨(R u16 Z1639 16),Z5363,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2525 49),Z5844,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3413,Z6871,Z3413,Z3413⟩⟩,⟨⟨(R u22 Z1106 22),(R Z4931 u79 79),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1887,Z5545,Z1887,Z1887⟩,⟨(R u49 Z2694 49),Z6296,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3654,Z7405,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z218 u6 6),Z3882,(R Z7569 u94 94),(R Z218 u6 6)⟩,⟨Z1293,Z5047,Z1293,Z1293⟩,⟨(R u43 Z2222 43),Z5722,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2890,(R Z6558 u92 92),Z2890,Z2890⟩⟩,⟨⟨Z606,Z4408,Z7675,Z606⟩,⟨(R Z1513 u94 94),(R Z5280 u79 79),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2328 109),(R Z5791 u102 102),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z6797 u94 94),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z992,(R Z4630 u102 102),Z7803,Z992⟩,⟨Z1742,(R Z5381 u127 127),Z1742,Z1742⟩,⟨(R u113 Z2558 113),(R (R Z5862 u126 126) u127 127),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3493,Z7092,Z3493,Z3493⟩⟩,⟨⟨Z1161,(R Z4951 u127 127),Z1161,Z1161⟩,⟨(R Z1968 u6 6),Z5574,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u22 Z2750 22),(R Z6348 u64 64),(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3707,Z7427,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,Z7468,(R u65 Z27 65)⟩,⟨Z1189,Z5002,Z1189,Z1189⟩,⟨Z2051,Z5669,Z2051,Z2051⟩,⟨Z2820,Z6420,Z2820,Z2820⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),Z4108,(R Z7603 u94 94),(R u72 (R u70 Z395 70) 72)⟩,⟨Z1384,(R Z5205 u79 79),Z1384,Z1384⟩,⟨(R u43 Z2243 43),Z5747,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u90 Z2988 90),Z6620,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u16 Z732 16),Z4534,(R (R Z7737 u92 92) u94 94),(R u16 Z732 16)⟩,⟨Z1582,(R (R Z5302 u79 79) u127 127),Z1582,Z1582⟩,⟨Z2478,(R Z5812 u126 126),Z2478,Z2478⟩,⟨(R (R Z3314 u126 126) u127 127),Z6824,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z1019,(R Z4692 u127 127),(R Z7841 u64 64),Z1019⟩,⟨Z1833,(R Z5402 u127 127),Z1833,Z1833⟩,⟨Z2647,(R Z5996 u94 94),Z2647,Z2647⟩,⟨Z3572,Z7158,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,(R Z7492 u94 94),(R u65 Z117 65)⟩,⟨(R u22 Z1212 22),Z5018,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u72 Z2084 72),(R Z5691 u126 126),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2856,(R Z6454 u92 92),Z2856,Z2856⟩⟩,⟨⟨(R u78 Z486 78),(R Z4220 u79 79),(R Z7629 u64 64),(R u78 Z486 78)⟩,⟨Z1420,(R Z5252 u79 79),Z1420,Z1420⟩,⟨(R u107 Z2275 107),(R Z5763 u102 102),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3074 u64 64),(R Z6698 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4572,(R (R Z7765 u64 64) u92 92),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1621 u79 79) u127 127),Z5335,(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨(R u113 Z2513 113),(R Z5829 u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3339,(R (R Z6855 u64 64) u94 94),Z3339,Z3339⟩⟩,⟨⟨Z1083,(R Z4716 u126 126),Z1083,Z1083⟩,⟨Z1860,Z5521,Z1860,Z1860⟩,⟨Z2671,(R Z6134 u94 94),Z2671,Z2671⟩,⟨Z3619,(R Z7258 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3864,(R Z7535 u94 94),(R u72 Z172 72)⟩,⟨Z1254,(R (R Z5034 u102 102) u126 126),Z1254,Z1254⟩,⟨Z2178,Z5708,Z2178,Z2178⟩,⟨Z2878,Z6488,Z2878,Z2878⟩⟩,⟨⟨(R u107 Z554 107),Z4286,(R Z7657 u94 94),(R u107 Z554 107)⟩,⟨Z1471,(R Z5268 u79 79),Z1471,Z1471⟩,⟨(R u109 Z2314 109),Z5779,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3103 u92 92),Z6780,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z979,Z4608,(R Z7787 u94 94),Z979⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z5368,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2529 49),(R Z5850 u126 126),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3434,Z6875,Z3434,Z3434⟩⟩,⟨⟨(R u22 (R Z1118 u6 6) 22),(R (R Z4935 u79 79) u126 126),(R u22 (R Z1118 u6 6) 22),(R u22 (R Z1118 u6 6) 22)⟩,⟨(R u45 Z1892 45),(R Z5549 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),Z6304,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3672,Z7411,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3886,Z7573,(R Z321 u8 8)⟩,⟨(R u90 Z1343 90),Z5051,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2226 107),(R Z5726 u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u49 Z2902 49),(R Z6574 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z615 u92 92),Z4474,Z7680,(R Z615 u92 92)⟩,⟨(R Z1517 u94 94),(R (R Z5284 u79 79) u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2332 45),(R (R Z5795 u102 102) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3180 u64 64),(R Z6805 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z996,(R Z4640 u102 102),(R Z7814 u64 64),Z996⟩,⟨Z1755,Z5385,Z1755,Z1755⟩,⟨(R u49 Z2579 49),(R Z5866 u126 126),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3500,Z7104,Z3500,Z3500⟩⟩,⟨⟨Z1166,Z4972,Z1166,Z1166⟩,⟨Z2008,(R Z5579 u126 126),Z2008,Z2008⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z6364 u92 92),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,⟨Z3713,(R Z7433 u64 64),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3771,Z7474,(R u1 Z38 1)⟩,⟨Z1193,Z5006,Z1193,Z1193⟩,⟨Z2057,Z5674,Z2057,Z2057⟩,⟨(R Z2837 u127 127),Z6430,(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4114 u126 126),Z7613,(R u65 Z434 65)⟩,⟨Z1398,(R Z5224 u79 79),Z1398,Z1398⟩,⟨(R u43 Z2247 43),(R Z5751 u127 127),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3005 43),Z6640,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4548 u126 126),(R Z7748 u92 92),(R u16 Z787 16)⟩,⟨Z1586,(R (R Z5306 u79 79) u127 127),Z1586,Z1586⟩,⟨(R Z2485 u80 80),(R Z5817 u102 102),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3318,Z6833,Z3318,Z3318⟩⟩,⟨⟨Z1027,(R Z4701 u126 126),(R Z7845 u64 64),Z1027⟩,⟨Z1841,(R Z5406 u126 126),Z1841,Z1841⟩,⟨Z2652,Z6007,Z2652,Z2652⟩,⟨Z3579,Z7168,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,Z7507,(R u65 Z127 65)⟩,⟨(R Z1226 u8 8),Z5022,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u72 Z2094 72),(R Z5696 u126 126),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R Z2864 u64 64),Z6464,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4230 u79 79),(R Z7644 u92 92),(R u78 Z492 78)⟩,⟨Z1430,(R (R Z5256 u79 79) u126 126),Z1430,Z1430⟩,⟨Z2294,(R (R Z5767 u102 102) u127 127),Z2294,Z2294⟩,⟨(R Z3078 u64 64),(R Z6739 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z4580,(R Z7773 u94 94),(R (R Z932 u66 66) u86 86)⟩,⟨Z1625,Z5354,Z1625,Z1625⟩,⟨(R u113 Z2517 113),(R (R Z5833 u102 102) u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3355,Z6859,Z3355,Z3355⟩⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R (R Z4732 u126 126) u127 127),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z1866,Z5532,Z1866,Z1866⟩,⟨Z2675,Z6152,Z2675,Z2675⟩,⟨Z3635,Z7279,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z176,Z3874,Z7539,Z176⟩,⟨(R Z1279 u26 26),Z5039,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2203,Z5712,Z2203,Z2203⟩,⟨Z2882,Z6520,Z2882,Z2882⟩⟩,⟨⟨Z567,Z4302,Z7661,Z567⟩,⟨Z1490,(R Z5272 u79 79),Z1490,Z1490⟩,⟨(R u109 Z2320 109),Z5783,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3111 45),Z6786,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z983,Z4612,(R Z7792 u94 94),Z983⟩,⟨(R (R Z1676 u80 80) u92 92),Z5373,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u113 Z2550 113),Z5854,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3462,(R Z6883 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z1151,Z4942,Z1151,Z1151⟩,⟨Z1944,(R Z5557 u126 126),Z1944,Z1944⟩,⟨(R u113 Z2725 113),Z6320,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3680,Z7417,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u72 Z333 72),Z4076,Z7584,(R u72 Z333 72)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R Z5055 u127 127),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u107 Z2230 107),(R (R Z5730 u102 102) u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2946,(R Z6582 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u45 Z631 45),Z4492,(R Z7684 u64 64),(R u45 Z631 45)⟩,⟨(R u22 Z1528 22),(R (R Z5289 u79 79) u102 102),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u109 Z2356 109),Z5799,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3232 u64 64),Z6810,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1000,Z4652,Z7823,Z1000⟩,⟨(R Z1781 u66 66),(R Z5389 u127 127),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R u113 Z2602 113),(R Z5870 u127 127),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3517,(R (R Z7128 u92 92) u94 94),Z3517,Z3517⟩⟩,⟨⟨Z1176,(R Z4977 u126 126),Z1176,Z1176⟩,⟨Z2018,(R Z5655 u102 102),Z2018,Z2018⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),Z6384,(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩,⟨Z3719,(R Z7448 u92 92),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3794,Z7479,Z88⟩,⟨Z1199,(R Z5010 u126 126),Z1199,Z1199⟩,⟨Z2066,(R Z5680 u102 102),Z2066,Z2066⟩,⟨Z2841,Z6435,Z2841,Z2841⟩⟩,⟨⟨Z455,(R Z4120 u127 127),Z7619,Z455⟩,⟨(R Z1407 u92 92),(R Z5230 u79 79),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2251 43),Z5755,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3033 107),Z6674,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R Z4560 u102 102),(R (R Z7753 u64 64) u92 92),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1590,(R (R Z5310 u79 79) u126 126),Z1590,Z1590⟩,⟨(R u49 Z2505 49),(R (R Z5821 u102 102) u126 126),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3324,(R Z6843 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R Z1037 u92 92),(R Z4705 u127 127),(R Z7850 u64 64),(R Z1037 u92 92)⟩,⟨Z1849,(R Z5410 u126 126),Z1849,Z1849⟩,⟨Z2660,Z6016,Z2660,Z2660⟩,⟨Z3586,(R Z7217 u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z141,Z3847,(R Z7524 u92 92),Z141⟩,⟨(R u72 Z1235 72),Z5026,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5700 u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2868,Z6472,Z2868,Z2868⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4240 u79 79),(R Z7648 u92 92),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1434 u26 26),(R (R Z5260 u79 79) u102 102),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u45 Z2301 45),Z5771,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3089,Z6743,Z3089,Z3089⟩⟩,⟨⟨Z958,(R Z4584 u126 126),(R Z7778 u94 94),Z958⟩,⟨Z1630,Z5358,Z1630,Z1630⟩,⟨(R u113 Z2521 113),(R (R (R Z5837 u102 102) u126 126) u127 127),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3382,Z6866,Z3382,Z3382⟩⟩,⟨⟨(R u22 Z1099 22),(R Z4926 u79 79),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1879,Z5538,Z1879,Z1879⟩,⟨Z2679,(R Z6168 u64 64),Z2679,Z2679⟩,⟨Z3644,Z7398,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3878,Z7561,(R u72 Z186 72)⟩,⟨(R u90 Z1286 90),Z5043,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2210 43),(R Z5716 u127 127),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2886,(R Z6552 u92 92),Z2886,Z2886⟩⟩,⟨⟨Z579,Z4388,Z7669,Z579⟩,⟨Z1506,(R (R Z5276 u79 79) u127 127),Z1506,Z1506⟩,⟨(R u109 Z2324 109),(R Z5787 u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3119 45),(R Z6792 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z988,(R Z4620 u127 127),Z7797,Z988⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5377,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),(R Z5858 u126 126),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3467,Z7078,Z3467,Z3467⟩⟩,⟨⟨Z1157,Z4947,Z1157,Z1157⟩,⟨Z1964,(R Z5563 u102 102),Z1964,Z1964⟩,⟨(R u22 Z2744 22),Z6336,(R u22 Z2744 22),(R u22 Z2744 22)⟩,⟨Z3686,(R Z7422 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),Z4084,(R Z7593 u92 92),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1360,(R Z5197 u79 79),Z1360,Z1360⟩,⟨(R u107 Z2235 107),Z5739,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2957,(R Z6588 u94 94),Z2957,Z2957⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4500,(R Z7693 u92 92),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1574,(R Z5294 u79 79),Z1574,Z1574⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5804,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3237,Z6814,Z3237,Z3237⟩⟩,⟨⟨Z1004,(R Z4668 u126 126),(R Z7829 u64 64),Z1004⟩,⟨(R u43 Z1792 43),(R Z5393 u102 102),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2614 113),Z5972,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3533,(R Z7141 u94 94),Z3533,Z3533⟩⟩,⟨⟨Z1180,Z4993,Z1180,Z1180⟩,⟨Z2035,(R Z5661 u126 126),Z2035,Z2035⟩,⟨Z2797,Z6402,Z2797,Z2797⟩,⟨Z3735,(R Z7454 u94 94),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R (R Z7460 u64 64) u94 94),(R u1 Z9 1)⟩,⟨Z1186,Z4999,Z1186,Z1186⟩,⟨Z2048,Z5666,Z2048,Z2048⟩,⟨Z2813,(R Z6414 u94 94),Z2813,Z2813⟩⟩,⟨⟨(R u72 Z389 72),Z4100,(R Z7600 u94 94),(R u72 Z389 72)⟩,⟨Z1369,(R Z5202 u79 79),Z1369,Z1369⟩,⟨(R u107 Z2240 107),Z5744,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2972 u26 26),Z6608,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u16 Z727 16),Z4520,(R (R Z7734 u92 92) u94 94),(R u16 Z727 16)⟩,⟨Z1579,(R Z5299 u79 79),Z1579,Z1579⟩,⟨Z2435,(R Z5809 u126 126),Z2435,Z2435⟩,⟨(R (R Z3311 u126 126) u127 127),(R Z6820 u94 94),(R (R Z3311 u126 126) u127 127),(R (R Z3311 u126 126) u127 127)⟩⟩,⟨⟨Z1009,Z4684,Z7837,Z1009⟩,⟨(R u107 Z1819 107),Z5399,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2637,Z5984,Z2637,Z2637⟩,⟨Z3553,Z7153,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3818,(R Z7485 u64 64),(R u1 Z104 1)⟩,⟨Z1206,Z5015,Z1206,Z1206⟩,⟨Z2081,(R (R Z5685 u102 102) u126 126),Z2081,Z2081⟩,⟨Z2850,(R Z6446 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R Z483 u26 26),(R Z4212 u79 79),(R Z7626 u64 64),(R Z483 u26 26)⟩,⟨Z1412,(R Z5248 u79 79),Z1412,Z1412⟩,⟨(R u107 Z2272 107),(R Z5760 u127 127),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3052,Z6694,Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4569,(R (R Z7762 u64 64) u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1603,Z5330,Z1603,Z1603⟩,⟨(R u113 Z2510 113),(R (R Z5826 u102 102) u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3333,(R Z6851 u94 94),Z3333,Z3333⟩⟩,⟨⟨(R u22 Z1044 22),(R Z4713 u126 126),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1856,(R Z5415 u126 126),Z1856,Z1856⟩,⟨Z2666,Z6122,Z2666,Z2666⟩,⟨Z3614,Z7234,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z165,Z3861,(R Z7532 u94 94),Z165⟩,⟨(R u72 Z1246 72),(R Z5031 u102 102),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2175,(R Z5705 u126 126),Z2175,Z2175⟩,⟨Z2874,Z6480,Z2874,Z2874⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4248 u79 79) u126 126),(R Z7654 u94 94),(R u107 Z542 107)⟩,⟨Z1466,(R Z5265 u79 79),Z1466,Z1466⟩,⟨(R u45 Z2311 45),Z5776,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3100 u92 92),Z6758,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z969,Z4596,(R Z7783 u94 94),Z969⟩,⟨(R u16 Z1642 16),Z5364,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2526 49),(R Z5845 u126 126),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3418,Z6872,Z3418,Z3418⟩⟩,⟨⟨(R u22 Z1108 22),(R Z4932 u79 79),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1888,Z5546,Z1888,Z1888⟩,⟨(R u113 Z2708 113),Z6298,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3656,Z7406,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z300,Z3883,Z7570,Z300⟩,⟨Z1306,Z5048,Z1306,Z1306⟩,⟨(R u43 Z2223 43),(R Z5723 u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2891,(R Z6560 u92 92),Z2891,Z2891⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4412,(R Z7677 u64 64),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1514 u94 94),(R Z5281 u79 79),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2329,(R Z5792 u102 102),Z2329,Z2329⟩,⟨Z3165,Z6800,Z3165,Z3165⟩⟩,⟨⟨Z993,(R Z4632 u102 102),Z7804,Z993⟩,⟨Z1748,(R Z5382 u102 102),Z1748,Z1748⟩,⟨Z2575,Z5863,Z2575,Z2575⟩,⟨Z3495,Z7095,Z3495,Z3495⟩⟩,⟨⟨Z1162,Z4969,Z1162,Z1162⟩,⟨(R Z1969 u6 6),(R Z5575 u126 126),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u22 Z2752 22),Z6350,(R u22 Z2752 22),(R u22 Z2752 22)⟩,⟨Z3708,Z7428,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,Z7469,(R u65 Z32 65)⟩,⟨Z1190,Z5003,Z1190,Z1190⟩,⟨Z2052,(R Z5670 u126 126),Z2052,Z2052⟩,⟨Z2823,Z6422,Z2823,Z2823⟩⟩,⟨⟨(R u72 Z398 72),Z4110,(R (R Z7604 u64 64) u94 94),(R u72 Z398 72)⟩,⟨Z1385,(R (R Z5206 u79 79) u126 126),Z1385,Z1385⟩,⟨(R u43 Z2244 43),(R Z5748 u126 126),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u90 Z2992 90),(R Z6628 u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z750,Z4536,(R (R Z7738 u92 92) u94 94),Z750⟩,⟨Z1583,(R Z5303 u79 79),Z1583,Z1583⟩,⟨Z2482,(R Z5814 u126 126),Z2482,Z2482⟩,⟨(R Z3315 u127 127),Z6825,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z1021,Z4696,(R Z7842 u64 64),Z1021⟩,⟨Z1837,Z5403,Z1837,Z1837⟩,⟨Z2648,Z6000,Z2648,Z2648⟩,⟨Z3574,Z7159,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3827,Z7497,(R u65 Z118 65)⟩,⟨(R u22 Z1214 22),(R Z5019 u126 126),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u72 Z2085 72),Z5693,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2859,(R Z6456 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4222 u79 79) u102 102),(R Z7632 u64 64),(R u90 Z488 90)⟩,⟨Z1421,(R Z5253 u79 79),Z1421,Z1421⟩,⟨(R u107 Z2276 107),(R Z5764 u102 102),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3075 u64 64),(R Z6700 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z883,Z4574,(R Z7769 u94 94),Z883⟩,⟨(R (R Z1622 u79 79) u127 127),Z5336,(R (R Z1622 u79 79) u127 127),(R (R Z1622 u79 79) u127 127)⟩,⟨(R u113 Z2514 113),(R (R Z5830 u102 102) u126 126),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3351,Z6856,Z3351,Z3351⟩⟩,⟨⟨(R (R Z1089 u69 69) u86 86),(R Z4720 u127 127),(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨Z1862,Z5522,Z1862,Z1862⟩,⟨Z2672,(R Z6136 u94 94),Z2672,Z2672⟩,⟨Z3620,(R Z7261 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3866,(R Z7536 u94 94),(R u72 Z173 72)⟩,⟨(R Z1275 u26 26),(R (R Z5035 u102 102) u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2179,(R Z5709 u102 102),Z2179,Z2179⟩,⟨Z2879,(R Z6492 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u107 Z558 107),Z4288,(R Z7658 u94 94),(R u107 Z558 107)⟩,⟨Z1475,(R (R Z5269 u79 79) u102 102),Z1475,Z1475⟩,⟨(R u109 Z2315 109),Z5780,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3104 u92 92),Z6781,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z980,Z4609,(R Z7788 u94 94),Z980⟩,⟨(R (R Z1673 u92 92) u94 94),Z5370,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u49 Z2530 49),(R Z5851 u127 127),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3437,(R Z6877 u64 64),Z3437,Z3437⟩⟩,⟨⟨(R u22 (R Z1121 u6 6) 22),(R (R Z4936 u79 79) u127 127),(R u22 (R Z1121 u6 6) 22),(R u22 (R Z1121 u6 6) 22)⟩,⟨(R u45 Z1898 45),(R Z5550 u127 127),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2718 113),(R Z6312 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3674,(R Z7413 u92 92),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z4056 u79 79),Z7574,(R Z323 u8 8)⟩,⟨(R u90 Z1353 90),(R Z5052 u126 126),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2227 107),(R Z5727 u102 102),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2928 113),(R Z6576 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4476,(R Z7681 u64 64),(R (R Z616 u80 80) u92 92)⟩,⟨Z1518,(R (R Z5286 u79 79) u102 102),Z1518,Z1518⟩,⟨(R u45 Z2334 45),Z5796,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3181 u64 64),Z6806,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z997,(R (R Z4642 u102 102) u126 126),(R Z7816 u64 64),Z997⟩,⟨Z1756,Z5386,Z1756,Z1756⟩,⟨(R u49 Z2587 49),(R Z5867 u127 127),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3503,(R Z7109 u94 94),Z3503,Z3503⟩⟩,⟨⟨Z1167,Z4973,Z1167,Z1167⟩,⟨Z2012,(R Z5580 u127 127),Z2012,Z2012⟩,⟨(R (R Z2783 u86 86) u102 102),(R Z6366 u94 94),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,⟨Z3715,(R (R Z7444 u92 92) u94 94),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3773,Z7475,(R u1 Z39 1)⟩,⟨Z1194,Z5007,Z1194,Z1194⟩,⟨Z2060,Z5677,Z2060,Z2060⟩,⟨(R Z2838 u127 127),Z6432,(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4115 u126 126),Z7614,(R u65 Z440 65)⟩,⟨Z1399,(R Z5225 u79 79),Z1399,Z1399⟩,⟨(R u43 Z2248 43),(R (R Z5752 u126 126) u127 127),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3009 43),Z6658,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4552 u127 127),(R Z7749 u92 92),(R u16 Z796 16)⟩,⟨Z1587,(R Z5307 u79 79),Z1587,Z1587⟩,⟨(R Z2486 u80 80),(R Z5818 u102 102),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3319,(R (R Z6839 u92 92) u94 94),Z3319,Z3319⟩⟩,⟨⟨Z1028,(R Z4702 u126 126),Z7846,Z1028⟩,⟨Z1843,(R Z5407 u127 127),Z1843,Z1843⟩,⟨Z2653,Z6008,Z2653,Z2653⟩,⟨Z3581,(R Z7169 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,Z7508,(R u65 Z128 65)⟩,⟨Z1232,Z5023,Z1232,Z1232⟩,⟨(R u72 Z2095 72),(R Z5697 u127 127),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R Z2865 u64 64),Z6466,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4232 u79 79),(R Z7645 u92 92),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1431,(R (R Z5257 u79 79) u127 127),Z1431,Z1431⟩,⟨(R u45 Z2297 45),Z5768,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3079,Z6740,Z3079,Z3079⟩⟩,⟨⟨Z936,(R Z4581 u126 126),(R (R Z7775 u64 64) u94 94),Z936⟩,⟨Z1626,(R Z5355 u102 102),Z1626,Z1626⟩,⟨(R u113 Z2518 113),(R (R Z5834 u102 102) u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3357,Z6860,Z3357,Z3357⟩⟩,⟨⟨(R Z1094 u69 69),(R Z4921 u79 79),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z1867,Z5535,Z1867,Z1867⟩,⟨Z2676,Z6154,Z2676,Z2676⟩,⟨Z3637,Z7283,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z177,Z3875,Z7548,Z177⟩,⟨(R u90 Z1281 90),(R Z5040 u126 126),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2204,Z5713,Z2204,Z2204⟩,⟨Z2883,(R (R Z6534 u92 92) u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u16 Z570 16),Z4304,Z7663,(R u16 Z570 16)⟩,⟨Z1492,(R Z5273 u79 79),Z1492,Z1492⟩,⟨(R u109 Z2321 109),(R Z5784 u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3113 45),Z6787,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z984,(R Z4614 u126 126),(R (R Z7793 u64 64) u94 94),Z984⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R Z5374 u102 102),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2551 113),(R Z5855 u126 126),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3463,Z7069,Z3463,Z3463⟩⟩,⟨⟨Z1154,Z4943,Z1154,Z1154⟩,⟨Z1946,(R Z5560 u102 102),Z1946,Z1946⟩,⟨(R u113 Z2726 113),Z6328,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3682,Z7418,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u72 Z336 72),Z4078,(R (R Z7588 u92 92) u94 94),(R u72 Z336 72)⟩,⟨(R (R u90 Z1357 90) u92 92),(R (R Z5056 u126 126) u127 127),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u107 Z2232 107),Z5732,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2947,(R Z6584 u94 94),Z2947,Z2947⟩⟩,⟨⟨(R u45 Z633 45),Z4494,(R Z7686 u64 64),(R u45 Z633 45)⟩,⟨(R u22 Z1534 22),(R (R (R Z5290 u79 79) u102 102) u126 126),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5800 u126 126),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3234 u64 64),Z6811,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1001,Z4656,Z7824,Z1001⟩,⟨(R (R Z1782 u66 66) u102 102),(R Z5390 u102 102),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨(R u113 Z2604 113),(R (R Z5871 u126 126) u127 127),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3519,(R Z7133 u92 92),Z3519,Z3519⟩⟩,⟨⟨Z1177,(R Z4978 u127 127),Z1177,Z1177⟩,⟨Z2020,Z5657,Z2020,Z2020⟩,⟨Z2787,Z6386,Z2787,Z2787⟩,⟨Z3721,(R Z7449 u92 92),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3795,Z7480,(R u1 Z89 1)⟩,⟨Z1201,(R Z5011 u127 127),Z1201,Z1201⟩,⟨(R Z2072 u8 8),(R Z5681 u102 102),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2843,Z6436,Z2843,Z2843⟩⟩,⟨⟨Z459,(R Z4200 u79 79),Z7620,Z459⟩,⟨(R Z1408 u92 92),(R Z5231 u79 79),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2252 43),Z5756,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3035 107),Z6676,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4562,(R Z7754 u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1591,(R (R Z5311 u79 79) u127 127),Z1591,Z1591⟩,⟨(R u113 Z2506 113),(R (R Z5822 u102 102) u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3325,(R Z6844 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z1038,(R Z4706 u127 127),(R Z7851 u64 64),Z1038⟩,⟨Z1850,(R Z5411 u127 127),Z1850,Z1850⟩,⟨Z2661,(R Z6028 u64 64),Z2661,Z2661⟩,⟨Z3589,(R Z7218 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z161,Z3854,(R Z7525 u92 92),Z161⟩,⟨Z1236,(R Z5027 u126 126),Z1236,Z1236⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5701 u127 127),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2869,Z6474,Z2869,Z2869⟩⟩,⟨⟨Z512,(R Z4242 u79 79),(R Z7649 u92 92),Z512⟩,⟨(R Z1435 u26 26),(R Z5261 u79 79),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2306 45),(R Z5772 u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3090,Z6745,Z3090,Z3090⟩⟩,⟨⟨Z959,(R Z4586 u127 127),(R Z7779 u94 94),Z959⟩,⟨(R u16 Z1631 16),Z5360,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2522,Z5840,Z2522,Z2522⟩,⟨Z3385,(R Z6868 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u22 Z1100 22),(R Z4927 u79 79),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1884,(R Z5541 u127 127),Z1884,Z1884⟩,⟨Z2680,Z6182,Z2680,Z2680⟩,⟨Z3649,Z7399,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z187,Z3879,Z7562,Z187⟩,⟨(R u90 Z1287 90),Z5044,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2211 43),(R Z5717 u102 102),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2887,(R Z6553 u92 92),Z2887,Z2887⟩⟩,⟨⟨(R u16 Z582 16),(R Z4392 u102 102),(R Z7672 u64 64),(R u16 Z582 16)⟩,⟨Z1507,(R (R Z5277 u79 79) u102 102),Z1507,Z1507⟩,⟨(R u109 Z2325 109),(R (R Z5788 u126 126) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3121 45),Z6793,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z989,(R Z4624 u102 102),Z7798,Z989⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5378,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),(R Z5859 u127 127),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3472,(R Z7081 u64 64),Z3472,Z3472⟩⟩,⟨⟨Z1158,Z4948,Z1158,Z1158⟩,⟨(R Z1965 u6 6),(R (R Z5565 u102 102) u127 127),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u22 Z2747 22),Z6340,(R u22 Z2747 22),(R u22 Z2747 22)⟩,⟨Z3690,(R Z7424 u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),Z4088,(R (R Z7596 u64 64) u92 92),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1361,(R Z5198 u79 79),Z1361,Z1361⟩,⟨(R u107 Z2236 107),Z5740,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2958,(R Z6592 u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u109 Z663 109),(R Z4508 u126 126),(R Z7701 u94 94),(R u109 Z663 109)⟩,⟨Z1575,(R Z5295 u79 79),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5805 u126 126),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3307,Z6815,Z3307,Z3307⟩⟩,⟨⟨Z1005,(R Z4672 u127 127),(R Z7832 u64 64),Z1005⟩,⟨(R u43 Z1793 43),(R Z5394 u102 102),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2616 113),Z5976,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3545,(R Z7142 u94 94),Z3545,Z3545⟩⟩,⟨⟨Z1181,(R Z4994 u102 102),Z1181,Z1181⟩,⟨Z2043,(R Z5662 u127 127),Z2043,Z2043⟩,⟨Z2805,Z6404,Z2805,Z2805⟩,⟨Z3737,(R Z7455 u94 94),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3760,Z7464,(R u1 Z18 1)⟩,⟨Z1187,(R Z5000 u126 126),Z1187,Z1187⟩,⟨Z2049,Z5667,Z2049,Z2049⟩,⟨Z2817,(R Z6416 u94 94),Z2817,Z2817⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),Z4104,(R Z7601 u94 94),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1371,(R Z5203 u79 79),Z1371,Z1371⟩,⟨(R u107 Z2241 107),(R Z5745 u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2976 90),Z6612,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4524 u102 102),(R (R Z7735 u92 92) u94 94),(R u16 Z729 16)⟩,⟨Z1580,(R Z5300 u79 79),Z1580,Z1580⟩,⟨(R u16 Z2453 16),(R Z5810 u127 127),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨(R (R Z3312 u126 126) u127 127),Z6822,(R (R Z3312 u126 126) u127 127),(R (R Z3312 u126 126) u127 127)⟩⟩,⟨⟨Z1016,(R Z4688 u126 126),Z7838,Z1016⟩,⟨(R u107 Z1827 107),Z5400,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2645,(R Z5992 u92 92),Z2645,Z2645⟩,⟨Z3555,Z7154,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R Z7487 u64 64),(R u65 Z115 65)⟩,⟨Z1208,Z5016,Z1208,Z1208⟩,⟨(R u72 Z2082 72),(R (R Z5686 u102 102) u127 127),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2852,(R Z6448 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4216 u79 79),Z7627,(R (R Z484 u14 14) u26 26)⟩,⟨Z1418,(R Z5249 u79 79),Z1418,Z1418⟩,⟨(R u107 Z2273 107),(R Z5761 u102 102),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3067,Z6696,Z3067,Z3067⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4570,(R Z7763 u92 92),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1609,(R Z5332 u102 102),Z1609,Z1609⟩,⟨(R u113 Z2511 113),(R (R Z5827 u102 102) u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3335,(R Z6852 u94 94),Z3335,Z3335⟩⟩,⟨⟨(R u22 Z1051 22),(R Z4714 u126 126),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1858,(R Z5416 u127 127),Z1858,Z1858⟩,⟨Z2667,Z6124,Z2667,Z2667⟩,⟨Z3616,(R (R Z7248 u92 92) u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3862,(R Z7533 u94 94),(R Z166 u8 8)⟩,⟨(R u72 Z1247 72),(R Z5032 u102 102),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2176,(R Z5706 u127 127),Z2176,Z2176⟩,⟨Z2875,Z6484,Z2875,Z2875⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4250 u79 79) u127 127),(R Z7655 u94 94),(R u107 Z547 107)⟩,⟨Z1467,(R (R Z5266 u79 79) u126 126),Z1467,Z1467⟩,⟨(R u45 Z2312 45),(R Z5777 u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3101 u92 92),Z6760,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z970,Z4600,(R Z7784 u94 94),Z970⟩,⟨(R Z1647 u64 64),(R Z5365 u102 102),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2527 49),(R Z5846 u127 127),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3432,(R Z6873 u64 64),Z3432,Z3432⟩⟩,⟨⟨(R u22 Z1110 22),(R Z4933 u79 79),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1889,Z5547,Z1889,Z1889⟩,⟨(R u113 Z2712 113),Z6300,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3658,Z7407,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z317,Z3884,Z7571,Z317⟩,⟨(R u90 Z1341 90),(R Z5049 u126 126),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2224 43),(R Z5724 u127 127),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2892,(R (R Z6568 u64 64) u92 92),Z2892,Z2892⟩⟩,⟨⟨(R Z613 u80 80),(R Z4416 u126 126),Z7678,(R Z613 u80 80)⟩,⟨(R Z1515 u94 94),(R Z5282 u79 79),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2330 45),(R Z5793 u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3176,Z6801,Z3176,Z3176⟩⟩,⟨⟨Z994,(R Z4636 u102 102),(R Z7807 u64 64),Z994⟩,⟨Z1749,Z5383,Z1749,Z1749⟩,⟨(R u49 Z2576 49),(R Z5864 u126 126),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3496,(R Z7098 u94 94),Z3496,Z3496⟩⟩,⟨⟨Z1163,Z4970,Z1163,Z1163⟩,⟨Z1996,Z5577,Z1996,Z1996⟩,⟨(R u22 Z2754 22),Z6354,(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3710,Z7429,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3765,Z7470,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1191,(R Z5004 u102 102),Z1191,Z1191⟩,⟨Z2054,(R Z5671 u127 127),Z2054,Z2054⟩,⟨(R Z2834 u127 127),Z6426,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4112,Z7608,(R (R u72 Z404 72) u80 80)⟩,⟨Z1386,(R (R Z5207 u79 79) u127 127),Z1386,Z1386⟩,⟨(R u43 Z2245 43),(R Z5749 u127 127),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2993 u126 126),Z6637,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u16 Z783 16),Z4540,(R (R (R Z7740 u64 64) u92 92) u94 94),(R u16 Z783 16)⟩,⟨Z1584,(R Z5304 u79 79),Z1584,Z1584⟩,⟨(R Z2483 u80 80),(R Z5815 u127 127),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R Z3316 u126 126),Z6826,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨Z1022,Z4698,Z7843,Z1022⟩,⟨Z1838,Z5404,Z1838,Z1838⟩,⟨Z2650,Z6005,Z2650,Z2650⟩,⟨Z3575,Z7164,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3828,(R Z7502 u92 92),(R u65 Z125 65)⟩,⟨(R u22 Z1216 22),(R Z5020 u127 127),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2092,Z5694,Z2092,Z2092⟩,⟨(R Z2861 u64 64),(R Z6458 u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z489,(R (R Z4224 u79 79) u102 102),(R Z7634 u94 94),Z489⟩,⟨Z1422,(R Z5254 u79 79),Z1422,Z1422⟩,⟨(R u107 Z2277 107),(R Z5765 u102 102),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3076,(R Z6712 u64 64),Z3076,Z3076⟩⟩,⟨⟨(R Z907 u26 26),Z4576,(R Z7770 u94 94),(R Z907 u26 26)⟩,⟨(R (R Z1623 u79 79) u127 127),(R Z5339 u127 127),(R (R Z1623 u79 79) u127 127),(R (R Z1623 u79 79) u127 127)⟩,⟨(R u113 Z2515 113),(R (R Z5831 u102 102) u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3352,Z6857,Z3352,Z3352⟩⟩,⟨⟨(R Z1090 u86 86),(R Z4724 u126 126),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1863,Z5526,Z1863,Z1863⟩,⟨Z2673,Z6140,Z2673,Z2673⟩,⟨Z3632,(R (R Z7264 u64 64) u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3868,(R Z7537 u94 94),(R u72 Z174 72)⟩,⟨(R Z1276 u26 26),Z5036,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2201,Z5710,Z2201,Z2201⟩,⟨Z2880,(R Z6498 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R Z559 u79 79),Z4294,(R (R Z7659 u64 64) u94 94),(R Z559 u79 79)⟩,⟨Z1477,(R Z5270 u79 79),Z1477,Z1477⟩,⟨(R u109 Z2316 109),(R Z5781 u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3105,(R Z6783 u92 92),Z3105,Z3105⟩⟩,⟨⟨Z981,Z4610,(R (R Z7790 u64 64) u94 94),Z981⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R Z5371 u126 126),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2532 49),(R (R Z5852 u126 126) u127 127),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3439,Z6879,Z3439,Z3439⟩⟩,⟨⟨Z1148,Z4938,Z1148,Z1148⟩,⟨(R u45 Z1899 45),Z5552,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2719 113),(R Z6314 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3675,(R Z7414 u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z325 u8 8),Z4068,Z7576,(R Z325 u8 8)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R Z5053 u127 127),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u107 Z2228 107),(R Z5728 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2937 113),(R Z6578 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4484 u102 102),Z7682,(R (R Z617 u80 80) u92 92)⟩,⟨(R u22 Z1521 22),(R (R Z5287 u79 79) u102 102),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2335 45),Z5797,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3182 u64 64),(R Z6808 u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z998,(R (R Z4644 u102 102) u126 126),Z7818,Z998⟩,⟨(R (R Z1779 u66 66) u102 102),Z5387,(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨(R u49 Z2588 49),(R (R Z5868 u126 126) u127 127),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3505,Z7114,Z3505,Z3505⟩⟩,⟨⟨Z1168,Z4974,Z1168,Z1168⟩,⟨Z2015,(R Z5585 u127 127),Z2015,Z2015⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),(R Z6368 u94 94),(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩,⟨Z3716,(R Z7445 u92 92),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3774,Z7476,(R u1 Z44 1)⟩,⟨Z1195,Z5008,Z1195,Z1195⟩,⟨Z2061,(R Z5678 u126 126),Z2061,Z2061⟩,⟨(R Z2839 u127 127),Z6433,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4116 u126 126),(R Z7617 u64 64),(R u65 Z446 65)⟩,⟨Z1403,(R Z5228 u79 79),Z1403,Z1403⟩,⟨(R u43 Z2249 43),(R Z5753 u102 102),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3018 43),Z6660,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4556,(R Z7750 u92 92),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1588,(R (R Z5308 u79 79) u126 126),Z1588,Z1588⟩,⟨(R u49 Z2490 49),(R Z5819 u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3320,(R Z6841 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z1031,(R Z4703 u126 126),(R Z7848 u64 64),Z1031⟩,⟨Z1844,Z5408,Z1844,Z1844⟩,⟨Z2654,Z6012,Z2654,Z2654⟩,⟨Z3582,(R Z7206 u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,(R Z7511 u64 64),(R u65 Z130 65)⟩,⟨(R u72 Z1233 72),Z5024,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R Z2096 u102 102),Z5698,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R Z2866 u64 64),Z6468,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4236 u79 79),(R Z7646 u92 92),(R u78 Z498 78)⟩,⟨Z1432,(R Z5258 u79 79),Z1432,Z1432⟩,⟨(R u45 Z2299 45),Z5769,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3080,Z6741,Z3080,Z3080⟩⟩,⟨⟨Z941,(R Z4582 u126 126),(R Z7776 u94 94),Z941⟩,⟨Z1627,Z5356,Z1627,Z1627⟩,⟨(R u113 Z2519 113),(R (R Z5835 u102 102) u126 126),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3359,Z6863,Z3359,Z3359⟩⟩,⟨⟨(R u22 Z1096 22),(R Z4923 u79 79),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1875,Z5536,Z1875,Z1875⟩,⟨Z2677,Z6156,Z2677,Z2677⟩,⟨Z3639,Z7288,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3876,Z7553,(R u72 Z184 72)⟩,⟨(R u90 Z1283 90),(R Z5041 u127 127),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2205,Z5714,Z2205,Z2205⟩,⟨Z2884,(R (R Z6536 u92 92) u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u16 Z576 16),Z4376,Z7667,(R u16 Z576 16)⟩,⟨Z1503,(R Z5274 u79 79),Z1503,Z1503⟩,⟨(R u109 Z2322 109),(R Z5785 u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3115 45),Z6788,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z985,(R Z4616 u126 126),(R (R Z7795 u64 64) u94 94),Z985⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5375,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2552 113),(R Z5856 u127 127),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3464,(R Z7073 u94 94),Z3464,Z3464⟩⟩,⟨⟨Z1155,(R Z4944 u102 102),Z1155,Z1155⟩,⟨Z1949,(R Z5561 u102 102),Z1949,Z1949⟩,⟨Z2731,Z6332,Z2731,Z2731⟩,⟨Z3683,Z7419,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z345,Z4080,(R Z7589 u92 92),Z345⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5194 u79 79),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2233 107),Z5735,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2949,(R Z6585 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u45 Z634 45),Z4496,(R (R Z7688 u92 92) u94 94),(R u45 Z634 45)⟩,⟨Z1572,(R (R (R Z5291 u79 79) u102 102) u127 127),Z1572,Z1572⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5802,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3235 u64 64),Z6812,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1002,Z4660,Z7827,Z1002⟩,⟨Z1784,(R Z5391 u102 102),Z1784,Z1784⟩,⟨(R u113 Z2605 113),(R (R Z5872 u126 126) u127 127),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3528,(R Z7138 u94 94),Z3528,Z3528⟩⟩,⟨⟨Z1178,Z4991,Z1178,Z1178⟩,⟨Z2021,Z5658,Z2021,Z2021⟩,⟨Z2795,Z6388,Z2795,Z2795⟩,⟨Z3722,(R (R Z7452 u64 64) u92 92),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3797,(R Z7482 u64 64),(R u1 Z91 1)⟩,⟨(R u22 Z1202 22),Z5012,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R Z2074 u8 8),(R Z5682 u102 102),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2844,Z6438,Z2844,Z2844⟩⟩,⟨⟨Z463,(R Z4206 u79 79),(R Z7622 u64 64),Z463⟩,⟨(R Z1409 u92 92),(R (R Z5233 u79 79) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2269 107),Z5757,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3041 107),Z6677,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4564,(R Z7755 u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1592,(R (R (R Z5312 u79 79) u126 126) u127 127),Z1592,Z1592⟩,⟨(R u113 Z2507 113),(R Z5823 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3326,(R (R Z6847 u64 64) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R Z1040 u92 92),(R Z4707 u127 127),(R Z7852 u64 64),(R Z1040 u92 92)⟩,⟨Z1851,Z5412,Z1851,Z1851⟩,⟨Z2662,Z6112,Z2662,Z2662⟩,⟨Z3591,Z7223,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3858,(R Z7526 u92 92),(R Z162 u8 8)⟩,⟨(R u72 Z1237 72),(R Z5028 u127 127),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5702,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2870,Z6476,Z2870,Z2870⟩⟩,⟨⟨(R u43 Z519 43),(R Z4244 u79 79),(R (R Z7651 u64 64) u92 92),(R u43 Z519 43)⟩,⟨(R Z1436 u26 26),(R Z5262 u79 79),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u45 Z2307 45),(R Z5773 u127 127),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3092,Z6751,Z3092,Z3092⟩⟩,⟨⟨Z960,(R Z4588 u127 127),(R Z7780 u94 94),Z960⟩,⟨(R u16 Z1633 16),(R Z5361 u126 126),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2523 49),(R Z5842 u127 127),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3386,Z6869,Z3386,Z3386⟩⟩,⟨⟨(R u22 Z1102 22),(R Z4928 u79 79),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1885,(R Z5543 u102 102),Z1885,Z1885⟩,⟨Z2681,(R Z6198 u94 94),Z2681,Z2681⟩,⟨Z3652,(R Z7401 u92 92),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3880,(R Z7563 u64 64),(R Z191 u66 66)⟩,⟨(R u90 Z1290 90),(R Z5045 u126 126),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u43 Z2212 43),Z5719,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2888,(R Z6554 u92 92),Z2888,Z2888⟩⟩,⟨⟨Z589,Z4400,Z7673,Z589⟩,⟨Z1509,(R Z5278 u79 79),Z1509,Z1509⟩,⟨(R u109 Z2326 109),(R Z5789 u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3150 109),Z6794,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z990,(R Z4626 u102 102),Z7799,Z990⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5379,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),(R Z5860 u126 126),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3488,(R Z7086 u94 94),Z3488,Z3488⟩⟩,⟨⟨Z1159,Z4949,Z1159,Z1159⟩,⟨(R Z1966 u6 6),Z5567,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2748,Z6344,Z2748,Z2748⟩,⟨Z3691,(R Z7425 u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),(R Z4092 u102 102),(R Z7597 u94 94),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1362,(R Z5199 u79 79),Z1362,Z1362⟩,⟨(R u107 Z2237 107),(R Z5741 u126 126),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2960,(R Z6594 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4512 u127 127),Z7708,(R u78 (R u70 Z702 70) 78)⟩,⟨Z1576,(R (R Z5296 u79 79) u126 126),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5806 u127 127),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3308,(R Z6817 u64 64),Z3308,Z3308⟩⟩,⟨⟨Z1006,Z4676,Z7833,Z1006⟩,⟨Z1807,(R (R Z5395 u102 102) u126 126),Z1807,Z1807⟩,⟨(R u113 Z2617 113),Z5978,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3547,(R (R Z7144 u64 64) u94 94),Z3547,Z3547⟩⟩,⟨⟨Z1182,Z4996,Z1182,Z1182⟩,⟨Z2044,Z5663,Z2044,Z2044⟩,⟨Z2806,Z6406,Z2806,Z2806⟩,⟨Z3739,(R Z7456 u94 94),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35383 ok35383)
