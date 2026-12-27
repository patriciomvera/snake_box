import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s30897 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 57349) (lf 57349)) (node (lf 8560118009301034123400) (lf 1116994970222878778) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769540) (lf 123156845821982) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621361843598295112) (lf 9150593983432754987092) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 110511187370119) (lf 3424597) (lf 110511187370119) (lf 110511187370119)) (node (lf 11289920815357227327522) (lf 954846693550620696) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14027448525) (lf 927841590071377974) (lf 14027448525) (lf 14027448525)) (node (lf 1958095) (lf 950367285863284792) (lf 1958095) (lf 1958095))) (node (node (lf 46730922074131) (lf 11544060048) (lf 46730922074131) (lf 46730922074131)) (node (lf 136901614297241) (lf 1008908580776837178) (lf 136901614297241) (lf 136901614297241)) (node (lf 8120901705) (lf 927853684967718988) (lf 8120901705) (lf 8120901705)) (node (lf 2023543) (lf 17180360716) (lf 2023543) (lf 2023543))) (node (node (lf 1581201) (lf 123156241842206) (lf 1581201) (lf 1581201)) (node (lf 17248559295) (lf 900803493190025240) (lf 17248559295) (lf 17248559295)) (node (lf 843877) (lf 9298113876334496874550) (lf 843877) (lf 843877)) (node (lf 16846282943) (lf 1153035865627951152) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 1204363) (lf 3244337) (lf 1204363) (lf 1204363)) (node (lf 1053944578863022218) (lf 1008911876090257472) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1679437) (lf 1008906378532012062) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 14160461836) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 3539297) (lf 2885787659) (lf 2885787659)) (node (lf 16443187365) (lf 138548129792030) (lf 16443187365) (lf 16443187365)) (node (lf 696403) (lf 1116998271979421760) (lf 696403) (lf 696403)) (node (lf 17248919761) (lf 1071986467847127148) (lf 17248919761) (lf 17248919761))) (node (node (lf 2080579607) (lf 113262785069134) (lf 2080579607) (lf 2080579607)) (node (lf 94905178124558541550665754) (lf 927853683088670796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007709) (lf 1008906378532012078) (lf 1007709) (lf 1007709)) (node (lf 66528440393833) (lf 7674674275065304383502) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1315106069256880132) (lf 102266125443130) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 97926681115941660810297348) (lf 7600896311467144855576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 9150503897146556252218) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 1153049060304551992) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 4630814725) (lf 4630814725)) (node (lf 26941189316623) (lf 1117002671837872200) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960662733) (lf 1135012667535654942) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023324234301610) (lf 950360687585460262) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43432789794827) (lf 3309933) (lf 43432789794827) (lf 43432789794827)) (node (lf 93696104703966975552176150) (lf 105564660170816) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8117540287063797563540) (lf 100067101294638) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896691) (lf 7674611221371986198536) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573011789929414664) (lf 878304192119652376) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1423205656265465914) (lf 94568200781848) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 2056347) (lf 1135012667535654958) (lf 2056347) (lf 2056347)) (node (lf 9445854497302006923448) (lf 9002947938064399990804) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 88859811120685952352403462) (lf 136352529481848) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4899528711) (lf 9298059816646293913624) (lf 4899528711) (lf 4899528711)) (node (lf 15906709733) (lf 7600977398250670227520) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 1153035866970128452) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3293509) (lf 13355786375) (lf 13355786375)) (node (lf 167130062790702) (lf 1117015863829921888) (lf 167130062790702) (lf 167130062790702)) (node (lf 114912858267791) (lf 100067102228534) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906676941) (lf 140751649718314) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456911) (lf 3449251) (lf 11879456911) (lf 11879456911)) (node (lf 9076653869361651826838) (lf 136349106503726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777815) (lf 918836590108311610) (lf 1777815) (lf 1777815)) (node (lf 136905641320661) (lf 936823494652952584) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3959676955) (lf 1135014318682636312) (lf 3959676955) (lf 3959676955)) (node (lf 12953575607) (lf 927833892416241688) (lf 12953575607) (lf 12953575607)) (node (lf 1810637) (lf 9297996782744185028662) (lf 1810637) (lf 1810637)) (node (lf 14020088513050675347548) (lf 1153022671085568042) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 128105521160359) (lf 927848737836482614) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259970569) (lf 100066832859166) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 9150503904843137646664) (lf 7449927719) (lf 7449927719)) (lf 3293461)))) (node (node (node (node (lf 548871) (lf 3211559) (lf 548871) (lf 548871)) (node (lf 10994736881380318601250) (lf 1135009369000796218) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8560262142083443769480) (lf 102258474074142) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915977) (lf 116009886015530) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 110511187370117) (lf 3359063) (lf 110511187370117) (lf 110511187370117)) (node (lf 12282388627) (lf 11275468830) (lf 12282388627) (lf 12282388627)) (node (lf 114912858284177) (lf 1135007172930797622) (lf 114912858284177) (lf 114912858284177)) (node (lf 17248936173) (lf 1098994319904112696) (lf 17248936173) (lf 17248936173))) (node (node (lf 1243039678253408260) (lf 107214598701110) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12416524441) (lf 918839886764146752) (lf 12416524441) (lf 12416524441)) (node (lf 14564368585) (lf 1135019267827138636) (lf 14564368585) (lf 14564368585)) (node (lf 7986896951) (lf 140751447654412) (lf 7986896951) (lf 7986896951))) (node (node (lf 123158188458128) (lf 11544101027) (lf 123158188458128) (lf 123158188458128)) (node (lf 17248559281) (lf 1134990677302951960) (lf 17248559281) (lf 17248559281)) (node (lf 942183) (lf 7379562422871689527354) (lf 942183) (lf 942183)) (node (lf 140754267521214) (lf 936849882932019256) (lf 140754267521214) (lf 140754267521214)))) (node (node (node (lf 1597587) (lf 3195187) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 1135012670153392192) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 918836583665713182) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 950357387439915022) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476787339) (lf 3309923) (lf 11476787339) (lf 11476787339)) (node (lf 134152768077988) (lf 102265856852026) (lf 134152768077988) (lf 134152768077988)) (node (lf 1728707) (lf 1008916278968844360) (lf 1728707) (lf 1728707)) (node (lf 17248886961) (lf 882780298318807048) (lf 17248886961) (lf 17248886961))) (node (node (lf 2080563207) (lf 123158389719136) (lf 2080563207) (lf 2080563207)) (node (lf 105015911276699) (lf 1135019265948090444) (lf 105015911276699) (lf 105015911276699)) (node (lf 614427) (lf 900822184887795758) (lf 614427) (lf 614427)) (node (lf 13872496543863466164280) (lf 1153025967741452302) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11342749829) (lf 105564659540032) (lf 11342749829) (lf 11342749829)) (node (lf 112713432342661) (lf 9297996766251510611992) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 8265096210403906191418) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 936856480001851452) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3277117) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060943) (lf 954875284275494988) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062963875027697860) (lf 1008916274136809502) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13429788191944845590604) (lf 1062965521677123622) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9961593105863866925062) (lf 3342703) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 105015777091751) (lf 116559776448596) (lf 105015777091751) (lf 105015777091751)) (node (lf 729159) (lf 123156845821998) (lf 729159) (lf 729159)) (node (lf 9224480056519836713138) (lf 8560081958509419560968) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028832560971784) (lf 878307490654584856) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356244535) (lf 900803493189894168) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321741) (lf 1135017065582231598) (lf 6510321741) (lf 6510321741)) (node (lf 2072827) (lf 765703200144965670) (lf 2072827) (lf 2072827))) (node (node (lf 819747502366670982) (lf 107214597963822) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15503794375) (lf 9298077831044803428376) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 9298077853035035983936) (lf 16443613413) (lf 16443613413)) (lf 3178765))) (node (node (node (lf 13356032135) (lf 3424585) (lf 13356032135) (lf 13356032135)) (node (lf 20401618993) (lf 1135030259721961539) (lf 20401618993) (lf 20401618993)) (node (lf 1071971074416656582) (lf 112161730134092) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 15906480301) (lf 950367285326413872) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940553) (lf 3219847) (lf 14026940553) (lf 14026940553)) (node (lf 66524816023607) (lf 900819990696493110) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023623) (lf 1116994973712973882) (lf 2023623) (lf 2023623)) (node (lf 16443662549) (lf 7674728314962298044424) (lf 16443662549) (lf 16443662549))) (node (node (lf 12550627475) (lf 11544059934) (lf 12550627475) (lf 12550627475)) (node (lf 35738356260921) (lf 94568200912920) (lf 35738356260921) (lf 35738356260921)) (node (lf 778271) (lf 7822284278442500816950) (lf 778271) (lf 778271)) (node (lf 14020088509751603462204) (lf 7674728333653995716650) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 128104984289445) (lf 1135007169977540662) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485877768) (lf 112161460944926) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 9298113886230101524552) (lf 15638257831) (lf 15638257831)) (lf 3424537)))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 1138821) (lf 1138821)) (node (lf 102815948431499) (lf 918839888039215168) (lf 102815948431499) (lf 102815948431499)) (node (lf 7181279307) (lf 123151745138718) (lf 7181279307) (lf 7181279307)) (node (lf 15638241449) (lf 950360685572194312) (lf 15638241449) (lf 15638241449))) (node (node (lf 6198790635083801870468) (lf 3440987) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8929061901273685835922) (lf 102264245534750) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14027432137) (lf 954865386858905658) (lf 14027432137) (lf 14027432137)) (node (lf 16040927441) (lf 130856044576828) (lf 16040927441) (lf 16040927441))) (node (node (lf 1253525) (lf 107214867136570) (lf 1253525) (lf 1253525)) (node (lf 136901614182553) (lf 1116998270368809024) (lf 136901614182553) (lf 136901614182553)) (node (lf 16711950553) (lf 1135023665873649748) (lf 16711950553) (lf 16711950553)) (node (lf 16712130791) (lf 7674593210272011567118) (lf 16712130791) (lf 16712130791))) (node (node (lf 417827) (lf 100066832965686) (lf 417827) (lf 417827)) (node (lf 614467) (lf 7527091320773662916632) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 8265006138411358617658) (lf 1892581) (lf 1892581)) (node (lf 2105597) (lf 7674728341350577111096) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 1409359877) (lf 1409359877)) (node (lf 129754184655018) (lf 918844288233209928) (lf 129754184655018) (lf 129754184655018)) (node (lf 100344237589254090412032012) (lf 1116994970222805022) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 140751649488910) (lf 16846266603) (lf 16846266603))) (node (node (lf 909820593553129611) (lf 3228009) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1499191) (lf 113260973129806) (lf 1499191) (lf 1499191)) (node (lf 64327672045637) (lf 1117004869049188428) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153052362330144944) (lf 7674485120582419595272) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 12282175639) (lf 138549405024380) (lf 12282175639) (lf 12282175639)) (node (lf 138001260109995) (lf 1135020365459718222) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810635) (lf 1116994970222805038) (lf 1810635) (lf 1810635)) (node (lf 141303956300009) (lf 7674638249566820237332) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8412490009117514285188) (lf 112163273670732) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172896167502018) (lf 7822284261949826400280) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 9298167921729048674362) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 1044949469739221052) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 1006706695) (lf 1006706695)) (node (lf 34637770743823) (lf 1008919579315667022) (lf 34637770743823) (lf 34637770743823)) (node (lf 1695823) (lf 1008918473160097822) (lf 1695823) (lf 1695823)) (node (lf 13429788191944845590604) (lf 116009885728810) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 927820697673220230) (lf 3195253) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015642841239) (lf 100065222246446) (lf 105015642841239) (lf 105015642841239)) (node (lf 679959) (lf 864791195556511798) (lf 679959) (lf 679959)) (node (lf 68727597867109) (lf 7231952413996934955016) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 101715094446217) (lf 927831143637172248) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356211743) (lf 1116976278524903448) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389369933) (lf 1008922871206674478) (lf 8389369933) (lf 8389369933)) (node (lf 2056435) (lf 8781478932684030279718) (lf 2056435) (lf 2056435))) (node (node (lf 97318121824421) (lf 112163272884270) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486430125394151096454) (lf 8265096191712208519192) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 8265096213702441074752) (lf 16443547813) (lf 16443547813)) (lf 3293453))) (node (node (node (lf 40133852209157) (lf 3457357) (lf 40133852209157) (lf 40133852209157)) (node (lf 12953460909) (lf 94568201715736) (lf 12953460909) (lf 12953460909)) (node (lf 1071970524325265550) (lf 136350985945208) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9298226494919463764140) (lf 1098994319367241776) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1204243) (lf 3441021) (lf 1204243) (lf 1204243)) (node (lf 1405189058732695606) (lf 1008906381753581622) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1777753) (lf 927847087897952320) (lf 1777753) (lf 1777753)) (node (lf 136905641205973) (lf 9002947931467330224136) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14765211796) (lf 102265520603166) (lf 14765211796) (lf 14765211796)) (node (lf 1441187619047702584) (lf 927836091439497240) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348696) (lf 8265042165009354391606) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1153060609606975708) (lf 1153022671488221232) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 101716705222793) (lf 900822190994817082) (lf 101716705222793) (lf 101716705222793)) (node (lf 114912455614601) (lf 136350717116446) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 7822347340931912024140) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408159)))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 1138823) (lf 1138823)) (node (lf 837764100167843978) (lf 954868685058244672) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13758980235) (lf 864791188308672542) (lf 13758980235) (lf 13758980235)) (node (lf 16712016041) (lf 116009885581324) (lf 16712016041) (lf 16712016041))) (node (node (lf 7379454317793767399558) (lf 3440993) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12013838485) (lf 113259361976350) (lf 12013838485) (lf 12013838485)) (node (lf 15101206729) (lf 918839888374759488) (lf 15101206729) (lf 15101206729)) (node (lf 16040730801) (lf 17180647484) (lf 16040730801) (lf 16040730801))) (node (node (lf 1220741) (lf 107215269789760) (lf 1220741) (lf 1220741)) (node (lf 34638710399019) (lf 954873081829687368) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711884953) (lf 837769590141796398) (lf 16711884953) (lf 16711884953)) (node (lf 2023655) (lf 7674638246268285353998) (lf 2023655) (lf 2023655))) (node (node (lf 1466531) (lf 107214867333178) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 9297978751853001097240) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 9150485882748046737466) (lf 1925351) (lf 1925351)) (node (lf 17249018081) (lf 8560226100085774745656) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483134469) (lf 3277113) (lf 2483134469) (lf 2483134469)) (node (lf 34637904994347) (lf 1008916278633300040) (lf 34637904994347) (lf 34637904994347)) (node (lf 130306155323595) (lf 927847081589604382) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 950352990869733412) (lf 16040943819) (lf 16040943819))) (node (node (lf 147339658502154) (lf 3178861) (lf 147339658502154) (lf 147339658502154)) (node (lf 34638307680295) (lf 138549740568700) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632852) (lf 1117009267095699540) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153051262549885104) (lf 7674584199774221926408) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 1253401) (lf 107212584632344) (lf 1253401) (lf 1253401)) (node (lf 1126004372998013082) (lf 1117015862554853472) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056403) (lf 927847081589604398) (lf 2056403) (lf 2056403)) (node (lf 9445854497302812360920) (lf 140747420958740) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10846928735012479320070) (lf 123158389948512) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670172895966150788) (lf 7527172385566955733016) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 7822320312737077985344) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 140753326932028) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 4764852231) (lf 4764852231)) (node (lf 61027123585063) (lf 1008922871206674499) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929465358) (lf 1117015860944044062) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639757) (lf 1044951123436044330) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 113259295359110) (lf 3252619) (lf 113259295359110) (lf 113259295359110)) (node (lf 7010591510958326464662) (lf 112159850332206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038938879508502) (lf 1008906383632629814) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13724918087124272316500) (lf 8781478916191355863048) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7969822186296669536392) (lf 1008895936929988632) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638576082975) (lf 819747501359153176) (lf 34638576082975) (lf 34638576082975)) (node (lf 14832804045) (lf 7527109351664846848054) (lf 14832804045) (lf 14832804045)) (node (lf 16846250171) (lf 1153035864956862502) (lf 16846250171) (lf 16846250171))) (node (node (lf 101716705222823) (lf 878304194132918326) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729796874311) (lf 9298167903037351002136) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 9298167925027583557696) (lf 7449944167) (lf 7449944167)) (lf 3178773))) (node (node (node (lf 1188989885655097348) (lf 3539279) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 12953460881) (lf 864774701003046936) (lf 12953460881) (lf 12953460881)) (node (lf 53331750412361) (lf 123156577386542) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958123) (lf 1062965522482430002) (lf 1958123) (lf 1958123))) (node (node (lf 3422773267) (lf 89620399390744) (lf 3422773267) (lf 3422773267)) (node (lf 16711622839) (lf 900822189719748666) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 1135012670757371968) (lf 5973385241) (lf 5973385241)) (node (lf 16980549861) (lf 936849882931986444) (lf 16980549861) (lf 16980549861))) (node (node (lf 10551960982613777367054) (lf 109964249595934) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575609) (lf 1135001674298916888) (lf 12953575609) (lf 12953575609)) (node (lf 15101272273) (lf 8265060179407863906358) (lf 15101272273) (lf 15101272273)) (node (lf 17249034431) (lf 1153025970023153712) (lf 17249034431) (lf 17249034431))) (node (node (lf 6789194545579406164104) (lf 927848738104918074) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107668906181) (lf 102266124582942) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621361843598311524) (lf 9150593979034708475980) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3522847))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 90117) (lf 90117)) (node (lf 8560118009301034107016) (lf 1116999922454822970) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7969930299079227113608) (lf 136350985551902) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16712016103) (lf 9298167936022699835476) (lf 16712016103) (lf 16712016103))) (node (node (lf 92918464454789) (lf 3473749) (lf 92918464454789) (lf 92918464454789)) (node (lf 11289920813158002606098) (lf 1008889889079164952) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 114912858316945) (lf 954863187835650102) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040943823) (lf 1044951124375568440) (lf 16040943823) (lf 16040943823))) (node (node (lf 46730922074117) (lf 13087637648) (lf 46730922074117) (lf 46730922074117)) (node (lf 12953526441) (lf 1116994971833925690) (lf 12953526441) (lf 12953526441)) (node (lf 5973286937) (lf 954875282731991116) (lf 5973286937) (lf 5973286937)) (node (lf 8121147507) (lf 936856480001851404) (lf 8121147507) (lf 8121147507))) (node (node (lf 1843345) (lf 123158389325854) (lf 1843345) (lf 1843345)) (node (lf 12953526449) (lf 918817891967942680) (lf 12953526449) (lf 12953526449)) (node (lf 876645) (lf 9150593966940080570422) (lf 876645) (lf 876645)) (node (lf 16577847487) (lf 140749434224690) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1335435) (lf 3309873) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 1008913531800387648) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710789) (lf 1135007169977434142) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 127557509644300) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885804043) (lf 3162467) (lf 2885804043) (lf 2885804043)) (node (lf 16443187349) (lf 11544101008) (lf 16443187349) (lf 16443187349)) (node (lf 942163) (lf 1135012670488936512) (lf 942163) (lf 942163)) (node (lf 17248919729) (lf 1099008065611399276) (lf 17248919729) (lf 17248919729))) (node (node (lf 1677910023) (lf 116559172468820) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550600218) (lf 954875280852942924) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761883) (lf 1116992771199516718) (lf 761883) (lf 761883)) (node (lf 66528440393785) (lf 1153022669206519822) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1315106069256880132) (lf 107214867365946) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 97926681115943859833552900) (lf 7822257240352062128152) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 9298077849736501100602) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 1153051259327840312) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000343173) (lf 3178813) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060967) (lf 1135017070347386952) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629957) (lf 918844280247222302) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 116009617293350) (lf 1941613) (lf 1941613))) (node (node (lf 25840603750407) (lf 3342701) (lf 25840603750407) (lf 25840603750407)) (node (lf 93696104730989123407757334) (lf 109962706681928) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406036) (lf 102266124582958) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846332147) (lf 6789194527430081380360) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573028832560988180) (lf 864774695634100248) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 173731159187514) (lf 83565970964504) (lf 173731159187514) (lf 173731159187514)) (node (lf 1126020867216195738) (lf 954873077803057198) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 9445854496202495295672) (lf 1153035863748902932) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 100616656707719) (lf 138550009159804) (lf 100616656707719) (lf 100616656707719)) (node (lf 6912860231) (lf 7822338305145354944536) (lf 6912860231) (lf 6912860231)) (node (lf 16443580645) (lf 7822338327135587500096) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 1153051260133146692) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134610055) (lf 3342661) (lf 10134610055) (lf 10134610055)) (node (lf 167130062790702) (lf 1117015865977405536) (lf 167130062790702) (lf 167130062790702)) (node (lf 131405666967695) (lf 102266125484090) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906676909) (lf 950357389721616432) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940559) (lf 3506553) (lf 14026940559) (lf 14026940559)) (node (lf 9076653868811560468630) (lf 138548129792046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 927843789363068986) (lf 1728711) (lf 1728711)) (node (lf 16712114419) (lf 1044909887320457224) (lf 16712114419) (lf 16712114419))) (node (node (lf 1269907) (lf 11274575902) (lf 1269907) (lf 1269907)) (node (lf 12819325111) (lf 1008898685709058072) (lf 12819325111) (lf 12819325111)) (node (lf 2072797) (lf 7379562420672666271798) (lf 2072797) (lf 2072797)) (node (lf 14020088513050675216444) (lf 1071950177185005610) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 128104447402121) (lf 1008913531129298998) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 102265856147486) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 8265069196502723313736) (lf 16040927463) (lf 16040927463)) (lf 3326229)))) (node (node (node (node (lf 155659) (lf 3227943) (lf 155659) (lf 155659)) (node (lf 10994736874783047434250) (lf 900825489529700416) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8560262142083443753096) (lf 105557411610654) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835915945) (lf 116010825539640) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 110511187435657) (lf 3424599) (lf 110511187435657) (lf 110511187435657)) (node (lf 16308953267) (lf 11543904286) (lf 16308953267) (lf 16308953267)) (node (lf 15101206735) (lf 864793394311331898) (lf 15101206735) (lf 15101206735)) (node (lf 16040960209) (lf 116011630624828) (lf 16040960209) (lf 16040960209))) (node (node (lf 10268876947) (lf 102264245534755) (lf 10268876947) (lf 10268876947)) (node (lf 16711622825) (lf 927847086018904128) (lf 16711622825) (lf 16711622825)) (node (lf 16711885013) (lf 1135020367338766414) (lf 16711885013) (lf 16711885013)) (node (lf 7986798647) (lf 140753326931980) (lf 7986798647) (lf 7986798647))) (node (node (lf 303139) (lf 13087637672) (lf 303139) (lf 303139)) (node (lf 1153027620231119024) (lf 6863008534118911098904) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 942187) (lf 7527136375461634375738) (lf 942187) (lf 942187)) (node (lf 140753999085758) (lf 140749836877880) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 7158066364012550996100) (lf 3227955) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96768634470564) (lf 1135012667535679552) (lf 96768634470564) (lf 96768634470564)) (node (lf 59928820162573) (lf 927843783054671902) (lf 59928820162573) (lf 59928820162573)) (node (lf 8255266859) (lf 116008006680590) (lf 8255266859) (lf 8255266859))) (node (node (lf 13624270987) (lf 3342691) (lf 13624270987) (lf 13624270987)) (node (lf 134152768077972) (lf 105564391735360) (lf 134152768077972) (lf 134152768077972)) (node (lf 1990867) (lf 1117002670025932872) (lf 1990867) (lf 1990867)) (node (lf 15638077617) (lf 936823494652559368) (lf 15638077617) (lf 15638077617))) (node (node (lf 3691241495) (lf 136350381768824) (lf 3691241495) (lf 3691241495)) (node (lf 138001528610995) (lf 954876380364570702) (lf 138001528610995) (lf 138001528610995)) (node (lf 1007643) (lf 918836583665713198) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466033208) (lf 7674728318260832927758) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15369314469) (lf 107215270019136) (lf 15369314469) (lf 15369314469)) (node (lf 117111478853765) (lf 7379562404179991855128) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 9150539925943575281722) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 1044942872669356092) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3309885) (lf 13221666949) (lf 13221666949)) (node (lf 34637770743847) (lf 1008918479804039244) (lf 34637770743847) (lf 34637770743847)) (node (lf 1062970472298815690) (lf 1117002666804314142) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1639378441399517284) (lf 950356289807319082) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 113809185431691) (lf 3482023) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015777091735) (lf 123156846215264) (lf 105015777091735) (lf 105015777091735)) (node (lf 974937) (lf 136350985551918) (lf 974937) (lf 974937)) (node (lf 2007157) (lf 7674647250169005228040) (lf 2007157) (lf 2007157))) (node (node (lf 12416393367) (lf 900827138058944536) (lf 12416393367) (lf 12416393367)) (node (lf 35738356244527) (lf 918817891967811608) (lf 35738356244527) (lf 35738356244527)) (node (lf 8389402717) (lf 954875276826345518) (lf 8389402717) (lf 8389402717)) (node (lf 16980599027) (lf 792724797909237798) (lf 16980599027) (lf 16980599027))) (node (node (lf 1035927981128999074) (lf 107214866432046) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 13490512007) (lf 8265069170114444247064) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 8265069192104676802624) (lf 15906676933) (lf 15906676933)) (lf 3195149))) (node (node (node (lf 7305658333200028598407) (lf 3457353) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106114751766697) (lf 1135030264486920288) (lf 106114751766697) (lf 106114751766697)) (node (lf 936862535504150670) (lf 113261241761870) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104127590573) (lf 936845485086998576) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114910844559497) (lf 3375485) (lf 114910844559497) (lf 114910844559497)) (node (lf 66524279136281) (lf 918834389206007862) (lf 66524279136281) (lf 66524279136281)) (node (lf 1630359) (lf 1135009372222488634) (lf 1630359) (lf 1630359)) (node (lf 139104933028069) (lf 8560226073697495678984) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550627467) (lf 13087637534) (lf 12550627467) (lf 12550627467)) (node (lf 35738356260913) (lf 819749700382408728) (lf 35738356260913) (lf 35738356260913)) (node (lf 1843297) (lf 8265006136212335362102) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 7010591507102250238000) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101716168319113) (lf 864793387331960867) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485861384) (lf 113260972589086) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 9150593976835685220424) (lf 16040911015) (lf 16040911015)) (lf 3490073)))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1204357) (lf 1204357)) (node (lf 129205167038635) (lf 918841539252813888) (lf 129205167038635) (lf 129205167038635)) (node (lf 5167996939) (lf 136347495284766) (lf 5167996939) (lf 5167996939)) (node (lf 136904835899593) (lf 116007604027400) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7379382255801213173892) (lf 3318163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416606373) (lf 105562780467230) (lf 12416606373) (lf 12416606373)) (node (lf 114912724066449) (lf 1008908582387449914) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040927409) (lf 134154579509308) (lf 16040927409) (lf 16040927409))) (node (node (lf 14295441557) (lf 105562780467235) (lf 14295441557) (lf 14295441557)) (node (lf 9150449853405433495704) (lf 1135012668878323776) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 15101272217) (lf 1117015864433901664) (lf 15101272217) (lf 15101272217)) (node (lf 16712130743) (lf 765690006005432334) (lf 16712130743) (lf 16712130743))) (node (node (lf 1351843) (lf 102265856147491) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 7822239225953552613400) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 9150449853951027707962) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 8560172056890246201400) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 2483101701) (lf 2483101701)) (node (lf 129753983303844) (lf 927851485340483656) (lf 129753983303844) (lf 129753983303844)) (node (lf 100344827939109294114947084) (lf 1135009369000722462) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 950352989795991572) (lf 15906726091) (lf 15906726091))) (node (node (lf 147335430619140) (lf 3260777) (lf 147335430619140) (lf 147335430619140)) (node (lf 34638441930803) (lf 116559508013140) (lf 34638441930803) (lf 34638441930803)) (node (lf 64327135043605) (lf 1135019267558703180) (lf 64327135043605) (lf 64327135043605)) (node (lf 1071986469257216176) (lf 6789068426640514777096) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 12282159251) (lf 138548129792067) (lf 12282159251) (lf 12282159251)) (node (lf 855786745484361882) (lf 1008922874427998292) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056413) (lf 1135009369000722478) (lf 2056413) (lf 2056413)) (node (lf 141303956283577) (lf 7674647256766074994708) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1368103) (lf 116559776604244) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 8265006119719660945432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 9298276008120105762874) (lf 7047258149) (lf 7047258149)) (node (lf 3252619) (lf 1071971067906097212) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 2617319431) (lf 2617319431)) (node (lf 61027123585067) (lf 1117005970372755534) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028331806735) (lf 1135019264605519902) (lf 61028331806735) (lf 61028331806735)) (node (lf 1639378441399468108) (lf 950363986388828202) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 927820697673220230) (lf 3228021) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 135801968418983) (lf 102264245534766) (lf 135801968418983) (lf 135801968418983)) (node (lf 974919) (lf 900819992575541302) (lf 974919) (lf 974919)) (node (lf 68727597867093) (lf 7674674271766769500168) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416393353) (lf 927848735823216664) (lf 12416393353) (lf 12416393353)) (node (lf 35738356146207) (lf 1134990677302820888) (lf 35738356146207) (lf 35738356146207)) (node (lf 15101305045) (lf 1117015860944044078) (lf 15101305045) (lf 15101305045)) (node (lf 2056427) (lf 1153022670817132582) (lf 2056427) (lf 2056427))) (node (node (lf 101716168335525) (lf 123158389325870) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 9150539907251877609496) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 9150539929242110165056) (lf 15369543845) (lf 15369543845)) (lf 3326221))) (node (node (node (lf 1188963496369373188) (lf 3359055) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879686289) (lf 83572547764248) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 138550009200764) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 140751649767472) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 3506557) (lf 1812111379) (lf 1812111379)) (node (lf 12953526455) (lf 1116992772810670134) (lf 12953526455) (lf 12953526455)) (node (lf 6510288981) (lf 954868685662224448) (lf 6510288981) (lf 6510288981)) (node (lf 16712114405) (lf 1153035862943596552) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551960965571011592206) (lf 107214866432030) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702576) (lf 954857689203769368) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348688) (lf 9150485880549023481910) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1153060609606910172) (lf 855780690384879664) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 128105521225897) (lf 900827140340645946) (lf 128105521225897) (lf 128105521225897)) (node (lf 128106595147913) (lf 138549740404766) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 8265096220299510841420) (lf 1908841) (lf 1908841)) (lf 3440927)))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 1204359) (lf 1204359)) (node (lf 1053944578930204834) (lf 954870336271843392) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15772278987) (lf 900819985864507422) (lf 15772278987) (lf 15772278987)) (node (lf 15638012073) (lf 116010288283660) (lf 15638012073) (lf 15638012073))) (node (node (lf 7379454317793767399556) (lf 3473761) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16443138213) (lf 116557896908830) (lf 16443138213) (lf 16443138213)) (node (lf 14027399313) (lf 927847087629516864) (lf 14027399313) (lf 14027399313)) (node (lf 17248919785) (lf 1044951125180874820) (lf 17248919785) (lf 17248919785))) (node (node (lf 14295408773) (lf 109964250185800) (lf 14295408773) (lf 14295408773)) (node (lf 33539064487979) (lf 1008916277358231624) (lf 33539064487979) (lf 33539064487979)) (node (lf 9150593986187708924056) (lf 864791188308672558) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2023607) (lf 7010564466812788293646) (lf 2023607) (lf 2023607))) (node (node (lf 1351717) (lf 100067101294627) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 7084387477402337886232) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 9298059835337991585850) (lf 1990887) (lf 1990887)) (node (lf 17249018049) (lf 8707800052675719594040) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 4630618117) (lf 4630618117)) (node (lf 26941189349391) (lf 1008916280780783688) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886871749) (lf 954868679756480542) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 950352991003951142) (lf 16040943787) (lf 16040943787))) (node (node (lf 1207006482449645572) (lf 3195245) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 93694038668630720082395158) (lf 11543904302) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771141) (lf 1117015864165466208) (lf 134704738771141) (lf 134704738771141)) (node (lf 1990771) (lf 6789149491433807593480) (lf 1990771) (lf 1990771))) (node (node (lf 31337759285257) (lf 819744752580083736) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126002723126591642) (lf 1135030261064368224) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1728667) (lf 954868679756480558) (lf 1728667) (lf 1728667)) (node (lf 9445854497302812360888) (lf 8560226080294565445652) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10847144912193109418018) (lf 136350985551907) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1630279) (lf 7822320290746845429784) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 8265042170506912530496) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 140753461166140) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (node (lf 61026049777679) (lf 1008922877850550356) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 1135030259721961502) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639725) (lf 1062965521945559082) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731956873) (lf 3375481) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925158) (lf 113259361976366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777875) (lf 1116992774689718326) (lf 1777875) (lf 1777875)) (node (lf 13724936101522781798484) (lf 9002839845076273135624) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269787) (lf 1008889885857701912) (lf 1269787) (lf 1269787)) (node (lf 34638307647519) (lf 837761899868667928) (lf 34638307647519) (lf 34638307647519)) (node (lf 16980353237) (lf 7822257256844736544822) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 792726996932493354) (lf 2072701) (lf 2072701))) (node (node (lf 97318121824393) (lf 900819991971561526) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259986953) (lf 9298275989428408090648) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 9298276011418640646208) (lf 7986815079) (lf 7986815079)) (lf 3195157))) (node (node (node (lf 92918464454791) (lf 3293521) (lf 92918464454791) (lf 92918464454791)) (node (lf 864788446778294416) (lf 900803498022076440) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 53331750395977) (lf 138549740404782) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943823) (lf 1071972721737187378) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013707411) (lf 107212585435160) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 918836588229263418) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288969) (lf 918844286689706056) (lf 6510288969) (lf 6510288969)) (node (lf 16980549845) (lf 1062950674377408524) (lf 16980549845) (lf 16980549845))) (node (node (lf 1253521) (lf 112163272884254) (lf 1253521) (lf 1253521)) (node (lf 141300197744825) (lf 819738698689396760) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248821465) (lf 9298077847537477845046) (lf 17248821465) (lf 17248821465)) (node (lf 17249001663) (lf 7674728336952530599984) (lf 17249001663) (lf 17249001663))) (node (node (lf 8560118009301034123428) (lf 1008908582051905594) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119310502109321) (lf 105564659515422) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621353597059760200) (lf 9298167931624653324364) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3178789))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 1135009369000722467) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 138550008840222) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257865) (lf 9298276022413756923988) (lf 15638257865) (lf 15638257865))) (node (node (lf 110510650499205) (lf 3490133) (lf 110510650499205) (lf 110510650499205)) (node (lf 11289920815357025861650) (lf 1116976280136253464) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085573321) (lf 1008906383364194358) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911055) (lf 1062965522885083192) (lf 16040911055) (lf 16040911055))) (node (node (lf 1243006692703223812) (lf 13087408174) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12953526425) (lf 1135009370343440442) (lf 12953526425) (lf 12953526425)) (node (lf 8120901657) (lf 1008918478260535372) (lf 8120901657) (lf 8120901657)) (node (lf 8121147495) (lf 140750642249740) (lf 8121147495) (lf 8121147495))) (node (node (lf 1843393) (lf 136352529055774) (lf 1843393) (lf 1843393)) (node (lf 141300197695665) (lf 1008889885857529880) (lf 141300197695665) (lf 141300197695665)) (node (lf 942181) (lf 9298167919530025418806) (lf 942181) (lf 942181)) (node (lf 140754267586798) (lf 1153025970157371442) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 1597579) (lf 3326257) (lf 1597579) (lf 1597579)) (node (lf 130304007577771) (lf 1116999922857476160) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710733) (lf 864793387331960862) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742795) (lf 134154579509260) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033287691) (lf 3228003) (lf 5033287691) (lf 5033287691)) (node (lf 16443023509) (lf 11275468846) (lf 16443023509) (lf 16443023509)) (node (lf 679955) (lf 918844286421270600) (lf 679955) (lf 679955)) (node (lf 15906513073) (lf 792708304429219848) (lf 15906513073) (lf 15906513073))) (node (node (lf 3691192343) (lf 116561319952468) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124557991190806554) (lf 1008918476381487180) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 679963) (lf 1135007169977434158) (lf 679963) (lf 679963)) (node (lf 66528306077753) (lf 1071934784022216718) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11611218085) (lf 105564659515427) (lf 11611218085) (lf 11611218085)) (node (lf 117111747322053) (lf 8264979098121896673304) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 7822347331036307374138) (lf 1990851) (lf 1990851)) (node (lf 17249018081) (lf 1153052358839484472) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11074084997) (lf 3195197) (lf 11074084997) (lf 11074084997)) (node (lf 34637904994319) (lf 927853686511222860) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898132676) (lf 927851479636181022) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792478797) (lf 950367284655325222) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 43432789794823) (lf 3162479) (lf 43432789794823) (lf 43432789794823)) (node (lf 105015777091763) (lf 112161729937484) (lf 105015777091763) (lf 105015777091763)) (node (lf 9002984002601856041108) (lf 105564659515438) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662515) (lf 7231916385199915925512) (lf 16443662515) (lf 16443662515))) (node (node (lf 84628054252196339615170568) (lf 864780748853870616) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 173731159212093) (lf 837753097467183128) (lf 173731159212093) (lf 173731159212093)) (node (lf 1810525) (lf 1008916274136809518) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 936838887815741476) (lf 2056315) (lf 2056315))) (node (node (lf 127005875314855) (lf 138551552737404) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217785703672605851654) (lf 8265060162915189489688) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 8265060184905422045248) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 1153055658179723332) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 11208351879) (lf 11208351879)) (node (lf 20401496110) (lf 1135030259721961507) (lf 20401496110) (lf 20401496110)) (node (lf 113813078204559) (lf 105564660367424) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484301) (lf 950360688256548912) (lf 16980484301) (lf 16980484301))) (node (node (lf 114910844559503) (lf 3539321) (lf 114910844559503) (lf 114910844559503)) (node (lf 1515577) (lf 837769595913191478) (lf 1515577) (lf 1515577)) (node (lf 2023635) (lf 954865387127341114) (lf 2023635) (lf 2023635)) (node (lf 139104664576213) (lf 140746615652360) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269899) (lf 11274838046) (lf 1269899) (lf 1269899)) (node (lf 105565935583414) (lf 1116985076766146584) (lf 105565935583414) (lf 105565935583414)) (node (lf 794719) (lf 7527136373262611120182) (lf 794719) (lf 794719)) (node (lf 14020088513050138345532) (lf 140748897353770) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 101716705222821) (lf 1116999922186387510) (lf 101716705222821) (lf 101716705222821)) (node (lf 99135754527527676485877828) (lf 105564391079966) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 9150512912042392404040) (lf 16577798375) (lf 16577798375)) (lf 3375385)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736881380117200906) (lf 900827140743299136) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1663051) (lf 109955994992670) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 950352988990685192) (lf 16712016101) (lf 16712016101))) (node (node (lf 110512261177481) (lf 3359067) (lf 110512261177481) (lf 110512261177481)) (node (lf 12550824083) (lf 9664053278) (lf 12550824083) (lf 12550824083)) (node (lf 14027448465) (lf 918836589839876154) (lf 14027448465) (lf 14027448465)) (node (lf 16040960177) (lf 127557509644348) (lf 16040960177) (lf 16040960177))) (node (node (lf 1220755) (lf 102265521307706) (lf 1220755) (lf 1220755)) (node (lf 16711622809) (lf 954868683783176256) (lf 16711622809) (lf 16711622809)) (node (lf 14564368537) (lf 1008922876307046484) (lf 14564368537) (lf 14564368537)) (node (lf 16712130803) (lf 747675607495917582) (lf 16712130803) (lf 16712130803))) (node (node (lf 319523) (lf 100066832859171) (lf 319523) (lf 319523)) (node (lf 565315) (lf 7084369463003828371480) (lf 565315) (lf 565315)) (node (lf 942147) (lf 7600923351756606799930) (lf 942147) (lf 942147)) (node (lf 137455464202430) (lf 8781505964177399201848) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 1089541) (lf 3277107) (lf 1089541) (lf 1089541)) (node (lf 1062946280693907620) (lf 1135014321366990912) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 59928551661581) (lf 954865381221548062) (lf 59928551661581) (lf 59928551661581)) (node (lf 7181262891) (lf 1062965520066510862) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3178857) (lf 11476885643) (lf 11476885643)) (node (lf 134152365310100) (lf 109962438246472) (lf 134152365310100) (lf 134152365310100)) (node (lf 1728659) (lf 1135017068535447624) (lf 1728659) (lf 1728659)) (node (lf 17248690353) (lf 6789041405042750504968) (lf 17248690353) (lf 17248690353))) (node (node (lf 10268893331) (lf 136352529252472) (lf 10268893331) (lf 10268893331)) (node (lf 105015911211163) (lf 1008919575893114958) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608356753915930) (lf 927843783054671918) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543862660726840) (lf 7674584206371291693076) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 11611185285) (lf 112161729380387) (lf 11611185285) (lf 11611185285)) (node (lf 125908377247941) (lf 7527136356769936703512) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 9298113878533520130106) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 1071964470836232252) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (node (lf 25841409253391) (lf 1117004870861127756) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472097464516) (lf 1135017065582231582) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1639370194860933196) (lf 950357389318963242) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 113809185431687) (lf 3424627) (lf 113809185431687) (lf 113809185431687)) (node (lf 135802505339063) (lf 136350985748600) (lf 135802505339063) (lf 135802505339063)) (node (lf 729111) (lf 138550008840238) (lf 729111) (lf 729111)) (node (lf 68727597867123) (lf 828737102253850632) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10268876937) (lf 918823944382414872) (lf 10268876937) (lf 10268876937)) (node (lf 35738356244511) (lf 954846689523646488) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 1008918473160097838) (lf 6241820749) (lf 6241820749)) (node (lf 16980599019) (lf 7010591501604692099110) (lf 16980599019) (lf 16980599019))) (node (node (lf 1035920284480454790) (lf 109955995164718) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15503843527) (lf 9150512885654113337368) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 9150512907644345892928) (lf 15906676901) (lf 15906676901)) (lf 3244301))) (node (node (node (lf 1122313) (lf 3375437) (lf 1122313) (lf 1122313)) (node (lf 97318390276241) (lf 83572547633176) (lf 97318390276241) (lf 97318390276241)) (node (lf 1071971074416656526) (lf 116559776645204) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 130307497500845) (lf 950373882396278832) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14027202705) (lf 3391869) (lf 14027202705) (lf 14027202705)) (node (lf 66524816023577) (lf 927841588460765238) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023575) (lf 900825490133680192) (lf 2023575) (lf 2023575)) (node (lf 139104933028053) (lf 8707800026287440527368) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269909) (lf 100066497314846) (lf 1269909) (lf 1269909)) (node (lf 35738356228145) (lf 837764098891923480) (lf 35738356228145) (lf 35738356228145)) (node (lf 12986944728738600517712) (lf 9150449851752004452406) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445872513900345131228) (lf 7674674293757002055728) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 128105521160357) (lf 864793393975787578) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147973) (lf 116559507521566) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 9298167929425630068808) (lf 16577781927) (lf 16577781927)) (lf 3522841)))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 1335429) (lf 1335429)) (node (lf 129204227498123) (lf 927848738507571264) (lf 129204227498123) (lf 129204227498123)) (node (lf 13893214411) (lf 138546786975774) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899561) (lf 950373879711924232) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7379454313395251101828) (lf 3375457) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12416606357) (lf 109960827043870) (lf 12416606357) (lf 12416606357)) (node (lf 15101206733) (lf 1116994973444538426) (lf 15101206733) (lf 15101206733)) (node (lf 17248936145) (lf 17180549180) (lf 17248936145) (lf 17248936145))) (node (node (lf 10268876933) (lf 105564056191040) (lf 10268876933) (lf 10268876933)) (node (lf 1531963) (lf 918844284810657864) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 1135030262943416416) (lf 16711885001) (lf 16711885001)) (node (lf 2023667) (lf 1153014972625010702) (lf 2023667) (lf 2023667))) (node (node (lf 1368227) (lf 102265857007674) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 8264961083723387158552) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 9298023806540972556346) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 8707746009480191049784) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630585349) (lf 3506487) (lf 4630585349) (lf 4630585349)) (node (lf 129754184655012) (lf 927851487487967304) (lf 129754184655012) (lf 129754184655012)) (node (lf 100344827939107644646129676) (lf 900825483422728222) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726059) (lf 116008409333780) (lf 15906726059) (lf 15906726059))) (node (node (lf 1207006482449645572) (lf 3309929) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 31339772796967) (lf 123156577779808) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 1008919577503727694) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153052362329948336) (lf 7674512142180183867400) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 12282159239) (lf 138551552508028) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998078634) (lf 1117009265485086804) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810587) (lf 900825483422728238) (lf 1810587) (lf 1810587)) (node (lf 136905641238745) (lf 7674674278363839266836) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 30239724199943) (lf 116561320181844) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412634141899923931268) (lf 9150449835259330035736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 7527172407557188288576) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 140751447654460) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 4764803079) (lf 4764803079)) (node (lf 61026049810447) (lf 1135020368882270286) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465414) (lf 1008922871206674462) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484331) (lf 950367284923760682) (lf 16980484331) (lf 16980484331))) (node (node (lf 113259362508938) (lf 3277173) (lf 113259362508938) (lf 113259362508938)) (node (lf 105015642742935) (lf 105562780467246) (lf 105015642742935) (lf 105015642742935)) (node (lf 581655) (lf 918834391085056054) (lf 581655) (lf 581655)) (node (lf 66528306045013) (lf 8560117987306438590472) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14563877001) (lf 954870333587488792) (lf 14563877001) (lf 14563877001)) (node (lf 34638576148527) (lf 94569275523096) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305037) (lf 1135030259721961518) (lf 15101305037) (lf 15101305037)) (node (lf 2056379) (lf 140748628918310) (lf 2056379) (lf 2056379))) (node (node (lf 92919941079177) (lf 136352529055790) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259987013) (lf 9298113859841822457880) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 9298113881832055013440) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162383))) (node (node (node (lf 1188989884648439812) (lf 3440975) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12953460905) (lf 819738704729260056) (lf 12953460905) (lf 12953460905)) (node (lf 44535523156041) (lf 100066832859182) (lf 44535523156041) (lf 44535523156041)) (node (lf 1648378493627318350) (lf 950360688390766642) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 3422724115) (lf 3539325) (lf 3422724115) (lf 3422724115)) (node (lf 12416639145) (lf 1135007171320184886) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 1008911881190768704) (lf 5973385289) (lf 5973385289)) (node (lf 16712114389) (lf 936846584397053964) (lf 16712114389) (lf 16712114389))) (node (node (lf 10551960982613777399830) (lf 107215269134366) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047669808) (lf 1008900884732313624) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457315920) (lf 9298059833138968330294) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1139548161054703836) (lf 1071953475719888944) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 128104984289417) (lf 918836589504331834) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035269) (lf 11543101470) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500755017) (lf 9150539935839179931724) (lf 66527500755017) (lf 66527500755017)) (lf 3473695)))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (node (lf 1053936882281627786) (lf 1008911876090232867) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893197963) (lf 918834384642424862) (lf 13893197963) (lf 13893197963)) (node (lf 136904835670185) (lf 116010422517772) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1138699) (lf 3490145) (lf 1138699) (lf 1138699)) (node (lf 16443138197) (lf 123154966773790) (lf 16443138197) (lf 16443138197)) (node (lf 8265082710607389065360) (lf 954868685393788992) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 15906709713) (lf 1098994320709419076) (lf 15906709713) (lf 15906709713))) (node (node (lf 1745045) (lf 112159850332195) (lf 1745045) (lf 1745045)) (node (lf 33539064487963) (lf 1117002668415320136) (lf 33539064487963) (lf 33539064487963)) (node (lf 761939) (lf 918834384642424878) (lf 761939) (lf 761939)) (node (lf 16577781943) (lf 7010591488410552565774) (lf 16577781943) (lf 16577781943))) (node (node (lf 160531180961796) (lf 100067102187574) (lf 160531180961796) (lf 160531180961796)) (node (lf 46734412128261) (lf 7379535382582227583000) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 7822338323837052616762) (lf 1892547) (lf 1892547)) (node (lf 2105569) (lf 9002947957855609290808) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060971) (lf 1117002666804314147) (lf 61026184060971) (lf 61026184060971)) (node (lf 121510062301381) (lf 1008911876090232862) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846250155) (lf 950356289538883622) (lf 16846250155) (lf 16846250155))) (node (node (lf 147339658502148) (lf 3244397) (lf 147339658502148) (lf 147339658502148)) (node (lf 93696104730989123407855654) (lf 100067102031926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470204565) (lf 1135030262674980960) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679219) (lf 7674593206973476683784) (lf 7852679219) (lf 7852679219))) (node (node (lf 48932092846089) (lf 878301993096364056) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723839311931) (lf 1135043455203901560) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056395) (lf 1008911876090232878) (lf 2056395) (lf 2056395)) (node (lf 9445854497302812229816) (lf 8707800032884510294036) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10847144907794593103878) (lf 136350985904248) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302198343) (lf 8265042148516679974936) (lf 5302198343) (lf 5302198343)) (node (lf 7852564517) (lf 9150485886046581620800) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 140753863868476) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (node (lf 61027123585039) (lf 1117009268907638868) (lf 61027123585039) (lf 61027123585039)) (node (lf 100949364644899552838074382) (lf 1135043453861691422) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307900154029) (lf 1071972721200316458) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 97316511015049) (lf 3408249) (lf 97316511015049) (lf 97316511015049)) (node (lf 9076653869361651925142) (lf 116557896908846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777863) (lf 1135007173199233078) (lf 1777863) (lf 1777863)) (node (lf 13724936103172250566740) (lf 1153022668803866632) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 2080595987) (lf 1008913529116033048) (lf 2080595987) (lf 2080595987)) (node (lf 106115691405495) (lf 864783497632940056) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810645) (lf 8264979114614571089974) (lf 1810645) (lf 1810645)) (node (lf 68727732084797) (lf 1153019372550635562) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 128104984289447) (lf 918834390481076278) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874309) (lf 11544100894) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 7822338331533634011208) (lf 7047274567) (lf 7047274567)) (lf 3227925))) (node (node (node (lf 110510650499207) (lf 3375445) (lf 110510650499207) (lf 110510650499207)) (node (lf 1466419) (lf 918817896531591192) (lf 1466419) (lf 1466419)) (node (lf 1513262256791076936) (lf 837769597523804214) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1958119) (lf 1098994319501459506) (lf 1958119) (lf 1958119))) (node (node (lf 7748434236364146507923) (lf 10939924510) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107875993) (lf 927843787484020794) (lf 101717107875993) (lf 101717107875993)) (node (lf 8120967257) (lf 1008916279237279816) (lf 8120967257) (lf 8120967257)) (node (lf 16443547861) (lf 140749836845068) (lf 16443547861) (lf 16443547861))) (node (node (lf 1581209) (lf 113262784528414) (lf 1581209) (lf 1581209)) (node (lf 12953575601) (lf 837753097467314200) (lf 12953575601) (lf 12953575601)) (node (lf 17248821457) (lf 9150512902146787754038) (lf 17248821457) (lf 17248821457)) (node (lf 17248936127) (lf 8560172052492199690288) (lf 17248936127) (lf 17248936127))) (node (node (lf 8560081976655523119240) (lf 1008913531397734458) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595131529) (lf 112161729380382) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196222757368004680) (lf 9298276018015710412876) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3195173))))) (node (node (node (node (node (lf 155655) (lf 3162407) (lf 155655) (lf 155655)) (node (lf 10994520702000933650442) (lf 1135009371618508858) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8560262138234951729288) (lf 100059182383134) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257833) (lf 9298276029010826690656) (lf 15638257833) (lf 15638257833))) (node (node (lf 92919001325701) (lf 3539285) (lf 92919001325701) (lf 92919001325701)) (node (lf 12550856883) (lf 1134990678645768216) (lf 12550856883) (lf 12550856883)) (node (lf 14027448521) (lf 1116992774421282870) (lf 14027448521) (lf 14027448521)) (node (lf 16040960233) (lf 1071972722139840568) (lf 16040960233) (lf 16040960233))) (node (node (lf 1243039678052057092) (lf 100066498052150) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711688377) (lf 900825488254632000) (lf 16711688377) (lf 16711688377)) (node (lf 15101272277) (lf 1117004869317623884) (lf 15101272277) (lf 15101272277)) (node (lf 8121147447) (lf 1098992666072973324) (lf 8121147447) (lf 8121147447))) (node (node (lf 12953264273) (lf 138551552344094) (lf 12953264273) (lf 12953264273)) (node (lf 17248559289) (lf 1116976278525034520) (lf 17248559289) (lf 17248559289)) (node (lf 876647) (lf 9298276005921082507318) (lf 876647) (lf 876647)) (node (lf 140754267586750) (lf 855785088431390776) (lf 140754267586750) (lf 140754267586750)))) (node (node (node (lf 1335443) (lf 3162419) (lf 1335443) (lf 1335443)) (node (lf 130303739125925) (lf 1135012667535654947) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 900822184887795742) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 950352989393338382) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403045515) (lf 3260771) (lf 10403045515) (lf 10403045515)) (node (lf 101167016476820) (lf 100066833596470) (lf 101167016476820) (lf 101167016476820)) (node (lf 1745107) (lf 927851485676027976) (lf 1745107) (lf 1745107)) (node (lf 17248886993) (lf 828737101985054728) (lf 17248886993) (lf 17248886993))) (node (node (lf 2080563219) (lf 123156242235488) (lf 2080563219) (lf 2080563219)) (node (lf 105015911276715) (lf 1117004867438575692) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007691) (lf 864793387331960878) (lf 1007691) (lf 1007691)) (node (lf 13872496543863466164312) (lf 140747018305550) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 125905692598437) (lf 105564660326464) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840344261) (lf 9150422813661565763608) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 9150512904345811009594) (lf 1990819) (lf 1990819)) (node (lf 17249018049) (lf 140750239547452) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221568645) (lf 3244349) (lf 13221568645) (lf 13221568645)) (node (lf 61027123601455) (lf 954875282128011340) (lf 61027123601455) (lf 61027123601455)) (node (lf 990906280989769924) (lf 954873077803057182) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68726792429645) (lf 950373881725190182) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 43433863667727) (lf 3285391) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107957927) (lf 113261241565262) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 112161729380398) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315699) (lf 7674638242969750470664) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573028832560988168) (lf 864774695835664408) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564735) (lf 864774695634059288) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 1117002666804314158) (lf 6510321749) (lf 6510321749)) (node (lf 8389615675) (lf 140748494700580) (lf 8389615675) (lf 8389615675))) (node (node (lf 127005875298439) (lf 100066497314862) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893181639) (lf 9150503878454858579992) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 9150503900445091135552) (lf 15638241445) (lf 15638241445)) (node (lf 3326217) (lf 1153051260938453072) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3408201) (lf 13355835527) (lf 13355835527)) (node (lf 167130062790702) (lf 1135030262339436640) (lf 167130062790702) (lf 167130062790702)) (node (lf 131405532717199) (lf 109962706878536) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980484269) (lf 116010288382000) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879456905) (lf 3187075) (lf 11879456905) (lf 11879456905)) (node (lf 35737953558553) (lf 864791193677463606) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728663) (lf 1008908582655885370) (lf 1728663) (lf 1728663)) (node (lf 16980549875) (lf 7674701293364533772296) (lf 16980549875) (lf 16980549875))) (node (node (lf 1532059) (lf 13087604766) (lf 1532059) (lf 1532059)) (node (lf 1581121) (lf 1134999475275661336) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 7600923349557583544374) (lf 778319) (lf 778319)) (node (lf 114852565098911132447113276) (lf 1153025969620500522) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 97318121808009) (lf 1135007169977434147) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135164195684672269221896) (lf 109962437656606) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 8265096218100487585864) (lf 15638257863) (lf 15638257863)) (lf 3408153)))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 1106053) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 918839882200645667) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302231115) (lf 116553870065694) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 950357387037261832) (lf 15638241481) (lf 15638241481))) (node (node (lf 110512261243017) (lf 3391835) (lf 110512261243017) (lf 110512261243017)) (node (lf 16308986035) (lf 100065222246430) (lf 16308986035) (lf 16308986035)) (node (lf 123709085556937) (lf 927843789094633530) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248936169) (lf 129756532932668) (lf 17248936169) (lf 17248936169))) (node (node (lf 14295408787) (lf 102264245608506) (lf 14295408787) (lf 14295408787)) (node (lf 136902151184553) (lf 1008911879311720512) (lf 136902151184553) (lf 136902151184553)) (node (lf 15101272265) (lf 1117009267364134996) (lf 15101272265) (lf 15101272265)) (node (lf 2040055) (lf 7010510423617259749390) (lf 2040055) (lf 2040055))) (node (node (lf 352291) (lf 100066833752118) (lf 352291) (lf 352291)) (node (lf 581699) (lf 7379517368183718068248) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 7822284280641524072506) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 1153025970560024632) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 872488965) (lf 3309875) (lf 872488965) (lf 872488965)) (node (lf 1062946280693907620) (lf 918844286085726280) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939109294114947140) (lf 1008908577555300382) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 140747018493966) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3211625) (lf 13624500363) (lf 13624500363)) (node (lf 134152767963284) (lf 112161461502028) (lf 134152767963284) (lf 134152767963284)) (node (lf 1744981) (lf 1008918477992099916) (lf 1744981) (lf 1744981)) (node (lf 1153052362330144976) (lf 7231763262812585050120) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10268893319) (lf 138548129792035) (lf 10268893319) (lf 10268893319)) (node (lf 138001528610987) (lf 1117005966950203470) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810643) (lf 1008908577555300398) (lf 1810643) (lf 1810643)) (node (lf 13872496542763149099064) (lf 7674593213570546450452) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 15369347237) (lf 112161730093132) (lf 15369347237) (lf 15369347237)) (node (lf 117111747289221) (lf 7600923333064909127704) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 9150593969139103825978) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 140750642249788) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3375425) (lf 1105927) (lf 1105927)) (node (lf 61026049810471) (lf 954876383787122766) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472298815684) (lf 954875276826345502) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1639378441399517260) (lf 950360687853895722) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 79174434898054) (lf 3178869) (lf 79174434898054) (lf 79174434898054)) (node (lf 105015642841255) (lf 138550009004156) (lf 105015642841255) (lf 105015642841255)) (node (lf 974931) (lf 837769597792239670) (lf 974931) (lf 974931)) (node (lf 66528306159701) (lf 7010591485112017682440) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14563877013) (lf 918841536568459288) (lf 14563877013) (lf 14563877013)) (node (lf 35738356211759) (lf 1008889885857398808) (lf 35738356211759) (lf 35738356211759)) (node (lf 8389369941) (lf 1135019264605519918) (lf 8389369941) (lf 8389369941)) (node (lf 16980598971) (lf 7674674288259443916838) (lf 16980598971) (lf 16980598971))) (node (node (lf 1035927981061849222) (lf 109964249595950) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893165191) (lf 9298086838244058185752) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 9298086860234290741312) (lf 16443547845) (lf 16443547845)) (lf 3260685))) (node (node (node (lf 40133852209159) (lf 3391821) (lf 40133852209159) (lf 40133852209159)) (node (lf 11879686313) (lf 92369178460184) (lf 11879686313) (lf 11879686313)) (node (lf 1071971074416623758) (lf 123156846411872) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 139104127393965) (lf 1062965522348212272) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 936845489248256136) (lf 3416479) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1405158271937331224) (lf 954863186225037366) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1108004269683425430) (lf 918839888643194944) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16980582645) (lf 8781587002582412951560) (lf 16980582645) (lf 16980582645))) (node (node (lf 1810581) (lf 107214597963806) (lf 1810581) (lf 1810581)) (node (lf 35738222010417) (lf 864785696656195608) (lf 35738222010417) (lf 35738222010417)) (node (lf 12986944728738600517712) (lf 9298023804341949300790) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1153060609606975724) (lf 8781478938181588418608) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 128104447385737) (lf 864793387533336634) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 123156577386526) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 9298276015816687157320) (lf 15503777959) (lf 15503777959)) (lf 3359007)))) (node (node (node (node (lf 1597573) (lf 3260715) (lf 1597573) (lf 1597573)) (node (lf 129205167022219) (lf 954868679756480547) (lf 129205167022219) (lf 129205167022219)) (node (lf 15772262603) (lf 837769590141796382) (lf 15772262603) (lf 15772262603)) (node (lf 16712016073) (lf 116009617113100) (lf 16712016073) (lf 16712016073))) (node (node (lf 7379454317793297612932) (lf 3408225) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16443187379) (lf 112159850332190) (lf 16443187379) (lf 16443187379)) (node (lf 14027432081) (lf 1135009371954053178) (lf 14027432081) (lf 14027432081)) (node (lf 17248936113) (lf 17181597756) (lf 17248936113) (lf 17248936113))) (node (node (lf 14295441557) (lf 105562780491840) (lf 14295441557) (lf 14295441557)) (node (lf 34638710399027) (lf 927851484065415240) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564270233) (lf 1135043457082949752) (lf 14564270233) (lf 14564270233)) (node (lf 16577880247) (lf 792711603769704462) (lf 16577880247) (lf 16577880247))) (node (node (lf 1400995) (lf 102265856221242) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 9150404799263056248856) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 8265042167208377647162) (lf 1876163) (lf 1876163)) (node (lf 2105593) (lf 1153029269094957112) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1409392645) (lf 3211577) (lf 1409392645) (lf 1409392645)) (node (lf 26941189349415) (lf 954873085252239432) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082885) (lf 918839882200645662) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846282987) (lf 936830091924209684) (lf 16846282987) (lf 16846282987))) (node (node (lf 1207006482449645572) (lf 3342697) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 34638441930791) (lf 136350717313144) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762089264516544363790356) (lf 1008922876038611028) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153052362061512880) (lf 6789140484234552836104) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 819738705199775878) (lf 107212584501272) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1126004372998078618) (lf 1135023663994601556) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728715) (lf 918839882200645678) (lf 1728715) (lf 1728715)) (node (lf 141303956185273) (lf 936830091722719252) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 56628540203047) (lf 123156846370912) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670170696942895236) (lf 9298023787849274884120) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 7600959383852160712768) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 140753058463804) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 2617368583) (lf 2617368583)) (node (lf 34637770711055) (lf 1008922871206674467) (lf 34637770711055) (lf 34637770711055)) (node (lf 100948774286038799349235726) (lf 1135023662652096542) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726061) (lf 950373881993625642) (lf 15906726061) (lf 15906726061))) (node (node (lf 113259362508934) (lf 3309941) (lf 113259362508934) (lf 113259362508934)) (node (lf 135802505322663) (lf 109960827043886) (lf 135802505322663) (lf 135802505322663)) (node (lf 974871) (lf 954863188104085558) (lf 974871) (lf 974871)) (node (lf 13724936103172250681444) (lf 8707691939896383438856) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14564139161) (lf 1008889885857439768) (lf 14564139161) (lf 14564139161)) (node (lf 34638576148511) (lf 92369177657368) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843421) (lf 7084387493895012302902) (lf 1843421) (lf 1843421)) (node (lf 16846315707) (lf 7674728331454972461094) (lf 16846315707) (lf 16846315707))) (node (node (lf 128104447402149) (lf 837769597188259894) (lf 128104447402149) (lf 128104447402149)) (node (lf 40136939708425) (lf 9150593950447406153752) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 9150593972437638709312) (lf 1892455) (lf 1892455)) (lf 3244303))) (node (node (node (lf 1188989885655097350) (lf 3457359) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 11879653521) (lf 837753103238774808) (lf 11879653521) (lf 11879653521)) (node (lf 53331750412365) (lf 105564391079982) (lf 53331750412365) (lf 53331750412365)) (node (lf 1648378493627318318) (lf 950367285460631602) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 3422740499) (lf 3383707) (lf 3422740499) (lf 3422740499)) (node (lf 12416639129) (lf 864793392700719162) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 1116998272247857216) (lf 8120901717) (lf 8120901717)) (node (lf 139104664461525) (lf 882806686598234124) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960982613777399822) (lf 109962102112286) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691389105) (lf 1116987275789402136) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305041) (lf 7600977392753112088630) (lf 15101305041) (lf 15101305041)) (node (lf 1153060609204256988) (lf 140749300006960) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 128105521160329) (lf 918841538850160698) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455598217) (lf 100067101294622) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500738633) (lf 9298113888429124780108) (lf 66527500738633) (lf 66527500738633)) (lf 3490079)))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 1597575) (lf 1597575)) (node (lf 8633913990596238000266) (lf 1008911880586788928) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634004080183119200394) (lf 954863182198259742) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150634525732254580904) (lf 116010825220108) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1006739467) (lf 3514795) (lf 1006739467) (lf 1006739467)) (node (lf 12416491669) (lf 136349106503710) (lf 12416491669) (lf 12416491669)) (node (lf 1728595) (lf 1008911880922333248) (lf 1728595) (lf 1728595)) (node (lf 15906709681) (lf 1062977069569114216) (lf 15906709681) (lf 15906709681))) (node (node (lf 1237015) (lf 112163273441356) (lf 1237015) (lf 1237015)) (node (lf 34638576115755) (lf 1135017066924834888) (lf 34638576115755) (lf 34638576115755)) (node (lf 761931) (lf 954863182198259758) (lf 761931) (lf 761931)) (node (lf 2039929) (lf 7231952417295469838350) (lf 2039929) (lf 2039929))) (node (node (lf 160535408844834) (lf 100067101401142) (lf 160535408844834) (lf 160535408844834)) (node (lf 97926681079912863791333380) (lf 7527109335172172431384) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 8265060181606887161914) (lf 1892515) (lf 1892515)) (node (lf 2105537) (lf 1153035866164822072) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 4630683653) (lf 4630683653)) (node (lf 34637904994343) (lf 1117002666804314179) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323589) (lf 1116998268757737502) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 950357389050527782) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3260781) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 102266125287482) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406084) (lf 1135043456814514296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 111830139851395719213236274) (lf 6789167505832317108232) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10330428896601853558792) (lf 837759151089598488) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 173727132655674) (lf 92369177526296) (lf 173727132655674) (lf 173727132655674)) (node (lf 1663131) (lf 1116998268757737518) (lf 1663131) (lf 1663131)) (node (lf 9187586568371679461560) (lf 8781587009179482718228) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10847144912192639614982) (lf 136350985551939) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6912811079) (lf 9150485864056349065240) (lf 6912811079) (lf 6912811079)) (node (lf 6778560549) (lf 9298059838636526469184) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 8781587035567761784900) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 11208302727) (lf 11208302727)) (node (lf 1450033) (lf 1135023667417153620) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 11544100910) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484325) (lf 1098994318964588586) (lf 16980484325) (lf 16980484325))) (node (node (lf 114908697059465) (lf 3424633) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076626847213796245654) (lf 123154966773806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023641) (lf 864793394579767354) (lf 2023641) (lf 2023641)) (node (lf 139104933028083) (lf 882780298319200264) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2080595979) (lf 1116999920173121560) (lf 2080595979) (lf 2080595979)) (node (lf 12953575611) (lf 918826693161484312) (lf 12953575611) (lf 12953575611)) (node (lf 16980353229) (lf 9150422830154240180278) (lf 16980353229) (lf 16980353229)) (node (lf 68727329366077) (lf 8781478934883053535274) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 101716168335497) (lf 918841538581725238) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120437257) (lf 11274666014) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 8265060189303468556360) (lf 7047274535) (lf 7047274535)) (lf 3277077))) (node (node (node (lf 92919001325703) (lf 3391829) (lf 92919001325703) (lf 92919001325703)) (node (lf 11289668611578869858322) (lf 927825095786348568) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1513262256791060552) (lf 864791195288076342) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16040911055) (lf 116010825252920) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 13087408158) (lf 1220629) (lf 1220629)) (node (lf 136901614297257) (lf 954865385248292922) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510288921) (lf 1135017068803883080) (lf 6510288921) (lf 6510288921)) (node (lf 9298276040563618513108) (lf 130849266171916) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1843353) (lf 116561319460894) (lf 1843353) (lf 1843353)) (node (lf 141300197744817) (lf 864774695634190360) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214430691536) (lf 8265096208204882935862) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 16846348479) (lf 8560226095687728234544) (lf 16846348479) (lf 16846348479))) (node (node (lf 8560118005452542083208) (lf 1116994973108994106) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035209) (lf 116559775957022) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621361843598311496) (lf 9150593980134220103758) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p30897 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x102c18b86dc8817194410b90451d8219247788ff31d7a194480c8ed3042e3b9c15b86491de217440c68d071d6a064c00880a903623ac40f4829b00ae3bac765840b01ea26b2824c7b710593fce0c982191fe60a6c0b38336a02f096412b9016a08f087431d8eeea08b194480c8ed3042e3b9c1b48ebd031a092c18c90438b1a3aaa4d6d02d04fd1636050833f040e40f442142178c923bc48198ee11dda085c76086271d7a06346838eb50ca24064769829b1d9603d415a831b04fe20ac3d98815135a083210bc6491de240cc2e88ebd031a341c75a865120323b4c0c98217036207a414d8eeb1d9603d415a9043013a02a47588eab00ae00dc20588090f5e1eb4414800d0b1a0a0a821ceb51d9603d42ef818d1c2a087410c85a30c7e18ec18a832d1dde09fc41487af101206ec205825b009e3ac401580fd09d611a406c42179dda064c008804d043a3aac77484490c7610b410b8eee8dbb0a6c76546499d7a341c75a86510d96192436e8eeb03d2331c77484b30d3e340a81cd03d0f911b7677086dd0ebe40e236ec65120323b4c39285af0bbe1b742fc5041872601342e983b4a07f3bcc81dc77d1ddd1f8625784b31dd21f6e1c9804d0ba60eda36ec65120323b4c39285af1a0e3ad445787af0f961f6c42288d10dba12bc2598ee9072601342e987e1077122ee1938fd68fc33b842108eab068a00dc76982e7020a002c05a46499d7a341c75a865120323b4c3f081e91dd616bc39285df207612bc2598ee9072601342e983b9076e10841e985fd1dc222bc3d788bb1de61a8c34b8eed1dde1d7c3118648a0773af43f081e91dd6177c32890191da61c942d78d071d6a17e40c688ad115e1eac3d788070fb6102c0008007020d22ce28584c48fc3194480c8ed3198e3ba42dd903b1dd61c942ef87e1100e1eac45685f88fc33b4c2ef818d0816015c75885f911661edc41c82f106ce038413d47bb8f761f8281dcd071d6a19446638ee9096640ea681ceab1dd238547768449085a340c2ae84c6a07b239c408503b9dc23aac77486cb0d3e1aa477684490ebe10b46848d030aba1dda683cd0720733bb4819c6a31de540b640488e91051341e75580490ca240647698299054a3b847658ef10ebe064435e85b51a0e331c0e881e91d7a3bac15a87250dae233c3d58807104e102c00382829a0f3bc476586430ca2406476981931dd21124216902d036207440f48ebd1dd60ad43928cd51a0e1c4c16f84e10e7d40b632881ab18d140ae0e6844f80320872224c44f0a621122814cfeb02e119468148ee90ba608a47768ee11d56088c76081ad0142189c8158eb5205a3b2c14d8ef10b6a3bc43af8eb5006e02843138e152066194481bc0bb206b23043e8c8930fa140ce1c98421076a0ee4818c509205f1574261502d806e0e4c050818f063603d410688110f561f243ec80bb020e108425783b8a057189c0c7829f05320a947698ecb1de20c6c2da875f0d7a083440888150f561ecc42188cf10560d0436b82e9050140a675582231d8202841148eed0c4e063c77085b7085a00ec8148ecb0636083480dd01b102140a601d838d05320a6c75a8ef1096602ec1d190278f9a217e46c885ea0371eac80d501983ca064c6638ee92032004401680491d6a0a4c1508ecb1de23b840c880f50d7a12cc08387d90f56209c1428315063608647605025814202ea80cc1e5198e3ba40c981b1053e0a4c15085930b56173475a8ecb1de23b8477680f50966064435e875f0db6233c3d58827050a0c5418d821b1d81331e0c9804d0ba606c24d6c0a11d55085e66389af049e096c7608eb1042e02a410c42178c763bbc31a8eed0c42331c10b8ebd203209647638ee7064e3b2c4d6836319a926b64d682b51da631a40f28eb90b7219340cf9023917a408646c87fe842f18ec31f8cc72042085c77786351dda18842cc89af00ca073c0e690231dce091c76381d103ba3ae477585b90bb2193445c82770f56034c46284510ce9408e03282c906ba3b847698cef019e0dbc0708ec6a0433ac42368d01018e2ff280fc5b9007a068a80ec63f015e087a80dc7c9017522963d988a50b1d406675e89af04be331c1fc82410486405e7588eef0152405631d821ca027193440888e7117140460c78057049a06f2807c8f70fdd035e26c87f311c2222a06ac0d50032035a806c2e905da2d62805c0530bbe06f2804c1ad02320aba803c0af0a85401636285c30dfd400e0b28170a00302a431a82209fff0dd47fec8df11c2214a7fdc57b0af21e1429e84689ff30c6c661486b919621aa1fccebd1d8e08dc76043ed87f20fb42774ff7864e0a442d082209feb168410d4ff38c7a08727f8c33b1fdf1d643ab85a88817177c0df4405881613742024639872612f42e783b88c6f18e431b85429fdb145c0ac4feb82c605940154fe9912e1806477887e8bff18042c085fe9fcf23bc44b4431881e10c27f2c193032a07fa7f1c4ef0efe150a7f0c309022e05627efc3c708dd3f763aa8788891f123c2aa857e9fb71d3c3ba4fd9882a11127ebc63b04413f562b4850502420bb40bc81470cd71fbc47b87e4866b086410e81670c7a18fc2a14333866a1504199465b8cb619ac2d44fd38a0a0bac3954fd186a23f327e7c56509e6151c2b84fcd825605d22b6c4ff0ad93f2e0c78253063208227e4c18b0341) (ReplayFast.packedGroup 6 0x3302221c827042e3b1c22180a901de3ac41228aba888720b43d5880708860024769802d042e3b1c31a863b1dde1acc12381d71d7a063415b85e1037520b641382171d8e064c40e882d04c6091c823482d842e3b1c0548eb1048a0982221c443104f069401647ad831a0ad414041ed91ce2074130400983da18ec00441ed805a07b410b80090c6a1aca004c009005a069418a819304351dbe3d6800c80131dbc00487b7805a074c75e818d05420a7c7788eb50d7a03d41424009805a074c75e82171d8e064c004824104863ac477780a90c76069410e400980120a847784009805a074c75e88290f5e20240c681ed1dd6177c0de80571d6202a4004882d0f6e229c41387ab1086064c2d786bd0b1e188410e82271dc23bb43af83428887064c10e443b8c7a150a1d1c8d311b222f21a0c8d111d222ba133c4430876150a016c2671de20e8c76988c30682012475a82671de2013477484b31dc200b400883a31da606b41498ecb032203d408387d90f56209c142831b20aa3b0246bc8e7104d1fb60a387bf8f7e1fb21a0c3411de5230e35e876f85263b2a1a0c76f068122ce36d81070f76235a3b7c76f1d6a0e8c7698ee104ce3bc40c985cd0362089c1498ec120a63b2c0c7831b0d7a03d414287e1114720ac46c88148e6f1084830437b8c461764325858f1172239c451434184ce3bc47708eed0ebe16d43b78eb507463b4c1a08eeb0e6e1a3c77782930c463b2c32581910d7a03d445c88bd0f561ecc41387dd050a0a0c18b82b11dce0dec7558313006e04e4082434184ce3bc47708eed0ebe3ad41d18ed3042e3b1c2f986b305263b2c0c886bd01ea1df4773831706d60a141a09057104d1dbe1d1829f1da516363b785330eed161601b80b287470e8c1338ef11c2a3bcc2c6804d00923ba475a84b30b0a1a6c77545858092013439281ad0b09163677082671de23bcc1d182171d8e0dbc45982271d82414c0c7858d05323b2c35e831b0fc220543d9882b05020acc773838118ed163675583a31166089c76080a1031e414c77082171d8e0dbc75a80370b1a0c6481d820b10221eac4615061895e12cc826c3b91dd140ee7738d039de618a481d48bf87260ee21d1c3a3009a0e4c10b8ec71dc20dbc1338ef11dda1d7c68181af0b6a22fc21083b9208212bc284906105323b2c35e904d0db5418670a902e917f085c7638ee106de099c7788eed0ebe16d41a288bf1091417e3a886c887473b841338ef11dda1d7c2da8eab1dd210b41d188bf8f6e22fc32943a39dd23aac776842d04ce3bc410b8ec71dc20dbc3af83a31d6a0a64765844910920d0418b8ee71de60e0464c43a3885a00ec1c6875f0b6a12cc1a283a310be211a681c2671de2331c4598ee900923ad42598d02a0af239c421504d91a61ecc42383449167085c7638ee106de099c77881930362171c2e68eed0ebe319463987a30d71161663688b318e1099e770858504ce085c76382a11da60dbc19f88450dbb1ebc40f826284cf0c542c282170dba3b1c0c9826701523f5c1108eef0b32417475e818d0bc20a8414d8ed31d960dbc82b904ca0bb01940e642679d56085c7638eb1013e0a941508eb51da600dc1b780b304ce41663e588e9103d161636e82171d8e064c2c2831520ba3af482c81cd003201947eb8eb104923bba82ec2171d8e064c121824120b73bbc75880a91fad416610b8ec7032616642f582211dde02a41248eb0a0af0ac415a8ebd0392072c00c85990441161675582171d8e064c15282a105363ad47698ecb006e0dbc0c880f5067e210c42288470f561ebc3d98827115e1f743248285020a0ac415a85850b120bac75e85f9039617a4775505583260c5410c46dda0a63b040c782171d8e3b8436e87e110220a843d58ed310860dbc19f46dd9d820c6c36e50539d82085c76383f90476414c0328eb0a0a73b0410b8ec703260fe411e81cd0bd63bba461c7c901651ef63de88c2a09b4134131505191ce201a809c0a1085a404c106504f8d123bca826c8210376202e3d9880a9157163c3de88aaa0971df477946318c6218ce3198542a067098c80cc80711ce20720e3c5a90056071c2d4802b0e3a405e09a82e0919f207413247e19d5602841034651901216ae4748812842f19440c9821703a240ac76087e11dce16ac0d8800f03920b3c76588cf1a0f0c6c77048cf8ca2085c8158ec103a21f8477381930b5606c400781cd0bd63bbc31481c9059e3b2c75580a1056241346838eb50c9220ac3d9881504191f8610b904d202d16ae6838eb50ba23bc4328821703a2331c2e384050fc240647698eeb0e4a16ac2c8902b1d824134774803f071a064c0e581cd009e019475880a32066411477382cf1d9603d435e800d0db2233c3d450338562341c75a85d11de2194410b81d1198e171c20287e120323b4c77587250b56413480b8ee7059e40ca815c1d10326412c0d885910b2640aa826c1d10ca2064c0c781911d823b2c82581b10b22164c0e582870435412e0078011039a166410e504586323b82819cecb0d7a192436c8827119f239c46750179a0e3ad4328821703a2331c77490171de212cc8198d02a02f341c75a865120323b4c14d8ecb1dc203d418b82b306d209fc41387ab1fe7210c19f49ad8c6a087210bc2171dc1192607a827e8817092c80b8ec0842f085c77386491de2)) (q (ReplayFast.packedGroup 6 0x1fec194cff9033906ee19482d11d8240fc0048eb9031618a412785e1077206ec47388090ff623a4409820b00061d0a194c37d1c2a0ac4779832901c20d9406a818906561dec2ab857b0a8602ac23280cf0e6f018c27746bb89ba137c7fd463d918e2122194c32906c916563a487708977028c126820a8773093c2f0903a83830adc0e042d383320b3c0e542d18332002475c818b044a3b847768eab0b7200e40d187ff1002236446388bd0fbe413c3f08eb505a2092c1488021002600a40788221020e164c31084af0c9a1084216904c85a3002475c818b0b7200e40d18801118e23543ff88d90f9a06642ca85a10b4a1aec36282211de2004404e875f0db61cdc05d424b85623aac0048eb90316089477685b900720fe40d187ff11b21f343fd88e7100e066470a824b0022009404e821501760abc210842d1dd2173c1dc83b50b5212ec2eb871d0792102427785e90bc60b4475e8eef20a63b9a125c2b11d563b840048eb90316089477685b90072068c3fd88e7100e1ffc46c87cd033208847eb863d1dde4154773824b1d7a0b4c3c6424b8332178412550558562002475c803903160b3c75e85e1037e001405947e180123ae40c582251dda16e475580391dc2068c3ff88d9117a0a743f08ef09fef066416782911fee166c00c81cea0a7062c12c81baa09f002475c818b0b7200e41fc8ed303461ffc46c8847062a0c9c7738369067d0876054821ca08f158c3b85045900e20440e05043a07a1fea430c89310c1340e681820c9a0f41443fd424b80123ae40c58807102206ec0e082591d823f5c77741c184960c6410482070b0e00140e048bb8bca16a2453c3d30bf50fe60048eb903160a5c77885bd052a3ad401e81a30ffe236445e8ee107f21f8677980091d7216f434b86a3114d1ece3af864a87f33b1c1fc87b3062a0b1c0cc80091d721f840e481cf03c217ac7758eef0b6622ec76083271dc23b9c12390429177002475c818b047a18a4414c209102a23643ff819e8fc30c540048eb900ca3ac47708d070ff61ffc47388d91022211c4148ec10476028c3f047b387f20b1c763819900123ae40c587b3117616641108ec1208a166c36281cf03963bc403285bd1d620c0c051819f1dc21fec47388110fc20c641b28ee6a08b22ec0cc82c70b32088476087b30522006c0e78d070bae17ac3fd8eef11ce18a446286768b3306642cc85a1039e006c1484fcb9dde3b9c3148fcaa087341c1b586dd8dba1ff245dc2c71163066445847b383321ecc458c0190042073c2cd82908f67066445881cf003601941488eb10b4208ec3d948b18b3217ac1108eef047a3b021fccec703323af4458824107f2090c11f8eb11dde3b9c05488ba916322c447387fb1a0f002475c8d07052e3bc27fcc0091d7200e47554d07831616f40cf48b19d7a06640048eb903160a5414b8eb51dc23bc44588d071d8220b418c8ee71de61df477785e10c5240ea683c0091d72062c770803d033a1ffc46c88bd0b7a3fe431d8635114f229c6834ff980123ae40c5803d033a1ffc46c87cd1d56234475880a90441341e7768eef0c97188c32548d1813e02ca458c0091d72062c7638eb5007a06743ff88d9108e3af418a882d10523b02416c811100e08241038587000a06f2414c315064e3b9c1b5833e904f1ffc46c8847067d1f860c582068f67088476047ad8a1213ba3a1c00908863ae239dc7fb00123ae431cc0390887062c0ce4217807207b60c585b3034500b6025863880130024760802d0c4e3bb4314904f1ddd00b6016844303ae3bac10b85d91dde3b840f68d0684c71cec26f8742842f3b84016844303ae3bac0e98ed3042e3b1c1b787b305363bc42d7872503da3b9c16787ad04c617e441087b791b222c23d6c44300123b0410b8ec703261eb20f6c0091d82085c7638239208a07b23d9c2171d8e00247608ecb063607b411c87b31dcd07b601682171d8e110c0e98ed306de0024760818f041207b440847b380123b0410b8ec7047a40fa3d7c16b02d200aa3d6c23d04763bbc75885eb0f5701940e744438f560a4c76588270f5a20543d9882b0f56002410b83f908860c543db47ad8012085c1fc87e08f57002410b83f91d7a3b040c78ed311a21eac76582b5037620243d7881310523b8418d87ad0b1608223d5c2171da63b1c41688d10012085c1fc8ebd1d823b8414d8ef11ff23bb4313875f0f5640ea7fcc02d042e080434388d1042e3b4c00483f91d7a3b047638eef0c523fe40f6903b831e201c40881bd000a082a7fcc217105a3b1a3e5c8e90f95234677082171da63af42f08eef00120fe476088d1208a341a3d5c7ab10860d127fad03f1dcd341e8258ee691a3085c763836f00123b040c790428fc30024760818f1a0e1f82461c81510164042453c75f1dd91ea63d4800c8887002476082931dc23fe47654009842e3b1c0048ed3088620b61b78ee08887209c10b8ec70326110c773882d1d7a229c00c80a901de3ac455d8ac104923bbc31d85eb04360d740e748a7905a3af401681d7104e085c0c9821d0c6a18ec359482d88863b9c41380091da6064c41682b51d960c9c10c84431dce0024769882d056a3b2c19382b1104e064c0108ff5052120b641382171d8e20b405480ef1d62090455d482d88863b9c41382171d8e064c10c821d0c763bbc1218cc506ba) (ReplayFast.packedGroup 6 0x15947e7889511ee1fbc7e58bdd068e04840bc87ff18c61d543c28c5f018e1a046354fcb8f0e1d546318bdd013704843ff40998132003c04d4ef185ce0dc2777c60d0b411bae55186eb02f62d5270ac4cd0ae1340e1a58c5e8dd7340c37585470a963852375c4ff0aca15c444a889711ee23bc3f788ed0dd51d1637186f30b511bae2b28eed18ca1c3c365898913161e5c36f8c730dd61e1c3c283470d02317c6358ee918c60d8c6308bdd0256031c0bc46eb8e8a1d543b1833d18c51b7e3cb870f0dbe1bac3a48ebc9ddb06045514eeb82c215a40ba835918bd3ba63a3833d0ec53b9e2b187729d830a1c19b4ebd8f0a3ae633c867d0b513ad647b88949d631fbc0ba4e1598da1bb4639473b89f2128439d4d0398de23560c18aa291033f3c1b8887f913a219e44f88549093145430b8740906f157c3328772905b13fc2b8482991ee213c1b84827878e1022408c5ed0ec5201e47788ec8fff15a41a6816102e91fae442889f11e61d8a3f3c87f11de219a3d9c8e111011eae25084f309721d0e7f48fce8e7712e40a186f190fe23bc3f346dd8eaa1c3c3cd835f0f0d18863b185710bdb3f9c47645a18e1e180c2d487530cf21e12227c4a70de218dc2d4440b82f62a8a1fcc6df0dd616a21f6c89f0fed0ee6395837f913a227c471432b86e20b4e3f788f7109d0b46098871b05b9068602081a084a714242ae84c084a315641d284c084970bb42828146841f17bc2f684ee83831d5438d87868347238c0cec89f0fd503c62e283ed0c3d008600483f903463af419487fb11ce20444038ed31d72062c0108ec101e23b9c0e08ee081e3068c0108ebd06521fec4738ec105a640fa010c19d1d62068c75e80f106521fec47388c500423b1c0cc80a904423f5c3108eef0486178433b419d83463af419487fb11ce201c0048eb900423b1c0c582410e86015c76081bd033a17847fa41a381e20ca43fd88e7102200841fc819900123ae40c581a31dce0b3c2cc88b1041e08847588ec10fc240fa107c0650372080c0e441a387f23b4c0108ec706da06740d18ec0833b0fe476980211d8e0db40ce80f100423b1c0cc8247048a416a078c3f91da60084763831501e23b9c1b68ee1104e0ca20dcc5e90f55068e11c819d8dba0ca2078c31500123ae40108ec703160c9c76083290ff6239c408904b1dde08f431482088043002475c8eab0072068c0c58021062a0c9c760819d01421fec47388111a05008619487fb11ce201c0108ec1041e3bca010c1a301e206640048eb90316086410d80210152168431d82911fee3ac477782b11d7a096c02b81b8841f068c1bf83290ff6239c34b8eef0c520ee475e82cf06c906ee0568542834706ec77380f107f23b4c0d18ee106d231920d1c20f062a3b9c078819900123ae40c581a31d82092c75e840b0e7620b2125c1dd00123ae477585b303463b0410780f1050e0c54773819900123ae40c5824b039e17ac777862904a620a2125cee707f23b4c0328eb104a233141b48ee08347083c77380f107f23b4c0cc83311dc20da41438cd1056e3af4662824b1dde1e3412e85ed0345092e2f5863b089e073a107cee701e20fe47698ee106d206ec66f8cc506b22fea0ddc3891de5068e3d58eb081e3002475c818b1dc2083c76082251dda3aac2dc803903461ffc46c88bd05a23bbc07887b31de103c636280091d72062c1fc8ed31dc2083c76082251dda16e475580390346200446387df037604e40cc824b06560da4773832701e1092e36280091d72062c1078ec1044a3bb42dc8eab0072068c40088c70fbe06ec09c8199062a03c614e8eb50496041407882908657083c76080091d72062c77082251dda16e47558039104e068a168c20f1d8218ec1fc8ed300123ae40c58ee1044a3bb42dc8eab0072068c3ff88d9108e3bcc3be8ee706d20b44778875f06890b46770820f1d8208947768eab00123ae40c585b90072068c3ff88d9108e0b4418a833e85a31b141078ec1033208840108291053a092a107c20f1d7a0ca43fd88e705a63bbc1688ef285a718a41dc42d187f23b4c1078ebd0efa0caa107cee105a606ec09c83290ff61ff447388e9102220dc168819900123ae40c588490396006c032859b0bd60a447588eef062a028c3148255041d0b4e0048eb91dc2062c13683290ff6239c40882d30bd623547778eb10fc318a412a80a304150b4e0dd81391dc20ca43fe88e9106e0b443fd88e7102209ac0cc81cf00ca3ac41698ee70fc2095481f47e18146002475c818b040e0c541b242d381460d1c12887e085a30fe476982b1059e0bbc1b48ee6837706ec75e82d300ca0b447608ee104de212246ac06510920ca43fd88e71022166c0e285eb1dde18a446a8021019d23560cc80091d72062c1488315041a0274067484986521fec4738811033207340e485eb059e3f2a409c5e903ba4172169c2d11d823ac4169825104aa3fd2169c2d11d82028c0dd8ebd00123ae40c58ee10fc20b3c19487fb11ce204410582070c520c5477785eb05a609ac1b2432980123ae40c583288fc3002475c818b1dce0c6410388110e77239c39d8eaa83770b4476083f91da6002475c832b03763ac43a1c057049a062c3a181bd0b02161c0cf904309751d0e0c588071012239c47487fb1026067c2c184ba8657002475c818b1dce0adc770904511ce))) (q (q (ReplayFast.packedGroup 6 0x94e2538252837306540dc47e1831e1f8210ec197043941760ca905ca003065c8004fd7832e3f5a1d8c39307610ede1c983b68d9312ac36440fd895a03f20d8c1930361073e0ca81ce8433065c10c41cd832a07320e5c195039507260ca81c8898f129c26344c1894e1302262c4a70989107e1cb841e87670e4c1d943b587260ed21e8c39507a108860cb82208437065c10d421f832e087a765c0211d950a460cc829098c71d24631507f86c241fa7fdc7151ff5204e0ca8812a03b065c80e502b844640aa247c50f091d42be3a987510cfa3bbc3a28262a15b33cc261c50b098542468488142a1570584854c3472115130e2ae84a7023a130a853c1730a52115a852c3c709121022851c40f085d130e37a84c28adb13fc2b28147208a15b2850c4ff0fda3f3a84fc41508951fb63f688a0a07f048481f509d8a2a1e8484dc6170e7142662b186ef0e921e3c3b846f7824a0b0a372c6f70dca3ae284bc7490ac61ddc32a8772a12b1b9c75c50798aba129c08e90788cab19544c547778cbe1be43bb5093907a1fc21f9c3f309dd42460928cd0910b2214479508f8e1e0c34846c73d0e821b8c77745718aca15c2845c569024205d21f4c47907d11d363a6874b0b5121a64708868827f411409f47e98fd223844298370a113240448185a89057236441550878e260c043a049898c862622842c6810f0a1e24841c71b06c94206383872c91db143447644b7894212da83ac56920e90fa61de83e896ab142c5aa50678d0e1632829c193055141363c790158e1e1cf27fcc78f03813f7e154905305553f3641982c29ddb20bc3dcc00d11261ee2168c36305a120b62b4882c91db1bec4764d03832e4052639c121028531c625080ff097131be4d68cc498db031c66249ad8ad20d6c7e6489f878e412a442c89f110921ce47b88728293065c4d6413f8292133409f4b55894e2d52128c4a704a1319627084ed0e791db62af86650ed90b4614382d098c71e3c5eec70f0f0d2d56376904c91db129c2ad8ff891ab121c7ef432b8ad20caa168c2f705a10b6e16d88ec85a70d34090837105a61ffa469c50521010b1646a82c4913b41bc39542c59dda0b12205c55b0ee90b161628c7118de319427e856511a6419c631840b18e6152c19e87470ae2188444e86cb0da6227c6368855023a420c5aa82ed1a060dc2205cc6508162f72841c4a705ee14341578cc70989419e46990671d831d540b38ec0a0cf0b146388c6f18ca1594469834706c62f746318161081631cc2a5833d0e8e385431083710d961b4c1768c6d16aa1fbe253855d20cd102e3a4856308162d5409087ff0fde23dc44a8fcf0f2231b437d8770a103050c0d1872a85b723bc46e42d985b213b416d507f8e36416e3ca905aa0fb14cc29a8336a0f7128436984b8a0f31bec2615077867a0dc20e0c363038141d60ba82d306e941ce23180d4a0e30a1c17b82aaa0df180446e46218aca13f42a5862091a73bb44695031894e40c241ec8ef107941b6250839b096920c647b8830a0d72374395488991ee222426c498b8e2a1c642d448d391aa234a414c3511052262a630c27d057d234e63082c518e23194174870718de159427e840b16aa0c4c09288d318e6152c2b8889d1132227c47088e30fd23f4c0a186cb0da603fc63684a70aba131c66382ae91a731bc3c888d290ff21fc1ba48d398c2102c5aa82c518e213f42b28c650e0e2f741a885950d963f4c46d88df11ee23843f7889911a63f322cac5630b2940be253902ea0d3129c833c1130a1a130a832c6cb0e55418e24c850f0afd20a63f7833d1051215e42c885690cf227419e886690ef232c43b50618ac2199482fc4970895416e3a48786a0af1bec2ad8770a0ab12ac2a15053823206c2827c555092a15fa826c55b09853856427885511ee227c3f7889d1c2a05d2416c82d024222840ba87f990b21fe2419c8e11065411644c8eeb91c21fa2635c7110e1a16a2634c5571eb1319e2b18c6686570cac0ba486790ce0dc2633c74f0ee1317e427885511ee227c3f7889d02ea234e29185708dd7236446942c58dd61c3c1628c650f361b746318c5f18d2411439e84dd0a32142c288851516aa31b46378c670a8e1594635856d112a23dc3f78bdd02423baa635c47308f231ac20a904b8d0211a2821c12506ae40fa62fc2c518ca1b74631879b0e1e1bac0c28c6f0a92317c822873d04c613c428c904316aa2f74758c56502c215bc44a88f702420d647585045858a0c1c632504388f6185c6334eb59d6a1fba81fc4ff0aca05847f38174a0771d4c3a885a89ff712ac82f47f78fee219c1b94f7584aa3dd27fac4a70ab2130a162c79705893f2e0b38f818ac205c27acc4a709852a8e2b08483082a111a4c5c12b0ffd2626206844c897f129c25f45a1913e2272162c70f0dd63f2c39c8ff50f0a178c33987870e7a2a8c4c4898b0c2e183434086870d221a4c63385a118be31ac25586c9058a072c7c08c731eb2060c6374f59877a13ec23c8f589f03158c3b64f598ace152c2b88f591f02225412088f710e6116a7fac74918e62a8c7e58533030631bc2a585650eaa318c19e85390dd61c3c39e82e51fea31841a4837110aa227c44e85711f9e13fc6368b551ff3044c2614ff58dd61c3c17c873c9f971c3c28c8b550a1631b42888fcb18dd3f9e33581429f97) (ReplayFast.packedGroup 6 0xe6c1a243bf96de0f0467b8505030633d42a3856f112e180444a84a100422fec0908569077e04ec25b84b90e4622241eb8344877f2dbc1e08cf70a0a060c67a85470ade2264775888f112e18040108bfb0242050c07f83bf09a7158c0b8816719be22dc66243bf99ea151c5b78cf70a0a33e4369872f096a0f841a2c49b19d90ca63698fd280430b144d389ab065215746378345023a3aac010434598de0ca45b78bfb024215a40c18cf5078233dc28282c5134e26ac03684d302760bac08e9013112a225c807886f068a1bf437486fb19f2152c13b8eb91e6209a4410881f204221141df8ced00e2110c796829b1e6e3ccc19f831d062e05d21dfc2770a12094c30d90a504a20e643598cf119de190c8514345823a38dc2ae8cf71e823d6439187250a12222479d8f4319da01541df86330eb63cdc157834503ae211c797880b037d18ce67b89a9134a33e436886cd04ee1a6c3478f311e7a3cfc134862311562092269cc6f00da0ca42ae84a716de2fec0908569030633d41e08cf70a0a0b144d389ab023a404c44c888f09a61b2c37e86e91fa61cbc66885f304ee3ae410182010d6606a40e281c30b5240ec7f5863289a722644348f350aba12bc7ac8f9d098e14241cc8ced0f76134c39083e498df2dbc5fd8121030633d41e08cf70a0a0b94846814718de050a846cb6f19ee141477588990ae9407e44a857498df0ca407f8c6f19da0b942578b6f17f604842b4818319ea0f0467b8505058a0bd466887070f76404e28285748f77225444c888f0f761cb27c4c6811cd71d243c247bb80620f6c4448277094a39ac08382690f76208a637c55d030633d45b783c119ee141428482511eb233bc36585490ade22644478c6e8dcb1b943c24f45881e1152637c2c516de0bd47e98cd086532dbc5fd81210ad2060c67a83c119ee14141628cf3065212842a3806d0ade225444b88990c02223c7758c6f1f1212dc25c8143073200d4369872305d6222466883bb00aa0f5c03a8ced0f82101420187fd108a137c2708443068a3d1479b829903ae0b7a7c4c06d19e6151c5b78505058a04ec0188f890d9612d41cc901319da0f843975013880a3fde2f9872e9f1303fc6798f9d0da612cc7c88f89055e0d14781884b08421f4405e8ef898df2dbc1e08cf70a0a060c67a8cf30a8e15bc44c8eeb111e225480784a106522fec0908569058a0b940a182f519a21c1c444805518de0f6c3964c6f96de26a44d288f702be31ba7f0c2c516de0b9417f90909d5f012c1da4ea9874a317e30e840487832dbc4d489a503062fec67a812109fe317c07180e901da130c6798fe10a8e42c444a8899201e21cc4348eeb028204040818ea519de3fdc24d8ced07363aa475783c107cd3a964d489a50842124c2418ced19e20ef446680c5018e03043d487c9103a02d41308ea49fc32dbc27f82c51352269467985472162225c300849719de3fdc24d8ced00de01c41cd84b7027604041858f1f1fc23bda7fbc2c506163c0c101861d1e5717141d84f03835606a445f4c5f98be130c194cb6f030633d427f8bfb02420b144d489a519e6151c858856d11320b944348eeb028203fc0808103065233bc01080db010602341d98ced07360f9c7818f2b07830f047f0c8d1013e1ec43e64021804200241534329934e26ac210856106523aae03d808320510ca61948eab1ddf200c70ac7d10179317e0c18cf517f6130c62f4c6d877a31b262fcb6f09fe0b1467985472162225444b900f10e6180462f8ced1c2a33bc1cd84b7096a03fc09d86cb06163e44758d041055d38565b78c5f19da01c403781210842385425b839907ae2a8c6788c6d98da233270acb6f02420b144d489a5027604041858ef9017a1f343d8815f013e05ca62fc06d16de048416289a9134a0f4c28a861d214a10242028cf107760e6446684b70182031447bc03102021dbe03a876f0f8123be0218047098123a609a88e780c213ba470c5530afd237e099802a889f1b8422748d98f2e4232466c567214d232e2db90129193146484748c78aca317a462c5651c290cd60cb8334916f13fc75848a98f2e3bba3d5c5470f55227e243889e834316fc0d04893864e3fda325c5ad0c9512ee0c684ba8c93064432448918316407a42cc50d1fc105de2b481768aeb15942ba428383220a0a140c19105010a160c8828484ff064413f41bd831a06f2105c18f0415081e0c78206841b063c1064209831e08221cfc38d073d0e861c683a0833f062c0cf44578ace115a25cc4a1097112d625084b48ae715942b941738ad205ca0bcc56902f111762b3845c88b7159c22d44558ace115222cc56708b1210642c88408f6323643d847dd91b21f723e1c8d90f851dbe474876e90bb23a442e484591d221123fec8e90ff921c646588708d7f238435f44d991c21362447c8e111bd1ed647787b490df23bc437486591ee219241dc8f71075213642688c8911b213445b4863909a218a43dc89310f51f1644987c49073231c41c47df918e1f7a1e2c8e707891ea647387a89117239c46247d591ce1f5235fc8cd0d7d163e454858e8a5b22442964865911a14b23dac88f0a59136644584d8878b21941e2400d8f6a00323d8c7b1001942d62ef81bf831a06fa859c12b02eb15a40ba50b189fe15be2b2856e9fa71c1c7e94fd18ad23f42843c519210d)) (q (ReplayFast.packedGroup 6 0x446e4548262a1df17a40e75097815200aa17dc021030a008484b82faa1c712042365095a12a1e1284bc5950ac61e543a487730b92060437390969d7b195475e50978e92438c3c289011206425a871c90112063ae282dc5950ac61e543a487730b92059c1af8fdd0672416c317819709ca262c86fc3970a850bee17d802121be43bc01090e321c9445e1ac8f28a1c7060456490eb0302048438d83610f3e3f3c0e0878b112a2afc340900f02c22b1c55d80c702e5437e87790e521be060487148d986520dfc7e742fb804243bc01088d906c20bec87590df0e1e1e6c3c586dd030243945618abf0a8e1a045638abb08f222da17dc70f0f360bec42448d9804243a488b90eb0042437c010818111b143b62a3856e91b312842b486dd0e1e43945678901120643b45618abf0a8e1d1c0b0908d0fe2403c3da8895081a15bc2398479060e2b1c46c868109ba11a288cceb51f9d445e3cd91158e1e0c1c42446158c2a098a889c6d30345444681d8784a21f3f3c1ab8161112a403c859510d82c2442e1ac8176a1c73f3c44c888f159e43b419490e2a213403c4d651078d9616563ca8594866f0a5c19b51058b92440e31785a8a2030dfc7e950158f36405287fc0111d5543f614390fb8eaa0cda87cd027073d43de30e8740a1eb15842a150f391323bac44a8831024a050c0a380ff00da0aac100827d03660b02878c561089943be0c08a70a1db060455e50eb83022a2a874d0e916e613fc68650e989f213cc5ba50e786060b12872c1811595438e0c08acca1c33f244318804a1bf060456446858c32098a341c6850d0616a2752c5cb076910c62a684311d4a12d286ec74710c923d62e783b090830c8442088f4a1b71e6480a50d98832113286bc7f911c9435647190d38b4215c2868c7550f19433e1e38468a14701fc09790a28cbf1a043c246558cbe1952866c40f10c9432e29f844aa193173c1db50c7877a3d12862c5190c320c443a050c38a8e13cc23d839b19bd43062b08aa3082a42fe1db85cb089542f603281ce9fc33f843ba4fd989023f6285dc7970e1e1d0285cc70f11b142de3c78749215b1c3c3c250a789ba13ac0ac50a58c2a16a2851c51906220562848c5d3117d40161539005055d226e43b889aa11f135422b4ac188ee3d12010c02102f62b02846c35702c242ca840c05f03f50d161a38344a0f314f43ba506f913a12e2835c3470f15419643483e6a02f18f400650138ac633c608e817087d7140c36584c707320fac67883e69fd313540a34fe18a7a11327cec1c50e3a17c27a0c04701253cfe8328f589e7b016c0494f3b8dea0c2c39e4f378eaa1e1a79ac7870f0a0d1c339817908b23cce43b87f498e31b2c6384f3189ae1caa797c4170b513cb638b828b0d91238628388e099f316a467bc41b0cf611a23f3c52b0ec1166e2cd86fe85131f9c25a413382660a2267ac0a91a0533ce3f988751199068e4d381a31fa500860108ac099e3135439281468c6f262c3c244678c6e119c20f4cef85d64202676c3c708d52fee284907896df0e6c62f49ab8832111a4d3c12505d6051a46fc3bd08ad0ea602383b2821f04d446f40218306008467a810f19de11ec6768473058a023430d847719e209dc1d48cf716de13fc2028399214a14246798c5f19f233bc2a48bfb01de02fc2b881210ac6225444b900f0c0205cc25b87bf82b603fc0b843a5a01e22542b8410f804233d41d28ced08f233c41d48cf716de11cc20a84ff134e26ac2b08aa308960e643328cf918be33cc1d787bf019a032c015810f20510e961628277075233dc67a802108e62dbc046861b080a0e641d28cf309fe317c67c86650f221ae2754c6cb0ee9317e2a386d31f9e113e7f484b4875333d40108473058a186413b83a919f21e8435c866519de11ec23b8ced18be33c21d4ccf50a96008423982c5075233c430c8c5f19da11ec6778415089e036c3dfc68108d9113e67a854b075233c401082c50c32317c676847b19de113c5b784ff082a0b1430c8c5f04ee008423985611546112c33090ad07320b1425784b7076e221c02687bf1fc2080a227c02108e60b144d389ab01fe186462f8ced08f633bc20a856115463aa422580db00f6020c330846b08da3fac1db84dd079a113c7fa4ea9882a0b1430c8c5f04ee008423985611546112c33090ad058a12bc1db81a90616080a62fc08d0a2a42921d4cb6f09fe008423982c508f211dc6768cef011a317c754839919e60ea4758c4b70c02225c2b843a9858a023401084730c3a145420483cb18be0ea44d389ab01fe3aae2b090289d4b21c44414e37836607f266fc4b70c02225c2b74cd1823a1bfa662c4ff0ae90a2614480fc98df173c1da4c6da0de12d24d4c41508d1269627c86d30a9e12e439d860109ae41aa422c70709f21284369854f1fa6236c46e88890c020f5c25a47bb881e115a390c5470da618ce2b78fe90971163e75884c689a71ee42c743c187b622221a2c1c3202d0086010834519e60f042ae811d0df605c42a087710d421dd21e0cb6f078233dc2828bfb0242060c67a8cf90a9615c444a8873201e008424d848d19da31b467843bf8f521f621a2c02101da03a45b78bfb0242060c67a83c119ee14142a3856f112a225c44c900f10e6180477583bf028203fc08081031d4a33bc2698cf50a8e33dc67c86d3096a) (ReplayFast.packedGroup 6 0x7e2933c395095213ba275c4eb24cb3c0c1014c6d89ee31b2931d1910a1a31bc92e412d851a04b407e472f8332065416f47298b8a22fa144c4a10a9a1ed203cc28907c901de03b800100f1132e39484cb0e5d31b6636872ea1bb058486e5261855e0a9c3628290a4bf25b44b7802aa4bb044c8174ced891233b2919cec1173148a62a8839b1139462e36591458aae4512442c5510da60e6c774888509694516283811d1eb144b62a6912c828b04943838505111e3bac4198cef028a0b0c2f9806d036606940fe41a38a0a068a5b7c4fb16dd02ae29880aa91931e5c4645131860648ca87ec043231518ce2a38632a0bf44cc8984c5f89e6317a79dc36321f933be2828cee934f158482f46bf8a0a269a251c50b1e750f1625186be871f0e3c1e245cf8b9e48a286dc505228908660548218935715844d54ec186c63b020d0c51121b5062e0c581a099bf13cc2a38cdea457141c915525b851e3fea92cc7f702ed45ae237846d079e45aa92bc27524ab1e7c1c547898e321c5481d8eb90f111eb625387ac88ab11e41de845488cf403c2b487470ffe05842688864815702ac2335253855e0a9c36286fea4a30e4c2ae84c1823a13028d1c40f2345493e25483950a321c3c277524d87260e5c2b08497088d45ce2859172a1f7059c1af90faa49743c452551918aba46422a9c5070aa612fa924c4930115491e1c99190a48b079c0d852438936022a196c32d0a85086e10d822ca48312a41ca92358e3648d291fc563072e12a40b3874f0a8548f6239911d224248ee91d847708f628d291dca4508f228c2890c393072e44828c8c50d2321022e1c983950116145c2015239891a48de1cb8395209544761c98395223948d609884eea46706941358202a09b1bbc28c830d209948c6176916ca45f069415440cb81961074235522d8f2e42b2915c553098148a625e83b6a14b182c8525227958e031c55d472189fa1c82912c0c702ed1486290852b1059488e6508c9d0da6328a910c00f0022036290fc199032e0cea90ec6c90b51486e32085a8a017063480548b38d7a22ca90cc8c706e9485e035802aa42b038406a52138bd2072a908c6bd0509483e01c91e4a41b17a416481caa4171f0c40a520982c2422a903c4792331480e2e39202a40b20243e580b6a40707bc02281b0a403200c3e28072a3ff1f1440151e5a3ca3f228fec03b11a147ee313820aa3f317ac0e541c980ca07228fbc6230c9947d602f81cca3e7017c0e451f180be17a40e651ef80a201d28f6c05100e547ae8108638a3d3341c8e751e7813e479640191e38fa202ca8f0c0532395477e0ed91dd80be476e2f581cca3b30f8c2fd51d78c52082a8eac5b30bb245740cf51d38bb217ea8e8c00500e9473e02b825b2395473602f802aa033001480c51cb8bc206f232ec65d0b5146ae02b91aaa39302a47eb51c7853e05c28e2c2a502e143b627990eca3873ad40bc51c1993e326c23b8c988b57028c11d85ab04c146fe2f5905ca37b02a415ec06501b10aee15e84d70575409e01d839f204e02d28ddc0331f9146e631a82250439408e2dc91b3204619328dac5d9236946de05091b0a36b16cc8ae91b380723f228d8c629047a09942d5c5ab041546b602b91aca35f099482c80b6a35b177c8d5c24104ca406680c81bca35316042c3864ca34f01d443187c6a34b028411b820aa3470ef423c8456a343142c2ad86ed097d111633f83cd08d10eb62ac8415090219841d68444a33f0ff42e28047076d46762e085c90e71466e27d84790add466627d857486f716b41bd5197891a09cc3595195899213542b78eb502e9086e11a821aa327011c2e283fd0769464608984c0a31f065c0c9822aa1cf1a0424e86b89dcf029c06747958f2a1d2477387950e921e2434690e6a31b06ac37c82a8a31705340485189803a007c4c550e7a3121e54873838aa3131e543a48563228d461e2d9819e9ecf0c6c7b3463389e618ca8c2c35b15a5460e4eb89d91d71460631d821aa2ff01fc01550bd8bd642f28bec45922f7147c2b751798f121e2c38c903aa2ef15242b751758d72118c35851738aba12fa1dfc031211605e4292815f02ba014426c8107071e0efa372c7730dca1dc28b8c18d03220b028b7c7df020d45b628281429e7f1c1c282908d02c21fcc7f3888f01fe3cfa8b5c41d005509462848250a2d33bb414251678be61cb2372c7490caa1b928b2c98b0f15458e3a38762a2c3121c34086b6a2bf13fc2b8515d8bf6456e446880489d713842758406a2b344648595157879e03342354e378be638da8aac5cf080d44ee046913aa2a7424c190515183660b0a3b4c72b05b61da28a7c66f0ee545362fd80750f8a22d28a5c4772293103c22c51478cce1dca8a2c4f70a022eea44ec6d3113a12d23b3c8410ecd3f9e0958fe72165450e3839126a2831d4c3c6513fa0421f3289ec22b200208d289dc61b0936101289cc667046944ce27e9132a26f04847f3908aa26b012c45f513389ee14145e845e78a9a12e22f2c5e70bca13ba898cbd309fe3802897c125028544b61cd84b6a2571cac1bf856ea253084c2d4512789ee1b4c2a7906e8b5716ac40f512586a204ac4638370a203059c87d43aba20215c208dc3ab0236094a891c7bd0c9944862af86650889447e369872aa23b145430b8400a15f1c3c3c390af0f15)))) (q (q (q (ReplayFast.packedGroup 6 0x225c300854920f63bcc08e8c8304ea4a524b7c21106710f6e27e80ff24fa22647758c73112a403c1ed87a312de0604953496f85ca4a7a3d1c11d25310f6e27e80ff24fa22647758c7305ca225c3008895201e152483d83db023a356c64190ab24ad0f6e93e84fd01fe22647758c7305ca04744b743aba1e6094c1d58ef307b50eae1d581811e062bc21d5c11d075635743a381610ad234846bf835908461fc4904425384a61e8c8b84fdd86aa30423d1d0e704a63f743d150e5891a11b27eec79f06be3f740c0868101aa2b7c1ad8f29018e2cb2818c55d1d7b40c49424cb78b921bfa3d1ccb721ca25744ac8bd90f463af2872d0e5226242343f9888f1fa61b2c2ca8cbca2a30bac383888f10663f4c15f86cb04fa0aaa898c35705d604ac3838275060642343f9888f1dd620cc8a892808c6f1a0431b4cb7a1e632dc872c181160132de3a3816106ae0bac282812b0ad21c1c21090e5211a1fc43f98423111e3bac4198cef1fa6051c15f85f30d9601b413e9131055a32dc0d681af0aba40c41da84c6a53b157481884c704fa410415652558e921dca8b8c181153945862ae8542a1e7060454150e784a60f6c1d5c2f307553c0e179836120fe495c65e43db83022bc21d5c3610b1e495c13882c484a7094c1d583db030229b40c084fd1e0645dc23d8a949e0722644478fd30d9633bc2f982eb0e0e13f47818a8887b706041ed4c7b8aba131a1edc3db09fa152463d8cad24aa15ba656c47b14f531ee3cf929d2536439c36984df0d9640bc54043db830249f444c888f1fa61b2c2ca84fd0e0e0bac67785f31e0604ac77581470aca31ec25086d309b20f6c6564c7b8f3e49f444c888f1fa61b2c175812b09fa3bac0a38c730e0e22544189171201e42342b283bf21e60d6c81784df25362b4a1d5c25318f60eac4324637913e458429e841b0c1e18da7eec35f1fb90eae0c083aa98c320cc63043ab89fa0eac86a8fd30d962a843d185630ee2460e2a08170a1ab152486a43ab89fa15241d586cb0da640c454d4c7b830231ec8c192a5253b439c365929d150d460e8c192a598f64a8627e85490ae2495644a900f211a29da8c1cc7b21ce1b2c36990311501439e27e879f06be3f7434090e722ee11dc53f50e78e0e2264447872b05ca495c5374c7ba4fa22644478cef1fa61b2c818818109fa1c1c36588991dd62254807908d106204ac2b2842121e612843698889077631ec2ca8b0498f71afc03682eb0e0e4a7463d4f0384ea439a63dc5f302561e7c1af91011fba4a6c13e84df057e0b04204840706b606cc63d86991e0607f2879c4fd05d622647758c730d7e1c1c0958895106245c48078565077e0d6c56e50e7860643ca7a1c3592411197e3cf865e9de71e7c0e049c784e20e2a432c18114d9094e0c08253151e21941388a8a90cb0bcc2c7c36124a90d7615382cf03f5094e0c0886504a6271c1ae836108421574179858f0dd21bf447d88f90f3e1c6c75c878a86bb0d8493e8895201e0bcc1ae8ef308f62be4904835915ad3bce92a827501321e7c38d878b0d323e7c7a1813b1de5420632b85a8a0d744c40d290810125271e4e38549254241ac53a46b1a1ce1ac2835cae5116e2b424e3c55d094e10840b3879f06be1d547ee928b0a8619e4340841e84a72194284903104a6494437e86e920d6271a099c163026541ae17983612551271e432825320621ba437e850924a21574253854909fa15c444c888f112a403c36592a50f3e4aac172872b0e02135c4e38b8b1276058475c906b02e9271e3cf92a70f16460c75c920906b2271a955d2a9254e29d2954c79f24ae0e2c1388cc7054e066475c9178a54f0d1c9048ae4a54b059c1af9101052e1e7c1af8755252a4a2c7ee833904e2340a951c6cb089d4a8623d8ae890cb4a64432516fa2de003283ec47716550d761ae8167050e41f40b8529985e625be1b0879f071609c417d486583024a6457787010a9213f42b88895201e2a3c53a879f25362194572896f15e915b6036856ca5370d7c79b529995de152427e8571112a403c94c929b151e2bd453a8ae512df48241a3879492db1e7c4b6896f18463af62b185950e921ddc3738ebd0ee54a7e3ca925719114a6e94c929aa53b1e8c633529ba0b62bd294cd29910cb2a3c4328ae4a533152427e85711132223c369872b05ca0bec94bc271252b1e7c1af838aa52703fc948c16702e144d62e591348847201c300855109ee1b4c25a84230511113e23d839b089e15ba947c55d06694a2e3aa9007067121962a884fd0ae2128462f86d310c93d669458f5890cb225c40388950ad215440b0874710ca108e2118760a51b0bac639528b8a12163a944c68321a14a1e02f81cea50b4104263528383260a9a883d1071fa54a0628281470e5a01b42f98200a4ff158c08e86fb0b1d49f62a4915ea4f731cc93cd04522bd49de3218ea8a4eb0cf41695273801e00440674ff785da1414125814300da03fc15382af059e1b2c7fb81fe904f143c24288269e673ccc22b4145834a0494383888f106605147e982bf01fe1b2c938c27d055941d60b0834d20e949be383812105da236c46e88e3201e20c4403819d21160afc918852b04fa03fc3b086cb055919ae1a68121241219ac12544c18aae141c260526d8a0a0bb439642db85b61d82935c6070c2240ea934c2f5034a) (ReplayFast.packedGroup 6 0x1640ae815f0fd700343ef81048f471c1c174872a86571f9c7f3832b14ce2f623b3c2f5034a09b4898432b9fce1f9c5d2816104a64acc5d98551067a1d1c54187a306560b945b181a504da0a9c157823504fa1b2c321876686571f9c2a88ba504a62ecc19e87470f460584959856908420dc4195884f10a2214c26684d71076108c447872b06422f44365929c8f4703fc08e8bd10f461b4c3f54fe78fce2dd26bfc40f05112966176888f1dd620cc6778fd32462092c15f82c30d7a03d452c48d381fe05144694a658f8a01d23f3c7e714ca299e2b1914694cb1f9c2b18a6514ce35460b38cb58e9e487c91f8c618ac61e443b98a698caa1dda533cce70e92336486b87718d961e443b84a658fce158c8a387e70e3626dc4dc877694b30a14816900a91a70c4c8a848938a66460a3f3c2530312299c0b388d311264aec129871f0fce0c4c6428c790e0e0bb409092bd246203fc0b891510a621fcc0bc80bf018e439465a47e794ce0c54469889325760bb40908c61258209b43f38a6914ca36146aa8e030e0e051495e87f310a648c44d6817906e20404081815f14af030c80b83428fcf31840d28a6704da08d432192c111a6224c95d82ed0a0a15443f38d211aa21c1c937911e8fcf154463081a514ce09b411a86432582234c44992bb05da04843f38707028a442495e87f30da648c412589ad02f2295c52c803102ba057c061916e8fcf154432185051afe1b4c3f38fe709691f9e43e87b3201e23c43f3908a9fcf0e641cd913b1ae136c615785c924a5318653388931a2a234c176812119b2332438392bd2462318407f92bf1a19318638385510a0a48a444e8cfd073244ea533c8d311260bb41298fe703120bb463082ed2576299c0d2826d045608d40cb86350c86088400c8011004a40a42a2855d200636c46978d5d1b521b4c884500385da048493a87ff1b0a05143f9489384a6224c0c44fe79a2a35ae93a8ce691273b0446982ed04a64ac4533889318c3324c93a8cbc94cf048407f811d22da1f9480792091b6226946d4489385ea1c7c4498ce7034a09b411582a7055e08d414585c90c6a1bfc110855d2005224e09982f50e360bb409092750cd641d45358a671a2a01b412f81a5045649a410182a7046a224c935869b0f0d234e1298c6111a60bac8cb8d6a819b03340154c6184a6234c1758d6b1d82094c6ec88d304a636443a38551193e0b9421092b10042069490487f1107a201c9558dd10aba04747ac82a70d9609f43b090f30c860814137822c91a73f9c63082531a7a3b046b588d30f22319a510c167143b158c0b848d38e0e288450e81210a0a15a436586fb1fa6068c4698dd111b62374250854d201e222430089ad00aa12d40af839b11ed3f9e28292b504a636440b081210e3e4b0c6b58707211a435c7f387f30d9603fc4199151057e0c4c13e82ad034a0082961c25318c2465e5118a1f0e361dda84ac53f02e11dde3a485630f221ddc84a904698c3094c6ec91971ad631846c887070aa2288450e81210a0a15a469e92c11ba2128488986d30e7648a47e988db201e22244d6805502be23da960c16719e3157467851098e0e14147e982db11b614ac88452bf82ce4a52818c6fd205d31861ab87070242094c210908d21ae1fcc6309030a32f3b048cb50318d961b4c6e8811d20620ab28cbc2531bb2094c6c885052562008490487f10fe64aac4478dd10aba04748cb82f5193d465e9558dd1100e1d1c0b085511446287c2b484211eb21b2c37486fd0e56132c3b084cf0be6190c3da840f1d72372c8cb818889130234244826d01dd4af61a887e51dd6403c418885302f20b0c1208374a5770d4c1a88d20a57309cc11851478e921e448a340cd821e070c03d80cd079e01aa0b2cfd7250205942a152b7811a102295ac2532561439634090e4a5672ecc1a68ba4a5634ac41a9834d1a5d4ac66c892af86b234f2956c2ed24e9094e0be8252a55715a40b0874708454aa602d80cea123013484852a787660ec482080470b8a080a952c68b0f094a861bc8794a53f063c0c88324a533069415752958aba05c2942c50718d231bc9155281815e0882898c07b038607e286bcfd321ae4232883c1a5045543ce0b087470649439e27b907aa1bb059c86ac755067142ae3aa833925160cd282dc7510a85234e09088d29e07016c0484ebd83f64a1c1014cad8aba0a8475e496d86b22b7a432c5c90b96131a129c367030a094a1edc56921b90eae27b85011bcd094e129827922e221941d583db09fa060455090d5220d0f6e08e83db20fe25b21edd29918450eae1d588650e0e03fc17591270302047454d43ab823a060494c8a8e84f3094c07f83ab07b63c0c13c8cad0302416c5434cad84a60eac1ed818101fe3c0c950472188ee45da13cc0ff1e06060408e8a810e4211dc65688f911f629fc13c86378f3e18da781c12b24fa0bac822916c87b743cc12983ab07b60bac781879f20b60d7c88082951aaa0d6c7c74f038756094c1ed80ff05d604ac383916d11a61f94365900f0b2a42346d843db87b643ca3d1d13320f62f421edc70701fe0bac8938181023a2cca1d5c25307560f6c3d1818114e91e8e3d1825285b70b6c395427984f209d453743db89fa03fc93e88991dd631cc17283db1e063bcc1af929e9e070f6c27e80ff24fa22647758c7305ca)) (q (ReplayFast.packedGroup 6 0x228442b8897100e225441d900f0a9605841a6833d0c49109621287b48c4b1d1c77484670ffe0c8c0bb837306421d943668625024e028c11d8cf30505434642b8372a18f003c53e50898b7e3f22842c065019d1fde3fb8174a0e311d48634b7b86a62dea837c4fd1e6141962a790e6a063138c2a150178a9e3ba2803c2ed226d400e17682d29fff0ba44144fe7a0ca22627a2c70702560afc41a85a107da3d12471c7a311b6238c80785a11e8b3f44291857087731c0438d8d5d09fa0ee47984f3f8cd2112a798c54b0ae13c5627e912a9a4b0d4c1a88d249c6313347984cf39146082a212c4250ec931b638382e906a204ac161872d06ea46b40bc4c6985d20bb45cc47bb88ee1eea56bc68921a1094e27e82e9224903163408252801f003c0bf80c494d30e6c46e48f986124a62477c36f1ef5237627b854d09691fae3a48c60898313042a1439d873a1faa089c55d022605c2442c11120e11eb628b808f061206948539253055e40148aa43ef82220fbc8c844eb8aba143493188ef02b1094e38d836321a1046e2ae850d0226498c4778958818b003c129842111f22c3c06287ad023622145788ab502222ccc27b808f06123fb42758a21160113ae09582e90e0e423483a87f304be223c8b384ea910b003c06288f9022224bc55a47ad91f22ad447c8b3b02362ccc36984f70942154400780c50a2e094c5878569011e1eb4578870705d204ac395889d11b60e6444483bb0c36101a3d6c111125d046e47c811b15690fbe098871b05ee1eb41f78fec8237003c062811b0226157447c8929124e023c42c812f20511be62e583b0818b03143a488f91252249c63040c591f22ad447c8b3b163614041298b0f0df22ccc4428b011d82031457846f991f22c6c2808253161e003c210855d0a1a044c92e92630d9623bc4ac8af10e0e0ba439588dd100e220c37c495982620bf40ac493d8f22421249dc7490f2224ce1b287868ed31c1c3b4492f8262023c17e8fec91f305ec00748f182f62c6a441c5511dd11be69488b0081831be437385a880b31d2449d893d18c1003e12980590182003c0c1874911f623e46304871818e29ca435c80b0f99030600780c103062a1a419c0ff055d209e7ff872a89831d549458339086318fc20f40c19fce0302062c70705d248a2060c551001e1ecc26090db03062a0453d8a7f07361b4c20783bd08ea10c425a887d110621cc435845707ce0304062802f0166034403944c18f661544260800f030629fc2078827028a29da413c46711d6462c77447b38aae256a260c00f030629e20a2c1670981003e2ab871d028a35440074145801e3b040b384c10f660bb409085570ad220cc1a9882703060484282871f0f3a256c06a8871018e05e479187f10fe60c4c300826f028a2ba457a8aef0aa223c2438cb2b15da2cc44388b1690673b040b384c1106521c63839228906714140c18add15ae2b8c56888452225209e176812106a61d540b385570f3a256c0c180d5244e05e471887f3201e255c419884f06763c541ba827d046e0aec55e47cb8a0e31a23e0c1a506251ece2ab871d001e3b040c1819d0f660bac57347b3801e059c2608ec103062c34583850515ce1c1c9148b12898304742ab817086f71e740e0400f801e0dec26045f7818e2b4a260c55703061e4c3a48773121a2444534437b86f60bb409087ff0fe6223c00785050306155c3c98749208e1dcc36586f90dce1cac38087850c5e451c33e908886f7003c0c1819d8e92245448c8c6081a31f2c3e0400f833a003c06882ed02420d343ff87f10fe61fd4437860110d23bac43b916d0a0a060c07f855708421c744ad84c1166e15342fb86cf09662c7c499892f1662103c1de84751e8a10bc1bd83e48bef153428284b507362c7a260c5570e3a451426085071e7e40c494286e907262bd400a871b104d03460c18b04801f0674007855703061c744ad82ed24ea1544090850515fe243c4858af915fa1b4c4d2839b08ea48a41de840f0202040c25a8c6d0e0a1c0c44187b30bee21c4679842f0182031432284d2801f155c38e8421098245146378011001e0bb493a855703061e744ad8afd01a22aa45698353018e3c8c79482f506c906760ce8183162506760ce818312b23f9e2ab871c92b32bdc282855712b12e56195920892b315445868959094221f41ed840f1616256e3ce868109161aec2bf49598aa22c3458388f18da641b2341c6830f0906768a284c10dfa1ba40ce82eb03060474573871b122a0e4c2ab882782e2150475c879d0f0906760c1819d15ed1f9e38d8784833b4514260819d00410b6e3da87f0833b155c38e86cb0a0e10848208c6f11de2aac0ce864304de08d20cec9170e8e05842a881210a0a1d8416d88eb11e623c426787050e06403c0ce888f07b6422c0b981470996103c208841306b201442f989131616032441387d7160e17dc452471d8f3a418a195c3591a75016612987e7176625744ac832b02ce01645ec874f1fce4b045108bd1023215344ad82e505d22e545b18287231a48bc19d86e7042608442d4810f0e3a071416f495b8ac64b045e88a2101fe44cc7608b950e0e41bc36586671fb5255e803833480b30cac3f3895b12ae094c5d985690aa24b048998bd109421b4c7608b950e0e0ba41a8812b0e5641bc44e88db007e403c444817502f2) (ReplayFast.packedGroup 6 0x403c66fcae7211a2bda634c08f1fd929be13c856b0312234e0888fca8e471d542a144cf84f215ac09c81890e4604e42b088d30e0e133c6b08d6f069a31a481f80ff19ba05c4334912a899f234c3838723092e13f42a58f31112e18042678a6f19be360636992c694df35a46ab86d32319133e27e8f3111323bac44a900f0e0e125c090811d099e4ab4125806d18fa09dc07780bf19e605e2267c25109fa3cc444c8eeb10d2225c4038895201e152c38384cf092e04842b08d631aae05843a383db18fe05cc2068277017e269c07790e50c8601b46b3876108f20faa469c7230ac229bc77981391ffe31a409084fd0e3e438c2b88fcf0a4636b46c08f29069a41d482187f31a22097c46950e38272225444c900f1dd63ca43df8a869fff35bc6ea910f1b293bce53787230ac204741288ef302e204e4634812109fa056c29f89a70cd23ca43f9900f111e3bac44a872d028e15d41f18cfe9e533f447ff8d609de713f46b78d951b7e42343f9900f111e3bac44a8cef0d7e0f8c2ba4a6f8e46048421084fd0ad23cc401f8895201e29bc66f92b52585337e95686cd1ab529be08e87230ac205c40ad853f105a269c3348021255a33ca391c497062a158421084fd25964a4407f8a590a963cc48848a6f112e0bb417587230c024b1c6b44a5989fa2a1c3f28eeb201e22642b88fcf0a4637546c089ad14b12a1e090923118e60bac6b74a6f824213f42b4803f22120bb41758d6890e321c453f489f9f9e2f522fbc61b08010f5e20a90e284f317dc1eb856b02fa0d9c13c8181106e29f22fbc3d70ad605f41b38279030229f41eb85f6807f13f47988899111e225c30088950da600fa2fbc18102fa1c7c3cf889f0bed00fe01f87268bef13f45438f31112a403c66f8a75211a29dc1af85f714dd337e53f879f1de60d8453b8a7301aa031c88b491d93ee27d463045f78606495a1ebc56b02fa0d9c13c818107ae158c41b914715890f5e66f879f0ad605f41b38279030213f438f83d7123a0d7c8d38b05113e3cc475a85f6923b06042b5817d06ce09e466f83d7024213f438f85691e523cc444a8899201e3bac96d8aeb15b2247496ec70705d6236435f835b077e442296dc79f0302158444f85f702ce1d5494d9101067213944ab866904e23e0414c82348bef2b945698afd06b617da794c79f1652227c79443d78f3e1c7c0b083d7113e035496c882d15c62cc457a8f29018e0bac1bc8f22a5b30d641ab8ad09e5303545718b3115ea0d6c0638f2899bf1e7c1b0871b0f161e1c83f8ef30ad605f41b3827903020bcc2c7868d0d32337c8d3c3d715f5337e29e853308950f5e0b08b2925a22b621eac5610a7e113202ac6d50942048427e856918e6050466f8723006a22241eb8055234e0e7a01fc54b09fa128483d8c5f111200fc2d885dd07aa17ec1cf885d90ba22ba96bc29d02e14b561ac8ae28267043409952d38ac219b411a85d308994b461ac882ca4f706bc11a517b8fea403c43b889522f6115a82ac4451fdd3f6629e844b0922150429e927b02e111663c287870ce60d1c8be81770a4614a42b7889b08b117de09092090bee05e267bc481082a11141e38cf71fde19841d38fd89fdf16a47f79054a59f148c2b7523782c205dc0b9835902422e2244fd2cd09d2227c32f517d8fea403c43b889522f9227e240853d0d0211b49668445113e48dc3c5806706fa033c35a86b700461984935861ea59b1054240904aa597047494852c9891a412a963c561096a12e41cc80ff258b42542235057823a415c2a09294a58748246c74fe788f23f9c8cd52bf9ff63ae2885c0bf22154af63a48a0d1416318241bc7490f2220da95bcd5706b2346a95acd8f06ae35a249ec749127934ee69d8d688f131e243c352b39b120d6469a52b18b9622fa50cc74914362864630529d82ce487a942cb5d05d631fa4a2c00f1b891dde4a489450eed03361cd8bd08197032c066527b889a173e02585cea4f3070c035526fa4fa003a462c34d06a6330a1b9c8c506e544de89b8c730a4649e2932c3bd233222544398ac0a1a7003c65750c1a1a62152096c4832181042e085812c98db403c418888f18d94976095835102f10b8e0cc819505c533ce1a88cf2a45f48a444a4bb9801e2ee25bdc35116f548a680787fea44f06640cb833294b33f4452c87f288171bec205519793e627c43f5476d8f221d243b6518d8e8e153c3008807096a1d841cc86430891462e3c2925b1d7112fe2e585c9097d45be0d2826d0469459e27484df0c364ada8aad20906b235028a2c477018e4522879d0f31b1544c61ab882ca25714fc4d3511f8ac214fc7f583af088d444e046861b227609dc932473780ce1cda374c6e91e5920b62a5882c9a770d6c69d51098a9649ea849d093064543ce1ac8d36a17f13dc88f45018a0248a20b4c12102562e62096c169025940b685f84469a0f461c68390b49fef0bd41a6812124121fcc4478eeb1fed1b6e9198ba886831b6c1a085fa9fff0d340b08fd124122e62065c483019534662a786d31dd11b3631284fd1e62228442b8899111e2254418900f0e0e0ba43664ae995d2113c57546cd86a204ac7a288e31fa20b0c396837502f21b340ae80570bbe0904142902d037918967ff86248beb17d426948f796de23da679c3531a312966090870706a22962312c4fd1e62))) (q (q (ReplayFast.packedGroup 6 0x57c0ae817901864b045d88c5f073a41920b9c279007e05ec76083c51dd6223c27e856902424b04948853102e635a450b8d3b07dd05ce38f88d918be1b4c5b7839902e6358c213842d2276126c94283131df105ce090854b1fa61d8468d8d690a562dbc0b98d63017e031c6768d6687df1c1c35f83bf877e4a321e2ceeb09fa15a45078d371aca2eb409592dc823700fc13c856b03120f141f784fd165215242b88ab9112e1804184834115ea24bc58f811b166e29a43659299159d0fbe1e286cd0c4a14942678ec115f62aa41f7892f15fe2dbc57c44cf86a613f479888a110ae1b342a5871f099e059c393837505ca2a9c55e81a5055e1b2c4898aef0f5a2ba2489c16702251c9e27e86cd06a6152c5538abd0612069415786cb0e4e02fc0638aed0d022354574811315dd1c9e27e8f311132223c44a900f02f205dc718852b06de1882292cad11d822b4a1e2cb1309fa238c44a900f112e0f145848cdf07de2c349558af6878b13f44718895112e22644478807201e15a418a8ec115ce245c4898b0915aa04ac38389ad0a4a14ac44489890e562aac172854b111e13f439387610c4217743228647067e008442381a5114a0a9c13e83c489d718142d443ef85ee04c41f784ea91d30ba41a8837491c73cc42b885491b911b6e02683b68aeb12a486f42e386de3de2128c12105da41d202ac4fd0a963cc444b88990c023bac83d912b174500fe41b8055007e0b8c0b0834d0c4a09440bd88e9166e3f3c44a900f02ee02fc1eb849389262cc2128c05505c618941a6816104f213f42b5818904a203fc08e85751f9e401c5ea457580aa0d340b08895201e48240bb80bf07ae15065e780c717110946312856102e2493424b834d09fa14fc4d386690a82403c44a85751f9e14fc68889c304a2447c67f915708f2342a2a0c161241205dc5c480bf018e43945e742e3807e3b04171817b022223a45828aff18be0e644ac8abe85c7015401f82b10ac209e42b58189092e15044718fcf112a225c44c900f05c63bac36d912b0f7e422a471cec109fa31b42a0856118e6238a69cc855118e16840908f310db531ce76085610cd205c40ad8ceb105a2db22a0c4971d820d4c2a08fcf112e0b8c69945419d8213f42a08c6d81fe04745d191171b5915062b0871b068e05c429f8541134e28a63c686890f0d0f5e34083d692b319a41ea48e982621c6c17b872f02221584253850d2322491c47444b99f9e2cda249c0c715c50eb617b82a6833b1a84952407f80fe256202ac27909fa01540bd84b9075a01540bd827903390eb602a817b007e09e42498561075a0bdc09881110e361cbc48c8b0d094e14348c888e982b20ebc4748eaa93131b2c36987ef1619124e02a811102f6158413c84928a3b066494144b99e623f3c58988ed1619124e9488af6833b067458943ad8e8e152c44b8807112a12843698c5f07b61d841cc8988868b152c44b860109fa41ec1d640cb882a11b202ac56b04f2062401f84fd019601547988fcf1432375202ac279007e15ac0c480cb0926015424b8c6c80ab032c1e988991dd6225c3008895084213f424b834501fe04641d6812d0a8e0b8c25c84b7073211243328bb71b9e11e402a449384f200fc2b58189019628a418a851d092631b644b86010ac213f4636854705c631cc33290611d524b1a639c895201e0faa636c895201e2e565ca8bb0945309e401f856b0312032c44c8eeb112e18042b58279031200fc27e8497068a03fc1d6854705c612e425b86cb0732112433286610cd236fc6ca8bb7145244ec1438c7305ca3f7a1d6cec11b1d0d1624b85612522363c1718d95212a4182171c5470c0213f46c040cba49a13f40658f310aea11cc1a28479094e0b8c5148dcf1546105422283ad22ae269c88f903b04cd0d1608e825105c636fa065c11d04a21584965924d112a225c44c900f100e21a4775851d068a058408e81330ac213f424b82e307d631b43658ff5098e13741cc80cb259a2ebc1de847907ce01b45ae827701de442c5bf40cb82c204849048173068e0d6405f80ca87d745545db42e3a0c214fc80940cb98ee1b2c7fa84e109be0b8c26383af09ba125c13b80cb01de01b41f584791a7131b62b0854b0e8e1d8432188e3a12a269a1a2c561259649345cd849719160bd40908561259627b444a900f023a1c6c0b8815b223e0d140ba451d912a403c6c48bab07b34acc904434189fa238c17483511e8a1af409588c70d9a1c1c2b48c6d0ae23f3c2ba85230a3a3f443f9888f09b21cb41ec85af0bba0d0225ec449089612f483c512b824248c288bc2ed22112e6652c8b98a1cf2dac66e92ad199d438e3a3854b1e6217b62f687649d5314f4754504386a62b421eac3d51f0112d62a384b49fff0d346794a6f895a12ac14844cf95ea189457241699ac21b4c6ad403f906e09e427e84cf14de05ec01f8b99176e05a41748351118e0dd412f8b790cd208d40d28b6698db22546368898807f158401f8f298d9a13f479888970c02152c3128b8b25224b2c07f90e7172500fe27e8f31112a403c2b084210ad22e340958707007e42345d892cb173529be2b58279031204442b084fd14de2c4c57a82e906a2238c7a286cb04fa1fbc1568acf0cd23e040d781ad0a7e0f542258491076d29be13c8a6f1e5218943668ae49e5313f47988ef3912a) (ReplayFast.packedGroup 6 0x94409882f7248214740448fec84a304a4476811104a20d045778fcf112a403c3ff811f154e0cae1848c6884a30d0457241298e92158c27e82510a9215c444a88971132403c41d886f0c0221a41df8161069a1ffc26a8129024e0f141ec83db08f6152427e839b089e09b4367852707221044209929f06550f6e08882f70a3a23b43a4892518c10f6608882f70a3a1d2448d8c60878b0d043a48907121231821dfc34102221d2457282f70a3a2444630425182221d2412882f70a3a247c630432b8a8e13f425a84b707ce0f9436a80310be909b646e9277085d09461a08aea82d309e4006803f09fa05a40bd8b0904da0942044c081011240a2136c2f70e3604c439788ed0e9209b463085172481094613c805509fa00fc0b4817b16121524779857082d300343a4805504f2158c27e81690a9215c444b860104a20cac1df80ff0ee2179a1dfc4fd0a9215c444a900f0ac605c40ad83bf0e361d243c8877721521e1a1dfc56302e2056c27e85490ae2225480783c5211642cc5c6432b97f613f42a4832a868b0f646c4425189fa0944136432b8ae222548078b951b1d09b62a487490f22286495e92a3208d09463c8905682d309e40068749007e284c5088c608237183c275405582ce32d4006c2510236015400680ff007e09e427e856b022204740c48169112a225c44c900f0c023bac8958bc917522f540b0834d225a05dc5e080bf1712031c5b38bcf09122de2128c27900aa046c6ca84fd007e238c44a900f001a04441f541698ae23f3c2a48df6823709e4006805502360c5407f8111023a0d047608b9882370c5407f8111023a2edc7608a5880ab003408d81690c4a03fc088811d00a905a608d800d0a9613f407f8f31112e180483d8895201e00fc13c811d02ca363c6e1832b2411046e006816f023603fc27e8f3111323bac89581111d823ca208dc54b09fa003407f8f31112e180483d827902360596088811d1761046e18a84fd01fe3cc444c8eeb04f24a342a584fd01fe225c300907b023a0d146b4400d801a046c0b2816902f600fc27e825117922ea45c485490ae222548078b7916ce48dc13681a5017e031c11a822b179e18d494090e484a30d0409082ed077e09449378895113222848078eeb10ae1ffc895824b1a662814504803106a6422c1b8817902be057452b42518e36368c128825f1a1232cc0d288931fee28a411a43bf824235ec6b0922f24dd06d61a98178801b05a40b2811b02f600fc1a09233062a13f409082ed1d8234946bd89e713d234e489b837124de0d0c44a88990c7a403c775908b02f2092c0af815d00a200c4006417385ea0694153416982e60594312811b02f600fc38f8169036a250449f8b5b05ea2db43b381a504da08d41158db10c6a15741108011205106d638d84fd1e62228442b88991dd6225480786250e3e0484176912b049601b40da83bf211605e41ba815b02be014412f83db02e215741f782f5034a401410143ef9922264c4cb88f687b702fc1ba8cc3018e08ec12482c519c60bd434090e5203a3d7a1dfc62509fa3cc444a900f1142215c38d812105da2264775824b00da06d4439834706a6224c3c3878d0ce61a5c34a868101de34b405f914a87730bd410141b59a560d4c0bc8375191a338405f825f036905a627e8f311142215c44c8eeb112a403c31286cd0ad62e2c679812105da05e41ba824b02d231f487380bf04be01b40dac1a501de08d4449819c82d3137c1dc86cb205e05a20b9c4fd1e62228442b88991dd6225480781650d9a046c0bd803f1d8205cc0da8b590d9a4b045c98c5f16de0e6489d8b8e836b3b0427e8f311142215c44c8eeb112e21bc44a900f0d9a152c09082ed2256092c01881b50da21b4c1df908b06e214a40af815d0ebe041c3f187df10c61f3c0598433086a11ec1d043bf86a64b0468f41b589fa3cc444c8eeb22560484125803105da3b044508857111e225c4038895201e1b342a5872b0e021c1438181b525820efc290908b02f20dd43b0815f00a2097c3218235034a320c4c8898d11ed0efe0b38755243e3b041a383530f0e44043c689c90d120a3c34b927b1d7106d6090854b133e33044cd83530a42422c0bc876102be057402886450c8e134a0b9cb911a3a04841768353049605e41ba806d017e031c12f8d77091a03ba0b2c11b02f600fc13c84fd11c6225444c900f1062223c7758165176e35047a18d950242289c51583151d8235bc543870705d63f4c35f835b057e0b0c4d680310d7a03d40da815f22d105962a584fd04f200fc4718897100e180444a900f1132046c0bd817302ca0efc5cd8b7f02c205dc0ba80bf018e13445d783db081a43921dfc899112a403c1df81210a42482484581791a4e27ac4f7815b02be057406192951b1e0d1436981030c421ee4425833e82cb09e401f811b02f613f44718899112a403c44b8601100e05cc1df871b10e60d1c87981650656224c3c686730d020fba195d2ab0655059613c803f023613f44718899112a403c44b8601100e05ec0b98347077e1c6c2ae91830aba129c3c3878d0d1219e40b292b900410fbe69391451b190efe1e283bf171a42345cd43bf9dd613f42b481212412355c4f587070d7e23641df43c5a56e42341ad8d26873b0d646ab417382f600fc13c8ec1078a05cc5c6894712862dfc09589ad06b6)) (q (ReplayFast.packedGroup 6 0x275e1f09026935b04bc47349a9885a409a4d3c5b923c9267e3698c2c92df349c60583571a3524964928cc892af059c1978956924b060c55d492380561ebc4b741578d2227220a5c157029613ba3cac151008607c406e8f028bcf16e48d9458d9536133c59a80d7161a00fc4d344cf84f2035c36e8b0c88231044479427984f22ccc06b8185161909e62c68aff153605841a384cf1502422c75a84ff24fa275c13c458d81ae2c343ca8b370a962a6c0be8a8122be2bfc44a900f1e862b72295c16125a1133e06b817d1619035e267852b15de26a406b8b33124a248c3c885e70e1e195459a84fd0ae2226444787a30d9616322f3c4cf0f2214ac57789a901ae2ccc2f38b3509fa15c444c888f0f461b2c2c686671591179e26787911f122cac735867301ae2ccc49289230dbe179c84e8b23163241f4932452b8a562cd406b899e8a5714ac44a900f099e318c7fc89ad068e2bfc5409209153514ae4d480d71666133c2b884fd166a1c4c27f8a81060213ec2958b189353133c06b8b330a92275a267c4cf1535256e174834f06e11dce19e834b06e1133e06b8b331352035c1b389ad0311035e06b8b370f261d2454d856b0ee62c8c0078b350dde411a06bc9d901ae0cf454d892512464ab41698b3505ca144485c40d795fe277459a8a9b0ad20dec3ce8aef15ba133c09587070aae05fc4ad871d1656035458c90db018e24bc1de8e2f01ad27763aa8a9b0a221c3c3cc86d103822b74577812b209e1a045918b2b018e103c79a84730fc527660bf8a8093af1dcc591406980d207324e4c8a90ea248b2322c54b09fe430432248418e8e21043b149ad924a248c46449a9801a2cd24d3c1851665050e09282eb02851dce2b187490ee62cd43c7914f15911dce56487490ac619bc3b98793133f2ccc01f8a9a933713ec1de8fe6918711dc8bb8705112912ee46184ba93231c3c3c5498d8bd241724c4c4a9095614dc29c921a92b317141db4951884e0f7c1cf494f87ea0ec24a6c62704190ff61fe8912928f47a47e449438bc246aa4a0c227240524f635e828291bb00d446e8074901f203c40d81bd000a082a322c2e70c8924ee173912e925f031c48ec12b02f1245e340898b2221244e2e2861e920f031c1a98177232a3cca47bc0f5020923b677283e11f5d238e216902291bb47fc0c548cd8ac210542408f3e91970144458c02f00e9226e2d685df23b1212e0f88153012113063aa84c08e571414176872a908b1a0485b47e38a22155c2bf47cf88d211b41e780ce8f5b00640e647778a321cf23b8c64d1c2a23023b3c057048206f2393c05f03aa025a382c5670a92433236ac71b0f191b463aa87848d9f00bc2d6842d0d9b0f841cf4647864e3f5a322c34920ed18fe38787972189189631a821c8c2705841a681768beb04c438985f48c1f0d9463145f586021cba2f3c6df0ed916663098609207514ae3d088488a4f05e40bb84cd259d116e3fa917d10ee132422d45258a9615ca055c53f015512d627984b4875713f41d5452389ea44b2275c63f25010b3e16783271162166411044e1824a2112269c797215d13460c788ca899f0d44821412d91a604b225cc0c715c11226088929088b3434445044578cd2113221ac6690922112a219c0c708b1104e44a917b10e623321f5c6190e8105968228140825b04b40b241cb8f2e0702096c7550ad60d9c0c4924d02ce158401f8ec125224b2c41b921f01fe04b40e5841309fe0fac6928d8705ce44da209cb7b17a62e1c5e68b971f9e031c09591c283971e5c0e543eb8a96048427f83eb2212457c17388951afa348c80781b5818e06d2208c5a11e610f9627f82e722490f163f28eeb201e22641e241cb8ac24a4408c810d02ce1d5490f84970aea070438790ad0cfa19e43a2925b231622a433082630e72269c35c830b09ba138420c80e701c2072c90b43db9136115a096c56125220464965924d02ce33dc096416587b606042b08ec1252203fc1f28165171a2dfc27985471f9e04ac1ad8895112e403c3008179096e031c1cc8aa3175d0fbe0c0802087cb15840b387550aea487c94880ff007e060476092cb07ca0fae38784ff0eaa1e5c9168f370cfa19e41a38745226e496c172911a87cb13fc0908d3f1ba635b41ad85471f9e225444b900f0c0205e425b80c707322a8c6e643db8ad606240b3875506be0ce490f85610aea1e7c3c4929b0cc21394945833504e249ea1ecc5a107da0f168af852321150e462858ff480e301c4081814084f33cc425c40598eb219ec02c4251803e00941ca80cf08d505a60908178811313fc7984059882a120481889a880ab03fc510403f801a00fc13c816900aa02240bd8058825304640b8405980b22fec2b19147058a126c8b3893b05ea444a02cc129069a0d0402c871b0e9213f438f856b0f2224f482b87850a3619cc12885490ae2225480788730ffe482408f84d524ce2b044a88c6084a3158c8a3834d04a20e44904900f1a02225490343bf9f2e0f847d043918e9225344a78c6084a31d245178a3118c104a61a080590e3613f43a48791127a465c82b90470f0a1b2c33981290a9211ec932844f1b4904a63a4891c80b313f4094834d04a215242b88895201e482402c42518e9227744ef8c6082531d244eb89d918c10226006805502d209e42b1803f0ad6062408881290a2e) (ReplayFast.packedGroup 6 0x14a4483891b030605fc4a48c6d11f624b448f88ff08ea103c28183970aae12a43a4854302b60c541c9834d0136401c3f880ff10de180491582790a9a0e6c136494982fe23ec4968935255a23fa48dc9070306246a483c08b120e290451d803f12f1241e1d189490a52152420784790bee022c4a5898502c2241c4ea494b89f61c8444b88071442252c4c38a6712d5252e2a48747067a1d8c5b786cb072624e44bf49498a520e8c2fb8949123e14a42fb83a31292115c481494988f213ec92689d1203e0d2c807897b02c2489249cc11d18f50e8e49c83a3149524e60458a63001e260a201c091080517de48c85f70306288a2fbc08b0bed1ed628492508bef289401f897488af15841c9839708ad147e1c983950a1e12642fb44558a2a0c3c87b444f89e6113a144c1a1146d022e045830701160a2422a851f11f614a447f89290e1e1e6c27f8849120a246c7a180c7077a11e48bd42898302022e0458919249a426422a808b1446284c2a48529081e068450684790a3e25242b38a2d0e8e25d40b090b1112e0a242618a1a8f4b2254390451f82fa147a36cd1590b19147e0bd808b1231115604581850306246206bc70f1265022e04580d708aa060c47d445582fe022a1d1d24d1251022e04580d712ba05ec494408b8a521e9404583a3209a261a1d1c5290f4a022c927811f0ffe1fd48078877112a3f3c3da83930a3e15248c88a5f0b1a292485b92490ce6115451b408ba49e047c1ca84a90a3248d4387854b067a1c7c00b8029004a007c1d1925f0692022c44b88a1100e215c77483710d960b943cb87768117152c8cd857312f211cc04588fe8747152c19e8747069a05843ff87f1201e20f4403889506420c8c3b28ee91f9e15cc35e86270b6a11dc36c83a30c991e9606b8529126e1e942a589392336252c2b9493982c20d3444a900f02ee031c49c47a581ae24dc294839312c21e948d0895509e61c3c3c78749086624e24a5c94b08e644723dac5730f4b14a423c8473247a447452145a38a221e9482741a18936447206bc5290ace0e4c1cb89530e8e0cf42d1834d0136058416987f1105a0b9440380d70986296c250854f0f6a1d9420786432495035e0c181a10d96405c26180d68b471c3c4a989e10a52168c4c187990a221c3c26182f912fe06843a0854f0d9617cc424904f12f201e44bd45a38e8e152c27f8f31112e201c19e87650c860c542d18025044225ac95c88fe93c304e400b8029004a007c09b8bd513c2497c322898293c30cf41a6816105a620b417389e292fb05848ac4953a132261c09087ff201e22542618a5f1f9e29ac0c1893492431d542ab81670ae914a62948183124114a62948a5318c22942294ca5114aa27e46348c0512a625f452a89f90eaa1c3c5cc8a1509fe152c7988895112e403c43781670aea15742b08a4f148a3b044f08b3705ce3f4489285150a5228d491d844f073610be3af842e94ab25f46028953173228540b0834d105a426452a4c6d892a4482634d23f14a9318601f897c980b05ec49044a38a1a128a5eac51124cd2e660c08920972f14e427743e989f60fa25bcc66321012cd628887990e712b3e1118afe938b189c8d248ab831a178445541f983f243bc10149c385ce0ba45bb474b83062a2a373c183077e240c48087ea8db71b9c3a546bf830605fc53843eb8e260bfc1f544c58e26186417f8740877f0efc5cb8d14877f30142628b790d7e33341df8cdd1d82130c6758d1122323d0a35fcd17007e30121dfcacf0306301468a83bf007e345a1dfc6bf19d61b741df80208d7f30140b0835722b21b6a1e0c1250e0e33bc1e086be898b05ec56744a3822e13121dfc3bf16f227144e188c8877f2e5c68a870f0f2e128c1df8fcf0db7130c68844a3868e3cdc675834b19990efe450885711323bac3cb870f17322e5c68a84ff06ea097c59a8cdd024a051c162806d0c320c2c34284a30406212437986db077e33fa59ac9c513860b1417f8b349733270c4e282e505ce33741628b358c321e5c85c868509ba1b8c3798b351d723e725cbc183159d0fae28887a507d52e565458b9315891da627b86d30ed12e4e0078acc972306540c981fa8e1b13a43868cf880f313d41cd8475077a01e25c7cac508f62b0a5c6c1e323e12dee388870d0d72441435b46cd806a1b325b3c6790c812cde00f8029026e499a59ac6f30dc640ec75c90ac925f0d6c4974b339e963c5c1268f5a96570b248fc4b2380960eca378c6f10a451b962ad87490dc92c66822893a814f029c3e780d4961b03d49084aff808a4912577c0471d492bb601784290d992ba62148b1490bb21742ff48b381ea22ca006c75b0019092e1f0824a95bb498c1d94ad18a2a1c4c17f90f69593399473182b51c792a8e733875f1ce11d2e3a58f2c95371c3c79b4a878a161bd4183901487231bd41c84a818a320c340ac4a59810e056252bc11d205d28be44790be94571334798468382c220b22ccc3070a2a1c3c80a87410de61b8c2cc86828abf157c3378fe0945306640ca82d88d9b16c43664a278016001415a82830b1316240df4a21807e003a50cc9c90d5d285e7dd8f65049e3d5209fc13f0ae128463778a0f86161a124f7c33d19d127ae0b0925893d3007401180d293cf40e410549df9526003c58449dd9ffe276460b834b180d27661a4834f1811))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48d43a9814b029e1cbc0aa891712a617c20aad2730312498c56e81af0baa1b2c55a803f17da2fa42278be6804b4854128846101c241cc00f86a91f3a05540c981ab2075007e00f8025019d055690a825108c21aa40aa8485059607fc16a82d7172d12160aa86a901c20944299927306fa15e40c482fd029e254c0ff415584a20384939837d242a016c242815501c248541be927304a2016c242814d02621ed4299895c890b0624242809288b34854128846101c241cc23986a906fa0d1c05f877f0f0a1b447358365091614e412f8189210e48d4286845916222ce42928895201e184c5814459986230fc62c8c5d067a1164292477fa42a094422f80e108e60df405f84e50e1e420c38d877f02ce150c2bb85630aba2a7c5888b390a4a2254807925d15e5149629290ed1c090b3627a906c85970b2c1668b9692e711ec59c492989d21e0c234425181c21aa4939837d242a25cc0c4811104a214cc29e878112521f3a128c25112ea4a744bc830904f61a043c286af0e2b1c6438a8b7892f30444340878509be13b4274895d0a6211a24bac68112a925ce3d9921492c325847828fc108563f0a4b7c3df15d1259e27184650a8525864b08fc708523c2a4b0c427085a3c224afcf611f2e3e8c2688efc92bb49cc0ac89292551254e49490848d5348543d980e106fa1aa434989530a6214f4244895492933be44a48efa891312240c449558fce0d924a9c37d01c2062435582510d2649cc90a84690f9e019c0118953022240a24a9d2150d261aac23484e90d5214cc3c24951882a252e2b0844a9293109c77b49358d76107406746bb80c6019c35d8934926f2a5c01f8b26926b13bc3bd8fe308be15fa494c019004600948144921865a4722197c629049e0cba328c629049e0284197d1e10ca2082a196c32f065922ee21e855d07651c5e38b88ba92371b4c5344909834a3af2483c9dd12dd241601c89a691f700fc49244f78a9e13da461c02f23d9050e2828142913b02a495440798a9a01e2442c75316cd21be2db895090970d444ec47b581ce212a3d2cbfb24fd113e2a4844e8a53009429447278e1e2cd2391c0450e4d1bfe0f0920c88631e447c44251872e0942055c537015502be05784308bef48e400b45a58eaa462a2cec12522a1156e135906a838f28a40e344bd8ab612f227bc4f7113901c627c80708b2f13fc89b416b82d64a2a294c02321fd134631384d084a3094400b451f823a32b2251c1e323e90dce0b0854b067a0dca219d15d08850ca62b0855d117d0c462dc8fc884f309e4144d13f0bcd09e601c842b016d09b62dc91ba84133f242c087668343315462d86d318b105de6208c3b0da630fa045c23d0c520c6c1044055818e0d4c0bb40178342022c00b805504da003c13c8a4a84db2484045c08b034209b44fe41a1802e00fc02a40298e0e04944444017811625cc14485290342260c19484a30052005c00f80250866497c02a84fd0a9615bc44c888f0622147c4ba43118e0e0e4c17487a3217e1b2c188451f830e23fa251c47911fe490c4bc44338652022c4b98055110a48fc38f83930b4a165c8c886fe865306842948055011625cc4c18937247e261c2a584fd0a3e15bc44c888f002e00a4012801f02ce10cc4bf83291e76497a219c167072e12a42ae87228623128c4bf4289a47e261a0d0c08b124225ca02ac055030623fc02a81830512068448c4289830a01520d0c05501160684136c18312210686136805503421e640e041a180aa06840c18908834301540d081831209068600f859d039e009406c835106ce09b402a8511011614a42d28029018e068414883651e363c3c15a8f1d13320c443878b368343248402ac05504da022c29489fd03420d8c4e9898313c604ac06387550e1e09e4525840f0f2e3cd42398475223a28ea0d0c055011627f413687971535015602a85f704da022c14481a1099e25ca0d0c529011609b42fb80550512133c0d089f713e613ec390889510e6468c06389ca8513068491d808b0a5219cc3d2828912f649944bc428983420a2451884fb247614a4387875513a21e5c2194289834248ec29484c30f6a21cc44a872121da13ec14447b58ce606848389145139d1e964fb89f30c6713ec83888730f4901562fb805504d9133e38787970da1015648f805501161b7448840558a5211dc207808b1222246447f8055126a149444a900f10e62414063908f0369015623b839323421e842678c670d96015431945f784f24934045891084db2614136892d0116280c0c1812d14c509e63aa83970952059c87a426d925a05ec5268529125a060c531895f09fe06043908a25130a2254090900f036a2752045c27904da022c0c0892c8747128427988c284f309e401f83a3030a09b228fc47711fe49344bd44039ede08dc7a8427984da060447f426d8bee1ed413c852904da100c28f800d126a299c481451f84f217dc3da852904da23fc201c393249a490c89d803f126e25ec27e8721112a403c04d896684f31ed4136851f080621bc926827890df147c13684031251147e136817f248624a2201c1830726005c1ca801f0a1e147c24c84028f6b022c2fb886f14c609b447d895f0f6a29747e78895201e026c4c248fb8f6a297428b8a63248227944c28349869225f2437c08b030624b213cc983001e292a136c5f70116) (ReplayFast.packedGroup 6 0x395c2bf82611cb20a0c1e983df1caa17141d8869b08950a0e0008e4f0066110c40187c523de01d471380531c7607844c64261806616cc1f191ef0bf617fc23e807500ee11fc2ec85dd0bb61414207812309b221d422e42518afa39820ffc4a707a60f8472a843f0df104162ec91d881eb178c17840cf9cc203d42de80cf0002393c0ff8e0d00660b140f98e59020a3f24402888d05ad07fe06780011c9e07c416241b9895212b40ca805f005614ec29b809101ba02c2082c5d90d2e397207ac0f504a2033a07ace5b1cbe033c12f80011c9e14ec29c8e610e660e1401082a3052e39447198e4d067600f444887fb1002235c3ef863d01ea1b9c19e89ef0c9223dc28287a311ca215c4748bf881eb14e429d8e4f1cbe0a5c19d8e4d054638cc7288e61070a008439984a701ea0cf44f78ce70c92339446c88f681eb097c7278e61070a008472f82a3052e393471980f51ca21ccc2538105027243a40838343062e0dd44298855111e16847e78d13104e1e8c3818282833f14ec2978170819f392c72880011c9e0b14181802106d6394c73082b7019e39642d98e510002393c16283030042067c402888d0f7a20043ef87fb11ae398470485d923aa17e40ff86cb05460a5c7198e4d007a06e407a83bf067a23dc083864909c2068a0ffce511c9e14ec29c84a70a5e397c0ff83bf067a1b4c672833b052a05c20ffce610a7214bc3ba83d3094e199435086f91cae0f7472a41b98eb61dac3258e5a819f394473080011c9e033c71d82c503ee0c0c706802100660dac729877d1cba090c8f088090ffa110a067c0011c9e078416240018336000471d81951ca2033c725836f05aa17a40ff88010ffa20e440f82610372389c12482451cba394c178822d05dd0bc625584a90b82440a177c021070239820dcce511c960dbc25381b905620bbc09c822b05f50b560678e4b1ca20dbc72c85b3033e053e3fe881f04d1033e0a782d51cba39441788369019d0bc60008e3b05aa39748ef8e0d0bd6065417284ab0952138c27284db05e218bc2d485c10b92172c72c8e5f0e7e3954203872507c236f2178c19b0466008216ac0011c7614dc27186731cc20cbc16a881320ba39642eb86ad08d2035406e82f085ab138c29b867308e2389c1978e610d5a395c22982d4865f39840008e3b03b6077472c85d905e3383401981ed100a22342d982d78bf61ab41f18e5685ab0b141398ab08567394c1b482e509ca139c72682dd062e0acc6ab42518d463982053c3e1195501ce0ed91f08003129c0ff88030f8a00042df85bd0b66395472f8e59233e3864706803900a601d403983d30276173c71940019c3207fc0538e550082200441c80010336394416b8e5f04a20ac416a84a705e20bbc39281391cb20bec115869f0465094600081ff10061fec82888d71002029c72a80411ca212b425587d104a2393414883150c7a0b5419f42d783fe1fec82888d710061f440538e5500820944726853b0a5e4b5a16ac36f1c9639840118e27128e0ade3be8e5c84a3289c05940a7900a223440187c50fa2066c2538e190072029c1288e0d00a601d41e983b3084202f2128c4a7233e39642ef82b7114e14dc253852f04a10ade7288539094e14bc1fb83b3219210fc72f8e5b046609ee3ba875f077d029e023804b1c1a38cc02980a684a340b41d94001800220243fe81ff8c723862000ce53056e129c0ff88d70ff6000485a81bf1cb216047e48041006639548cf8e0c8003129c00080531f9207b470685bf1cb2467c72a41ff9ca2394c15b84e505ca139c0d982e10a7614e425584ad06720a44726831704fe0a040038588829f0e2473040cf9ca61df473040a7806604ec9008fc8804b0f8c8da402381c20df40ff856b0312009401192150ef61df43bc86ad014e14dc29f841d08ca033c03184ef029e05c2053c469014e259a0ffc37d01c200940ff836502ce122490a80230ef2259c3be80e10afa11a429b893483ff0d8c1be9215210610c412880e116760df4070825f068e02fc0ff82518f3a008a0ffca9d161e2c0419e89ea804b00941be80e10a62008c90a86ad0d2e11a4867879703fe155c0c4855d02de15842a2825109f615c444c8869126e163427d83bb08f60e6c1f3806d05ee429a128c56104a100961be80e10aba15842a28531004649cc90a80bf06ca1df435684690f9e433c1e68067013a02a41d981cf099e07fc0128251963a2c545108a94804b0eec27d8571112a226480788690b1a00941cd847b1eae3efc7b4832f07cd07fe2ab856102ab2c9454e8a211671009654b8aeb24ba2c22011c0e1003e49cc90a837d04a241cc22f8459004a0d9418a87550da2139438c81551dce033c2a18023015215dc0c4814b0ac2158c24388bb0d4a221448b81ff04f60c244af8021077e0ba466a8cd919ae2dbc66941ff835e08ca0aac37d004a0384128907306ca1b4438084e509da137c3aa8459242a117c239825f068e016c0aa818902ce052c2a185450ac2158c0b7815905ca121c1d5871f03fe0b5401f856f10fe05da16ac71f164a28840d041ff87563c544138b25144230f20aac37d004a0384128907306ca1b4427292150aee059c35d414b894e4582012c0e104a241cc3f3836306fa038490a8251004a122c0c48131090249cc24386a504f614e4299845908c241cc00f86a92106)) (q (ReplayFast.packedGroup 6 0xeee2b38d7e875709047a443a582c2424c84642dd89ce139416e439d8b22166a1c2c70724d90e0e14786c886ef2c3480582c086731b7c19c41439dd6167407f814286ab2774483837706aa0d6c6124377873a30620f2c1e51386336a1b4c30914b10ce628a870f0f2e426a197c5631fb50c7e060874d208d0bc63d3868504ea2dec3a042ef861e429413142d78aa63abc3e542d58a0621a47758fe907cd0b1e02d846301be02a2069c5b700760e7a054c0a901a50ae615c8b5d201a2d9215cc2b918fe0bac65042b985ce403464341ed8f1a1a5c3c340b7816e1f3481081ec849f18a4127820a8567065c323921c8547417c89984f309f22f5a0baca2b02e90a0e7d382831f050a563a887531d724592141c31f1ec9007e1ca80170bee007c340847084f74614572426182c244c2128cc310696304a117d0bd1ea907fe2e2894e83ef092413241f3a0b209920f0c1e11d3d079617689c316d5078675187251d090766311842d0c9906fe04f89048373074c59541ad90d6048a0cdc5ad0c99061e2de8fc881c307548fa40a78c5202442ec881b109a19da048c23d23ad010611e86292036082a01ec8630fa602f2000c0011c7214ec29791c70a7614bc0b880011c72064c01e8187058a08c40cd80f51cba061c0008e390082011405381930222060407080911c4e38ec12d8aa48337393c0c380011c72029c27284db1cb2067c15281ad1cbd061e02080a7000238e429d852f034a0c0c0ea81ef02e2396471d8e4f000238e427284e709b60a9414c8e5f0e7e393416f8725056a336a020c0a706ce39440008e390a7614e402081a5033e0a64726833b0336061c55f82ef062e394a0cdc4a705f50106706803d014e0d9c0008e3909ca136c16282310082393c0cf82a51cbe066c72c81ad8e7e1c940c08ab6833700f472580011c72064c343819b1cba38ec0d4c2b7048640ca0cdc4ab095217a45bc40a7800238e4053813d835a06a416240a7807a392c72880011c72064c29d8539094e029c0cf8299053e393419d8e4f06de0acc0108347034a066c0488e0d16ba322c5558c9d027a0c740c18c9f17ca151c1d2908a812314ec29b84a9095a02420cdce4f1c9a13942738e3b05be054615a8c7e81c3036c781409180be00ac04880db0161029e088819e807b000471c803d034a000471c803d0452396c7288e190a7214dc29780a71cbe1dd43af8ab901da395c225842b1965029e0008e390a7614bc8e2403d800238e429d852f238a00f40008e390a72129c271852f09b6397c0cf80a703a207940f48e3b1c9e39642d7872501c242443ed8409087e394413d8e5a81c339642ef8e0d00a6000471c8e5507c217f44569051037e0ad414c8e4c814f000471c80491cbe383427184e509b6331c14f81b11caa393c2e38e590e7e101c39280a6819f05ec2c6403d833e000471c803d00b6079c06e90fc807b010472780011c72079c29c84e50a5e136c0cf82a51cbe00f457f92030b9a396439f8e510eea396c392875f197d00f60008e39033e0a9472f8041008a064c29d85390a6e12a425384ad0a5e08a40588e510eea396c015875f00be00f471d8e5b1c32393c0008e390a6e1394273852f1caa1134216829905be393415a8d7a8083000471c829f033d00f684887db07ee112a000c4e509b6000472780e10082396401e8e3302a2010c15182951c9a033c0f887950372389c71d8057230e1fec82891cf216a397415882b91ca60ddc189877d0e7100f601e80411cb216cc07080011c9e054c06781f101ce02641e9819b1c76177c219419b81c2039c0008e4f02a607c404c83830082138c26d81b9008e100424c8188819f033c0cd822a8247177c3b3411b808e4ac2082c5b30bbe17ea020c041023638ca020c10501c2129c8cf8e550b7e01040008e4f03ee054404c83d307fe3f2472b880310c20e7c2148e18823703fc0cf41058336033c07080e70455038608d81d91cae38340708e2700a2138c29b846b020a392c0008e4f024607cc128803308862ac455a880308f2299208dc0cf020a09cc72540e1820a392c0708e0d024604147258033088620143de880310c2076472b85390a6e12ac25484a709c61a7c3498e5b1cba11a432085b910de47dc4f4811b1caa108479541d9824604143558e4a824739640008e4f1c1a00cc0828e4b0b66110c40187c5100a22340918e570d5a3982091c3e300ea01440298e271c76076482e85d70bf5041670680330002393c22187fb100a1ff4828888d103e078472b81231cba0adc1328e3b048e394c37f8e590b660412091ce0d03c2395c01984430ffa207c402888d100621ec3e280011c9e382424f81ff1cb216cc1f182610bf617fc13491ef00ea01dc27f85df0bba176c71381231c76222485e88db0fca2254163872b22da3cc47e788b31c9907fe70681e11cae00cc22188030f8a129c2f181ff05e2065400a8e3b00a601d41e983df12b239520ffc25f019e066c11741e19c1a097c14181ff1cb21a44706825f050607fc72c81e11cb90a0e12f80cf033608bc141869d1cb10a0e067819b1c3208bc34591b51cb907fe067819b03fe08ba128ce0d04a20a0a0f0c03308861ff440f87fb20a2000472782b71c7607842f482650492417471342b784864782141c03308862014446880310f61f142b58e090a6e127c253852f09b6) (ReplayFast.packedGroup 6 0x19e1be8b4880c703342e881c1098a15f42fb8755253a018c38784cf0cf219f42cd84cf0eaa4a742fb8caf00ce0b1406cc4cf0cfa19e43aa874524b62de415940678d321a347da8fb908563c02031c57d02960bc4187806302f61c1c00784851a9a0afc68240638afa052c262815504ee3ddc3aa929d0bee3a5c6a9822f1a263d942ed82111bfe1174063855d1e4e0364031806700ca01ec7aa82431f761e0c277817b0a36186c0fe415585e205ec0aa414b8382052a20fd1b91e4d052e61e8c1118a226044c1857d02ce2fbc61087550fd609dc62d8f77045e30047b282110426176c780841f029631543068c590c7e2d3c17384ec8c1b0ba4383860d085a13da2e8c0cd030215f654e857d1e4e035434084cf0dbd172611381488afb2b7c06386df165a156e34084ce89db0c2c7c544c59f4e13140e092bb15360bc2262cc11187a0d3c0e08c20884b414446743f9a35a3d521d2c2431ea90e264768fb685df3ebc34b8f00819b0bbc066437d97722efa066c67b019a155c831818302fe1ecc06a8f2706fa0e241d283eb154a031c55843a58e061c34276438987120fac544438981aa3c9c5368a9715322a7c5488a95151a0bb41a58f8b1f4e0dc4164884f1eaa21cc12d907086fb2a4c56a80c71615055632483131f1503360aa817b06fa0e241d2867b019a367c1fc8c9315a20bfc2628d970a164a9c2be8da887f309dc64940cd884a156c30c8ad105fe13143428b910a161b2c1fc92a71f5e033404d87f1100e172406790171bf517264418ded0736380a066cbc5019a2ef22adc5f7058a299c8c78b6301361fc44038caf197a1aec266442584be09cc2e8812116e90e960aa817b06fa0e2474a8e991b8a36445d981611a7a3d0c3f888070042299c6ec8f010e8e1544212438998a219ec5f78ad105fe13143428c490a1623d41c4437d82aa05ec1be86ff05e21214372809b1bf21fc41b0880714c629843f58e070e8e15443b28d130c8645ba1bec15502f630f462c8b4f05da3e2c33d82f517dd05560aa81890c7e2ad21b0d0d319750c3e6bc800f1b050bc66e2800f1bad0bbe0c283610302007c0be911505de127455a8619061e09d400a82f10d62142c37c858d1f5e2c6c1cd8b2485df007c38788450d02197c4c8853d0ea21d4c1bc837d156a186400a82ef21761ac426e85c908e219c4939855a871315f462a4361830a0d821c0cad9018e2c821b0c3610702299c689800f1a090e065338c0086c305f48b884850dfe0d841c08e071b061d1c1ab83a5071208bc6a9436186c23e9c0c0896c8703003c1c045d182c217422bbc57718591c368018a2115f51c0e8638a848dff367c0078dae8dcb400c4a24485890a2f12117c237047608f411741bb8c6a13ac0dd82208cf70d5433d46df96721b265108b24870335e41ab82eb07011aee36588828ccb07747aa42db82c20b6a21dc4eb087512265e28b4f090b003c5eb438187020de424243819f160e047c34485870e3e9a0fec1a504de07f215fc50505da04e41b3812512b60d3c42788530cca122441881430d9603fc15f8485062508be7dd822f1e4d1ab638382e90e591aa69538f968d2f10b47dc467b86ca3e9a02ac055018e17762ee87f48ccb0dc47fe872a86e70d341b945fd8f2e17f22f7c6690bdd197691f87ea872b0e548b5464b8b5a47da324c367057109e604f82788c83463c4d740d3885a034a1c1c757070518f606d889c8a53006429446118cfa19e434080170b510fe685b86790cfa211400b83f881cb039483943c18a0a0f022adc3030ab518362a787688c071c4438645998f3616622fec395143117be2998fd88053141401445dd90ee16ba20dc67b0426106a2edc681091a1b4438a86b48b5f103c2d745d58f221b922e8c34d0fed16f613e8840856708d411881af0422084c15945af88ea237a2cdc745141d16463d08a108b131a0491645818e260be439f44818aaa12022bec39b1f5d15be2b782a88af31b2c227447f84de11fa170c71302620b822bbcc27073630a21d3c4d90892112c1d38f2e8adf31c4153406989de083c034410b8f5e04c4143810b05be00ac8fa82110bde2e5c19d4545838a07ea292c79d209d0f5e05f83d71b4d13b65708a9f0f3a1ecc06a8b2f018e3c9a26cc66d0cb90db62c886111d790da67d3836d1f15045608a8368872f3c5c7ba8f5a803f0e5c00f44cd85f21e5c13186030c1a22a481d8f2c895320447984015803a065400a81931fca07ec13b809289331334914448b87c610ca244c2e70fd224ea242c1a524e1120624a8f3e8837106c320447f8c32242223ec23d06450a5614a878887130e247bb837d1f4d0e261c0838885c31464180873f02b22e34170446586021c4c3bb44638a6614f4223438987123dca1bfc37f0f4511862e385d10e7d033e19c80ce88b705841ac91531e85033e0678dc285e31864178433983021632067cc4f0672033c5e1433988c237cc5248a47007e13fc6fa8463201e22547988df70672116c6ee446388c237cc01f8df50242026c6ce84cf1a961a040da8df088b711846f9803f1bea048485b88450ce637c46a580c708f2116c0da44618306163222ec0af0659116623d9198889b10ac4a4413f89fe04fa221c535067510ce02985df229910c67b182491e250f9e298853501610e561ca839708d2005a166c54d0599))) (q (q (ReplayFast.packedGroup 6 0x1f247db903d1282052c7b241ff87a600f2069c0c100d6034c7dc81f78b9a05ae1148afe81a70304035802507a63c0408480d2829b1a647dd40d381a6218446085b7204e47dc050809f1f763d94793822319e903060358f01004a0f4c7a385bf01823ee40708fb507fe3edc10b8805111a05aa070c03b085243e405e40c19e8e16fc01d83d321c2034a035cf01004a0f4c0358f771dca00f47dc80e1007603040a68fb70b6207dc3e688d101663c9c00280a100ea3d943e3822719ea22348e98fba83ef1edc0b5d1d30d163eea0a6cf01004a01ac7bb83d31dca0384060803d0d3a3ee2060c3d3007a3ee42e6819300760e647da8405085202f43e687c910be40f41cf85830b763ef40a58f650c6a089c3388605136203020a5c0a1234a082c7aa823b0bd2075c82e8f26807b00ec01e40e19e0200ec7a3818b11ba200c00291e280d7009403586a507321a7c202406b9e0200ec01283d31f7200f6216803d01a50096780814d004a3ebc82083a9008e464c7a392631f6e00e410b88030fa223440b58f271f6a037c79e4025829a01ac7bb8f0101c20094022814b1f6a1a743458fb71f7607fc3e8882303ee3c9c02d824704ab037c04a424783aa08761d2826483ff1764022803b11a23c9c02d80df012a07547aa824301664064132414b8076052c0b587cd0f92217c81e81ff1f6e16c41ee839e83ff1a1c4a08fbb03e33d940508090804b0384780803b029a01ac7bb80250ad63a5c7a385bf03b2200c40287fd0fa2223440f88d102d63c9c7da80df0d3a1a2c24e8fb71f76117c8e980bd04ca46dc1cd82471eca16348008fa70aba0cb20eccf470b7e00ec7e4416b829602f2070cf01029a01ac0b58fb503e203a47dc85b71eee00ec012856b093a07fc79388d10fa61ef40ec8fbb0d2219fc7db80e107f107fe022805b22ea07bc04a41f182d63ed4780806b029a08d40748fb9085a2b120e1c1d523b905ae7808fb9085a16dc0358f77007605340128e9703ba02f47dd87cd0f92408442f87d501a611e41ee8fb70bc605ac0e1804503de05ec39180971eaa013c02d8f27013e090406441c383163d1a0b5c4730c822e3c48f8b21046a01140f785c70132187c04a85190c0626b20a6cf011dca00bc0a6816b1f6a070c7d7904101c63c9c8f381f0838705ac7da8ee500d63ddc78081ff1f721a743458fb703863eea0ffcfb5005e16dc21680bd0f9a1f4c42f87bd0d9a07647db86911f7505ae7808ee5005e00940b58faf208207c440187d10f8a02f4059847b000a22c20f8c6391e8d05ae1ef8429188600fc6f0816b1f6e2174576416b8c3232920a6c06b1eee3c0477280251d2e05340b58fb50d3a1a2c7db8fbb236e3d940e18faf0df2172c2ae8eaf112605c40b381ba838746dc7b2863507c216c48e988af116a1ff43e2821711963d1c7938227043905ae7808e9712de3ebc82086f90b9615747578b8f2522224c0dd822a829b3c04772802f00d600942b58e971f7205347da849d02d63ebc8208f47046a09b440187d111a202cc793809d014245d47b2928f03fd05ae772802f073210b42db8b15017a23b43e98fb70f7a1a440ec8fba829b3c047dc842b171e2c5411a83df02d501ae78081c300d61a7c35281551f6e3ed457782551f5d01ae0e18f01004a15ac7dc82731f6a03ac34c849d1f76188c0a68f4704ee3ebc0238add18de026479e8f4104de09d40f8806b00423e2c34281e4829b079c0228099012a018402d84710a6214fc0a6817084ef238c78042739f72052c13b80dd1e4e027c1398fb704aa3ebc82082791e8d09561ee825484ef052c7dc82771f6e2c541ee8faf008e2b7404c826f158909de0a582738d26464c7dd8faf007616dc0eec0bd206a47da0e1cf0103863ee411781dc84ab10a4126c5b1204d077677286a51f6a1a7c7db83e30d1a3eec58a84291f5e41048da8f4683873b94012856b03863ed435586991f760774228849d045f09cc13b82c483eb16b421689d683bb188c7db85d91dca07d47d790411e8e09b40ee87fa83eb188c2ec86cf10b607764458674838710ac0e18b1504e633ea0e1c42b005e0f8c1ef8fb71f5e1a4c8208fbb1e8e188c2dc877082ab028404f841f1ec9052e21584291f722bbc7d74109885610b47da80cd87ee3eba051cfbb058e3c9a031c13b02110096031818301460b1403180a30aae03348318167004a052c11591c52082154c7d78ab3155e0e6c556414b830a2a945558a8902aa0d4c7d3402582fe155c83180991dca052c352868d0d3e08a47da8fbb1f6e3c040128f4682973ee40bf855720c60264772831502963d9411990411e0213447d7414b9f72155c831816704463d1c78081710b7209b4401880510c21ef40a58fb70d9e3ebc0a28b2282973ee43558693029625848fb8fba8147018c05180cc82d741047d740a382d6155c0b38e970146255c0e140a382d6028c7bb8f65124a08bc5458ac507d62e4a0b5c0a30aae059c74b816b03871ecc260416ba20e05562ab8e970f661172051c26f0aae028c0b390d51d2e05ac19a40a384de155c18a8e970046255c7938f6501463ee4352868d1f6a15fc7dd84dd08a609542378ada8147028c492894d049a20547aa902103ba07440ed8fb71e8e3b942d691ba82971714757817080d70ac4027813503860f3c7aa806b03ea079c7db8d071e8d) (ReplayFast.packedGroup 6 0x3b947808039084200dc793809f051202ea01bc0dd1139008e7a385b91f763c0401180371ea9008e01a91bb0ff641448f091cf04b23c9c0118fa6806f3d1c01a8813037e3c9a01acf7700ea3edc0318053006e00d400b84211e0201dc7b280c1014207cc05c40778b9a01141138cf503623c9c0ea83f880eb014c343803680c73d1c0318fb7002e108403a40639e8e3ddc00b803500a601dc7aa842100c63d947808039017a1f343e49021207a3f242c191a480c7014c01b80351eee005c2108f01007202f43e690211016018c793807704123d5203bc5e30945018e0cb8e9700b647243aa818b1f5e0e4c02387af04cd014e0318fbb00a61adc01b80351eee005c21089411eca18a4780814b014201a6055881880a7005c2108f4700ee3d1c7bb8fbb00d23c9c02989431ea901a67bb8fbb002e10840348f5504863c0401c81f3017901a60348034814748148e74063806e028c01a80171e0210fc7d7803b1eee10840318fbb0d223edc0538f65014202ec3e6880b03863d540918f2701be41ca053c0350146018c7dd86911f6e00dc2e68045002e3c0421f8faf00763ddc11382c703623c9c0ea88d1035a3d52031c0370146173401a8045002e3c0421f8faf0076110421c8f7708423a5c0208f650c6a089c0d881d503d63d540318243065a087c04e91ae8083028402040a3806e005c780843f1f5e00ec01a842103b2200c3e888d101763c9c050863d1ec901a60f1898c806f00d47bb801708423ee401b80a31f6e16b40538f0101963eec0e18f550bbe46b40348f271eca016c06d89510151032e2d6864b03ba230400180ab8fa202e2053cfb901463edc2d68f77006e00d400b8421014e3eec0e18f550bbe01a47b282c7235a3c9a053cfb9002e00d401b80a31e0202ac7bb8fb70842192c46087bd0fa2209410e8045002e10840ea80a71e4e027c05c40ab806a07fc06640a3806e064c01a80170b8e480c0f782310146178c348863b08920e4c8cf83fd0b521b841c8850b18d60a7c39e40a39f761ad47bb8035006e07bc022801707fe028c7aa85e1014e46ac79340a780b60952051c3ff00be125c04a4037802e10847a3803700ef3edc03acf0100723bbc10b40698c4e08dc891880e806f3ee401b8f470b7200d400b84211e0208d42248039233e02f40ee85590fa63eec22587bd083219343138d031ec900de7dc8f47002e10847808235007200dc7aa80531f6e085c81188030c46189c3e88fbb1eca02ec04e8d02806f00e47bb85b9006a005c21083110ff6200c402903d0fa21ef44e2803680a72e3401a403791a247dc0518f64806b01a401b8ee51eee005c21080351f6a3c0401780bd0f9a1f243e887b70f8640f4411807501563edc1f185ff04d222c4053807705da014c7938f8b1eaa074c8df40ab80d2005c01b8ee5006a3c040178421017a1f2481e868700eb3c047bb8fbb03e23eec7da82270c4a3c9c07780cb08a62b1a01ac017084210fc7d78f01006a02f43e6885f0d9a1a747db4069806e3b947bb801708423ee4780802f017a1f343e487d30fa21edc405885f0f8640f43de882301a23d940558fb5089246a435a80691f6e16b48ec40699e0200bc00b8421017a1f4c3de87c90f9a202c3e1903d01a23d948d48e9700d23d54029876700ea3c9c1e991c925821f6a034c1930ba60e4c31d85e30b5201340eb92130f5a043c38b822100d203c439a838281a3189c0a5819b1f6d02ae21080ab1f763a5c3488fb70b5a1b348d4826504d23ebc2fc8437087a03447aa8767047e3c9c4908fa681a3034479388c3048a0bb47d381b91f1503468e481c1217902ae8fb82b70c9616dc2da8f551f6e3ebc7de85e903ae01341fa89130dea4322035c32d0431018e7bb83690716008201bcee5002e10847a380331e0202f48f587cc804b16dc4d440179e0200941e980171f5e00dc2e580630236464c7db80ab00d63d94050816b1eee46c47dd80c104ca208440e87b7207a082c2c185870bf5030611d82371e4e3d540ea91be81573d1c00b8faf00c6464c7db85b31e0200e401280370236157402385cb07260f4c10b91b5100620147dd87d1111a18bc46880b3020a17ec793809d01423d542eb805b01563d940ca8fd71fd63fba035c635044e2fec33840639dca3c0400b8faf00d64244017803700c602cc04e80a10b923d92035cf011dca00bc01283d300d63d1c31c8f00814f00bc46880d123dd00de00b8faf004a0f4c7808fb9014e0fec1fb8047232604247db85ad0182424435c85d3159e3d9408e80a10c4e3ce43268037206d03067db8fb91f6a3c047a380c11eaa1ae474b82791e4e03740ed905d03923c0c098820e818304148ad85e6814f3ee400b8faf072600941e98f011dca00bc0538193009a174c848832901a63c9c0608fb507ea3edc2d6843303c903067728f01004a005c7d78fb9014e030484841e59eaa019408e902881a7005c7d790911e0200bc03188d0818300bc21580bd00c71f343ee84af0a3e04747c580631e71029e772802f07a63d1c136806b90061f443e291d10165005e012806b07a603040698f011eee07fc7dc824707fe3edc00b8f6501421a2c7dd823d014d005e1ff83f10b9a01140c98635044e19c4243868b03622fec2c88017011e07ac18f8f8b1f3a079417d42479eee3c047da84290076038405e85830b62)) (q (ReplayFast.packedGroup 6 0x1c54f8265000e099c0c2817d04e22a14593892d0aa20304570400784ce0de41c38185000e09a413888fd11fe07a414a4269807e1b22133c379070e09c400384570cd2463c118829509d64b4a060c92b164e2ce445b80c108ee18dc5974265800e06145808b03007e2a4212bcdaf04ae30ba12ccc5b001e37ea12bc00f1b3d09568468a9e849f05841ab86d8849b093461083591a4109361ab8fdc848b3d9c7c2400786f20914003874f02ce0cda122c007070e319a003c185000d087e21f8234800f060400383031569078e0be8a82836f316c6fd800f1c0d03ce1b08bee800f0bcc003818115421b7401f821e800f0c1c003818106f20e1c17290fb1e6e0a5c26f870114ae2bcc837803f113228bc60f400783020c0c1228167062a0b941c38ab7024a13fc2b283670e0e00fc46c906f112a2264418888f1dd63f4c396916d028e03fc0188f81002e0cfc3ae8847108620ac3ee81e3161a041c16084a5000e03cc5f481b700520f04382838e848f23642c6424583020c14542823f807e29b2112ca8f001e2baa10fc181167908769138922843713fc09087ed22bd059627f812102ca457a10cc2710b1d083e14c822a8087011402182ae841706640c9856e8413143442c811522fd07fe48c88c9162107de0cc905283eb1cc41f941f3855a1f0415541f18f1e42dc833826283d3164c0d781e58cc6086a0f1c82b10160dda0eec6cb106505562a5815481571e4405540e585d60392017c02f11a1076e09a927883b31d6420d41d39b6600fc61941d18f4e283a0e6c4c3169907267e7858c835b0c2c379861480af23243cb870f061606b40b5861900ad04263658ee90212066a02bc9330de642ec14a878100ad06b630c81ac82eb16841f68174837f152c254419b8a96066a0dcc79705f21c6c2668c650e5d06b617a871b0f2e283c424801521761b8c379801f0c2206b20d8c6e31e5906b602b90ac833710448b1416b8f2e283a0aac5ed20dd052e0078ba682934ab457d41239e561be435c411b8aae418a02dc71302620c0416f405780b6015a031c72f239a018a084c49911d504162b580f193be2c42072c7070ded037655f92ad1515034e20c848081a320f423e40cd86a63f5205dc3e307c23e4203ac0750175032e113862481832c744b98b26816b02d423d84771b6d02f626e84e9233902ee7d88ee107c23ea205cc5612589029e2e080a6816f11a449483cd222102d66dd84751b95029e4c580a6815719547354035806a0e5a054c64f0b06194a053d26b0f09017602e88e681470904819812280d701ac59940998a1614543ed40778a6a432a00cc5eb23f2073400c81c11fad01d603a8076812b1b8c30840779f560f8c76f407587ba0f7c771407389864242035c06b1e2608dc786406b84760eaa034c3310d8e0a42031c10f05bd000e05c80030179016e3aa8753207645940e2836480af137426f85f12221014e04a80990a3226b201bce931d1612cc71a4035886208f411d8f248067090c8e5402387a60ed200bc03500461a3401b8017006a008c7dc80331f6e16b421080531dca477c0f380451eaa177c34c84490ba62b3c7b286270976193479388bd01ba016c3db88a70129014e7dc80331f6e3c042d6802f00a63d5402b848b1f69015e0198fb700a63d542ef8017006a008c7dc8f01005e00dc2108e9700ae3c9c04f81f5016a3ebc3e68437087a202c805901104ae3d947d38223065a460202bc03501ca008a029c017006a008c7dc80331f6e3c0401780370b5a10840e891bf20563c9c7b288d10c4e448c3e940379e8e005c7808fb9084200e477785e68067008c3498034804700d400b84211f76008c01981f71dca00dc7aa8f0102aa00bc0298f272372285c90291e080a700bc0514037806e3edc01a8023006607dc1148017084207446638f011f5e23b40aa824c806f008c34f803480673d1c00b842100663edc2d980371eca3c04031913f236500de7a38033006e008c7a38fb7002e10840a48f01013a00e405b40339e8e008c7dd8035002e10840198f650c52014c50b8f0102aa279c0314053806a3eec00b842110263c9c3f088190fa201a2019c03500463d1c7dd8017084246e4793803300e63d5402b825b1e02055401c80bb0f9a1f243ea80531f5e10fc7da84530191014e81090888067008c7a38037006a46e47938fbb1dca00cc78088d10f9a202c16291cf0cc900de0118fbb006a005c21082251e023d940aa862900c61f343e49021207a082c3f08a171e4e204c10b8fb680473eec7dc8035002e10840118fb70c9622e481e803700d63b9403a8f5500a63d9412780a11e01014e0f3805280eb01140f38e972056017c7b287e11e4e037482e8f03012a47cc0988517041d01ae01b8fbb002e108432588c10fa222f442f87b71172414401a8e970d9a3ebc03a8f551136402c8e78fb5142e09647938437087a088c0358fa680eb00d400b842120563d9478080a1005e02ea01bc0371f7501a678080638072409201bc0170842192c45e90211e8e085c78040239f723eec01a80170842008c2e381e91e0200dc7728acf1eca02848f88f5500d2093a01bc0351e023eec00b8421005e00dc0f4805384460b12011cfb91f7600d400b84211e8e3c0401c8023006f3d9405080bb0f9240f43f091fb1e4e204c50b40239e8e005c01a8fb90046) (ReplayFast.packedGroup 6 0xebc13e85a903ba071c19281c50efa08f420141bd90ce3cc20c8c2c517f20d9c06e803f19d2268c4d08056831b23145fc834b17e9041e58c8fce820307040838101199e2fdc01080dd007e0d3466d8683041d040606e8107133a2fdc01f824d19b503260c68191057501460288101006220c4250812502061ee43eb882f0192090411f82c28193203402888310192086444482c3078606f210cc82f101a1c243858285037a0aea083c0dd0382008410c8645020e3f3c44a900f049e3f440ad826111b20952130c199032e26843aa833a84ab03740e080211f9e13fc44c8eeb127603fc12a8ce90e1e1e5c449893284ab03747e7802106a22254807925d1fa2057c06e82e7024a42840288fcf1142215c27f88991dd624ec0808031112a20c412a824d199509561ba8241058a0b0c15d80950e12064414289bf1dd9093e06e81c100420864322810711b22fe44b4824d180508660e08107077e086410ec96912d61faa10cc3bf01ba008401f8349213226f432e8ce8820f041c0fc896912d608642ea83be8433037427f81c1004207e410c810717fa15242b888991dd624ec07f855d0c8a4a445fc410783f2070401082e7024a037427f8351007e0f142cb8147006208741df8f31105a22540af815d201e041c92e87d900a2130c4dd89bf0f5108fe15d87090509087606e81c100420b9c1a8859701fe00fc5aa89bd1382175210cc55d0382008406e84ff043a24ec07f817102b6059c11f8351105a086211fc1c1004203745fc86450431087606e8eeb11323cc410cc837077d07060e081810432087455e813906ce0bec0c080dd159a2afc13083bf0dda165210ec18102720d9c17d8219150e300a10cc0dd007e2a2a0e0c36702720bec2ae84a702ce0d7c85541ad807e2dda06ec1ad02fe060c53881ad0dce070410c821d0042155c17689a501fe4a440d686e703820874010818301b907060d6818303821e6456641c183821d2c0d641c1847e087401081ad0dce0704127927505ce060c55e424f849e06b40e0823f0ad2060c0d686e7157a2b345ca82190da6068c24784e11585093e0d6824f02ce1d5490f824d812a0b120e0c1ad03820934127c183157d093610e8021047e06b437392ad03060b141f58acc847f1afc0d6421d830a06b610e81ad159508760bd8aca835b30041f789b7137206b43f583be835b2dd40d68ec119ce0d9c4db89b9255a344c02b82c4835b2dd466c82e7043a0efc0d68d6a843b26dc4dc87ea835b3b0466c8367077e0b14600802116ea0b9c4148ce7035a087468941ad980200845ba82e71052339c26181f90a9e08fc0c440958f2e283c26781ad0129091e26181f8847f091c2108ec119b20d4417384c303f20c2c1268cfd047e0e6c443885706ea097c3cb86a8849b0c2c2619112847f130c0fc8cfd047e0b32123c4c303f23b0466c82e7024234142b0929101fe1cec11fc6cb02d508760078d050ac24a4496080ff134a07e20f8c6ef03e108660fc86e702fe060c0c28a8b14e2008495692c1157d07e62c681f9030634320fccbff03f20ce401041f9807e343c4da89b303f2335c84c83bf0432339413088c916e508663aa803f1a1e26d44d9922d0f2e19e433e859b0589083e84c83be83f316347608ce5007e343c84c83bf069a1a0c0bd8b7283c70ef423c84fb0242104c8cc41dd91f6332a0e8cd91255e30f20bec1972251058e61b803f1b8d04a65e580c71709001e0c0800680271d44374400794ce004c0038218802706140094103820604043d8409382c64982038c20f2521005e16681dd2185004e094801716762a740f186dd02fa130c580858d0e8e153c038858d09f212845808007049a09dc13687f1081a18040098ab480e31e6c38784551569004e13581a5002615bc9308a6f052205bc0b6905a802f005c57a8129002e2a3c36e817d14ea2b9496c8682802f005c09486dd09862a841348b0502c21b62009c01b0026024c0fc40178252087427f854b0f36130c003858d002e3f3c44b8601151206940e8847f0ade0a7433e88932159005e261858d043a04942a5879b0dba0d9c130915f12222434487890b15a609ec44a882d078a403c0ae815f02f224bc0618afd0b322be403887b1108e0cfc00b421d8dba05f42618a6d049e29da0a1c2671f0104a60a18b3902862cf40a1821d048e2bcc09484ff1e622254807823f04aa30c211fc261160508760be8143150904a608e80070a3a1574253816721f61d541af90dd1f9604a4147828d0aea084c7ac84c1043a1bf48c492888287050c5788143153a05f41238143047e001c08e800f164a3f2c5808357211a16743f9423f800e122408e92c11f02058c93081a516c5050e0a1803f151d050e27e8007047e00fc550879f138e0d1c0a18f30848f091c59c824715e2091c59d824704ea09ca13bd209160109d617587070b1a2a743699127001e435c07f8b251f962c02139c24703c5099e3348076848f091c59e8247153e091c579817d048e2a1413082671605091e01f8aa1007e091c11fc17d047d091e1238a8e84e310ec110426d8ad20b6c90440fb855e03ec154414382862262134d2d5160909361268c2f049a34bc1ad8d5c84cf001c94b42658a92151c0674007a542001a0f2c6c91539069e2c981a703c9001e0c08307000e2cf40038aa1030a030601f8b3a800f)))) (q (q (q (ReplayFast.packedGroup 6 0x383c71f8e7b06de06a2012c1af034a067c14c82a5053e0f4c0c9853b0a721394273852f044608a4000833b0eea03ac0f082df004a3a3c7428e791c920c6c15a8c7c83c317a43498988804b078474580251c41078627284e705be07840f3875f0722009470e838f1c2d0e4673b8e45071f0c6c15a8d6083cf3a740128e2483c3387c0128e8081d7067c15285390a5e08a43ba853b0532088c19d8001034a0a7c1bb83d301d6079c0f040eb89c6136c200840701d6067c1c5c1a5070f017c87e41e789ca136c39f81e7070e00947128e1d1c3e388c1be831b0e4a36ca1c3c4e509ce0b7c26d873f1d3a3a0473b8e451d361d7c15a87251b0d079e27284db0e7e3a2c7498e7f1d1a38842168725196107860cf829f1d0a0a6473c8e49056a139427382df054a138c26d84070e7e07840f38c8687070dbc645437f86fa10b474e875f1d150df6710875f1c49037e29d8537095a01f406f8379816200aa012c0a100490dde24885370a5e111a1a4cbd1169a00fc5e9433589262a82192c3e3064a3e4213ac4ff1632022202cd09f00b209d205bc5890a7a1e5c34085fd016e11a205ec5890a7a1e5c340848d259217f405bc0bd016d0bfe207847706a6031c19a81790a4e13541ed42f78b4e0d220d3c26f034d0a5630582fe83b30afc0ec419983321b14118410b85ee042a02bc09500ad02de05b8294859b0e6c436887d085e0b3219cc39b06710d9e2ee816884ff19fc13f43619542003c59e435f965e12e454f43578a66110a181c1a5046907b60038b10814b149428984950f3a23842aa871d014a05ac069826f0fb608d2069c16b08910296292850f0a0e137c0c285a3092a15ec181816b01a6050c29e84170892012c2e787db12b208d405286af04420dec0f683130c8e0aa21a4c25507050cfe0d78234821b0464086802a84eb10543308274835b043408c81ac84ff0f343038f9c841b0acc224400ba07a235c13f82810016162c106433988ea3f0219bc28707590876389821c866b403c44a87f510ee1c8426487ba85ff0bfc2a24331849a2b5c13d409787a6025a196c24d0da10c961f083dd1da503861ee85b101c10c863cb827a814f1a1c34d80a680c301842f840cf845a033a18fc79717b9042608487ee81fb03f401540198efa0062188c3990e8612d212fcfcf112e201c44a883b0a9605841a6874706e60c8c3b2825f061f081432180dc82e73f3c067402182e6008200fc01f00410a5e14b8020861b10d4010407180e200820d3c1a70041050e0a18020860f44f4010421f843e00820f9c1f3004107a60f4802081a7034c01040d981b200820ecc1d9004107f60fe8020860b23e4010410b82160082148c29100410c0e240802084f309e401042fb8bde0082179d16f00410bc62af802085b7451c01042c7a4d20082162d13900410b0e8048020846708cc010422984520082113c2270041088e11180208427084c0104215842a00820d2c1a500410afe32b802084df09bc0104235846a008215dc66d00410ade3318020835f06bc010422b84560082108c21100410ace3378020853b06640c98111061a0a9a0bec79d04f5007e00f817c852f007c1d34209803e08220dcc01f0371015e00f805680c7007c03140a7803e029a05bc01f016d02ae00f80aa852b007c8bc40d9803e0362085c01f02150a4600f84d88513007c95f427b803e0a5213cc01f16f109de00f89c882af007c0ab4275803e4152139c01f0b4909b600f87ea821f007c087426b803e1eba134c01f09a5099e00f88c884c3007c85c4255803e1d12127c01f1151093600f898a848f007c81d423f803e40a211ec01f1fd508ee00f8ff08467007c32d4231803e16a2015c01f005508b662a800f1c01087628c873e8433199c010420f94ce00820fcc971001a27fa0f8c755253907768c78020838f08b401041c5a2b222540af900f0383014492e41ad803e065c84b418189fe04841a882e7078a051a0b5c6690041049e466802082030d1c3c3871b06a903761188020800f001c01040a58466008601083bf020203740528a71151600fc8268acc814b05ec01083bf0202029406e803f21322dda052c10102f62d02010c0a5004205ec5454021804207e405280dd001a130c0bd8acc814b040406e8b41035a091c010c101038200845bb80dd007e2d02010c101038229c406e8fcf112e201c44a883b201e152c0b582b103023b045a0802116da05841b987ff069a1d1c19e8ee908ce184c1918321024e1d94052823b23f6228c49e416b8202070406e8fcf112a403c5b5816b00421b745a0908d16d905ae08081c116d603747e78897100e152c0e28b6d1dd21b2c0b582c4838b04040e080dd1f9e22548078755168216245b4892f16e1070606e817b12062404545803f11922b320c8c4fd06fe41ba0c6c6f308c20aba080c18d1d8204020c6c101031a00840e0819103022afa0e0c18d21d600820c8c0dd09fe41fc1df8f31112a403c7a18181157506360c8818d01ba07041df868312d607041df80dd032213fc19e819b0d9606340de82e50d0607dc17682c506ce015c60141c183820bb417281f1137a27043f541c1858a06440c6821d0202037409083d90a4241d481f87ff107e03fc80788951f9e07e45aa825f02c21d242b1813305ea1b6c82b86fb081614743d284c70556219429486590726) (ReplayFast.packedGroup 6 0x155c8318049014a15ac0ff82ed01e201e41bd82252526450a03cc0a5003a1ecc2ab906303fe163407886d300920bb437c80790ad602ac65b84ab0d861b042ab819d03c202c41508fa11dfa3e7c0708f9681573ef47e2833d015615da078c3350405035600e802900c6155c83180a5094e05f428388e1097e077434582d704f603544aa875119a2224a06ac1670c620cb2066c01d020900a6052856b003a03c406a801d00c6155c831817f014a15ac01480cd06c22ca2066c01d0f6602942b5833d028a2a44055c0ab15f500a600e87b300c6155c831817f009202942b5858d00522c9c58a8b2916422a5c956856715f60dec1c08ad9044a138406640298b1a128406a801d0f66018c2ab906302fe0124052856b0a9a046c54f8a99152a2a842b3840f077a11d4166833d00522a441bd8224823705fc2ab90630ad602943d9801d0157003c0ff40638aae08640314079814a17cc34e8687000e23842c6814d02462c4448a8b0901562c4c369807902362c1a091c6870d3a1a7c47080a50aae418c09181dd0aae15fc26f80a502fe01240e38b27152e02ac36881491651071e2ab9063029a23842c6856b06722c740078a94829b02942b58b2f1642003c54c40d58f6600743ce814d01aa0d7c793414d840e1e7474b85570e3a05fc3d98185014a01241768f8b043a2a5c54c8a9508ea3ed40e38a9101aa2a34793834b1f4e0d941648f550482096c0a68f76838f05fc2ab87b3003a0614052837b02ce1304189845d034a09bc0e3421d8f661e74052856b001e03541c08f26840f00740c28105814a04120ffc35f00922c745938a9f165e07fc570420380922b8c5948aa116622c7c0ffc35306cd079e2e1819883c31a34351878483930dbc76241af84de080a0d4ced71da210b4753418f85f2095414582a882fb1a9435188e082c718cc8a48d35018e30d202ac0551bb1055e10a823082a308847eb9140826f322c5ae8ca318ee14ac5f2410b929210a42268f9481ef107401540a981ee02a207cc301043903de81a800281eb12245e3803f169503ae126878c81bf0d1c36a8354816308ac0dd823481172c3c48a8a93031200fc0ff40638f26495202ac03f1881009e0b18dc4803b1e6438785110f6605fc2ab87e30e3a015400e859f004e0f440ee86990d5648b43c590bb172e0b2c09b405580c61e6428881850fc601540ab87270de60d940be40638eaa4a7438784cf0cfa19e412a82f7049e1c9a02ac2f904c101260038a79007a155c5368a73014a1ecc38e8a7d14fe21c453d85af00aa21e40b087f914ee24bc1bd8a74807b001c0c440258986072200cc5190e2604c454085f5050e0cdc02d81d5008a017c085400b834a005a000c52f094e00048488537061900061bb819f054a069401280010032002c7348aa3196610b470d400b8092000400c81a5000e067c152837700160dfc64c400b80920f4c0cf829f054a000400c800b06de3a2c01e837c80930f4c0cf829f034a000400c800b000e0f4c651836f1d1600f4710400b9d0200f470f4001804a067c14c82a5053e0f4c0c985390956127c297875b0eea08cc11385d70002063c0248e7f1cca3a047448e0b1cea387c1c685bb0d7a0c6c050803b0686211c421882b10be1bac452903d00160a141d086d70c5a18ac10380f701f212c4383852d047208dc7e640498a72067c14c82a50a5e1dd40c984ab0466069414f804909ca139c16f800700c618240d74063800e139426d873f035d012629c819f054a14bc3ba8227032612ac119804909c6136c2f481a8803300940318001044e39bc0cf829f1d0a3a3c1b782a51d461394273829901d60b7c16e81a5000e129c00c8ea1244600940318001044e39bc0cf829f1d0a3a3c1b7829901d6139427382df034a001c15284db0e7e2634716824918ed018e27284e7033e0a7c14c80eb05be0ac401281a5054a01241e98193040a02c40318e7f1d123a1473a86bd0636037c14080f520923a1c40b808a816339c47348e671cc639bc2dd831b0016386c42d803b073e10a473986a11cd9018e0cf8299040a1394273829f01d60b7c0d282a500920f4c0c984e309b6054474781a9040a139427382df0a7614dc25680f50bd24174058806303c1054627282b1000e064c25384db06de054473e8e7903ce1cfc91141e789ca139c16f80f50bd239ec82e862903cd05461b7831b00163fca075c15101d600020a8c025034a001c0cf8299053e089c7478e6f1d0a39e41b7822302a23922111c4e309b6484c8f9840681bf138c26d84070802037c1c340eb83260ddc0cf8049053e0a9414c81a5004a03ac10284e309b6484c0d441e78b5638a20f0ce8b1c42384c7488e2b00760284048920b23dd06a6203840101be0e2a075c00709ca136c075873f035206be08882b88353139426d873f0a7214ec102833b094e39fc7448e750636324464b86d3192903ae10280dd000e03d407583ff0352387c7328e811d1239d47208e8701420e342dd86bd0c5222ac40d8090835306a40f381af03c2385a0f3c5390a76081419d8e6315920c6c63e41e18a7214ec102833b06de06bc71f8e451c8e0c6c2148d8a835f0dbc11b8c768353399c71091b71d2103ae0d480eb1c42390c70986511d2106a670f8e411c22194474340eb800e03ac29c853b040a0cec18d8c8b06de2b2463e40eb9cc6)) (q (ReplayFast.packedGroup 6 0x16342a785bd0041022e08481ed009205fc0608087004a00fc2a584fd1e62225c4038ee91d822a42043c029010e042417b803f0625021e00e831301160bdc043831f09861634096910f063504b6189812d05ed021e00e831301160bdc043812d0635021e387808b03fe14641808131068a04447c081590a76017411e808705b907fe17b801d004a0c4c024868306b207fa045c30d05ee022c084800f021200fc17b408b803a022a0ccc3691eed009616f802903da01240128af50332071e0e38108848321fc662402595722a840148b3b004a00fc084402583da012417e813100522cec498851902220cac2618025022a428c00a858d112e08f430081a51f02005c59441ed827200a401e41d9878e0052060c6cb007a1fbc2c686d301822a820cccaa106822cea084c0290482012454f8b3903da0664581820f167a152c19e825f021216320ccc24100920b4454f8b39025a2c9c0f68ae105fe2cbc0ec820f02ce09040248111156e09bc0d283050612044c1b682a7073a0662120c139007904de1928f9882170d6c38382eb0a0a04847e9882711b6403c418817904820392066c10b0199001e003813680ab001c02a4373800e0e0a06fc00701bd009e00380268117001c04542b9800e0ae2080c0070201074600381d083e7001c0f94057800e015a1b3c00719310d9600391c082ef001c0bb4355800e0d521b0c00712a90d7e0039082869f001c64f4345800e24521a1c007143d0ce60038dc0866f001c61b4335800e371218fc00715cd0c6e0038af68627001c587430d800e2c2217bc00715250b7e0038b1285bb001c55542d7800e3732166c007175d0b2e0038c9a8593001c61c42b5800e359a14fc0071b950a160038bb08503001c6e8427b800e3762134c0071bb5099e0038dc884c7001c5f24261800e2eb212dc0071769093e0038bb68477001c5d94239800e2d7211bc0071b2508ce0038c8a8453001c5cd4225800e27b2111c0071a6d08760038c76840f001c69e4203800e346a0ffc00715a907860038b7e83bf001c61f41cb800e30f20c4c007183106160038c3a82d3001c612415d800e302a0a6c007188105260038b4681a3001c18940c5800e35b2061c0071bad000625380010fb502f62028014816b0d4c886837302c20cf43a380d10fe1026e1c486a100e9019e0038d3e80c704f411a4059869e3bc2018c2f904d1005600a8031041e3132018c015029a02d200ac007030600540c480150306016410781c70062003458f4031963a005605a818300b2005401889f1007e083c6cc8d9b04ce130c05e8b9d0396018c0908895201e06d469440318306083c0bd8161016a0d3402c803f006237bc5e084c3013637a48ac8d74806302d41a6818300b20cf43418bbf0986097c5dd4015816a060c0a48031002a312a018c183016a05246a88067006200546a340318242016405a8185011222548078149018a06d4031855b016a0d4c0448895201e05a4061882d02be057451e8a3f006235ca0c2c0b5029200546f740c5813602d409080590112225480781b5018a018a018c18104ea00c43b74183830600a2033c1850ad605fc00e80a500cd061605a8149030a005600a80b4813702d402c803f1bde3b046cd809b201e22542618fcf1bd1072e7e78089177506be0c78230830b06145df416382d60c0a05ac007160e001c0d78059186a00fc6de84c31b723f3c44a900f02f62eac1a28007035e016461a803f1b7a282c05e8063098636e47e7889510e604b42678db50ce602d40b141af800e060c58340158396005200cc111003100566a8801500b104ae30c8095861601460d281ae802b071c04a8015029a313200ac4c3062a15941a8812b002a04b413281f10e1e133c3cb80bd0cf219f4031825505ee093c39c826309e20b942b888c706ea225480788311fa2247449780c902be35245c08d43139a06040288274802b001c55686190616005402b409593b6025407041c7853a099a0a4cd51038e052462641c7807e01620c2c17b163901660038dbb1892071c6f581851b2e003c6ef80591635071e0038a3900ae32a20c2c1851bda28e41364185800e31246dd81851bd64ab44788bbc830b2c6c0038dbb067a1d1c62484c302f6379c5de854f01361fc44038ca90eca190c179417d9f6a3c042148fae80b3059c0968561147205ec5de849700b2018c6a2812102ce15840b880ff036a1fcc775912b1bd6072c6b884c3127613e46f3414d8292312c003897700ae2f9a0a4c14d0292311c3698c4920de064444b8c1b100e34647608c268293053408e817d0aba4a440a48c2682fb157462484fd02fa2d2417681bd2596309a0bec17b152905360c18a9482930d2c6064063962e018c0c18de280c7311403180071466015c6534145825613fc1739218820b1a6c34e8104808b011411a4123800e077c189411b833208ea082cfaf1dca0f7c7da40fd847a03f206bc00701ad03663aa870f01b20c7a03cc0791ab903c6003860e81c303c46428be1007e321c0709099191103860708c8501e3060c55340e198ea2f840068c8701c203c45ac8089112a403c0b4898f018e320405e8aa681e305ec55340e1800e31fc1a98c7481ab001c1b240cd9f223e6c21689488157113c57d40799abe00fc60b4063807e3792014c1850f3a00a4031817f019a03542c6801d0f66) (ReplayFast.packedGroup 6 0x29601e8d31028a00f4618816906a60074090800d1b42152417f915f1b4e22548078179017e01dc340823b08d900f60c18163007e00740b48183041e30cc0b181af00ee1414798889510e6152c0068c2905da00f40528c2b08ee08bc01481250ce6452c56080bf09aa15b40774125807a083c6198169035e08bc44986d517c60bd40d2825506b902960ec825f209501de2989094807b083c619801d02d20bb40c181630a0a3cc4604889510e6003461481f9032200f45f184a70aba09bc0d38077185609fc12381a5016101de23d86330b5e092412e8240801b051414b807703a6029414b8169001a06bc0a140a58366049203bc76d0d9601dc1068311014906ce00e8c31024205a427f8f31112a403c6988353036a0f5c0bc41af803a0bb407f89a5023a30b20b4c145046e00fc0b4419189fe3cc444c8eeb111e0bb485f86d318be135c12584ca8297079410482f92175011e023826c803b05ec00e40a59b5600fc616403d9b560034616401d807a2e9c00e8163041e2ea40068b44807b00f45cf8229003a00845c5893f035e06e417d922c807b00f41078ba8807b2d1400e8163001a2e9c114801d00422e2c3898163127e1e5c0d78b7d04ee48b417c82ff0e8200f45d0401d8ad602945a28b9f003a052a01bc0370d964b1a0c0c4c3192105160c1816280630d1c018835481e300a405e402182f600840b1856503660d440c884c301e22ea45048a051b5a0b9c27f8181028a165c0e28fce81e306cc0788190836700841078c328323058c1a08021024b083c6d9402182c605ec0108125001a2e9c50081d50aba0aca092c02102c605ec3ad8b45038e064461882e709fe0492010c17b098607cc0b181b30eb62d6c0608c91132e00820f9c26f03ba015a0e3c75b1862267c0c8410789e6041a0d9c20b0aba0b6c0b1817b04a62d1427f825718620bb41058c330322049683781c70d96225444c806d1062223c35685f318621c1c5a28125056204740f9827d058206cc0fe8be284a705ec12b816307ca094c5d341919862064461941f983f2281a12bc4c3041709a4105817b04ad082e17482e705ca058c2a384f31f9e225c300820b02f62d6c02b8ba684d305ec0b182571096220212bc16317460f94616416399260b1c137816304ad07b60f68268858f27ec02b429581d226aa0c7c1a5046a08ac14a8635031e09e2087c26f034a0ee408782c685a3076423740f1856203c2159cc31004236aa072c895113220c444780e51c6e0e1214ec1e503b20052042c1d908d500660428018805300a400c408d811a006203ec07d00310a5e24b80188527120c00c423b891a0062076c0ed0031039e073801881d303a400c40838106006203dc07b0031036e06d8018845f08bc00c412d832e04b202dcfcb00b504de09b80bc81830304131415f82be08ea0a2c3510289035e3cb80d6831f169c0c74291a44e0cc2128c25103bd01de1598076819313cc064428b87a60ec213ac3d3076d09b61e983b2802b102400a42698802005212fc48700290216042801484ab186c00a42098c2e0052046c08d002907fe302801483ef182400a407d80fa0052040c081002907d6284801483df0f2c00a41ed879200520f2c515002907561a882750f7e20b20e3c08909fe049417387ec8383187400a41af8cfa19e412a81b882f705ec00c419b8912095c60882070cd6354a077c0ef0031026e2028015033606bc04d8ec6835f0f741f18ec48337101400a8f7f1d920f7c7be41959e22090c78c40418d3a1a6c7b08efd1f2e3dc47d28f9f007610a402040d583ba0c8406c80d482ff03cc5f4803f1961057e5ec833d174904c628b801480ab0154134412d8c6a088415b832c822b32f422c8cb2822308ac149833a807b14f426e92c90079043e2f48195045608d431a85c1035d04260e5847708f60b24082c8d5002903e60b3833a81c70d1c63184c306960d346078c11182a13cc19e80530336190c36580e317be0bcc01e40e382220b82064c5471d6103065f9833d17c502ae086823e81373dec1f08f7e80ef157403b84bd02e1024e0718018811f41045fd90908117124400a403384861094019408781aa0d5415c8f8e80ff041404d4075880a01d400a402989360052012cfad08523bfa00cc01904da00a40128109124e00fc47e405b9f0206940494049834a0342021ceb524f9009684c801983da01240e3804302fe00640438025001a2a3c060819080a70cf48714043838e05fc54e801915e2021c01282e903ca20a44698b0080430b9c1a884f90ad245647e7814507b209d40c0815f112a20d480780c903810066010801d003100de17c81f70586160401b839912b212dc30480ff052e0a2c155403788c611244d5844703620a4408785370bc90066010803d060204c40438025098600640888a810b1a010c02980f9055e00dc0f7833d1551014e04380250042130c2c68fcf112e201c28c811102622a0400c829d0d96405c029807f011e045411e80151f0202aa029c02100322aa2021c0250042130c2c6854f007a04440988a8100320c040438a9d16020cf41a68161006e1b2c420827d00b60a9c0ea8ab4806f04c454083010a321c4c07c84650086467c182803703ea014a010c1ed009205fc04589270212021c01281e5153a03040988ec116020cf41a681610266044455a85290412))) (q (q (ReplayFast.packedGroup 6 0xa1c006404d851a0032025c1e1067a2e2201ec263069e1a0c11c403b8426003201cd2090a82184a01bc33d197900ce108800c805f0a5c11780d302d6000411a400b80160032011d2c1001900761358378802300a40768001043e08d411585cb0c6a008c1458011009615749488220802b000414582b704690006000801d2122174c0268023002a00748488001022e174c0268193065200bc11f40158326020411e8112800300740398000800f0d5c0064001803a42442e9804d004607d404781a50002064c1948a57023a147c14d9291047e224c0c1804f03de01f411780f300520054077873700ca001c3bd868f05b2037c15c8f4d1ed600cc7c640078202021c003813509de0d7c7c782e3033100760b5822f052e037400e84eb1295002e1b0800a803b08bc0b580dd006e174c0c9801d054a0a641448ffb007a07fc00f4037809a174c9608274805f01342e9802f025e41a408b82a102b100b600180bd01763e4a002c3630019000e753803b1d7e3b341178005044e3b5c01680a900061d7c3e687d31db61edc3de91a9006e00e476a82010b5a17e4152871f030600740bf4039806e3aec016803b1d7e00141138ed71d4e000c3e987bd23521f24445822f1d86017476c8623048619da01bc03b1d7e001476e822f00721a9c0eb803701dd00e6753802d00061f4c3de803b1d7e00141138ed71dba08bc76a85ad23ee3b6434a80ef00a200da016c03b1d7e00141138ed71d4e108421581a91da6174c026805e800b08bc753803b1d7e065c75b8235007205ac002806f054e0aa4034802d10063b443e891fd01663ab404e80650219001611782351d6e3b0c7538ebb1dba1a6c3448ed51db216cc0198005241d01be01d8ebf045e08d431a8eb71d863b341678ecf06d6053c7538039042e061c76a8edb0bd2079a034ceb70552062c0168ed08077081411780dd00761a2476e403b845e3b641028ec31d4e0374050816b012220643e880b30b0a00ec7598ed1023a44d202fc023005101763478edc80b700dc077805f23b647c411386b2806f46fc065898d0d65002e14180370015011e104825f053900de1228319062e3d72017c1310a1a09d2010c315060d002e199800c8013002408390c3001600dc60e400b801203241cc87ab0d963f3c44b860109ea0084017830b001500be3d586cb01920e6417881071f9e228442b856b001a038406080e306e1008600682f105ca15840058bf300a6190c22483d521e24364076816d0a6e09c406e400b8ac20694137810f01f615bc115823500d229bc0dd40099f9e225c4038601001a13d407f802f05ca0b9c09d800900160384010829317d6266c25990991dd22fca005c10f00b50026172800b001200de0878be880130b94257847b0736005c84880091dbe03b40e4402f81fe007407f8fcf112e180444c889301ae0be4087896512c62fa423d839b002e0b540398f91012600ba005cc1d00160382010c2f9011600da00ec297028500661178029060e03ba006c00d09860064023801d0ac20084041807b00de09bc0ee823501560aec02e406f80f6020c2b08193035602ac02ec27505290086006812b00310076006830b0986060c0b1801d008e140c01082650ae2225c300805d021e06946ad80171ab1017607381dd0306058c00e80470a06003426182650ae2225c300830b0042069403c8017031e356a023c00d0382023404a4019801a06040c181631f9e225c300806f191a006402384b5089e0e64078806f191a00340c181630302011c2278208808f01bc6468047001a060401080e10306058c365858100ba03fc861820880bb003401080e10e26011c365858105f21cf4353800d0042038417c82ab04fa060c0b1806f191a011c2c0809f0986006416187290302007402e90c30736026204fc47b0411026605c8eca80bb003401080e1008e08242c0401980de3234023801d001a06044ca802101c21c4c0c181631f9e225c300854705f204cc5f1813900da03a406d816501fe0634449819f0362017400c86cb0b020b0c04b823f005607dc0ab83e6803312d42278399003208fc01583e7042a08c40fb81ec80df011c00e800d03020084070818302c63f3c44b86010a8e13e414b80378ac2130c01b404781320a5c04c80ed0126011c00681e5003a060401080e10306058c7e788970c020be45f18121132e264c64690c30736005c039802f21423b141b98ede805f01bc09d8ef71e3e00bc04f81030f99026604c8047001a079400e8181004203840c181631f9e225c30082f9014a3234861839b002e01cc00480b982763e42052c00d003a060401080e10306058c7e788970c02151c27c82f9011603fc064839901a5026600681e50306058c23d8479191a049c6474047801a079400e8181004203840c181631f9e225c300854709f20be45f1806d01d2059407f808b191a11ec023408ba58e02e43658099055d011e006818302c600745f18121030208cc03690a101ce03a42618c8d008e0e6c4778fa880f309bc010800d1ab227d40c7403d811605ac3594021804208940068057046500360b480210306003403c402183060082006c183007a30c40b48d3106a6029407f801d024200346d089ff02c649f41e284ff05fe225444b81411b4e403c300806d192a05e4099811d023202fc6d5852303b2097c0ed80f708d5) (ReplayFast.packedGroup 6 0x2f6484c84888013004c005817b030608bc0ee8011003200240368f43024219ac3f98eeb041e381c2618e0309f2051c1738cbd031e3612009c00b02f6060c11781dd002200640098f43201e225493e80e68027002c0bd8183045e07740088019041e02d2005c17b002200940bd8183045e077400880190016002407384ff0a9215c444b8601113208bc0ee820f00da2fcc046808300f6069423d823d19e2315c1cd801705ca0b52008c02f001201b411781dd030605ec3a380110042004c0e58c51169e0cf41a585510062214440387650c86007411a403183960dc402c82ed17de30840c78c58802700840bd8031112a168441d8012806341bc7988fcf09fe07345a84013805e152c010822f02f6060c004806d01d200443a3875b11e6004c0ad8031067a0c7419b809519e2061407281df02ee317c3b0842d084e190c77a8f07053608d2018c02f0a961d1c01c87650ec6190c3658235000245cc04a81a517d203945f64013805e1594008874703ba00d4018809101260d2c013906f112e02542118185023a004c4498611015100d6479854b0e8e00d419e8323061e1d9201ac02f029213fc7988897066e15943a3803503be108c01e8184806b00bc04a8337098603b2010c02f045e05ec0c1800900da03a4008874701b607740b08359006a20b40ba883f00420cf407d82610986026201ac02f0e8e1d6c0ee803501761224010883f07da443405b8128806b00bc3a381dd1e861fc441e8021067a0cd401a800f801e030a01ac02f066a05843a384c305020eec05b829e80430d640b08323040a08ac03581c30069004601781dd002200845c2820701960cf416982e718f2063c690402182c2077401f8043105a2e1c02b8b5680231d1c0ee8b431822057427f8021067a014c0df80310126190c36586d3046a00dc6074009845e07740c1817b001200640088b431822057427f86450112014c60388970c86201c06e871b00420d1c0188093016234640568cf1181d00865a1815d0c8a301c19e81dd014a063c5ef4011805e060c00480111a9a003c6a9812b18f10046017816102f6060c11781dd001200643ad8011007e010c41680211705010e018834d00cd00860258b870f2e008403f82ee803300bc05e81610032083c5c48d4f0086355205ec20f18290066018834d041e0152004c02f045e060c008800900320d6410780b52412403c44a80bd036e00840958114817b00bc1ac9209201e225401f915f24fa09942618dfc816b00bc11781dd030605ec5e48bd9049e0bfc5108bcf01ee2f6a012c20f16a50066004818302f6002c071802f045e083c6298549017a04ac5f9400b841e316a004c02f045e060c008817b0eb6002401284890016072c6288c590aa20bb43b98851100e3ba436589390341002e017800902f6060c01284890e8e0064117801103ba05841ac920908b61fc413e883d0646081406e80df056e01fc34d868703fe091c005402580121d1c00c822f030600440ee817b0062008403f823501ba081400e8161064620fc1f68f43221a02fc094823b01dd00760d28bee80131d1c00c822f002205ec2a58025003a03e401084fb037e1b2c8b9812b167e00245f64021841203c200ec22f002203e411781dd00621a0c05a801c802300440008020803b00bc00e40b5845e0774018868305fe08bc0ee879700ae05f411d8b60804b00bc00c818302f608bc01c803f02c20d6407d882d01ea0bfc5e6823b0d0200840778001017e02d40128fb2807300e41a580a5814a2d4427f80530c8608d40d28bf0814b1d1c0aa84fd0c8606f411a82ed034a2cfa01cc7470eb6077c0aa86210c861b2c0bb8235006f000449c4019805e08bc0ee818302f600dc19e8095007203e401380fb0032047401e8893012202a4009861080330cf40ef906f112e201c2a585650e8e1d6c0c2817718be2dbc2118761085a00a400c831d084e3bd414d8f06807b129c08e855d112602940d2803c81f700fc0b08359105a096a07cc02f045e077401884c301f20984341833681f308bc0ee8031012a0264076c18501cb03540a58579037102663a381610d060a141d180f7059900e6017833d0e8e1d6c11781dd01760cd40e58099001e058490480c30fe2130c14083bb01ee0a7a01bc1830072083c01781b704f604ac01b4039841e05ec0c180e3045e039c2a4834b007202f401f816117b6010e021908a817b0d2c0ee8b5318ba13fc2b88bf3034a039411a8c23057e029c1dc4039869608bc0ee812b098602f40768895201e00e407bc23b016d03b68af889e81cf00bc1078bc918a63d0c01f900f1bfa2254261817281c700bc07180272132099a071c20f049e05340218f428043008407740df81e201fc06e40d982a6034206bc17b0571034e0a98048803b015c5af400b862a002a006c01d0019006618a801880130c540044031862a00c2065c3150335032607c800c8183044400640bd862a030205dc31502bd02e608d800c8167036400640b1862a0542054c31501bd029618a80b081430a44006409f865a003204ec1f10019026618a81d0803f007c006407180e2003204ac31503d1024e18a825081230c541aa408f865e0032045cd510019021e139800c8103496c00640799d820032039cf3b001901be3aa800c80d30cec006405f82ce003202ec28f00190146193800c809f)) (q (ReplayFast.packedGroup 5 0xa48cc84fb1132223c0038003003e0204365817f01c2113c3d18cb8800700bc117800101ba08ec05780290042007411a81a50012008c0098063117e05ec00b801103ba017c02480d7073a000c037824d0cfa021c07586a700a20aac0b785431d060f847404021801201e200ec02f01d208bc0008235034a0024011801300c622fc005856b000e01e4069801981ae03340bf400783ba02ca000c02f045e0024005856b02f6000407480db000e0034113803300da008c1328013002e00440ee80b300f2028415180510ae2225c300800f0d960e74943801501a2035c6d8856f01fe04fc1a44015805e09942b5817b054615c444c8eeb00da0234041807b03f6043407e82e5023e051c07a844f0691003e15682a9021a01ec06c400d802600440ee800f049a1a2411581a5027a077402f806f00f201a48f9807100ba0134298827900c20032007c0130022077402f86b7049a19f405c8086800f08bc00980090022077434d8687013d00061178009002207740008227000e003c07780a7077207f48de8065035a073c03b8444801f00040048033001d001e00080090066001c007c6a10d1604b2003c009000e000434d80330d0e04b2003c22f0002089c009800902f6005c0118007001e0be406a400f80be01cc0684007805e08bc0778013000e005495891352442011c9294007845e01d4078809b06de000c00c802c800308bc00980090022077402f822b000206940078533000e0304027805d0166093430880d7033a0104001802d01e200661ef8136801f08bc004807100de0322005c1830016003c4c08009045e02ca007c00b0012003c03c8c20801f00bc1178009001e002c62c8c5102f62d3c02f801902e2157406780170342316c1768707034613dc280806d073203c412a80f2803300bc0058c51045e00240bd800f002e316c5a78c5905da03fc4d280230459005e02f8219011e287415282c480270adc19f401180760afc06e400b801208bc04e80b3005e0044004809d00de05ec007822f17ae048403c8d8305ce008c151800b0fe63bac49d814701fe01b40798077034a08d411582bf056e029c019824d03fa06740778065057a11140e7400b805e00440078009045e05ec5eb8df9024201e46c18d5300463804151925d036a02fc6ff823b0d0211b40058076802300bc004817b001e1c7c5108489002201e46bc4011805e022c12c871f0046033c369810b1a99003e0098011030600bc00783348027060c0e54011801208bc0c183430165002e07f800b0de20412005c0ff028201b40774009845e07740c1817b0022006400480e3041e09ea004c02f0022060c0bd80130012) (q (ReplayFast.packedGroup 4 0x31c033400d807e246c003c02303090016164803f05ad000e004822f0022000c15b8007000a0282003c02f0012017c0bd8003056e08bc00881dd0002002c2b5806f016602840138007014e003409180c103d6008c0198051001e1b2c00a400d805e002c000856b045e077400480b3004e000c0bd80070022029c03d821901b603a40d28023001a36c4019810c800f036c074806d0002002c11791f301ae036400380130d0e1a247d08f531ee2028c791401388ee11ec2a4856b02120b4410d82cc800f08bc7b68f4f1f3e3c848d6869b1f31000e0bd8007000608bc02280db01d20774009809700361a041ca4013845e0c0a003c003045e08d40bd81a50002002c003801311321162009c00b0002001c074806d045e21a4165863307d219cc2f986b2800f00bc130833704460ce406381e28007002411780dd0066011411a80db01d20774000800b00fa023401580070006016c099802f06ce15242b98895201e21cc00982cb04c624bc10e40138312080c15a80c7032a452a003c07d001208bc06e8033008a036c07481dd010a14c40554003805e0004005856b06c90006117800903ba02cc017822f000600840008235034a0024011801300c622fc005856b02f6012400c4003805e00841178001046a0694004802300260374005856b08e6) (ReplayFast.packedGroup 2 0x4822f03ba02cc017822f0006001407780bf00120084000800b0ad605ec013808b00aa00340c481df02922364003400d807e096c03380c524fa04841ad91c2800b00bc014800b0ad611cc8cc88970c022254439823b001200040138005011616bc02a800d03be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30897 : (runProg 6 (evenMask 217) (s30897,get4 s30897 0) p30897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h64 h70 h78 h79 h80 h87 h90 h94 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s30897 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1040,Z4543,Z1040,Z1040⟩,⟨Z1884,(R (R Z5217 u22 22) u79 79),Z1884,Z1884⟩,⟨(R (R Z2654 u20 20) u56 56),Z5854,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z176,Z3710,Z176,Z176⟩,⟨(R Z1276 u26 26),(R Z4745 u8 8),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u120 Z2078 120),(R Z5356 u20 20),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u127 (R u120 Z2821 120) 127),Z6542,(R u127 (R u120 Z2821 120) 127),(R u127 (R u120 Z2821 120) 127)⟩⟩,⟨⟨Z463,(R (R Z3990 u8 8) u22 22),Z463,Z463⟩,⟨Z1449,(R Z4854 u8 8),Z1449,Z1449⟩,⟨(R u43 Z2250 43),(R Z5481 u22 22),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2999,(R (R (R Z7008 u64 64) u70 70) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z4234 u79 79),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u80 Z1661 80),(R Z4970 u87 87),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u49 Z2490 49),Z5696,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u127 Z3252 127),(R Z7677 u64 64),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3547,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1094 u87 87),Z4571,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1943,(R Z5253 u79 79),Z1943,Z1943⟩,⟨Z2681,(R (R Z6066 u70 70) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z200 1),Z3764,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1348 90),(R (R Z4782 u8 8) u79 79),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5379 u20 20),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u120 Z2880 120),Z6690,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4024 u8 8),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1489,(R Z4876 u8 8),Z1489,Z1489⟩,⟨(R u45 Z2300 45),(R Z5527 u87 87),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3054,Z7131,Z3054,Z3054⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z4326 u22 22),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1755,Z5005,Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z5729,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u120 Z3301 120),(R Z7762 u64 64),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1154,Z4612,Z1154,Z1154⟩,⟨Z1983,(R Z5275 u79 79),Z1983,Z1983⟩,⟨Z2731,Z6362,Z2731,Z2731⟩⟩,⟨⟨Z315,Z3816,Z315,Z315⟩,⟨Z1384,(R (R Z4803 u8 8) u22 22),Z1384,Z1384⟩,⟨Z2203,(R (R Z5419 u22 22) u87 87),Z2203,Z2203⟩,⟨(R u113 Z2921 113),Z6812,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4080,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R Z4922 u22 22) u79 79),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u109 Z2327 109),(R Z5549 u87 87),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3103,Z7281,Z3103,Z3103⟩⟩,⟨⟨Z962,(R Z4360 u22 22),Z962,Z962⟩,⟨(R u43 Z1793 43),Z5027,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2549 113),Z5761,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3352,(R Z7822 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1222 u8 8) u20 20) u22 22),Z4698,(R (R (R Z1222 u8 8) u20 20) u22 22),(R (R (R Z1222 u8 8) u20 20) u22 22)⟩,⟨Z2029,(R (R Z5315 u20 20) u22 22),Z2029,Z2029⟩,⟨(R u120 Z2772 120),(R Z6446 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u80 Z387 80),Z3861,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1411,(R (R Z4823 u8 8) u87 87),Z1411,Z1411⟩,⟨(R u107 Z2230 107),(R Z5456 u22 22),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2975,(R Z6850 u94 94),Z2975,Z2975⟩⟩,⟨⟨(R u45 Z634 45),Z4116,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u127 Z1605 127),(R Z4945 u20 20),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5661,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3179 u64 64),(R Z7596 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1024,Z4488,Z1024,Z1024⟩,⟨Z1853,(R (R Z5196 u20 20) u79 79),Z1853,Z1853⟩,⟨(R u49 Z2588 49),Z5793,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3500,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1064 u22 22),Z4547,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1888,(R (R Z5224 u79 79) u87 87),Z1888,Z1888⟩,⟨Z2662,Z5903,Z2662,Z2662⟩⟩,⟨⟨Z182,Z3716,Z182,Z182⟩,⟨(R u90 Z1283 90),(R (R (R Z4768 u8 8) u20 20) u79 79),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2082,(R Z5361 u20 20),Z2082,Z2082⟩,⟨(R u120 Z2868 120),Z6562,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4004 u8 8),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1453 90),(R Z4860 u8 8),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2270 107),(R Z5486 u22 22),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3015 43),(R (R Z7026 u64 64) u70 70),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u80 (R Z828 u79 79) 80),(R (R Z4254 u20 20) u22 22),(R u80 (R Z828 u79 79) 80),(R u80 (R Z828 u79 79) 80)⟩,⟨(R u80 Z1671 80),(R Z4977 u87 87),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u49 Z2496 49),Z5708,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u127 (R Z3261 u111 111) 127),(R Z7735 u94 94),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3555,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1134,Z4582,Z1134,Z1134⟩,⟨Z1956,(R Z5260 u79 79),Z1956,Z1956⟩,⟨(R u49 Z2694 49),Z6126,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3773,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z4788 u8 8) u20 20),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5385 u20 20),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u120 Z2884 120),(R Z6724 u70 70),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4032 u8 8),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1504,(R Z4881 u8 8),Z1504,Z1504⟩,⟨(R u45 Z2310 45),(R Z5533 u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3074 u64 64),(R Z7151 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u90 Z923 90),(R Z4331 u22 22),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1770,Z5010,Z1770,Z1770⟩,⟨(R u113 Z2521 113),Z5738,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3317,(R Z7776 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3602,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1158,Z4628,Z1158,Z1158⟩,⟨(R Z1992 u70 70),(R Z5280 u79 79),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2755 u56 56),Z6386,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3825,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1391,(R (R Z4807 u8 8) u22 22),Z1391,Z1391⟩,⟨(R u43 Z2212 43),(R (R Z5426 u22 22) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2942,Z6824,Z2942,Z2942⟩⟩,⟨⟨(R Z591 u16 16),Z4084,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1573,(R Z4928 u79 79),Z1573,Z1573⟩,⟨(R u45 Z2331 45),(R Z5557 u87 87),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u127 (R u109 Z3134 109) 127),(R Z7492 u94 94),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨(R Z983 u87 87),(R Z4376 u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u107 Z1818 107),Z5034,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),Z5766,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3654,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R (R Z1227 u8 8) u20 20) u22 22) u56 56),Z4703,(R (R (R (R Z1227 u8 8) u20 20) u22 22) u56 56),(R (R (R (R Z1227 u8 8) u20 20) u22 22) u56 56)⟩,⟨(R Z2043 u111 111),(R (R Z5319 u20 20) u22 22),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u120 Z2776 120),Z6466,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u80 Z397 80),Z3868,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1420,(R Z4840 u8 8),Z1420,Z1420⟩,⟨(R u107 Z2238 107),(R Z5461 u22 22),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2982 90),Z6863,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4194 u22 22) u79 79),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1626,(R (R Z4952 u22 22) u87 87),Z1626,Z1626⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5666,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3184 u64 64),Z7612,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z1028,Z4507,Z1028,Z1028⟩,⟨Z1862,(R (R Z5200 u20 20) u79 79),Z1862,Z1862⟩,⟨(R u113 Z2605 113),Z5805,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,Z4558,Z1076,Z1076⟩,⟨(R u45 Z1898 45),(R (R Z5230 u79 79) u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u120 Z2667 120),Z5990,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z188,Z3737,Z188,Z188⟩,⟨Z1306,(R (R Z4773 u8 8) u79 79),Z1306,Z1306⟩,⟨(R u120 Z2087 120),(R Z5367 u20 20),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 Z2872 120),(R Z6590 u94 94),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4008 u8 8),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1459,(R Z4865 u8 8),Z1459,Z1459⟩,⟨(R u107 Z2274 107),(R Z5497 u22 22),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3033 107),Z7089,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4267 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z4994,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2506 113),Z5712,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u127 (R u120 Z3292 120) 127),Z7748,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1145 u70 70) u94 94),Z4592,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1965,(R Z5265 u79 79),Z1965,Z1965⟩,⟨(R u113 Z2712 113),(R Z6166 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3795,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1360,(R (R Z4792 u8 8) u20 20),Z1360,Z1360⟩,⟨Z2172,(R Z5394 u20 20),Z2172,Z2172⟩,⟨(R u120 Z2888 120),Z6742,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4042 u8 8),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1510,(R Z4887 u8 8),Z1510,Z1510⟩,⟨(R u109 Z2315 109),(R Z5539 u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3083,Z7232,Z3083,Z3083⟩⟩,⟨⟨Z932,(R Z4340 u22 22),Z932,Z932⟩,⟨Z1778,Z5015,Z1778,Z1778⟩,⟨(R u49 Z2525 49),Z5745,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3321,(R Z7782 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1162,Z4656,Z1162,Z1162⟩,⟨Z1996,(R Z5287 u79 79),Z1996,Z1996⟩,⟨(R Z2759 u22 22),(R Z6414 u94 94),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R Z348 u79 79),Z3843,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1398,(R (R Z4814 u8 8) u87 87),Z1398,Z1398⟩,⟨(R u43 Z2218 43),(R Z5444 u22 22),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2957,Z6841,Z2957,Z2957⟩⟩,⟨⟨Z605,Z4094,Z605,Z605⟩,⟨Z1578,(R Z4934 u79 79),Z1578,Z1578⟩,⟨(R u45 Z2337 45),(R Z5572 u87 87),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7528,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨Z1016,(R Z4392 u87 87),Z1016,Z1016⟩,⟨Z1833,Z5042,Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z5774,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3378⟩⟩,⟨⟨⟨Z156,Z3675,Z156,Z156⟩,⟨(R u120 Z1242 120),(R (R Z4736 u8 8) u22 22),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R Z2048 u111 111),(R (R Z5324 u20 20) u22 22),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2785,Z6486,Z2785,Z2785⟩⟩,⟨⟨Z406,Z3876,Z406,Z406⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z4844 u8 8),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨Z2242,(R Z5466 u22 22),Z2242,Z2242⟩,⟨Z2986,Z6872,Z2986,Z2986⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R Z4210 u79 79),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z4959 u22 22),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5675,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3207 u94 94),(R Z7651 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z1032,Z4518,Z1032,Z1032⟩,⟨Z1870,(R (R Z5205 u20 20) u79 79),Z1870,Z1870⟩,⟨Z2626,Z5817,Z2626,Z2626⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1089 u87 87),Z4566,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1925 109),(R Z5248 u79 79),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2672 120),(R Z6050 u70 70),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z192,Z3760,Z192,Z192⟩,⟨(R u90 Z1341 90),(R (R Z4777 u8 8) u79 79),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u120 Z2092 120),(R Z5374 u20 20),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u120 Z2876 120),(R (R Z6599 u64 64) u94 94),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4012 u8 8),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1468,(R Z4870 u8 8),Z1468,Z1468⟩,⟨(R u107 Z2278 107),(R Z5521 u87 87),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7112,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4272 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1731,Z5000,Z1731,Z1731⟩,⟨(R u113 Z2511 113),Z5722,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u127 Z3296 127),Z7754,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3585,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1150,Z4602,Z1150,Z1150⟩,⟨Z1972,(R Z5270 u79 79),Z1972,Z1972⟩,⟨(R u113 Z2719 113),Z6298,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3810,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1371,(R (R Z4797 u8 8) u20 20),Z1371,Z1371⟩,⟨Z2178,(R Z5405 u20 20),Z2178,Z2178⟩,⟨(R u120 Z2892 120),Z6787,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z565,(R Z4068 u87 87),Z565,Z565⟩,⟨(R Z1516 u94 94),(R Z4895 u8 8),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2323 109),(R Z5544 u87 87),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3099,(R (R Z7264 u64 64) u94 94),Z3099,Z3099⟩⟩,⟨⟨(R Z957 u20 20),(R Z4352 u22 22),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1782,Z5021,Z1782,Z1782⟩,⟨(R u49 Z2529 49),Z5755,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3325,(R (R Z7793 u64 64) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1166,Z4675,Z1166,Z1166⟩,⟨Z2020,(R Z5304 u79 79),Z2020,Z2020⟩,⟨Z2768,Z6430,Z2768,Z2768⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3854,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1407,(R (R Z4818 u8 8) u87 87),Z1407,Z1407⟩,⟨(R u43 Z2225 43),(R Z5449 u22 22),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2970 u26 26),Z6845,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z615,Z4102,Z615,Z615⟩,⟨Z1586,(R Z4940 u20 20),Z1586,Z1586⟩,⟨(R u109 Z2360 109),Z5655,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3151 109),(R Z7556 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1020,Z4472,Z1020,Z1020⟩,⟨Z1843,Z5049,Z1843,Z1843⟩,⟨(R u49 Z2576 49),Z5781,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3412⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3688,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u120 Z1247 120),(R Z4741 u8 8),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2054,(R (R Z5335 u20 20) u87 87),Z2054,Z2054⟩,⟨(R u127 (R u120 Z2815 120) 127),Z6518,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z3974 u8 8),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1443 90),(R Z4850 u8 8),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2246 43),(R Z5471 u22 22),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u90 Z2990 90),(R Z6995 u70 70),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4220 u79 79),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u80 Z1657 80),(R Z4964 u22 22),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u80 Z2479 80),Z5682,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u127 Z3241 127),(R Z7666 u64 64),(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨Z1036,Z4528,Z1036,Z1036⟩,⟨Z1877,(R (R Z5211 u22 22) u79 79),Z1877,Z1877⟩,⟨(R (R Z2650 u20 20) u56 56),Z5829,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1041,Z4544,Z1041,Z1041⟩,⟨Z1885,(R (R Z5219 u22 22) u79 79),Z1885,Z1885⟩,⟨(R u120 Z2659 120),Z5855,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z179,Z3712,Z179,Z179⟩,⟨(R Z1278 u26 26),(R Z4746 u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2079,(R Z5357 u20 20),Z2079,Z2079⟩,⟨(R u127 Z2827 127),Z6550,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z474,(R (R Z3992 u8 8) u22 22),Z474,Z474⟩,⟨(R u90 Z1450 90),(R Z4856 u8 8),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2251 43),(R Z5482 u22 22),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3002 43),(R Z7016 u70 70),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z4236 u79 79),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u80 Z1668 80),(R Z4971 u87 87),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u49 Z2491 49),Z5699,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u127 Z3255 127),(R (R Z7704 u64 64) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1122,Z4572,Z1122,Z1122⟩,⟨Z1949,(R Z5256 u79 79),Z1949,Z1949⟩,⟨(R u49 Z2682 49),(R Z6082 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3765,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1349 90),(R (R (R Z4784 u8 8) u20 20) u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5380 u20 20),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u120 Z2881 120),Z6694,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4026 u8 8),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1490,(R Z4877 u8 8),Z1490,Z1490⟩,⟨(R u45 Z2301 45),(R Z5529 u87 87),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3056,(R Z7136 u64 64),Z3056,Z3056⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4328 u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1756,Z5006,Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z5730,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u120 Z3305 120),(R Z7765 u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3598,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1155,Z4616,Z1155,Z1155⟩,⟨Z1986,(R Z5277 u79 79),Z1986,Z1986⟩,⟨Z2734,(R Z6366 u94 94),Z2734,Z2734⟩⟩,⟨⟨Z317,Z3817,Z317,Z317⟩,⟨Z1385,(R (R Z4804 u8 8) u22 22),Z1385,Z1385⟩,⟨Z2204,(R (R Z5420 u22 22) u87 87),Z2204,Z2204⟩,⟨(R u113 Z2924 113),Z6819,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4081,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R Z4923 u79 79) u87 87),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z5553 u87 87),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3104,(R Z7282 u64 64),Z3104,Z3104⟩⟩,⟨⟨Z970,(R Z4362 u22 22),Z970,Z970⟩,⟨(R u43 Z1801 43),Z5030,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2550 113),Z5762,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3353,(R Z7829 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3641,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u56 56),Z4700,(R (R (R Z1223 u20 20) u22 22) u56 56),(R (R (R Z1223 u20 20) u22 22) u56 56)⟩,⟨Z2032,(R (R Z5316 u20 20) u22 22),Z2032,Z2032⟩,⟨(R u120 Z2773 120),Z6450,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u80 Z388 80),Z3863,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1412,(R (R Z4824 u8 8) u87 87),Z1412,Z1412⟩,⟨(R u107 Z2232 107),(R Z5457 u22 22),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u90 Z2976 90),(R Z6851 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4189 u20 20) u79 79),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u127 Z1611 127),(R Z4947 u20 20),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5663,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3181 u64 64),(R Z7602 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1025,Z4496,Z1025,Z1025⟩,⟨Z1856,(R (R Z5197 u20 20) u79 79),Z1856,Z1856⟩,⟨(R u113 Z2602 113),Z5797,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1065 u22 22),Z4554,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1889,(R (R Z5225 u79 79) u87 87),Z1889,Z1889⟩,⟨Z2663,Z5915,Z2663,Z2663⟩⟩,⟨⟨Z185,Z3719,Z185,Z185⟩,⟨(R u90 Z1284 90),(R (R (R Z4769 u8 8) u22 22) u79 79),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u120 Z2083 120),(R Z5363 u20 20),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2869 120),(R Z6574 u94 94),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4005 u8 8),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1454 90),(R Z4861 u8 8),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2271 107),(R Z5492 u22 22),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3019 43),(R (R Z7033 u64 64) u70 70),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4256 u20 20) u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1673 u94 94),Z4991,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2499 49),Z5709,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R (R Z7740 u64 64) u94 94),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3557,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1142 u70 70) u94 94),Z4583,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1959,(R Z5261 u79 79),Z1959,Z1959⟩,⟨(R u49 Z2699 49),(R Z6134 u94 94),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3774,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z4789 u8 8) u20 20),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5387 u20 20),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u120 Z2885 120),(R Z6725 u70 70),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4038 u8 8),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1505,(R Z4883 u8 8),Z1505,Z1505⟩,⟨(R u45 Z2311 45),(R Z5534 u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3075 u64 64),Z7152,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u90 Z924 90),(R Z4332 u22 22),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1772,Z5012,Z1772,Z1772⟩,⟨Z2522,Z5740,Z2522,Z2522⟩,⟨Z3318,(R Z7777 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3603,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1159,Z4632,Z1159,Z1159⟩,⟨(R Z1993 u70 70),(R Z5282 u79 79),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R (R Z2756 u22 22) u56 56),Z6402,(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨Z330,Z3830,Z330,Z330⟩,⟨Z1392,(R (R Z4808 u8 8) u22 22),Z1392,Z1392⟩,⟨(R u43 Z2213 43),(R (R Z5428 u22 22) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2946,Z6833,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z597 80),Z4088,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1574,(R Z4929 u79 79),Z1574,Z1574⟩,⟨(R u45 Z2332 45),(R Z5560 u87 87),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3137 109),(R Z7503 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z984 u87 87),(R Z4380 u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u107 Z1819 107),Z5037,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),Z5769,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3373⟩⟩,⟨⟨⟨Z139,Z3656,Z139,Z139⟩,⟨Z1238,Z4704,Z1238,Z1238⟩,⟨(R Z2044 u111 111),(R (R Z5320 u20 20) u22 22),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2778,Z6469,Z2778,Z2778⟩⟩,⟨⟨Z398,Z3873,Z398,Z398⟩,⟨Z1423,(R Z4841 u8 8),Z1423,Z1423⟩,⟨(R u107 Z2239 107),(R Z5462 u22 22),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2983,Z6869,Z2983,Z2983⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4196 u22 22) u79 79),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1627,(R Z4954 u22 22),Z1627,Z1627⟩,⟨Z2435,Z5667,Z2435,Z2435⟩,⟨Z3195,Z7644,Z3195,Z3195⟩⟩,⟨⟨Z1029,Z4513,Z1029,Z1029⟩,⟨Z1863,(R (R Z5201 u20 20) u79 79),Z1863,Z1863⟩,⟨(R u113 Z2614 113),Z5808,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,Z4560,Z1077,Z1077⟩,⟨(R u45 Z1899 45),(R (R Z5232 u79 79) u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2668,(R Z5994 u94 94),Z2668,Z2668⟩⟩,⟨⟨Z189,Z3756,Z189,Z189⟩,⟨(R u90 Z1335 90),(R (R Z4774 u8 8) u79 79),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2088,(R Z5368 u20 20),Z2088,Z2088⟩,⟨(R u120 Z2873 120),(R Z6594 u94 94),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4009 u8 8),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1464,(R Z4866 u8 8),Z1464,Z1464⟩,⟨(R u107 Z2275 107),(R Z5500 u22 22),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3035 107),(R Z7098 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4269 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z4996,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),Z5714,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u127 Z3293 127),Z7749,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1146 u70 70) u94 94),Z4594,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1967,(R Z5266 u79 79),Z1967,Z1967⟩,⟨(R u113 Z2713 113),Z6182,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3797,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1361,(R (R Z4793 u8 8) u20 20),Z1361,Z1361⟩,⟨Z2175,(R Z5395 u20 20),Z2175,Z2175⟩,⟨(R u120 Z2889 120),Z6754,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4043 u8 8),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1513 u94 94),(R Z4889 u8 8),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2316 109),(R Z5540 u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3091,Z7242,Z3091,Z3091⟩⟩,⟨⟨Z936,(R Z4346 u22 22),Z936,Z936⟩,⟨Z1779,Z5016,Z1779,Z1779⟩,⟨(R u49 Z2526 49),Z5750,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3322,(R Z7784 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1163,Z4664,Z1163,Z1163⟩,⟨Z2006,(R Z5290 u79 79),Z2006,Z2006⟩,⟨(R (R Z2760 u22 22) u56 56),Z6418,(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨(R Z349 u87 87),Z3845,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1401,(R (R Z4815 u8 8) u87 87),Z1401,Z1401⟩,⟨(R u43 Z2222 43),(R Z5445 u22 22),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2958,Z6842,Z2958,Z2958⟩⟩,⟨⟨(R u80 Z608 80),Z4096,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1580,(R Z4935 u79 79),Z1580,Z1580⟩,⟨(R u109 Z2356 109),(R Z5578 u87 87),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7530 u64 64),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨Z1017,(R Z4404 u87 87),Z1017,Z1017⟩,⟨Z1837,Z5044,Z1837,Z1837⟩,⟨(R u113 Z2558 113),Z5776,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3380⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3680,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u120 Z1243 120),(R (R Z4737 u8 8) u87 87),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2049,(R (R Z5325 u20 20) u22 22),Z2049,Z2049⟩,⟨Z2787,(R Z6490 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z411 1),Z3878,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1440 90),(R Z4846 u8 8),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2243 43),(R Z5467 u22 22),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u90 Z2987 90),(R Z6873 u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4212 u79 79),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z4960 u22 22),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5677,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3208 u94 94),(R Z7652 u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z1033,Z4520,Z1033,Z1033⟩,⟨Z1873,(R (R Z5206 u20 20) u79 79),Z1873,Z1873⟩,⟨Z2628,Z5823,Z2628,Z2628⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1090 u87 87),Z4568,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1930 109),(R Z5249 u79 79),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2673 120),(R Z6054 u70 70),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z193,Z3761,Z193,Z193⟩,⟨(R u90 Z1342 90),(R (R Z4778 u8 8) u79 79),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u120 Z2094 120),(R Z5375 u20 20),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u120 Z2877 120),Z6634,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4016 u8 8),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1471,(R Z4871 u8 8),Z1471,Z1471⟩,⟨Z2294,(R Z5522 u87 87),Z2294,Z2294⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7120,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z883,(R Z4321 u22 22),Z883,Z883⟩,⟨Z1742,Z5002,Z1742,Z1742⟩,⟨(R u113 Z2512 113),Z5723,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u127 Z3297 127),Z7755,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1151,Z4604,Z1151,Z1151⟩,⟨Z1975,(R Z5271 u79 79),Z1975,Z1975⟩,⟨(R u113 Z2720 113),Z6350,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3811,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1381,(R (R (R Z4799 u8 8) u22 22) u87 87),Z1381,Z1381⟩,⟨Z2195,(R Z5409 u20 20),Z2195,Z2195⟩,⟨Z2893,Z6796,Z2893,Z2893⟩⟩,⟨⟨Z579,Z4074,Z579,Z579⟩,⟨(R Z1517 u94 94),(R Z4896 u8 8),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2324 109),(R Z5545 u87 87),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3100,Z7278,Z3100,Z3100⟩⟩,⟨⟨(R Z958 u20 20),(R Z4357 u22 22),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1784,Z5023,Z1784,Z1784⟩,⟨(R u49 Z2530 49),Z5756,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3326,(R (R Z7795 u64 64) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,Z4676,Z1167,Z1167⟩,⟨Z2021,(R Z5305 u79 79),Z2021,Z2021⟩,⟨Z2769,Z6434,Z2769,Z2769⟩⟩,⟨⟨(R u80 Z384 80),Z3858,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1408,(R (R Z4819 u8 8) u87 87),Z1408,Z1408⟩,⟨(R u107 Z2226 107),(R Z5451 u22 22),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2971 u26 26),Z6846,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z618,Z4103,Z618,Z618⟩,⟨Z1589,(R Z4941 u20 20),Z1589,Z1589⟩,⟨(R u109 Z2361 109),Z5657,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3158,(R Z7569 u94 94),Z3158,Z3158⟩⟩,⟨⟨Z1021,Z4478,Z1021,Z1021⟩,⟨Z1847,Z5054,Z1847,Z1847⟩,⟨(R u49 Z2577 49),Z5786,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3413⟩⟩,⟨⟨⟨Z173,Z3694,Z173,Z173⟩,⟨(R Z1248 u87 87),(R Z4742 u8 8),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2060,(R (R Z5338 u20 20) u87 87),Z2060,Z2060⟩,⟨(R u120 Z2816 120),Z6522,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3976 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1446,(R Z4851 u8 8),Z1446,Z1446⟩,⟨(R u43 Z2247 43),(R Z5473 u22 22),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2991 90),(R Z6997 u70 70),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R Z4224 u79 79),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1658,(R Z4967 u87 87),Z1658,Z1658⟩,⟨(R u80 Z2480 80),Z5685,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R u127 Z3244 127),Z7667,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z1037,Z4534,Z1037,Z1037⟩,⟨Z1878,(R (R Z5212 u22 22) u79 79),Z1878,Z1878⟩,⟨(R (R Z2651 u20 20) u56 56),Z5830,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1042,Z4545,Z1042,Z1042⟩,⟨Z1886,(R (R Z5220 u22 22) u79 79),Z1886,Z1886⟩,⟨(R u120 Z2660 120),Z5860,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z180,Z3713,Z180,Z180⟩,⟨(R Z1279 u26 26),(R Z4748 u8 8),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2080,(R Z5358 u20 20),Z2080,Z2080⟩,⟨(R u127 Z2830 127),Z6554,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z3996 u8 8) u87 87),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1451 90),(R Z4857 u8 8),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2252 43),(R Z5483 u22 22),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3007 43),(R (R Z7021 u64 64) u70 70),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4244 u79 79),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1669,(R Z4974 u87 87),Z1669,Z1669⟩,⟨(R u49 Z2492 49),Z5700,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u127 (R Z3258 u111 111) 127),(R Z7711 u64 64),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3551,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1125,Z4580,Z1125,Z1125⟩,⟨Z1953,(R Z5258 u79 79),Z1953,Z1953⟩,⟨(R u49 Z2687 49),(R Z6094 u70 70),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3769,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 Z1353 90),(R (R (R Z4785 u8 8) u20 20) u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5382 u20 20),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u120 Z2882 120),(R Z6719 u70 70),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4028 u8 8),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1492,(R Z4878 u8 8),Z1492,Z1492⟩,⟨(R u45 Z2308 45),(R Z5530 u87 87),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3067,(R Z7142 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u90 Z920 90),(R Z4329 u22 22),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1768,Z5007,Z1768,Z1768⟩,⟨(R u113 Z2518 113),Z5732,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u120 Z3307 120),(R Z7767 u64 64),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3599,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1156,Z4624,Z1156,Z1156⟩,⟨Z1990,(R Z5278 u79 79),Z1990,Z1990⟩,⟨Z2742,Z6374,Z2742,Z2742⟩⟩,⟨⟨Z318,Z3818,Z318,Z318⟩,⟨Z1387,(R (R Z4805 u8 8) u22 22),Z1387,Z1387⟩,⟨Z2205,(R (R Z5421 u22 22) u87 87),Z2205,Z2205⟩,⟨(R u113 Z2928 113),Z6822,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z589,Z4082,Z589,Z589⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z4926 u79 79),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨Z2329,(R Z5554 u87 87),Z2329,Z2329⟩,⟨Z3105,(R Z7455 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z971,(R Z4364 u22 22),Z971,Z971⟩,⟨Z1807,Z5031,Z1807,Z1807⟩,⟨(R u113 Z2551 113),Z5763,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3357,(R Z7832 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R (R Z1224 u8 8) u20 20) u22 22) u56 56),Z4701,(R (R (R (R Z1224 u8 8) u20 20) u22 22) u56 56),(R (R (R (R Z1224 u8 8) u20 20) u22 22) u56 56)⟩,⟨Z2035,(R (R Z5317 u20 20) u22 22),Z2035,Z2035⟩,⟨(R u120 Z2774 120),Z6454,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z389,Z3864,Z389,Z389⟩,⟨Z1413,(R Z4838 u8 8),Z1413,Z1413⟩,⟨(R u107 Z2233 107),(R Z5458 u22 22),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2978,(R (R Z6855 u64 64) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4191 u20 20) u79 79),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1619 u79 79) u87 87),(R Z4949 u20 20),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5664,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3182 u64 64),(R (R Z7604 u64 64) u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1026,Z4504,Z1026,Z1026⟩,⟨Z1858,(R (R Z5198 u20 20) u79 79),Z1858,Z1858⟩,⟨(R u113 Z2603 113),Z5799,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1067 u22 22),Z4556,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1890,(R (R Z5226 u79 79) u87 87),Z1890,Z1890⟩,⟨(R u120 Z2665 120),Z5978,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z186,Z3733,Z186,Z186⟩,⟨(R u90 Z1286 90),(R (R (R Z4770 u8 8) u79 79) u87 87),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u120 Z2085 120),(R Z5365 u20 20),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 Z2870 120),(R Z6582 u94 94),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4006 u8 8),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1455 90),(R Z4862 u8 8),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2272 107),(R Z5494 u22 22),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3028 107),(R Z7086 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4265 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z4992,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2502 49),Z5710,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7745,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3559,Z35,Z35⟩,⟨(R Z1143 u94 94),Z4584,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1962,(R Z5262 u79 79),Z1962,Z1962⟩,⟨(R u49 Z2700 49),Z6154,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3793,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z4790 u8 8) u20 20),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5388 u20 20),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u120 Z2886 120),Z6738,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4040 u8 8),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1506,(R Z4884 u8 8),Z1506,Z1506⟩,⟨(R u45 Z2312 45),(R Z5535 u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3077 u64 64),Z7196,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u90 Z926 90),(R Z4337 u22 22),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1774,Z5013,Z1774,Z1774⟩,⟨(R u49 Z2523 49),Z5741,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3319,(R Z7779 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1160,Z4640,Z1160,Z1160⟩,⟨(R Z1994 u70 70),(R Z5283 u79 79),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R (R Z2757 u22 22) u56 56),Z6406,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z333,Z3837,Z333,Z333⟩,⟨Z1393,(R (R Z4810 u8 8) u22 22),Z1393,Z1393⟩,⟨(R u43 Z2214 43),(R (R Z5429 u22 22) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2947,(R Z6839 u94 94),Z2947,Z2947⟩⟩,⟨⟨(R u80 Z602 80),Z4090,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1575,(R Z4931 u79 79),Z1575,Z1575⟩,⟨(R u45 Z2334 45),(R Z5561 u87 87),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3139 109),Z7523,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z985 u87 87),(R Z4387 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z1827 107),Z5039,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),Z5771,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3375⟩⟩,⟨⟨⟨Z141,Z3671,Z141,Z141⟩,⟨Z1239,(R (R Z4734 u8 8) u79 79),Z1239,Z1239⟩,⟨(R Z2046 u111 111),(R (R Z5321 u20 20) u22 22),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2779,Z6470,Z2779,Z2779⟩⟩,⟨⟨(R u80 Z399 80),Z3874,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1432,(R Z4842 u8 8),Z1432,Z1432⟩,⟨(R u107 Z2240 107),(R Z5464 u22 22),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2984,Z6870,Z2984,Z2984⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4206 u79 79),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1630,(R Z4955 u22 22),Z1630,Z1630⟩,⟨(R Z2456 u64 64),Z5669,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3205,Z7646,Z3205,Z3205⟩⟩,⟨⟨Z1030,Z4514,Z1030,Z1030⟩,⟨Z1866,(R (R Z5202 u20 20) u79 79),Z1866,Z1866⟩,⟨(R u113 Z2616 113),Z5809,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1078,Z4564,Z1078,Z1078⟩,⟨(R u109 Z1918 109),(R (R Z5233 u79 79) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2669,Z6006,Z2669,Z2669⟩⟩,⟨⟨Z190,Z3758,Z190,Z190⟩,⟨(R u90 Z1336 90),(R (R Z4775 u8 8) u79 79),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u120 Z2089 120),(R Z5370 u20 20),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 Z2874 120),(R (R Z6597 u64 64) u94 94),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4010 u8 8),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1466,(R Z4868 u8 8),Z1466,Z1466⟩,⟨(R u107 Z2276 107),(R Z5501 u22 22),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7106 u64 64),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4270 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z4997,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),Z5715,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u127 Z3294 127),Z7750,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1147 u70 70) u94 94),Z4596,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1968,(R Z5268 u79 79),Z1968,Z1968⟩,⟨(R u113 Z2714 113),(R Z6198 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3799,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1362,(R (R Z4794 u8 8) u20 20),Z1362,Z1362⟩,⟨Z2176,(R Z5398 u20 20),Z2176,Z2176⟩,⟨(R u120 Z2890 120),Z6758,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4044 u8 8),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1514 u94 94),(R Z4891 u8 8),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2317 109),(R Z5542 u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3092,Z7251,Z3092,Z3092⟩⟩,⟨⟨Z953,(R Z4348 u22 22),Z953,Z953⟩,⟨Z1780,Z5018,Z1780,Z1780⟩,⟨(R u49 Z2527 49),Z5753,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3323,(R (R Z7786 u64 64) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1164,Z4668,Z1164,Z1164⟩,⟨Z2017,(R Z5298 u79 79),Z2017,Z2017⟩,⟨(R u120 Z2762 120),Z6422,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z3847,(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨Z1403,(R (R Z4816 u8 8) u87 87),Z1403,Z1403⟩,⟨(R u43 Z2223 43),(R Z5446 u22 22),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2960,Z6843,Z2960,Z2960⟩⟩,⟨⟨(R u80 Z609 80),Z4100,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1583,(R (R Z4937 u20 20) u22 22),Z1583,Z1583⟩,⟨(R u109 Z2357 109),(R Z5579 u87 87),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R (R Z7538 u64 64) u94 94),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨Z1018,(R Z4412 u87 87),Z1018,Z1018⟩,⟨Z1840,Z5045,Z1840,Z1840⟩,⟨Z2574,Z5777,Z2574,Z2574⟩,Z3382⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3683,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u120 Z1245 120),(R Z4739 u8 8),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2050,(R (R Z5328 u20 20) u87 87),Z2050,Z2050⟩,⟨(R (R Z2808 u56 56) u63 63),Z6494,(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3879,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1441 90),(R Z4847 u8 8),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2244 43),(R Z5468 u22 22),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u90 Z2988 90),(R Z6986 u70 70),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4216 u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z4961 u22 22),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5678,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3209 u94 94),(R Z7657 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z1034,Z4522,Z1034,Z1034⟩,⟨Z1875,(R (R (R Z5208 u22 22) u79 79) u87 87),Z1875,Z1875⟩,⟨Z2636,Z5825,Z2636,Z2636⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1091 u87 87),Z4569,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1931 109),(R Z5250 u79 79),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2674,(R Z6058 u70 70),Z2674,Z2674⟩⟩,⟨⟨Z194,Z3762,Z194,Z194⟩,⟨(R u90 Z1343 90),(R (R Z4779 u8 8) u79 79),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2097,(R Z5376 u20 20),Z2097,Z2097⟩,⟨(R u120 Z2878 120),Z6646,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4017 u8 8),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1472,(R Z4873 u8 8),Z1472,Z1472⟩,⟨(R u45 Z2298 45),(R Z5524 u87 87),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u107 Z3045 107),Z7129,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z4322 u22 22),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1749,Z5003,Z1749,Z1749⟩,⟨(R u113 Z2513 113),Z5726,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u127 (R u120 Z3298 120) 127),Z7757,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1152,Z4609,Z1152,Z1152⟩,⟨Z1980,(R Z5272 u79 79),Z1980,Z1980⟩,⟨(R u113 Z2725 113),Z6354,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3813,(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1382,(R (R Z4801 u8 8) u22 22),Z1382,Z1382⟩,⟨Z2201,(R Z5410 u20 20),Z2201,Z2201⟩,⟨(R u49 Z2902 49),Z6800,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z585,Z4076,Z585,Z585⟩,⟨Z1523,(R Z4901 u8 8),Z1523,Z1523⟩,⟨(R u109 Z2325 109),(R Z5546 u87 87),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3101,Z7279,Z3101,Z3101⟩⟩,⟨⟨(R Z959 u20 20),(R Z4358 u22 22),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u43 Z1789 43),Z5024,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2531 49),Z5758,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3328,(R (R Z7796 u64 64) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1168,Z4684,Z1168,Z1168⟩,⟨Z2022,(R Z5310 u79 79),Z2022,Z2022⟩,⟨Z2770,Z6438,Z2770,Z2770⟩⟩,⟨⟨Z385,Z3859,Z385,Z385⟩,⟨Z1409,(R (R Z4820 u8 8) u87 87),Z1409,Z1409⟩,⟨(R u107 Z2228 107),(R Z5452 u22 22),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2972 u26 26),(R Z6847 u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u45 Z631 45),Z4104,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1599,(R Z4942 u20 20),Z1599,Z1599⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5658,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3165,(R Z7587 u64 64),Z3165,Z3165⟩⟩,⟨⟨Z1022,Z4482,Z1022,Z1022⟩,⟨Z1849,(R (R (R Z5193 u20 20) u22 22) u79 79),Z1849,Z1849⟩,⟨(R u49 Z2578 49),Z5790,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3415⟩⟩,⟨⟨⟨Z174,Z3707,Z174,Z174⟩,⟨Z1254,(R Z4743 u8 8),Z1254,Z1254⟩,⟨(R (R Z2074 u8 8) u56 56),(R Z5352 u20 20),(R (R Z2074 u8 8) u56 56),(R (R Z2074 u8 8) u56 56)⟩,⟨(R u127 (R u120 Z2818 120) 127),Z6526,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z455,(R (R Z3982 u8 8) u79 79),Z455,Z455⟩,⟨Z1447,(R Z4852 u8 8),Z1447,Z1447⟩,⟨(R u43 Z2248 43),(R Z5476 u22 22),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2992 90),(R (R Z7000 u64 64) u70 70),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4228 u79 79),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u80 Z1659 80),(R Z4968 u87 87),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u80 Z2481 80),Z5690,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u127 Z3246 127),Z7668,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z1038,Z4536,Z1038,Z1038⟩,⟨Z1879,(R (R Z5214 u22 22) u79 79),Z1879,Z1879⟩,⟨(R Z2652 u20 20),Z5835,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1063 u22 22),Z4546,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1887,(R (R Z5223 u79 79) u87 87),Z1887,Z1887⟩,⟨(R u120 Z2661 120),Z5866,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z181,Z3715,Z181,Z181⟩,⟨(R u90 Z1281 90),(R Z4749 u8 8),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u120 Z2081 120),(R Z5360 u20 20),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2867 120),Z6558,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4002 u8 8),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1452 90),(R Z4859 u8 8),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2269 107),(R Z5485 u22 22),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3009 43),(R Z7025 u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u80 Z820 80),(R Z4248 u79 79),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u80 Z1670 80),(R Z4976 u87 87),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u49 Z2495 49),Z5705,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u127 (R Z3260 u111 111) 127),(R Z7733 u94 94),(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3553,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1128,Z4581,Z1128,Z1128⟩,⟨Z1955,(R Z5259 u79 79),Z1955,Z1955⟩,⟨(R u49 Z2688 49),Z6118,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3771,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z4787 u8 8) u20 20),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5383 u20 20),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u120 Z2883 120),(R Z6721 u70 70),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4030 u8 8),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1503,(R Z4880 u8 8),Z1503,Z1503⟩,⟨(R u45 Z2309 45),(R Z5532 u87 87),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3073 u64 64),(R (R Z7144 u64 64) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z922,(R Z4330 u22 22),Z922,Z922⟩,⟨Z1769,Z5009,Z1769,Z1769⟩,⟨(R u113 Z2519 113),Z5735,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u120 Z3308 120),(R (R Z7775 u64 64) u94 94),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3601,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1157,Z4626,Z1157,Z1157⟩,⟨(R Z1991 u70 70),(R Z5279 u79 79),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2751,Z6378,Z2751,Z2751⟩⟩,⟨⟨Z320,Z3823,Z320,Z320⟩,⟨Z1388,(R (R Z4806 u8 8) u22 22),Z1388,Z1388⟩,⟨Z2206,(R (R Z5423 u22 22) u87 87),Z2206,Z2206⟩,⟨(R u113 Z2937 113),Z6823,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4083,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1572,(R Z4927 u79 79),Z1572,Z1572⟩,⟨(R u45 Z2330 45),(R Z5556 u87 87),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3115 45),(R (R Z7460 u64 64) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z982,(R Z4374 u87 87),Z982,Z982⟩,⟨(R u107 Z1815 107),Z5033,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),Z5765,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3359,(R Z7839 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3653,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),Z4702,(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨Z2038,(R (R Z5318 u20 20) u22 22),Z2038,Z2038⟩,⟨(R u120 Z2775 120),(R Z6458 u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u80 Z396 80),Z3866,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1419,(R Z4839 u8 8),Z1419,Z1419⟩,⟨(R u107 Z2234 107),(R Z5459 u22 22),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u90 Z2979 90),Z6857,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4192 u20 20) u79 79),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1625,(R Z4950 u20 20),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5665,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3183,(R Z7611 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z1027,Z4505,Z1027,Z1027⟩,⟨Z1859,(R (R Z5199 u20 20) u79 79),Z1859,Z1859⟩,⟨(R u113 Z2604 113),Z5802,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1068,Z4557,Z1068,Z1068⟩,⟨(R u45 Z1892 45),(R (R Z5229 u79 79) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2666 120),Z5986,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z187,Z3735,Z187,Z187⟩,⟨(R u90 Z1287 90),(R (R Z4772 u8 8) u79 79),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2086,(R Z5366 u20 20),Z2086,Z2086⟩,⟨(R u120 Z2871 120),(R Z6586 u94 94),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4007 u8 8),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1457,(R Z4863 u8 8),Z1457,Z1457⟩,⟨(R u107 Z2273 107),(R Z5496 u22 22),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7087,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4266 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z4993,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2505 49),Z5711,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u127 Z3291 127),(R Z7747 u64 64),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3560,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1144 u70 70),Z4590,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1964,(R Z5263 u79 79),Z1964,Z1964⟩,⟨(R u113 Z2708 113),(R Z6165 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3794,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z4791 u8 8) u20 20),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2155,(R Z5392 u20 20),Z2155,Z2155⟩,⟨(R u120 Z2887 120),Z6741,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4041 u8 8),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1507,(R Z4886 u8 8),Z1507,Z1507⟩,⟨(R u109 Z2314 109),(R Z5537 u87 87),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3078 u64 64),Z7209,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u90 Z927 90),(R Z4338 u22 22),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1775,Z5014,Z1775,Z1775⟩,⟨(R u49 Z2524 49),Z5744,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R (R Z7781 u64 64) u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z88,Z88⟩,⟨Z1161,Z4652,Z1161,Z1161⟩,⟨(R Z1995 u70 70),(R Z5286 u79 79),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R (R Z2758 u22 22) u56 56),Z6410,(R (R Z2758 u22 22) u56 56),(R (R Z2758 u22 22) u56 56)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z3842,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨Z1397,(R (R Z4811 u8 8) u22 22),Z1397,Z1397⟩,⟨(R u43 Z2217 43),(R Z5443 u22 22),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2949,Z6840,Z2949,Z2949⟩⟩,⟨⟨(R u80 Z604 80),Z4092,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1577,(R Z4932 u79 79),Z1577,Z1577⟩,⟨(R u45 Z2335 45),(R Z5564 u87 87),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3141 109),Z7525,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z988 u87 87),(R Z4388 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1828 107),Z5040,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),Z5772,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3376⟩⟩,⟨⟨⟨Z150,Z3672,Z150,Z150⟩,⟨(R u120 Z1240 120),(R (R Z4735 u8 8) u20 20),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R Z2047 u111 111),(R (R Z5322 u20 20) u22 22),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2780,Z6478,Z2780,Z2780⟩⟩,⟨⟨(R Z402 u70 70),Z3875,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z4843 u8 8),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z5465 u22 22),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u90 Z2985 90),Z6871,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4208 u79 79),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1636,(R Z4956 u22 22),Z1636,Z1636⟩,⟨(R Z2457 u16 16),Z5670,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3206 u94 94),Z7649,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z1031,Z4515,Z1031,Z1031⟩,⟨Z1867,(R (R Z5203 u20 20) u79 79),Z1867,Z1867⟩,⟨(R u113 Z2617 113),Z5814,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3522,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,Z4565,Z1088,Z1088⟩,⟨(R u109 Z1924 109),(R Z5247 u79 79),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2671 120),(R Z6046 u70 70),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z191,Z3759,Z191,Z191⟩,⟨(R u90 Z1337 90),(R (R Z4776 u8 8) u79 79),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u120 Z2091 120),(R Z5371 u20 20),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u120 Z2875 120),(R (R Z6598 u64 64) u94 94),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4011 u8 8),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1467,(R Z4869 u8 8),Z1467,Z1467⟩,⟨(R u107 Z2277 107),(R Z5506 u22 22),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3041 107),(R Z7109 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4271 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z4999,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),Z5720,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z7753 u64 64),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3582,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1149,Z4600,Z1149,Z1149⟩,⟨Z1970,(R Z5269 u79 79),Z1970,Z1970⟩,⟨(R u113 Z2718 113),Z6209,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3800,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1365,(R (R Z4796 u8 8) u20 20),Z1365,Z1365⟩,⟨Z2177,(R Z5403 u20 20),Z2177,Z2177⟩,⟨(R u120 Z2891 120),Z6783,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4056 u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R Z1515 u94 94),(R Z4892 u8 8),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2322 109),(R Z5543 u87 87),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3096,(R Z7259 u94 94),Z3096,Z3096⟩⟩,⟨⟨Z954,(R Z4350 u22 22),Z954,Z954⟩,⟨Z1781,Z5019,Z1781,Z1781⟩,⟨(R u49 Z2528 49),Z5754,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3324,(R (R Z7790 u64 64) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1165,Z4673,Z1165,Z1165⟩,⟨Z2018,(R Z5301 u79 79),Z2018,Z2018⟩,⟨(R u120 Z2764 120),Z6426,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z3848,(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨Z1404,(R (R Z4817 u8 8) u87 87),Z1404,Z1404⟩,⟨(R u43 Z2224 43),(R Z5448 u22 22),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2968 u26 26),Z6844,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u80 Z610 80),Z4101,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1584,(R (R Z4938 u20 20) u87 87),Z1584,Z1584⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5653,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3150 109),Z7546,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1019,Z4470,Z1019,Z1019⟩,⟨Z1841,Z5048,Z1841,Z1841⟩,⟨Z2575,Z5780,Z2575,Z2575⟩,Z3385⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3684,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u120 Z1246 120),(R Z4740 u8 8),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2051,(R (R Z5330 u20 20) u87 87),Z2051,Z2051⟩,⟨(R (R Z2809 u56 56) u63 63),Z6506,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u1 Z420 1),Z3881,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1442 90),(R Z4849 u8 8),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2245 43),(R Z5470 u22 22),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2989,(R Z6994 u70 70),Z2989,Z2989⟩⟩,⟨⟨(R Z748 u16 16),(R Z4218 u79 79),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1656,(R Z4963 u22 22),Z1656,Z1656⟩,⟨(R u80 Z2476 80),Z5680,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3210 u94 94),(R (R Z7659 u64 64) u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z1035,Z4524,Z1035,Z1035⟩,⟨Z1876,(R (R Z5210 u22 22) u79 79),Z1876,Z1876⟩,⟨Z2642,Z5826,Z2642,Z2642⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1093,Z4570,Z1093,Z1093⟩,⟨Z1939,(R Z5252 u79 79),Z1939,Z1939⟩,⟨Z2678,(R Z6062 u70 70),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z195 1),Z3763,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1347 90),(R (R Z4781 u8 8) u79 79),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2102,(R Z5377 u20 20),Z2102,Z2102⟩,⟨(R u120 Z2879 120),Z6674,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z512,(R Z4020 u8 8),Z512,Z512⟩,⟨Z1477,(R Z4874 u8 8),Z1477,Z1477⟩,⟨(R u45 Z2299 45),(R Z5526 u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3052,Z7130,Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z4323 u22 22),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1754,Z5004,Z1754,Z1754⟩,⟨(R u113 Z2514 113),Z5727,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u127 (R u120 Z3299 120) 127),(R Z7758 u64 64),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1153,Z4611,Z1153,Z1153⟩,⟨Z1981,(R Z5274 u79 79),Z1981,Z1981⟩,⟨(R u113 Z2726 113),Z6358,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z300,Z3814,Z300,Z300⟩,⟨Z1383,(R (R Z4802 u8 8) u22 22),Z1383,Z1383⟩,⟨Z2202,(R Z5415 u20 20),Z2202,Z2202⟩,⟨Z2916,Z6808,Z2916,Z2916⟩⟩,⟨⟨(R Z586 u16 16),Z4078,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z4921 u20 20) u79 79),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2326 109),(R Z5548 u87 87),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3102,Z7280,Z3102,Z3102⟩⟩,⟨⟨(R Z960 u20 20),(R Z4359 u22 22),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u43 Z1792 43),Z5026,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2532 49),Z5759,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3339,Z7820,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,Z4688,Z1201,Z1201⟩,⟨Z2026,(R (R (R Z5313 u20 20) u22 22) u87 87),Z2026,Z2026⟩,⟨(R u120 Z2771 120),Z6442,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z386,Z3860,Z386,Z386⟩,⟨Z1410,(R (R Z4821 u8 8) u87 87),Z1410,Z1410⟩,⟨(R u107 Z2229 107),(R Z5454 u22 22),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2973,(R Z6849 u94 94),Z2973,Z2973⟩⟩,⟨⟨(R u45 Z633 45),Z4112,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u127 Z1602 127),(R Z4944 u20 20),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 Z2363 109),Z5660,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3176,Z7594,Z3176,Z3176⟩⟩,⟨⟨Z1023,Z4484,Z1023,Z1023⟩,⟨Z1850,(R (R (R Z5194 u20 20) u79 79) u87 87),Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z5791,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3417⟩⟩,⟨⟨⟨Z175,Z3708,Z175,Z175⟩,⟨(R Z1275 u26 26),(R Z4744 u8 8),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R (R Z2075 u8 8) u56 56),(R Z5353 u20 20),(R (R Z2075 u8 8) u56 56),(R (R Z2075 u8 8) u56 56)⟩,⟨(R u120 Z2819 120),(R Z6534 u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z459,(R (R Z3984 u8 8) u79 79),Z459,Z459⟩,⟨Z1448,(R Z4853 u8 8),Z1448,Z1448⟩,⟨(R u43 Z2249 43),(R Z5479 u22 22),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2993,(R (R Z7006 u70 70) u94 94),Z2993,Z2993⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4232 u79 79),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1660,(R Z4969 u87 87),Z1660,Z1660⟩,⟨(R Z2482 u111 111),Z5693,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨(R u127 Z3250 127),Z7673,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z1039,Z4542,Z1039,Z1039⟩,⟨Z1882,(R (R Z5216 u22 22) u79 79),Z1882,Z1882⟩,⟨(R (R Z2653 u20 20) u56 56),Z5844,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30897 ok30897)
