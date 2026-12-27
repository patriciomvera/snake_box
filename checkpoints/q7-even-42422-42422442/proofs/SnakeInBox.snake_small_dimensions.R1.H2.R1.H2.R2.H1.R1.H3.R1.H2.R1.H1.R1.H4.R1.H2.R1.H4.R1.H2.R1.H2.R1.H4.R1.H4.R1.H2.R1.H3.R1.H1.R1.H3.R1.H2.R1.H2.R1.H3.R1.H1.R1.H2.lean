import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s26910 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506535) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 1144037459110920220) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629901) (lf 765699906978791436) (lf 130306960629901) (lf 130306960629901)) (lf 16980484301)) (node (node (lf 92919001325703) (lf 123156241842204) (lf 92919001325703) (lf 92919001325703)) (node (lf 130854635749518) (lf 105565599039546) (lf 130854635749518) (lf 130854635749518)) (node (lf 974919) (lf 765702107344224292) (lf 974919) (lf 974919)) (lf 2023655)) (node (node (lf 936836692953890952) (lf 1144024269602144328) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 16912982202) (lf 140752454778892) (lf 16912982202) (lf 16912982202)) (node (lf 6510321693) (lf 6789149506826970382372) (lf 6510321693) (lf 6510321693)) (lf 17249067233)) (node (node (lf 10671579283) (lf 9298059816646293913624) (lf 10671579283) (lf 10671579283)) (node (lf 7822338331541218279556) (lf 17181409375) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 855785088431358000) (lf 6778560549) (lf 6778560549)) (lf 3309863))) (node (node (node (lf 1335435) (lf 3277173) (lf 1335435) (lf 1335435)) (node (lf 101716168335525) (lf 138549069316126) (lf 101716168335525) (lf 101716168335525)) (node (lf 1712209) (lf 765688905688498188) (lf 1712209) (lf 1712209)) (lf 2089199)) (node (node (lf 9597722763) (lf 1144021518340046878) (lf 9597722763) (lf 9597722763)) (node (lf 12819308723) (lf 123158724870216) (lf 12819308723) (lf 12819308723)) (node (lf 1630359) (lf 93469226172458) (lf 1630359) (lf 1630359)) (lf 16980599027)) (node (node (lf 46731190542357) (lf 864774695634042904) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564859) (lf 129757338665068) (lf 1564859) (lf 1564859)) (node (lf 778271) (lf 1044925280483147812) (lf 778271) (lf 778271)) (lf 3293443)) (node (node (lf 10551960982613777367054) (lf 900812289282998300) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729796874309) (lf 7674512142180183867400) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 140753326932016) (lf 16040927463) (lf 16040927463)) (lf 3359035))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (node (lf 10994520700901422022666) (lf 7084387486198430908456) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15101206733) (lf 936852085981970444) (lf 15101206733) (lf 15101206733)) (lf 140753462165712)) (node (node (lf 9887797121271134789642) (lf 12885450816) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12953526425) (lf 7379562422871689527354) (lf 12953526425) (lf 12953526425)) (node (lf 14564368537) (lf 17181179952) (lf 14564368537) (lf 14564368537)) (lf 141304224768189)) (node (node (lf 10671562903) (lf 6862945483724127797272) (lf 10671562903) (lf 10671562903)) (node (lf 141300197744829) (lf 122606686961702) (lf 141300197744829) (lf 141300197744829)) (node (lf 9445746397715736690848) (lf 8560226089090658467876) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3293455)) (node (node (lf 1008911880453079192) (lf 13422362652) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7969930299079227113608) (lf 1153011673687425032) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257833) (lf 1098982775300456510) (lf 15638257833) (lf 15638257833)) (lf 3342661))) (node (node (node (lf 11208302727) (lf 1008913529116033048) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 900822184887795756) (lf 59926672416781) (lf 59926672416781)) (node (lf 102762089264516544363790356) (lf 765699907515662356) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 13724936101522781798484)) (node (node (lf 13892837519) (lf 17046683683) (lf 13892837519) (lf 13892837519)) (node (lf 103916399583387) (lf 9371954905720602493000) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810635) (lf 882809991307231294) (lf 1810635) (lf 1810635)) (lf 9445872510601273245884)) (node (node (lf 101715631349909) (lf 138548666662936) (lf 101715631349909) (lf 101715631349909)) (node (lf 1663171) (lf 140751649718314) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1062942977795948586) (lf 1990891) (lf 1990891)) (lf 3522845)) (node (node (lf 125355601207458) (lf 954868679756480540) (lf 125355601207458) (lf 125355601207458)) (node (lf 42336231399437) (lf 7674674271766769500168) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250155) (lf 1153051260938453072) (lf 16846250155) (lf 16846250155)) (lf 3539285)))) (node (node (node (node (lf 155655) (lf 3309929) (lf 155655) (lf 155655)) (node (lf 57728185999399) (lf 837756396002181150) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854109071898132620) (lf 882793497290637324) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69826438324303)) (node (node (lf 13490004101) (lf 139651063988252) (lf 13490004101) (lf 13490004101)) (node (lf 167129056116776) (lf 116560715481146) (lf 167129056116776) (lf 167129056116776)) (node (lf 1777875) (lf 855774099891798052) (lf 1777875) (lf 1777875)) (lf 1693418338862825560)) (node (node (lf 114359947853960) (lf 1135019269370642508) (lf 114359947853960) (lf 114359947853960)) (node (lf 69823350956091) (lf 122606553661476) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369933) (lf 765702099828031524) (lf 8389369933) (lf 8389369933)) (lf 17249050817)) (node (node (lf 12550627467) (lf 8265096191712208519192) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 1044942872669478980) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 114361826410544) (lf 15638241445) (lf 15638241445)) (lf 3244331))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160359) (lf 8265096195010743402526) (lf 128105521160359) (lf 128105521160359)) (node (lf 53331750395977) (lf 8707628891700623392780) (lf 53331750395977) (lf 53331750395977)) (lf 17248936173)) (node (node (lf 10403045515) (lf 13087604776) (lf 10403045515) (lf 10403045515)) (node (lf 16577405095) (lf 123158993305676) (lf 16577405095) (lf 16577405095)) (node (lf 6510288981) (lf 1044928582776586282) (lf 6510288981) (lf 6510288981)) (lf 17114816747)) (node (node (lf 117108257235091) (lf 954846689523630104) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564831) (lf 17181696160) (lf 1564831) (lf 1564831)) (node (lf 1826975) (lf 1153019372147982372) (lf 1826975) (lf 1826975)) (lf 3178761)) (node (node (lf 8191210140627843072142) (lf 1008898681950502940) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485877828) (lf 828750301493657608) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911047) (lf 936852088934760504) (lf 16040911047) (lf 16040911047)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (node (lf 10994736881380117200906) (lf 7822320299542938452008) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1712329) (lf 1153025967607234572) (lf 1712329) (lf 1712329)) (lf 16577896691)) (node (node (lf 13758472325) (lf 13691805772) (lf 13758472325) (lf 13758472325)) (node (lf 1531963) (lf 9371846811632964010042) (lf 1531963) (lf 1531963)) (node (lf 1008925627771322520) (lf 936849888300892216) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 141304224719085)) (node (node (lf 1237139) (lf 837753097467297816) (lf 1237139) (lf 1237139)) (node (lf 141300197728417) (lf 116009885630506) (lf 141300197728417) (lf 141300197728417)) (node (lf 942183) (lf 936839987327270950) (lf 942183) (lf 942183)) (lf 3277077)) (node (node (lf 417827) (lf 15033171996) (lf 417827) (lf 417827)) (node (lf 8560262142083443753096) (lf 1153012773199069192) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 1044949475376562256) (lf 128108474212521) (lf 128108474212521)) (lf 3539277))) (node (node (node (lf 7305658333200028598407) (lf 1144021517937393688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040419495) (lf 1144016568389681196) (lf 16040419495) (lf 16040419495)) (node (lf 134704470204565) (lf 140748226986004) (lf 134704470204565) (lf 134704470204565)) (lf 138554908754148)) (node (node (lf 13892837519) (lf 900827140743299136) (lf 13892837519) (lf 13892837519)) (node (lf 138001528610987) (lf 122606285029384) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056415) (lf 1071961175657136190) (lf 2056415) (lf 2056415)) (lf 14093884496544365527102)) (node (node (lf 6789122479188201341064) (lf 7527109335172172431384) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97926681115941660810297348) (lf 116011227922480) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 8707691958588081111082) (lf 1990819) (lf 1990819)) (lf 3473695)) (node (node (lf 1324080283297005574) (lf 918844280247222300) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 59928820162573) (lf 1098981672299167752) (lf 59928820162573) (lf 59928820162573)) (lf 68726792478797) (lf 3391835)))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1138821) (lf 1138821)) (node (lf 57727649128485) (lf 1144001175226777630) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028197556239) (lf 738667307924226060) (lf 61028197556239) (lf 61028197556239)) (lf 1648386740300103758)) (node (node (lf 13490266249) (lf 10603749406) (lf 13490266249) (lf 13490266249)) (node (lf 1378133375235407890) (lf 109964048269376) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 1777815) (lf 1098968479770247204) (lf 1777815) (lf 1777815)) (lf 1693417238545760312)) (node (node (lf 10403094675) (lf 1144030866671910996) (lf 10403094675) (lf 10403094675)) (node (lf 12953575611) (lf 14161281072) (lf 12953575611) (lf 12953575611)) (node (lf 15101305037) (lf 7010528450110397169700) (lf 15101305037) (lf 15101305037)) (lf 3162371)) (node (node (lf 1279072873654468628) (lf 9372080980121890029592) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 13490512007) (lf 140753462091886) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 882809985133166640) (lf 16443547845) (lf 16443547845)) (lf 3244337))) (node (node (node (lf 2483101701) (lf 3506553) (lf 2483101701) (lf 2483101701)) (node (lf 128104447385737) (lf 102265856147496) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027448525) (lf 855760899175481356) (lf 14027448525) (lf 14027448525)) (lf 17248936145)) (node (node (lf 13624500363) (lf 1597484) (lf 13624500363) (lf 13624500363)) (node (lf 1107986675349635222) (lf 138552290541646) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510288969) (lf 101165807632432) (lf 6510288969) (lf 6510288969)) (lf 9372081034555501134010)) (node (node (lf 116558434312338) (lf 6198817661073102192664) (lf 116558434312338) (lf 116558434312338)) (node (lf 1581121) (lf 1004403882979688484) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 8707691955289546227748) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326217)) (node (node (lf 123705863954585) (lf 112155286667292) (lf 123705863954585) (lf 123705863954585)) (node (lf 99135754527527676485861384) (lf 1044923083607834632) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266164902) (lf 8707718987882426777656) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506497))) (node (node (node (lf 13221666949) (lf 107212584484888) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 12482723884) (lf 26941055131685) (lf 26941055131685)) (node (lf 679955) (lf 1153049057351761932) (lf 679955) (lf 679955)) (lf 16846315699)) (node (node (lf 43432789794823) (lf 14228676692) (lf 43432789794823) (lf 43432789794823)) (node (lf 11585104751532957843482) (lf 9372080998813587701818) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1007699) (lf 140749837697080) (lf 1007699) (lf 1007699)) (lf 139104664527037)) (node (node (lf 31337759285257) (lf 1134990677302935576) (lf 31337759285257) (lf 31337759285257)) (node (lf 1153027620231151776) (lf 122608164356138) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925349) (lf 8560118003799113007142) (lf 1925349) (lf 1925349)) (lf 3424537)) (node (node (lf 1466531) (lf 900822184887795740) (lf 1466531) (lf 1466531)) (node (lf 5167996939) (lf 103363220209672) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 140753059151976) (lf 7449976939) (lf 7449976939)) (lf 3539279))) (node (node (node (lf 40134926082057) (lf 1335324) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819161231) (lf 1144024264971190316) (lf 12819161231) (lf 12819161231)) (node (lf 9002984002601856041108) (lf 1062930883168043028) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 138554908639444)) (node (node (lf 10805698697) (lf 1008911880586788928) (lf 10805698697) (lf 10805698697)) (node (lf 9224227824150620029082) (lf 122604673695752) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056395) (lf 140750643003460) (lf 2056395) (lf 2056395)) (lf 9445881521099734106334)) (node (node (lf 7969822190145161576584) (lf 9371783742546483036184) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 112713432342661) (lf 17181696048) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 140750106214442) (lf 7852597349) (lf 7852597349)) (lf 3195173)) (node (node (lf 1384615) (lf 1144024264971190300) (lf 1384615) (lf 1384615)) (node (lf 100344827939109294114947084) (lf 7674728314962298044424) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13429720636300764741676) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3211631) (lf 1138823) (lf 1138823)) (node (lf 31339370061833) (lf 112160789856286) (lf 31339370061833) (lf 31339370061833)) (node (lf 8781650092566125297862) (lf 8707601870102859120652) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17114718439)) (node (node (lf 1006739467) (lf 954870333990141982) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 123158187999296) (lf 12550824083) (lf 12550824083)) (node (lf 1827015) (lf 828753601639153702) (lf 1827015) (lf 1827015)) (lf 8523833459)) (node (node (lf 1220629) (lf 756688302966538264) (lf 1220629) (lf 1220629)) (node (lf 12953575583) (lf 107762877620292) (lf 12953575583) (lf 12953575583)) (node (lf 16980353229) (lf 828752495148138532) (lf 16980353229) (lf 16980353229)) (lf 3227907)) (node (node (lf 1302559) (lf 1008893184392282140) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 7674476113383164837896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 1062957271447273520) (lf 7449944167) (lf 7449944167)) (lf 3227955))) (node (node (node (lf 4630618117) (lf 3375485) (lf 4630618117) (lf 4630618117)) (node (lf 1044928033423917192) (lf 116559507521576) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 123709085556937) (lf 846777894411108364) (lf 123709085556937) (lf 123709085556937)) (lf 17248886993)) (node (node (lf 42334217805837) (lf 12483584058) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362543145) (lf 139652204838996) (lf 4362543145) (lf 4362543145)) (node (lf 5973286937) (lf 114359947362352) (lf 5973286937) (lf 5973286937)) (lf 1711436586065756252)) (node (node (lf 2080579607) (lf 7822131139562495524888) (lf 2080579607) (lf 2080579607)) (node (lf 1441187619047669808) (lf 1044957720103157796) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9445746397716005191888) (lf 1062952877159186468) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3293453)) (node (node (lf 12953329817) (lf 138546786959388) (lf 12953329817) (lf 12953329817)) (node (lf 128107668906181) (lf 846766899026231304) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258185) (lf 1153035866164822072) (lf 7047258185) (lf 7047258185)) (lf 3195205))) (node (node (node (lf 2617319431) (lf 837753098071392280) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964965) (lf 14227767340) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728659) (lf 1153022669206519822) (lf 1728659) (lf 1728659)) (lf 7852679253)) (node (node (lf 13892706443) (lf 15033983072) (lf 13892706443) (lf 13892706443)) (node (lf 105016045559963) (lf 7822347334334842257472) (lf 105016045559963) (lf 105016045559963)) (node (lf 1007643) (lf 127555966599272) (lf 1007643) (lf 1007643)) (lf 9445872513900345131196)) (node (node (lf 10330573028832560988168) (lf 109961363914776) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 581699) (lf 1044951123436044330) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 828755793683021866) (lf 1925351) (lf 1925351)) (lf 3375389)) (node (node (lf 88255274378863047984037892) (lf 1144016568389681180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893197963) (lf 1062924286098276360) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 1153051259730493502) (lf 15906726059) (lf 15906726059)) (lf 3375445))) (node (node (node (lf 9740205152083657170948) (lf 109964249595932) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 104465014505614) (lf 1135023662652096556) (lf 104465014505614) (lf 104465014505614)) (node (lf 680007) (lf 8707718968091217477652) (lf 680007) (lf 680007)) (lf 17114783987)) (node (node (lf 14026907785) (lf 1144021520621748288) (lf 14026907785) (lf 14026907785)) (node (lf 12886450362) (lf 950352989259120652) (lf 12886450362) (lf 12886450362)) (node (lf 1810525) (lf 1099008062188847212) (lf 1810525) (lf 1810525)) (lf 9408965512754617893054)) (node (node (lf 3959660571) (lf 7822284261949826400280) (lf 3959660571) (lf 3959660571)) (node (lf 117111747289221) (lf 114361826435152) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 9003056036550084984874) (lf 7315693637) (lf 7315693637)) (lf 3326245)) (node (node (lf 1384489) (lf 1008919572671741980) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 9002947931467330224136) (lf 114912724033677) (lf 114912724033677)) (lf 15906726093) (lf 3539297))))) (node (node (node (node (node (lf 90117) (lf 3178857) (lf 90117) (lf 90117)) (node (lf 31339370061863) (lf 1144052852273938460) (lf 31339370061863) (lf 31339370061863)) (node (lf 8707854109071898132676) (lf 87970325856268) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104127590605)) (node (node (lf 110511187370119) (lf 123158389325852) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737416605737) (lf 109963645616186) (lf 35737416605737) (lf 35737416605737)) (node (lf 581655) (lf 90170691289124) (lf 581655) (lf 581655)) (lf 7986913385)) (node (node (lf 114358739894408) (lf 954875282128011340) (lf 114358739894408) (lf 114358739894408)) (node (lf 16913006781) (lf 950352989393338382) (lf 16913006781) (lf 16913006781)) (node (lf 6241820749) (lf 7674593222366639472676) (lf 6241820749) (lf 6241820749)) (lf 17249067201)) (node (node (lf 10671579275) (lf 9371846792941266337816) (lf 10671579275) (lf 10671579275)) (node (lf 8412634141899923931268) (lf 17181696188) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 1044936275599491120) (lf 15906709733) (lf 15906709733)) (lf 3326247))) (node (node (node (lf 1597579) (lf 3309941) (lf 1597579) (lf 1597579)) (node (lf 92919941079177) (lf 139648580960286) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523156041) (lf 6789167508031340363788) (lf 44535523156041) (lf 44535523156041)) (lf 1958095)) (node (node (lf 10403029131) (lf 11274616867) (lf 10403029131) (lf 10403029131)) (node (lf 12416606375) (lf 138551887888456) (lf 12416606375) (lf 12416606375)) (node (lf 2023575) (lf 801734202898137130) (lf 2023575) (lf 2023575)) (lf 16980599019)) (node (node (lf 46731190509573) (lf 900803493189877784) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819325087) (lf 134154579869812) (lf 12819325087) (lf 12819325087)) (node (lf 1843423) (lf 1062939679261065252) (lf 1843423) (lf 1843423)) (lf 3318163)) (node (node (lf 8191075032088930599054) (lf 918826688060915740) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 44535120437257) (lf 738678308946083848) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 140750106279986) (lf 16577798375) (lf 16577798375)) (lf 3391803))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (node (lf 10994736881380184383522) (lf 7527136365566029725736) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1712333) (lf 1062952875548573708) (lf 1712333) (lf 1712333)) (lf 140753327947984)) (node (node (lf 81000834017453136196747268) (lf 13087801408) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416524441) (lf 7822284280641524072506) (lf 12416524441) (lf 12416524441)) (node (lf 15101272265) (lf 140749435043890) (lf 15101272265) (lf 15101272265)) (lf 139105067245805)) (node (node (lf 10268893319) (lf 8264898033328603856920) (lf 10268893319) (lf 10268893319)) (node (lf 106115691389089) (lf 1004403883113906214) (lf 106115691389089) (lf 106115691389089)) (node (lf 843877) (lf 1153035864822644772) (lf 843877) (lf 843877)) (lf 3326223)) (node (node (lf 303139) (lf 13690830876) (lf 303139) (lf 303139)) (node (lf 8560226109437932765320) (lf 747672308155727880) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608430249) (lf 140750240579646) (lf 128108608430249) (lf 128108608430249)) (lf 3424585))) (node (node (node (lf 13355786375) (lf 1135014318682636312) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 954865381221548076) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400632852) (lf 87970862727188) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664576213)) (node (node (lf 1695887) (lf 17046986878) (lf 1695887) (lf 1695887)) (node (lf 138001394393259) (lf 9298167936022699835476) (lf 138001394393259) (lf 138001394393259)) (node (lf 2056413) (lf 936853186835775550) (lf 2056413) (lf 2056413)) (lf 2089087)) (node (node (lf 101715094446217) (lf 139648178307096) (lf 101715094446217) (lf 101715094446217)) (node (lf 1613893) (lf 116010825220144) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 140748897255466) (lf 1925315) (lf 1925315)) (lf 3359007)) (node (node (lf 1026913085091496068) (lf 1008911876090232860) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928551710733) (lf 1153022668803866632) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 1153055658985029712) (lf 15772246187) (lf 15772246187)) (lf 3359063)))) (node (node (node (node (lf 155659) (lf 3342697) (lf 155659) (lf 155659)) (node (lf 57727112241161) (lf 954849988058644510) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854107422429315212) (lf 1062937482385784844) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69826438291535)) (node (node (lf 92919001325701) (lf 878294296917508126) (lf 92919001325701) (lf 92919001325701)) (node (lf 167130062790700) (lf 123157785346106) (lf 167130062790700) (lf 167130062790700)) (node (lf 1827033) (lf 882795697656070180) (lf 1827033) (lf 1827033)) (lf 1693418338862825528)) (node (node (lf 1543675923) (lf 1144026468625399884) (lf 1543675923) (lf 1543675923)) (node (lf 69823350956063) (lf 122606687879206) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241755165) (lf 6567806592340562624548) (lf 6241755165) (lf 6241755165)) (lf 141304224555201)) (node (node (lf 837756402512576650) (lf 9298113859841822457880) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5302198343) (lf 140750642372676) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 127555966140464) (lf 16443613413) (lf 16443613413)) (lf 3309867))) (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 9298113863140357341214) (lf 128104447402121) (lf 128104447402121)) (node (lf 1513254010252525640) (lf 1153014972490792972) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 16040960209)) (node (node (lf 11476787339) (lf 864783498371137576) (lf 11476787339) (lf 11476787339)) (node (lf 855785096216887446) (lf 138552156323916) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 5973385289) (lf 1062942981286101034) (lf 5973385289) (lf 5973385289)) (lf 17114816699)) (node (node (lf 117108257235077) (lf 1008889885857382424) (lf 117108257235077) (lf 117108257235077)) (node (lf 2089151) (lf 1004393987374891044) (lf 2089151) (lf 2089151)) (node (lf 1843297) (lf 846777896021721124) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 8191210140077751713934) (lf 1144006672784883740) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135164195684672269221896) (lf 103364831543304) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911015) (lf 1044938479991849016) (lf 16040911015) (lf 16040911015)) (lf 3375425))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 12550758539) (lf 9371846801737359360040) (lf 12550758539) (lf 12550758539)) (node (lf 1843409) (lf 7674728317161321299980) (lf 1843409) (lf 1843409)) (lf 16846332147)) (node (node (lf 112159649513604) (lf 13826023502) (lf 112159649513604) (lf 112159649513604)) (node (lf 34638576115755) (lf 8265096210403906191418) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007709) (lf 1044936279357980728) (lf 1007709) (lf 1007709)) (lf 141304224719037)) (node (node (lf 1302679) (lf 918817891967926296) (lf 1302679) (lf 1302679)) (node (lf 141300197695649) (lf 950357389318963242) (lf 141300197695649) (lf 141300197695649)) (node (lf 942187) (lf 1044926379994775590) (lf 942187) (lf 942187)) (lf 3293461)) (node (node (lf 1351843) (lf 16912449564) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 765686706665242632) (lf 1663051) (lf 1663051)) (node (lf 15638012073) (lf 1062963873886077008) (lf 15638012073) (lf 15638012073)) (lf 3359055))) (node (node (node (lf 1122313) (lf 107212987154460) (lf 1122313) (lf 1122313)) (node (lf 12819193999) (lf 918844280247222316) (lf 12819193999) (lf 12819193999)) (node (lf 9003002018649834406084) (lf 6789167512429386874900) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 138554908754132)) (node (node (lf 9597722761) (lf 918841539252813888) (lf 9597722761) (lf 9597722761)) (node (lf 102816351084699) (lf 1004392885984198664) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826971) (lf 1098982773421408318) (lf 1826971) (lf 1826971)) (lf 14093884494345342271550)) (node (node (lf 7969714099905612644488) (lf 7822257240352062128152) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 97926681115943859833552900) (lf 122608297689136) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 1153022671085568042) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490079)) (node (node (lf 1324114368224616482) (lf 927851479636181020) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 59928551661581) (lf 140750105935880) (lf 59928551661581) (lf 59928551661581)) (lf 68726792478765) (lf 3490139)))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (node (lf 31338833158153) (lf 102265185058846) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197523471) (lf 6789140486433576091660) (lf 61028197523471) (lf 61028197523471)) (lf 1648386740300070990)) (node (node (lf 110512261243017) (lf 13087522846) (lf 110512261243017) (lf 110512261243017)) (node (lf 1378164162030886946) (lf 112163071557696) (lf 1378164162030886946) (lf 1378164162030886946)) (node (lf 1728711) (lf 140748495519780) (lf 1728711) (lf 1728711)) (lf 2056315)) (node (node (lf 12013707411) (lf 1135030264486920288) (lf 12013707411) (lf 12013707411)) (node (lf 12953575611) (lf 14966587440) (lf 12953575611) (lf 12953575611)) (node (lf 16980386013) (lf 8707628904894762926116) (lf 16980386013) (lf 16980386013)) (lf 3187075)) (node (node (lf 1279072873654468620) (lf 86864371630108) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 15503843527) (lf 720652915320127496) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 1062953972912341040) (lf 16443547813) (lf 16443547813)) (lf 3309873))) (node (node (node (lf 4630585349) (lf 3539321) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160329) (lf 105564391079976) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027448521) (lf 1044912086343614476) (lf 14027448521) (lf 14027448521)) (lf 17248919785)) (node (node (lf 7453250302387237781643) (lf 112161125400620) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107989974287171734) (lf 139651802185806) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 794713) (lf 12617777200) (lf 794713) (lf 794713)) (lf 2072701)) (node (node (lf 116558232961156) (lf 711652306961285144) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356228145) (lf 122608164306980) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348688) (lf 8781478931584518651940) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178765)) (node (node (lf 12953329823) (lf 113254932512796) (lf 12953329823) (lf 12953329823)) (node (lf 128106595147973) (lf 140748226887688) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 1153025970560024632) (lf 1908841) (lf 1908841)) (lf 3522881))) (node (node (node (lf 13221798021) (lf 878288798956634136) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 12885426220) (lf 26941055131661) (lf 26941055131661)) (node (lf 1745107) (lf 1153051256375050252) (lf 1745107) (lf 1745107)) (lf 9224480056519836713138)) (node (node (lf 1216014781350232070) (lf 15033172003) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 11585104749883086422042) (lf 7822320312737077985344) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 679963) (lf 104466222415934) (lf 679963) (lf 679963)) (lf 139104664395965)) (node (node (lf 10330428896601853558792) (lf 1143997876691894296) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1153027620231119008) (lf 1004407181917274154) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990885) (lf 140750106181670) (lf 1990885) (lf 1990885)) (lf 3473689)) (node (node (lf 1351717) (lf 954865381221548060) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 855758700152225800) (lf 13893214411) (lf 13893214411)) (node (lf 7315742763) (lf 140753327587436) (lf 7315742763) (lf 7315742763)) (lf 3211601))) (node (node (node (lf 9740061028098481635332) (lf 1597468) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16040583335) (lf 927853678659469356) (lf 16040583335) (lf 16040583335)) (node (lf 9003002017000365523092) (lf 8707691946493453205524) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023543)) (node (node (lf 14026924169) (lf 1008913531800387648) (lf 14026924169) (lf 14026924169)) (node (lf 9224227824150619963546) (lf 950373879711924232) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1663131) (lf 1098992669026058320) (lf 1663131) (lf 1663131)) (lf 9445881521099733975230)) (node (node (lf 7969822190145161560200) (lf 7379562404179991855128) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 125908377215173) (lf 140751649833016) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 8707718980185845383210) (lf 7047258181) (lf 7047258181)) (lf 3227941)) (node (node (lf 1368199) (lf 954875276826345500) (lf 1368199) (lf 1368199)) (node (lf 112713566560397) (lf 8560226073697495678984) (lf 112713566560397) (lf 112713566560397)) (lf 13429788191944845393964) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 57728186064937) (lf 113260301500446) (lf 57728186064937) (lf 57728186064937)) (node (lf 8191291231262545068174) (lf 1153011673955860492) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16040911055)) (node (node (lf 2885787659) (lf 1008913529518686238) (lf 2885787659) (lf 2885787659)) (node (lf 16308986035) (lf 138551351017536) (lf 16308986035) (lf 16308986035)) (node (lf 2023647) (lf 855775199403425830) (lf 2023647) (lf 2023647)) (lf 8523833451)) (node (node (lf 15944596496403) (lf 83565836730392) (lf 15944596496403) (lf 15944596496403)) (node (lf 17114341567) (lf 114359947386960) (lf 17114341567) (lf 17114341567)) (node (lf 794719) (lf 103365099257892) (lf 794719) (lf 794719)) (lf 3252619)) (node (node (lf 10551960965571011592206) (lf 1134993975837704220) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1646665) (lf 8559919828922833928200) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 1044949469739221040) (lf 7047274535) (lf 7047274535)) (lf 3277107))) (node (node (node (lf 2483200005) (lf 3391869) (lf 2483200005) (lf 2483200005)) (node (lf 1044936279962468488) (lf 123156577386536) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14027432137) (lf 8560117989505461846028) (lf 14027432137) (lf 14027432137)) (lf 140753462198504)) (node (node (lf 9887652997285959254020) (lf 13087752250) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362543129) (lf 138553498501216) (lf 4362543129) (lf 4362543129)) (node (lf 729113) (lf 127554087092272) (lf 729113) (lf 729113)) (lf 1711436586065690716)) (node (node (lf 2080563219) (lf 9297870665461944008728) (lf 2080563219) (lf 2080563219)) (node (lf 175926222979120) (lf 140751649669156) (lf 175926222979120) (lf 175926222979120)) (node (lf 8302034753247350751392) (lf 140750106165284) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3326221)) (node (node (lf 15100813465) (lf 139646432804892) (lf 15100813465) (lf 15100813465)) (node (lf 128106595131529) (lf 7010501413119470108680) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047028777) (lf 8707908139066776682552) (lf 7047028777) (lf 7047028777)) (lf 3227973))) (node (node (node (lf 2617368583) (lf 900827138058944536) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964941) (lf 15033172012) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 936852086116188174) (lf 1744981) (lf 1744981)) (lf 8389566565)) (node (node (lf 1171591) (lf 16912449571) (lf 1171591) (lf 1171591)) (node (lf 103916399648939) (lf 8265096213702441074752) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608356753915930) (lf 129754989854828) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445872513900345000124)) (node (node (lf 10330573028832560971784) (lf 112160387203096) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 614467) (lf 1062965521945559082) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 103365501911082) (lf 1990887) (lf 1990887)) (lf 3391773)) (node (node (lf 10773348921001831055364) (lf 900825483422728220) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634004080183119200394) (lf 140746615554056) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846282987) (lf 1153035866970128452) (lf 16846282987) (lf 16846282987)) (lf 3391829))) (node (node (node (lf 10268778631) (lf 112163272884252) (lf 10268778631) (lf 10268778631)) (node (lf 130854635782310) (lf 1144030862041055276) (lf 130854635782310) (lf 130854635782310)) (node (lf 974931) (lf 1153025968144105492) (lf 974931) (lf 974931)) (lf 2023667)) (node (node (lf 14027071629) (lf 954873085252239432) (lf 14027071629) (lf 14027071629)) (node (lf 138551351550138) (lf 950360685840629772) (lf 138551351550138) (lf 138551351550138)) (node (lf 6510321749) (lf 140753327358060) (lf 6510321749) (lf 6510321749)) (lf 17249067261)) (node (node (lf 2080595987) (lf 8265006119719660945432) (lf 2080595987) (lf 2080595987)) (node (lf 125907840311429) (lf 129757338894444) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693605) (lf 1062947375842476080) (lf 7315693605) (lf 7315693605)) (lf 3162407)) (node (node (lf 26940786663461) (lf 1144027563506122780) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323533) (lf 1153035862943596552) (lf 130306155323533) (lf 130306155323533)) (lf 139104127639757) (lf 3260771))))) (node (node (node (node (node (lf 155653) (lf 3211625) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 92369580261406) (lf 26940786663433) (lf 26940786663433)) (node (lf 8117504253868195217548) (lf 103364831576076) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1135037413930598604)) (node (node (lf 10268778629) (lf 138551552344092) (lf 10268778629) (lf 10268778629)) (node (lf 1369129474381414440) (lf 112162668904506) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 974871) (lf 828752502127525924) (lf 974871) (lf 974871)) (lf 7986913337)) (node (node (lf 114359947870348) (lf 954875284275494988) (lf 114359947870348) (lf 114359947870348)) (node (lf 1564735) (lf 950352989795991572) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 8560036937906308562980) (lf 8389369941) (lf 8389369941)) (lf 141304358772929)) (node (node (lf 12550660251) (lf 9371864807339775852568) (lf 12550660251) (lf 12550660251)) (node (lf 8412670170696942895236) (lf 1062972120357503038) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 1062950674377408560) (lf 16443580645) (lf 16443580645)) (lf 3162411))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 9297996769550045495326) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750412365) (lf 846770197829599244) (lf 53331750412365) (lf 53331750412365)) (lf 17114718415)) (node (node (lf 11476770955) (lf 11275624488) (lf 11476770955) (lf 11476770955)) (node (lf 12819308711) (lf 139651399532616) (lf 12819308711) (lf 12819308711)) (node (lf 9076798002143725928598) (lf 828755800662409258) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16980598971)) (node (node (lf 10182981044251920580612) (lf 918817891967795224) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 17114325179) (lf 134155385176180) (lf 17114325179) (lf 17114325179)) (node (lf 1827023) (lf 140748494602276) (lf 1827023) (lf 1827023)) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 927833887449874460) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 765699906710355976) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 1153051258925187122) (lf 15638257863) (lf 15638257863)) (lf 3506491))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 10994736873683535806474) (lf 7600923341861002149928) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15101206729) (lf 140750105968652) (lf 15101206729) (lf 15101206729)) (lf 7852679219)) (node (node (lf 9887797121271134789636) (lf 13423370312) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 106115288604825) (lf 9371810782835944980538) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101272217) (lf 855785095008075832) (lf 15101272217) (lf 15101272217)) (lf 139105067245757)) (node (node (lf 1253527) (lf 9371702677753190219800) (lf 1253527) (lf 1253527)) (node (lf 106115557171361) (lf 1044957720237375526) (lf 106115557171361) (lf 106115557171361)) (node (lf 876645) (lf 1153051257985663012) (lf 876645) (lf 876645)) (lf 3178773)) (node (node (lf 319523) (lf 13825064988) (lf 319523) (lf 319523)) (node (lf 8560262138234951729288) (lf 7674593206973476683784) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241481) (lf 936856487249707076) (lf 15638241481) (lf 15638241481)) (lf 3457353))) (node (node (node (lf 11208351879) (lf 1143997876691820568) (lf 11208351879) (lf 11208351879)) (node (lf 12819194023) (lf 1008908577555300396) (lf 12819194023) (lf 12819194023)) (node (lf 119311307415701) (lf 828750302298963988) (lf 119311307415701) (lf 119311307415701)) (lf 139104664461525)) (node (node (lf 10671480971) (lf 17046683715) (lf 10671480971) (lf 10671480971)) (node (lf 105015911276715) (lf 9371954912317672259668) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810587) (lf 1044939577892864062) (lf 1810587) (lf 1810587)) (lf 14093884496544902529118)) (node (node (lf 119309428007061) (lf 7084387477402337886232) (lf 119309428007061) (lf 119309428007061)) (node (lf 46734412161093) (lf 122607894986800) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 8707664936990316838954) (lf 1925283) (lf 1925283)) (lf 3408159)) (node (node (lf 125355399856260) (lf 1135012667535654940) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928820162629) (lf 936852085713534984) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 9003074085033454960744) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424599)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061861) (lf 1008893184392396830) (lf 31339370061861) (lf 31339370061861)) (node (lf 8707854109071898083468) (lf 140748226920460) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1648386740300103782)) (node (node (lf 11342651529) (lf 10603487262) (lf 11342651529) (lf 11342651529)) (node (lf 167130062790696) (lf 138550948364346) (lf 167130062790696) (lf 167130062790696)) (node (lf 1777863) (lf 1044925284241702948) (lf 1777863) (lf 1777863)) (lf 1693418338862694456)) (node (node (lf 3422724115) (lf 1008922877850550356) (lf 3422724115) (lf 3422724115)) (node (lf 69823216705567) (lf 116009886548010) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369885) (lf 6789167521225479897124) (lf 8389369885) (lf 8389369885)) (lf 17248821441)) (node (node (lf 1279038238836817932) (lf 9371900836136794882072) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13893181639) (lf 140753059438696) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 129754989428784) (lf 15906676933) (lf 15906676933)) (lf 3178801))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 101716168319113) (lf 9372080983420424912926) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513262256791060552) (lf 828739301008605196) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 17248936169)) (node (node (lf 13624270987) (lf 1144021519011135528) (lf 13624270987) (lf 13624270987)) (node (lf 1107989974287270054) (lf 139651667968076) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 729173) (lf 1098971778305130538) (lf 729173) (lf 729173)) (lf 16846315707)) (node (node (lf 83572884127876) (lf 1134990677302804504) (lf 83572884127876) (lf 83572884127876)) (node (lf 17114325151) (lf 950352990869733412) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 7010591500505180471332) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227913)) (node (node (lf 10805829785) (lf 360476) (lf 10805829785) (lf 10805829785)) (node (lf 99135754527523827993837576) (lf 855771899257929736) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577781927) (lf 1062952878501363768) (lf 16577781927) (lf 16577781927)) (lf 3408193))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (node (lf 15772115115) (lf 9371864816135868874792) (lf 15772115115) (lf 15772115115)) (node (lf 696403) (lf 8560172032700990390284) (lf 696403) (lf 696403)) (lf 16443662515)) (node (node (lf 1171471) (lf 14227767331) (lf 1171471) (lf 1171471)) (node (lf 34638576050203) (lf 9298113878533520130106) (lf 34638576050203) (lf 34638576050203)) (node (lf 761883) (lf 1062950677867495480) (lf 761883) (lf 761883)) (lf 141304224653501)) (node (node (lf 1237127) (lf 954846689523761176) (lf 1237127) (lf 1237127)) (node (lf 869299194305118368) (lf 950360687853895722) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 106994141370981130044981282) (lf 140748628820006) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375385)) (node (node (lf 1368227) (lf 17046683676) (lf 1368227) (lf 1368227)) (node (lf 5302231115) (lf 6789167505832317108232) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 1071971073140834384) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408207))) (node (node (node (lf 22541666164743) (lf 92369915805724) (lf 22541666164743) (lf 22541666164743)) (node (lf 16040583339) (lf 927851479636181036) (lf 16040583339) (lf 16040583339)) (node (lf 8117540287063797563540) (lf 828743699055116308) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 134706416615636)) (node (node (lf 10805698701) (lf 927847087293972544) (lf 10805698701) (lf 10805698701)) (node (lf 7010609527555859234970) (lf 1004393985495842824) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728715) (lf 140750240350270) (lf 1728715) (lf 1728715)) (lf 141304358985975)) (node (node (lf 7969822190145161576596) (lf 8264979098121896673304) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 117111747322053) (lf 127558314950704) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 936852087995236394) (lf 1876069) (lf 1876069)) (lf 3522847)) (node (node (lf 10847144904496058220550) (lf 954873077803057180) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827939109294114947140) (lf 7674701293364533772296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 68726792233005) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 1335429) (lf 1335429)) (node (lf 57728185999397) (lf 105563719991326) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465414) (lf 846766899294666764) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114718443)) (node (node (lf 7379454317793297612932) (lf 900827138461597726) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1378164161560985618) (lf 113262583201856) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 2023635) (lf 765703206855852070) (lf 2023635) (lf 2023635)) (lf 8523849851)) (node (node (lf 12013756563) (lf 1144037463741677664) (lf 12013756563) (lf 12013756563)) (node (lf 106115691405471) (lf 101165807853624) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832804045) (lf 1153014974101405732) (lf 14832804045) (lf 14832804045)) (lf 3195139)) (node (node (lf 10478164980977407000588) (lf 10603446300) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893165191) (lf 6124949611188743929864) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 1098982770468175920) (lf 15369543845) (lf 15369543845)) (lf 3162419))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (node (lf 828755251310133384) (lf 109962437656616) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15101206735) (lf 1062926485121531916) (lf 15101206735) (lf 15101206735)) (lf 15906709713)) (node (node (lf 1155085) (lf 139648916504620) (lf 1155085) (lf 1155085)) (node (lf 1107989973884518550) (lf 123159530176596) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510288921) (lf 104464342564912) (lf 6510288921) (lf 6510288921)) (lf 14020088513050675347548)) (node (node (lf 116558434312324) (lf 86871619387416) (lf 116558434312324) (lf 116558434312324)) (node (lf 175926223028280) (lf 950363985986175012) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457315920) (lf 1153022670682914852) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195149)) (node (node (lf 15100813471) (lf 116553870049308) (lf 15100813471) (lf 15100813471)) (node (lf 128107132035269) (lf 6125057697579801018376) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274569) (lf 8560172056890246201400) (lf 7047274569) (lf 7047274569)) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 878294296514854936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416811) (lf 13422362668) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728707) (lf 87970460073998) (lf 1728707) (lf 1728707)) (lf 2007157)) (node (node (lf 1216014782356905994) (lf 15033720928) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 105016045559987) (lf 8265042170506912530496) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007691) (lf 107764757299268) (lf 1007691) (lf 1007691)) (lf 139104127525053)) (node (node (lf 10330573011789929414664) (lf 102264782405656) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1153027620096901280) (lf 950367284923760682) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1876163) (lf 8560226090190170095654) (lf 1876163) (lf 1876163)) (lf 3490073)) (node (node (lf 10773096719422698307588) (lf 1008908577555300380) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15772262603) (lf 936823494652854280) (lf 15772262603) (lf 15772262603)) (node (lf 7449960491) (lf 140753461805166) (lf 7449960491) (lf 7449960491)) (lf 3293521))) (node (node (node (lf 9740205152082650513412) (lf 105564055535644) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040386703) (lf 1008918473160097836) (lf 16040386703) (lf 16040386703)) (node (lf 974937) (lf 1098981673104474132) (lf 974937) (lf 974937)) (lf 1040503)) (node (node (lf 14027071631) (lf 1135014321366990912) (lf 14027071631) (lf 14027071631)) (node (lf 9224227823600260169882) (lf 1004417075240370184) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056347) (lf 140751448309840) (lf 2056347) (lf 2056347)) (lf 9445881521099197104318)) (node (node (lf 1269787) (lf 7527136356769936703512) (lf 1269787) (lf 1269787)) (node (lf 117111478853765) (lf 140752455139384) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 1153025969620500522) (lf 7047258149) (lf 7047258149)) (lf 3260709)) (node (node (lf 1892519) (lf 1008918473160097820) (lf 1892519) (lf 1892519)) (node (lf 130305886871693) (lf 8707800026287440527368) (lf 130305886871693) (lf 130305886871693)) (lf 13429788191944442740780) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (node (lf 57727649128457) (lf 116558836432926) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092566125297806) (lf 747674507178983436) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1958119)) (node (node (lf 2885804043) (lf 1134996726899245086) (lf 2885804043) (lf 2885804043)) (node (lf 16308920467) (lf 139650862661696) (lf 16308920467) (lf 16308920467)) (node (lf 1826967) (lf 1044926383753330726) (lf 1826967) (lf 1826967)) (lf 8523833403)) (node (node (lf 46731190509587) (lf 10200776728) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953575583) (lf 122609506451536) (lf 12953575583) (lf 12953575583)) (node (lf 778319) (lf 855774093315014692) (lf 778319) (lf 778319)) (lf 3260675)) (node (node (lf 10551960982613777399830) (lf 11274616860) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 40136939708425) (lf 1152998479547695112) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 140751447654448) (lf 7449927719) (lf 7449927719)) (lf 3309875))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279962452104) (lf 138549740404776) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14027432137) (lf 8707691942095406694412) (lf 14027432137) (lf 14027432137)) (lf 130857723298000)) (node (node (lf 9887797112474035109892) (lf 12885426211) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3825541145) (lf 139653010145376) (lf 3825541145) (lf 3825541145)) (node (lf 15101272277) (lf 129753110380592) (lf 15101272277) (lf 15101272277)) (lf 1711436585663037532)) (node (node (lf 2080563207) (lf 9371657641756916432920) (lf 2080563207) (lf 2080563207)) (node (lf 106115691421881) (lf 140752454975524) (lf 106115691421881) (lf 106115691421881)) (node (lf 9445746397716005191840) (lf 8707718976887310499876) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3162383)) (node (node (lf 123708011454617) (lf 12482723868) (lf 123708011454617) (lf 123708011454617)) (node (lf 128107132035209) (lf 7674584199774221926408) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282128667113555558440) (lf 1153051259327840312) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3260741))) (node (node (node (lf 4764852231) (lf 918841536568459288) (lf 4764852231) (lf 4764852231)) (node (lf 26941055082509) (lf 16912449580) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327135043605) (lf 140750105985038) (lf 64327135043605) (lf 64327135043605)) (lf 8389566549)) (node (node (lf 13892706439) (lf 16912449603) (lf 13892706439) (lf 13892706439)) (node (lf 103916399648923) (lf 9372081002112122585152) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827037) (lf 134153036365940) (lf 1827037) (lf 1827037)) (lf 9445872513899808129212)) (node (node (lf 101715094462613) (lf 116558433779736) (lf 101715094462613) (lf 101715094462613)) (node (lf 1614019) (lf 1071972721200316458) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 855777391849898026) (lf 1892547) (lf 1892547)) (lf 3440925)) (node (node (lf 10773348923200854310916) (lf 918839882200645660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1679437) (lf 7674647250169005228040) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 1153055658179723332) (lf 16040943819) (lf 16040943819)) (lf 3424597))) (node (node (node (lf 11342520455) (lf 116559171977244) (lf 11342520455) (lf 11342520455)) (node (lf 130853293572238) (lf 1144037459110920236) (lf 130853293572238) (lf 130853293572238)) (node (lf 679959) (lf 1153035863748902932) (lf 679959) (lf 679959)) (lf 17114783975)) (node (node (lf 14027071625) (lf 1008916280780783688) (lf 14027071625) (lf 14027071625)) (node (lf 138551351550138) (lf 1004403881369075724) (lf 138551351550138) (lf 138551351550138)) (node (lf 6510321741) (lf 140753864228980) (lf 6510321741) (lf 6510321741)) (lf 141304359002337)) (node (node (lf 2080595979) (lf 9371810764144247308312) (lf 2080595979) (lf 2080595979)) (node (lf 125908377182341) (lf 17181409363) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852564549) (lf 140749434142768) (lf 7852564549) (lf 7852564549)) (lf 3211559)) (node (node (lf 31338833174565) (lf 1135023662652096540) (lf 31338833174565) (lf 31338833174565)) (node (lf 121509793800333) (lf 846758103201513484) (lf 121509793800333) (lf 121509793800333)) (lf 16980484325) (lf 3309923))))) (node (node (node (node (node (lf 90119) (lf 3228009) (lf 90119) (lf 90119)) (node (lf 57727649128487) (lf 10603560990) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707800064226900869260) (lf 855771899526365196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1957999)) (node (node (lf 11342520453) (lf 139648916504604) (lf 11342520453) (lf 11342520453)) (node (lf 1369129474381414440) (lf 113262180548666) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 103367511432038938879508502) (lf 103365100175396) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 7852597305)) (node (node (lf 114359947870344) (lf 1008918479804039244) (lf 114359947870344) (lf 114359947870344)) (node (lf 35738356244511) (lf 116009483894820) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820701) (lf 1153012775078117412) (lf 6241820701) (lf 6241820701)) (lf 17249050849)) (node (node (lf 12550627475) (lf 9371873814539030609944) (lf 12550627475) (lf 12550627475)) (node (lf 8412670172895966150788) (lf 936856480203276356) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 140749836845104) (lf 15638241477) (lf 15638241477)) (lf 3195179))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 101716168335497) (lf 9298023791147809767454) (lf 101716168335497) (lf 101716168335497)) (node (lf 53331750412361) (lf 7010528436916257636364) (lf 53331750412361) (lf 53331750412361)) (lf 16040960233)) (node (node (lf 13624254603) (lf 11274838056) (lf 13624254603) (lf 13624254603)) (node (lf 12416508055) (lf 116561923440716) (lf 12416508055) (lf 12416508055)) (node (lf 1777753) (lf 882798996190953514) (lf 1777753) (lf 1777753)) (lf 17114816755)) (node (node (lf 10182981046450943836164) (lf 927825091356753944) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819325087) (lf 17181179987) (lf 12819325087) (lf 12819325087)) (node (lf 2089183) (lf 8707664933691781955620) (lf 2089183) (lf 2089183)) (lf 3547567)) (node (node (lf 8191210140627843104910) (lf 954855485616750620) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874249) (lf 87970057420808) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 882808893406216248) (lf 15638257831) (lf 15638257831)) (lf 3244351))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532266470469812234) (lf 9371810772940340330536) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15101206729) (lf 8707718963693170966540) (lf 15101206729) (lf 15101206729)) (lf 7986896947)) (node (node (lf 13758472331) (lf 13690830883) (lf 13758472331) (lf 13758472331)) (node (lf 105565532782744) (lf 8265042167208377647162) (lf 105565532782744) (lf 105565532782744)) (node (lf 14564270233) (lf 882806692772347960) (lf 14564270233) (lf 14564270233)) (lf 139105067180221)) (node (node (lf 10671546515) (lf 10200907800) (lf 10671546515) (lf 10671546515)) (node (lf 141300197728441) (lf 140752454991910) (lf 141300197728441) (lf 141300197728441)) (node (lf 876647) (lf 828753594659766310) (lf 876647) (lf 876647)) (lf 3227925)) (node (node (lf 352291) (lf 14227767324) (lf 352291) (lf 352291)) (node (lf 8560262142083443769480) (lf 8560036922513145774088) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241449) (lf 140750643232836) (lf 15638241449) (lf 15638241449)) (lf 3391821))) (node (node (node (lf 13355835527) (lf 1143997876692082712) (lf 13355835527) (lf 13355835527)) (node (lf 11476983951) (lf 1135009369000722476) (lf 11476983951) (lf 11476983951)) (node (lf 121510330671253) (lf 1098966279941685268) (lf 121510330671253) (lf 121510330671253)) (lf 1135041812513980628)) (node (node (lf 10671480967) (lf 17047249022) (lf 10671480967) (lf 10671480967)) (node (lf 105015911211163) (lf 9372081013107238862932) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827019) (lf 1062953976402378814) (lf 1827019) (lf 1827019)) (lf 14093884496544902398014)) (node (node (lf 101715631349897) (lf 7379535382582227583000) (lf 101715631349897) (lf 101715631349897)) (node (lf 97926681079912863791333380) (lf 14966816816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 846777896424374314) (lf 1990851) (lf 1990851)) (lf 3440927)) (node (node (lf 1368103) (lf 1144019866924613660) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 1044938476770623496) (lf 44535388872717) (lf 44535388872717)) (lf 1941613) (lf 3359067)))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 1106053) (lf 1106053)) (node (lf 26940786647049) (lf 1134993975837818910) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028331806735) (lf 6272631652368769122316) (lf 61028331806735) (lf 61028331806735)) (lf 1648378493627318350)) (node (node (lf 13490135177) (lf 10940039198) (lf 13490135177) (lf 13490135177)) (node (lf 1466419) (lf 139650460008506) (lf 1466419) (lf 1466419)) (node (lf 2023641) (lf 1062939682751217700) (lf 2023641) (lf 2023641)) (lf 1693418338057388088)) (node (node (lf 10134659219) (lf 1135023667417153620) (lf 10134659219) (lf 10134659219)) (node (lf 1432213955031851066) (lf 122606956314666) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 15101305045) (lf 846770199440212004) (lf 15101305045) (lf 15101305045)) (lf 1157564759124213952)) (node (node (lf 10478164980977407000588) (lf 9371954879332323426328) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15503794375) (lf 140753327874156) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 17181409328) (lf 15906676901) (lf 15906676901)) (lf 3211569))) (node (node (node (lf 1409359877) (lf 3473785) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160357) (lf 11274649640) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027448525) (lf 103363488645132) (lf 14027448525) (lf 14027448525)) (lf 16040927441)) (node (node (lf 11476885643) (lf 1335340) (lf 11476885643) (lf 11476885643)) (node (lf 1107989974287270038) (lf 116562057658446) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 5973385241) (lf 140748898172970) (lf 5973385241) (lf 5973385241)) (lf 16846250171)) (node (node (lf 954846693886673028) (lf 1143997876691763224) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17114325151) (lf 122606552743972) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 8560118002699601379364) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293449)) (node (node (lf 106113677910169) (lf 109955994976284) (lf 106113677910169) (lf 106113677910169)) (node (lf 99135754527527676485877768) (lf 936836692550746120) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 140750106329144) (lf 15503777959) (lf 15503777959)) (lf 3440961))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (node (lf 1053944578863022218) (lf 9371954888128416448552) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 680003) (lf 1153035863212032012) (lf 680003) (lf 680003)) (lf 16577880243)) (node (node (lf 43432789794827) (lf 14227767363) (lf 43432789794827) (lf 43432789794827)) (node (lf 11585104751532957909018) (lf 9371954898024021098554) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 680011) (lf 1071957877122252856) (lf 680011) (lf 680011)) (lf 139104664527069)) (node (node (lf 1253401) (lf 1008889885857513496) (lf 1253401) (lf 1253401)) (node (lf 1153027620231151800) (lf 116011094589482) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 846777896155938854) (lf 1892581) (lf 1892581)) (lf 3408153)) (node (node (lf 1400995) (lf 864793387331960860) (lf 1400995) (lf 1400995)) (node (lf 7181279307) (lf 7674611221371986198536) (lf 7181279307) (lf 7181279307)) (node (lf 1925227) (lf 140751448539216) (lf 1925227) (lf 1925227)) (lf 3457359))) (node (node (node (lf 40133852209159) (lf 13086588956) (lf 40133852209159) (lf 40133852209159)) (node (lf 16040419471) (lf 1008916274136809516) (lf 16040419471) (lf 16040419471)) (node (lf 9003002018649834406036) (lf 855765297221992468) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1135041812513980628)) (node (node (lf 14026924173) (lf 954870336271843392) (lf 14026924173) (lf 14026924173)) (node (lf 9224227824150620029098) (lf 950352988990685192) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728667) (lf 1098986071956291652) (lf 1728667) (lf 1728667)) (lf 141304358985967)) (node (node (lf 7969822186296669536392) (lf 9297996766251510611992) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 125907840344261) (lf 17181597744) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 1062952877561839658) (lf 7315726437) (lf 7315726437)) (lf 3178789)) (node (node (lf 10847144904496058220550) (lf 1008916274136809500) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344237589254090412032012) (lf 8707718961494147710984) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13429788191944845590572) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 109961766567966) (lf 57727112224777) (lf 57727112224777)) (node (lf 100948774286038799349235726) (lf 7010501415318493364236) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1958123)) (node (node (lf 1138699) (lf 918841536971112478) (lf 1138699) (lf 1138699)) (node (lf 11289920815357025861650) (lf 116561118134336) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728663) (lf 91270202916902) (lf 1728663) (lf 1728663)) (lf 8389615675)) (node (node (lf 7748434236364146507923) (lf 1144052856904466556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581247) (lf 12617777235) (lf 1581247) (lf 1581247)) (node (lf 16980353237) (lf 801730896981262372) (lf 16980353237) (lf 16980353237)) (lf 3219847)) (node (node (lf 1279072873654419468) (lf 864777994168942620) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 15503777927) (lf 630578717843881992) (lf 15503777927) (lf 15503777927)) (node (lf 1892455) (lf 140750239547440) (lf 1892455) (lf 1892455)) (lf 3195187))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279962468516) (lf 112161460944936) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1712335) (lf 140746883989516) (lf 1712335) (lf 1712335)) (lf 17248919761)) (node (node (lf 42333143932939) (lf 139651063988268) (lf 42333143932939) (lf 42333143932939)) (node (lf 1515577) (lf 138552693194836) (lf 1515577) (lf 1515577)) (node (lf 729161) (lf 107762877497392) (lf 729161) (lf 729161)) (lf 1711436586065756268)) (node (node (lf 1237015) (lf 7379409281792660979736) (lf 1237015) (lf 1237015)) (node (lf 175926223028272) (lf 1004407181514620964) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345375905) (lf 1044938478649671716) (lf 141302345375905) (lf 141302345375905)) (lf 3244301)) (node (node (lf 123708011454623) (lf 123151745122332) (lf 123708011454623) (lf 123708011454623)) (node (lf 114912455598217) (lf 738665108900970504) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274537) (lf 1153029269094957112) (lf 7047274537) (lf 7047274537)) (lf 3178821))) (node (node (node (lf 1006706695) (lf 837753097467224088) (lf 1006706695) (lf 1006706695)) (node (lf 24741897609229) (lf 13690830892) (lf 24741897609229) (lf 24741897609229)) (node (lf 1990867) (lf 855771899660582926) (lf 1990867) (lf 1990867)) (lf 8389566579)) (node (node (lf 1171595) (lf 15033172035) (lf 1171595) (lf 1171595)) (node (lf 105016045559979) (lf 9371846814931498893376) (lf 105016045559979) (lf 105016045559979)) (node (lf 614427) (lf 114361827065936) (lf 614427) (lf 614427)) (lf 9445872513900345131228)) (node (node (lf 10330573028832560988180) (lf 105563317338136) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 565315) (lf 950373881993625642) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 801734195516145706) (lf 1876131) (lf 1876131)) (lf 3522841)) (node (node (lf 10773348923201055662114) (lf 1135009369000722460) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 13758980235) (lf 1044909887320358920) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 140753864458356) (lf 16040960235) (lf 16040960235)) (lf 3342673))) (node (node (node (lf 9740205152083657170950) (lf 107215269134364) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16040583311) (lf 1008919572671741996) (lf 16040583311) (lf 16040583311)) (node (lf 729111) (lf 140750106034196) (lf 729111) (lf 729111)) (lf 974951)) (node (node (lf 10805682313) (lf 1144019869408149568) (lf 10805682313) (lf 10805682313)) (node (lf 139101174472891) (lf 140752454746120) (lf 139101174472891) (lf 139101174472891)) (node (lf 9224371956932425629850) (lf 140753058922600) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445881518900173848766)) (node (node (lf 2080612379) (lf 7600923333064909127704) (lf 2080612379) (lf 2080612379)) (node (lf 125908377247941) (lf 107764756668484) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 8707746001783609655338) (lf 7852630117) (lf 7852630117)) (lf 3309861)) (node (node (lf 15503515783) (lf 1144026463994478620) (lf 15503515783) (lf 15503515783)) (node (lf 130306155323589) (lf 8781587002582412951560) (lf 130306155323589) (lf 130306155323589)) (lf 16980484331) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 57728185999369) (lf 123155906297886) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125265038) (lf 8560036924712169029644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114718415)) (node (node (lf 5033517067) (lf 1135014319085289502) (lf 5033517067) (lf 5033517067)) (node (lf 1089973376418857106) (lf 116561655005256) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2023623) (lf 140748629737510) (lf 2023623) (lf 2023623)) (lf 17114833147)) (node (node (lf 15944596496389) (lf 837753097467166744) (lf 15944596496389) (lf 15944596496389)) (node (lf 17114341567) (lf 127554087092307) (lf 17114341567) (lf 17114341567)) (node (lf 1040479) (lf 936838887815643172) (lf 1040479) (lf 1040479)) (lf 3285391)) (node (node (lf 10551960982613777399822) (lf 864783491727163420) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729259986953) (lf 7674485120582419595272) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214782563847118569510) (lf 1099005860212703280) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3326259))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 139649252048936) (lf 1400875) (lf 1400875)) (node (lf 15101206733) (lf 1153022669072302092) (lf 15101206733) (lf 15101206733)) (lf 140753462198480)) (node (node (lf 9887797121270128132100) (lf 12886237248) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953526441) (lf 139654889193596) (lf 12953526441) (lf 12953526441)) (node (lf 14564368585) (lf 134151156957232) (lf 14564368585) (lf 14564368585)) (lf 141304224768245)) (node (node (lf 10268893331) (lf 92369177608216) (lf 10268893331) (lf 10268893331)) (node (lf 106115691421857) (lf 950352991003951142) (lf 106115691421857) (lf 106115691421857)) (node (lf 9445746397716005126304) (lf 1153025969217847332) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244303)) (node (node (lf 15101075617) (lf 12885426204) (lf 15101075617) (lf 15101075617)) (node (lf 8560262142083443769540) (lf 8560027915313891016712) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257865) (lf 936853188714823742) (lf 15638257865) (lf 15638257865)) (lf 3293509))) (node (node (node (lf 9597689991) (lf 954870333587488792) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416805) (lf 17046683692) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974726248130400632900) (lf 738678309751390228) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852564565)) (node (node (lf 1302671) (lf 16913031292) (lf 1302671) (lf 1302671)) (node (lf 138001394393267) (lf 8265096218100487585864) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810643) (lf 17181409440) (lf 1810643) (lf 1810643)) (lf 9335178535360133824700)) (node (node (lf 88520954912905) (lf 123155503644696) (lf 88520954912905) (lf 88520954912905)) (node (lf 1630403) (lf 1098994318964588586) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 882798990016774186) (lf 1892515) (lf 1892515)) (lf 3490077)) (node (node (lf 92370051022980) (lf 927847081589604380) (lf 92370051022980) (lf 92370051022980)) (node (lf 59928820162635) (lf 846777894142672904) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943787) (lf 9003056057440805912656) (lf 16040943787) (lf 16040943787)) (lf 3490133))) (node (node (node (lf 13490004103) (lf 116561319460892) (lf 13490004103) (lf 13490004103)) (node (lf 130854635782286) (lf 1144052852273938476) (lf 130854635782286) (lf 130854635782286)) (node (lf 778263) (lf 1153049057888632852) (lf 778263) (lf 778263)) (lf 2089207)) (node (node (lf 87970460827784) (lf 1135017070347386952) (lf 87970460827784) (lf 87970460827784)) (node (lf 138551351550138) (lf 122608164110348) (lf 138551351550138) (lf 138551351550138)) (node (lf 8389402717) (lf 747687701318516772) (lf 8389402717) (lf 8389402717)) (lf 141304359002305)) (node (node (lf 3959676955) (lf 8265042148516679974936) (lf 3959676955) (lf 3959676955)) (node (lf 8412670172896167502018) (lf 17181597884) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 103366441500720) (lf 7852564517) (lf 7852564517)) (lf 3227943)) (node (node (lf 22542605918217) (lf 1144030862041055260) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 738678309214519308) (lf 130305886822541) (lf 130305886822541)) (lf 15906676941) (lf 3342691))))))
set_option maxRecDepth 524288 in
private def p26910 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x393e08981d103ca2ef40e1829f05920b6c0f48bcf0efa396c1204e4783ca2ef42bf8bf90c9a391a724c1d103ca2ef412e825104be2e645e78bf5014a393a723c1e5177a15b42bd8bf50da219a271ac1e5177a00ac01f803b17e22e84234811302651c5e5e2871717a938c65fb859d0baa3a3a403c09901751c5e3c2877b03ca2ef40e1871703d2151c2ce800700b62fdc5cf8e31048a201a718c1e5177a0944403c26f179d1e5e0f28bbd04a2093c5e7471783ca2ef40e182a3178a07ec0f5429385462f120f2ce7f052608845f08bd503ca2fb41998be51c8e392452941e5852639fc11281cb04e209cc081804b1c620792389c825100d152e0c4818700510bee18982ec85272f9472382fb0526152c529429385f60a4c1988bcf038e39fc72f82c905f1152e1a38bfa85f70a4c5e28bcf038e39fc0fc823b0b1238d417d8bdd03d61df438b87870f2e0a4c5e781c71c8e072c6f48ba1021a0a542a58245013639ba17dce7f03f22f845e282fb17da2f541998293179e071c71a81eb0ef61c4c72388b285f739fc11d85891c8e0bec7354e8f838e1dec3c281ed1d1b001c1224e6b862e294a17dc293179e391c0e5833117ca2fec16a81e505f6012c02986cd17322fc45fa857910291cd641b87349c6b2f142ce8bf70a8e39fc5f08293179e071c72381f917aa39ac0258b990206026c13b824517da1e141998e349cd739fc11d8e598b123a1a724cbaf06922fea388c71100190a4e0e58e590b120794025810304d62fb473f8e59044a2f141498be11c8e07e45ea83331c9139661498e7f1caf07c411d4e49850e398c7454e35906a22ce3c68284852738d42ef8293059239fc1178bf31c8e072c1278011014a22ca38ac715001938d673f822f05260b240e5863d0b1e17640f28011049d0a4e1498bdd1c8e38d452842939c9239fc1108bc5038a072c1498e590c8a2e845fc804f0b260792724ce7f03f208845e2822f17e6166c3cb87170efa3932723ce7f03f22f540e58e570aa216242c7859317e62fd45fc826104aa2e645e780a5049e0b247358bdd039219147238be104422f142cd8e489c8f391c72bce5717c93a2e0e281eb03d2167402d8bf704de2e7a72bc1cb1cae00ac0f24e5797aa072c72b8bf504c239be7378b989caf395c5cc8e8980963a1e0e581e49d0b1b543638dea9cdb18cc5fd4e619cc60a321c3c35d07fe0e1a72bcde917422f540e58253179e17647428bf90da207947368e61049e2f741648de9174204340e48e7f03f22f541818331051a395c3c64de9839637a2742cbd504a62f3c0e585d91d0a07923a3c747104a1cda742cbd504a62f3c0e5801100a639841278bf117ba0b241ab857d08ba0724322810d052e1e5438987450f6e049c05c836a9cff072c0f08e7f17aa163c5fa826103be2e62741c745104720d43ca475782b21c9e39387568cc31984093872310451b863cc88250f111b6636c84e30dc120861ae83868f7b0d5c1b586610f7a206c4104e819cf2203a38dc09b048a1e2438d8799052939fe71e8bf11cea163c5fa81df1732101c73ec3eb14ad077e0e5804b03bd20562e981c7102939ee39a8e79906e1e3a73bc5931ceb072c0f0481581360fac40a4e33839638ca40ac5f1101a1c4c3c282448e4b1c9440a4e73906a1dea738c09b07d638bc123477f8e361dfa459c1cb03ca16545f8858f17ea2e6420383eb1166040a3ffc54d0e4a1ffa737c04b03c939b65ea81cb002202940f28b990b1e09845fa4e6b84aa39a671a8bce9ccf174c1214e65850e398e3bd88350f1907de2b5802903ee15ac0148681029a0aca730c04b173200445ea81cb04c22f945fa8e4f85b6393a72fc1f917aa072c110822f178a2fcc2cd81eb0efa1c5c3c38e5d1732012c0f2858f17ea174c12a82429cbb026c12982409cb720dc3c34e59821a0a4238fc71f0f35395e38987950521395672587329ca70d740298595070539461ae80530b2a0e12727c5d9049d39360e281ea8e970494391c7230e95392e41a87849c9307ac149877d106e1e5a723c5890b262fcc3438bf8881b12441594407881a13842034e4587ae102239cc7ed0e71390e39b87bb904a1eea720c64d053d38fe0e581de9c7b072c029859503c538ee4088e39904a1dca71bc5e30162093a71ac2db17c938ce2c9864d053e004c0f248b38b6622cc0f2858f04de18f2718c58f0c7938be2f88785106a2032716c50f097a14ea715c1c700b607b2714c8470ec5389e2c686d69c33016470c4e258c3615aa711c6750d1e0ce4415882d0f5d3886417881f0f89387e29184c3088e14ea5dfc20703f62efa6ffc5251bfd38761dc83b309491abe35786ad0ad5180e30181ab1c37060c0144e198b3607ba1e4c3c9091a0f0a70bc35d08d216441c34e15898e05ba709c4c702e138463f88e0f907a1f6a706c50708c2382e0c78e098fba20b43ae4e078a02063c2978e058eb6380e41e87f09c030f341f7447f890a11fc3734dff871a107a6fec6a50dbd37ee3b188470e9937e6290817f0d3a067c6fbc6e70ed61fdc4274df58d0215aa6f9c179059d05ce2f184f682d305cc24881689be30b84057824e85df1ee441b87d285db0bbc27a82ec8c07051c0c081aa8bf717ec301856a9bdf06140d24ded8a3612a427d85308a5b12d42964deb8146029c27b4de9809e07926f3c1c303b1) (q (ReplayFast.packedGroup 6 0x1ec442387f70ec61fd40ce84cd0a612ef65de819c97432e844224ecb8a520c9c6f74785864e1e12354c6a90d4e15aa764c049025a3b1e00f80ca9d8b114c28a846e9d87114c2374ec186da11aa75fc0b503253af6229846a9d771fdc3fa4eb982f2064275bc1571d6b0644759cbd50e9d2bd60bb813915ea0672758cdfb02ad3abe09c8e489d5b1d8c42387ab066d3aae23b85309d5318843784ea78d261ae2752c12117e711345f946198d2e1ae230ac6150c3215aa74fc51f1d3d2fde28f8bf69d4714a418c8ea18296069274fc5310fde211c5fbc763108a2fda5fcc50d17f1380e257844d1c053a7619a8e9b8fea1fdc3d84e179c2e1f6a74cc7ef1d2b211c4224e938a32180436e4e8d864614a47464e91849a15aa746c14b1bdd2fe61858bf89d1707d415a4e7f896a14c273cc6e7108a211c736c7ab066939a61c683c69ccf20f441d4e498a420c1c0bf819c9c6b1f7c3fb88410d711f7641687dc9c5b147c34a8b990dce387641d8e17907a2122701c46302ae2fee3ed883d0e9d2fe628f8695173220ec41e876510922fde0ce84850dcd2fd619286f297e7118c5f8c7dd105a1d740c84bed8b421bc25f2c6b90a622f86701883a8ed71fdc3b54bdd860a06725eac83d0eb52f3e3468bc58fea1fdc4184bbd866a2ebe3b18ba1908e1eaa5ccc6950d712bd60c88af38ec61e5642387588f0b05046f7477b8a4638b23bac1830349076601f81d88ee714541b6846c8b5f0aec25d81588b5b01d43bd88350e510a5e2d785ad094907ae35581e58cfe1bca033c6fb0ded00260338bdd03ca2ef40e18af315ea2f540f5800904a2097c12e8bcf17ea2e645f281cf0bb23a5c0528df105c6193c2e78ba1007604343b9877503b61dbc41a8795052e19147488bf88eeb2bd45798bd503ca2ef4004825f17ea09445e78be5039e17646f8825d17323a5c171864f0ada15fc70b86048ee72f540f28bbd0012097c5fa82111cda2fca2e7c049019507b641887f70ea900260f68bc517aa07945de81fb00ce2f740f581c30f0a1dbc41a877b0f2a07a4004829083db1dcc5ea81ed17f6173c4128791051107b60f68bed17aa2ebc1998be1066207ac0338bdd03ca2ef40fc821117e6119c5d0803b021a1dd23cdc8230edd1dd62d3806717ba07945de81c315e62bd415382a905222e7c3cd8bf1103616043ba81dc8f0f1e1c41b878f05151dce5fd8773104a173a3b9cbd50f220a2a2e7c1eb17aa07945de87730f321e141088bf300ce2f740f28bbd0c662fd42bd800483d707b45f6806717ba0b2c5e781eb04ce173c0814b9f8b0e38742e647978ee220dc3c782888b9f07b45f6806717ba0b2c5e781eb04ce073c5f282c917aa07945de8e971c622fd42e7857b04be1e5c3b88773106e20943c788110bde1acc5cf828706620bfa5cfcbd503ca2ef41068be1173e0bfa3cbcbd503ca2ef40f68bed00ce2f741658bcf05922f940f582670f2e08345f082f9173f0d14083479797aa07945de81ed17da019c5ee82cb179e073c1648e4883d707b45f6806717ba0b2c5e781cf05922f540f28bbd03862f140fd8797173e09bc5fb859d03d61dec41a876f1c6a2e64724ce9717ea097c3c24e3583ca2ef40fd825d0f091e5e5ea81e5177a2f140fd806717ba07b45f682cb179e0b240e180cd00b60a040f485df0ef620d43b787970f0938c60e78e928f2f073c0f28bbd04ba1e5c0528b98800b070c148800503b91efe0e182cb04b2399a0f6c1ed03ca2ef45ea820d03f62f841528bc483db07945de81c303da2f14132827304e22f545e78bf7173e09442a28789104a1dcc3c241ed9c6a1efc5e781e5177a1e140f6876f173e20d413b8e309c6b1efc5e781e5177a09445ea4e178da22fe23dfc1e5177a073c1368bd517ee1674726877b106a1dbc3c2825d04be2e645f28bf505ae3a5a3c2c1e5177a070c0ea81d7005600fc01d80370af615fc5f88ba117322fd45fc83ff1c2d019e3df8bc51c9238d43b788350f0a1dec0338be103ca2ef45ea820d03863a2c0f581e9179e151c74647bf9cd22fb47248e350ede20d43c281e5177a070c132827304e21efc5e74e4997aa39245f24e6980ce2f845ea83331cd207945de820d03a2070c74a8bcf1cfe2e6474b8bf50af6097c1438e7903ad39fe0338be103ca2ef45ea820d1cfd3a5e2ec8e93814a093a73fc25d1d2539e673c87709cd339a473f8bed1d2b2f540f28bbd04a2019c5f08333041a3a4e0ae8e349d231b442c586049c6b019c5f081e5177a2f541068e349d1f02bc27b4e7f85aa2f9271ac1e5177a070c0eb81d50afe38d45fc4e6f822604b2735c1d11cd5397e2c886688f7f2fdc5cf85458baa397a0f6c05b038615140f685430a8e075c3df8e5e8a8b070c3bd877d106a20dc3b7878703ae151472f4e6b8226390272fc09d0489393e287846e9c8f1acc18143f389ee37ac1f980ca8f7f392c3b747178fda1efa328ce730edd193e1fa840109ed119e0b082c68543168c2b54293872200a2033c1e5177a2f5403381fb052505961ab845d06d1019e151806682bb1dc473c828680cf2f145ea81d103ca2ef40e18af315ea1c5c41a876f17ca392472381d900560004001803f007600dc5f88ba117320d74089812d026605940ae816108ce393c2a986510c9e37ac25280290722019c1c183f309ee0b740c582a10351) (ReplayFast.packedGroup 6 0x37c0d5817509de064408c812108de298a7a8c329029614a42728f509f630ae47898a5e9ebf28bc529871b1e4a3ec47998f9b1f663e6c7da8f5f1f3d3ed653489491bfe28227d8c1e50e36294c7928a2f1f363ec47d9c7071f473e8c5374fb1945e3c94529871b1f363ec47d78f9f9f3e29ba7d8ca2f1f3629947d7c5131dcd3e6e15c88450a3612cc77586470fea1fcc4a98a710fee20b403885bb10621d447c2cf8502b121167cd8a608e37294c792871b1e6621127d6c5f70ad53eae0a081ad1f43023c0b54845945e211438382b91f423ea451782b90a3612cc77587f50fee1ec45088a50908b21142898ef4908b0ae47d08fa90572146c2598eeb0fde1fd442387f7108a1ec44188a11057211247d54a118c8e0cd41838a109f5729a4504830b0cea1bac34786070b6619027d4ca651f4f3c4c53e4fa1835a023c22480df020d3d6e34f8f5a8e373ccc38d4a75884629d238dca2f1e4a294c38d8fa114e229847d2c2b91e27147c7894fa194a63c945178fa10e0e3e8e7cf8a649f4328bc7928a531f423d7c7cf4f138d3a3c4a7d0ca651ebf148c2898f5e9e1b148c2898f0c9f3f29f42dd84b7057219d434e83091f3b1a3c4138f91908e147c42286e68e373ccc38d8a7114c212cc323471b8a3612c47cd8647116e22d415c8eeb0fea1fdc3d88335060e28447c88e1a8c8f05e4280851b0d3a0c2429887ef0fe2211c41e87a1108a1d6c16782d10dce1ba475c81930392043432385d50e351e6641287989f3712c428d8a6905723bac2dd86751f332f143474f978a021a747cac179061a3a7e74f8f9388ee11d46fb4f91888606b40a0852901be068c0c081831e0605ac2e780fe9c3706b40a0852901be041c0d1807b010a060470d4ee78a4606d477341e58d3e1bec0f24f8f8d3e3aa6293867f1d513e36259869d061a3a7a7c5c5291f150796294832d03c93e2e19781a49f1303240144f87889a1182792cf251e5e297a792ca2f14a60ae47924f818a463d7e22585389e4b3c943838f811ebe294c163830b064236ca7c0cf250e0e3e02788c5211e211d8e29083390f561ebc423882d0ec620ac0ce8f85890a1a3a7c1cbd50f593e0679284c50a26148c0dd853c9eff0ae419c4f7187160eba5f9c50717e53c967b88a5a9bff0c2c33a82b90a4204e425d8dff1e493df63ce8721801a1fb43904f7b8a0205dc76bc5211dad3de609c81569df3114c28b8ef89ee33dc47af8a530df63de452f4bdd8a422f727bcc5211dd61fd43fb87b1145e0ae47bbc30b06693dd60478f738892041a7b8cf5f14a628bc78b8f7097bb19cc2428bdd055d3dc62908eeb0fea1fdc41887ef108e211415c84b314be19d418586eb0d1e181c2d985bb14aa11243204f6f811e11245d983c9042e38f46494f178a4e3c5a7b6c7f1107a1d6c0c94f5b860a3d6a750cea102d5384e0a28e129ed705142524f69828a05aa7b3c4c7011e042408380a1019601340248f65878212840b547df8fee1f7a7b1c5231dcd1f2e42387ca82b706d4746415382b611dc0a94f618e0e3bd23c2c52303621e127afc323140d3d6e2938f5a9ebb136426581909d83114c760477388a61dca7adc6fb03c93d6628c86010dad3d5e28c86d69df7146c77d4f5586e611aa191c323029606147a9c5291ea3037c0d54eed895e3bb26ffc8470f56209c3a683390d1e08740ac4433886637fa77dcefb1dd53d3e34b86751e813d3609c8bbc9e9704840c84bbd8a422ef27a4cb991e8f1a34156c2ad10752ebe1838139066a2ebc7244f459cce1eb20f5c523064a1c040f54f438d3a3d061868df78a3e37da791c4bb1e453cfe782868c9cf3147c73c4f3d84d20aaa79dc31b0a4e1c0c0f54f19889a048478c4f398942127c1574f378e120d3a785c67f0a4e3c2a79ac3d309ed3c2e1928f0a9e6719fc798c5271e571a7c1958f2a9e5f149c19286fb03d53cb609480289e571bec3794f298cc615aa793c3d30c021022774c51b09fe1a547744f258ec621140ce84d90dcd3c8e0ab81ed0d190ab641e882885570aac25182ac9e431d7c3fb88409e3f141c09081391c0537de6fb819c8dff19fc37f4eef828a13040b646ff8a4e1bfc7774f1d89c613941784f1b889a3c6632e84629e2f0c940f54f158a1a12ec32e8ea49e2719d41848e789e2306745d783389e1f04e40bb82bb1d6f12ec28381211d6d3c36383853c97432e8419b4f0b8d56188437c4ea18232064226ec4e509ba3a82784c08f1c253c1e291870d1dcd3c1670788289e07021403d80289e0319d47164be58a3612cc27f8be48f4720f43d14eff90521a3277ece95104d1f8e42387e3090d3bee74d83389df313042374ef78caa1a3277ac523088a130c29c47b38f6a1eca3e7c81f0f9d3bce300844308113bc6090865d1c053bbe34f86f29ddb04840ab4eeb896614042984ee98dce3a642984ee7889614fa772c70b0a2614f2770c6af1dc13b8e22b84f69dc30c8417882f305363a4276fcdeb00513b7621b841e97ef144421f853883c316240f0479583221e545fb4def8a5237ba76dc52906321dd402f81a88eeb14a418c8ea30eea06040144def862a37ba76cc5011cfd3aae3d587b1108e1fdc3b187f51d560672727c4531c9d3b5e73f81390ff206743b6c7b50ed93b5628884410a753b4e28084b51cfe055c768c7f31d9f20b43a84ecd8f56))) (q (q (ReplayFast.packedGroup 6 0x10727f0c6950d693f7e27d865d1bda384422f4fdd8d8e13da7edc5010a6205dc3f78e2903353f6674c85309faf383c3f885309fab3e1c7078fd38fe214ba7e8c4db109d3f3e33a8fcd8d2a147a7e5cf5d0d713f2641f86b89f8f16441c14671816a0334080466b8ce2154c3354eff895e197428284631c06383c2428efe9f8b13ec32e852f1c22118a752c50b02423bb41b28ea49f871c843f34fc18a0e04840a94eeb8dfa3baa7dfc67f0de53ef637e8f169f6f143430c4bfb8976048478c8bfb02a93ea60f882809f3f07c41594f8d814a032a3a2c5b31cad1c4638887449ee3177c1274f4f80a616547434eeb8cfe1a7c3794edd8e461e4a378cf9f0de13b6e1e684149da714047db4ecd80a20e0a72ece5d017d3aae1e9841a9d4b2fec7c34e7183e20aaa72ec7190e6d38963bb873901892bd657a86409c33010c023846c80c7053403184a49c1b143c29c4e07829200a26fcc51d1f512efe2608f7095eb175c71248478af239c23bac14b0ee920f60a58eda906f146c76948358a363b32416c52115e920ae2838ea4904b146c75547bd8afa1ef2301c5290c0520762268e0c9037146c703481782fe3d3a40ac17f1f19203e12d881490170c346fc48018a4a3b720ecc58103b11ff628d8eea80cf149c0334467868a119a3fbc205177d1b9e1058e188a6b071c72e419f8a42067a0f4c1c503d10d9e28d8534852b072414a429183920a42122c1c7048909060e38240848f071c1234243838e090a124c1c704910d5e1ab836686d30d5c1b4436b86ae0daa0ebc1c303ad07760e181dc882f147420b4463889a118a22fc44d08bd14ce28d85328a3f147c373419b8a42066a0d0c52103411ba628f86e88dcb147c37244158a3a10520edc1c303b507560e181d489b71fdc26d475f8fee1d7a38cc8250e311cb6412872c8e2b20dc38a47b9906e1ee23b8c8370ee11fee41b880e890f20b424347ed905a20aa38ec83d0e391f1e41e87c68fcb211c3f247a1908e1e823d4c7a910391fae3d4880a8faf1ea43eb47c18f521f023eac7ed0fa91d063f687408e5f1fb4397474990361d22388c8350e211fa641a88168e7b20d439e459f9002167a2a6c7fb0a991f9e3fe854c89b71fac26d47e58fce136a38ec7e909b5121e3f28486801b1c7400647198e3200327ddc6751e831a740bf8f409f73166c0f7c1c503dd0676290819c9f6f12d4297c51b0a5d3ed600f829e9d8312fc28a8ec09f6705040d246eb8a3e1baa7aac5171ea92fb62938bec9dab148c76a4faf8e0e3eba7d5c4c71f553c1e0df8f069dcb148c7724545838e1512720c1d11c810dfe1ae837e870b0d741c2465388ae194a6f8c1cf1be1045e22c811683c7072c0f1453f8a4614fa29ec5230a7914ee291853a8a73148c29c447388a611ca236c45308d911c6229847087b70d841ed438186ba0e021c1c35d0705106e292841a8a83148c2a0439986be0e62127c1cf049d1076292841c8833149420c441f8a4a107a37cc5270df11bc629386f08deb149c37a429f83a20a7a0d4c5290351068e29481a2834b14a40d241a78a52069a379c5270de51bde29386f68873130c21c46ff86361bfa74bc1cf1d2d38de0e78e369f6304fc0b541ab8a5206aa7d6c38f09493ea60cd84d7082d14b625a851b02b23b442964fa7896a37b43abc7570ff13bf677e868c9f4707d42d84f5588a619947aa4bed8cfa2fb27cfc6650cc61852235c5bb08d53e6e292838d09493e163d187649ee305b40b881291e053b662f384069cff16cc1df44398a46144421c853a9c2b051470a4bf78a1a1fd25fac50d1d7120be3ef8840903f148c5fb47f582ee06423e2c6950a1a1ae23aac5270d562fd23a8c51b1cfe1fd43f987f7105a20c43a88f608ea7146c76c446b88a601c425d82bd105e121424081590ea61d5440f87f70f8a20c41d6869106c619542354f198976143478c4f6189760af403885bb1f0914c628d85309d6b1a5c5f241539d6a054a7a7c1391e9d20be22984bb057a16ec7af868f090620bc418881f0fee1f143aa83ad02a60d8c08c846c9ebf12ec15e80710b7605640f6868e9e5719d434a850d107712b432e868d105220f441d86b89e4b20a43444e1b8a4204e40ce4a718a0e048475c4a69884e3dc2532c7f50fee1ec415c833a83c3072c0f04a1182323b0a45ac11902d91f6e35186a10ad51f0e33a868e8f6b20b43e14461889a048475c8e0908c11c6e76881528c8f17f47d6446f8c0e09ea1e1ca531e4a28bc237848b091e3cac253848d0e36130c26384bf05720f0c7d3851b0a02191c4a98a7b1dd604843b0c7f91d721d6e3da876087870ae4534894914ca298c33a8501089a04846f687f10fea1fcc41e87f7105a1f6c418875108c21a3c0a983630b6601ac22483c28e371c6c7cd875b1f3e12f415c8f1312a629c453d8071108b141c09081531d663ae23adcf9b0572129c534894914c2299433a80710b7612f43478a63106204843fb875502a51c6e25384c509823e8c28d8501108a191c45b88b514e229ec15c8eeb0b761fc43fa87f3107a1fdc416875b0f6220c43e18eb914221a3c348845d09020ea42108e1a88df294c7928a2f0e363d7c7998f51057211bc7d44f518a263d82237c2b90a3614047d88a6912923ed42598eeb0cea1fc43fa883d0fee1d6c418868d0caa052c1948f510a52) (ReplayFast.packedGroup 6 0x44160dc834ca207186c1c98418a20314541e9842f0bfe43fe1bb8402a1fb0eec2c38047070943ee25884270a5d02a608880a90051438e25890e2a1f312c41b350f7886e18f287ac4c1010a04ac0b550f38a023a742984f99985e346c1318d8c8707011c2c383bb0705380602580ca9a5316342c886d8978710a47004bb597860844103821d17692f0e694821704022f0a713ce271b1d34a66948bb69c4f34ec12e8c449bb3010c04a4da58046005c0654d978b1e078a165c2cb1ae135f60de8ee48bbf177c7184d758a2e19947138ebc9a8b349460d82611a8935961658cae9aaf38dc2ef8df109ed31266ba8d9704a209541298d3f1bb2133c6244bc5978a1a3a694c20b19fd349e7cc85309a2f35f4694825f1b49342e6858d171af609446934d1784aa096468b4d0b9aca355c12f8d0aa1e3163c73a50ef8a1602e40ca41978a1e12f429e418d831a13340cb50ed896614c2875c5170bfa199436b50e9882e286a388c4fd0a5d134e32a8ec086b3013c23941a1809e014c236417d8aae00542b4812d0cd23b0a0bdc36d215d049e0178e1b0342134c0bb817d02f6015c243812706b21c42873c43b0c02190a872c4ff09fa2aaa871c4ff0a5d438625d8156a1bf162c33450d99d7a436476150dd8a2a11ca86dcec31d7a044c86cc05102590bce27184e505e5435e6038c89099e339a86ac3d90051434e20f841d094213cc0d54773897e1dca844c4bf078d1f9e024804d08d91c8e06b80db0051133e025909887df42bc55143ed896a14c2037c42909fe12d428d852d02ae00bc1cf806f074a1f8c267845107de0fb42f487e70e464222868c091020d42ee2de87eb0ef13f4e0d990ba9c030d9427d8e010f8e3f4a53ec69d14f9433e24884a10789433621e83c8a19704e484240dd872a037420d50c99432109450d50af812242ba84bc675212d431e3848e929f0b3e1416741478302051c0d240e789f6039a829d05306ad43162248108a1872f3c29850c18b7a01d485fc72f101142f632a8f22834f037c0d350bb863a037c0d450798bce41e279fc65d1e7d14fe288853ea173048463450b78fda1a3a85ac6970d7542ce26184450a813cfe79f845ea16317b435d50af8b9611241e450ad8cba2ad2853d0a7215e42b46ad50af84a2097461250ad84ae30ba853cd1b214e343a855c25104be35ba854c2591b19429e1298c14a14b013c851c5931d0d169625985a49d6304e47588e1aa143132c298509f9d3214ba2d2c4ad097626222d1c5a50b46129284ec5930cd941fe2c2907ea137071c12881d894fb29f429750998b1e3a1a84bc4fb202542561b28f86a12720bc5cc4efd8d2a3bf428f50918d1a2f165e2852ea11f12ec3f68ecf0d1e12140ab508d813a0902845c4ad0cba1414809453f887e14fa72dce5b0f1d422609380b70e41421e0bc850d03254206259903e8feb14043fa5077906a0cd2709c50120ee1ff2049c0930586384a3b0c76114b141f60bc81929c3b1a541868fb71c3a147a3b0ca53037e1d8283cc6070c753d0e33a813902ee3d0a71acf190d2a197471a47618ec2251a53ecf910fdd1d8683e8a7d135a294c3b08a5a826b14643008402826304d400981308ec306cc3b08139140d1d8683c8319210a4204090850705ee37b43b08a50a10341ac8405079a0f2281a842c121106d41f64d6907d128d420e83b8dec94fb294c3848a53135a141c53e907d129e25446f686950fe2399c32e86b8a0fb297483e87f11bda296a708c443020529f6841870314fe384453e50838e06254a708cded1c223c62840c2bd145d41fe2c186d8a0fb383c78c507b9c0a1d4a83cc1210a0e1d4c83bc7f117aa1fd283ac6230c8141ce18d90718cfe41a2837c42f0c7d3cde18b8f36a0db0d8427b506b857e0d3a834c6210ded419e5e28deca0cb13ec29750638c3e1062830c6750d19417e0f882368b93170c2e4856aa0bb162c2eb856aa0b7390c1ab50599cce141435c500f82fe403a82bc317069d41561078d86a0a71f043bc50519d863af436b812b209f16341c1504d887e1dea825c177033941261cc84a49e0b117c7828688a08f1a5c3f25045887e14ea821c7ed0f6a121c34783af026e40d615b9034a083156c334503f9c0a14c2418c831207b3aec298464b8c9619a281dc6010bfa0e0a81cc7ed0d1940de35586f8a06b01ac0b85033828a05c2818c38d0831385604982c31c293f2e5ea8e671f9540be1e687e4a05b18042218642a05701341c05029894605b2813c4f3081140961c58eda9faf13ec254842906ca3f52073cfd708c5039607280e700513f8e21783d31fc5408e3118800a04302340b4501f811a05c280ec29b0ca5406e09b819aa03316544105017884a3b6a80ac3630caa3af2809cf3f08c5404633a86070dc9403e1868e1aa01b01341c1500b8c461062804c7b50755006e00d812c8ed31f3c3b45007890a1a32802c5b3078917ee2fd83d508053e3e26c851e8dfb1bf47c74e0d897a3832801c8491cce3eda800c6950cea1b927ffc01f02593ff634e8ffb8cea147a508c65514213fe61b28fde9fef0f5c2024ee98cea3ba27fac38b082d3fce02383809fe30f5427b4fef8122172c0848107079201347f6c0a10195381e0a68e069fd7213c3b581a09fd3038c20e4e0b8a1a04847058f189fcf038c0834fe5827205dc0cd4fe38c46)) (q (ReplayFast.packedGroup 6 0x459a897c07700b244bc3944edb879a1f2c3f284791db546e630f91b8a3d315a433450418a9e41028f3c2bb175d36ee2aa85670cd12f5e2b3856306c22f5a6dac65d157130ee6dd8c3b07d636d2809c4ad202547968568cfca3c70acc155867b053d431604790c4a033014c80c4d299a520dfa8f0c04f03c5477e34688271c523a547c78e1aa3bb013c84c51db82260a7a8ecc4bd1c9e3f1c76b51d78bb2093a8eac1d1053207da8e9c11305e147462568f1aa39f0af44a351cd891e12441574f2382723c8a8e5c5510ac219a2382c70506363efa8ddd1bb12bd472624584f6a34719348d151c78b16163423950478a42411a56fc4ad096e2b7a8e2c3471819470e0358106a383109438846b58d6a1a328dfc70306a546f62c981e2a3770af451d51b9886e10728dbca3b1ebe2a828dac6751e8946ce21b91b18c463fa28d7c0ab050146b62ca8e88a3572f8430c4bcf8cea2f3a33cc67920d146a634b90b0881b123c20651a78cf21c0c18f90689ffb0c347fe51a5862e0d32838c31b0e0641c27f0c65d0bda3f82861c6752185468e2c98668a3430bb4151827aa33f192c334829b05e1467615f8e56a337093412581f6a33313f41f64a7d861a29f2768cf791da20fb28cbc48f092220aa156c2ad0d15465615d89589e8b04e47a04f119e8a0cda711c30b1e2211dc7115191861646448c7ce291d2a463a8c9c30b177a136473c5191857639b2788c67506160ce478887ab09b23e428c7c30b231b3fec26c8e1a9bf70c1c09c8bc31bf616ba8c5ce291d2a067c26c8ffaa31312ec15d868e8d6b0ab435a51878b82171c3544fb18c420cac1404de59536197454b4d9f849e15447434d9986be115425249eb93f210944f54d79898204a47d849f9884610a44fc406981b607cc0344d779b3e379412a8d789abf357c13082531aed357e6cc825b1abd45ce2a885590b9904fe09f8116a053123c8144fe7886e3f9a6c8c14522e605c21c8c45d1b2101a61c88068a2e30c2c1848a12a2d3023c8b89168a30b113443ec5030e3901e643e887f005101de03b800100f11a2e34584750d21411e0bf9046a307051404682c302e13e7e195867f028a0b0c7cf489d913a227c014517f861245fa8c0c675061638b28bfc6750a061974716517d82960ca40d450d18892434284ac503212938ee1318e3aa22f081c88b50978966425a7fcc4b11ff142a6129910c9fbf09448544f8b89523f7a5fcc17717f138060528e0083b3052c7c541c3838607627eac4a909f63f5233ec1410cf93b5e25e8ed69afb13146be4f55897e3d528b3c69d06123fea778c50d1de1441e1608145220d435634a830b1d3d107e16787a50f461dac4249166872b107c20e839521a937be0de81968cfb06bc6f746798cfa19e435486150de91056213838b082945ee71485210d2e39240bf847d0fc93d2633a8f48a2f30f3488451779b5a30e41f58da6a2eb1c2c0cb5173891e0ac2468c8d10cba237a8b8c55d0aaa2ed42e6516f888610128b6c4bd0a1e3af28b5c35d06c214442208402a0cb0d742b38555098219a475e4bd78d6213da5e3c4f50db92ed622490648fef2ed45eb87f71a0a083c5e3516986ba0d7c26383c4a2cf05fc8b2c30d22c7147c8b0c4850339457e00b802301964576221813485cf0b9c27b515b84a209646c25159862e0d428abc6a50db94556293845506be3dae33f8f6aa2a71a9427b413586ba0d8409a506586ba0d7c04784c7078130f66168c3d04aa308a5ebcbb517ae34840ff8d4a9edb13ec7b690649f8b23ac1b288ee87b30aec87040d981b20f6420d4ed78a1e11b2415c1f106420aca35ec4af1055176e2d085db0ad51ade35b84cb0d792d9e2598fc496a3132c26c8ed696672d9c5998b50870f01342c68386a2a3187430b856aa29f07c4158511584e608ea373c05b222907160e286e696670944599514d802a032a5bdcb7b16ce097c599514b8096365a589cb09162609445874b2f8b12012c0f1449d893a122c597816c96432c24590825f16252bae5b38aeb145e2bfe57f8b3304ba2d9a8a4c263171d447e2c285cc978705fc70d4b6d896e2f0a118c589046201140f14b438e5e1dda5a0c253223d2cc61f58a6a965f03dc0b74b2b96562d9459781fd16812cae5988b2b041a2d0a598c20303f62cc2407c579101d2bc6322810d05291e6e2e9824485230a443cd81dc95db2bac5a08af103fe2cba575caed03f608145754aed95da083c5954b458ba217c259ccb6d16722cac1088b449673081c0fd8b3896db2cbc5b682011681451e02b8074a28b015c039514383e208d28a0c739017544fe27d88149f2b143434b8f94a27b0164896513b813a091289cc05903dd44de1d385bca26b175412251338b3216f2898c05b03dd44be73981e8a25b16740f7511b813a446a7dcc05b1f7144ae0bb8501031d44a633a880aa24f12cc1b3506589524192459ce4b116544960f791238b7a44663f58782850b027488c828483ab00dc0ea453d898a14f2890c0311bcd38ee2bd911d1c7617c285dc5992175447e04d911aa17715d485d911d806e379a88dc5d50512446672d8244a22f016c2cd91158512398c0f751138a86151c2f8511180ea443e3e08730a21b026c12241a7863a069a885c4c503763b52884c38b084e105a481c905120600a2883c4c5037a05b20d3c1b3034d) (ReplayFast.packedGroup 6 0x18f487e840699d3479c183817f19d61974856895d09fe20947cf922d2465212e0ab866b1e16196433f8a8b151212cc27f8f750cba1fc47338ea7109633aa0abc157060e3c2c9144ce58232384a0abcf0b0cb248d454588b91176018c848867f0dc60cac0ab862109e21a9c6748ce521c948d67858659151622e445d8063212219fc425869309e22f9432a90e59d822a0c8728a87220210bc88186a8a1cb0cc4213844305fa335a848caa9150a43940bf830723ce209491982b9212133ae1958cea9e231a5c78886b88cb33c2c32c522986620cac17e8cd2a40f3e7c5185205946a4654260918299cb19ac334845b0ada17fc1bb85930b0a339c6708c8919ca174401f85990c1a0dac3dc881882fb00940be51a986ee45b2848ca371f3e256a804d0090fe517962b585f907aa09342f24fd1899a14c2325c66b09e2138c32583771fa1401e27884e31d820db43258fd18b16100a7bac4ff0a6139b6259909091b7488478b47d98c4247fa370c7010a7d19663808fd08a0711dc80343d191b62ef2031c0631cd90f3e17e865880c73dd40318503079e2a3455d8307096613f429887ef1c5248dc26091830fb10f3e2818509240a272425985310fde1fc471487a11cce481c0bf83070d2e45ec724861923520b3c16883cf07a204ec32b82950dc20912903d2051eea26f2902cf7506620bf428186591eea0cc417e8b1702ee14240318521151612cc2988e130cfe1fbc3f887f902322f5473387b303264604349884b1ef60cd44aa82b71ddd460628487e507c61aea85bc485216d3f4619882fd19bd397e2368e5f1d853e861088cd89eeb3c2c736c33100c647c4677c70f0606337a281c50300c5319679081929787066c0c992050b5d2ac6224864291bb33045d9820f1925236e3d78477240d140e380819687bf3e0c19d406380c6140c46d850907be12cc29887ef0ff238a474a87b324122a2455c830724662f0c9168f9f12b90f7e46d850300c60cc417e8ab5151205fc1838cd319be237491682bb12ba024c54f83df06562ae246eca891e261c0455c48db8a062ada425c30502ad1f664e58a3d057243ca281c0630cd60cc417e85030cba3372281c06306620bf4281844d0cd62a3466f8cdd0cb22afc33a8f131fa2202c34383cb079a033466c8ab10c7218b420e4659860e0cac669406380c648d4031852b06623c2c32c465f866219663878abf06160c84676406380c6319432c89c702ee2ad454f923907bf12dc46685090a4219d4093830b0d2a48248c0922f12ba37dc424884b0d0e131423e84831cce1c7482183df0d75196655b806398ca19ac03181310cb2197467e8c67247a196432e923a8cb312b44e58aa312c20aec09c8ea48703112c380854080c712b4632866b0702197467e865902ee2fe45f981191eea131432f8b2516460514192867f02d640dc25280630b5218941cc465f87ba2a941b2814519de3fcc0b546598cd60e0432e8cfd18ca27044e4836524521f6474a92091f410e0663289cb157613140a28381056e0ae40b8808d14790e060bb838103d62afc18586750cbe196446d88dd0a0612b49018e79066a04ec09e869b0f561eb43d78e9517aa1fb4375819103261a3c2cc8123016e3f0a1c0caa306ca131433583dd19fa33bc914870107021f6455f804700a238a4185816b026e0672632ce6d18ca2adc55a895d119a049c91c4c659cda04c4632865d0cd633f4633923b247b04845fc895f0e02258a91dccfd123a27248ef8fa18e022732632c5030662272c55d8961024205dc15d813907b231943a6874f058e38a45ea819b031e033405a844701220402736ce6d1f422ad4049922d245e48e60f58ab8a45f19d418586951cf13e86736866b0cba33f47ba81450cba33f425684c70e0248bc18589cd02ee2fcc08c8fa0a45f197491c4f75866248ba736c66b247648940498a3d057242cc3808abf06163dd48c58e6c9eeb03347ba523b99fa2aec91d8701157d48ee1859239864233aa91bc9611d5e2a3291ac4fd096614c43f78e95241219ac91a8f0b1b6933e6295865d19fa488467c5235866214ac9178cfca4670c1c19a4cf98a5619747c58cf319fa0f943878cf90cfe0c943149036a4630ae451e522f9e161c3a916c2b9147148ae1b29229895a140c22f522786423ea2912d0ad15753eb63408fac9caf172c72b52239c3205ba910c70f0c62487e33f8325206d48762c6837ea4370514161816ea433033407f52178586395a90ac2c32041484e28490b0a42312dc281836508be1a1c1d4520f819a462a782c4ad1e093f46290817f1fa140e60f882389e8319d48b38f41109611dc81c520d8cfe0cac8fd45e38bc60f6a905c6af09ed48261858fcea40f1fb48035205819a02d403580fe9c9f12f4727429386be0a4a1cfc39f090d476625e87e723b1480e33a9192a4031cd439550158fda1ed43489015075147fe33f832b0df147f633f832b20d107b634881ed0b5d477e15d84bb0cea0c2c8ef51fb8e0241a206ec43501b947e63808ef4a3ef19548b651f584a234ea8f9ca811f762a728f8c44b0ef547be34a8697158946a628491a8a31b071402c85ac82af188437c4127857604e425d85210cea0c2c34a851f231a212c42788270e9a1dac34685af02ae1974093518d9c523a548c651ed8cca17f436f51eb83e209e27e8c69d1fa2)))) (q (q (ReplayFast.packedGroup 6 0x3afc20248db82ee110c256865d0a0a25ec7ba87e19f161fc41b18ed88fa30adc347469192ea1a440318a968d23065488580631532018c0ca910b0982460c9208443028a43d43f088db096e1f442868f750fe21fcc73387ed0d2225dc2dd8b99148d25de92186888d230654221814521ea1f8446d84b724823dd43f88bd50d220adc75547d18caa3b1454c81190fa11f86760884b0fc216148f448db80c62a423f0c4c10a2a114c3b9836d011e401c09483c109320a4c6f583d7246d1f467ba87f117aa1fd20cac06315261f444ba84c50702142446d8063028a460c4bb819515222a5c1b28a9d0cea2fec78241958a12023c784816b056e046454b84ad1e36422c3f086750eb6279c0bb8195158302d4862497791b6018c6f2497580c6104c4ab48dba3e21f463e8806315311f464ba87d100c62a4c0a284ff0966018c3358de51eea33f45918eb50fe21c3c707867f11b6112404784c719e605ac7cd842502323c6c56c48db99fa1c3c4bb88db19f22b4c679497795863fe456049758fa2104c031852112ea24844bc81770cba3fe475a897312ee259258ac58d0b163af23e8c06315321f4415b9241082612cc7ba87f117aa2c54755ceef1c1704643fa4b1580c6255a3e8c0631532490403184b31eea1fcc3f687d10982460c348870f162a16cc51985bb1ede2a4258ad2430d1d1a462609183028a114c03185270cfe12941c484c109663dd43f987b50fda1fc45ea87f502322c540b58a9100d61a445fdc5bb14651a46348924707591f463e890311e161c3c66840d9886e036258ac7f117aa1fbc714850d02ee023c927816b019a406a3e8c41300c625d44bd8965096640c47ba8b151e211db63e8876d0335104e2098a40963f2fd47598f789637465c51946b58cba14142268f3f0d6a1a341b185e7104e100c1e587e48bdb14342f64413a48205dc09c80630826112c3bd8a971c162fec05a806b0211104e0318413153117b62f691d11e421aea562c06313c5104e2098a4180c62a6a243c4311d55104e92081770a021d4c3f88bd508263afc09c87ef1c52066c06684430209104e031852b029e2a4c920841302ee12cc7ba87ef1c5204e40cd80cd0fe22f543f98ecf09fe018c90c924f057a0244519441394824904818817709663dd43f78e290272066c06687f31d9e3a540318521158a0af45488a3308522c6c5938f1719ea2a7421b86750d2a1b9454a8413090d2c6e0668fb10e1d2b1666881592442470a520c0631526018c920817709663dd43f78e290272066c7bd87f10a42492415e8a410d2e3ad47888b1b0d0e2c9c31c8b1e9483033418284b31eea1fbc74a8a4103e23ec414091ef20222b12818d241206e018c925925112ea05dc031852112ef112478584b31eea1fbc74a84ff0e1e25f45938cf50cea1a5437284250fca181c4bb83cb2061494625992411eea1fcc76787f117aa1fbc7148177206e0adc27f813902b2066c03580cd249f112475f8100a49712cc9208f750fe205dc81b80630a42492c4ba89650d2e112458d524ba4964902926c4e30fb1492e15b924989663dd43f98ecf0fe22f543f78e2909fe4862923c363248b19542384f118fe22f540bb85210d2e3c44843521982ee3afc90c524180c626fa30ac67f064a185281bc2b709fe018c29089bf12ae2a4c548817702721d4c21487ef0a5a38a4035819b019a490481b52438cea2a72920c107244210dc46d8b27152a2a741e686950fc940de3f88bd5137e05dc29082fd15021a5c8438b171e21185630a9036a43305dc09c8159033601ac90c507ba0f6421a7b2c4c709fe12cc8458f3f1cda04641b184211ec946fe18d91bea47f02340844df18bb237c2569c42915a5385e7e78e171d4d48f62f38c3d04b609846ac523b86f2101291cc65d1d6948de21e836d08093b4627f8ed0a46b110c0844f83866e3e0c0c94aab9556064a5d0cba122cd48ce789896ea45f42847fd52298b4e1732904c2110d1d47fe1fc902aa3cb010c09751d18a1602e40c95181860e43ca7d8c1f11f61439627a87d88e8f04943a380bea19b05fc20f50ad8a0a424632e8618a08b110c20343d187a20cd23a5c10d0e9540960ac80cd23852c6e2868bd51cce064c35d83e307d22c6c38e4fd186ee11ca788c7ef0fe2399c8c0474b8e961e720f6c2bb00e216ec0f64ed997aa399c0c986b7016a3b62756c0cd020d3a0e1838f1099d30dd470c87e7034201525fbcead03392d460c980cd155702d408248c78846409232fc1251d060a520abc61523fd049e0f8867f06560aca031c12702ae018c4e58abb157e3e5c32f8a8c8cb312cc18586750272463c5a887ef1fa237da031c063024e2aac28888c70cb22582463c12700c62aac0ab904d156e2afc15d8139231e1d3477689ca824f055c1988ce92412213c75d88c70e1e3bc4093866b23c9049e904884f1d763bc4469812712be21245ea922f056e3bbc4e4811917ed3bc62598f74918f33a403188c7098a3b54262920910922f5491782b7028a05b408c8bf713853a9e28291d0918f018c463904d1d4e19745fc91df12393a9e466812712b9231e463812712b533a60ab8ce9066233ba674c15700c62ab4885904d12c62ae415d81391de22732425c36d011e433232cc4c520890f3e282861882af0cc40ab8f0b079e2a320abc65902ae19ac674884a99d7) (q (ReplayFast.packedGroup 6 0x28fa3b1c1ed14611d3621492108c5b07b44ce4339871643e43f787cb202d07b603484b70b760ce40bb82b90cee0c2c0ca8965067207b415c80690b7612dc3168abd02ee1d32316c195067201a42dd8ac50c591d3628087fd0fde1fc43f98e2917aa1fb4347848516a2066a33bc677066918b665d863919810ce60ca81ed00d2259415c85bb067228047118283136d0ce631682b90b7612dc2f9874d067118b64b2830b14020c2c2dd87631976330431c862d1972109c21489fb13ee0f4c7f4476386161d3614189ba86731d8c4b983388d2317cc4e64677977a42dc3d745f38cea17cc34784cb106117ce33a8f9c89a7013c71f41ed832a0ae403485bb07361a7c37d8cf719a22fb42e68589192619fc66086f303f60a9464f4093832a25940f6893f03da187c15c8093131e0c2c789896d06420b1c6624093857201a42dd81ed0126187c25b87fd0fe61fb4347867512c507b6034809302ee0e7c30f84d303da293a1cfc2bb027212dc2908675231e0c2c6fb88270e9a386c268868f0b5e0e7c3b341ed832a01a415d86b3058e07b2269c5010cb21d4451f4093812601a40ca86b309a60b1c48c892b19a216ec66586390c5a18cc6648cb1199e33342138429050617442f9880d0fd21844306c30b110e0cd2269c61f00d2065435982c703da46444d541ed99a204e425b85bb1bfe3d7c0f68ccb0cee18b43198cb1199e333414185d10aee18342f787fb10310f7e3fe87f31d9e1fc45ea87ef1c5214040bb81391785049e15c82bb127d024e15c82bb123101a60348965032901a6093897f00d2024c0ca8975139228ec04784c71ed2431408c80b50786063414183de80d325fc26981270d2201a4263808f028a33940b54069811e05140498f09056e01a44e6830b10d9221e2598a4690db19d42598321175a3dcc0668cb52316209c3f7868f1bda08744d34069828a024c8b4808f032a3d546bc90f503c601a41908f7301ae00a40e681cf110e21b43fb827b061618b467649df898e04ac674497f95421a44093897f011a065452589ed13be28d24f6c9ed13e226846f6830b1d362902525ca9f146a0ae49024a358ffa1fe43d98a4b1df628d41418a5494970c2c525833b158b0a0c1e14a9f896627c44d0830b1482291e3d587b11d2a3aec9174a419efe0a0c4d749df857228d24bfc69109a6049c0a2897f056e0ae40b89197146925fe4bf89d1a3060b0c8cb497f93821ff43fc87b30fe61fb42598aa5146a19d4185868f067208741908bac8d231a44269497d853204ca4bdc1d1039a0ad24b3c0ff02120334210841689a7049c4b384d315160c1c0bf84c7011e05140b589750232272419a87ab0f5a38a45ea819f031a033405a8449020125de3d68bd51eb9134e09389670c3e25dc25981451e120adc8c0897b09f613f44e689c71386134c7a0497b902a27324bbc08f098e05140b581191c2626f24bac2b7028a3c224b9c7b1099a40f24b3c12712ce0ae45508a83146a48147cf897292cf187c54189670966460478989f092e72a9489f8a9e92cf3c4c57049658a261c1c7b14127824e06542898e1f12b2049c0ca85131c3e1bf48c88aa4882719547274127824e104c4af48db8cc64072209c1270826464455e44138d22104a3f0c32119a51c9e102913c8827049c20981950e4e25b4799898f0cea3c4c40582b9019a43444a1472782720aec30f91e724062b3a30fcf330329049e093861f08261a4441983210e4e1f8415c893f0122395a419c30b12c51f866628727858e07e404881f1175a44bc64d46159c52462c0cf8177125d049e30f841312aa049c39387fd1239049e30a82b70572247449f87fd024e1fbc09b8e291c911c9e3f78e9522ce258a35ac07f00d30534034461f8826187c25982bb0cb21f841f691990ffa0d9c35a84f9099a27dc21084bf1d821dcc1b6865502323c8c7bc874d0e4e38a4419868b0b660f241df80911c321284163812d02262f723f0c2bb0cb204e43f089cd210a2ae23f0c4b3057606543f98ecf1ef2046428b84bf08da0dd43b9813902b201ac22481071fda0422370c1d1039e0bb235ac7fd1bda27fa348cf2f0329187e15d8615832a112437d8cd1058e172c8738fee82af198c0ab44138c3e06548ca841312fe2ebc8c88ac71e5e2b82209c195082646548c0861512b219647978aa48827104c49191911e5e27c2209c4130576248a30fc4b3097625fa30ac9670cb23dec7ad8ac88827248c5d789d086df038c8114195832a2902192c50102ee023c750419580c60654348832506de104c8858a9886df110c0bb865d0a0a1f846f64325832a104c8858ac50d22197422d806306de276c33583250b76267c046921502322d9c18183a717d10c9622184ad0cba18544e786b50ce619d44f386ab064a3c5c37c861f0c5a277c2138dde8d6b419c3444615895a1974282861510521fc434490fb13be0f4c07186752372279a30ac69720b10dbe0ca84430826442c562806310ee21d434884ad0cba141422d808f098e0514784816b0cd60adc08c8f651e36425c3398e0f0fba279c414883f0d1618642d989cf07921aac80e836f0c29104e34884ad0cba065420980630a42110c490817711b6144476a84390dc225cc4be86950cea387435a8965056e25d441486890b762c6a4bac4ad0cba14142268bd51c1e1c7422f83cb06c6) (ReplayFast.packedGroup 6 0x5ac1cd819501b205140428519088618041d68135080e13c427983d7070a155c2c88f030dbe045c14c82f8864b063c080816b096e065406c800d028a0e2408c8163064a110c1d6813507ae22fc5df4325816a031c192887710ea2efa1c4c195001a063c06c816b02020234260806b0a323bbc762846d056e19541c483af075b1464779438986c612dc1e98389075a16ec4cf8a450a02109c80490fa875b12dc3458e2107590e261ea83d309ce0d742298389071623b42404101801a063c06c910b1532065406c8601088605ac25b8519001a1d1428085310fde1f2c1d78101081203341e583d322122a521d7c7450a0205ac25b83ae890305142608377094a19ec6fa43af8a621fc45ea81771d7d0c96280903f225505ae19285c3031e131c0a2808f02d6046406c910b001a2a6454b84fb210626fa192c18f001a051419282b71e122a42192c00d031e03640ca8519088618040a290f51e66120433a84c122160c942d9884b15aa12cc4ed85010a621fc43f98bd50fda3bdc2fd4325801a063c06c81950a32110c300814521ea130488583af011e3b041b68d790caa0f04201868b07ae20a41498bd511e20c9443a43af801a063c06c81950a32110c300814521ea3ccc240867522162b5425983af13b5120626088f715ae023c1b68d790782100c1eb829287630e4c25240d9832a003406c89651531036606c852b0c3e063c00684b315262a5c21484fd1fae0d9429781190fe648543f687b5146616ec1d484810761036600680d915250ebe2808d2681b300340c7852b0c3e06540a284c1230619c425984fd085214bc3f987ed032a145c0c7800d153a22fc4618a330cea16ec34783af056e0e241c58bbf01b22a52338c5170982051422985270cfe455425283890ce22a4c1d7c4b3085213f429783af0fe519c634f84c10a2e0e6c2dd88ab0df61bc482843af8f6a130480a9035075d187e0068a990c3e170a2fdc5170bf5187e0c784c7096600340a2861f13ba140429887f117aa0c9230fc4fd031e023c263814502d6046425987450a621fc45ea8ac1225517ee7058ec28b870034548448180d612043e88168831f00340c78956890f0c8474543df8d3e1bec749418f832a25943a281390bf6003430f83df152e2a643a98487210a110c54886910122063a268c12108c50f7e30f8745032a17ec00683df1532121e25d813902ee148428087530ea21fbc8f98a9d146638a43e58e950cea066c06692270c0e1b9426884d50fc610541c4848715290f7e09c8a99152222fc46187730b8604641ef8836831f0484283813902ee1fbc3f88e2917aa066c338818e90430054012812c8bf706544b2800d0bf6255a40cc0e3244d17ee3a2800d153205dc00687530fe22f542fd8a928f0737ac06545fba3a2294a2e4c06b1ee5170e28c843d01223b041b686630792170c2fd85c88ec71e8c16847498b1a20823a2c00d137d1a464ab83df857a28ca049cc9303f6327a006c093001a02348c19215098207c41ef46159cf225dc19a43df8586364411a8113044f013c099406986ca241a006c19512ca0f7c15d895f0126187c1ef82bb1066089c0bb80690ffa1fbc7148e950c2a06740668485001a258c3758607244d00363a281770ffa1fbc714819d027604f424182bb0c2a03343f987b50fe2383c5ea85011f2e3ae4432886703262aac01a80990886003434889848e8b0aec3fe87ef0c2a0aec42c885702ee1ff43f78e29033a04ec09e8483019a1fcc3da87f11c1e2f542808e1303262aac01a8099088600344b486918e921d3409243df8c3e089c1ef869112be05dc7a6469186162af21efc7fd0ff21ecc19a830b07be258a2fac2631979089e0498227056e17d48108119011a06544b280691f3e27244e69183061613044e38ded1fae1fbc4e1918b08863ab2316c23b046a171c74345f5844e08e615d891c844f08e411389d1012516be2ca8384847306544b282390b5e27547898a008b5f065404982270df60b0c6684239844e024c30f808d00d212dc16189cd06161d142f942278c3e024c0ca896500d217d41138a01232224aa113c62d047216bc2dc832103e233b4662822719c643e431887ef241e0a022d7c62d047212dc497813920ed08e618583050b6612dc49781390d221fcc76785af00d608e2348c3672332108421389f713f60f4c8d8423983e208e47f389fb0716109c87c87ef1c521f2c6fc80cd23d603fc083824b0096110c065462d896e1a4418589cc8beb187c0ca89650bea18b48c88f1312d918b65678baf131d17d630f862d0cb23c4c48f4227996a07e41cd86b307420e9c2148ce1175a021c113822d2076326c6448ce704be17d488b881118ae38e4075911d180d18b64ec8baf125d0eae73181e883db1ea43c1409782323ae2049c1ed012606544b28a3a812706540f6862d02ee1d8c3fe87ef0fe23cbc5ea85010126110c51f830b16a2462a049c093028a065403481ed0c5a05dc3b187fd0fde38a43f88e0f0fe61ed440c8f2f056e140425b8521147e19d41858e9f033a134434d8699090604f409d88a51146229c4548a370852484491684c11dde2efc0b890430232025c03585b90b6a206c7e18039075520663168819104f1ff43fc87b31eed20660ca81ed0ec63cbc51f476788da3f1c7614763832a25940f68a3b0c5a07b430f87631f2e))) (q (q (ReplayFast.packedGroup 6 0x2c465888c0104a22ffa588c25d04a63202583c6871951014e02990988ac31b4433485610c0919865888251160d191622e803d021a19143304f099e12098412d8ca09e1332ac1298cbc9e0b300c605825518013c060dd800c949f07cc5274eff836a3b52072c0e50c053bf605a907c9def048477f4ef39c7a11c2774c1ad1da910c60a284309bdf1c346f74ee386161ba2770c47d08f637da23fc8490eca1a7423f8e489db30d1c5d5435980a60d6276ac0df22f93b462838121060e20b2762c4ad1d7f197433a8efc9d5b03b413f4ea58a1a42c2750c1211f0d3a7e1858f7a9d3b06cc7464e9b8cba039a747c13902ee0c2c6fb4e8b83660d3226cd1d109b2484a268c50709a10f6615d850307b1398e3ee84d91f91395e0db8ee49c4705dc48c4e2182ee0c2c0c987591c523a5482584851f99387e182835294cb29943fe44db8d2e113432e84db10820f3a2eec7f10ff910f62ee83da86e313cc272843d06e20324202405f8282017a705c59323c138160e881cd055527b62b989ec9bff0ae42dd8675178937e628a836d080537d6282865d1e011c6e38d85309be738dc2ec8e8f049d377e74e87529b7304647274d9f942e0d9450e4d9188ae0a7a3c4c789144134e62938f6a9a1f343c6414d0984b63422687cca104ae300a3ccc1cd039e09f23c4c65d14390a4618581770d2a39e42428bbc848f091c8558fdf1ab5091e68d8d3904aa343a005cdd70d0e3742002c0050f12091c001800b0521001671c87990009194601891390ca2379a6bcc57b04c64472659c34b1965359638690b29a9b0c5c0d7834c883f1a740bf830d083d350e34b8df29a4f12cc77446a98fde38a40bf83071c9204dc354406d80da3f0a67ec17723a127de7f8856a80bf06c426289f700be069241ac4b31fb2459a412c7ab106a209474a84751f1d33e612c8d7092f725ec47887ee99e70aec7894ced97aa4742675c5ff0ad533a670c876699cf052c7a94711884a1c4452387ee99cb471c2398ec307fe12fc80643858b0e0e12671c5d3227533861f283a306ad334e262854099a3103c2154ccf877632e2665c59d03f61b9a5a1c6450529076e2bf803b03b51e2e0198b4300e91d0606987410f1533160fe81da9987052c37c81ab89ea06aa65cc5870b990a4e0dd853c8107131c149802901060f0264dc119220d3246225870d0a81322e04784c70a2a0db43b9843d13be0f040948293018e3fda644cced1aca330a3dec6450f79317e0ff820f1a99315e5f583a51b8d30562c28668822304440c549fb828a27ea4f9c4fb09fa14044f949fb837227ea5a1cb4303852f162598bc48a672f543f88532980f38f40f1858907892fee2598fda958b06d470f4aab95562b122a4ce73104644e42a4829497ef15cc1d28077221e0d5a054ce0517e9017e0b8816d00be010c0544bed8b12078a5f4c45908a604ca5f0c6d51fb92f762b38017053e04cc81482ae978705047e94bad8a2e43ac79486d696cf015c5a8c02d00e92c8e2b7859b226d2c6e2b981c506ae1ee43be4ac18b021dc40ed48ab958222aa570d1af049d2b7e25f8ce88bc317841274ad9a24e3a648b346a98fde1fe43d087b3059e0cd414786a88dd71a54185817717ee0cdc24286ea95af12ec15d868c882714345ea8e6717ea186408c841295ab36746dc820d1a852b4e16d89f1053e007c6cf4acf84224472564c099017d2b1e68c8d2f040e3402562cc83190a086c6464ac195823e6412e8c429583098c12f8c2e915734e44558f9895572aac108820d19952aae65d821519612a7e6488c5f08ba322a527c2972091292e8a8863a948f147427e902e948b0444096466f88a6115c3374a418662003237cc67f0df11076311841c946b1c3429f49fb85823c224fbc141036206a24f8c01300220b6c1278561053d27b61d2835693b7048475849d18372460a4d5c5010a61269e090882c933f05fc183819e92ff0c2c8c5497b82fe1a747c9836692ef13fc299485785ee215a418c31f106104fe0c3813e92eb19ec80e497389662b7a4b4c4ab2129246627f90d4908f12bc75241c7838e211a483c64107ee18ea47bc4ff23563dd2478c17f1d2a38a434e916491db17fc32146eb9f221eaa374ce291d2a1ba437584d922c120d618587ab0f6220d474a8ebb214211fa455c2611829229e16a82b29097212c6c748a39a320d2c6924887a1463f44743487586c20d74205486d8536475242cc6950d75215e35290c69097097c69d483399d6040a059c24b016520c63818fbe8fa312d476847458e46040a378c321075e3b8236fc2bb12c516fe2e285be8d6f0c840f88723046a0aac11d8279053616248cd46a9856e0aba2dfc5bf0ad51a2e22a906c8ce319fc7628377092225ec354461f828a0b0c8a740818102486a2fdc4ff173110c6161882a827f0a6409f441d81c610c41e9841c8b872f8435d442f87a610bc204438988a614941e9842f22060e222c8c5251e690de61bc846c8a5f098435b44818ee63b0408c90bc87ab013c11a43af83ea0a021c9c7b910090e3618b906a8713440490543258ad61abc7714195886e418a0c7c0fb0c85045e36e86db0bfa19b2080c393100103661c6836e801b00340c780d922162a64192816b032a036400683af020204642218601075a101c1e98363152e2a542138fd482030ebc192818f0202) (ReplayFast.packedGroup 6 0x1be47d8889d0d2617344458a470d7616ec1f58b888a3f484415d88990f8e214a208d1c10fde3a5434e83090a3e11ec388436791b2002446588c3096247043f787cb118e181c8bc80cd1d2a13f41e69167111247f474a916711121bec442917b065a21aa004c8cb00122362166cd711b1e09546e94009884e12c4164835d0ac6008c464915d0886093c17f8367110a21bc34b84ff0012373c6b68e9b0e1e0b341978dbe86cf05e42808d6d1b120d9c3f88bd51cce064c1298e8914b9002628e8dcf1b8a2de46c48d6d0e1e094c12a86211882372c35d8dcd0c6620e46e487e5074a104400480eb18b5244e28a90648f8f11541af84c11a711a0e0f289128b73130428b846c8b6b131c69c406f884e438c3f887f31d9e1f1c3f786970b7216d425d81791d6a1c4434386830cae11f40374ecb836a4132763c44b036a1dea68eced7214a45b2661c52b03810cb61968cc29a231ae47338f2498970d747068fc51895309e6138d1d1a22094c60b4e9b82fe05e44354e91837e23aa746d10b10f53a2634b850d210e2fd435d8035013602fc72a879a9cb31a7434b8916948f109452387ef12ed38ae184847f1dc21c726a8ceaf1c521fbc7688d509bd33aec3af8a711aa337b44414d478cba2e62676c1c100c504d621f8134996f12cc74d4cad802e009c09991069953143c8324c9183663b52294c52902963662534c4b114d1309e613825d04ae3572613cc3104a2309a5e3c4e5178d184e3528c908c2318442a3861299233c7436e4c7b8a2e3af2616cced0fe114e62898538807b15c41d2803c984709ac1a74ba18ba642a253fcc2d182609446114a6f9f9e19748014a618a02282e34e8ffb1d3243b223acf7508ea3f32426c1831ee11f3e42687cf118d164e52e85930dfa297a2c9ca5d14de19d477f859305760af45298a2f0e160e3417b8a511e8a281a2c9c59314a628262898f068b273bfc4d68f5114de283c7898a0906421c1c2bb8593026231ec1858a06941328245058a6094f31c1c2bb4a6f941e251a533c1fd1b05298e34e90cc941f144c3838292941705dc1cf49b98272464a4dac32d029643947a949938cf60a6c1574951858240ca223c4c51921111626281bb070106b60a081ad1d9510e652a8445088e10e47b3494d8282068e06f81a292970c245d04445888a2952499c0491d8e04ba48dc2bb1ded11162618a6f14a624cc8598f51088a1c043bd853b123626e44dd82bb097626d40318ebf13260c1426e493394de10e452990b31ea21114380877b129624cc15d894d14fe283c53c830b13b5253615d80631dee282a499c0631265252e53189511296254c4a6917f1d1a2522531c2bb14c629fc77b8a7a94c70aec7898a631d1a299a531c2bb1e263bdc7468a6294df2954198870d14dd329e2728ea2994b1c340cb4c958342428a630c3051dd52bce15d89da85eb05dc3fa8af3033905ce0b982f498ab0c5c1a94c018c8641743204b939d2209fa583ca711d663bb24f6c03313d92bc60dc901e86370c6c8d348ed8b8a23b253acd510422351a537d0b31dea143c3b049db82ee12bc4ed43898a2a0e22535c023004e062c34549a7a1e239dc36c48879cee0d6471f48238376334a3a0c507134d164e0908a588aef112c70643fd87fa109c53a43fd94de109453543f3809a0fca124c5872019027604e840f0e8209220b2c3fd02ca096c12a8f35190632dc8d68c0287fb059479a859307fa059412a8cbb02ca096c2f38f551e090ff60b2825b04aa3cd41fe83a50aee320c41181df1c7e01145c94823845a2e9a2d7c4c11d7915de2bb8f3502ca164e12a8c828aef059412a85e70b2616ba1fec16504b6095479a83fd1906077c601436984160da21fec1651e6a0ff4015803304aa320c5d390a3045a16ba1fec16504b6095479a83fd0b36208a1fec16504b6095479a857707fa208a2bbc1f90aee0594715888710121cbc0fc816504aa3cd46418c970446451c5d3488783f215e42de48239906300c64b804b0442428c2d7ccb10d0e32fa2bbc57922450ff60fc836902ca096c12a8ba7180603ac62a43698b360e942bc9123038905960b28ca50aee329c2bc83fd1e6a32042f385930b5e08b41178ba51e1232a472c8f0506d23d322d7ccad0af20e6c71f81df1cea013c0228c010b1231845d283eb1952117401e87b7104632b42d7820b192a0a8c57845af946e3b0451c459582a224fa1b4c80518c2012c1b441659e6a32042f38f091e0a012c8518cad1d121624583403d807a05922bbcf351e9e32022a4c10d0a910da63dc836887fb3cd464085e71e123c140258e3f1e6a32042f38f091e0a012c8518cad0aee3d045d283fd1bd216242ca8ca9194e0da438b88091e9a3c421b4c033074a0da44f6845b07ba04cc00f85ce87fb3cd464085e71e123c140258f41174a318472c8ca71ca616bc1fe88869cb307e479a8c810bce3c24782804b214632b42bb8e590e2e1f0440487311e9a32940a88077074a32a47aac5891d113d360fc8221045e3254654859b074a16f272cc02f1e6a32042f38f091e0a012c8518cad0aee05941d28e5919513d0679a8c81008a08c465490a3195a3cfc1168f109e7f011471f4f3584be09646504ca38402166c02d912495e32bc465145938b263a24794cf091e0933c622e8cf09e47011c8274f1b9ce60712788c6871949)) (q (ReplayFast.packedGroup 6 0x4642dc40698172457c0bb915d06ba230c1cf851712e60fc422a890d00d2207460481210372218222acc2d23810fc605c88fd1eda23ea1cfc2f70172142c1e686a50dba179c1f887c90eb6474209ac32d0d66232c2898707026a3d442c9915f1e0e112c43b88eb11d202e42118c4a865b232c2da80090de60cb4289870708aa05d47a8813508960a4c70686b10df20c2c1cf885b05761f1a1cfc39f0ef621723e3c8fb13b6216a3bdc35d08460e7c6ed836510bd1be6556890110d2244409c82bb108d0cb63838f51026a21ec43c842308960cb2379c5b511b212cc8ae8873119222c40bb8c2d13551ac679780088d0712f430c4673856e22d2333c9050cba242230cc35d002e009c0968dbb08e1039e09080e68be704b423945b591260c8c004c00911750ab61568be48ac723e448889171112246c434407980f223ea294c69517c9147e33a8f470f89131e2888f06898706fc6b244558a460d8422a851322a50f3e05a8380824b14047a5401d823219540924009801200721c0c35d06c2147a004c3cf0012232c43984c30dfe239c8ae8501098e32441c044c78d3a1c247cb817909661c4459381b31125130e26388630a0205e4259835d24723ad4778885f0caa1fc45ea84c30322217408c90dc898f131c3a9451f8a2a45ba263c7f10a02147c26388c88a3f2f540bc835d06c2110c0c980b5208a10142f385151cce2f540bc8191024242d448744c78fe20d7425988df0987399c5ea850102f21a5c84387110d760fac5bb8b8b06922c6225cc5cd0c75118625f851706ba005c013812d08d90f3e00488cb176a007425983cf10f2109c1e088890cea118453e8bc310d5118627e84ff10f6457444243cf803a00241e083cf11ce3e5c44943cf978600221e0c1b9058246fa00ec01d11b10e064858815112d0076004870d003a0d9e0de844b19a5007600481bf06ce00246b2870d002e00742258109012a0afc62a4367801228d46d242ff90be197443142ad9222197448b40798cba23fa004c00900f2230a0b5c65d1a2101e65da82ff02d6123c25f80790a0220d41b3886910be48e479882ac86cf01e43fe87f117aa140441a82bb175e29c444c89b5122101e62958017004e008c00e885100f213ec6a88de9106a21ac420888903ca4244442416b8a560e6c1b3885105760e0433f8529038205ac435438189660d741af8889061217cc2248e7e86cf0d740bc87fd0a021fbc3f887f3106a38a45ea87ed032204641b382bb079e2ebc1c085290ce619fc56b924512210e061ae88a111324934236436790d2149c33f8d990a5204dc724885285ff0d741af836702f20bfc293867f215e11241c084c323f21c046cc85290782138c28786f3026e01ac182846110aa214c15c8bbc88c30aec5838dfb11310e0617f867f02f221841c084bf121a3b4478a868311350e0615d8529175e226a17fc2ff122a33cc43042ff88920d741af84c31ea20f0417f806b057633cc4228dfb122222842878ac486cf220c42884c305762ebc4358ac5036a14441c0836710f51046263808f243645a21e7c35d06be0aec5388121108a1d74847806b20090ab622a835f122e16d443141258a1a2fd43ad88430c3101a6034890c80cf14343fe8eb50fe219545ea809708e5002646188cb0012019c09282ac865b0d747068ddb06ca21fa156c2c906ba159c2aa844b065a1c044118e0d10a221fc15d8411110a199c32e8de31bba0f3c1d082ac8823148c208432d865a0d9e225888922ce213c3b58367110a3ebc383886b1046403c4284367a2ce2124733835d002e009c011801d22fe14245cc91f700f10cb629182c9002e11540138023003a3a3442884b910f62224288813505760c245eb88851d7e062c7658078824b005c0138023003a11841b38707065a049417f910b195224244858903061237d217fc8630a1a147a092c5670592158c38386b10896148c1ae814f024a14448b58a6b05fe18cc0da8cd519b20e8466b432d88c2112c37c84b9065a33cc8f3877b036a228237cc46106ce1c1c225850b079a39640bc851d0a3e06ec2628f01195214ec27286f91222136c48b46f9879a14748b38849230a253444c451f86ba21a443183090cea29bc71691f710bd0d9e230844b02f2148c164851d104638341b384b71f5e144c09a8a6b0d2604941e6850b065a21a47158852865b33cc1968910824b049448544618a460b24380836708233ebc289869f14d50d9e2258e0d10460b241b3841108c2241428882bb1dce2ebc44c446182f23b4478a8909113e06d429f44118ace1554333886310be197417f8dd686cf383425b882302f214741e684230a160d9c43184db10bd0d9e706832d23ce33d40da8898865b142c1b28460824b33cc42e40678012230c43c81790896019c48087011046383442d88fb1e2a3b4447f8faf1129019e1848067037633cc42d4067889625943bd88ff14de23ea004c8c51186232c46c84b100120d9c0bc841111ce12c48e087ef0f9645e406688c70c0e0cb403384b123821fc45ea84fd02f2064c75c803523a21fe43d987f30f6a383c3f78e29084e0e2c18391811d5e392419b9211057204ec1448edd0249019e25891c1084e13f43f787cb22f2033446386070fe22f540bc81930fe61ed47338e0f07160d7400b8027004615742aa801d0cfe147c879830500ce) (ReplayFast.packedGroup 6 0x77c1168687169901460158f4f165900ee0158b2d00e62d3401d822f03c100f638b88131012444c2de403b96b201440158b2d169e2bbc24984891e9e2d541e283a5007a04bc8ee8b5f00762c1201ecb5515f22d2427684df16b6102c1308b3080772bbc0158b2d00e62d347a78b55074a2d2410e845308ba00f452487b7044200ea028cb4915de08740158b2d00e62d34025805103be057c74390a31e9e0884582856d16be2d5459f803d0b360e4c2de407380e600ac596848908a6124c0fe90191ca210ec1e341fd95de01cc5ac802b165a0adc0fe8b0502a2122424b816f09262d541e283a512b101ce577802b165a07f4582820115f201cc112802b03c22cb2039cb3f00b200b45a48219056e2d3c0a880730e52089c2a48b4a844f115c22c8495092e229c14f420180563d5459641fd88a6116411341e783ce2d32023c0470e91076e2ba82010b3616f2028c45300a1075e229845902c64792099c3a5108500ee78d8b3e8057114c5a7802b02662d7a015cb490076097412f8af916b62d3c0158b4d03ae0d1458641d7969e391c229838716aa057c582845d03fa2ada0e9c05903d100ee2bf8b4900761e5c0eb403b83a629745a7802b169a2d841a3845303f208440fd820f07862d6459f8aef21fa2d541518b4b0afa2c3401d8b0483a7114c03bc65d14b100ae0158b4e80a30e6c1d283a716aa47fc5ab402b80ee2bbc0288b0500562cfc22b8453169208340e9822b21fa28e45aa845d10ba2d7a0e9cb5903a62d8422986cb0cd504ce099866a83a71a1c5af407780a22c1415b8453092e1224035821302a205bc4ae81d316be076c22e877716aa1cbc11e8b4900ee2be412e894680ef114c0268385073601da11ecb5f03cf1a1c5ac41d38912014415b849700d605bc5828151042624fc0e9806b08ae114c42e823c82671b2c5b0405188a611640af813300a2079c5aa8af909da137c5ad840b04c639f20f3c45302620adc24b848908b204cc021817103ce0c0c0fec6cd16c1079e1a48b6082bf01245f4412f8da219ba015c02b0ede39cc0af81fd1c9a07a42ce805b16ba09dc581403b88a61164021812e805700ac0fe84530075057e0f382b7092a125c159403b8b0215ec5aa8b5b070e2be40ea825d169100ae662802b006200ec5778b05161a114c22c812f82be04ba439c489239121be6c68c2f04b6356a435d23d187a094c6b44869a47a3612430c86104ba09841298d1290c3218460c82511851218612a825f181d19be2c5866e838f35ac6db8dbd038e30fa42fc7ed1d9e3d8242ec5850cd90ba63bf881085cf0ba417342a18cf60a8242dc3a10aa1215653f88551a32094c686485584ba095c6ac48539622343a428c4ff0966427c80048479d324002422c65d245520961858824908700cc58d481d80662fda40dc03b15811f26183897a8aa300fc2a847c7805a4512073c4a901cd191628688588afb15f43224799895e3a823bdc57919c11d6e12e8ace838f096c0e3436b8b020daa388c25519c5134625784d08d23192460a45e38d5a1a42031c6b300c502c605885e28ce30d7433846f18f321bc20fbce0503ed147628e8eda8df314247f046f386424682358c52b13d5071e2e981c68d2319ec46d44878d02121a093c1270d211a0e28791d88cd3145c8f64667809e04b21b5c03f06d516e60fa82b28b6b258c09089cc8acf1ab44ba456384c6095c6b045559cee3bca2a8c58120a6070a26ac04d070e0ffc844904e898715ec6f340bf806e0fa405f411585ba0454720446184be09845ff43798a2a0de220ac41508c2347c1038d4088c308040fd8d9a882b35546a482111a0508261308c128407118420a8ac704060824690446188c229d410682151a9511866808cff0436341220ac1fb0402299a208c51906010f3e73a8e3f0aa2004412743818af6448219cd1730c750bfe6ce8c4f04c23782156c77f03d10a460a591e280f305746bc40698132034472e400980d2237c156847d119616d4034887302ee01e414882ff00123c2c19c8e2311cd0ce678587fd0fe2399c25988f90d2a1c44475891311de19742fd42ad90e60a442da88cb001201a403c88c31c2604640bb87fd0fde0bfc20887f117aa14040c980b51c462fec06687cb1e16240421383cf0c0e0ce420a8aad09aa0e0415643cfa44e22b445b832d8506299217fc19919860032148c5b500d221cc03c8177065a0f3c14888f510c604e415d86831d6e243a148c079118616d4034887300f20cb41e7800908c207ac2b1829117f20aec17f44618b6a01a403c832d0d060f3e0cc8ced11e50cb646c85b51e0201e62da887300d201e419683ce87e30b040a284c115e10f3e46f817711b21ff43f88bd50a02239c34a88b123a22f940c988c9079e23421cfc6950bd90cb679d8008826b046c38c40798ace01a42aa866909860d748b6887300d2232c656835d22da005c013812f026a216c03c88fb024206fc633413586ba45b409a832d098e199a196c331065a131c00b835d22da009c097885d02423a44633432d86ba45b42638904826b108c0df870d089633d2034c8b1026a0cb400485b5119621cc8ae88c902ee02e40348bb508c2169422a8017004e04bc8af88f3121a218417b812117f901a60348425084623f2034c0b902ee06641ae80690e12003447988e9038212cc5b6881b11de))))) (q (q (q (ReplayFast.packedGroup 6 0x361a015c69d067e045436a86d10b2a1a9c0d98a05061a00ac1288b691b2a2dac2d68ce518de28e41c38390805726740bc82f71d2e02d436886d5067e0b440158b530f4a16b43af8ce50326141c51c46a7822a0bdc2ca8e97068a1a9c1068251041e03dc5e646a78b2a1ec410983490d4d165608a86c70daa0d141a482f70b2a1b1442a820d04af358c12b8c368d8b1b1443ccb6f16e237ca362c20d04ba2bf457d8df28b2b1a7419f899d02f206cc502830d184e158e11f82d10f4621247fe4115868a0d2408a8595061a21e43628563041a1e5e6d0876384c630da362c349068a04542ca8879061a22142b182130d4f03dc5ed4595868a0cfc1a487630d4e3d5c3628889037203dc764879704be08345f7859518f11e5e5e98c6f04261652362c84304c6364a353c33f05ee1a8c362825d0f2e1a9c05285e08d8b364c1318259111238c46ae4115867e21ec08a828f08161b140d9888b041a084c6c98bd304c603dc444488b940a06fc7cb8a3a91131a9c61846c5861a1b142b1487f943e21de28086d3a102064a362c1b903660af449a411585ee21ec36286d30d3a0cfc1a488771a2e21fc1868115110b08342b1c1b31409045643d8349022a158c442825918e219bc0dc81b301ee24d40a88bd8822b38dc5b88114910b30840d980f7140a084c5e5487f90fe045471b87971b2609646ae479784be1e5a43fcb8504be2daa43bc2f7023239ac2058d0b047e21da43dc345069221e243bc17905a61e943af818d04ba098c6bd47b7983634941298d148b5b1b1c17b85ac841334646988877041116b674285ad0f6e193a3d8c34506920bdc5b98d351b0e2dd412887b11ad6075e36a86c71be504560eb811490f31ec46c348779a3234cc69882550bbe343242ecfb5049d210e12e82611a7920ee7388e7690270d2469247b7836604423d8cdbd04be34d23cbc2511ae51d8e6c08db104be34b2205c33f068a1c041a482f7135a26f4205874b132a06bc48e82bd1ce226723a5c69d02fe0c347fe8c49109208fc3b1440b88160c343a4c1b313291d0611281e08e031bfc4e646ef83e23cfa376d15b1ab1045608a84f68d5731b4639825518d51aa6300862320dd1a9e623825f182d1a4e6a2825f04ba314a33fcda1069232f2042c1b9010a05a2338c6710426086469046719b06083c697466f90c2348c6b082571869173e42a90f110d116c62828695057619d441d45ad9bd6173a2c3c3c3135915f62868fca8adb45b47668e4e8a9338244b4453d868e0d1466045338af200e41ab44df8aea085c6f344098a32102224bc02d2319125602c81c5074e00bc2d6449384aa1c4472d828889131404299818c88cb13c427190fe88b305e42868c651f6d111625e90d88597370c1658da2852f07340e7827a8037003c00d4067a0e2019a0ecc0111ffd01be52782b480cf11140ec845902f2019c8fe806f052e13040f387f10e02119214bc69f0e021222037d1fd0e0201ba0cac297056901be033844503b211640bc89571e2a2a5c45f88c323fa1bbc28684f10d26138c54c846517ca1fc43f9865517aa399c0f387b517ea1aec24684bf0232179c54884730ea20d8c5199187097622f44608195152a18f4213838b08860ea40378a928913379475a8a9888cb3bc454c445980ce1aac8388a80888b41c403389be88270afc82f440b9b660d146e14385962a18ec195c5870b0a3af213bc2c106a5089e6f28c7483b31a7c03390711535019e195869f0d56019c19882fd139607641138a210d3e1aac546830715761a4c6e186ed0d521ff2113c4f5065e339a0ecc227036a0762113c0670d3e1aac5468a21060e28844e584450e0225842bb8741156d080615d896082c306c429e4067936a0cc4033822702c226548f3891d04021ec475d8ef11e022722100c33505723e7c4ce4161844e1434033869302c22f543d18e671a86424435c8201029e3ae411ed087021a00d43a58b42840314347339091040224d450e82bb1bbe104c50f42018a1a399c848833100c6479c0e0841312b9058634f86ab06620bf403381610fe21ff433f832b047a0cc403191fb038105863f887fd0f5a19fc353869f0d56138c1958f9f047a018c0b0833504020ae43358a390cba370211ed1fb143d089e03386ab0d4e1a7c34984e3137a284c11e8177044e1d943d68e1b066a255415c920680cf19fc18291fb00cd089e2868bd51cce064435c81190caa19747278a8880cf1aac182867f0d3e0cc417e86a70d26138c11e8307132a287c44788930a1a05e428d923917ca1ff41138a1d0caa1fbc3f887f30dde019c5ea8e6703ce1fb47678465210e1aec24684c1097e070449a8a17162e3d843f28a0507c607c48c38a190b6219c211ec331137a284c54580631c262f940e081190cba0804544422786620c1c4ca8a1f02f248e43fe8cdf143a1fc40e084c103cd080e25e8e5e82c305148ed8161055d08062608e5e83fb09d46a941e78a1a1a4c2718bd51cce064450886b883b313d40ec41d788b2364202fc32900bd057e73d8288825f17441f585f080e7081c7dc4051846e080c517403b80562cb401d823100562cb401d804509da114c26f805116aa01cc57c812f16be057c0eb822d160a365c22e8b5b08160fac553415f80562cb409781e716bd04be22b8453213901ce0158b2d007601148518b5f16b2) (q (ReplayFast.packedGroup 6 0xcf6260823685ff051473881f123c60acc0899028835338fc269808480771c2401d411182ca11bc22e8cbc807700ac17f82bf022200ec0b28f2908c211ba01dc111192200ec17f82bf00ca05e401582f7079e069c05a81a922ea21fa0d4c14f026206a2088cc910076053c01582f70daa1b4436381111c6e475c6f8801f03b221cc86c81a9a1722872088c2ff057e43c436386d10daa324401d814f00560bdc5898853195e1984742811119ca0e1c2058a1c80770bfc37f833d057e01940bc802b05ee0e4451f84110b9e43c40d4803b161e32846408853041e3a145d286010bbb010406541a98d8e1b4436a814f00560bdc71b91d71be2007c0ec81a910e62af486c8ab902421a9c63145cf857e11bc2e783cf034d173e2ef8e310aa718fc31d844922e511be0b28caa882300ac11f816508223ca4230ccbd03be11761288c8e882308fc0a78c9100560bdc36a86d10d8e43c4330885316263a140888ce515720e1c205c121153e094463141118222193c76443918d3a403c1868765196a1e8c168825304aa094486b42ff8056315214fca1d1572205455a41a7834e1184647825d181506a628988731dc9069e64185f51805051e430866e80cb0bdc015829f14260bfc54589bd034e255428090ed0fe22f540a088bb11720c6475182c1028e06a40ba91e30322019408c80850ee9069e17b89bd00560a7c50982ff151614040d38a8521da1fc45ea840b15120e440c881190ee62a0c3a88a31057e0c643848352881704941c8c1751d45069e17b802b053e284c17f8a8b137a140487687f117aa47440ba81a685ff26f43858d7d1cae12f4098895521722a2214fc2f7005626f414f80b501722a14208833f15160e4428090ed0fe22f543fa81190ee62a0c20587090886180417f439185ee00ac4de829f01722a1419f8a8b0dfe2a3c3848390881710842138f27150d0e4654484a90a0e05dc33a90ed0fe21fcc5ea87ed0fea049408c8955242a0b044fd8a3102d22a0c2dd8cf70d1243f4678433f8e1614fa14fc177067e2a2414f8a0915150a7e0bb829e867f45d443b8a8a853f141c36942378a2e3d3c64a8c7a8413145c23941af9ce2013c737411590d621a2015c02b0dfe0d1419f82f7022a06bc0158f4f068a0cfc1a482f71cee07842698e7521e238fc0ef83cf0aa6004c022829f081608240bc839108ba12440a290cf0aaa08da22ed0f103be0e440bc8f391c7e011473b81e109a63d3c157848f0aaa05bc1e28237846e28e415e895c872321ac2e74237846e24fc4ac85bb1aee31fc22e8d5f189908de09086bd0d561a1c63f42099cea154c71f8013053e01141e790f109a628c410482af091e15540b78a8912aa048415e86aa841328c471f804509a607847a78491028a052c867855512aa284c5418a89057a05dc0388fc0835f00ac7a78345067e0bdc7388e33037e06bc4de8a8b0a0243b43f88bd5041212440a481450296199c4aa8a1308e205dc0928a8884130cfc1a281f11ce20acc8f1867b00262b4c74382790b1203c48ce41af86920cfc0df81af0e021d2c3a441af867e0d14738828f0dfe06bc55e81b912be08240d98a1e835f06e417b802b067e0d147388e33051e07c42ee850102f200ac7a786ff067e0bdc5ea87a3032247443fe87ef1d2a06bc34e867505a61b9411f846e835f04642da8aad1572104423941159e9e0cc43598a510b26297c4d68a5b02f23e5c2808a07035e1d844a385170ea61fc45ea8191023211cc719883a80571bfc17b86b3005629442c98a5f135a296c7cb8114833707c4354402b80560d140f886a9046e00ac1a2833f06920bdc34986d50da21b1c0cd83910b2b094412e8c2a84af095c6924237867e0d142ca86c500561b5c11b862704f51b5e0f8802a8d8b165436386d506920bdc43c4391872208da2cac3491b4216541a48763102519be33786c504c63422362cc1104b230822cac595069234946b182590cfd1aa607b82348b2b0bdc2ef802b067e03b47d443918dae17643138ae084131a740bf830d1f0a403a0ebc50121020632015c2f7005628c40dc802b05ee25542ca8a5083370d2417b87b70d262cec59e81d680571bfc1a2834905ee00ac38081790336297c51f81b3144606e40df8963157a14043538ab9057a1aa408c820903264744130825d07222ab2104c517096a04e43ac875d17aa38a476787f11fca056476980cd00d6083c210810304121b4467246a982721fd475990e08d4f12d409c8121024a1d74767815504323de22d6c5a30b990826698820904c2181c60980fb0c7d0e463008d30833706e40df802b0dfe258c55e84b500561bfc3808a5f0366288c47188e7147e05e41a2834905ee0e445598455155a10443008443205a18fc2d0860703363b4c2138aa511da1f6c15e820916ca2d8c6ab86ec8337110c3008501027205e43f787f11c522f540cd8efd019a101c6678e1087231bfc3808a5f02f20e4455691d117aa1fc476980d908522a921c8c3490d5100ae1a4802b1a4a0e444ce81bf036628ec7cb8a0487230d2419f834500560e442d6830d1a5a08645dd80f7067e2cdc59a82f7182e309c0eb88428b5b0d2419f802b072206cc0dc89350b2b0af43d843919a7e0c3408ac1b3140d00ae1a283490d6600ac2c989ad145e296c7cb8a07035e251c25a87530fe619d415e87ed2412) (ReplayFast.packedGroup 6 0x43c09643db85c202c427b42fb8a2216420e8c1cf03a20bea1e7d0a7145d040630d8100871b2fac69d82171ba10d8608380410209038607084370652188c869435f8982058c67443438982114c3f3878286731c2400881b908210b160dc82c520410bde84c90a30db10bae007801901950ad602c859b21810aa67308fb8854f0ce46b8427b8c2609ea109c2131a6a349410c8bc08427084c5f1820d17b5084e1099054853f35c48fa8d8e849f0d7c1b08419001107661178b2e831f35fc61c82611b59062e1af8361001210dc8054153814a3a5c2f086dc822f02942ee40db881626b204ec2f722ad0046127802b00223cda032cd2b1ace09446bf40138a2e1a8433186da802310f4127802b06860afc032801100260bb4151827901e203b48538a2f0fee189c379405587fa29dc539842914d9008e2ea809c8027015428b87090022178c127802b06861b8435280650bee17f430082bf087a06cc0df801304ce0a8c0fa82f10c8e13cc1af841b0011004e370861308a60a0406d80cd01e203b4071800901620a8457584f705d60ad409b8e2714b6281c5fd89ac802301942fb85fd0c02093c1a180550026073c8eb80230022198c30982a90ad500460ec801f0022145c86c8209097e413a009c0650c02015428b843d049e06cc0df802b0dfe004c08b90a7079d045e7648ce48027093c1a1843d036606fc01586ff00260f3c75690a68027015433180650d8617f4127851708a610f40d9802b0c4e062c2fb85fd0c021c2400990a716661a2c27b85cf1bd6158c1ed4065857e093c1a180550a2e10f401587090db21b7433286630d46045c0a990a701f6457c0c7863f0b42176c2e680650ee6173a0a9c153031722bc30941538c7e03d413f4117839e184c31f80f508920a040fa84b880ab093c19880550ec1028e14f8a8880ab093c08b802b031627cc0df81b30dfe1c2479b82b700aa1b6432a82a70b4a0e3202ac24f00563cdc15b8317022e062c4f98131037e169421e81b30dfe028c02a81530ace1954153838d871a105455c8f1f12c510565e789aa871b169486189cc854f265449a8a23143a048484b4153849e10f4098802b037e3cdc18b818b0146015433d84570bee0a9c15b8709071a045c0d986ff08c23a5c57f8df30d9e194c1518ae10c4e18ac311810300d6054c20a81770991054e4f985a5082a1324275815308ba25520a9c8150b6a054c22a44eb93e62ae440a8a88899327cc26489ff102a274a264c91d08bb04e47d34415a19210545024055839e17dc2fe831700aa1172153c317049e00ac79b818b087a06fc35286a10d460a9c2fe80a3039e11768eb80230c8e4544154c1f515c10a9e38486d90bea22aa0c5c709054d045e12781b3037e1bfc08b818a854f3a4c81686010d4241fc33686d88317287c2ef89c8814717f48538b3301ee03b407d915f070e173c13f82790c4e188c8a882a9054e0f2422b84c88027139427784eb09ea2f1c6f990a70146004c0c54117849e06fc0158f3702620adc21e81b306621d8422e80550ace195450f8117139113262648a4e822f2ad478f895e80ab17f401583170dc2215c3528f370e12045c78e82f305320a8c125805501b6184e311800922a1036e32080f5050101562fb87090c4e0a0407880ed01c6036c00480290b7e34a402a445d80561c2436c845d11560a6c2fac18f20fe19b22efca8b157a3d0c4af45cf8042453222ac98508aa261a2b1c43715e9154e2a98207040a2e6a2a9cb95043a307a237cb97183a082c619445d8622184a21ec24f00561c241c689a68673094c622425590de095419c825318850ce66b7825584c20954612424f862e093a14ec01f0027004c065406582622084032424f8e120d441a982f7057e093c19c829d0c7618fc0f0843d01de03cc0a388dd145d10f63848353057e0d4419c82f7049e09fa14ec3390e120d4417b8353057e093c13f870906a21b1c368833905ee0d4c15f824f087a035c07180db04f600240e681f5053a191a21ec45d03ea10f222ec017002a1c241a886c70da20d4c323867b0ca60a8c21ec3390e120d4417b8353057e093c13d43399daa1c241a9835105ee0afc127845d0c3a0ce406b8623001211bc8788601087a154a14ec5690cf60a7401445538c02214c58980cb002a004c323818b08ae2f82237c70906a2117419c82f706a60afc127846f0c8603bc794446f8e120d4422e82f706a60afc12781e102210a7614e865288bb1c241a982bf067209d45178cc1193e024c10381e119ed024e0498cc0879f296c52f89ad14a23e5c50343398e120d4417b8353057e093c13c86230c3a073415182a900120ce41e78111191229421e7c1df0dde03fa19cc6d10d8e0f3a127c24f1c62177c74b8552849f1184082845d089200448eb824f0c2e0ce2230c0ab04de475c2a9824e88bb041407f8449012a0064030824f0c2e0a0220dc43708350f3e329864680cb1f6c5d6403b80562594032840b02f200ec6488709079e24d450f85012102259450f850123a2064c50c80b508b90f3e0158965081600ec38483cf0822257a1e7c06508163e5c1e7445d888640b4300923f03c2069a205c065079e1a74648899502fe0c342b1840a88230b0462a440b879e01946488995061a1c2418b8c48879f1bfc384802b062e273401d827712c50e4608880a5034d))) (q (q (ReplayFast.packedGroup 6 0x1ba00cc773097a0de421f881f0c32143c00c406f82f61eac3d78e290fda140c1c4904b0cea28b200fc1b501ba115c1b6801f0232186c8b88963151e288c25d8b1e803f115c25e881f036a0db421f850f02fa186472783790ee619543058019860a10740378019003e031c06b85e10e8a18a404a436d85761b7c177c3d3126905ee100833481bb10fc1ee852b08b60cc406e839b0ee60db4760817b024e0b1c70583031b52369c1778d2a81bb0cc425e86190a1e05f406e843f0c120c8430e8469080a0c0c14d90df0bf9187628784bd0a46114c86d84450ace46a40c381490329182628784bd02fa1864190860887132b5c34684b713010bbe21682ef06d503761c484f501b9186e28683350f561eb474a8bd51f9e06440bb8a22880b143c25e84690c960bc42798a450fce1012305c3350f561ebc7148e950fda3f3c281904b1445182628785231dae393c03783772082472c0c4419582e61a040ca418983120f5c19245fd887e143c25e904508061f9c2788299025901be28784bd0a46114c727820306f219ec3268e0700dd17de7a78d1c8beb06ec8f840959f5202521e9c50d02ee0c2c5fc86950caa393c08c879485f704a409f40dd8882143c22983d305f603740c384152476152a21dc3291b85020e300843b010637e22f0c4431c890ec629286810761020e1eb877306da10ec09480828bb70f342ed432f8652037c7d48f7123d506ae197862101be06aa2efce71232e436a0b9c6af02e615aa2eec009086e093a26bc613172506363a987f117aa1fbc3e584b50a021c6c0c8818d106e01ac26b80b509063f9c4b38a1a8bb7108c7fa42f582560de209ac7f505ea2f5423b81348b6f1abc4fb437586ea11c22d2c37308e100763b9801d1d8109e60e681cf04f116465478fb7157d118e28384628ac7112c411454980121c8a0a1cd29028515061418a5c8a5f023490d42d785ae0b6c157450b8a920632178c30305e105c6304860b0ffd050e1b28dc680f7050c03d817089df367c50c44d18a0e1af473184d089933bfc51644b98652339a251c1cd039608d2231cbf112d10c9e8498462830b06141938f5288c3172c558443d85a2094c0c944199b860ccc6d743cf8fee0f3a0d5c6f70dea128c0d543c1992e32ec1058ba686e30b4c187c25b1d1106b6359859280db16dc0364085810a48344ae8ab9035a0c3c15d867513722872187c0851f5e02140ad81ad06e22634187898a86e310f40d6c011152d02160428419078200441b88461035a0c8c4b5446187820c8c0428419087b10f45444447a00241e4322443d99e62ae21b8c98906460dc2042c3c100222b6c28090ed0fe22f54042814b06523d4c0c28ac309de294a20cc9b5078300440e0800d14390e7e190808d08620b0c0f8848f1ce208d420c921a86e32b2c6798ae4862b052c67380df0d6a0dc4301430f92d60c248b3884917aa1e8c21e423d86e2152a008c9c7002208f433e8a1d067212e45538011062a05dc1878ab7073e296218ac01106ce2ad2189c2c1234908f60088bc300221174544801106ce08f4371831308c22b8a189c3131f2e2872189ca290cea132211ec0110372111c11e8ae715ca36d475a423d878200420d2c2c120ad00464e3895d0a5e1c34008823d030a0c540db81a50922112c2a0423d80220c4c297870d09722a9c28581bf08960d4c2a082b7094e287452c8177027202e40c987590eba38a476790251fc90046008823d0a5e06dc3868ca71dcd08f62b1893912d6262c297870d20e608f44c645638b4a16442b145a58a5e3c1c27187051571164650e88171511158e56691b5145514be4e3801112ba2adc55a87530fe212e455384d914b113c627884f305e113667338bd509b113be0bc91d089d736b412f8d2a897312e451a81bf097113269128e1c847b0c347fe88f110921d6441c87a3047912e61ee80851569102e16083191c0a102a042c085138d028e18b9104810b115c04280a30a0220d455c40a381462a5a230cae71f2e28aa22ec2c10055115e03387d8814741c4042852b0a020b2464880a288ab1fbc3f887a117aa10f6733823c835b14044bc88351319021604289c6819f066c4554085810a2a22015c3170e123cdc0158352810b033c04281ad14390f560f891971ce2023414c86b707aa486a059c0c707ae062406b80b2883717e46754085810a033c54b843d1e16106a21eca97087a0b0c0f89197011a08d4316804f243510f61e1832d1471106e55c8e23156d02160678aa7010a19f450e408585820c440dc81771c0a1404221841d00121ff43f88bd50326064405a8119020a021409f87228833013c4be430f837219ac0bb850107822b9c3fe8db50fe232fc53d8bd51cce14bc0c940cf938e2a24067830f064614ac0e08ab7152e018c50e430f8646033c4ae8f2f152e2ae474f8a1c819f033c54441358fe226aa067ce9d12ba2a9c20c87530fe22f543f78e290662233c4668a1d1ef63f9420d8ab9061e487c3d38625155e034406787f5023e04d220dc7530fde38a450e8fe5019a05dc55b87f11cce2f5474a85010d2a400430386bb0326179c05a8443106510665538857151110560638f88882332cc6c741a3836a3b9c22584e50a8212440d143678e1a0d9a205c1b1098a254441e8043220d08f66a18fb7047a2fd2086c10d0cbd0ff62878f06821f) (ReplayFast.packedGroup 6 0x22e040808b00de0cc4502832d0b0d022e7858081144201bc004833114461c3c693808b06660c0c6c7408b80de1ff43f78e950fe2399c33a87f30fda12cc045868e815b023490b406f81ca01bc056830b02ee19d402f800902c20adc46a80e915161a74405817b14c603343d1828f03e20b4430f823f0cf609f4046823b046a162430940e980be058415b806f015a03941cf808d01d2130411b914282c301bc0b080ac81cb02b4037800901ca058618581770cea002473c8335232618541e884cb0d361a643d587ad08ee04ec09e8ee323162f5433b8599032615c401a809911ae234c7e140e98216002455d40e5857228ea056c0810012287a045c5b3088d0206774805e80df115c0048abc80bf0024198805f0382290449a40698886180431e405f80be037c034832300de14041968835128212e419491eb109a3ea2037c32301be017c004896d02f21a748b3830910921e8c168823f065247ac7d2894280d3017c1918009129e2524280883480bf017c0048069065a12e427a81830fb20c8c197894480d326d44c7405f936a254a00ccadf01c9003e2dd83a880130024007833100323c04042806f06162bcc03485070d66164c02f895480df01a40078331003200247808085033202045798c6100dd020637e896280d300243598593001e0cc400c85131e020214034830b15e6141c0bb87071f02123c248808112b6474405c87591f061ba48c582830642181c0668fa9127d020635283311eb219541e882b71056049a034c08100120cc400c8f0100d10206007833100323c04787808480d33ef44b1405f861605dc34e817b12962f543d1843c8033006450780088033006403480091ea2285a00cc01900be01a400485130e0e3e042478491010205e4679869d22ce0c247898849056e0ae43d18931059e0a3c8a7408180d2284a00cc00f010a01a400486b30b26006404080b90a16048449a408180d2286200cc0090e0e1a94007808500d23d6449a8655003101a67d7800880bf0024383844b0a72123c79880091f5e288a00cc50707b5002600c800902160cc4780830b001e021457989608013002477f8a20801301a400c800900be02048b88df48103003c50e405f803201a4004805f05720adc0a284c50a1a003c1908e05143a12b432e81370f8a046441c884102de3a543ef900108be181c1b1813f098a19ac4498a050ace10c470a808101161a0427780290a2210fc91380ad0805017e0078f2b143900262628019001e06c43c2832909ba45f40b0853b01d218c4004829700be0adc7958f13151104de256865d064d01a6007808512363bfc49a4019803207ac129401984a606640348019075e0aec9068136875f0064906899084a7483400c84c883d706ec520406983d62afc00cc33107a63c041ec83d3075e483425681770cba2fcc08e81230a42066448d850710ca219c4b880190d2e42b474184db08b220e442083cb1c521e843ef91b3133e0b4422f898704a60f8403443d987a60cc478083af03d60f621e9d20d07a6101420b8a2287a70ebc77f83d2882f442c55683af082e21043ef8ea7108a04647d58aa4882f19742c84405880a1e145114405875e056c1e943db82420aec1ed44038836100a1edce03090a404a1ecc91b12c50f4e49e891b14590ebe906800f15710e663528c4518361b44629825907b630aa1caca831e262a92007ca79001e47c21c5c59d0c1d07fe0ff86508713093c1ca4379818e17821b9c56f16890db62698554817f098c05f420b84162c8a19fc03109bd0c6e1f5853285eb06fc19f42f18a0e1e62177c0330ef5080e2ba875a840300444f0419f89820bd2085c6950a1a0c2c7e788491cce1aec100852102ee19d46fb847d0e3a0f8c375884f0ed6067c5ea8191006a098404c8e8f021637d43a34027804e2f72100c50d1c41079e1608d4c817f026405f41958aea328a0c3c58b0ac105f6381831a82f70c3423f413795a22ebc51640dd88ae288a007c5f5001d035e30983af09ad025635791510bc9007e5468cf3157d003e22b800f003e080404a80d719e62a3206bc457001e007c55f4095a466264200fc1b506da007c03786750d2a45c473c406f951e479c511401992e20c1c49e400f88ae003c10081b500322afc51084bb02ee477c18586551b723ac200cc961001f006428784bd02fa186422b852308a60cc40da857706da14dc007865522da393c86d84450ace04640c381490c360c140ca832b162a0dcc178863d0c0e188c03783d32002286450b87cf143501be5568aa51566288c463817703ce1f32007c1b508ae003c08c857d10521d3c1ec801f85de258a007c457036a0db43058305066215dc29b80190a1e12f40be86191c9e080c356864d001e12ec28f8a23155a0bc427991b31566007c56f86b50a95007e1e6850f097a33a43418aa502060e2c21180cd082e1da47f2400f9c9e143c101864d0d5a115c0da836d0c160c1419884bd02fa18640078adf0d6a152c178400f9c9e143c10186490c9a1ab48208457036a0db43058305066215dc29b8019097a148c2298ce90ece1a0c00782f1020605d406680e30732129409b801f07a6147c25b8936803f2ab44c3893d13061db42ed401988ae03740da801f0402006408c8abf0cea3c4c30a830b1449006600f820108ae06d425e850f02fa393c3b980190caa)) (q (ReplayFast.packedGroup 6 0x27604e8dd302a633e202fc157021603a4037800918ee048402f857706722a6202fc00900be2a5a03bcc4500ee477471340779ba61b64131807682af042c00487070e122a6209dc12d148a474a085c10b00de04ec074805f003e0ff455e8157143e46d40b48a8a82af06cc0b08350821704ec074806f029e002454c85770262042c54b413b81d201bc00f8157157a2aec286813b1c6a2ad209dc01f00de03a40ab8abb157a1a540c081190a1a05d433a8a1f1e8a05dc09c882d151617b40c8830515521d7409d8ecf056e43820c0c01f00de03a40ab8abb157a1a540048a990cea05d450f8177027246d42f68df715162aa4182813b0ee60afc8db4175803e01bc07481570012324454c416180120c7454c415b8092010c91a41578e1a053c004815700122a7454d86950a1a22fc461814f097619d47638a1502ee04e42f691f31bee2a4c182861d0caa1ae441c883f1c523a543f68fe5200241840668607244e049a0abc131152e0484335822681d301bc0a7801f0012055c01d8a9905f2144c38380e902622a5c25785070242056c50a8ef502ee04e4548819108c61d745498ecf0fba11040aa82f1074631f2074c03b05f21a9428985230012114c0cb8e0d097a17dc6ba8ef501f6207c21a8a93017203a20abc06f0606055c0088507024205d40b08303002204840a78131037e31a20bac06f0606055c00881210a0e021c0b0cabd026e2aea0abc01f06020c0c0378157157a05840b4cabb0d2a287c0bb85ed155204e4188867502760adc15f8481236d05861808e9d0605055e1fe8302827704e40bb8abb0a1a053c25d8675027604640c887590eba38a474a8ecf1fca40047bc80cd0c0e489c8dd413b8a2a1dcc5508f5f1476465c738829b1cbd021e386830280fb0814683406f803e01f4037895f0372021c18980b380760c02043c06f00fa257c0dc831300de01f44af801f00762aec28680870166274416284c1023204dc00840b380fa01bc4af867d003e00ec4fd8aa1096e021c33a82c115761a542868a1f02ee06e451d85bb1a22489477780b3023204ec554404f9e7e38fc027816882870c64745413ba1de3c8475240b386220b0470281450372244c0598bbe81bb1a042dc406f80de01f6043801f01ba01f42898d7d0e1600ec17a83fd12b6004477a814312b101f603e836702ee258434a84c70bda256a03ec13b0e1635f449a803b00f904ee1b383fd0276055c0088d6512c2256c4ac86f9105e21120abca35027706dc49a40dd81ba3c0401340dd804e131409d80dd1e1904ee2fa8009060637943358cdd01bb06c406e40e9873215b2046c2db1ce1021e55e896300120d9c54e4077a14a34ea00fc01f00ee297c8da8a5102ee296c2c986950a1a0024529814f097619d478a80110a1e12f40438a2f08d603a452a4087857e02340f88655192a01442d98d1080ef296c0d680870276251c0de8def0022141c52e843900ee12ac64d83268277021c1b38962824b0b6416e82ae803f007c0d68a5a80bf053c092401f803e021c02f8a5a824b0044098810b824231da02fc05f1442288c28683fd1c6a0042074c70d1de9017e02f80110242053c09881b70e1a31a206ec0091429021e0048a528103002454e401f803e020422e801f035a01ba040c01f035a257a03ec1b719bd007e0048a53003e253c506867d0602079a00fc947140e00245298785003d01be0048a9880bf06dc65240278012255a00fc1bd0582051418c840b1952009a00cc23117d5002600c800900be053c19881990382003200cc45700de017c15d807d0032377c8b88a2280331ff43fc87b30fe2399c5ea850100be0aec19d84b902ea13cc0c980b50102098405c801919e6191454283ad003d006625c8183065e0062040c05f14a233cc52f407d80de1ff43f987ed00be12ec15d814f00120cc419181c1111e224c5118a070cea418419691890caa28142d9818d02320484042845319de1a9428b82091d863d3c24584bf2072021c03e903b0a960fcc0d3406f88ae01bc02f800901022af2037c00900dd023619085de811719940ab40198ffa1fc45ea833100be053c25c81750a020c8c0c88119024a021447188e703021394194814b05760b1c51f82910ea207cc00c8394810333cc545401f80be0c8c00f406f8646287a02fc06f0ffa1fcc3da87f117aa1fbc71485010966017c040808b1f2e460483e8eb91c92267c15c8035023204ec09e8457013223944708a3f0e321c5470a80ad0e7e1cac55285b301a61f1c534408b821601bc045808101ba05dc3fe87ef1c52017c7cf8a8f06160674241918b019a1fcc3da87f11c1e2f542808e130326046405a80e91c2a2a24541808d0e9a3844542410b80de022c04080dd00be3e7c4138a8e81bb28c415c87fd0ff21ecc22b8f77151d0206045806f0ffa1fbc74a80811426459c06e408b8216017c04582c303e2465c1cf808d046e08d2045c10b1e5e022c0bb806f0ffa1fc45ea87ef0a02017c1988587065a474470981931152229451f8a37023202d4185918b0a32110c3008379027e0334781810282173c2c02f81610586022c1908e0503d6042c46f80e483d70b0c1908e0511ce03920b0c08b00de07ac785816083d7042c1859231147a150477d416180de28fc1968a5e81d31304297408b8102224c447805f01160396161832107a9) (ReplayFast.packedGroup 6 0x389c0e1877703a902ee5f580f501760e6c69d8d8f01b237441e4804d01de3e3414f40ef841e00c4077833e81b302ec6e78d8f1a76083c0118199053e173c14e82eb1b4a0294014804d215e03644d18425134906661138d3a81df1ddc397825281770e6c6c78d3b041e00c403780ef188a389c0cc8dc7076a37442ba8203035a1ddc39b80ba81df363c69d820f006203bc62e91470e521cac3988e730ee21fac31a8dd10aea0cfc0399133046a0a7a07acbeb01ea373c0ce8e27188a363c69d820f03ce070c3c9828883cf008c21489b0833b03d46e78beb0046060c4f486b120ea03d46e78beb0306008c4f486b11b1e34ec10789a100de189c4d7829f10323a5a07acbeb1b1e34ec018806f01ea311471381571ba207f410141578c6a01ba07ac18d01de317431a82371ba101be0f38c451ba6363c130806f1b9e0fa44d8406f80de01fc5f5406f8842079c6228dd31b1e0984131806f073606746e383b51ba2087407a81bd18b901be0f38c451ba601bc0ab4263988a00b46e98d8f04c234ec1078d7903fb1ddc39c880718ba03d607a8cde83cf06046c78dd317d6079c7008d7103fa374410e8493013907f60f3804b03fa07e45f641fd9ba6363c5f581e71c0235c4166817b1b9e124c62e863f04ea354c02c81fd05120e6c3c8878d0e5a392c03a80030f35079e5f58d8f1ba634ec018820f04be0e043bb87170e5e05ec0f3839b04a7451c04e424984ea3172017c02f1aa5090e6c78d71053e446a120d1350006379a11fd09b0ede392c2a280eb18b908ee5f58dc718ae00cc2b99147217e44ca11bcd3b0aea2fac02b8d8f041e00c46e38c57228e1e2c3948731053e39cc3f58073226608d66a982691ba9089e10785cb145d07f672981831b8e00cc88882ee83db1c9c0f6838a83d7099c6a941e79ba6373c1778dc70492190a0e1c02d0e7202ea0dec02d100e48048a340bb8e5e02ec0038074836f37540b48d708367080c10887790fd644cc0d8c62b1ba900e601c83e720b603120d6c21d0e261cb48998075228e37540d5c059034b07f462e419d807209841f5831b1c8603120cccc451b1e00e469d8e27041e070c3c58777000e45020cbc26f1ba906466b8809b226905ae69d81c3040607e40fd8dd11aa6160c914407f81fa337a037cdcf005a09842bc83eb018a1cdc39d87bb0e4a27b40978dd10c5e375202fc21d168235c401683a50ae644cc15a88091aa61cbc5b3802f84ce3172011c06f0046220c4fa8881005e363c02f816b012201fc04480eb1352152c0c8914b1a7608446e885c50c4e1bc20c8c4491b9e374c55883e50706371a0b5c05f0892363c01780231102220c5f5816b0322172c8578641070e163426a85d7071e004e2b580130c0906464d4914b041e34ea0b5cbeb00be11246e78d8f005e008c4fa8dd308c22ac41f289a91b8e083c02683b90766301c69d405f805e008c44089f513de017c07c80eb0082373c4fc816b209e371c1d08dd10c4e0a741c4416b9b9e374c32183e502d506362c6900c80bf2fac017802313de017c0c1c3a7074637440b5c2491b8d027662e80ed19bd017e0bd8dce805f00bc622802313ea11246e783e71b8e26dc7a78e26805f3114011802f1b1e05ac4db404787d20f9c6e98f231b8d00be01189ef188a2fac4db8d8f1c4e09847298dd31b8e315c1d18dd10c6a373a011c06f0592112c2b18e0d1b9e017c77a90b3008e03dc0768d8f17d6317402b893318ee00bc6b882f3004637541398d53040a12542498dd10c4e374a017c05f2166011c07b8beb089638342b1893318ee00bc0768c5d1b1e0e6c0528e01019634ec026820f1b8e451c40d872a808f017c85981bf0736112c6e78e0d188a027404880f1008e363c62e842d13ba268c04c87d305061cd4060409d988a017c7a8844b00de0b245f5802d1b1e040c0c18d71054e026c05d809d0e65060e137863f0c8209340bac5830c09017e0ba8beb0302112c706817517d63fcc6e38dcf188a017c4f483a11ba226c41188e2682eb112c6e78e0d02ea31148158dc7074627020bac44b1b9e38340ba805f13d20e9c1d18dd11b8e171c1bf418181ee337a0bdc0fb19bd05d6411805f13d2249403889a282d7389c13080452132374a023c16b07ce374c0238dc682d70fa41f58dcf076e371a02fce0d00be373a0b4c26f18b905867398e4b211a09041218c5d000e151c2ea81ef03fa37520abce531b8d054e7a78dc6813b392c29a407781ee389a02fc3e907ce017a037c06f013a27540378cdf0366278c0d580768263445c6a9409d836a337a03bca01061210ea037c077132a02742b1857716fa2e04906806f015a04c448f919113b104c60bf91e7124a24bc49389290d3a05ec1e6887c815b46cc0718623100213842468f8080df273c0378920813b265403b89e313aa0c1c0bf88811106479c495814523fa280434e841f0cea05ec789828f10161e8c15b82b9019a0b444d4823f015a07c48a785c704fa185c150407799be06fc8388a0113aa26647dd8139034a24aa00cc20703f608146e880191a7501be8da89e680bf374c90e8dc68093395489a401f8cea1a540b5401b8012007c037814f01d2042c359815717062dfc02f81310036208422d85170aee2a6446c80771d9201241ee841505ee29140898d3b1b4602741ff864f1b8e1b0c01f87bd1bad)))) (q (q (q (ReplayFast.packedGroup 6 0x88c2b983a11aa6166c000c5bd1006201473987b903de00041ab4023805e00b46e78003002634ec01b8dd10046389c14f826904de0ffc6a98c5d1b8e0e840ca40239a76363c01b8dd1042200b46e7800300260f7401140378006189c017c02d1b9e000c0058013049e00bc01b82310c8100de6ea8d8f07ba2dfc5c18d3b1c4e0a7c1ff8dc7007e160401b8dd104220e840378356806f10041fa8e9705ce00dc0758280806f160c0e7806104ce00da017c02d005e1904118800a805f00b46e780031b1e004c1ee8d3b005e37441088023804631141ff885b1b8d00be69d8d8f1baa00bc62e80391996354a01ccd8f1a7600bc62e80030b06375401c824304fe08341528dae8073002c03081cd1baa363c62e802d1b9e103c127800300260f741328dc3006e311404c80c10e661ce439e87e90f260354308830b051500de0208e970a961bc2017cd8f1baa000c005801307ba00bc6a981fb006e31141ff80391b8e08fc6b84037806e011a01cca2f04d608cc01c402f9baa002c00983dd04ce35c40758c45006e026c02480c28007000c321802d8886004a001c00b0462000a011c0371c4a080a001cdd31b1e004c69d825f0af60f740118d5303f600b46ea802f18ba09bc6b885d30be220344088e4b1c721e6c00184c2805f1b9c1448e81222500b60fd825f0af62d1440688111ce638e489680010985008e6e98d8f1a76097c2bd801307ba008c13a826918ba35c42e98e2f0e21008e31f8dd31b1e34ec00983dd004631140168d53005e37441088e3b0ba2174c6ea82691ae100b601b8d8f04be15ec00983dd03f6130c3b787770ef2392c39c8725174200b2017c00b1a7600dc6c7825f0af6004c1ee822b145e08346d782a50546370c6d181dd0ede1ddc3bc8e4b0e721c943df802d900e2d140db402381f2002e6c7801307ba2fac011802f00fe00f46e7800b188a0a9c02f8dd1043a0e9c0168c5d04ce125c6a9402d805a02645b392010179017e5f580131b1e008c017807f007a373c0058c45005a0a9c1ee87411aa60164102805f1baa09bc62e8099017a0ab439b405f840a0164009800b188a00b41ee87270efa1e0473987350e5e1e3405e8b51051a02641d18c5d1b8e09ac71e822f0831002e1ee83ff2296371c0fc8033074602446e88573103a0ad46a982211b5e002c0a890a518ed00f60d8801307f631141fb8dc700be00f203fc02f00462fac6c7801307ba01fc6e780a7188a00b406287370e661dfc3968e4b017603646e8821d074e2d440de81aa81b300bc009802317d601fc0538c45005a0f7406287370efe1ccc7258627017731145f58d8f1baa1c9c6a9819104ce040a053cbeb00fe373c00983dd07fe452c6e383a301220f244d74091806607e41128d5300b201d4394872b1ce61ee41ab854303dd01fe00983dd07ee0fec6e38c450066031439b87bb13da00f631a8dd0805f008c5f58d8f00260f746e9802f188a00b413080c50e6e1ccc39d877f1c961c945d08d71007a18fc6228261005a004c1ee80c50e761c9439987370efe392c5d08d71222609a46a98205226205a201ec3dd04c200f46ea826f18ba015c1348d53040a07a201ecb450e4e0dcc2bc8d531ba2371c2d38225076a32e2017cdd300462fac6c7803d059a02446e7802f04d2354c7aa8dd1038a4464105402f97d602446e7801307ba37542e8807f1c7a07e40538dd10ade0e9c8998803101239cc3ea872719a200ba053c1f903b208946a9872703da39cc207878d18ba0a34135841881232fac00983dd07f2371c03f8dd504d2354c0998f551ba101fe6e3857917d6004c1ee8f551ba2087462b89ed00df0e4c899403d807a190c7aa8022807b374c0118beb1b1e004c1ee83f91b8e15e47aa8dd1043a315c01e89ec8073363c20c834f14a5008e5f58d8f00260f7469d8031041e008c01c8c451c4e011e0af80c48073363c69d820f00620f741fd83ff1b9e371c2c083a30aa20d5c14f87c10e62451c03a8c5d00b207aa011c01307ba363c6e98d3b0af6097c5f58031041e130c3bc8725168a37543b78e4b1ce600e462e80570e22008c6b840399a76363c12f8beb041e00c4261876f1ce609d40e98d52804709a40f48d528027004c03780230b1e011401c809103c500e60538c4500fe373c01c8dd10046004c72980471b8e0e844f4407f80fe004a01cc0230462004a011cd8f002601bc69d80231b9e029c6228e27006e00e46e383831e4637441cd8203042242ec3bb87791baa1ce43f5880703b6069201ccd3b006e01bc2c083e7007203141cd87371c7205aa053c1810025008e69d8d8f002601bc07c8c4500460e6c1de8dd10aea06ca011cd3b002601bc07c8c45006e389c6c78f231b8e05ac3bb8739100e03cc62e401397d601bc0118d8f0176029c62280d91b9e03d40ab83c906ba406425f8e69078e0e3c00980ef0bb20a9a0abcbeb0176029c62280d91b9e03d403785cb21e103d67298dc707ce0e8c4f440d997d6363c05d80a7188a055c6e8806f0c56375402f8152814f02ec6c78beb00de3804025914b1ae236947f68c5d014e05ec6e780d90792135480c838f0026175c32040138b1e072c00940ef936210944d940d98c4e08946ea8d530baa103c0f640a78176012c06580a717d6008c0bd8dcf030627a48d986b08177363c5f58d3b041e03d41cd80bb188a) (ReplayFast.packedGroup 6 0xa00cc69702f21f92001c05f0032036c00c83fd0032009c01989cd037e000c4e5401980663bfc00c8513052627344df8675005a26548c98139123900660198eff007e15dc00c852b007a008a00cc019001a011200cc1bb003200ba01fc07300b1000e19882010cba00fc34a8b99000620e415b8e951c3e3fea011c92113ce008c10040739e0201ca02cc05913c901be02f8920805b002411c40278066009c262881e804f00b4019853f037e009c48e802d806614fc0df802d05f200cc2958f1701d100b6019853f037e0be4019802d103e123c29f81b5037e26fc3528755132a01bc32a8f5880df477c4e6402d806614fc0df82fd103e123c0da84411c1a14ac01687550033006404289c6803300644e685b1137d00b60378f17005901ce5138009133501be04289fc805b00b40118adc80c3288409b8a2280bf14ac00d403f8a0a00fa02cc02d1259014e8d18e7080932e9c65d82171905011e4b7830d127500f678089968047008c01e8121137d01160048994807f1424553403d895a1974282832680671c1c04340318e0e00244e5402f80122472016c2bb0012280c4cd81392405008e08589e4803f16ec00f40198cba1342001c5050cba12b47a44001805a2fac00080090006363c0178019041e087469d8dd12296169c3138635188a37546e7802318ba099c6b882a70baa1e1c88640238b1e002402b8099081e034c3a1873d0fae1e3414580b908560e6c2e64019805a006462e82751baa363c00080090006099c1388d71069e2d0414682a3188a1e3426782cb053e058200cc02f1b1e2fac0008009000600cc6ea828d0f221e3471c872d0e7a008c6e8823b120e38f469d8031067e451c02280188047015c00185830c6a373c207802301a60e6c1d180991b8e31141ff900c8067015c0008009000618ac3138dcf1ba20e9c011872f0f260a32017c02d005e2fac01e803f1ba100be0fc8d8f005a2fac0008009000631740198dd1005e3754320823b07ee0a343c88e390e5a014c69d80310406451c622804587360632017cc5d005e00ce0fc80030c4e00cc6ea4041827212d47ed403f9b1e0874000800904ce09c4146834f0f22088471c8d3b053e0cfa017cd8f1ba20874000800904d200bc14f8d3b02ba0cfa01ec02d045209c41a74033844a08a41a78265048500b66a98beb000200246c782050066354c5f58d8f007e37442cd820500b20004004800305523174016803c807f081400080090006189c019c0331ba900f673281ee805b09bc14f84cf054d008e0018b5100ea3114018914b1a7500665f58c451c4e2d9c71e8c56800b123c1c24003800607c4001800504d2374c0118dd51b1e00040048e3d1b8e00642bc8261025e3a041454023804607c400140239a76374c6c7825f000a000c51780471a76363c134820f17d609941a880fd0c7d00160018023000a07e40168221069e01841388c5c805b00140fc8dd31ae2000400480031a7609642bd8d8f007a00b46ea403d850e1e443c68e391c960902016c1f900c20922002c2cd000a35c40018d8f1ba60004004802d04ea31743c38710805b38f46e38dd30c762cbc4078c44800b008c6e98d710ba6000c69d82590af6363c517820d1b5e0c5c1518da305960012011c00100120b34529401983be3112009c0231b1635fc10f8bd0800f004c68d8bd1042e362a001c01903f200046e98d530012017c6c7800700063114130802d1ba200f462e8041007e01ba016cdd31b1e31140fc802d18ba01041178c228083374c6c78c4504c2000400480791a7500b61308001001207e402d80488007363c00080091aa6374c0fc80031ba2010462e804501d600b2022c1f91aa6363c6e8804118ba097c0758d3b17d60da40a940418002002415440039ba6363c0fc804118ba000c69d804517d608cc6114003845e000a003cd8f000200246e9801903f235c416685d3000e311445990a8800f0b346b88d8f1aa6374c00c85d3000200240fc828700821e443c6878f18ba38e43bf8e4b0ff603ac050824517d6001c1c081ef1a76444c02583dd019501be88b8c5d00020024016c02d17d501866c780010012374c6b882cd0ba60a1202fc0010012374c6c7805f188a0984529405f8032363c6a98041013901261d58286808f374c6c78001001234ec12f8a52808b097c0008009005b00b40cb4041800200240fc805b07560a3201fc22d184500ce73087268033354c6c78dd3003237443218207006603e46228261145d00f673280728067363c00c8dd1040e374c2b7864317d600f455884431ca6371c62b8032807b374c6c78d3b04be28ba00cc0191ba6363c517826104be31145978d3a803300646c7403380660ad201cc4e5204d00be1118221005d00de28a832a805f44541a7402d9cca1c9a011c02317ce08646d54023843a086c5ef401380262ee410e8d36802708441078be68017321c12f8cda800703b41aa400180260f746c7800b000600b46e7802f004601142c780371ba200e40f181f9044608b46a980011b8e0ffc153826f18ba01cc739878d051a09b420c40018b3615cc1d080008073363c0168dcf006e3744011802f0006002c00983dd0072311401e8d710136030439987391c961e4c29a8289040e086c6a98daf04e60a8c165403d8b1e011413781e318ba088c098403987ba0ffc8a58dc703f2)) (q (ReplayFast.packedGroup 6 0x26e0a284c121ea0bec027816d0232026a055c1451c0a062c1258bbe8137026c05a81d681370c441a98e05034e18dc02ec05d020901ee18886b3069a145403d8887006f0c441a98453006e122c2478491239a049416b80df05be026a01bc51508860c447028619006e05340a484150212041470c805c806f186428a84430622381422989931cbe056c0968a4502260abc24d86810b6e106c01b8111014218f203dc4431c0a1acc0a284c121ea0bec03d804f122600a420a81050156214a073c695004d038e35990410caa447c00e8529147d022604483c481bf0d2416b811081a3468c06840dba1e2193c03c40d986a6021c07b821281a71fd450340d186b217ca029cf4f00a606bc23840b7811a044203bcf3f00ed028616d8f3c8137193c4294087810e0d3a04cc12b2445006e00d89c8812f1b242d7407da1b2436c0a482ae80db03a44e4405d81c6152202dc9cd01022af202bc4c11c7a06848de85ae8093272c00f8aba8087010c4de403d807a010e27f89cd102a265201fc6ff003500f60398a02803b012400e8ba3043a323201ac03d006a317c03e403d806a2f040fd8bc8806b2f6c62f8d248067211c3fe4023808604ea00ec0490422083c5d84019840a3272007c4b502721d5c1f64005801e001406c400f801e0014838801c801f2a34002c0330d2e008c00280810a02146c2598eb5004e3bc401f865b0cae28642f487ef0fe21fcc08c8bd50f6a421c01a80b707d60f8c1f4801908f200f449a89fb058a285c0078a04807b114423d847908fa2244446803d140a3bc43f787cb20e2288c5058851060a181c7d480cd01c643a201ec2bd0a5a01b45e2403381b6008e0198023003e0b04259803f023206e4777403380463e5434b8177000a007c229850120e212cc7788eb5004e2ab401f80330fde196c32b89630bce17a41828e2920f6047c08d8fe5016e0f8c1f583e9019a411c23d803d156614941b78623086e040487b84a1093e3ea45cf8b86807b033447288e101a214747e186070b323ea45e282bd147d008e0118ef10fe22f5401e4023a0e22a3c3fe87ef1c5225547f280cd1ef60c1409c87f31d9e1fb474a84b3003e140433a90010c0e3ea451882bd0ea21f440ac868d0d1e2a0c08c806b043a195410b8023005a3dcc0f188a2808f0d2c000401d9f2e2afa002c01d008e001201ec1b9007a007a023c01f037212cc4d587f117aa00f61608eaa803b036c00f8005096614044d587f117aa06e416080971ddd00160028a8d000a007406d801f007a41c4547403d8ffa1fbc7148fe5019a3dec18281391d2a1fcc33a90010c0e3ea451882bd10be1204541401d92aa001600f801d007a3e5c46f8005157d00f606c801d808e1d4c3f98ecf0fe2399c5ea87ef0f4238a475d817909660f74280851b0d2e3ad483d803f007a009c32d8657006a046c00e8f9702723f94187809905a6072414a879d0f3e1c7c39c87210f522b24068805700ba016c30885eb02b2153434286870b3d007600f84b3008e00fc08c85151d6a195423983770d2e009c2f3907b016a21d4217811b0cae196c28d87530fde140401e801d07ba020404d81c9052a1e7c4478a17143605f42138a2302e22142023c01f010202840238863000a2642050c4b307ba007c22d869713563ad401f80270fe2195c5ea9087006a1a5c3f88e6717aa1fbc3d08179061e0434169409b82f214043fe87f117aa064c73387ef0f421a5c1b8802680c30d240094059862209da00fc339002201846f687f117aa05dc00f85011e760c4404d81b9028a0b041a687f50326046405a82c5205206a416b885314ba016452f409b813616d465b8abe813737b43f98ecf0fe2383c3f784a90a3619d405090cb1e320bc415e809b06c60fbc51e40a180b22582030c01f0022020419c878906723cec07384a90102140449a8a21144627ec34a8675142e018468881190b760b14502401fa0e2007c00883391bda1fc45468a8f00b3399c2808d46803f0ce400f801120e23e5c069401f867200448388059037202044fd83170142288425480810a02288c50b801f140900ce7cb8f7b13222194433803280b3016419c80d881b7020450940d98102288202cc08100b224d204dc1390135035e0048a8081033ba404040d58a7a1042069d239157d03165ce8c3f043e3142061cbc3010326d4040408981fa0efa040c14b030a324406180810ea61fcc3f687ef1d2a12d40a585010012230c45f8a810d3a037c19486750dca181c7d48281024e28cc0f9868f0ea2180c2d98a9101121124081804d0791030e0048c9112ad00662868018804f13fc0134083a2ba020a04ec665013903061ff818c817b09e406b40bb84f2135a054c0210311020e0cf8082814f0ca418a40a185860bfa04fc55308dd02761be820880eb0c2c03a409b889a048417887e3073a0552023c96f008e2984496409183ea106a043cd450d261d8c33f407f8d261e5c6a2407984ae16543db40598952016203ac3370f5620947148e95099a132c8b14073925a46d44cd4059824200fe0548f74806705e434b851b026a26ac47b87ef0fe2115471487a10066048c08e904b05a2350c04f8b43027a3df201ec35b089e0062019c44d0a0a1c72016c4bf06e9009e2e18ef0800b188418f82970e061884418831f20d219e42718004804712fc2d24003a41a) (ReplayFast.packedGroup 6 0x12cc3fe8041057a04e43a8800f0cea1fcc0668065106e2a8c03587ed0496046422484810d1a040c32a802d0195008e1888e05069a2aac07780370c7218cc6d282eb053a0e44088802905b603a41b0401f868a010a00cc0010a5600641f8804880330004295804914ba0b040114011803e272a005c2d71e51001e2608098800341c40008011003e37b43f88e670cba17ec4e640018d66000400380051359001e1888007057e002c1f8804e8017001c15f83110d66002c1a6801387e20afc18891971ce2104c8a186190536171c2e080f10175002e18882bf1c0a07c4738841305360b6c2e3827a800f00040058a2f000e3d3c1b68f3f1c7e134c8788e7703c211cc24784910982012c28a91cf14ae004c00c8345008d006671f804b06da13040f08f3f1e9e0c4435980ff008601345d582670782087400c4043868e14f45d9821d19ed004e61d804300260b241a482d7038d010e658821d1751002e06189ac800f001c0008a2f062241c402189ad00a60d2c3fe87f30fda0adc06a800b1a75014e00090710ffa1fcc3f682b701aa321c005c2110015010e1a6834f037228bc8e78d2b1afe084410781fb1b562f7c6a786330b4e333c07b904522ee295a003d071000228bc4d68311000e0adc1a283470ffa324c66087f304221fb4005ca5f09661f0a003d071000228bc4d6845b09fe0cc400387fd239e1fc4733800b0692084c6c38d3501fa03c407b8ad518b230fc1458a5f0f1e216439a80be801728bc19883531556321465886390c66083c0fd8cc9199a2ea464c85a70516333c3c88cc70f760f941b54007828a13040dc816d0232034c5ea87f11de1000683880010d66001400382c1137a3244359803c800f1acc000830102861acc000800520e2010a000ce9d0622000415f80070016013e359801da32e014a003c31100020afc027801d00020afc003804f80020afc019c31106a600cc1a6404d85da0bcc14c80d0803b41ac0cd801c800f0d2400380ce8067001c05b401d811a01e2005c3f10001001e319905e80030c4483884ff000e0adc1608033133a247425a8f750fe61fb400e800b06960d1469d8f3f0001002e4ce891d00160db479f84bf009a3b645d9404d80e22702005c4ff056e267448e84b51eea1fcc3f6801d0016324a00ec4b5139a265433a800f042e1a3a005c2b7068e007400580d4803b18cc27f899d123a0074035804c806700cc1a5834500ee0002019c0d508a613fc019836d1c7e39dc253804b06b23dd428a87f11cce1364556885904c24714602403381aa00cc1a88b291926094412f825d195e33ec0738c0d05c20b8c46e864f022d00ce06a8347190e097c66d80e70c663e82003c311000e008c019834f06a6267448e82bd009e0db471f90f103be47344f88114809f361c1098d3501ee097461f40338046001c0198349133a247415e804f1c7e43c4025818e809f00cc0118007133a247415e8349009e13ac6bf404f8066001c011899d123a0af427f8633009a19c410e821711450136007899480670c441a6809b0d660c441a68023000e00cc026899d01de044455582db022e18e41558267020d01361888037069900ce3198aab1339008e18881b9009e01640558111028a43d4260903305f6381431b862900ba03ac13f4007862241c427f807b000e3d3c1b68f3f1c7e43c40f084a7239a012c7ba90450fe2399c26c8aad10b228dc009834913e20314130825b1ac5001e03d81b90622381483884ff0d66021c1a7807d000e22ac12380b501f6369414e82eb1d9203dc0528029009a008c01984a71eea1fc45ea84d9032605dc50c403388da11c42728585233d008e31e80130065001e27f86b30bce18cc073800701ee429c12686050046129c7ba87f11cce136442c8aac804716342c58b1509c6008c238407d9c0a1acc221851500fa2dec45583790192062c70389930112397c8e6840d053207cc20a40899c0a381c4c9851508a62914096813b0226119406e817280fb381435986290bba01f4248840d1326024203ec5f90bfe381403e855b0536264c15581f30292105428a90a715fe02a41338e071c32384203ec5151c0a437c20d868100f9021e03d81b9062241c41a480df0112021c06c80fb01b5022627f86b30bce02242478491094e0b5c7ba80790fe203dc73384d9042621645264089830e159c30c808900f23b2407684710b1a02f2044c2db0142176479c82ab0c0a16342c184710c8202240f981191bb210841098489017228da06fc07b069206e418890710d66110c06380d901b718fc019ca3f0c0e00ca063c453018e122c2478491239a049416b82df01b5031e2fc85ff0a2a110c702861901be031c06483ff10da381c75e8993055e41043488c0081bf17e42ff85150886381403c82db01420aac32082670b4e0a8470885cd055e3864087877280f70c441a6807b01370db471f90f103be47344f88f2880f741c404d807b06220d4c1a68e0501de3b246d280df092203cc08882db014a045c15580e31c0d037e838831106a60d3427f80f5091e129c16b80df1eea059431987f11556399c42c8a3e81eb026c03d90710d660c441a680ef1d920bac14e83531c0a1864079811105b6029408b82ab0052038e133804d1ee6038c23840f38bce18cc55580e781ce28fa077c31106a6069c429863705b60414074c2670555))) (q (q (ReplayFast.packedGroup 6 0x4181802b001e00b400080030052020401981c1004a05dc28080050ffa1fc45ea87f50326474408c80b5152614643008443075a41141bc803909da139c7a78145027e0c84009807f028e005436582db06f6159c243801e806700040148081001a0092014c02d005100ae0158033005a2a0401a8a9d05fa019c754802d006a1bec54e4035805a3e5c4df4033805a009404089be805b0cc4181802d0662000c019803500b63c4c1918022806b0794019c02d001200943068f33139900b615c82bb00120cc4002891d133a008417c402b8166003a014c001137d009601280030002287a012c0451429008e06b89bc8017000400540218316039200fc18b02e500760c580948037062c053401583161d12009c18b1e05002e00d81bf00061c348ac40058016062c2b28025000a004c1a380150042155c2b4834103ed004e00281cb039a004c452801d068a024a00ec3171c09004e15f84a3003a03dc0e5800f039e004a00ec1cb001e073c03c40058672003c2b281cf0396155c1238605098e21c446a81d1000900660068a14802f2a6400489c8802322ac007c00f135a0024529803f001e26b408589ad001241c4529400f935a00240008a52801722fc0048870800f130422981450d02157c2ae854f000e145c005800f058200447d685a3094a16a41cb80171df216bc0948ecd00520f5c483855f0aba145c22986c109ee152c17c4017828a114c2608681002212942d485a300161b2c368863a8023145c00782c300ae002c2cb86b3002e1b2c3688011003216845c78b71167a2d1c5c8857b0ba2097c0fd85ef05d2393200ccb8f16e22cf45a38b8d0ade097c0ff8af702ce2ca2008c5ab0b4e004200bc517001e0b0c02b800b1df2119c0b180170d9a2ca200bc59703ea2c245858ae9164a2c842bf81fe801f07d400584c1028a1a042ad800705660ac416a91db1df205bc77786d1002e139c24e84c10a2e023c07e800e802f002c34081450566156c15882d523b63be436584c10a2e11b422980071f5a168c25287670b52241a005c6810ab6156400381450982114c19e800b03ea0acc15880171f5a168c2528051072e0064172885c8033157c2ae84c10a2e114c8538247018216bc23686c302523b7a00bc681028a07d415882b31656005c51785c100a1005e57f8b7b16660b9474b400b83ea0b0c160833d0982114c0a283b10abe15742ad85590a2e002c00b8019003a2bb459c8163077611b200ec5170ab2156c2ae855f0982114c0a283b1067a0b04161800b002e153c0038a2f15fe2ccc74b82fb06421c8c05e4019867a145c00c8a2f15fe2e0c06080968033145c576860106bd005e274852316f61b741e18a2f15da2ce40b386390b7e26bc4db89b3084e2c72005c2c3067a1a040a284c10a2e114c7d685a3094a16a40058017115628bc3fb806906bd005e00582c308a613040a28fad0b461a042528397002e16a400c86bf0c750066005800708a613040a285a30d0212941cb85a90abe157428b8deb068600a4094846d07f218f2005c0070586114c26081451f5a168c34084a5072e005c2af855d0a2e1b0c00580c11bd63cb4236400b800e0b0c22984c1028a3eb42d18681094a0e5c00b86c3067a145c300800b06be0f3a00bc33d0a9e145c77c85af0252058c76687f7145e18042af855d082a22aa008c4990d023e8a005c4c108a605141d880b10d02157c2ae8fad094a13dc3b38397015e3cb2003c0110256145c4ef81450982001c1618ef9058206843f3819f00161b2438386fb11560072005c0110a2e13040d087e70d66002c71385928017005400b819f0256027477c8011003e145c4ef8453028a130400382c3001616b416081a10fce386400c401f8d3e022a00cc0190b0d007652983c3145e26dc4d889bb003a26ba00cc019133a27244e689c3137e270400ec4fd085237fa00cc009071a311405c8a42802304ac77c86d10d96027428b89df028a130400382c30016198c00b801508a616b4525400b82563be432a8517028a001c16182c1056e13040d087e713be067c00c86cb0da2002c008401982563be432a8517098206843f389df033e2bfc008c5250a4e148c1e18055136226ec4db84fd0cea39b2005cb3d22922c02000cc9100020ce4005800513ae004416090710079004601580108027324c6608251195d0046838801100160c0405140118016001400089d70602280c0a1807280173cec005400f88121d9a005c339001e002c15f800100320c4400e8010801f000400580110026002c15f800100662972005c00114ba002c51e800f1e7e38fc87881e10096007c023825501fe099c1e0809f04c2336a007c0010016006451e82b714ba3a741888023001e0d14370829f1706389c0c580fb01ee00d415181f304d207d412684f11e3a18fc32085830c0a173411e8324801f237403589cb14422584280800e80470adc1a589cb0a0228844b080410ea2003c06685c91545002e00080190016008c87881e1156228f4008836d110e129c27c8531005a1fca011c31100160d3c1a980010032297451e801101b2084c06380fd01ee01e405085d902ea1902005c00114ba28f400880231e7e38fc87881e106da012c247849100c2002a016c96110be2a8a005c31100160d32011c0010032004451e8e9d14ba008c1a489cb14ba14045108961157e) (ReplayFast.packedGroup 4 0x271c32c9129123a033404189c1084e3f8c4e240078012273400d8009139a005c004802b123a26541858005000200b43f78ded138e00bc00e80cd000e3dd423a84771fd500be6f689c7005e349c4e5402f800a000435286690bc6184a00ec009005a1fbc6f689c7005624740028001005e001e4e586a50cd243b427e85e3000e00744e1402f801237b44e380051eea25dc25889c1086627142128c8b138500b60048017132a25fc77180cd0c0e489c007899d050601d2015c009002e265418580010662053c00181c10fc1005e004801708ae273200bc009002e006e00189c8802f00240a58017030a26f200bc00901c227140028ad9084a109c4e1801b1381005690e901920560042009c3650025000e00a800303460112001d1910616002400a844b1c1a158c4948029124a000c00b8f511a52248c1b28ddb084602b44934017801224a46fa892c802b00c401584c5029e002400b8063089617d44ca853b138e05042728015060a3eca015c02b005d00a601280290a223c1c4df4029a41a00244e6802900570aec33a8eff13720112014d10b098e00bc885920d00dd0096906805e803f38f40ef90f1080d005e0dd891c802b3b143398e168027108c6ed40018002000c00b80130002000c381806c80270004001800f00762724839810a8003)) (q (ReplayFast.packedGroup 3 0x2852000c00f000e002c00189bf153202040e08a150a020024000800509661ff43f987ed00262a4c1ef86010a322a7440a8675004637f401086551cee28cc83086890022086c10a821f01ee2eda009c003000e26fc3fe87f117aa020467e8a14801700240018007137e0004225802903761c1c7a88a930aee02b45488015010a004c54a40098006001c4df80250006001c4df8a990102070422b8003000e26fc54c8081142a05dc54d850d0002001454e88150d2a008c2f680211526110c00f870f1096009a003d0710015000e22b8009139a005c4ca80050662001c011817f000627243e48815123213f427d89cb1386) (ReplayFast.packedGroup 0 0x3000e001454c8001137e020400c40058002001c001800d1dfe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26910 : (runProg 6 (evenMask 217) (s26910,get4 s26910 0) p26910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6633 := (m.poolC false [33, 51] [40] 0 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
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
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h30 h60 h64 h72 h78 h86 h87 h88 h90 h91 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s26910 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3791,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z993,(R Z5186 u78 78),Z993,Z993⟩,⟨Z1989,(R Z6919 u16 16),Z1989,Z1989⟩,(R u120 Z2774 120)⟩,⟨⟨Z175,(R Z4170 u78 78),Z175,Z175⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5598 u26 26) u90 90),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u43 Z2222 43),(R Z7294 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨(R u72 Z401 72),Z4620,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u90 90),(R Z6100 u64 64),(R (R (R Z1570 u78 78) u86 86) u90 90),(R (R (R Z1570 u78 78) u86 86) u90 90)⟩,⟨(R u45 Z2333 45),Z7401,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u109 Z657 109),Z5027,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1779,(R (R Z6599 u30 30) u64 64),Z1779,Z1779⟩,⟨(R u49 Z2532 49),(R Z7644 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3847,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1017,(R (R Z5245 u26 26) u90 90),Z1017,Z1017⟩,⟨Z2049,(R Z6959 u88 88),Z2049,Z2049⟩,(R u120 (R u87 Z2822 87) 120)⟩,⟨⟨(R u65 Z221 65),Z4252,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u91 Z1387 91),(R (R Z5620 u26 26) u90 90),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u107 Z2239 107),(R (R Z7320 u16 16) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3137 109)⟩,⟨⟨Z472,(R Z4911 u78 78),Z472,Z472⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z6280 u16 16),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7429 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3325⟩,⟨⟨(R Z749 u16 16),(R Z5079 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1849,Z6758,Z1849,Z1849⟩,⟨(R u113 Z2602 113),(R (R Z7684 u64 64) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1063 u23 23),Z5363,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u72 Z2090 72),(R Z7003 u30 30),(R u72 Z2090 72),(R u72 Z2090 72)⟩,(R u120 (R Z2891 u88 88) 120)⟩,⟨⟨(R Z271 u8 8),(R (R Z4431 u26 26) u90 90),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u91 Z1445 91),Z5708,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u107 Z2272 107),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3188⟩,⟨⟨(R u107 Z545 107),Z4941,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1655,(R Z6356 u88 88),Z1655,Z1655⟩,⟨Z2486,Z7474,Z2486,Z2486⟩,Z3388⟩,⟨⟨(R Z826 u78 78),(R (R (R Z5118 u26 26) u78 78) u90 90),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1885,(R Z6792 u64 64),Z1885,Z1885⟩,⟨(R u120 Z2661 120),(R Z7774 u30 30),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4104,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,(R Z5455 u86 86),Z1111,Z1111⟩,⟨Z2177,(R Z7175 u16 16),Z2177,Z2177⟩,(R Z2971 u26 26)⟩,⟨⟨(R u72 Z335 72),(R (R Z4465 u26 26) u90 90),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1500,Z5810,Z1500,Z1500⟩,⟨(R u109 Z2315 109),(R Z7370 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3210⟩,⟨⟨Z603,(R (R Z4989 u26 26) u90 90),Z603,Z603⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6446 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),(R Z7574 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3458⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z5151 u78 78),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1950,Z6842,Z1950,Z1950⟩,⟨(R u113 Z2725 113),(R Z7839 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z998,(R Z5211 u86 86),Z998,Z998⟩,⟨Z1993,(R Z6925 u16 16),Z1993,Z1993⟩,Z2801⟩,⟨⟨(R u72 Z180 72),(R Z4188 u78 78),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R (R (R Z1224 u8 8) u23 23) u56 56),(R (R Z5602 u26 26) u90 90),(R (R (R Z1224 u8 8) u23 23) u56 56),(R (R (R Z1224 u8 8) u23 23) u56 56)⟩,⟨(R u107 Z2226 107),(R Z7299 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z4644,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨Z1576,(R Z6236 u16 16),Z1576,Z1576⟩,⟨(R u45 Z2337 45),(R Z7411 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u120 Z3305 120)⟩,⟨⟨(R u109 Z664 109),Z5042,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1784,Z6633,Z1784,Z1784⟩,⟨(R u113 Z2552 113),(R (R Z7654 u30 30) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1024,Z5298,Z1024,Z1024⟩,⟨Z2060,Z6967,Z2060,Z2060⟩,(R u120 Z2868 120)⟩,⟨⟨(R u65 Z231 65),(R (R Z4264 u26 26) u90 90),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u91 Z1395 91),(R (R Z5627 u26 26) u90 90),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u43 Z2243 43),(R Z7327 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3145 109)⟩,⟨⟨Z489,(R Z4915 u78 78),Z489,Z489⟩,⟨(R u91 (R u87 Z1615 87) 91),(R (R Z6292 u16 16) u64 64),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7443 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3351⟩,⟨⟨Z775,(R Z5083 u78 78),Z775,Z775⟩,⟨Z1858,(R Z6769 u16 16),Z1858,Z1858⟩,⟨(R u113 Z2613 113),(R Z7735 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1068 u23 23),Z5384,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u120 (R u72 Z2094 72) 120),(R Z7015 u64 64),(R u120 (R u72 Z2094 72) 120),(R u120 (R u72 Z2094 72) 120)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u72 Z286 72),(R (R Z4440 u26 26) u90 90),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1466,Z5724,Z1466,Z1466⟩,⟨(R Z2294 u124 124),(R Z7356 u16 16),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3195⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z4955 u86 86),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1667,(R Z6402 u88 88),Z1667,Z1667⟩,⟨(R u49 Z2496 49),(R Z7506 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3417⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5122 u26 26) u78 78) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1889,(R Z6805 u64 64),Z1889,Z1889⟩,⟨Z2670,(R Z7782 u30 30),Z2670,Z2670⟩,Z3679⟩⟩,⟨⟨⟨Z139,Z4120,Z139,Z139⟩,⟨(R u87 Z1187 87),(R Z5463 u86 86),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2201,(R (R Z7187 u16 16) u64 64),Z2201,Z2201⟩,(R (R Z2994 u90 90) u124 124)⟩,⟨⟨(R u87 Z346 87),Z4556,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1507,(R Z5968 u16 16),Z1507,Z1507⟩,⟨(R u109 Z2320 109),(R Z7374 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z612,Z5004,Z612,Z612⟩,⟨Z1755,(R Z6462 u88 88),Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z7593,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3464⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5157 u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1959,(R Z6854 u30 30),Z1959,Z1959⟩,Z2742,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1002,(R Z5221 u86 86),Z1002,Z1002⟩,⟨Z2012,(R Z6934 u88 88),Z2012,Z2012⟩,(R (R Z2811 u23 23) u56 56)⟩,⟨⟨(R u72 Z186 72),(R (R Z4203 u26 26) u90 90),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R Z1275 u26 26) u27 27),(R (R Z5608 u26 26) u90 90),(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,⟨(R u107 Z2230 107),(R Z7305 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4692,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1599 91),(R (R Z6246 u16 16) u88 88),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u109 Z2357 109),Z7415,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3317⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5056,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u107 Z1819 107),(R Z6708 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),(R Z7660 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1031,(R (R Z5341 u26 26) u90 90),Z1031,Z1031⟩,⟨(R u72 Z2079 72),(R Z6974 u88 88),(R u72 Z2079 72),(R u72 Z2079 72)⟩,(R u120 Z2874 120)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4320 u26 26) u86 86) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u91 Z1410 91),(R (R Z5636 u26 26) u90 90),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u43 Z2247 43),(R (R Z7333 u16 16) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3153⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4921,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1625,Z6312,Z1625,Z1625⟩,⟨(R (R Z2458 u16 16) u64 64),Z7449,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3359⟩,⟨⟨Z810,(R (R Z5094 u78 78) u86 86),Z810,Z810⟩,⟨Z1863,(R Z6774 u16 16),Z1863,Z1863⟩,⟨Z2626,Z7744,Z2626,Z2626⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4052 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1096,(R (R (R Z5432 u26 26) u86 86) u90 90),Z1096,Z1096⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7030 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u113 Z2937 113)⟩,⟨⟨Z318,(R (R Z4448 u26 26) u90 90),Z318,Z318⟩,⟨(R Z1490 u30 30),Z5752,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2307 45),(R (R Z7361 u16 16) u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3202⟩,⟨⟨Z579,(R Z4964 u86 86),Z579,Z579⟩,⟨(R Z1675 u88 88),(R Z6416 u30 30),(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R u113 Z2507 113),Z7526,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5139 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1899 45),(R (R Z6820 u30 30) u88 88),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2682 49),(R (R Z7790 u30 30) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3688⟩⟩,⟨⟨⟨Z161,(R (R (R Z4138 u26 26) u78 78) u90 90),Z161,Z161⟩,⟨(R u87 Z1191 87),(R Z5480 u86 86),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2205,(R Z7234 u88 88),Z2205,Z2205⟩,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨(R u72 Z384 72),Z4570,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1515,(R Z5984 u88 88),Z1515,Z1515⟩,⟨(R u109 Z2325 109),(R (R Z7382 u16 16) u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3258⟩,⟨⟨Z616,Z5011,Z616,Z616⟩,⟨Z1770,(R (R Z6492 u64 64) u88 88),Z1770,Z1770⟩,⟨(R u49 Z2524 49),(R (R Z7604 u30 30) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3489⟩,⟨⟨(R u91 (R u87 Z967 87) 91),(R Z5164 u78 78),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1967,Z6863,Z1967,Z1967⟩,(R Z2757 u56 56),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3820,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1006,(R (R Z5239 u26 26) u90 90),Z1006,Z1006⟩,⟨Z2043,Z6942,Z2043,Z2043⟩,(R u120 Z2818 120)⟩,⟨⟨(R u1 Z195 1),Z4232,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u91 Z1292 91),(R (R Z5612 u26 26) u90 90),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u107 Z2235 107),(R Z7310 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u45 Z3117 45)⟩,⟨⟨Z459,(R Z4905 u78 78),Z459,Z459⟩,⟨(R u91 Z1604 91),(R Z6265 u16 16),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 Z2363 109),(R Z7424 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3321⟩,⟨⟨Z724,(R Z5068 u78 78),Z724,Z724⟩,⟨Z1833,Z6725,Z1833,Z1833⟩,⟨(R u49 Z2576 49),(R Z7669 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1038 u88 88),(R (R Z5346 u26 26) u90 90),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2086,(R Z6992 u30 30),Z2086,Z2086⟩,(R u120 Z2883 120)⟩,⟨⟨Z267,(R (R Z4426 u26 26) u90 90),Z267,Z267⟩,⟨(R u60 Z1431 60),(R (R Z5642 u26 26) u90 90),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u43 Z2251 43),(R (R Z7337 u16 16) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u43 Z519 43),Z4931,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6332,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2482,(R Z7457 u30 30),Z2482,Z2482⟩,Z3378⟩,⟨⟨(R u72 Z820 72),(R (R Z5100 u78 78) u86 86),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1877,(R Z6784 u30 30),Z1877,Z1877⟩,⟨(R u60 Z2642 60),(R Z7758 u64 64),(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4079,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1102,(R (R (R Z5437 u26 26) u86 86) u90 90),Z1102,Z1102⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7136 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u60 Z2949 60)⟩,⟨⟨(R u72 Z330 72),(R (R Z4452 u26 26) u90 90),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1495,Z5768,Z1495,Z1495⟩,⟨(R u45 Z2311 45),(R (R Z7365 u16 16) u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3206⟩,⟨⟨(R Z590 u16 16),(R (R Z4982 u26 26) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6430,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2511 113),(R Z7568 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3451⟩,⟨⟨Z906,(R Z5147 u78 78),Z906,Z906⟩,⟨(R u109 Z1931 109),(R Z6825 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),(R Z7814 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3707⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4156 u78 78),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5497 u86 86),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u43 Z2216 43),Z7268,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u72 Z392 72),Z4588,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),Z6050,(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨Z2329,(R Z7393 u16 16),Z2329,Z2329⟩,Z3263⟩,⟨⟨(R u45 Z628 45),Z5015,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1775,(R Z6577 u30 30),Z1775,Z1775⟩,⟨(R u49 Z2528 49),Z7625,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3496⟩,⟨⟨Z989,(R Z5173 u78 78),Z989,Z989⟩,⟨Z1982,Z6872,Z1982,Z1982⟩,(R u120 Z2763 120),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3793,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z994,(R Z5192 u78 78),Z994,Z994⟩,⟨Z1990,(R (R Z6920 u16 16) u88 88),Z1990,Z1990⟩,Z2777⟩,⟨⟨Z176,(R Z4172 u78 78),Z176,Z176⟩,⟨Z1212,(R (R Z5599 u26 26) u90 90),Z1212,Z1212⟩,⟨(R u43 Z2223 43),(R (R Z7295 u16 16) u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u60 Z3054 60)⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4626,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u90 90),Z6118,(R (R (R Z1571 u78 78) u86 86) u90 90),(R (R (R Z1571 u78 78) u86 86) u90 90)⟩,⟨(R u45 Z2334 45),Z7405,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u120 Z3299 120)⟩,⟨⟨(R u109 Z659 109),Z5028,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1780,(R (R Z6600 u30 30) u64 64),Z1780,Z1780⟩,⟨(R u113 Z2549 113),(R Z7647 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3848,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,(R (R Z5246 u26 26) u90 90),Z1018,Z1018⟩,⟨Z2050,Z6961,Z2050,Z2050⟩,(R u120 (R u87 Z2823 87) 120)⟩,⟨⟨(R u65 Z225 65),(R (R Z4261 u26 26) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u91 Z1388 91),(R (R Z5623 u26 26) u90 90),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u107 Z2240 107),(R Z7321 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3139 109)⟩,⟨⟨Z477,(R Z4912 u78 78),Z477,Z477⟩,⟨(R u91 Z1610 91),(R Z6286 u16 16),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7430 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3326⟩,⟨⟨Z772,(R Z5080 u78 78),Z772,Z772⟩,⟨Z1850,(R Z6764 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2603 113),(R (R Z7704 u30 30) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1064 u23 23),Z5374,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u120 (R u72 Z2091 72) 120),(R Z7005 u30 30),(R u120 (R u72 Z2091 72) 120),(R u120 (R u72 Z2091 72) 120)⟩,(R u120 (R Z2892 u88 88) 120)⟩,⟨⟨Z272,(R (R Z4432 u26 26) u90 90),Z272,Z272⟩,⟨(R u91 Z1447 91),Z5711,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u107 Z2273 107),(R (R Z7352 u16 16) u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3189⟩,⟨⟨(R u107 Z547 107),Z4947,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1657,Z6364,Z1657,Z1657⟩,⟨(R u49 Z2490 49),(R Z7478 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3390⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5119 u26 26) u78 78) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1886,(R Z6794 u88 88),Z1886,Z1886⟩,⟨Z2664,(R (R Z7775 u30 30) u64 64),Z2664,Z2664⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4116,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,(R Z5458 u86 86),Z1114,Z1114⟩,⟨Z2178,(R (R Z7176 u16 16) u88 88),Z2178,Z2178⟩,Z2978⟩,⟨⟨(R u87 (R u72 Z336 72) 87),(R (R Z4466 u26 26) u90 90),(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨Z1501,Z5855,Z1501,Z1501⟩,⟨(R u109 Z2316 109),(R Z7371 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3211⟩,⟨⟨Z605,(R (R Z4990 u26 26) u90 90),Z605,Z605⟩,⟨Z1731,(R Z6454 u88 88),Z1731,Z1731⟩,⟨(R u113 Z2516 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3460⟩,⟨⟨(R Z932 u86 86),(R Z5152 u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1953,(R Z6847 u64 64),Z1953,Z1953⟩,⟨(R u113 Z2726 113),(R Z7842 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z999,(R Z5216 u86 86),Z999,Z999⟩,⟨Z1994,(R Z6928 u16 16),Z1994,Z1994⟩,Z2804⟩,⟨⟨Z181,Z4192,Z181,Z181⟩,⟨(R (R (R Z1225 u8 8) u23 23) u56 56),(R (R Z5603 u26 26) u90 90),(R (R (R Z1225 u8 8) u23 23) u56 56),(R (R (R Z1225 u8 8) u23 23) u56 56)⟩,⟨(R u107 Z2227 107),(R Z7300 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4648,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1582,(R Z6240 u16 16),Z1582,Z1582⟩,⟨(R u45 Z2338 45),Z7412,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3306⟩,⟨⟨(R Z665 u78 78),Z5045,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u43 Z1789 43),(R Z6649 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),(R (R Z7655 u30 30) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3524⟩⟩,⟨⟨⟨Z35,Z3860,Z35,Z35⟩,⟨Z1025,Z5301,Z1025,Z1025⟩,⟨(R (R Z2072 u8 8) u56 56),(R Z6970 u64 64),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,(R u120 Z2869 120)⟩,⟨⟨(R u65 Z232 65),Z4274,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u91 Z1407 91),(R (R Z5630 u26 26) u90 90),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u43 Z2244 43),(R Z7328 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3147 109)⟩,⟨⟨Z500,(R Z4916 u78 78),Z500,Z500⟩,⟨(R u91 (R u87 Z1616 87) 91),Z6296,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨Z2435,(R Z7444 u30 30),Z2435,Z2435⟩,Z3352⟩,⟨⟨Z776,(R Z5087 u78 78),Z776,Z776⟩,⟨Z1859,(R (R Z6770 u16 16) u30 30),Z1859,Z1859⟩,⟨(R u113 Z2614 113),(R Z7736 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1082 87),Z5389,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u120 (R u72 Z2095 72) 120),Z7016,(R u120 (R u72 Z2095 72) 120),(R u120 (R u72 Z2095 72) 120)⟩,(R u113 Z2924 113)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4444 u26 26) u90 90),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1477,Z5738,Z1477,Z1477⟩,⟨(R u45 Z2300 45),(R Z7357 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3197⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z4958 u86 86),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1670,Z6406,Z1670,Z1670⟩,⟨(R u49 Z2499 49),(R Z7507 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3418⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5125 u26 26) u78 78) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1890,(R Z6806 u88 88),Z1890,Z1890⟩,⟨(R u120 Z2673 120),(R Z7783 u30 30),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3680⟩⟩,⟨⟨⟨Z141,(R Z4124 u78 78),Z141,Z141⟩,⟨(R u87 Z1188 87),(R Z5473 u86 86),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2202,Z7217,Z2202,Z2202⟩,(R (R Z2995 u90 90) u124 124)⟩,⟨⟨(R u72 Z380 72),Z4560,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1509,Z5972,Z1509,Z1509⟩,⟨(R u109 Z2321 109),(R Z7375 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z613,Z5006,Z613,Z613⟩,⟨Z1756,(R Z6464 u88 88),Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R Z7596 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3465⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z5158 u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1962,(R (R Z6855 u30 30) u64 64),Z1962,Z1962⟩,Z2743,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1003,(R (R Z5236 u26 26) u90 90),Z1003,Z1003⟩,⟨Z2015,Z6936,Z2015,Z2015⟩,(R (R Z2812 u23 23) u56 56)⟩,⟨⟨Z187,(R (R Z4204 u26 26) u90 90),Z187,Z187⟩,⟨(R (R Z1276 u26 26) u27 27),(R (R Z5609 u26 26) u90 90),(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,⟨(R u107 Z2232 107),(R (R Z7306 u16 16) u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3105⟩,⟨⟨(R u65 Z440 65),Z4704,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1600 87),(R (R Z6248 u16 16) u88 88),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2358 109),Z7419,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3318⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5058 u78 78) u86 86),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u107 Z1827 107),(R Z6715 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),(R Z7663 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1035,(R (R Z5342 u26 26) u90 90),Z1035,Z1035⟩,⟨(R u120 Z2081 120),(R Z6977 u88 88),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u120 Z2877 120)⟩,⟨⟨Z244,(R Z4338 u86 86),Z244,Z244⟩,⟨(R u91 Z1411 91),(R (R Z5637 u26 26) u90 90),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3158⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4922 u86 86),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1630,(R Z6316 u30 30),Z1630,Z1630⟩,⟨(R (R Z2459 u16 16) u64 64),Z7450,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3372⟩,⟨⟨(R u72 Z811 72),(R (R Z5095 u78 78) u86 86),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1866,(R (R Z6778 u16 16) u64 64),Z1866,Z1866⟩,⟨Z2628,(R Z7747 u64 64),Z2628,Z2628⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4056,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1098,(R (R (R Z5433 u26 26) u86 86) u90 90),Z1098,Z1098⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7033 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2942⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z4449 u26 26) u90 90),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R Z1491 u30 30),Z5755,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2308 45),(R (R Z7362 u16 16) u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3203⟩,⟨⟨(R Z586 u16 16),(R Z4965 u86 86),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1676 u88 88),Z6420,(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u113 Z2508 113),(R (R Z7538 u30 30) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3436⟩,⟨⟨Z883,(R Z5142 u78 78),Z883,Z883⟩,⟨(R u109 Z1918 109),(R Z6821 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2688 49),(R (R Z7793 u30 30) u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3690⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z4140 u26 26) u78 78) u90 90),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u87 Z1192 87),(R Z5481 u86 86),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2206,Z7253,Z2206,Z2206⟩,Z2999⟩,⟨⟨(R u72 Z386 72),Z4572,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1516,Z6006,Z1516,Z1516⟩,⟨(R u109 Z2326 109),(R Z7386 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3260⟩,⟨⟨Z617,Z5012,Z617,Z617⟩,⟨Z1771,(R Z6566 u64 64),Z1771,Z1771⟩,⟨(R u49 Z2525 49),Z7608,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3491⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R Z5166 u78 78),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1976,Z6869,Z1976,Z1976⟩,(R Z2758 u56 56),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1007,(R (R Z5240 u26 26) u90 90),Z1007,Z1007⟩,⟨Z2044,(R Z6945 u64 64),Z2044,Z2044⟩,(R u120 Z2819 120)⟩,⟨⟨(R u1 Z200 1),Z4236,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u91 Z1293 91),(R (R Z5615 u26 26) u90 90),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u107 Z2236 107),(R Z7312 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u45 Z3119 45)⟩,⟨⟨Z460,(R (R Z4906 u78 78) u86 86),Z460,Z460⟩,⟨(R u91 Z1605 91),(R Z6269 u16 16),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7425 u30 30) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3322⟩,⟨⟨(R Z746 u16 16),(R Z5071 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1837,Z6726,Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R Z7673 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1040 u88 88),(R (R Z5347 u26 26) u90 90),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u120 Z2087 120),Z6996,(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R u120 (R Z2888 u88 88) 120)⟩,⟨⟨(R Z268 u8 8),(R (R Z4428 u26 26) u90 90),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u60 Z1432 60),(R (R Z5645 u26 26) u90 90),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7338 u16 16) u88 88),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u43 Z525 43),Z4935,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z6346 u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2483,(R (R Z7460 u30 30) u64 64),Z2483,Z2483⟩,Z3380⟩,⟨⟨(R u72 Z821 72),(R (R Z5101 u78 78) u86 86),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1879,Z6785,Z1879,Z1879⟩,⟨(R u60 Z2648 60),Z7759,(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4088,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1105,(R (R (R Z5438 u26 26) u86 86) u90 90),Z1105,Z1105⟩,⟨Z2155,(R Z7139 u30 30),Z2155,Z2155⟩,(R u60 Z2957 60)⟩,⟨⟨(R u87 (R u72 Z332 72) 87),(R (R Z4461 u26 26) u90 90),(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨Z1497,Z5774,Z1497,Z1497⟩,⟨(R u45 Z2312 45),(R (R Z7366 u16 16) u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3207⟩,⟨⟨(R Z591 u16 16),(R (R Z4983 u26 26) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6434,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z7569 u30 30) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3452⟩,⟨⟨(R Z907 u26 26),(R Z5148 u78 78),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1939,(R (R Z6828 u64 64) u88 88),Z1939,Z1939⟩,⟨(R u113 Z2718 113),(R Z7822 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4160 u78 78),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5498 u86 86),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u43 Z2217 43),(R Z7271 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨(R u72 Z394 72),Z4600,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R (R Z1567 u86 86) u90 90),Z6062,(R (R Z1567 u86 86) u90 90),(R (R Z1567 u86 86) u90 90)⟩,⟨(R u45 Z2330 45),(R (R Z7394 u16 16) u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u45 Z631 45),Z5016,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1776,(R Z6588 u30 30),Z1776,Z1776⟩,⟨(R u49 Z2529 49),(R Z7639 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3498⟩,⟨⟨Z990,(R Z5177 u78 78),Z990,Z990⟩,⟨Z1985,(R Z6873 u64 64),Z1985,Z1985⟩,Z2768,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z995,(R (R Z5195 u26 26) u90 90),Z995,Z995⟩,⟨Z1991,(R (R Z6923 u16 16) u30 30),Z1991,Z1991⟩,(R Z2785 u86 86)⟩,⟨⟨(R u72 Z178 72),(R Z4184 u78 78),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R (R Z1222 u8 8) u23 23),(R (R Z5600 u26 26) u90 90),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨(R u43 Z2224 43),(R Z7297 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u60 Z3056 60)⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z4628,(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨Z1572,Z6182,Z1572,Z1572⟩,⟨(R u45 Z2335 45),Z7406,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3300⟩,⟨⟨(R u109 Z660 109),Z5035,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1781,Z6616,Z1781,Z1781⟩,⟨(R u113 Z2550 113),(R Z7648 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,Z5266,Z1019,Z1019⟩,⟨Z2051,(R Z6962 u30 30),Z2051,Z2051⟩,(R u87 Z2833 87)⟩,⟨⟨(R u65 Z226 65),(R (R Z4262 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u91 Z1391 91),(R (R Z5624 u26 26) u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u107 Z2241 107),(R Z7322 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3141 109)⟩,⟨⟨(R Z483 u26 26),(R Z4913 u78 78),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u91 Z1611 91),(R Z6288 u16 16),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7433 u64 64) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3328⟩,⟨⟨Z773,(R Z5081 u78 78),Z773,Z773⟩,⟨Z1853,(R Z6766 u16 16),Z1853,Z1853⟩,⟨(R u113 Z2604 113),(R Z7729 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1065 u23 23),Z5375,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u120 Z2092 120),(R (R Z7008 u30 30) u64 64),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z273 u8 8),(R (R Z4436 u26 26) u90 90),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1456,Z5716,Z1456,Z1456⟩,⟨(R u107 Z2275 107),(R Z7354 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3191⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4951,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1663,Z6384,Z1663,Z1663⟩,⟨(R u49 Z2491 49),(R Z7485 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3412⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5120 u26 26) u78 78) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1887,Z6800,Z1887,Z1887⟩,⟨(R u120 Z2666 120),(R Z7776 u30 30),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4117,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1185 87),(R Z5459 u86 86),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2196,(R Z7178 u16 16),Z2196,Z2196⟩,Z2989⟩,⟨⟨(R u87 Z340 87),(R (R Z4467 u26 26) u90 90),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1503,Z5856,Z1503,Z1503⟩,⟨(R u109 Z2317 109),(R Z7372 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z607,Z5002,Z607,Z607⟩,⟨Z1742,(R Z6456 u88 88),Z1742,Z1742⟩,⟨(R u113 Z2517 113),Z7584,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3462⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z5155 u78 78),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1955,(R Z6850 u30 30),Z1955,Z1955⟩,⟨Z2731,Z7844,Z2731,Z2731⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1000,(R Z5217 u86 86),Z1000,Z1000⟩,⟨Z1995,(R (R Z6931 u16 16) u64 64),Z1995,Z1995⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨(R u72 Z184 72),(R (R Z4201 u26 26) u90 90),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R (R Z1226 u8 8) u23 23) u56 56),(R (R Z5606 u26 26) u90 90),(R (R (R Z1226 u8 8) u23 23) u56 56),(R (R (R Z1226 u8 8) u23 23) u56 56)⟩,⟨(R u107 Z2228 107),(R Z7302 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4676,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1588,(R Z6242 u16 16),Z1588,Z1588⟩,⟨(R u45 Z2339 45),Z7413,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u120 Z3310 120)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5046,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u107 Z1815 107),(R Z6688 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),(R (R Z7656 u30 30) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1029,Z5312,Z1029,Z1029⟩,⟨(R (R Z2075 u8 8) u56 56),(R Z6972 u88 88),(R (R Z2075 u8 8) u56 56),(R (R Z2075 u8 8) u56 56)⟩,(R u120 Z2871 120)⟩,⟨⟨(R u65 Z233 65),Z4312,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u91 Z1408 91),(R (R Z5631 u26 26) u90 90),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7330 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u109 Z3150 109)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4919 u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u91 Z1617 91),Z6298,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R Z2456 u64 64),Z7445,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3353⟩,⟨⟨(R u72 Z808 72),(R (R (R (R Z5089 u26 26) u78 78) u86 86) u90 90),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1861,(R Z6771 u16 16),Z1861,Z1861⟩,⟨(R u113 Z2616 113),(R Z7737 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1083 87),Z5396,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7017,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2928 113)⟩,⟨⟨Z300,(R (R Z4445 u26 26) u90 90),Z300,Z300⟩,⟨Z1480,Z5741,Z1480,Z1480⟩,⟨(R u45 Z2301 45),(R Z7358 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3199⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z4960 u86 86),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R Z1672 u88 88),Z6410,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u49 Z2505 49),(R (R Z7511 u64 64) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5126 u26 26) u78 78) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1892 45),Z6808,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2678 u124 124),(R Z7784 u30 30),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3682⟩⟩,⟨⟨⟨Z149,(R Z4126 u78 78),Z149,Z149⟩,⟨(R u87 Z1189 87),(R Z5474 u86 86),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2203,(R Z7228 u88 88),Z2203,Z2203⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u72 Z381 72),Z4562,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1513,Z5976,Z1513,Z1513⟩,⟨(R u109 Z2322 109),(R (R Z7376 u16 16) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3238⟩,⟨⟨Z614,Z5007,Z614,Z614⟩,⟨Z1768,(R Z6476 u88 88),Z1768,Z1768⟩,⟨Z2522,(R Z7599 u30 30),Z2522,Z2522⟩,Z3467⟩,⟨⟨(R Z959 u23 23),(R Z5159 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1964,Z6857,Z1964,Z1964⟩,Z2754,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,(R (R Z5237 u26 26) u90 90),Z1004,Z1004⟩,⟨Z2017,(R Z6937 u30 30),Z2017,Z2017⟩,(R u120 Z2815 120)⟩,⟨⟨Z191,Z4220,Z191,Z191⟩,⟨(R (R Z1278 u26 26) u27 27),(R (R Z5610 u26 26) u90 90),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u107 Z2233 107),(R Z7307 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u65 Z449 65),Z4708,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1601,(R Z6253 u16 16),Z1601,Z1601⟩,⟨(R u109 Z2360 109),(R Z7422 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3319⟩,⟨⟨(R Z696 u30 30),(R (R (R Z5060 u26 26) u78 78) u90 90),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u107 Z1828 107),Z6717,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),(R Z7665 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1036 u88 88),(R (R Z5343 u26 26) u90 90),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u72 Z2084 72),(R Z6978 u88 88),(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R u120 Z2878 120)⟩,⟨⟨Z247,(R Z4366 u86 86),Z247,Z247⟩,⟨(R u91 Z1412 91),(R (R Z5638 u26 26) u90 90),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u43 Z2249 43),(R (R Z7335 u16 16) u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z4924 u26 26) u90 90),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6318,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7452 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3373⟩,⟨⟨(R u72 Z812 72),(R (R Z5096 u78 78) u86 86),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1875,Z6779,Z1875,Z1875⟩,⟨(R u60 Z2636 60),Z7749,(R u60 Z2636 60),(R u60 Z2636 60)⟩,Z3620⟩⟩,⟨⟨⟨Z87,Z4060,Z87,Z87⟩,⟨Z1099,(R (R (R Z5434 u26 26) u86 86) u90 90),Z1099,Z1099⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7056 u16 16) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2946⟩,⟨⟨(R (R Z324 u8 8) u23 23),(R (R Z4450 u26 26) u90 90),(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨Z1493,Z5756,Z1493,Z1493⟩,⟨(R u45 Z2309 45),(R (R Z7363 u16 16) u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3204⟩,⟨⟨(R Z587 u16 16),(R (R Z4980 u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1677 u88 88),Z6422,(R Z1677 u88 88),(R Z1677 u88 88)⟩,⟨(R u113 Z2509 113),Z7552,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3437⟩,⟨⟨(R Z904 u26 26),(R Z5143 u78 78),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u109 Z1924 109),(R Z6823 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2694 49),(R (R Z7795 u30 30) u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3694⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4150 u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1193 87),(R Z5483 u86 86),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2213 43),(R Z7263 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u72 Z388 72),Z4584,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1518,Z6008,Z1518,Z1518⟩,⟨(R u109 Z2327 109),(R (R Z7387 u16 16) u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3261⟩,⟨⟨Z618,Z5013,Z618,Z618⟩,⟨Z1772,(R Z6568 u64 64),Z1772,Z1772⟩,⟨(R u49 Z2526 49),(R Z7611 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3493⟩,⟨⟨(R u91 (R u87 Z980 87) 91),(R Z5167 u78 78),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1979,Z6870,Z1979,Z1979⟩,(R Z2760 u56 56),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1008,(R (R Z5241 u26 26) u90 90),Z1008,Z1008⟩,⟨Z2046,(R Z6947 u88 88),Z2046,Z2046⟩,(R u120 (R u87 Z2820 87) 120)⟩,⟨⟨(R u1 Z206 1),Z4246,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u91 Z1296 91),(R (R Z5616 u26 26) u90 90),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u107 Z2237 107),(R Z7315 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z466,(R (R (R Z4908 u26 26) u78 78) u90 90),Z466,Z466⟩,⟨(R u87 Z1606 87),(R Z6272 u16 16),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7426 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3323⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5075 u26 26) u78 78) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1841,(R Z6730 u64 64),Z1841,Z1841⟩,⟨(R u49 Z2588 49),(R (R Z7677 u64 64) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1041 u88 88),(R (R Z5350 u26 26) u90 90),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u72 Z2088 72),Z6997,(R u72 Z2088 72),(R u72 Z2088 72)⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨(R Z269 u8 8),(R (R Z4429 u26 26) u90 90),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u60 Z1433 60),(R (R Z5646 u26 26) u90 90),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2269 107),(R (R Z7339 u16 16) u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u43 Z530 43),Z4936,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1652,(R Z6348 u64 64),Z1652,Z1652⟩,⟨Z2484,Z7464,Z2484,Z2484⟩,Z3382⟩,⟨⟨Z822,(R (R (R Z5116 u26 26) u78 78) u90 90),Z822,Z822⟩,⟨Z1882,Z6787,Z1882,Z1882⟩,⟨(R Z2651 u56 56),(R Z7765 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4092,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1107,(R (R (R Z5441 u26 26) u86 86) u90 90),Z1107,Z1107⟩,⟨Z2175,(R (R Z7144 u30 30) u64 64),Z2175,Z2175⟩,(R u60 Z2958 60)⟩,⟨⟨(R u72 Z333 72),(R (R Z4463 u26 26) u90 90),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1498,Z5788,Z1498,Z1498⟩,⟨(R u109 Z2313 109),(R (R Z7368 u16 16) u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3208⟩,⟨⟨Z594,(R (R Z4985 u26 26) u90 90),Z594,Z594⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6438,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),(R Z7570 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3454⟩,⟨⟨(R Z908 u26 26),(R Z5149 u78 78),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1943,Z6833,Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R Z7832 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4166 u78 78),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5502 u86 86),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u43 Z2218 43),(R Z7282 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u72 Z397 72),Z4604,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R (R Z1568 u78 78) u90 90),Z6064,(R (R Z1568 u78 78) u90 90),(R (R Z1568 u78 78) u90 90)⟩,⟨(R u45 Z2331 45),(R (R Z7397 u16 16) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3293⟩,⟨⟨(R u45 Z633 45),Z5020,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1777,(R (R Z6597 u30 30) u64 64),Z1777,Z1777⟩,⟨(R u49 Z2530 49),(R (R Z7642 u64 64) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3500⟩,⟨⟨Z991,(R Z5181 u78 78),Z991,Z991⟩,⟨Z1987,(R Z6908 u30 30),Z1987,Z1987⟩,(R u120 Z2771 120),Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3795,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z996,(R (R (R Z5209 u26 26) u86 86) u90 90),Z996,Z996⟩,⟨Z1992,(R Z6924 u16 16),Z1992,Z1992⟩,Z2787⟩,⟨⟨(R u72 Z179 72),(R Z4186 u78 78),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R (R Z1223 u23 23) u56 56),(R (R Z5601 u26 26) u90 90),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u43 Z2225 43),(R (R Z7298 u16 16) u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u60 Z3067 60)⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z4632,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨Z1575,(R Z6234 u16 16),Z1575,Z1575⟩,⟨(R u45 Z2336 45),(R Z7410 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u120 Z3304 120)⟩,⟨⟨(R u109 Z663 109),Z5041,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1782,Z6629,Z1782,Z1782⟩,⟨(R u113 Z2551 113),(R (R Z7651 u64 64) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z5275,Z1023,Z1023⟩,⟨Z2054,Z6963,Z2054,Z2054⟩,(R u120 Z2867 120)⟩,⟨⟨(R u65 Z227 65),(R (R Z4263 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u91 Z1394 91),(R (R Z5626 u26 26) u90 90),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2242,(R Z7325 u16 16),Z2242,Z2242⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z484 u26 26),(R Z4914 u78 78),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u87 Z1612 87),(R (R Z6289 u16 16) u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7440,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3339⟩,⟨⟨Z774,(R Z5082 u78 78),Z774,Z774⟩,⟨Z1856,(R (R Z6767 u16 16) u88 88),Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R Z7734 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1067,Z5381,Z1067,Z1067⟩,⟨(R u72 Z2093 72),Z7012,(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R u49 Z2908 49)⟩,⟨⟨(R u72 Z277 72),(R (R Z4437 u26 26) u90 90),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5720,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2277 107),(R Z7355 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3193⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4953 u26 26) u86 86) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1664,(R Z6400 u64 64),Z1664,Z1664⟩,⟨(R u49 Z2495 49),(R Z7502 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3415⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5121 u26 26) u78 78) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1888,Z6801,Z1888,Z1888⟩,⟨(R u120 Z2667 120),(R (R Z7781 u30 30) u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4119,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1186 87),(R Z5462 u86 86),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2199,(R Z7186 u16 16),Z2199,Z2199⟩,(R Z2993 u124 124)⟩,⟨⟨(R u87 Z343 87),(R (R Z4468 u26 26) u90 90),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1506,Z5862,Z1506,Z1506⟩,⟨(R u109 Z2319 109),(R Z7373 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z608,Z5003,Z608,Z608⟩,⟨Z1754,(R (R Z6460 u30 30) u88 88),Z1754,Z1754⟩,⟨(R u113 Z2518 113),(R Z7588 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3463⟩,⟨⟨Z936,(R Z5156 u78 78),Z936,Z936⟩,⟨Z1956,(R Z6851 u30 30),Z1956,Z1956⟩,Z2734,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1001,(R Z5220 u86 86),Z1001,Z1001⟩,⟨Z2006,Z6933,Z2006,Z2006⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨(R u72 Z185 72),(R (R Z4202 u26 26) u90 90),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1254,(R (R Z5607 u26 26) u90 90),Z1254,Z1254⟩,⟨(R u107 Z2229 107),(R Z7303 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4688,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z6244 u16 16),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u109 Z2356 109),(R Z7414 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3313 u124 124)⟩,⟨⟨(R Z693 u16 16),Z5050,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1818 107),(R Z6700 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),(R (R (R Z7659 u30 30) u64 64) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1030,(R (R (R Z5314 u26 26) u86 86) u90 90),Z1030,Z1030⟩,⟨(R u120 Z2078 120),(R (R Z6973 u30 30) u88 88),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R u120 Z2872 120)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4318 u26 26) u86 86) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u91 Z1409 91),(R (R Z5632 u26 26) u90 90),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u43 Z2246 43),(R (R Z7331 u16 16) u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z507 u78 78),(R Z4920 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u87 Z1618 87),(R Z6304 u88 88),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2457 u16 16),Z7448,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3357⟩,⟨⟨Z809,(R (R Z5093 u78 78) u86 86),Z809,Z809⟩,⟨Z1862,(R Z6773 u16 16),Z1862,Z1862⟩,⟨(R u113 Z2617 113),(R (R Z7740 u30 30) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1093 u86 86),Z5411,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z7026 u64 64),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u113 Z2934 113)⟩,⟨⟨Z315,(R (R Z4447 u26 26) u90 90),Z315,Z315⟩,⟨(R Z1489 u30 30),Z5746,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2306 45),(R Z7359 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3201⟩,⟨⟨Z565,(R Z4961 u86 86),Z565,Z565⟩,⟨(R Z1673 u88 88),(R Z6414 u30 30),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u113 Z2506 113),(R Z7522 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5138 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1898 45),Z6812,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2681,(R (R Z7786 u30 30) u64 64),Z2681,Z2681⟩,Z3684⟩⟩,⟨⟨⟨Z150,(R (R Z4132 u78 78) u86 86),Z150,Z150⟩,⟨(R u87 Z1190 87),(R Z5476 u86 86),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2204,(R Z7230 u88 88),Z2204,Z2204⟩,(R Z2997 u90 90)⟩,⟨⟨(R u72 Z383 72),Z4568,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1514,Z5978,Z1514,Z1514⟩,⟨(R u109 Z2324 109),(R Z7381 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3239⟩,⟨⟨Z615,Z5010,Z615,Z615⟩,⟨Z1769,(R (R Z6490 u64 64) u88 88),Z1769,Z1769⟩,⟨(R u49 Z2523 49),(R Z7601 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3488⟩,⟨⟨(R Z960 u27 27),(R Z5160 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1965,Z6859,Z1965,Z1965⟩,(R Z2756 u56 56),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1005,(R (R Z5238 u26 26) u90 90),Z1005,Z1005⟩,⟨Z2018,Z6938,Z2018,Z2018⟩,(R u120 (R u87 Z2817 87) 120)⟩,⟨⟨Z194,Z4224,Z194,Z194⟩,⟨(R Z1279 u26 26),(R (R Z5611 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2234 107),(R (R Z7308 u16 16) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u45 Z3115 45)⟩,⟨⟨Z455,Z4732,Z455,Z455⟩,⟨(R u91 (R u87 Z1603 87) 91),(R (R Z6257 u16 16) u30 30),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u109 Z2361 109),(R Z7423 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3320⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5063 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u107 Z1830 107),(R Z6719 u88 88),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2575,(R (R Z7666 u64 64) u88 88),Z2575,Z2575⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1037 u88 88),(R (R Z5344 u26 26) u90 90),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u120 (R u72 Z2085 72) 120),(R (R Z6981 u64 64) u88 88),(R u120 (R u72 Z2085 72) 120),(R u120 (R u72 Z2085 72) 120)⟩,(R u120 Z2880 120)⟩,⟨⟨Z256,(R Z4368 u86 86),Z256,Z256⟩,⟨Z1413,(R (R Z5641 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7336 u16 16) u88 88),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z512,Z4928,Z512,Z512⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6320,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2481,(R Z7456 u30 30),Z2481,Z2481⟩,Z3375⟩,⟨⟨Z813,(R (R Z5097 u78 78) u86 86),Z813,Z813⟩,⟨Z1876,(R Z6781 u88 88),Z1876,Z1876⟩,⟨(R u60 Z2637 60),(R Z7753 u64 64),(R u60 Z2637 60),(R u60 Z2637 60)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4077,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1101,(R (R (R Z5435 u26 26) u86 86) u90 90),Z1101,Z1101⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7060 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u60 Z2947 60)⟩,⟨⟨(R u87 (R u72 Z329 72) 87),(R (R Z4451 u26 26) u90 90),(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨Z1494,Z5760,Z1494,Z1494⟩,⟨(R u45 Z2310 45),(R (R Z7364 u16 16) u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3205⟩,⟨⟨(R Z588 u16 16),(R (R Z4981 u26 26) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6426,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2510 113),(R Z7567 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3439⟩,⟨⟨(R Z905 u26 26),(R Z5146 u78 78),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u109 Z1925 109),(R Z6824 u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2708 113),(R (R Z7796 u30 30) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3696⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4152 u78 78),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u87 Z1194 87),(R Z5489 u86 86),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2214 43),(R (R Z7264 u30 30) u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨(R u72 Z390 72),Z4586,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1549,(R Z6028 u64 64),Z1549,Z1549⟩,⟨(R u109 Z2328 109),(R (R Z7391 u16 16) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3262⟩,⟨⟨(R u45 Z622 45),Z5014,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1774,(R Z6573 u30 30),Z1774,Z1774⟩,⟨(R u49 Z2527 49),Z7614,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3495⟩,⟨⟨(R u91 Z982 91),(R Z5171 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1981,Z6871,Z1981,Z1981⟩,(R u120 Z2762 120),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1009,(R (R Z5242 u26 26) u90 90),Z1009,Z1009⟩,⟨Z2047,Z6954,Z2047,Z2047⟩,(R u120 Z2821 120)⟩,⟨⟨(R u1 Z213 1),Z4248,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1305 u90 90),(R (R Z5619 u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2238 107),(R (R Z7319 u16 16) u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3134 109)⟩,⟨⟨Z470,(R Z4910 u78 78),Z470,Z470⟩,⟨(R u87 Z1607 87),(R Z6273 u16 16),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7428 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3324⟩,⟨⟨(R Z748 u16 16),(R Z5078 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1847,Z6742,Z1847,Z1847⟩,⟨Z2600,(R Z7680 u88 88),Z2600,Z2600⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,(R (R Z5351 u26 26) u90 90),Z1042,Z1042⟩,⟨(R u120 Z2089 120),(R Z7000 u64 64),(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R u120 (R Z2890 u88 88) 120)⟩,⟨⟨(R Z270 u8 8),(R (R Z4430 u26 26) u90 90),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u91 Z1444 91),(R (R Z5652 u26 26) u90 90),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u107 Z2270 107),(R (R Z7341 u16 16) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3185⟩,⟨⟨(R u107 Z542 107),(R (R Z4939 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1654,Z6350,Z1654,Z1654⟩,⟨Z2485,(R Z7467 u64 64),Z2485,Z2485⟩,Z3385⟩,⟨⟨(R u72 Z823 72),(R (R (R Z5117 u26 26) u78 78) u90 90),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1884,Z6788,Z1884,Z1884⟩,⟨(R u120 Z2660 120),(R Z7770 u30 30),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4100,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1108,(R (R (R Z5442 u26 26) u86 86) u90 90),Z1108,Z1108⟩,⟨Z2176,(R Z7173 u16 16),Z2176,Z2176⟩,(R u60 Z2960 60)⟩,⟨⟨(R u87 (R u72 Z334 72) 87),(R (R Z4464 u26 26) u90 90),(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨Z1499,Z5802,Z1499,Z1499⟩,⟨(R u109 Z2314 109),(R (R (R Z7369 u16 16) u30 30) u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3209⟩,⟨⟨Z602,(R (R Z4986 u26 26) u90 90),Z602,Z602⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6442,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),(R Z7571 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3456⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R Z5150 u78 78),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1946,(R Z6839 u30 30),Z1946,Z1946⟩,⟨(R u113 Z2720 113),Z7835,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4168 u78 78),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5508 u86 86),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u43 Z2221 43),(R Z7286 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4616,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R (R Z1569 u78 78) u86 86),(R Z6068 u30 30),(R (R Z1569 u78 78) u86 86),(R (R Z1569 u78 78) u86 86)⟩,⟨(R u45 Z2332 45),(R Z7399 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3294⟩,⟨⟨(R u45 Z634 45),Z5024,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1778,(R (R Z6598 u30 30) u64 64),Z1778,Z1778⟩,⟨(R u49 Z2531 49),(R (R Z7643 u30 30) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3501⟩,⟨⟨Z992,(R Z5182 u78 78),Z992,Z992⟩,⟨Z1988,(R Z6917 u16 16),Z1988,Z1988⟩,(R u120 Z2772 120),Z3774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26910 ok26910)
