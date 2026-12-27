import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s38058 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303956250849) (lf 1098994320709419076) (lf 57349)) (node (lf 128104447385737) (lf 1135009369000722467) (lf 882796790993518630) (lf 128104447385737)) (node (lf 114912455598217) (lf 1135012667535654942) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 131954281152576) (lf 16443580645) (lf 16443580645))) (node (node (lf 110510650499207) (lf 3326247) (lf 1071931485487235080) (lf 110510650499207)) (node (lf 12550824083) (lf 9664053278) (lf 882809985133166640) (lf 12550824083)) (node (lf 53331750412365) (lf 8265069178910537269288) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040960235) (lf 1004407179635572744) (lf 16040960235) (lf 16040960235))) (node (node (lf 1243039678253408260) (lf 3375457) (lf 104457765781516) (lf 1243039678253408260)) (node (lf 106115288719529) (lf 1080973871396290632) (lf 1044942872669356092) (lf 106115288719529)) (node (lf 1827033) (lf 1008908577555300398) (lf 1827033) (lf 1827033)) (node (lf 62129722499121) (lf 116009482977316) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 303139) (lf 878304192119652376) (lf 855761998687207438) (lf 303139)) (node (lf 35738222010417) (lf 7600923333064909127704) (lf 35738222010417) (lf 35738222010417)) (node (lf 6241820749) (lf 9150593966940080570422) (lf 6241820749) (lf 6241820749)) (node (lf 16712130791) (lf 127557509644336) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1335435) (lf 3285391) (lf 140753864646772) (lf 1335435)) (node (lf 837764100167843978) (lf 13087801408) (lf 1153029267886997542) (lf 837764100167843978)) (node (lf 15772262603) (lf 1135030259721961502) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 8265069198701746569292) (lf 15638257863) (lf 15638257863))) (node (node (lf 1812045835) (lf 3309875) (lf 855758700152324104) (lf 1812045835)) (node (lf 134152768077988) (lf 927833891879370792) (lf 1062977062656868400) (lf 134152768077988)) (node (lf 123709085573265) (lf 123156845821998) (lf 123709085573265) (lf 123709085573265)) (node (lf 13429788193594314408012) (lf 116009885581324) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 2080563207) (lf 3342697) (lf 114354578489356) (lf 2080563207)) (node (lf 67624193466427) (lf 1135030261064368224) (lf 7674728344649111994430) (lf 67624193466427)) (node (lf 5973385289) (lf 1008918473160097838) (lf 5973385289) (lf 5973385289)) (node (lf 141303419314385) (lf 122606686961702) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 15369314469) (lf 107215269134366) (lf 8781713106670514438158) (lf 15369314469)) (node (lf 1630403) (lf 8265096191712208519192) (lf 1630403) (lf 1630403)) (node (lf 778271) (lf 8265042167208377647162) (lf 778271) (lf 778271)) (node (lf 141303956283625) (lf 1071972721737187378) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 11074084997) (lf 3260685) (lf 7231763262812585050120) (lf 11074084997)) (node (lf 26941189316623) (lf 1008919579315667022) (lf 1153022671085568042) (lf 26941189316623)) (node (lf 100344827939109294114947084) (lf 954855485616799784) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807456308923179341512744) (lf 9298167936022699835476) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 43432789794827) (lf 3408193) (lf 8707800026287440527368) (lf 43432789794827)) (node (lf 105015777091751) (lf 1409168) (lf 1153055656971763762) (lf 105015777091751)) (node (lf 8855446076609772716176) (lf 1116994973712973882) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 139104127590573) (lf 127558314950668) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330573028832560988168) (lf 3277173) (lf 140753461166092) (lf 10330573028832560988168)) (node (lf 855786745484361882) (lf 6715371531134182948888) (lf 1153051260133146692) (lf 855786745484361882)) (node (lf 14564270233) (lf 16107044910) (lf 14564270233) (lf 14564270233)) (node (lf 2007157) (lf 140751649685542) (lf 2007157) (lf 2007157))) (node (node (lf 1035927981128999074) (lf 11274838056) (lf 7674593222366639472676) (lf 1035927981128999074)) (node (lf 8412670172896167502018) (lf 1008898681950502942) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876647) (lf 131953878499386) (lf 876647) (lf 876647)) (node (lf 8389615731) (lf 1098994319904112696) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 6789149491433807593480) (lf 11208351879)) (node (lf 62125695688745) (lf 15033172035) (lf 140749434142768) (lf 62125695688745)) (node (lf 61028331806735) (lf 9297996775047603634216) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905372803241) (lf 116010825539640) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14026940559) (lf 3457357) (lf 90163174998028) (lf 14026940559)) (node (lf 35737953558569) (lf 918836588229263418) (lf 8560226100085774745656) (lf 35737953558569)) (node (lf 134704738771093) (lf 1080987067414872160) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192058063) (lf 122605076447246) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12550627475) (lf 3383707) (lf 828740400520232974) (lf 12550627475)) (node (lf 35738356146207) (lf 1008889885857529880) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056413) (lf 8855301946572114755638) (lf 2056413) (lf 2056413)) (node (lf 16443662549) (lf 1071972721200316458) (lf 16443662549) (lf 16443662549))) (node (node (lf 26940786647049) (lf 116561319460910) (lf 1153025969217847332) (lf 26940786647049)) (node (lf 40136939708425) (lf 864791188308672542) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 7822347334334842257472) (lf 1925283) (lf 1925283)) (node (lf 14020088513050138345532) (lf 134154579509308) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 548871) (lf 1157563659344281792) (lf 140751650029648) (lf 548871)) (node (lf 1044928033423917192) (lf 900825489529700416) (lf 1071947978161651750) (lf 1044928033423917192)) (node (lf 128107132035209) (lf 1008918473160097822) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676933) (lf 8265060189303468556360) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370117) (lf 3260715) (lf 7231925392399170682888) (lf 110511187370117)) (node (lf 8929061901273685835922) (lf 112159850332190) (lf 1098982770468175920) (lf 8929061901273685835922)) (node (lf 62128917192783) (lf 116559507521576) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846282987) (lf 936823495659749384) (lf 16846282987) (lf 16846282987))) (node (node (lf 1253525) (lf 3490145) (lf 129749620228108) (lf 1253525)) (node (lf 136901614297241) (lf 1008918476381487180) (lf 1044949469739221052) (lf 136901614297241)) (node (lf 1728711) (lf 900825483422728238) (lf 1728711) (lf 1728711)) (node (lf 13577312605488510795824) (lf 122606552842276) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1351843) (lf 1116999920173121560) (lf 1071934784022216718) (lf 1351843)) (node (lf 1441187619047669808) (lf 9150449835259330035736) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305037) (lf 131953610063926) (lf 15101305037) (lf 15101305037)) (node (lf 2039929) (lf 130856849883184) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1089541) (lf 3350935) (lf 74770012012552) (lf 1089541)) (node (lf 1053944578863022218) (lf 1008916280780783688) (lf 8781713119864653971494) (lf 1053944578863022218)) (node (lf 8634004080183119200394) (lf 16643981342) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781927) (lf 9298167931624653324364) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 3178809) (lf 1062924286098374664) (lf 11476787339)) (node (lf 1499191) (lf 1116985076229275688) (lf 140753326932016) (lf 1499191)) (node (lf 114912724066449) (lf 837769597792239670) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507057873101) (lf 122607492284428) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12282175639) (lf 3260781) (lf 1044939574134423564) (lf 12282175639)) (node (lf 33539064422427) (lf 16107307120) (lf 1153035866567475262) (lf 33539064422427)) (node (lf 8120967257) (lf 1008919572671741998) (lf 8120967257) (lf 8120967257)) (node (lf 1153054011731837136) (lf 1004403883113906214) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1368103) (lf 131954482479134) (lf 1153014973027663892) (lf 1368103)) (node (lf 42336097181701) (lf 9150593950447406153752) (lf 42336097181701) (lf 42336097181701)) (node (lf 12986944728738600517712) (lf 112162668904506) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905641238713) (lf 122607895019576) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13221798021) (lf 3244303) (lf 1152999579059339272) (lf 13221798021)) (node (lf 61026184060943) (lf 1008922877850550356) (lf 1153025969620500522) (lf 61026184060943)) (node (lf 130305886871749) (lf 11274666024) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803303) (lf 9298276022413756923988) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9961448981879698046982) (lf 3547567) (lf 1153049057083326472) (lf 9961448981879698046982)) (node (lf 135802102669479) (lf 113259361976366) (lf 1062950674377441336) (lf 135802102669479)) (node (lf 1745107) (lf 1008916279237279816) (lf 1745107) (lf 1745107)) (node (lf 9298240007368016167084) (lf 134155384815628) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 101715094462601) (lf 3408249) (lf 7231862345302922264590) (lf 101715094462601)) (node (lf 1126002723126591642) (lf 8264898033328603856920) (lf 8781695128555888640080) (lf 1126002723126591642)) (node (lf 761931) (lf 7084387493895012302902) (lf 761931) (lf 761931)) (node (lf 68727597867093) (lf 950357389318963242) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1384489) (lf 123158389948512) (lf 855774093315014692) (lf 1384489)) (node (lf 8412670172895966150788) (lf 1409054) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942115) (lf 7600959383852160712768) (lf 942115) (lf 942115)) (node (lf 16980599027) (lf 104459175182396) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 7305658333200028598407) (lf 3490079) (lf 6789167505832317108232) (lf 7305658333200028598407)) (node (lf 11216124835161333678120) (lf 16107044931) (lf 936849882931986480) (lf 11216124835161333678120)) (node (lf 100949364644900102929432590) (lf 7822284270745919422504) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150666052579048063144) (lf 1004380791356112904) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3422724115) (lf 3375445) (lf 1071946878649925644) (lf 3422724115)) (node (lf 66524279136297) (lf 918839886764146752) (lf 8781695115361749106744) (lf 66524279136297)) (node (lf 9003002018649834406036) (lf 16107536496) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 131957436268750) (lf 1044957718626762766) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 14765211796) (lf 13087637648) (lf 1044913185855242254) (lf 14765211796)) (node (lf 34638307647519) (lf 7084369463003828371480) (lf 34638307647519) (lf 34638307647519)) (node (lf 1826971) (lf 7527172402059630149686) (lf 1826971) (lf 1826971)) (node (lf 16712114405) (lf 140752455024682) (lf 16712114405) (lf 16712114405))) (node (node (lf 57727112224777) (lf 837769590141796387) (lf 8560226089090658467876) (lf 57727112224777)) (node (lf 44535120437257) (lf 864793387331960862) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 9298086860234290741312) (lf 1876069) (lf 1876069)) (node (lf 141304224653533) (lf 17180647484) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1138821) (lf 9482761497348356702400) (lf 1099005866588143720) (lf 1138821)) (node (lf 58827831894059) (lf 1008913531800387648) (lf 8560118003799113007142) (lf 58827831894059)) (node (lf 8560226109437932765320) (lf 1008919572671741982) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15369543845) (lf 113263120072776) (lf 15369543845) (lf 15369543845))) (node (node (lf 6198790635083801870468) (lf 3211569) (lf 7010591485112017682440) (lf 6198790635083801870468)) (node (lf 12013838485) (lf 131951059927070) (lf 1062957271447273520) (lf 12013838485)) (node (lf 62128917192777) (lf 123156577386536) (lf 62128917192777) (lf 62128917192777)) (node (lf 15772246187) (lf 1062972116733624328) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220741) (lf 3228003) (lf 855785088431357964) (lf 1220741)) (node (lf 16711622825) (lf 1008919575893114958) (lf 1062977062656868412) (lf 16711622825)) (node (lf 2023647) (lf 1008911876090232878) (lf 2023647) (lf 2023647)) (node (lf 141303419363565) (lf 1004417077119418404) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1351717) (lf 10201096216) (lf 7674728318260832927758) (lf 1351717)) (node (lf 17248559295) (lf 8265042148516679974936) (lf 17248559295) (lf 17248559295)) (node (lf 16980353237) (lf 7527136375461634375738) (lf 16980353237) (lf 16980353237)) (node (lf 13872496543863466164312) (lf 17181696048) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 936823494652559368) (lf 4630585349)) (node (lf 15839109290) (lf 13422362659) (lf 93462515286058) (lf 15839109290)) (node (lf 44535388872717) (lf 1080958479844114472) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454243913) (lf 138552156323916) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 909820593553129611) (lf 3506491) (lf 8560145008904202862600) (lf 909820593553129611)) (node (lf 34638307680295) (lf 100067102031926) (lf 7010591508201761865778) (lf 34638307680295)) (node (lf 132506252353737) (lf 1116992774689718326) (lf 132506252353737) (lf 132506252353737)) (node (lf 130307900154029) (lf 14965768204) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1253401) (lf 3285391) (lf 1098986069003108364) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 83565970964504) (lf 1153051259730493502) (lf 94905178124558541550665754)) (node (lf 8120901657) (lf 1117009263874179118) (lf 8120901657) (lf 8120901657)) (node (lf 7986913395) (lf 950367284655325222) (lf 7986913395) (lf 7986913395))) (node (node (lf 88859811084653856798556166) (lf 837761893560287267) (lf 140747420958740) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 9298275989428408090648) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 8265096210403906191418) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 136904835801273) (lf 950373882933149752) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 2617319431) (lf 3277077) (lf 6125057697579801018376) (lf 2617319431)) (node (lf 34637770743823) (lf 14228414548) (lf 8560226092389193351210) (lf 34637770743823)) (node (lf 130306960629957) (lf 9150404808059149271080) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835915945) (lf 131956428636256) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113809185431687) (lf 3260741) (lf 747675606019325964) (lf 113809185431687)) (node (lf 135802505322663) (lf 136349106503726) (lf 8560145035292481929272) (lf 135802505322663)) (node (lf 1744981) (lf 1008918478260535372) (lf 1744981) (lf 1744981)) (node (lf 9298240007367613317292) (lf 1004393985898496014) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7969822186296669536392) (lf 3539321) (lf 747675607495917582) (lf 7969822186296669536392)) (node (lf 173731159187514) (lf 819749700382408728) (lf 1153051260938453072) (lf 173731159187514)) (node (lf 679963) (lf 8264979114614571089974) (lf 679963) (lf 679963)) (node (lf 13724918087124272316500) (lf 122606955495466) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 57727112241189) (lf 1409091) (lf 1071946878650023972) (lf 57727112241189)) (node (lf 13893181639) (lf 112155286683678) (lf 13893181639) (lf 13893181639)) (node (lf 1990885) (lf 109964048269376) (lf 1990885) (lf 1990885)) (node (lf 16846250171) (lf 116012436029500) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 40134926082057) (lf 3227941) (lf 8560054936911655288840) (lf 40134926082057)) (node (lf 1466419) (lf 16913031292) (lf 104457765879856) (lf 1466419)) (node (lf 131405532717199) (lf 105564391079976) (lf 131405532717199) (lf 131405532717199)) (node (lf 9150666052578913616040) (lf 950352988990685192) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12013707411) (lf 3490133) (lf 855775192826560524) (lf 12013707411)) (node (lf 66524816023577) (lf 1080969473349779520) (lf 1153055657374416952) (lf 66524816023577)) (node (lf 974937) (lf 864791188308672558) (lf 974937) (lf 974937)) (node (lf 62129856946281) (lf 140752454795278) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10551960982613777367054) (lf 123158389719136) (lf 140747018207246) (lf 10551960982613777367054)) (node (lf 105565935583414) (lf 9297978751853001097240) (lf 105565935583414) (lf 105565935583414)) (node (lf 2056395) (lf 8265060179407863906358) (lf 2056395) (lf 2056395)) (node (lf 16980549845) (lf 122607894986800) (lf 16980549845) (lf 16980549845))) (node (node (lf 57728185999369) (lf 12214255651) (lf 1153035864822644772) (lf 57728185999369)) (node (lf 99135754527527676485877828) (lf 1116994970222805022) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258149) (lf 9150539929242110165056) (lf 7047258149) (lf 7047258149)) (node (lf 1153060609606910172) (lf 1044957721847988286) (lf 1153060609606910172) (lf 1153060609606910172))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 140753327775852) (lf 1204359)) (node (lf 10994736881380117200906) (lf 1135012670153392192) (lf 1071947978161750054) (lf 10994736881380117200906)) (node (lf 1663051) (lf 1135023662652096542) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 123158724870216) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454317793767399558) (lf 3162419) (lf 8707691939896383438856) (lf 7379454317793767399558)) (node (lf 16443187365) (lf 837761899331797032) (lf 1062963868517138480) (lf 16443187365)) (node (lf 123709085573321) (lf 136350717116456) (lf 123709085573321) (lf 123709085573321)) (node (lf 68727060930637) (lf 122605478772748) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1237015) (lf 3211625) (lf 1071957873766367244) (lf 1237015)) (node (lf 1531963) (lf 1135023663994601556) (lf 1099008059235991612) (lf 1531963)) (node (lf 2023575) (lf 12885426222) (lf 2023575) (lf 2023575)) (node (lf 141303419363537) (lf 140752454975524) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1315106069256880132) (lf 107213658325022) (lf 9002947934765865107470) (lf 1315106069256880132)) (node (lf 565315) (lf 9298077831044803428376) (lf 565315) (lf 565315)) (node (lf 2072797) (lf 8855301948771138011194) (lf 2072797) (lf 2072797)) (node (lf 13872496542763149099064) (lf 1004407182454145074) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 2483200005) (lf 3326217) (lf 6124958618387998687240) (lf 2483200005)) (node (lf 34637904994347) (lf 1008918479804039244) (lf 140748897255466) (lf 34637904994347)) (node (lf 59928551661581) (lf 819747494782418984) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642281) (lf 123159127523406) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 147339658502154) (lf 3277117) (lf 7674728314962298044424) (lf 147339658502154)) (node (lf 93696104703966975552176150) (lf 113261241565262) (lf 7674701316454277955634) (lf 93696104703966975552176150)) (node (lf 8265082710607389065360) (lf 900822191598796858) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 139104396091597) (lf 122608700391436) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10330428896601853558792) (lf 3482023) (lf 1098992666072973324) (lf 10330428896601853558792)) (node (lf 105015911211163) (lf 1008889885857398808) (lf 1153035866970128452) (lf 105015911211163)) (node (lf 14564368537) (lf 1117015860944044078) (lf 14564368537) (lf 14564368537)) (node (lf 16846348531) (lf 1062972118746890278) (lf 16846348531) (lf 16846348531))) (node (node (lf 127005875314855) (lf 918826688061136936) (lf 747687701318516772) (lf 127005875314855)) (node (lf 125907840344261) (lf 837761893560287262) (lf 125907840344261) (lf 125907840344261)) (node (lf 843877) (lf 9150593969139103825978) (lf 843877) (lf 843877)) (node (lf 9187586568371679461560) (lf 1062965522885083192) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 10134560903) (lf 3424537) (lf 8560027915313891016712) (lf 10134560903)) (node (lf 61027123585063) (lf 1135030259721961507) (lf 936846584397054000) (lf 61027123585063)) (node (lf 1062970472298815690) (lf 7600896320263237877800) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 136904835899593) (lf 9298276037806919712880) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113259362508934) (lf 3457353) (lf 936826793187459084) (lf 113259362508934)) (node (lf 9076626847213796245654) (lf 864791193677463606) (lf 8560172056890246201400) (lf 9076626847213796245654)) (node (lf 102762974726248130400632900) (lf 1008922876307046484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856700463) (lf 950357387439915022) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3959676955) (lf 3391869) (lf 1153012773601722382) (lf 3959676955)) (node (lf 35738356244527) (lf 11543969816) (lf 1153051262549065832) (lf 35738356244527)) (node (lf 104576584825608356753915930) (lf 7379562420672666271798) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641320661) (lf 950373881993625642) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 31338833174537) (lf 105564055535662) (lf 1153022670682914852) (lf 31338833174537)) (node (lf 13893165191) (lf 136347495284766) (lf 13893165191) (lf 13893165191)) (node (lf 1990887) (lf 8855355995265201438784) (lf 1990887) (lf 1990887)) (node (lf 68727329366077) (lf 129756532932668) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 79791760605869319544422404) (lf 3162407) (lf 882780298319101960) (lf 79791760605869319544422404)) (node (lf 11289920815357025861650) (lf 1008889889079164952) (lf 129749620326448) (lf 11289920815357025861650)) (node (lf 8781650092566125265038) (lf 8265060171711282511912) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315742763) (lf 950360685572194312) (lf 7315742763) (lf 7315742763))) (node (node (lf 46730922074117) (lf 3359067) (lf 93461709930508) (lf 46730922074117)) (node (lf 12953526455) (lf 918844284810657864) (lf 1062953972912341052) (lf 12953526455)) (node (lf 581655) (lf 1135007169977434158) (lf 581655) (lf 581655)) (node (lf 62129856913457) (lf 116008409333780) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1581201) (lf 1335440) (lf 9002812826777043746830) (lf 1581201)) (node (lf 1581121) (lf 9297996766251510611992) (lf 1581121) (lf 1581121)) (node (lf 1810525) (lf 8855392018564662329398) (lf 1810525) (lf 1810525)) (node (lf 8121147447) (lf 116011630624816) (lf 8121147447) (lf 8121147447))) (node (node (lf 128105521160359) (lf 878307492936286266) (lf 1153014974235623462) (lf 128105521160359)) (node (lf 128106595147973) (lf 927847081589604382) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564549) (lf 9150593972437638709312) (lf 7852564549) (lf 7852564549)) (node (lf 141304224751841) (lf 140752455188542) (lf 141304224751841) (lf 141304224751841)))))) (node (node (node (node (node (lf 90117) (lf 141303956250817) (lf 140751649931332) (lf 90117)) (node (lf 128105521160329) (lf 1135009369000796218) (lf 936839987327270950) (lf 128105521160329)) (node (lf 128107668906181) (lf 12885426206) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241477) (lf 9298276011418640646208) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187370119) (lf 3162411) (lf 140746615554056) (lf 110511187370119)) (node (lf 16308986035) (lf 100065222246430) (lf 936853181466918960) (lf 16308986035)) (node (lf 62127843434573) (lf 113260972589096) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846266603) (lf 950367282642059272) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268876947) (lf 3408225) (lf 107756703318028) (lf 10268876947)) (node (lf 136902151184567) (lf 1135017066924834888) (lf 1062957271447273532) (lf 136902151184567)) (node (lf 1777863) (lf 1080966172666970158) (lf 1777863) (lf 1777863)) (node (lf 62129454063665) (lf 122606552743972) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 319523) (lf 900827138058944536) (lf 882783596854083598) (lf 319523)) (node (lf 11806208975238779568176) (lf 7822284261949826400280) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8389369941) (lf 9298167919530025418806) (lf 8389369941) (lf 8389369941)) (node (lf 16712130743) (lf 127558314950704) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1597579) (lf 3293443) (lf 140753864745076) (lf 1597579)) (node (lf 1053944578930204834) (lf 918844288233209928) (lf 8560226090190170095654) (lf 1053944578930204834)) (node (lf 13758980235) (lf 15033171998) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 116561923440716) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885787659) (lf 3359031) (lf 882780298319200264) (lf 2885787659)) (node (lf 134152768077972) (lf 954855489643642920) (lf 1071984262045827120) (lf 134152768077972)) (node (lf 132505178595473) (lf 131952938975278) (lf 132505178595473) (lf 132505178595473)) (node (lf 13429788191944845590604) (lf 122606955347980) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3691241495) (lf 3178861) (lf 129749620326412) (lf 3691241495)) (node (lf 33539064487979) (lf 15033565280) (lf 8560172060188781084734) (lf 33539064487979)) (node (lf 8120901717) (lf 1080976068271767598) (lf 8120901717) (lf 8120901717)) (node (lf 9445818464107210014928) (lf 950357389050527782) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11611185285) (lf 109964249595934) (lf 1153051256509267982) (lf 11611185285)) (node (lf 1663171) (lf 9150539907251877609496) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 8855337977568157040698) (lf 1843423) (lf 1843423)) (node (lf 141303956283609) (lf 1098994319501459506) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 13221568645) (lf 3293453) (lf 7674485120582419595272) (lf 13221568645)) (node (lf 61026184060967) (lf 13826023502) (lf 1071950177185005610) (lf 61026184060967)) (node (lf 100344827939109294114897932) (lf 1008898681950552104) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807751456828358694338600) (lf 123159530176596) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 25840603750407) (lf 3440961) (lf 8781587002582412951560) (lf 25840603750407)) (node (lf 105015777091735) (lf 100065222246446) (lf 855785088431390776) (lf 105015777091735)) (node (lf 1728595) (lf 12483657786) (lf 1728595) (lf 1728595)) (node (lf 130307497500845) (lf 129757338238988) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10330573028832560971784) (lf 3309941) (lf 140753863868428) (lf 10330573028832560971784)) (node (lf 1126004372998078634) (lf 6862945483724127797272) (lf 1153052359644790852) (lf 1126004372998078634)) (node (lf 16711884953) (lf 1135043453861691438) (lf 16711884953) (lf 16711884953)) (node (lf 68727597867123) (lf 140752454991910) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1035920284480454790) (lf 107215270019136) (lf 8560036937906308562980) (lf 1035920284480454790)) (node (lf 7822338331541218279556) (lf 1116985074618007582) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942183) (lf 136351925076026) (lf 942183) (lf 942183)) (node (lf 8389615675) (lf 1099000916973879352) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 7674593206973476683784) (lf 13355835527)) (node (lf 62126769446959) (lf 15033983072) (lf 101159096746032) (lf 62126769446959)) (node (lf 100949364644900102929465414) (lf 102265856147496) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132506789159081) (lf 17181696083) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14026940553) (lf 3359055) (lf 90163980304396) (lf 14026940553)) (node (lf 35737953558553) (lf 1080966174814896186) (lf 8707800052675719594040) (lf 35737953558553)) (node (lf 134704470204565) (lf 1135030262943416416) (lf 134704470204565) (lf 134704470204565)) (node (lf 1080995317913796814) (lf 1004407180038225934) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12550627467) (lf 136352529055779) (lf 78069352497166) (lf 12550627467)) (node (lf 34638576148527) (lf 1134990677302951960) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810587) (lf 9150449851752004452406) (lf 1810587) (lf 1810587)) (node (lf 139104933028069) (lf 1071979318270083114) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 57727649128485) (lf 131954482479150) (lf 7674728330355460833316) (lf 57727649128485)) (node (lf 57729796874311) (lf 918834384642424862) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990851) (lf 8265069192104676802624) (lf 1990851) (lf 1990851)) (node (lf 141304224768237) (lf 134155384815676) (lf 141304224768237) (lf 141304224768237))))) (node (node (node (node (lf 155659) (lf 1157563659344150720) (lf 140752455336016) (lf 155659)) (node (lf 1044936279962468488) (lf 900827140743299136) (lf 1098969576328527910) (lf 1044936279962468488)) (node (lf 128107668906121) (lf 1117004865827602462) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676901) (lf 8855355999663247949896) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187435657) (lf 3309867) (lf 7674647250169005228040) (lf 110511187435657)) (node (lf 12416606373) (lf 113259361976350) (lf 140750239547440) (lf 12416606373)) (node (lf 53331750395977) (lf 8855446054063609479208) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943819) (lf 1004417075240370184) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295441557) (lf 3514795) (lf 130849266073612) (lf 14295441557)) (node (lf 12953526441) (lf 1080976070419546188) (lf 1062963868517138492) (lf 12953526441)) (node (lf 2023635) (lf 918839882200645678) (lf 2023635) (lf 2023635)) (node (lf 13577312605488242360368) (lf 1004407181514620964) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1368227) (lf 1135014318682636312) (lf 140747018305550) (lf 1368227)) (node (lf 1441187618913452080) (lf 9298023787849274884120) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16980386013) (lf 136351656640566) (lf 16980386013) (lf 16980386013)) (node (lf 66528440393833) (lf 134154579509296) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 872488965) (lf 3514795) (lf 828737101985054728) (lf 872488965)) (node (lf 130303739125925) (lf 1080973874818842696) (lf 1153051258119880742) (lf 130303739125925)) (node (lf 1679437) (lf 16912449566) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 123158993305676) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 3277113) (lf 140746615652360) (lf 13624270987)) (node (lf 34638441930803) (lf 1134999474738790440) (lf 1099009158747635760) (lf 34638441930803)) (node (lf 132506252353741) (lf 900819992575541302) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057873069) (lf 116010825220108) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12282159251) (lf 3309933) (lf 140750239547404) (lf 12282159251)) (node (lf 34638576115755) (lf 16644178040) (lf 8707908142365311565886) (lf 34638576115755)) (node (lf 6510288921) (lf 1080977167783411758) (lf 6510288921) (lf 6510288921)) (node (lf 1153054011731804368) (lf 116009617293350) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 30239724216359) (lf 136352529055774) (lf 936830091722620948) (lf 30239724216359)) (node (lf 55531042054213) (lf 9298167903037351002136) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600517712) (lf 8855364999165921312826) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956185305) (lf 1004407182856798264) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 882795696851320965) (lf 3293455) (lf 6789068426640514777096) (lf 882795696851320965)) (node (lf 34637770743847) (lf 1080980471888609364) (lf 7674728333653995716650) (lf 34637770743847)) (node (lf 121510062301381) (lf 6863008542915004121128) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789404873) (lf 136353669906516) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961593097067773902854) (lf 3178821) (lf 1153051256106614792) (lf 9961593097067773902854)) (node (lf 105015642841255) (lf 116557896908846) (lf 140749836877880) (lf 105015642841255)) (node (lf 1728707) (lf 1135017068803883080) (lf 1728707) (lf 1728707)) (node (lf 8855504637150434525356) (lf 17181597708) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268876937) (lf 3424633) (lf 7674584203072756809742) (lf 10268876937)) (node (lf 68723839311931) (lf 9150341748868272947224) (lf 9003056057440805912656) (lf 68723839311931)) (node (lf 1007709) (lf 7379535399074901999670) (lf 1007709) (lf 1007709)) (node (lf 66528306045013) (lf 1004400584847409194) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 26940786663461) (lf 131952938975299) (lf 882795691481890852) (lf 26940786663461)) (node (lf 5302198343) (lf 100059182383134) (lf 5302198343) (lf 5302198343)) (node (lf 106994141370981130044981282) (lf 7822320312737077985344) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980599019) (lf 122608297689148) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1122313) (lf 3522847) (lf 765686707470549000) (lf 1122313)) (node (lf 1369155862660497448) (lf 16107724912) (lf 1044936275599491120) (lf 1369155862660497448)) (node (lf 131405666967755) (lf 8265006128515753967656) (lf 131405666967755) (lf 131405666967755)) (node (lf 8855486620552901755048) (lf 1004392885984198664) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3422740499) (lf 3391829) (lf 140748494503948) (lf 3422740499)) (node (lf 66524279136281) (lf 927847086018904128) (lf 1153049060304551992) (lf 66524279136281)) (node (lf 9002984002601856041108) (lf 16644407416) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 131957436235982) (lf 1062965520066510862) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10551960965571011592206) (lf 13087408174) (lf 1062927584633159694) (lf 10551960965571011592206)) (node (lf 106115691405495) (lf 7822239225953552613400) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728715) (lf 8265042165009354391606) (lf 1728715) (lf 1728715)) (node (lf 16712114389) (lf 116010422517808) (lf 16712114389) (lf 16712114389))) (node (node (lf 31339370061833) (lf 837769590745808950) (lf 8707800041680603316260) (lf 31339370061833)) (node (lf 57730333745221) (lf 918836583665713182) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315726437) (lf 113262583201856) (lf 7315726437) (lf 7315726437)) (node (lf 139104664527069) (lf 17181696060) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 140753059438696) (lf 1204357)) (node (lf 10994520702000933650442) (lf 1080969474624847936) (lf 1153022670817132582) (lf 10994520702000933650442)) (node (lf 8560262138234951729288) (lf 1135020364117164062) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892455) (lf 8265096218100487585864) (lf 1892455) (lf 1892455))) (node (node (lf 7379382255801213173892) (lf 3244337) (lf 7231952413996934955016) (lf 7379382255801213173892)) (node (lf 16443138213) (lf 138548129792030) (lf 1071964470836232240) (lf 16443138213)) (node (lf 114912858317001) (lf 9298239969427482083368) (lf 114912858317001) (lf 114912858317001)) (node (lf 1941613) (lf 1098994316682887176) (lf 1941613) (lf 1941613))) (node (node (lf 14295408773) (lf 3260771) (lf 882806686598234124) (lf 14295408773)) (node (lf 16711622809) (lf 1080977169931173966) (lf 1071984262045827132) (lf 16711622809)) (node (lf 1826967) (lf 1080969471201902638) (lf 1826967) (lf 1826967)) (node (lf 132507192107217) (lf 1044957720103157796) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1315073083908046852) (lf 13087473688) (lf 8781532962685419290638) (lf 1315073083908046852)) (node (lf 17248559289) (lf 109961363914776) (lf 17248559289) (lf 17248559289)) (node (lf 1810645) (lf 7600923351756606799930) (lf 1810645) (lf 1810645)) (node (lf 13872496543863466164280) (lf 950360688390766642) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 1071931485486940168) (lf 1409392645)) (node (lf 129753983303844) (lf 13422362691) (lf 882798990016774186) (lf 129753983303844)) (node (lf 51132727140365) (lf 1116987276863143976) (lf 51132727140365) (lf 51132727140365)) (node (lf 66527500755017) (lf 116562057658446) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 147335430619140) (lf 3178813) (lf 8707718961494147710984) (lf 147335430619140)) (node (lf 93694038668630720082395158) (lf 105564660170816) (lf 1153022671622438962) (lf 93694038668630720082395158)) (node (lf 123709085524113) (lf 1135007173199233078) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104396091621) (lf 116011227922444) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13745439023113) (lf 3342703) (lf 140750642249740) (lf 13745439023113)) (node (lf 94905178124558541550600218) (lf 864774695634059288) (lf 1153052359242137662) (lf 94905178124558541550600218)) (node (lf 15101272277) (lf 1135023662652096558) (lf 15101272277) (lf 15101272277)) (node (lf 7852679219) (lf 950373881725190182) (lf 7852679219) (lf 7852679219))) (node (node (lf 88859811120682653817520134) (lf 837761900606865448) (lf 8781587009179482718228) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 136349643374616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17248821465) (lf 8855392020763685584954) (lf 17248821465) (lf 17248821465)) (node (lf 9445854497302812360920) (lf 1004417078461595704) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 4764803079) (lf 3293461) (lf 738665108900970504) (lf 4764803079)) (node (lf 61027123585067) (lf 14228676692) (lf 1153035865225297962) (lf 61027123585067)) (node (lf 8707854109071898132676) (lf 100066832859176) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108608430249) (lf 9298276029010826690656) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 79174434898054) (lf 3342661) (lf 78068546912268) (lf 79174434898054)) (node (lf 7010591510958326464662) (lf 138548129792046) (lf 8707718987882426777656) (lf 7010591510958326464662)) (node (lf 64327403610133) (lf 1080976072298594380) (lf 64327403610133) (lf 64327403610133)) (node (lf 1957999) (lf 950352989393338382) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 3187075) (lf 7674593210272011567118) (lf 1269787)) (node (lf 173731159212093) (lf 1080958478770372632) (lf 1153052360450097232) (lf 173731159212093)) (node (lf 1007691) (lf 8855274924974350483510) (lf 1007691) (lf 1007691)) (node (lf 13724936101522781798484) (lf 950363986388828202) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 31339370061863) (lf 1597612) (lf 1098968476816900132) (lf 31339370061863)) (node (lf 15503794375) (lf 116553870065694) (lf 15503794375) (lf 15503794375)) (node (lf 1876163) (lf 7600977398250670227520) (lf 1876163) (lf 1876163)) (node (lf 1135045111048913082) (lf 122609505796156) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 9740061028098481635332) (lf 3260709) (lf 828737101985349640) (lf 9740061028098481635332)) (node (lf 11289668611578869858322) (lf 83572547633176) (lf 107756703416368) (lf 11289668611578869858322)) (node (lf 8781650092566125297862) (lf 7527172394363048755240) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1925227) (lf 116007603929096) (lf 1925227) (lf 1925227))) (node (node (lf 7748434236364146507923) (lf 3539285) (lf 882796790993436684) (lf 7748434236364146507923)) (node (lf 66524279021593) (lf 1116998270368809024) (lf 882809985133166652) (lf 66524279021593)) (node (lf 729111) (lf 918834384642424878) (lf 729111) (lf 729111)) (node (lf 62129856946257) (lf 1004393986301149204) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1253521) (lf 131954482741360) (lf 6789203537927871021070) (lf 1253521)) (node (lf 12886466746) (lf 100065759117336) (lf 12886466746) (lf 12886466746)) (node (lf 1663131) (lf 112162400469046) (lf 1663131) (lf 1663131)) (node (lf 9298276040563618513108) (lf 14160461872) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 101716168335525) (lf 12214362166) (lf 1153049058962374692) (lf 101716168335525)) (node (lf 99135164195684672269221896) (lf 1135009369000722462) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852630117) (lf 9298113881832055013440) (lf 7852630117) (lf 7852630117)) (node (lf 1139548161054703836) (lf 1062972120357503038) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 140753327874156) (lf 1335431)) (node (lf 102815948431499) (lf 12885426211) (lf 140748628918310) (lf 102815948431499)) (node (lf 5302231115) (lf 14227767326) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 131954818023496) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454317793767399556) (lf 3195187) (lf 8781478916191355863048) (lf 7379454317793767399556)) (node (lf 16443187349) (lf 864783497096069160) (lf 1071971067906097200) (lf 16443187349)) (node (lf 132505178595529) (lf 138549740404776) (lf 132505178595529) (lf 132505178595529)) (node (lf 68726792429645) (lf 122606552645644) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 2080579607) (lf 3228009) (lf 140749836845068) (lf 2080579607)) (node (lf 34638710399027) (lf 14228258900) (lf 140753326932028) (lf 34638710399027)) (node (lf 9076798002143725928598) (lf 918844280247222318) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303419347177) (lf 950352991003951142) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11611218085) (lf 13087637534) (lf 1153035863346249742) (lf 11611218085)) (node (lf 581699) (lf 112160387203096) (lf 581699) (lf 581699)) (node (lf 1826911) (lf 9298023806540972556346) (lf 1826911) (lf 1826911)) (node (lf 141303956300021) (lf 1044951123972915250) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 4630683653) (lf 3178765) (lf 639585917098639368) (lf 4630683653)) (node (lf 26941189349391) (lf 1080976073842098252) (lf 8560090984400371990570) (lf 26941189349391)) (node (lf 100344827939109294114947140) (lf 837761893560336424) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129453998121) (lf 136353267253326) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1207006482449645572) (lf 3309885) (lf 9002893888271801679880) (lf 1207006482449645572)) (node (lf 93696104730989123407757334) (lf 123156846215264) (lf 1153025970157371442) (lf 93696104730989123407757334)) (node (lf 8855378520966094717072) (lf 954865387127341114) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104396091565) (lf 116012436029452) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10330573011789929414664) (lf 3506545) (lf 140751447654412) (lf 10330573011789929414664)) (node (lf 138001528610987) (lf 1116976278524903448) (lf 8781695121958818873412) (lf 138001528610987)) (node (lf 15101272265) (lf 1135030259721961518) (lf 15101272265) (lf 15101272265)) (node (lf 16577880243) (lf 1071979318001647654) (lf 16577880243) (lf 16577880243))) (node (node (lf 127004935774343) (lf 1080971124227833896) (lf 6789149506826970382372) (lf 127004935774343)) (node (lf 112713432342661) (lf 864783491727163422) (lf 112713432342661) (lf 112713432342661)) (node (lf 876645) (lf 9298167921729048674362) (lf 876645) (lf 876645)) (node (lf 9445854497302006923448) (lf 1062972119954849848) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 11208302727) (lf 3473689) (lf 8781388844198808289288) (lf 11208302727)) (node (lf 61026049777679) (lf 1135030259721961539) (lf 1044932977064558640) (lf 61026049777679)) (node (lf 1062970472097464516) (lf 7822257249148155150376) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136904835899561) (lf 136355548954736) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113259295359110) (lf 3490121) (lf 1071934784021839884) (lf 113259295359110)) (node (lf 9076653869361651826838) (lf 1135007171320184886) (lf 8707746009480191049784) (lf 9076653869361651826838)) (node (lf 102762089264516544363790356) (lf 1080980470345105492) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13503521126143666995246) (lf 1004400582968360974) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1269907) (lf 3416479) (lf 765690005200125966) (lf 1269907)) (node (lf 35738356244511) (lf 864774695634190360) (lf 1153052362060709992) (lf 35738356244511)) (node (lf 1827037) (lf 7527136373262611120182) (lf 1827037) (lf 1827037)) (node (lf 16712114419) (lf 1044951123436044330) (lf 16712114419) (lf 16712114419))) (node (node (lf 57728185999399) (lf 107215269134382) (lf 1062939679261163556) (lf 57728185999399)) (node (lf 15503777927) (lf 138546786975774) (lf 15503777927) (lf 15503777927)) (node (lf 1892547) (lf 9150503900445091135552) (lf 1892547) (lf 1892547)) (node (lf 68727329235005) (lf 129757338239036) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 9740205152083657170950) (lf 3211559) (lf 936823494652854280) (lf 9740205152083657170950)) (node (lf 12550856883) (lf 10201727000) (lf 130849266171952) (lf 12550856883)) (node (lf 8781650092016033906830) (lf 9150503887250951602216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449960491) (lf 1004403881100640264) (lf 7449960491) (lf 7449960491))) (node (node (lf 1243006692703223812) (lf 3391835) (lf 93462515236876) (lf 1243006692703223812)) (node (lf 12416639145) (lf 927851484065415240) (lf 1071961172301299772) (lf 12416639145)) (node (lf 974871) (lf 12214255662) (lf 974871) (lf 974871)) (node (lf 62129856716849) (lf 1004407180440879124) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1843345) (lf 1179715) (lf 7010591488410552565774) (lf 1843345)) (node (lf 35738356260921) (lf 102264782405656) (lf 35738356260921) (lf 35738356260921)) (node (lf 6510321749) (lf 9298113876334496874550) (lf 6510321749) (lf 6510321749)) (node (lf 7986896951) (lf 122608700391472) (lf 7986896951) (lf 7986896951))) (node (node (lf 128104447402121) (lf 900827140340645946) (lf 828753594659766310) (lf 128104447402121)) (node (lf 114912455614601) (lf 954868679756480542) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564517) (lf 9298167925027583557696) (lf 7852564517) (lf 7852564517)) (node (lf 141304224751809) (lf 950373883738456132) (lf 141304224751809) (lf 141304224751809)))))) (node (node (node (node (node (lf 90119) (lf 141303956119745) (lf 1044951125986181200) (lf 90119)) (node (lf 828755251310133384) (lf 12483584058) (lf 1044926379994775590) (lf 828755251310133384)) (node (lf 119310502109321) (lf 918844280247222302) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241445) (lf 136352327729216) (lf 15638241445) (lf 15638241445))) (node (node (lf 92918464454789) (lf 3195179) (lf 6789203534629336137736) (lf 92918464454789)) (node (lf 102816619585683) (lf 105562780467230) (lf 1044939574134423600) (lf 102816619585683)) (node (lf 53331750412361) (lf 8265096200508301541416) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726091) (lf 936823494854443016) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220755) (lf 3440993) (lf 114354578391052) (lf 1220755)) (node (lf 101717107875993) (lf 13422952520) (lf 1071964470836232252) (lf 101717107875993)) (node (lf 2023641) (lf 1135009369000722478) (lf 2023641) (lf 2023641)) (node (lf 13577312605488510992464) (lf 1004400584444756004) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 352291) (lf 1008913529116033048) (lf 1044913185855340558) (lf 352291)) (node (lf 1441187619047702584) (lf 8265006119719660945432) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369933) (lf 123157516910646) (lf 8389369933) (lf 8389369933)) (node (lf 16577880247) (lf 129756532932656) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597587) (lf 3318163) (lf 639585914816921608) (lf 1597587)) (node (lf 1053936882281627786) (lf 927851487487967304) (lf 1153035864956862502) (lf 1053936882281627786)) (node (lf 15772278987) (lf 1135039055815114782) (lf 15772278987) (lf 15772278987)) (node (lf 16577847527) (lf 8855446073854818779212) (lf 16577847527) (lf 16577847527))) (node (node (lf 5033271307) (lf 3424567) (lf 936823494652952584) (lf 5033271307)) (node (lf 134152365310100) (lf 1008898685172187176) (lf 140753058463792) (lf 134152365310100)) (node (lf 123709085556937) (lf 136350985551918) (lf 123709085556937) (lf 123709085556937)) (node (lf 13429788193594314358860) (lf 14160363532) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 10268893331) (lf 3195245) (lf 130849266171916) (lf 10268893331)) (node (lf 33539064487963) (lf 1117024658647875696) (lf 1153029269497610302) (lf 33539064487963)) (node (lf 5973385241) (lf 1135019264605519918) (lf 5973385241) (lf 5973385241)) (node (lf 1153054011731837160) (lf 1004400584578973734) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 15369347237) (lf 112163272884254) (lf 1153052356020912142) (lf 15369347237)) (node (lf 1613893) (lf 9298113859841822457880) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 109963645616186) (lf 1827023) (lf 1827023)) (node (lf 141303956283577) (lf 140752455090226) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 11074183301) (lf 3326221) (lf 8781289765007005958152) (lf 11074183301)) (node (lf 34637904994319) (lf 1008922871206674467) (lf 140748897353770) (lf 34637904994319)) (node (lf 114912724082885) (lf 1080956277062221864) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807751488355205487591464) (lf 9298239993616737894484) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 43432789794823) (lf 3506497) (lf 9002947931467330224136) (lf 43432789794823)) (node (lf 135802505339063) (lf 102264245534766) (lf 882806686598266936) (lf 135802505339063)) (node (lf 696403) (lf 1080969475228827712) (lf 696403) (lf 696403)) (node (lf 139104127393965) (lf 130856849883148) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10268893333) (lf 3252619) (lf 7674512145478718750734) (lf 10268893333)) (node (lf 1126004372998078618) (lf 7084306412609045069848) (lf 1153055658179723332) (lf 1126004372998078618)) (node (lf 9150593986187708924056) (lf 16643981358) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 68727329415253) (lf 116009885630506) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 8486322021408760414342) (lf 112161730093132) (lf 1153012775078117412) (lf 8486322021408760414342)) (node (lf 8412634141899923931268) (lf 1134999473395925022) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843843) (lf 138550948364346) (lf 843843) (lf 843843)) (node (lf 8255332411) (lf 140751649833016) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 11208417415) (lf 3440927) (lf 8560036922513145774088) (lf 11208417415)) (node (lf 62126769446953) (lf 1117024662070427760) (lf 855785088431358000) (lf 62126769446953)) (node (lf 100948774286038799349235726) (lf 7527136365566029725736) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136904835670185) (lf 116007603634184) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114358941237384) (lf 3457359) (lf 882795691481792524) (lf 114358941237384)) (node (lf 66524816023607) (lf 12483428410) (lf 8781587028970692018232) (lf 66524816023607)) (node (lf 9003002018649834406084) (lf 15033794656) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 131957436268774) (lf 936826793389326350) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1269909) (lf 107212585435160) (lf 882783596853985294) (lf 1269909)) (node (lf 34638576148511) (lf 10200924184) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827019) (lf 9298023804341949300790) (lf 1827019) (lf 1827019)) (node (lf 139104933028053) (lf 1098994318964588586) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 31338833158153) (lf 136352529055790) (lf 8781532974780047196196) (lf 31338833158153)) (node (lf 57729259986953) (lf 1008906378532012062) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990819) (lf 8855365002464456196160) (lf 1990819) (lf 1990819)) (node (lf 139105067245805) (lf 17180549180) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1157563658807279808) (lf 1062977069569114216) (lf 77978150488493595035746308)) (node (lf 1044936279962452104) (lf 954868685058244672) (lf 140748628820006) (lf 1044936279962452104)) (node (lf 8560262142083443769540) (lf 1135019264605519902) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547845) (lf 9150503904843137646664) (lf 16443547845) (lf 16443547845))) (node (node (lf 110512261177481) (lf 3326251) (lf 8560090965708674318344) (lf 110512261177481)) (node (lf 12416606357) (lf 116557896908830) (lf 936856480001851440) (lf 12416606357)) (node (lf 62127843418185) (lf 9150593959243499175976) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943787) (lf 1044957718224109576) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268876933) (lf 3539297) (lf 17180262412) (lf 10268876933)) (node (lf 16711688377) (lf 1135019265948090444) (lf 1071971067906097212) (lf 16711688377)) (node (lf 1728663) (lf 927847081589604398) (lf 1728663) (lf 1728663)) (node (lf 13577312604388730732592) (lf 1004410480049553444) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1400995) (lf 10200834072) (lf 8560145012202737745934) (lf 1400995)) (node (lf 12953575609) (lf 105563317338136) (lf 12953575609) (lf 12953575609)) (node (lf 1843421) (lf 138550679928886) (lf 1843421) (lf 1843421)) (node (lf 66528440393785) (lf 134155384815664) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 74770817318920) (lf 1409359877)) (node (lf 11611226276) (lf 1117002671837872200) (lf 1153052357631524902) (lf 11611226276)) (node (lf 42336231399437) (lf 864785697729937448) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 9298276018015710412876) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476885643) (lf 3359035) (lf 7231979435594699227144) (lf 11476885643)) (node (lf 31339772796967) (lf 11275468840) (lf 140753461166128) (lf 31339772796967)) (node (lf 123709085556881) (lf 954863188104085558) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104127639757) (lf 122607894986764) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12282159239) (lf 3342701) (lf 936856480001851404) (lf 12282159239)) (node (lf 94902964506261946789871642) (lf 16912613500) (lf 8781695118660283990078) (lf 94902964506261946789871642)) (node (lf 8120901705) (lf 1135020364117164078) (lf 8120901705) (lf 8120901705)) (node (lf 1153054011597586640) (lf 122606687060006) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 88858040197222780681601030) (lf 1335326) (lf 1153022669609173012) (lf 88858040197222780681601030)) (node (lf 55531042086981) (lf 123155503644696) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457348696) (lf 9298086856935755857978) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303956185273) (lf 950367285863284792) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1105927) (lf 3178773) (lf 7674512142180183867400) (lf 1105927)) (node (lf 25841409253391) (lf 1117009268907638868) (lf 8560172049193664806954) (lf 25841409253391)) (node (lf 130306155323589) (lf 7084369471799921393704) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789404841) (lf 138552693194836) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9961593105863866925062) (lf 3195205) (lf 1153052355618258952) (lf 9961593105863866925062)) (node (lf 135802505322675) (lf 123154966773806) (lf 7231979461982978293816) (lf 135802505322675)) (node (lf 1990867) (lf 13423181896) (lf 1990867) (lf 1990867)) (node (lf 9298240007368015970476) (lf 17181696012) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12416393353) (lf 3449251) (lf 8781388847497343172622) (lf 12416393353)) (node (lf 173727132655674) (lf 9297915701458217795608) (lf 1153049061915164752) (lf 173727132655674)) (node (lf 761883) (lf 7527109351664846848054) (lf 761883) (lf 761883)) (node (lf 68727329300565) (lf 950360687853895722) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 31338833174565) (lf 136352529481848) (lf 936838887815643172) (lf 31338833174565)) (node (lf 4899528711) (lf 102258474074142) (lf 4899528711) (lf 4899528711)) (node (lf 1892581) (lf 8855337980866691924032) (lf 1892581) (lf 1892581)) (node (lf 16980598971) (lf 116011630624828) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 40133852209159) (lf 3178789) (lf 7231889363602151653384) (lf 40133852209159)) (node (lf 1369155863667154990) (lf 1135043458626453624) (lf 1071957873766367280) (lf 1369155863667154990)) (node (lf 114912858300559) (lf 9150449844055423057960) (lf 114912858300559) (lf 114912858300559)) (node (lf 9150634525732254580904) (lf 950350789967396872) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3422773267) (lf 3424597) (lf 91262686642188) (lf 3422773267)) (node (lf 35737953443865) (lf 954868683783176256) (lf 1153051259327840312) (lf 35737953443865)) (node (lf 9003002017000365523092) (lf 16912842876) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 131407344877774) (lf 1071979316391034894) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10551960982613777399830) (lf 107215269789760) (lf 1071934784022118414) (lf 10551960982613777399830)) (node (lf 105565935583414) (lf 8855256894083166552088) (lf 105565935583414) (lf 105565935583414)) (node (lf 2056403) (lf 9298059833138968330294) (lf 2056403) (lf 2056403)) (node (lf 139104664461525) (lf 122607492284464) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 57728186064937) (lf 864791194952532022) (lf 8781587017975575740452) (lf 57728186064937)) (node (lf 57729259970569) (lf 954865381221548062) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 8265096213702441074752) (lf 7852597349) (lf 7852597349)) (node (lf 1153060609606975724) (lf 1004410481794383934) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1071986467847127148) (lf 1597573)) (node (lf 10994736881380318601250) (lf 1080971125838446656) (lf 855775192826740774) (lf 10994736881380318601250)) (node (lf 8560262142083443769480) (lf 13825064990) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449944167) (lf 116561655005256) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454313395251101828) (lf 3309873) (lf 7674674271766769500168) (lf 7379454313395251101828)) (node (lf 16443138197) (lf 1179678) (lf 140750642249776) (lf 16443138197)) (node (lf 132505178595533) (lf 131952670539816) (lf 132505178595533) (lf 132505178595533)) (node (lf 68727060930667) (lf 140752454746120) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1745045) (lf 3309923) (lf 936849882931986444) (lf 1745045)) (node (lf 136902151184553) (lf 13825605710) (lf 140753058463804) (lf 136902151184553)) (node (lf 2023623) (lf 1116998268757737518) (lf 2023623) (lf 2023623)) (node (lf 141303419363561) (lf 1071979317867429924) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1315106069458231330) (lf 92361661374494) (lf 1153029266276384782) (lf 1315106069458231330)) (node (lf 140750441922744) (lf 8265060162915189489688) (lf 140750441922744) (lf 140750441922744)) (node (lf 16980353229) (lf 7822284280641524072506) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543863466033208) (lf 1004403883919212594) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 2483134469) (lf 3227913) (lf 140746615259144) (lf 2483134469)) (node (lf 15839109284) (lf 13423370312) (lf 936842186350526506) (lf 15839109284)) (node (lf 59928820162573) (lf 1135001675372658728) (lf 59928820162573) (lf 59928820162573)) (node (lf 66528037642341) (lf 9150593980134220103758) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1207006482449645572) (lf 3195197) (lf 8781505937789120135176) (lf 1207006482449645572)) (node (lf 93696104730989123407855654) (lf 109962706681928) (lf 1062947375842558002) (lf 93696104730989123407855654)) (node (lf 132505178546321) (lf 12215222326) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057823949) (lf 122608297689100) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 31337759285257) (lf 3375473) (lf 1044949469739221004) (lf 31337759285257)) (node (lf 94905178124557991190806554) (lf 918817891967811608) (lf 8560226106682844512324) (lf 94905178124557991190806554)) (node (lf 14564368585) (lf 14227767342) (lf 14564368585) (lf 14564368585)) (node (lf 16846332147) (lf 1044957720237375526) (lf 16846332147) (lf 16846332147))) (node (node (lf 88859811120685952352403462) (lf 837761894164414504) (lf 1153035863748902932) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 138548666662936) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17248821457) (lf 9298113878533520130106) (lf 17248821457) (lf 17248821457)) (node (lf 9445854497302812360888) (lf 1044951124375568440) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 2617368583) (lf 3375385) (lf 6789140484234552836104) (lf 2617368583)) (node (lf 61026049810447) (lf 1080987068958376032) (lf 1153049059365027882) (lf 61026049810447)) (node (lf 990906280989769924) (lf 7084387486198430908456) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136905372803301) (lf 136354475212896) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 927820697673220230) (lf 3408201) (lf 78069352218636) (lf 927820697673220230)) (node (lf 9076653869361651925158) (lf 1179694) (lf 1153025970560024632) (lf 9076653869361651925158)) (node (lf 64327672045637) (lf 13691617356) (lf 64327672045637) (lf 64327672045637)) (node (lf 62129856897103) (lf 1004396184921784334) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2080595987) (lf 3219847) (lf 8707610878401625505806) (lf 2080595987)) (node (lf 1564735) (lf 1116987275789402136) (lf 1153055658985029712) (lf 1564735)) (node (lf 614427) (lf 9297996782744185028662) (lf 614427) (lf 614427)) (node (lf 13724936103172250566740) (lf 1004407181917274154) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 26940786663433) (lf 102259078152238) (lf 140748494602276) (lf 26940786663433)) (node (lf 13490512007) (lf 123151745138718) (lf 13490512007) (lf 13490512007)) (node (lf 1876131) (lf 7822338327135587500096) (lf 1876131) (lf 1876131)) (node (lf 2072701) (lf 127557509644348) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9740205143286557491204) (lf 3309861) (lf 74770817613832) (lf 9740205143286557491204)) (node (lf 11289920815357227327522) (lf 864774701003046936) (lf 114354578489392) (lf 11289920815357227327522)) (node (lf 8191291231262545068174) (lf 8265042157312772997160) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449976939) (lf 122604673695752) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 3359063) (lf 936839987327189004) (lf 1220629)) (node (lf 11511308769138242404392) (lf 1135012668878323776) (lf 936853181466918972) (lf 11511308769138242404392)) (node (lf 679959) (lf 954863182198259758) (lf 679959) (lf 679959)) (node (lf 62129856946225) (lf 950352989795991572) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1581209) (lf 136352529252472) (lf 7674647253467540111374) (lf 1581209)) (node (lf 12886466742) (lf 7084387477402337886232) (lf 12886466742) (lf 12886466742)) (node (lf 2056347) (lf 113261912113206) (lf 2056347) (lf 2056347)) (node (lf 8121147507) (lf 14965768240) (lf 8121147507) (lf 8121147507))) (node (node (lf 92919941079177) (lf 13087719478) (lf 1153052357497307172) (lf 92919941079177)) (node (lf 99135754527527676485877768) (lf 12482723870) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315693637) (lf 116561118134336) (lf 7315693637) (lf 7315693637)) (node (lf 1153060609204256988) (lf 1071979319612260414) (lf 1153060609204256988) (lf 1153060609204256988))))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 140753461993582) (lf 1597575)) (node (lf 129205167038635) (lf 12886237248) (lf 8560145025396877279270) (lf 129205167038635)) (node (lf 5167996939) (lf 1080987063388209182) (lf 5167996939) (lf 5167996939)) (node (lf 16040927463) (lf 136352864600136) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 3227955) (lf 9002839845076273135624) (lf 1138699)) (node (lf 16443023509) (lf 900812294115098664) (lf 1098992666072973360) (lf 16443023509)) (node (lf 114912858284177) (lf 100067101294638) (lf 114912858284177) (lf 114912858284177)) (node (lf 13429788193594314408036) (lf 116009617113100) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3691192343) (lf 3260777) (lf 104457765879820) (lf 3691192343)) (node (lf 34638710399019) (lf 1080987065535823968) (lf 140753461166140) (lf 34638710399019)) (node (lf 1777753) (lf 1008916274136809518) (lf 1777753) (lf 1777753)) (node (lf 132507057856721) (lf 1004396186532397094) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 95119098552453) (lf 13086605342) (lf 8781695092272004923406) (lf 95119098552453)) (node (lf 614467) (lf 8265069170114444247064) (lf 614467) (lf 614467)) (node (lf 794719) (lf 105565599039546) (lf 794719) (lf 794719)) (node (lf 141303956300009) (lf 1044957721042681906) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 4630814725) (lf 3195149) (lf 6789041405042750504968) (lf 4630814725)) (node (lf 61026184060971) (lf 1117004870861127756) (lf 1153019372550635562) (lf 61026184060971)) (node (lf 100344237589254090412032012) (lf 864783491727212584) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66527500509225) (lf 138552290541646) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 147339658502148) (lf 3350935) (lf 1153029265873731592) (lf 147339658502148)) (node (lf 105015777091763) (lf 136350985748600) (lf 1153035865762168882) (lf 105015777091763)) (node (lf 8855446076609906966672) (lf 1008908582655885370) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057627309) (lf 122609505796108) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10330573028832560988180) (lf 3195253) (lf 140753058463756) (lf 10330573028832560988180)) (node (lf 102816351084699) (lf 1134990677302820888) (lf 9003056050843736145988) (lf 102816351084699)) (node (lf 16711950553) (lf 15033172014) (lf 16711950553) (lf 16711950553)) (node (lf 16846315699) (lf 1098994318696153126) (lf 16846315699) (lf 16846315699))) (node (node (lf 127005875298439) (lf 1116999921246863400) (lf 7010510435711887654948) (lf 127005875298439)) (node (lf 125908377247941) (lf 918826688060915742) (lf 125908377247941) (lf 125908377247941)) (node (lf 942181) (lf 123157785346106) (lf 942181) (lf 942181)) (node (lf 9445854496202495295672) (lf 1071972722139840568) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 13355786375) (lf 3490073) (lf 1153011673687425032) (lf 13355786375)) (node (lf 61027123585039) (lf 1135030264486920288) (lf 1071954575231434800) (lf 61027123585039)) (node (lf 1062970472298815684) (lf 8264979106917989695528) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 128108474212521) (lf 138554572243056) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9731956873) (lf 3539273) (lf 81367081844748) (lf 9731956873)) (node (lf 9076653868811560468630) (lf 12214992950) (lf 8781532985775163473976) (lf 9076653868811560468630)) (node (lf 102762974726248130400632852) (lf 1135023665873649748) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 110620845065368920025317422) (lf 1004403881503293454) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269899) (lf 3441021) (lf 765690006005432334) (lf 1269899)) (node (lf 35738356211759) (lf 927825091356901400) (lf 1153055660595642472) (lf 35738356211759)) (node (lf 1810643) (lf 7600923349557583544374) (lf 1810643) (lf 1810643)) (node (lf 139104664576213) (lf 1044957720505810986) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 57727112241161) (lf 109964249595950) (lf 140748494700580) (lf 57727112241161)) (node (lf 1646665) (lf 376862) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 9298077853035035983936) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675347548) (lf 130856044576828) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 9740205152083657170948) (lf 3227943) (lf 1044909887320358920) (lf 9740205152083657170948)) (node (lf 12282388627) (lf 92368640737310) (lf 134148203708464) (lf 12282388627)) (node (lf 1712209) (lf 9298077839840896450600) (lf 1712209) (lf 1712209)) (node (lf 8255266859) (lf 116007604027400) (lf 8255266859) (lf 8255266859))) (node (node (lf 10182981044251920580612) (lf 3440987) (lf 101158828245004) (lf 10182981044251920580612)) (node (lf 12416639129) (lf 954873081829687368) (lf 140750239547452) (lf 12416639129)) (node (lf 103367511432038938879508502) (lf 864793387331960878) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 62129722695761) (lf 1004393987374891044) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1843393) (lf 1597584) (lf 7231952417295469838350) (lf 1843393)) (node (lf 35738356260913) (lf 7379562404179991855128) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510321741) (lf 116560447045686) (lf 6510321741) (lf 6510321741)) (node (lf 7986798647) (lf 116012436029488) (lf 7986798647) (lf 7986798647))) (node (node (lf 101716168319113) (lf 918836589504331834) (lf 91263492030502) (lf 101716168319113)) (node (lf 128106595147913) (lf 1008911876090232862) (lf 128106595147913) (lf 128106595147913)) (node (lf 6778560549) (lf 123158187999296) (lf 6778560549) (lf 6778560549)) (node (lf 141304224686305) (lf 1044951125180874820) (lf 141304224686305) (lf 141304224686305)))))) (node (node (node (node (node (lf 155655) (lf 1157563659344281824) (lf 1062965524495695952) (lf 155655)) (node (lf 1044936279962468516) (lf 12482797626) (lf 1062940778772693030) (lf 1044936279962468516)) (node (lf 128106595131529) (lf 13422362654) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443613413) (lf 138551351017536) (lf 16443613413) (lf 16443613413))) (node (node (lf 110510650499205) (lf 3244331) (lf 801715504489578504) (lf 110510650499205)) (node (lf 133603213631667) (lf 109960827043870) (lf 1071961172301299760) (lf 133603213631667)) (node (lf 62127843434569) (lf 9298113868637915480104) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906726059) (lf 950373879711924232) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295408787) (lf 3473761) (lf 127550328537100) (lf 14295408787)) (node (lf 136901614297257) (lf 927853683088670796) (lf 140750642249788) (lf 136901614297257)) (node (lf 1777815) (lf 12482723886) (lf 1777815) (lf 1777815)) (node (lf 13577312605488510992432) (lf 1004403882979688484) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 417827) (lf 1080971123154092056) (lf 1062927584633257998) (lf 417827)) (node (lf 1441187619047702576) (lf 8855301930079440338968) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305045) (lf 9298239977124063477814) (lf 15101305045) (lf 15101305045)) (node (lf 16577781943) (lf 129757338239024) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7158066364012550996100) (lf 3326211) (lf 738665108095467528) (lf 7158066364012550996100)) (node (lf 8633913990596238000266) (lf 954873085252239432) (lf 1153049059096592422) (lf 8633913990596238000266)) (node (lf 13893197963) (lf 16107044894) (lf 13893197963) (lf 13893197963)) (node (lf 16040911015) (lf 9150593979034708475980) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885804043) (lf 3506487) (lf 1044909887320457224) (lf 2885804043)) (node (lf 134152767963284) (lf 1080956279210246184) (lf 1071986461069115440) (lf 134152767963284)) (node (lf 132505178579145) (lf 1409070) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104396091627) (lf 14965669900) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268893319) (lf 3244397) (lf 17180360716) (lf 10268893319)) (node (lf 67624059232307) (lf 1135039057157390448) (lf 8560226103384309628990) (lf 67624059232307)) (node (lf 6510288969) (lf 13690830894) (lf 6510288969) (lf 6510288969)) (node (lf 1085498367919587536) (lf 950360687585460262) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 8412490009117514285188) (lf 123158389325854) (lf 738671705970737172) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 116558433779736) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 8265060181606887161914) (lf 1843297) (lf 1843297)) (node (lf 136905641238745) (lf 116010825252920) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 13221666949) (lf 3162383) (lf 9002650693891923230728) (lf 13221666949)) (node (lf 61027123601455) (lf 1008922871206674499) (lf 7674701312056231444522) (lf 61027123601455)) (node (lf 130306155323595) (lf 1134999473395974184) (lf 130306155323595) (lf 130306155323595)) (node (lf 108807751488355205353373736) (lf 131955623329876) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 43433863667727) (lf 3522881) (lf 1153035862943596552) (lf 43433863667727)) (node (lf 101717107859607) (lf 105562780467246) (lf 1044936275599523896) (lf 101717107859607)) (node (lf 679955) (lf 12886310976) (lf 679955) (lf 679955)) (node (lf 9298240007368016167116) (lf 134154579509260) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 84122774184073) (lf 3375481) (lf 738668407435853838) (lf 84122774184073)) (node (lf 1126004372998013082) (lf 7822176175558769311768) (lf 8707908152260916215888) (lf 1126004372998013082)) (node (lf 761939) (lf 16912449582) (lf 761939) (lf 761939)) (node (lf 68727597867109) (lf 122606955397162) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1035927981061849222) (lf 112163273670732) (lf 828752495148138532) (lf 1035927981061849222)) (node (lf 8412670170696942895236) (lf 11274616862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942187) (lf 7527172407557188288576) (lf 942187) (lf 942187)) (node (lf 8255266875) (lf 140752455139384) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13356032135) (lf 3473695) (lf 1153012773199069192) (lf 13356032135)) (node (lf 1369129474381430824) (lf 1135039060579942512) (lf 882806686598234160) (lf 1369129474381430824)) (node (lf 100949364644900102929465358) (lf 7600923341861002149928) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052579048063176) (lf 122604673400840) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1204243) (lf 3490127) (lf 936838887815544844) (lf 1204243)) (node (lf 31339772715033) (lf 900825488254632000) (lf 1153035866164822072) (lf 31339772715033)) (node (lf 8117540287063797563540) (lf 1117024660526923888) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1080995317913796814) (lf 936826794194632718) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1810581) (lf 13087408158) (lf 936826793187737614) (lf 1810581)) (node (lf 34638576082975) (lf 6863008534118911098904) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056415) (lf 105565330604086) (lf 2056415) (lf 2056415)) (node (lf 16980582645) (lf 140751649718314) (lf 16980582645) (lf 16980582645))) (node (node (lf 57728185999397) (lf 1597486) (lf 1153029267752779812) (lf 57728185999397)) (node (lf 57729796874309) (lf 12214255646) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 9150512907644345892928) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304224719085) (lf 17181597756) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1106053) (lf 1157561459784024256) (lf 1062977070374420584) (lf 1106053)) (node (lf 1400875) (lf 954870336271843392) (lf 7010591501604692099110) (lf 1400875)) (node (lf 7969930299079227113608) (lf 13690830878) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547813) (lf 112163608428616) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261243017) (lf 3178801) (lf 828737102253850632) (lf 110512261243017)) (node (lf 16443187379) (lf 123154966773790) (lf 1044942872669356080) (lf 16443187379)) (node (lf 62128917192781) (lf 9298167911833444024360) (lf 62128917192781) (lf 62128917192781)) (node (lf 16846250155) (lf 1062965519663857672) (lf 16846250155) (lf 16846250155))) (node (node (lf 14295441557) (lf 3162467) (lf 97860561813516) (lf 14295441557)) (node (lf 12416524441) (lf 13691387980) (lf 140751447654460) (lf 12416524441)) (node (lf 1827015) (lf 954868679756480558) (lf 1827015) (lf 1827015)) (node (lf 132507192107241) (lf 950373881590972452) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1466531) (lf 10939990040) (lf 1153025967741452302) (lf 1466531)) (node (lf 141300197744825) (lf 7527172385566955733016) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832804045) (lf 7379562422871689527354) (lf 14832804045) (lf 14832804045)) (node (lf 66528306077753) (lf 17181597744) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 855758700151930888) (lf 2483101701)) (node (lf 129753983303844) (lf 1135017070347386952) (lf 828755793683021866) (lf 129753983303844)) (node (lf 59928820162629) (lf 954857690277511208) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 136353133035596) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 3391803) (lf 7674701293364533772296) (lf 13624500363)) (node (lf 34638441930791) (lf 11543904302) (lf 140753863868464) (lf 34638441930791)) (node (lf 132505178579089) (lf 1080963977670688822) (lf 132505178579089) (lf 132505178579089)) (node (lf 139104127639725) (lf 14160461836) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 819738705199775878) (lf 3162479) (lf 1071964470836232204) (lf 819738705199775878)) (node (lf 94905178124558541550665770) (lf 756688302966554648) (lf 1153049060707205182) (lf 94905178124558541550665770)) (node (lf 5973286937) (lf 1008922871206674478) (lf 5973286937) (lf 5973286937)) (node (lf 1990771) (lf 1004407181648838694) (lf 1990771) (lf 1990771))) (node (node (lf 88859811120685952419553314) (lf 1597470) (lf 1062930883168141332) (lf 88859811120685952419553314)) (node (lf 46734412128261) (lf 131951596797976) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457348688) (lf 113262180548666) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956054201) (lf 1004410481391730744) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1006706695) (lf 3227925) (lf 1153002877594271752) (lf 1006706695)) (node (lf 61026049810471) (lf 1135023667417153620) (lf 1153029268155433002) (lf 61026049810471)) (node (lf 130306960662733) (lf 7822239234749645635624) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835915977) (lf 9150666047623862812768) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113809185431691) (lf 3227973) (lf 1153055654153191432) (lf 113809185431691)) (node (lf 105015642742935) (lf 131951059927086) (lf 7674701319752812838968) (lf 105015642742935)) (node (lf 1728659) (lf 954875282731991116) (lf 1728659) (lf 1728659)) (node (lf 9298226494919463764140) (lf 1004392886386851854) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 119309428007049) (lf 3506553) (lf 747675606690611214) (lf 119309428007049)) (node (lf 1423205656265465914) (lf 92369177608216) (lf 8781713142954398154832) (lf 1423205656265465914)) (node (lf 680011) (lf 7822257256844736544822) (lf 680011) (lf 680011)) (node (lf 13724936103172250681444) (lf 116009885728810) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 22542605918217) (lf 1409059) (lf 1044925280483147812) (lf 22542605918217)) (node (lf 6912860231) (lf 105557411610654) (lf 6912860231) (lf 6912860231)) (node (lf 1925349) (lf 9298059838636526469184) (lf 1925349) (lf 1925349)) (node (lf 16846315707) (lf 122608700391484) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 40133852209157) (lf 3195173) (lf 7674611221371986198536) (lf 40133852209157)) (node (lf 1369155863667154984) (lf 16644595832) (lf 140749836845104) (lf 1369155863667154984)) (node (lf 131405666967695) (lf 9298023796645367906344) (lf 131405666967695) (lf 131405666967695)) (node (lf 9150666052579047833768) (lf 1004393985495842824) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10134659219) (lf 3473749) (lf 91263491948556) (lf 10134659219)) (node (lf 66524816023593) (lf 1008911879311720512) (lf 1153052358839484472) (lf 66524816023593)) (node (lf 729159) (lf 837769590141796398) (lf 729159) (lf 729159)) (node (lf 1974385) (lf 1099000914155307022) (lf 1974385) (lf 1974385))) (node (node (lf 10551960982613777399822) (lf 112163273441356) (lf 1098956382188994574) (lf 10551960982613777399822)) (node (lf 105565935583414) (lf 9150404799263056248856) (lf 105565935583414) (lf 105565935583414)) (node (lf 1728667) (lf 109963377180726) (lf 1728667) (lf 1728667)) (node (lf 16980549861) (lf 116010825220144) (lf 16980549861) (lf 16980549861))) (node (node (lf 57727649128457) (lf 878307492667850806) (lf 9002947946860493013028) (lf 57727649128457)) (node (lf 57729796874249) (lf 1008908577555300382) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258181) (lf 8855392024062220468288) (lf 7047258181) (lf 7047258181)) (node (lf 1153060609606975708) (lf 1004417078864248894) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 1099008065611399276) (lf 1138823)) (node (lf 10994736874783047434250) (lf 1116999922857476160) (lf 1062940778772791334) (lf 10994736874783047434250)) (node (lf 8560262142083443753096) (lf 1008922871206674462) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274567) (lf 9298167929425630068808) (lf 7047274567) (lf 7047274567))) (node (node (lf 7379454317793297612932) (lf 3326257) (lf 8560117987306438590472) (lf 7379454317793297612932)) (node (lf 12416491669) (lf 92368640786472) (lf 1044949469739221040) (lf 12416491669)) (node (lf 114912858316945) (lf 9298275998224501112872) (lf 114912858316945) (lf 114912858316945)) (node (lf 68726792478797) (lf 122605076070412) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14295408773) (lf 3342691) (lf 1062950674377408524) (lf 14295408773)) (node (lf 9150449853405433495704) (lf 1008922874427998292) (lf 1071986461069115452) (lf 9150449853405433495704)) (node (lf 1630359) (lf 1135012667535654958) (lf 1630359) (lf 1630359)) (node (lf 132507192074449) (lf 1099000915631702052) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10773348921001831055364) (lf 92363473354782) (lf 8560226076996030562318) (lf 10773348921001831055364)) (node (lf 1597507) (lf 9150503878454858579992) (lf 1597507) (lf 1597507)) (node (lf 1810637) (lf 8265006138411358617658) (lf 1810637) (lf 1810637)) (node (lf 13872496543862660726840) (lf 122607492366386) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 4630618117) (lf 3293449) (lf 6051171642093026263048) (lf 4630618117)) (node (lf 26941189349415) (lf 927853686511222860) (lf 1044928579018031146) (lf 26941189349415)) (node (lf 51132458639373) (lf 11544100904) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528037642313) (lf 9298167932724164952142) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1207006482449645572) (lf 3244349) (lf 1153025967338799112) (lf 1207006482449645572)) (node (lf 93696104730989123407855638) (lf 112161729937484) (lf 140749434224690) (lf 93696104730989123407855638)) (node (lf 8855446076609906966728) (lf 864793394579767354) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507057823917) (lf 116011630624780) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 48932092846089) (lf 3457393) (lf 1071971067906097164) (lf 48932092846089)) (node (lf 105015911276715) (lf 954846689523646488) (lf 8781587035567761784900) (lf 105015911276715)) (node (lf 16711885013) (lf 1080987063388209198) (lf 16711885013) (lf 16711885013)) (node (lf 16443662515) (lf 1062965521677123622) (lf 16443662515) (lf 16443662515))) (node (node (lf 100616656707719) (lf 878307491728326696) (lf 1153049057888632852) (lf 100616656707719)) (node (lf 117111747322053) (lf 92362064068638) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445746397716005191888) (lf 116560715481146) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9445854497302812229816) (lf 1044957721445335096) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 9597689991) (lf 3408153) (lf 7674584199774221926408) (lf 9597689991)) (node (lf 34637770711055) (lf 1117015865977405536) (lf 1153055656434892842) (lf 34637770711055)) (node (lf 1062963875027697860) (lf 7527109343968265453608) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132506789388489) (lf 138553498501216) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 113259362508938) (lf 3424585) (lf 882783596853706764) (lf 113259362508938)) (node (lf 9076653869361651925142) (lf 837769595913191478) (lf 7674728341350577111096) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 13825835086) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856897071) (lf 122605076348942) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2080595979) (lf 3375485) (lf 8781397854696597929998) (lf 2080595979)) (node (lf 35738356244535) (lf 1135001674298916888) (lf 8781713156148537688168) (lf 35738356244535)) (node (lf 1007643) (lf 102266795671606) (lf 1007643) (lf 1007643)) (node (lf 139104933028083) (lf 950367284923760682) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 57727649128487) (lf 107214866432046) (lf 8560118002699601379364) (lf 57727649128487)) (node (lf 15503843527) (lf 131948911902750) (lf 15503843527) (lf 15503843527)) (node (lf 1925351) (lf 8265060184905422045248) (lf 1925351) (lf 1925351)) (node (lf 68727732084797) (lf 127558314950716) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 9740205152082650513412) (lf 3326245) (lf 855758700152225800) (lf 9740205152082650513412)) (node (lf 11289920813158002606098) (lf 954846693550620696) (lf 127550328635440) (lf 11289920813158002606098)) (node (lf 8781650092566125297806) (lf 109962437656616) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315742795) (lf 950357387037261832) (lf 7315742795) (lf 7315742795))) (node (node (lf 46730922074131) (lf 3424599) (lf 140748628738060) (lf 46730922074131)) (node (lf 11511308765289750265880) (lf 12886081600) (lf 1044939574134423612) (lf 11511308765289750265880)) (node (lf 974919) (lf 1008906378532012078) (lf 974919) (lf 974919)) (node (lf 62129856913489) (lf 122605479002132) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1843353) (lf 1179683) (lf 8560090969007209201678) (lf 1843353)) (node (lf 12819316918) (lf 8264979098121896673304) (lf 12819316918) (lf 12819316918)) (node (lf 9224371956932425629850) (lf 8265096208204882935862) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8121147495) (lf 122608297689136) (lf 8121147495) (lf 8121147495))) (node (node (lf 128104447402149) (lf 864793387533336634) (lf 765703200144965670) (lf 128104447402149)) (node (lf 99135754527527676485861384) (lf 918839882200645662) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315693605) (lf 8855446067257749012544) (lf 7315693605) (lf 7315693605)) (node (lf 141304224751857) (lf 1099000917376532542) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1204363) (lf 3260675) (lf 140753462091886) (lf 1204363)) (node (lf 129204227498123) (lf 12885450816) (lf 1153025969352065062) (lf 129204227498123)) (node (lf 13893214411) (lf 1117015860944044062) (lf 13893214411) (lf 13893214411)) (node (lf 16577798375) (lf 138551887888456) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 3277107) (lf 1153022668803866632) (lf 1006739467)) (node (lf 101167016476820) (lf 918826692624613416) (lf 140751447654448) (lf 101167016476820)) (node (lf 132506252353743) (lf 105564659515438) (lf 132506252353743) (lf 132506252353743)) (node (lf 13429734148749317144652) (lf 122606686879756) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 2080563219) (lf 3309929) (lf 107756703416332) (lf 2080563219)) (node (lf 34638710399003) (lf 1117015862554853472) (lf 140753863868476) (lf 34638710399003)) (node (lf 6510288981) (lf 13422362670) (lf 6510288981) (lf 6510288981)) (node (lf 141303419347153) (lf 116009617195046) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11342749829) (lf 107214866432030) (lf 1153049057485979662) (lf 11342749829)) (node (lf 1614019) (lf 113259898847256) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 7600959380553625829434) (lf 778319) (lf 778319)) (node (lf 136905775456441) (lf 1062965522482430002) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 10000343173) (lf 3244301) (lf 639585917903945736) (lf 10000343173)) (node (lf 34637904994343) (lf 13691805772) (lf 7010591503803715354666) (lf 34637904994343)) (node (lf 100344827885064449117683724) (lf 918826688060964904) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807751488355205487820840) (lf 9150593983432754987092) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1171471) (lf 3375425) (lf 8560226073697495678984) (lf 1171471)) (node (lf 101717107957927) (lf 138550009004156) (lf 1153049059901898802) (lf 101717107957927)) (node (lf 8855446076609906933904) (lf 1080966176693944378) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 139104127590605) (lf 127557509644300) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 84628054252196339615170568) (lf 3228021) (lf 140753326931980) (lf 84628054252196339615170568)) (node (lf 138001260109995) (lf 10200793112) (lf 1153049061109858372) (lf 138001260109995)) (node (lf 16711885001) (lf 1135039055815114798) (lf 16711885001) (lf 16711885001)) (node (lf 9224480056519836713138) (lf 1099000915765919782) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 819747502366670982) (lf 11274616867) (lf 7231871364596804927524) (lf 819747502366670982)) (node (lf 117111747289221) (lf 954855485616750622) (lf 117111747289221) (lf 117111747289221)) (node (lf 827427) (lf 9298239979323086733370) (lf 827427) (lf 827427)) (node (lf 2056315) (lf 1071979319209607224) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10134610055) (lf 3522841) (lf 747672308155727880) (lf 10134610055)) (node (lf 35737416622121) (lf 15033172003) (lf 1098976173398310960) (lf 35737416622121)) (node (lf 1695823) (lf 9150422822457658785832) (lf 1695823) (lf 1695823)) (node (lf 136905372803273) (lf 116009886015530) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 114908697059465) (lf 3391821) (lf 882786895388639244) (lf 114908697059465)) (node (lf 1515577) (lf 864793392700719162) (lf 1153029269094957112) (lf 1515577)) (node (lf 102762974708232082422267924) (lf 14228488276) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192090831) (lf 116008006680590) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1532059) (lf 3506557) (lf 801718802353356814) (lf 1532059)) (node (lf 35738356211743) (lf 954846689523777560) (lf 1153052362329145452) (lf 35738356211743)) (node (lf 1810635) (lf 7822284278442500816950) (lf 1810635) (lf 1810635)) (node (lf 16980549875) (lf 1062965521945559082) (lf 16980549875) (lf 16980549875))) (node (node (lf 31339370061861) (lf 112163272884270) (lf 8560145024297365651492) (lf 31339370061861)) (node (lf 57729259987013) (lf 837769590141796382) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925315) (lf 112163071557696) (lf 1925315) (lf 1925315)) (node (lf 14020088513050675216444) (lf 130856849883196) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 92918464454791) (lf 3309863) (lf 1062924286098276360) (lf 92918464454791)) (node (lf 16308953267) (lf 11543904286) (lf 17180360752) (lf 16308953267)) (node (lf 44535523156041) (lf 112161460944936) (lf 44535523156041) (lf 44535523156041)) (node (lf 7181262891) (lf 122604673794056) (lf 7181262891) (lf 7181262891))) (node (node (lf 1243039678052057092) (lf 3318163) (lf 4026925068) (lf 1243039678052057092)) (node (lf 16711622839) (lf 1008916277358231624) (lf 936856480001851452) (lf 16711622839)) (node (lf 1777875) (lf 954865381221548078) (lf 1777875) (lf 1777875)) (node (lf 62129722695729) (lf 950352990869733412) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 123158188458128) (lf 107212584501272) (lf 1153022669206519822) (lf 123158188458128)) (node (lf 35738356228145) (lf 7527136356769936703512) (lf 35738356228145) (lf 35738356228145)) (node (lf 8389402717) (lf 8855446061760190873654) (lf 8389402717) (lf 8389402717)) (node (lf 16712130803) (lf 122609505796144) (lf 16712130803) (lf 16712130803))) (node (node (lf 128105521160357) (lf 1116999922454822970) (lf 855775192826642470) (lf 128105521160357)) (node (lf 128107132035269) (lf 1116998268757737502) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906709733) (lf 9298239982621621616704) (lf 15906709733) (lf 15906709733)) (node (lf 141304224686273) (lf 1062965523690389572) (lf 141304224686273) (lf 141304224686273)))))))
set_option maxRecDepth 524288 in
private def p38058 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22cc45b88b9102a20744108883127e210410b80bb0b8e10ac3a984d109ae42e41e4c39f079130b6351907b214a0e042e190c50052012402290b9209a0e6426b8353116e2074467893f07661d541ee87890f1e42fc863871b0cdd24a616f85c3211624a445a8045054524a60c386a320f642941c0822b20de504461946a3999e01241cf907b214a0e042e190c521821f6461a81a50be61a8c21583c927a2134429a89290522422c3998c2d0ea524a674393be8d4741ec85283810b86431486087d9186a06942f98353116e22e440e8821127e24a435186a50b8e5012a06c929104222e41a94ccfa0f642941c085c3218a43043ec8c35034a17cc81890b9073200dc21c8ccf209a0a448458733281a0ec41ee9419104224a435286ef0dfe4d9485f94218c3a19aaa0cd0b9073240c401b90c10872170c86285f320f642941c087d9186a0694667904d0522422c399940d07620f7422b88b912820d3c3a7831b0f121e3c85790bf218e19b41c8862318ca074c831540d8b86431485290c10fb217cc83d88cf11a22074410892712821a94a02c74f0dde1bfc9b28789217e4fae30e8668a7af23449e9c9311281333e21c803707321f642f984d706a60ed49dd88b6986b170c86293b9116a42e4022904d09ae333a619c32327ea4f5c1a74c3192a622ca616c93f103a22dc1a94925a836249245ad07b214a0e042e190c50312069c302860b217e430437f81ed0fb230c46168c350ffe1cb2429cc2f10a630ca07ec0e90e66061c46588d1102a208444c8851128209dc3a882eb01f9170e85293d30c1e4fac115940d2062170ca02907b053a0a64149904d212a422c0198381030e03a41a688b3116a22dc40a8819103a2264448884f27c209a417380faa80b0c642e1860f27a64fac115940d20f60624a1080a90dd608a486185d72846418c0c1861b05320a4c84a908b0702074ca0c9404a84701840e15421a06241ec821809f053a0a64826909500660e04059826d283f20f4a0dc9551121170e9e9907b0312170c18c941f20c6506c0e1801700c21bac82182492185507e83d818904860904a0ed0c3208602a4375541ba0f606242eb86270452430c05482492085506615482ad20c6505e0df81c1002e175c11445c3a7a64fac818860f0456503483d8189053a0a64149904d212a422c0198381030e03a41a688b3116a22dc40a8819103a226448c884f27c209e407d82a9055a16f42e182e705d6418c31f94158382188c85f53eba7a6183c83d8189034e0a7414c82930022413484a908b0702061ca09834d116620549f5889920c60ab49f0541383120c6411053d3a82241bc0c2907b214a4f4c9fa88830532205484a88b307020d329e9d06f06464f4aa08d06f20f619c411d941100c2410aa08d06f20f60624338823d0386189c861492d907602ca414c82912595016a028268a81f254c43c540da18241ec37786ff26ca42fc863940b8c3a1e843345409885602eaa03c711218d501644981af10fb207443e49178b9620a448b54038dde1b92a00c6c727ff1a0c3428576a7fb41bc83d867104720b2c85753fb90f2254c44753f98bce009c0de85e7004e1e1c09682daa7ef223c13553f5a0624fce0518212a7e31a0486053ef90f64fb64aa8884a7d7003c00881c30bae08929f4c31d21494f9e40a93e591660d329f1c68704494f860748272a7bf208444f53dd82be0d129edc2250d1a430a9ecc0a3069a084c9ebd3c911654f5644c895311514f4e149908aa7a30e7c024861107894f3e26884d721724f361cf80490c220f1a9e5c3370dd5214e29b84ea904b20944294ccfa06242e474390c108ae10e4667859309d94f264a98882a78f21ec22ec9551135001e0c38007009a09dc15481c488af11742af8456a78b4e040b453c39256210e47f8842a78314d49dfc59309d14ebe9d78882a77b20fc9ddc945119d4ebe40a93aea77306240248611034d4ede49393b5928a21c29d9c5f7007206629d8c691015e089a9d7c83b0175244640e89110b954eb682190c301521b4634682248d9b1b342e786d0a74f061402a824d036103664b0886081af035c00b80d895f72bec9d3848d08fe2c4a57dd3a71602120c57d4b4185de0b941788b40a7570ba41798b68a7534b9c987837b26514e9e5838b0b090e2be29d2c0510c3206c29d1c1a302220a9a9d0c15d273f02bc2bb539d8e6e18043b9539b81521a1c11453998c4e4e5e34086eca72b0e244a5894d1185236649c88d88ce3418c83d823720dd19be33885cd0cdd4e4e0eb81cb20b14dee2d2937a87f3100c1fc851aa7231a343734eb39d663ad428d538f866e0a242ee8228a71b1774111538b86ea3c2a371d3850dc54e261a484178fa21f3c2f34411882e140c2085387873e138c30683c8a70b1a2c3448576a70715040a8538182b60574013537f9206191e4ad88ea8c8b191c2dc864491cf256c481482b9056239a9bec5a507a2107c2498474a6f70f4423c53798f9a1fca9bbc41f08a54dd682f907303b641f2375c68d04511ba637585d70dd14dce430896110a90d0e110822502be1a3c348857686830d0c2ba83408dbb185433d86dca6e3180433346ad8d5a1afc2f3536f8d5e1b042f3536d8a620bac3ca536b86be4d9a9b4c59d0a3e15ec2d65367824605b29b2d0c321821bd483d53638a5616a29b0c181032d) (ReplayFast.packedGroup 6 0x1cec86186f904d218fc449891b928a246a39dc92905962acc07e81f3212a07dc85f90c50f1e06243138c9f194a071c00c82890bba1ceca0187b51006328a559c929001241bc83d8189156530b6004906f20f608e49f48814938741ec07e892903e642541c0800920de422c19188150472244c857481581fa068483d892903e642541c081f7217e00248378185039208544418815111e22cc134834f0dde1be437f87d52186430434086c8922703f40d0819f125207dc004906f20f6062411e823b2186410c3138061038e270c65b8c2d197e501c4894c2d92520024837907b047a430c31380fd03ee42fc37f93f12805270e1b589c32712058e0b18161004d2ace11e823b2186272e8218627128701840e34941830a0c741be93d8927b1874340870f0dc920f64aa883c925303f40cd80090ce2329a491d3e71105233e3ec90c09027204c006422186f20dca004d07b00124254110838121490886491907b0312233c857892920c6088400b80a901ca410c5578ab30492430c346862704460dac0e34221919e42bc494906301fa07dc491907b0312272c11082250d0e1a348618727198a328c1b582491286410a494c8cf215e248c0049095031224a4156908b066e088446790af0012425449482ad21160cdc15489230312007c9c682889253248c83d8929015203948218241155d24a646790af124641ec0c48221044a1a348618243193e0dac64e48cf9246002484a80fd039241ec0c48929102a21e44679063030608fc15781af035a186c02a93ac919f233c4a080a912792506491907b0312272c4a08ca2939703f40fb90bf124641ec0c486ff27c643024a1c061044a175c0e3493d924624f483d48cf924641ec46780a9127b03948218245155d233e494881510f2233c004909501fa072483d86870d1a430c393824703ee418c0c182af0c3606ba494c92301fa072483d8189111e24f449486ef04d2250612393da9253223c494893d81fa072483d80a9208624b61228266925322cc44780fd039241ec49488cf0d1a430c9b2824704d1233e49188ce925303f40d0892303121a1c11386c90faa0c641a790a49247066c07e491387221cb244fc1610689226e86388998c3a1c54372481783060ab413a472f90f2254c447826680131cbc34680088e5f03f40f99063030607fc85f907b21861be40cd829905164294862908b0bda1ccc004868721821c9c3ec89cb0e5d002600480fd03360c640c482228d47205c006400980121a8a40cc60b0d91002600488189043251445b481981fa07cc831818305320a5c862904d0e6603a413c400981fa07cc831907b0312002412082432086430c054868d03360892004c00905324312004c0fd03e6418c44d881910f6060c0e481ff217e18640d88055208602a4004889f1042244c44c8815116606242f687330b9619cc112822b214a4304468c7d906a1233e0c48224916b185442fc6f90c7d207634785768b8724fc4a289268b7f24f44aa891888a31144224857681fb170c86280fd212a20742df8045209a170c86280492172135c8528029002203f484a81a30516422c0c380e901fe213440a889904f20c8ca09906e90a7254c44c482f828220b6416885e8b7f16fc863481d8e661a8e145908a8b7f16fc3514805871e0dba3fac57108b11fb63a980ff104a250a2dfc5bf209a03f484a90a50b8643140c4860b034e08ac145906f2822422c0c283230e6603a413c93f50faf22744a288868e5f19d430a869d0b96248c4a9890e8d4716fc2e190c5214a43043ec904d01fa425483d828b2116061c39980e90d4642bc18d837d04f20d3c61888988d4703f484a838f0d460c641b946a381d2170c8628733030e42943ec82791132205445983508b7f03f414b909489a71fb42b087f481fb42942e190c503123a1c74590310d46182c07e85bb0b7a16fc2f685f9217e42e49dc822b20de504405182171106221c40a881d10762274397904d0522422c1918275218e0aa4156871b09a6418a397d03101460ca601980b281fb1a8c2e190c520f63a1c86383290092011485c904d09ae1f5c85f871b1d0e41ec2e190c50652011482680492172135c3eb90bf214a0e6401480151252431c3ea86a30c160e040c48e8b100a074c83184d30c4619ac33483dd0f120ecc46788d101fa2074410908b116e2504165834d0ea242bc397831d0bce1a1c8374805808a01240d18c2f0d9a163c27647d7808a01240f6878f0346214a194d0a50b86431486386a30c1641ec1c081891d0e3a2c45a822b20de50440c283290522422c399832327ea220c4438815103a223c44e827505520aac15690af20c60e443eb84d3217e07b461e44d38c460714334806500ce1eac3ce851a865340c435188b5045641bc05181852822429483d8381209a00cc9ec831d0652134c10b87db9106205449647d78dde1c6c13481ed217d134e8579031209a00cc85280a30b86431449490c70fb61f5c3ea86a30c161a4c83d83811d123a142e085c70ce619ec33f90c30ab21c4447c86c7105e10ac4808935017620f441f8819103a2464427893f09a604043a882f3072231c2269d0c720f63a2426993cf0e9216a41ee88050e0a07b432148059c0239444028e5a92531a8c305903120f642941c085c3218a24a461688b504560a448379411209a0614051803306a6)) (q (ReplayFast.packedGroup 6 0x2422a16c10b09d150ae17f87b6a853149409e5427a6e604f2a12c11b11d5026e1ea851a81330264007809aa83b0b8c1c2541b85c60e22108c61d0bfe0842a0cc4f30b5950563ad87690bcd504e1318388a82309ec1a054078f860d2c3ef540584f60d12a01c96112014ff6430816c90af14942628856a7eb4da41c293f192124fa648588c4a7cf14fc32f87baa7b7165435c87f0a79f09ec17f82d6a79724049b453ad8a5616b29c7c961117e0e129c6c3d108294e1e47387dea6cb256c4ac48eb8b420d6c0ac816c91ab23ac4ad88d491db253447650c5898a147c26e90bfa6fe4da242bc4dd027a23ac4ad8856a1731f7c2d688e791ce2562831c27b05ad1d8e3ab87630bcd410e485886898632424485894e93970e14494c86112c222fa44dc5370f6d065e01e8196910b163c1db84e691070bc4298814090f301dc42ec87912a620c2402c62b0c52146a364c68d0dc919c62f085d700b6070a1b7c94f057b242c42e42698bfe19a2110c60307f219b20d7c009057a272c831880510da254c4418879212a415c0c081af20de08848578c312149088615e90950012415c83d81df139606bc33886c9100a088443841af910a410c4e590630d922014436895310f20af484a800920ae41ec0ef818f030224a405490af0dd6430c121861b04d206bc1bc82a906dd22164e59063100a21b44a98879057a4254004905720f6077c0c08241110a015483781b10c36186486190bf0d1a226a4e5c6c9100a21b44a98883057a063c00490570302272c85782cb193a30b485c8229208641bc61a90c30c4e070444d820ca17301844a1820d037d272e15e909520f60dfc004905703be24a485c906e92530af484a907b06fe002482b81df1252272a134c6c9057a4254004905720f6077c0c780a927361bac9b2826910094306a0d886e92531b2483d818f048e0914a0e46c9857a425483d83190d9242bc1bf90a5125220124a1c623128542e611c89cb900a21c643789551122099a402c2bd212a002482b907b03be2012364c319057a4254004905720f6077c0c0833720de2014436895311061b24861823d0cf60852364c2bd212a002482b90a520f641bc1c081df100a21c44a288b7069e1f544378955123221b44a98883139619e48609407045a1b224e5c00920ae41bc0c7818104320854053867127fa272a364c2bd212a002482b907b03be19cc2dd85c10cf2430436485cd0c0e17fc86290bf0f1e500c31f504d8c4e1b92745c0ad0aed208641088709d1314fc28d4c358cf609540538216900b002482b81811009221602a824d030222140d885b90b82065461a8cce910b060443c887b12a625544368885032a16ec6674805900a064a61ccc3904f630ea742c05f0a3522e649888b8999f029c126821698630abc6184cc58596327265fc005016532de0c782cb05124e3c2ec8017038d32960548224993f16643f743b5873210e41da4c35a79221b2619d40f10d906660c081989863092c18e82150426170400281b49567187c2f349c38de230c2489c3d5004d233e00580b2902b0e6426b83b2857b41ec0049057057a072c83181c9057e063c0f19414857b41ec15e881506320afc0c7800920ae233c0df81c703f2189c85f90c30be21be4489906f066e429485782471869244e0049057030208f433d8215110e25144388194919f0c64004905700c2410c85288cf10da21c44a98945110622dc559906f0476029c4894815857a0afc83d818f0012415c0c0881518663274114906f193e176439b81c70382431403085fb20860c2c0538195214a21b44a9888312260c744e14c9f831e0afc40a8289003242940df81c703f20c2c31390bf21861be461a89c2993b063c2eb85dd038e00641444c35919e0df4134c86f283609a2619c2bf185b063c6164815831e2054616c017003e071c2ec8288902b063c61681c70032018414490430bba08ec40a4c2d8bae189c11490c3047a41ba15ed07b031e418c15e82410ce2090c11f9043218642bc05493ca857b0af44a9886d119f002482b873b051e4312402c00920ae00d4818473b830217ec0ca42bda0c641ec0c7800920ae060415e828d051e413485290c50e76233c8378c2d063a42bc40290c6919f002482b8181214a00e40c98871128a249c2fd8c350d1a1a1c4678c32986b002482b81810072064c4388945107e40c46179043015208a2619d0c121864d94618c6750d3930be04f80b28e77002482b818120f6413401c819310e2251445b9063063230b4559906e857b220c43c800920ae0604154873b057a06b430985b90b82186c8578001000a430c0cb821710de41bc4aa868d112242941be940304d130b64418879042a084c2e0800503612ace18c8337215e0df41a649c386de42ba494c871128a22dc1a649138302084a40ac22920dd1ef637786c68e77002482b818105520afc83181cb035d0846387866a81fb011c9c3400981fa066c39d80fd125207cc84a800920de41ec3de821104722acc85793fd214a0e0448947bd92520024837873b0cf6430c3138679218219cca01940719451cee07e892903ee42fc0f9909520f630bc30a90c3214a0e044e18c2d052642bc39d82cb06322acc40a47b58f6a14143de4c2fa14a03f449481f7217e07cc84a81c920f60e044e18293218a17b43c78c2d215e0b2c55988150632) (q (ReplayFast.packedGroup 6 0x139a02ec05d0a35333e2c385b6996f04ac01349cb85ce272a4e1c59f29b125862ce944892b71674a0c40078316001a4aac18527b10d0e0c6834292a714ac9fe494d8af643124a0c2391281065e2fe819692970cdc65b4945831a505a49cc5eb138524ce0c18cce876b17d41da493185de4eaa497c1d5272524860c393e0922b07749d2490f830a4fca485c181276505be2d0816e835b060c0d645b18b3a16c213bc18704ed09d60c3827484f3061c13c4273830e09ca0d8c183036106d60c181b4842f061410b4213830a084a10cc185043108560c2821487630e641d843b387320eca26fc4c509bd06560c0819488cb167c23244dd898a137226cc4c509b116be2ce85ae82d716840b541718b4205c2234c59f08d1118e2cf846288cf167c23341938302064a46dc90b11b5206e4a2881a909f25144274835928a20d2351c9550d4523364aa88cc90df255443748e19272238227ec94d09f923fe4a6894a904f256c41348df92b6237a47bc96111ed22b64b088ac917b22f449948fd917a2482469c8bd11a5212e47f884a906f23fc41b48ab926222aa428c93110a1172e4a985ca9027254c40948fb92a624ba423c953108d172e48785ca91f324542e5455991fa156247bc8f90ab1209e47d855889fb23dc27e400d904e003240fc81f0019206e40d800ca9d718640d9c183036516a62ce85a8a9d3048c0b6c5a102d9539e29585ab8b3a16aa272c5350b1e13929b6c77926d94dae2d0936aa973150ca5c49438316250a61ac185186932960c68ca4a847062ca11539b831a4e6aa72c62727211bae0c686ea87830e7c1e043c7873e0f1a39fc4cd0e7d03ce26780f2834f06240d341c5831607120e3c18b038d16de2d185b68387062c0e141c1831607020dfc18b037d13b626484ec89cf132427344eb899213aa214c3a308510f0e1cf83c2878b0e7c1e244758b4a11d2114c18d0451088e0c68222844f06341134225831a089223bc5a508ed11ce2d2847288f3169423c447b8b4a11ea82bc00920ad422e0d7908a8513063c14453b1831a4ec2a71c04308a9538629f865f0f7113a629b85930992045427454df87a6146aa6ec3a707e5536e247869926a153660b5855508c9535e20d843a89d31dac27454d5823a4d8e295859d0282514c9b154d38a56533c9b454d1883e1162a67c82f1219511608d9444a99b047415d54818b26132408a9480a99722bc43153ad87fa146a478c8f112bd2426302866a91ab23541f848598b3a4eb44848905121625344a78859297714c417980710c7a52ea2d6c59d0b590ba617487790f2953262d0811b02d9531e24294aea98b1d9c3db54c381ea50e2430c4f310c11f2e3e587c90bcd53062ba87f291af253446b54bfa8a604e2a5ec52f028152762c5949ca97752c40a0489d928a2272a15c7830ece50aaa5cc78306121eeaa5bc76706261ed2a19c693286552d617494b38ef21e5aa16c5392859136e26284daa937526c1c54ca3994630daa3ec5a128f921862d08389117e230c4b0894d10c2252c0b694b189f61e5aa57c3cb07e952b64308961128e1e5aa2cc53728b152ae1708265071152a60c482a0a94f0e9c1f8545f8542517c15154a5914a0aea411c00d11fe208aa2bc5a128ad50b63b8942c8da3063436854a38bfe179aa50c11b0279527e38d87f2a6cf131407a84dc91b316841b4936690b7236442d48f1921623c2471c96111c54f8e3e687670fdd050e0c693e28273050c2798138a93b1ff49c7549b827a5266a2888c2a8b31324a2c44e589921392442c4c9110924de49c8936a92f141c28c87b6a92b1e0432487b2a8b31d94a2c4ca384ca097c651542d89921644a165375a40a07c49ba49cb823a0ae40ee814092b316844e542d585aa2562a49c35b02360e1449488eaa9234d9446054878a62521aa47d4790f2951363a087ee822f045ca26548d8a2e145416b548b883e15daa44c7cd280951be264859328dd521e09e836f0f290b564ad894885a70b4c28c82d4a8c351843c854858ac2158c1a25483898a1d2426e54818ee213a2a3fc34b070951f60b68929071151ee23780d6a8f3191c4a450b98b3a14a42bf90b8a78313249e048af92b622baa3bc4c5074e1362451c961114551d64a4879491eb258447a84fc91930d7c4649434a8e74fc41c453bf89924efaa38c4c928df042c29c84e8a71f168c258853b0b6d2326430834b271d231e46488c6a7d324241a593e891cb24e4472546d8b2e1ae4a35c4af08b151a63b885910fdd519e31b87968b53149c24885a8a8cb13342bb54638c4619aaa30c4f707e9517e08881a6a8bb1e0c3db545b89f204eaa2cc59109d1506645f88c512c2242c4308909283205b2a2bd3ad023624340b6886b919221aa452c94d1149515609e9453920a51464a68858a89f1e043bf85e6a89b041c013544b8b32512a4e5c9cb02d94fa69f48384a8971f343f75449917e23144b0890b10c224240b6854d0b5924fe4a2893ea88f04741b29444a7fb16740ac85ab1202258408d836727f9500ea018860a88b14ac2ce8159284e05b2a21c46f0dcd21a643493e9070d510612a927aa87f13242c784e8a87b057ca1dc59702d150e626484e889cb0edc27254378b2e125c20f8454a86b048c47549578afe167445f890112ae0e1c2d787010fc150ce20c845aa8631324272542f9216) (ReplayFast.packedGroup 6 0x2902a7fc51f29fd593e0ee91b8aaeb189caba564d881a080c207446788ce592e2a485aaac9303d444255f38cc657cab23c57d0b5559162be848f0b55590e396846f0e4959060c581890411580e022804909cd53de2ed85df0dcd53ce2c994308aa30da40638170873700b4a6481710aa2055c0aa804f09fa03fc1cd94f6a98723fca2894c2a8cf14a424894f328cd0ae60c18187057118ceb018902898f18cc263563f8afe16aab1ec85101fd58ee298813ca98714c49b694c3027958e69b787f0ac6f15842b18346ac6b109c01348858a6a22129b1c685085123e60ae815b010a01fc01348258f861f7a2a7c52b0b59131e245857f0a5616749b1813d005a0f941f688f50a9e131c21d869711f2209407f56338c8223f443b55cfab9e53a2b18c3d901a211d2aebd5d726d9544e3179512ac5f17c49b08c33036158560469614a997532c19855158af65452b16c5950d8a1fc2b15c64100ee58a641b891e897b11bc25e56278902589620d8466ac471aec3f856219c661b6469a561f8d261f82b0ec6990f861f82b0dc4290aed58669da883eac2f08b49cd8234ac2b198c25a8410ac271aec11a5157848a091c11f9156ac2303bc097436386d20d8c5fa560d8a525832a13c11b284e5322b07c0470791583629185311741582e2c084dcac13188430f851aac0f15ec26e5605974614ac71f560391be1102aeec6012bb958060ca882106a557fe3bc8adcabfb047409e55fba0361f6481155f9874e136a618c795186216aaafbc53111fe51443cb84fb027908960088224abeb08742f3548f8a461d242c1948ea7db4fb444855f387a2126c20a55f186be048c4b08384ab6b56d42d655ef8ede134aaf6c8290d3d57ae1b5827b290957a6a28890526d1579e3a48794abcb14fc32f840cabc712bc07255e1a6ca218aa2ec30328b9238629088e0abbf02a401355dd8bfe134aaedc31b069d20663438818abb316649f1430186020e52a7ad4f52baf30c49b455d5874a1152ae9c80327cd57462bd85aaab9f500c9b455cd8ca21f2aae5c5992b931fec9f15461a8c204d4a7855c7ab56331aae2d36906ca056448080d929d1570e34880af0449418e283850506d6418aae0c15906ce05baadfc0d911b156f60af94888cbb194c32e85e6ab77057c1b59488ab73181cadbc6810bcd56d6618936c91df004447755b3a77a0ec2ad8c19f009556be33287baab5b2414a2889011146047409e814101ea01ac151820b04e206a415c55ab82f22b02ad4c6ef100d569e00781c4ab4b078493755a38332234c43b55a18cc21ed2acfc6090789567636c8708ab3725743ee55998f8623daacbc3a508b5565630683c0ab27108c22d486b90d62542ac8c94f2b1f50bc2d6558d8a2a1052ac5c3d108e513de2c7943f09ce1d041d284f6ab13154c220558791fe235c27b55618d32558421d558592be50bc2d755838efe1cfaac0c57308b155fe30683c6a8930f2ca24557d8af6147c24583a72a2155ee0688026aa2b545426e55798b2e50dc20f9577878e182422c557580c2071aaabd5570fe54dde24a9376801b00343bb8775122d55ce143873e8cb7196c2f3546191ae23fca3055718c220f22ab7c29f273a0a9aab6c8e5120d55ae2409448aad30d940ac94e8aacf15c43f955658c3a1b9aa47d48f09b9558e3a084dc91e323c43ee545b893654d21fbc3f707ea135ca2d55618aa61f72aafc8b9103d55762cc955b822a05a2a9cc52f0e8213b41d283f72a720fcaaacc4f90281555e2b8845aaaab06e43c3862caaa3057c3e695508127015c049555391ca219a04dc05f013555463f887ef0aee181c34286caa6cf1d049b3554f8a6a0454442554d89f61e52aa5c5150f75552621085e6aa8f1e1413f873eaa8b14cca404ccf8a66333aaa1c5e7084a1b7c2395541867e15daa9fc5570fb954f62ec877284fb04ac13e553b81521b421b7d52d06de4db2a9cc4f90f1e0502a9bc3a508ad530e3a094c288e34e142388428a9670baca59553587a211d2a99c53529015256a4a87cb0fdd54c61d3951aaa5f108c22a552d823a0bac0a0552b87961192a94c043078551863a4863728c132de0968cb6aa4f14f440085b6aa4b054ca91c0f502d154861e486090c1a1fcaa8fc0d9120216b2a8ec7410fe5546e2bd874926d254669bf84d8aa2f136ca8ac647120616b2477c597278923861d384db08762384477551383520822a88c4db0c8e240c2d548d58b020e9c46a84da905720ac49d550f822a1dcaa86c52b0b6109f613e80f2aa1718341e25479a8f21362a84c41f08e5541e36c8468a8eb14943a4858309ba215c32384fb28e954163bc8525098a1d242c1936d128e252447a864707c21362860d361218209baa81c41b08c954062f89360a9ff16ac9bf84dca9fb189c0e353aba75613b2193c32711ed53ee41188f8835f06bc00482a089ef13dc3c854d591fe5354a7883a50e8213b2a7cc0c129ef204c42654f58e924db2a77d45129dd53ce61885b089ef13dc1f854f18c6e1e62a77c9050b6153b606c94d9920216c2a6ac8d711fe18dc1f884f70f2d512620d8462a8330a440fb82d8a82f09ec16953fd8a6e1ed4a1894390cb64fce02383c4a7c306840cf83c8a7b30554a6453b390ea210c05e53aba7a20a9a351c02d01ee01dc3518832a74b0f44206539385ce5352862c03f0086)))) (q (q (ReplayFast.packedGroup 6 0x168c2ad970905fe05a414d9713119e3c5c399827510a622cc1a887d510163c62467c0352d3e21b443a88531086233c13957139e123f8cb4f873310da214c13a5709ad9226dc45a85110a260a7c15082d92d3a5aecb848f091dc25c4601a970fad3e5c3604f970b9fbe21d2b84c9b7116a08d47df97072e0a1bbc38f86bd0e3603f4b8583811e0e3ecc7db97091f5d5c2e7818f7f1f063decb84c3e72d195c1e7e383811f215c162d187e710195c0e2d1810902fd5bce2d1880b2c26203a4dbc5690ab65af4b7985690ace26dcb648346936f5bcc2b4855b136e5ac4b7ec29102d15ac62b485670a22144c1a282d906e926de2b396ff04565bcc10e89b7033606940c485112d621cfcb8085db2df95c060e1801d0bcd5ac62b3855b0fe614442d18501050209ec4a581bf0382016c31196b10f72576c4058ff8adff0a74b5c4fdf908602ca7dfcfdf1f120e047df49b7833626dcb7ed6f3034a068c0c485690ace1444289855b02d2041414b829d05221cfc1a48345043a086c1ba85e7004e5be60de82d8ade7066c63896f32df15bee14982d8adf3066cb7b85690ab60dc47e58169052e3eac1c08f76ade715a428885130ab605a414b82912de55bde6318c712deb0d6c5e356f386e60b5ab78c0512d995bbe1b28d9c84b3097412c8ed72d3a3c82b76c26f15325bac7fa86eb2d665aec0548ff11e5e5a0c77156eb8492090c771969d1e5d5ba63dc880aadcf0d9c6014ec580b63b0631381c29d7b4e647974e9b84a2029c10b4e678dd2407a54cc36106b22fd245ace9b1532169445a8e67005e064c43b88fd045a08d476286872d963b042f886e90dda1bbc38986132dc63af2b72c05103655b8e1f78640adc30d845e356df8ace168c2ad880d101e1d9c3f94e67953208b445a8ea71d365b7c7628e672d963b042f8819510da503cb7096e32d763a7ab71c5a50c3206c402680551d2e02a406d56e18b4a4e6474f82411d2e02a4b6d56df953208d2b6ec5a52db7015c06d56d98b4a1ba2b19c2fb06e9576e1be837f1f513b2633d82169d6b17c437c86152c660652754c6f90c2a190274cc00500ed22d67538e9b153208d41168eb5116a1bbc1358893276a3a6245aceb51d62143c28885a30a2614047548195116a21bc4488ecd04ce0de41be8381101e3acc75682ff066e0dc275ac24304923a7cb4e8e969d53168c2f885fb1d823b2476687a10fce201a45ac19510e621dc45c93d311fa3b347548eb10b4622d476482a10e665b5c3ea874f0f12203c1bc838f2bb63ad2b6bc5a3100e0c3440648b58b461f9c40387890f4222d476056d580aa096cb6656c9ad920dd2b69c05b004d3ae61b28d069d3306040cb8193032a00bc01c85f10bf63b0475c8e671d323b242719672acff0014b3f56d190fa06c2b67c5a307023c1c78c87ad0e36203ab66c61b03615b2e2d2870f0dd15b26b578372ad8f1bbcb3c56c587223c62b61c6b10bcd5b0635d880e9d372a6474d568180aa5a02b5dc5a52d5b1a34b5656b38b4a3a8e346861d0dd92a660cd8ea31d4e2a6418c96b2ad6f0be416d56b38b4a320c5e38c49018e3a5c054969d0dd63a7c1218ec49d8702a43754a998336168c6488ea31d4e08ac0cd8a99178e159c2b496b3068a3b0c758855b2d760dacb5b85a50a22144cb608c67187a31bc06387d91d2e3b24b4e829905b15b062d183811d9a3ab4b5fc2ff10155aee1ba83911d995ace7618eb10ace156c1498ec90fe61f6464d4a99ad66169462c8bb91532038474b80c718755ace2d28c590aca156c75e84592d653a8e751819b0ad2159cb5d8eb0ad7b0a5c0b456bbad720a441a48ea90646318ab5cc5690ab605a2b5bc7f32d6b0a740b456b38902315ab58ce751f0e3dd42b385130ab61404148829305163bdc3f98f8d1ee205443ec813516995abe2b485672d5d574628f95d0ad5f09ec1a456ad8c4e1bb2b55cc6b18ce120463256a985260b5ab53caa109022a7a9f6c0a704764fb413356a58b4a5a8e37786e8ad43189ca11569f806a064ab4ec5a52d315a6e2d28239048a3d8c776969981525a5e03080daad2b5a547db8f7103c63c1ab4ad6951f06079c781569583be07b478942b59eee3d1c1298f8885670ad427d82b2ad27078c0f49072828f051cb0853bd806e0ec49de80b4ad2300bc9b053b78bee5a2c9db869ead1b1854b46568f81465a1ab46c5f12c665a2aa21c6810c4e1c4ca21568b806a4d82b44c40127a15a1e33d823d04d64fb69f68216ad070154b41568584d6507c05b56838c325a06120826b2cff4fec0d845b98b72170434f567d80ee234c41c567b814608dc10b56798d021b1ab3bc0df0981598602c81472cc159d629b85910eca50c2229c6e107ae11ca1dec58f083e125435a83bd08a559ce203860300860f1ab1fc5272c7d59c629385b0acdf13bc27c85ab280605b2ac3c52d0c6e561a111c235044559b60218603080e0f12365c6870c1608ac365566b8216139ab34c2290459599e49b8906accb0f7433356638c121834269564fac9e078c0eb81ef20a1593eb2781e903a2417ab27d64f20a5598601f8096acbf0a9c0788288acbb1c3c134565b94ae18dc514565982960242b2bc1650aed47260e881d7239159561858394aca722dc9da8198aca30c8c9244a4194825944515848f14455946248848b1475290652a8a29090e) (q (ReplayFast.packedGroup 6 0xd1c1288fef1eee3dd47a38eb9063a029c7f982131cce248a7f7cfa52d7e09442b48567068e0ad428885130ab63fbc75c97211fe71f542d182f905fe202cb844eb997ba3ae467d4fef9f4a1f5415a8fcb1fde3cbc0e981cb03ae3eac7858ff105323fdc3ec8ff91fe61c6cb6b4fef9f4a5afc7aa8fcb04a215a43ea82b50a22144c2ad93991fea30d4443888d113a22f4b8a8ff70fb23fe47f98fef2dae5b14b8f97189fdf1bbc38d871f1fe23fbc36ec4610db95c560e497152d8a3c2c14d828f03c6078477d8f992bf603a419182a904e55c56288851305320a4c16b9718a7333f2c15a81c90b4a14442898ac92732189c7f981c10fb23fdc14c96a884a30944122823b1ea909467bb82511e8d5afe7d280bf2d7e233cb5d97151e5e0914790571584ae09047bb56bfae2a1f542d197172e460be4b5f57239f4a5c5c15a85690a22144c2ad9721ad8a5c7eb7e82d6ae2f3e9415a97172e32399cb8ecd1902f22b52b8dc1ed03de39eab8cc1c91eee3eac0e981eb03da5c62b8bd7151f4a1f542d197170726202ab8cd5fb1e5d5c5e15a81c90ad2159c3d696b9052e0a3445a834512895c567d280bf056a34acb628ac9119e5c24aed8f90ae130be4a0297091a0d50162b4856728095c2668c834b1fd53e963ea82b50b463e941ba96c92e120bfc160880b1a563d0c7c881cb1e315c4e7848f7503963cb2b84cfa52d920dcc10e837504f65bd6289851105b20ad4b5c96c52dd706343ea82b50392159c28885a30a020694695829d1016551cb7087b89e733ce43ec8f3eadc3188cb8056db8b4a1c543744fa587223e92b62d6952db65b84b628f70adb75a540e496eb1e053e9615a81c91f4a0e34b6d96952dc25bae78381d303d63bf47768e6aadc307240e581df03c23ca47768e7aadb70e347d28f711e060ad4b62c1cd03ca0724b4a8f211dda39d2b2ac05b038557ee0e081bf0c46016c74655db83923c640e581e11e863a54809c05b037d3e962b485671a563c5417c828b06920dda7b1c1d31e593c5615a8e6383923e447e381eb03da074c74a90131dda3d0a695c2b5045634ac7a18e6305323e447e381c903d607b474a805b0386188c8094f1183923dd47d481eb03da39fc7eb8eed80b63af631181c29cc757ec7f54d2b9fd63e440e995fb05323f1a564cac9045e5accb5d88b495931694b659399116b22d45648efd03c63cd2564c1d703963c4a45acf031f06074479048718ace156cb114327916a312215ac327056a21c40bc85a501ae2a5c53e8aa1018e2b2245ac5a51169320e77e82431e2922d636c8c8290e30ad419388b503360c2c1168c3910e22b261c88ef0936f013c03b4871813e5c24b6242b5864e0de445a85a5056a066c11a830b2caa08b47318c39119e21c44db8f031d9e099c449888f112221f441a8847107a5b5477e8ebd03f63c4c37c8d2b0e3e3c442308eed159134ae2d28d2b159e11840718f109d7b027c2d285a3041a39ac38d802b009e01dc05b80cd07ba10ac23f84b71e2121c64388f88936f22d4b4f886f112221d44218035056a066c1938235045a0c2c7318c39119e0de44db4c39815230e215ac5670ad20ad41a2827b1d7a3f2c18c832706f222d42ad834d116e4ed4b4f96fd1e153c5e02780729d7b2f1c624836918a50ad619382b51d7a05e454b4ebd9d7a3c5c7718bc70b4a031c0bc8aa09e2f02a437582591fe93af66248bc706ce318a15ac32706f222d41168231056a3d8c7e58f551e2e169411e82371d7a3fd27b1c5a5189208e411f82471e3a4e647b142b58b4a3ddc7a38c4904960ad49cc8f209e2f099c44793c90ad2156c7aa890f06465bf47cc4f0da76a5a7a438cf1510e25a7a782c5690ab6556a776c09f185e02e4014802b006e10ac7358f0d011a567a61cc5a52d3a5b6c10249b7985e099c76b494b87ba12da193c94b064e26dc2b4855b045a276c7768c391eee3f2c1c0859b1f5530e6b7096f5176e0d7c61c4eed864e26dc11689db12963c5c4108e67abb63dd41bd8f7093b70cdc1b9494b936e08d4116868718e20c9c0c785690ab605a408881052e0620847318e67040a08344a5969d0bfe188c46789db0bce09fc1418c2d0451399e06e807f1442009c10d83731a32233e12c88ce9cc75b2cb5d820684b3398c12382589cc75bac7bb48cf9dda3fd41228f88904315a42ad859b851a05a2193c8cf18e2233c2d18dfd116a26dcb81822d031a08d434388cf0b4a166c6f58e671c0e1b146ef857d08363c14b798e050a5216b47d28feb1cc620844808325064d399e46785a51bd622d44db9703045a063411a86870afe3c14b798f911e325a7c437889104de099c37786d91ccd3c165108311053e0a8407a87410ed650546fa865129fe0834242808d1ba120867f58f19069e2084b4f48cf8ad2159c4678375068a26dc116823527363c1478b96f795322f741af8cfa9e2f26dc7bb8fcb1ff20e04b7983111f553c16b7b89451eee3b8c79782411891233e78b82fb1e0a22d44db85690ace08d41168687119e0d14b7b82291e160274b84c0351e975c2cb4f4f179e0a144428988cf05ad3c1645a89b71e0a5a7c43a884310e622e401a80b3013a028c7a582350d0e3c5c11457038ad2156cb8181689e2f3e5c18c85a306a202cc3ea809f1db65a74b5882ff10163e92467c37306320aa44db88b50ad2) (ReplayFast.packedGroup 6 0x249c0e58c831a325b3c11a4927856a06d4b6288cf05fe0be412c96f31e85233e15a81b504b25c4c56496c50496249c0e58f3b119e0dd4797837d1281233e0da82b504b2249c0e58ac91e765c4cb62824b06f2233c4a0c5690ace3cbc1238eb906320d141a7828f051a22dc79f8ef3276a17ec01c8198924f0ad40da82592e262b24b62824b0ad2159c2ad8c831dfa249c4678f0b1d72351c1a2828f07261fba493d6a92715233e1c696c484b3072412c81c1037e188c02d88cf1e26242e0f78e6a919f07240f181e12bf50966b6281c905f20b04a0282af1e16078c0f08940836b06d446796c91216144c288825913b60b64b5d818d06e6087410d831904960ad40e485690ab636b40d181a504563db47c48f87124e5c04b5a8954924f0aa42ed8623037a009c7c180e7127209cc44e89269b5b0964b6282b492833fc47768e80921706d41ba88cf84b206d415a85690ace156cb628f77055e5bf41a24259836a0ad42b485671eea233c1ba8f772dea0abc1a2828b15923e2412c8fa4919f06d412582b50ace168c2ad82ff1f22203c40586ef0d761fcc7c3829905362b247818ef71f1217dc485867510ee20a434e42af92462a64129d6e71a31094631381c0836b06d41c98f90836b3dd4128837904960ad40e481b51dae5b147b882531f12233c7c181f11cea016c0df82af1e8e08ac7c3940d1271233e15a82511dae06d41bc824b0392188c0e1805b1cea3a9c04f802b10e30d4c059838f908622ea157cc35111222e41a7831d06463ddc1658f6c84a73dc41288ed7036a092c15a81c90b4a1ba4b5d86271e8e07040e196af00b639d40f88f832db621c41ca82cb1eda0c8c6d68d05018e2fca0dac251056a3b5c7b88f2103b63e0c0da825b049a3e24b598f46836b3dc415a8f2103b63e0c2d281b51f121ba4b59870f046106d61288ed71e4201547b882b52d8a0de412585690ab6186c0da8c351e8e08ac0b48f211ee2159c28885130ab60a4414e8f6d05b21fcc1568cf8836b221c444887d117206d41a782a9055e0c641bb8f7684a30ad42d280bf01ae3dc4b7588cf1e41092e15a85a504a2250412582531dae5c2406b96eb1e420e3c7b888cf83b25c5a1c7c7d52dae3e42129c8cf04a60e3c695c3911e290e3e46782531282092c3ea82b52dae0be41c795da919f0ad4128894104a65bac2d2824b0dd215a42b388cf1d2234ac768915703a6072c75c8edd1d9e0a2c1a24e91919e1f54b8c96d71ff134ae2d280d702f2094a467c5110a265ada129c5a51282092c37487d50b46203446797152d7e407c7fc8f6904a60df468c494184a20ad47708f751d2a3a44b5f8fcb1a5625047f94e959eea3c447b18fa89d233dd41288ee1056a072417c8d2b071e5c4c737c061037d34ae15a85690ace3f2c4a08eb9068a0d1c10d828b2d3a5b749cc4941847e08e4796969d1ea1092e12882b50ad2159c77896eb0496250476881d303963b7476782f905160e3c7718345047e3ae24a0c24b056a094477896eb0ad2159c4a088b51d223d7417c828b071e0d14b908eb9047e39bc0f78f34871f0a2c17c85690ace0e3c1bb8d2b06913a462d280dd01ad25562b385112a8e1cfc14183769283169406b80dd04960ad41288ef12dd6250478a871b1d2a255479c87d903aa3a4274ac2b52dfe4e624aacfc303a63cfa4a0c2b504a23bc4b75824b273215a42b382f905162554695834906ee3a5478e8f2f12823a7a74ac1d51d2925561c98ef084970ad41288ef12dd63b5c790824b12aa39d40e781d91e063dc414c8f911f1a1c6c3ec8f8692ab094476b96dd015208c438d8f9084973c841bc8f83116a076c0ee8f711cea0a2cb6e8f6d1f223a9c054838f1e8e3ddc125832b12a95bae0e485a52dd63b5c06b8061284606fc31182f91f063dc40f8971781ba39d2b75c1c92dd65c5c77486230382070c17c805b1dba07ac7345717839207b40f78edd1cd20be480956eb8392169406b8061284606fc31182f901ba3d76b8f971b1d193bc615a81c91de2233cb5f97092e2a3d74b7597172846188c313872b01be5c841be8d19048e5a6ab90ce8103de3fc2b75cff92d530df411f8d189ebb15a42b388cf2d7e5c541a397090faa0ad42d1880b2d525c5c0eb82310e363fc4b758f5cad53072428885130a020184a1181bf0c460bfcb4a96a90f715c7e0f781eb1f6d5c5e2b48567068e3c74b758f2eae2b5c2446787d5056a168cb4e80a92dba4e64695822b10165c5479c8e6f0f4a07ac794571583a607540eb8e7b0f5a3a32b84c8cf2d7e1f5415a85a31f22202cb7a969d01523c84b6e8e7503ba07647c187ad1ee15bd67bb85690ace3d1c1a396eb863a2a666ce89239532248ab5fc7d5056a14442d1851306ea0dccb6489db04365a74b6e82d905fe202c69593991e4239d40e78f02a7334e640e581d51cd54e6673781e11df9233e12887d5056a168c76b88cf06ea0dccb6489db043a4e6476e96c52d625bac0f68d2b05463ba43d0880aa7335b241ba82511dae1f5415a85a305fe0b044058ed11a56072c7674ef184a2169406b88cf06ea0dccb6489db043a09442d280d70faa168c778880b05fe5bd276ac2ff05b1233e76b8ee306fa3b5468c823f119e5aec7684ed59dc63b5411c8d189fdf19d434f4fa597ba33ec1af8d189247341c1ad8bdc84a33e942b485672d7e))) (q (ReplayFast.packedGroup 6 0x19c676e8ee107023b5a2adce670a2309641bc85690ace156c33885111dc6233c41082ae919f398c771451186f2039c33888cf0a220bec5648e63a80a248a564cf0b15923a0461b81e11eed144633885690ace156c28888218b360d12288c8cf0ce20de4073850f0a22168c2898501055e3acc7e58f0b159200d47408f7703c23fe461b819306222084439886f101e202c7cc88b911221bbc3ea826b06a25bb41918f548ce315a42ad96bd04b20de433848b585820dd2338c6711d2e22d475346719cc619c476b8ac91cea39fc0e48955039e328c7904e698c460702338c03501ce15a42ad88b50ce230dc0c982fb10da21d41b8885310860c6405981691042002c14d8edb1dde1ccc13c467183c607840e58ee91cd219c47684e7f81ce58cc61b4e639d9e3c0c45ac8b506e92b262d1814d01ba05fa45ac0e70b460b0417d82fd186e05fc06e939884b30de42b485670b46156c12c8ac9116a202c17f87a51cc605a41468e7b86ea0d12731c371055e15a42ad8169052e398a45acac904b20de42b485670ab622d40b4829b051a0a5c1a289231cc7143c28885130a023acc7fb8f0b013e17ec6d6c0351b5922d61ba85670ab615a40b4829b0fe60a5c07385a305820bfc17d880f0e3622d461b4ac995920962651c62305820702564c5690ab605a414b8f191d9a15a42ad8ac9053605a2564c035013e3a3481146718582092a12cc2590ce1276e41a8886902f0564a64445d8c0a3bf212ccef3017e0de407385110a263ab404f8eb104b206243058ca3102e276c564871b1f7e5c14b5c8f8d05223db4a2f8733039207dca0c8f2106e21174b6a49db8c165c0c07385690ab63e0c4ed80e300823dfc0d3808d02d23c1414e83c71f1a398c7bd4817994602fc7798eb10c163ab404f83792e06039c2b4855b0702205c7eb89db01c601047e981a7011a05a4782829d078e3f8c7e78e638bda10c41f393bc93b75c0c28885a30a020394b5c871f053a1ee4407481799460e0405f8ef31d62182c0c4837901ce14442898ac90e363efcb8282491fc63bf473f89db009e5ae4148945f1f2e07dca0c87331e5a0dc4b66845d863221ec22e8816994702fc7798eb10c163ab41bc970301ce168c7318efb15921c6c7df880f1dfa3dc41248ead013e02fc07380e51cf6013c65185a50b4607240fb86651e5212dcb66842b016f21ec41e80b69df73dc430580bf0a22168c2808fb71df6039438f880f2e0a1ee277dc0e300823ecc0d38703039207d4b418f289cc75c0c0738029005600dc0d38e7b1f5e023478283c684b302fc7798eb11d5a096478380351cc65a54b874e639e0e00d41bc871b2e0a3f0c2fd8e6284b302fc7798eb11d5a09647848f75006a077cb874259813e0de41c08f03006a096477d96951e953bee38d970505420b2c1ba42599e060de407382591e4230dcb4f820710da2b24a0796d51f7d3ac61bc8f111df53ab67568ea707023ac2788d6df2e06039c78887210c0a039477ec2011df93c462b4855b2d6a159c28885a30ab614043f996e89dfb01040d34efb86f23bec77e424b83f6092a77ec3792e06039cb6f8efd01c60dcc1bc96df01ce3c4439396c52d6207ec61b4f118ace15a41a496bb2d613bf60728e6b0e42083461b4efb86e63bde13d83749de7399c778cf771f560e047e54eb980ee3a7e41b88749d1b17ec6d6490b92163a340f08f129217078c48541c58c4e0712735ce9f1cd63c0c0f28e749cd707ac0ef8e6a9d3f3dc478381e11cf53a5645b889d04e93a4601a8e63813e36b6b8581989a5700dc6174c8381ba5c0a564d6cb0e2a5b7a4edc38103d639fa4aacf031cea07a47c149278c460712338d7071fd50d8e3f796c10fe50d3e54a82b586b62b92157d6f7055e5bbc60142afadee359a12cc2591ee23c0c0e68f2084b3096477e81df1e5109660e981cb1e0d092e311805b038906d633c821681cf0ad40e481b501ce092c1578259038206fc1a7862300b619c4b90425984b20abc145824b01ce06d415a86710ad2159c1a283631e5e075c12182371fe23fd4b598f5486c708fc1b18f2d1e4a0c6c6ab42af8496039c0da82b503920abcb8c8247047e08e41a78f291e763c740f696b31e690d3e12382512d350abe0738d2b06e9092e073892706ea0ad412581b504b20d3c1574927856a092c0da825901ce0d3c2b485670ab65c6475c8d47068a0d1c149822b0fe50d3e1a785690ace156c280828b05320a5ca1c8671068a3ae47978ff71df63e640ea81d70e6603a47408ff12ce63fb401d84d70bf21fb21a7c1c9038206fc311805b1eba0a2c1a78671871a0dd21a7c5690ace0d1475c972081cf096415a85690ab6039c0b482f90a22144c14882d7055f0e4473140e781ce05ccb8140e7856a06d4073825f159209640d281a30312092c2b385650b46156c4938e952e0e0abc1c096c9045605fcb5c8ead1f765b7c782946b053a0f243f98faf08723492073c92715920aa412c81a5034606240da824b056a072474a82af06e65b244ed8319043608741a788b7113a039c0de970112aa1d7c70340e78392070c2ed8623004e039c1398f9503da3e72157c1c90a22144ca0282d7055e09fc7d581ed03d63fc474086712dc12b2649389418a22144c16d82d913b65b22493c259119f0a5cb5c4259836a0ad4b628ac904b222d4b8988cf05f2) (q (ReplayFast.packedGroup 6 0x35f4ab19478abb714a407a91ad120a5144a5082f305be240c323857d06d60454add827b0682063464d8e4d14e239fc26e8741054156d6a85852901ea46b448186470afa520cada81151af956d68d689030c8e14a42be80f52906057c08d890528a204ec03594a105e60b7c1b5811504f60d141b5827b068206341698a53191239fc0dc82a1041a180420b550b82f2542aac4d4870e8251e2539ca731b7954c62c99347a7824d1aa97c6070ee5546e175877911fe22949b682b70e8209c415154b38b2615da76bc17914f1272e4e58a86951b3b5c26c4a8782f22c8a539c3671a79272ea59946b151a272c0bc8a8714e52b2e1ec80d10ae611d2543c1790a522b2cb23848b150d2b2e48288ff26da1d0479d862f05d61de4294952f150e18f453e49cb82f2272c53d4a938b2613b24e5c179235a241447f936d1e76240406c956915ca1d0417581230a522414a2881410ef21674a3c89cb098a1d2427e83e51c3d272e294877905d618bca978123120a51440a094a11202228c15c80d90b3a10ac1cd8acb06d2164c27693d1054a09c44e58c48951b52cca3595312a3605e42948a8d2b124db43a08a930ffe56662cc87ef2b2315d40b455898afa5642a9ac57d0b592a36294857d2b6a1d043a493c1151954c60bc8a7b235a241447f936d0e824f040bc874112020364ab48acb0e922b94a3c8b2c959714a4175890528a2528479a87790246240445182b901b216741cd8369159554be18595acaa5b0d9c40b551b82f229caa8cc81715c954460d18234a9ff1aac2f354f1a9fe2b9213ec15b04f93b5e3a08ed6a96752cc0bc94f0903f58f440f54f1a9e22a54a85ca7b15ca15f429485ad12020364a7fc81706ce2b52a78c36b02be09eca428168a96705e456e54798ffe512aa35d1571c0150e640b83671a255036304960ea8170f4473553e180b602529d5c48b074e54642d553a58b260d0a9ccc2f906d60e529c5c05b038d4d1e9e884eca5e3062414f4b0189162c0295ec599022a1dc49d551ad8afa153a8abc179165143f6a509063a8a6153a811c6932a393fe61318ad29fef0d7c1ad8d569feb1b2c1504ff38696524a415c6d91fe220ac3844ff18db258927f6c00f0022034a430c15906b621847eb4fe3aaa6119209fc19b023a1de447f88a5027e4db415b80f50e8209c41524fd782b20d6ca3e42bd8ef2046c17889471292253c06c88a326ca0af4a6482b71d02155c13880f50fba1d04152454b8a9656227e9d31b0b6a4c2a7e7c35b0236205c9b988829f9714c417887969f8710e494642d585aa1f727dfc7791acd3eee17d819b04093ede9f0820c9f2b148c7ca4f879dba14e4a858f869f674b7c976843922353eae1408faa9f5f43f421892689f5704940794fa9a5be446c21892e69f4b057421380b09f3b063c0c582d89f334bc48d684d725bd3e5e1ea80689623180c1e44799a4a64af4191930e8f27123c2418b1080fb13142c0882680f701ec000807c89e31e4c27887989f2b51e43cc4f8d82b256627c4c2a7053e1cdc1444f8782164efa7c1c49d2a693dee04083d50822104c24e84ff2c353dd62c68f749eef16343a0874916363dd62998115287106a62c095f8827f04743bc853111fe51444528f3b027e0aec317806b03523dc60cd82089edb062cb804f6983165b8275ac1e31d693d8e0eb968286df14c41b74f5d8a4e54c2238c55f08e1235629088d4992b149ca784327864e32527aac60128153d4601f96589e97079cb494f478af653fa7a1d60d2c093cfe28f951a9e7714c4a594f398b2e51aa79ac5312a590cbe306832e9e5f1874b2e414780b2051a796c2f920c5065e2cb952e830306040cb43b5806e0ed2794c51f0af65442792c47908ee0f64b1a4f218b52124448389370e1939fe13d81a1033e39fa231c4850796118a27ac0d90b421f0c475815909ea23da238c0ab08e13c76153829f0e6e1dca273c39f0b2604542734f198696587278ac47b096d3c4e3b384d29e230e7c1d18597095e1152785c53729e53c262cb8efa9dbb164c76e45878a66161ca184f07873e0e842ed85d30a7612cc206840f011a19a2782c74926b93bf61cf8edc9df70e7c1d1845a9de74d1c94b86f526913bc625484549ddf1b9423d4ee98aea1fc24c1c9890c6e260a76dd65b14a93b4625a8eda925f593c768892f238607848324339867215da117c223045d3b8e3e687f09dc316641d184cb146f057c3e68576944b28dc240848b144928de51b848514453b7629c966a8c6715f4240841b0c66574276dc39f0742022c2a0840e9daf1aec2694ed1ac9e41f48e781cf24093b3e1cf83a12bc93ace2a1942a9d6314dc756c59309cd3a5e2a184cb07421e0c094851a9d1b28fc51a83a714a53a06178963a9cff0b4c0db81b902c6105c1a24e7583360a82735c0cf084e11d2478c58311e21372733c49b27490cbe27183c6865b0cbc2ab832c8cb7194432d46898c3a1a242f34e63818e05ba641c54b0aae515a61ccc6d18d21d246374ac995ca0d9456e4955801e004406d494185220d1248ac62d0bcd039e0738259198d242e0c7818d0691233e0c189148fdb03a401687330fd9208602d80908ce3242c4aa455b92c20e22288c35b16f509662ad851104b20de433896b91de215a42b3882105220dcc1a4969d12820dd2410cc8301ce39ac61b8c392d91) (ReplayFast.packedGroup 6 0xaec3cb83891ec605c2afdc265071557ce17282f116e1540e24095029ff314a417295f0989f0bbc1728c4e801b00340bb8ff8abb70e9ca8d555b861e591aa9fc3812519546e291858109b1537e2c9810b02d1527604795f2a9331e1ca6f549181fa512a810c81120414e7e2c9853902163e1c862830490c3099431c82ef10c14e5630483c0860b04a41828150870752441c152af8252023c18293829ff300340b98b22948f04a417e81508edf1dbc3af85e6801b5964523800c9f5321f441f4f7781ea0a9a24cc53b093216da746d3950f29395e34884289c87105c2bb4dbb82be556a62ec27b1ce929661b08b64948f1ff40bd8a7a948b11f47d447fd948e296462e87fd02f6046c2c68dbb15ba57fc56a82f102be046cb598a449b770bc40af95bd06aa2b540b4826301ea0e24a4c8e8092270e844894d7784f635da3feca5918ba1f34680858d02f62ca43fe96229a0305ec5604c5d948e29646808c5d02f63dda680c11b18ba057c68082f10b1a16140bd8b1b2a46215a6d8c36115a935fe1b48d189aef0bec1514d6b843608c26a8c15f02d1338e0af8ce29a030454671c58d02d1296652c817b15c9296652382f102363f5c52c826302f62b52546c74110d5296652c8a8d293a32f60bd8b28951b291c08d88eb10c6191c52c853102f655145948b1b160a2b043fe8581074e2a321a9d5db06a5322e41e8832964f3fe45934a5994b231760bd8b2c94b329645234a5f91860e2252dc3611a0d29660bd82f11fe62b92467c8cf102d291e0bd8af692bb0d9c68c48cf86ce343a1a1d39f068515e63bc82e50f2900360068bac80fb106c03e42d585e223fca2888a51e764db47408883056e0aec39980e90af104fe07a813f05a9207e467805110f100364ae800d0b325adc17896590f125ac4672881f02be5aec3e68375068a0a3414a92d52d824de24aec00d0b325adc12c965912ba057c3e695bd04f63b841aa8349031a339410d817f05e2046c0b480f502220414b1d885528a2036446181711a7a0e24063825f1c725a6c6484a45aa463a024aec00d2d6e207c67248e991d234dc1328c4291d3097c1318c8a903f0bc408d8dbd1fae34f412f8263192239440cd96128af309e49e388ce85ab0c5ca8d42bd8ac25642006d65902fe15e4b5b800d0af20c64b5b8a5f2d620bc408d8ce52c660af452d8a591b0634ec7208779027e5acc43288c31d0223640b8838501ee03e40ab80c32abe0d4215ecce5033615e411a86932c665adc52f96b105e214c42c282d519ee34bc3bc82bd2bcd0b562c28ce5033615e411a86932cb258ccb5b8a5f2d620bc408d88e90ef204fc16a96b310ca1d24740888311b205c45228a47005a05540ab80c3103d23a62c286930a6210ac3c48d770e9223a426c8c5d102235fc7c68263255d23a647488ed01b22574a9f94c898bb0e941d396151ad5298615386071e3915e6b5b8a5f05e25964530836d2d620bc43c48579062e5b2c62e8d0104be49922bcc2f12d625b140cd822d046a063434386930452005c0088023278a15e42c98cbd1b7634046a88db10e920b5265ec2f102363fcc4758d83027e219252fd65914be05fa530cce31fe632f252fd6b72cb210acb5f8e8d001b58cc72b85852d5e0bc408d85311a7a298452f8e571922390c12f874928ea03dc07c947d0712155c0ab88bf1182230c06c864726ca23fc0b884d90fba1e5427880c30bde1a5c0064e8d8f12202c13d82f105f63394b19819b1cea0a7c11a95fb045a03f408881051f1a063410d92df2c2a3a3401356bfad7e5adab65c11b1fe63f5c69d96c984be323ab62c11b01ea0454b1d885501b2205c6dd94751b615afeb5f8dbd0696395ab5fc2f1292636f2b5dc15f2d7316640b4569bad36009a77bc3491dee0d1aadfc57302d10b563bc853126da0b544a385572b7d5adeb2c8dfcad670d7c42a945101b2228c4618171057609041c456b186c20d7c67b56af86c234f23b6c76d0d661fcab54c49d26f55a7624180c71fe15a6e65b81b700fe03441ec8068ad2b1bacb02969382ba15dab41c3671a2159ae0388140acbf0bc47f9565d8ad611eaa97c5cd2a5d199e2e985db0ccd250e102894304193bbe2ed83a10bbe0e8c777565b80ae034ab2cc17d150d55c60249570aca713f42ac564f82b60a2219ac185030e0cd2b23c19b054d58d6b2f82a0ac67057cb12c1152c3b164c0b452e58df24b92b0dc1bf038201944025605815e08a2193c327203d57ee03f81b7040957e60c4818d0459110e106865d26e110fe21f8549088521ae9b6886b2ad15796282850705b14dc610682050c464dc2aedc5fd2ca556d62919482ab13182434286c6aaf71a1c363552f8bae1b1aa47c687045151e6282850705ad1cd639a87d2a717015c0485347840e4e2c1064f8d8ba254ba76bc59305324d1a2eed26f25de1be497545018a0215da2e8c5d10bba1b1a709c5a11f192c5e291852d1c25272e4e580f528f23b5c58b53738902591a76bd563024646b417594532c752c5e76b946b139651e458b81230ef203d417593732b12395a9b9d479139603d417581231b7a55a49b9963a962f3b5c3bc80f505d6523c0bc8115162d521e1758123290d51e6a3589cb28f22a1a16ac2d50f2951e6a3c956382f229eaa85c0cf2af551e6294857d01ea46b448186472a1656d4aed81151b1a))))) (q (q (q (ReplayFast.packedGroup 6 0x46c377842b0a521684b598807120203643c695632e765d12ab1d65f278e353a3c6c11505aa165c0b481530ae6515c79c86bd198e597c67742d5895e1bbc18c8597085614a46dd8d5101ea0b542bf96b321fa558c48182f105d61e34323974d1abd0b5629495ad10aa514406c89050b5a4da42a68df31af6236416a55ad82363a04a5082eb1ac9558e08d85290b42201c87e82f105d6357aa45d36917494f6e25387269397198c20648078a525acc48288ff1206191c48087490f221e54179975c865f05d40bc832f14f50ef626485a5083e125422983bc85d314a4b59890511fe240c32389010e920ba23ffc5a529150ba6174975d0f210e6eb248da4865f169c0ba8379100e1bbc4e58179161e165c1cd87ff0d724f6c19784d2873705e456a8529165a5acc4829451120203644bb811b0b42558c56e95ff0735558e0bc8529165a5acc48080d9100e169c0ba83790dde272c5878ad52ebe165c4be897905f20dac8ab8aad05e643f49ccc0f51aa1455e13d82d302be0d142cb8e7f03720a8420b8607065d0e6e17594f51e6a0da41cd90fc9593107c2499750900f201c8ab47d78a5218dcb948491120a1f5ca6a480782ea558c40381151592057cb0e4807900e05e4ad68741100e4e62addd30f0fb24d42ad6cb1b2bae2b729ccc1790a522c6c9cc9368ab2303d4b5d539982f257fc48288ff15ba0baca5a8f3b2b5a2ab2403cac90f12169cadd880727312b260bc817514f62b240bc8b0f091e05e429497610b612b260ba817914f62b240bc85292ec25aca564cac902ea558aa8cc0d9102e355aa60c5972ec94f2e2cb86c5298250ea564c179165a5644b3e8ac90ee254649e58b1aab2305e4bb18b1b0ee25642bb2c57308b559f62948ac92a3224049b4972916361394582551981b25462ac8c597022a13b4a1f85070a0a0be4151818f054e575416d83912b2251a2aeac5972baa15d4a1d55d5873e1fccabc86c503724ee2acbc6c52876165c07a95971e511d2e2cb80f52baa136a1f0c74b098a046c29485a1294204ec79482f30f1a00c447a83e100a659f41d8576382f24da4bb0c90101b253c2bafd52d15c95d762bf8529098a520c79f88f5007617bc30b83df0c820ec4466c8cd123156b618595acaeb7165c6dd427d820a09f2ad6c62f2b59538ea718168aeb30d9ca2b564b90ce036447289012c961192babc5a508a65192baac0bf06aa05c2197c57108b2129c2ba8571065e05a21dec3bd1c8551962f3841728c95d4e2a685aaaea3165c1db8454a9cf2404a73446790ce0364472890108cd5d362cb974cae9f166464f87412e9b136426e83a501ea5d2eadf8454ae930454a3485752c395d1e04684b50cc65854396820d00925ce2ba2c8171b295d0e06c881718c50a1614280f29bcb12446f254b58c7252d2ba0cd612ad23662b9fc36719e15cf636296f4ae7736541b28d5e9a13363c1b38d08942b3c4450a4de5890a3792b9cc60907915cde0af890a9bab5284a2889052e5e4da46ea5735ab7a03d41aa9426ae670bcc638573192622d141758c4cad835b04b4d432f88b6011c197572fa35a0032b96c3db00d15cae4ad8386ae5312442d85427a84e52842a69062a7f709ac9fd81acae4f0d6c63157258d263c82b91c3cb2ce22404471956aae43003463c570386b6296aac7d58f11895bae2ca86c52dd552c6b818dc09f2f2e9c5bd93691f2e52c44825579aa8e1ab43f94161892e55e2081c10302c1588e06c88a311fe588ab8fc12306be05c29f8d3f126d15c6e0c7818b05b933be1af8ceeae33097c1c45717acce1c2ab8ac35b1b495c4e331880eae1f068c116570983aa5bc27cbc0d912024da45d341b7836e3e5ab83c18f031a0d02b82d66307910b569b582d510c95c0e683970186c2504ab7fc6bd04695bf61e5847f07e55bde30486072861216e42d94aeadeb066c11a4cfd91b233f26d5c81706ce345a6d1c36528ad367e6cf8491090a36aa6cfcd9f0912368aa71c5970ae6538c9c055e78ae63ce2a83c3cb2a0d3ede2cb857327020efc22a4e85811a198c7db961480c7018c74254578afe515a87ec57f21f955de6ac95691b1d148e29195e6aac31614ab04fab8236048c5b8416182c23eaa69fd57708a9324e649826304ca311a649cd3f04be324a3a9cdbf04c634122dfc7530b7e1902b79c35b02b24dac40b8b70ad83125c73554b191fe52c447553c789ea14a4b59890d118e241447f8901114603643bc82e506be048c4a3857926d60aec3cb838902e21d0c0aa80550c32075c1208279278e06c227ad6c109e933be1b08cee85ab046c3bc835f05a95bbe07a943a89eb14a4b59890d118e240c9b28901115a03642bf815906b60d2c27a56ed9a9e2214b748d4aadd7107c24b8458add31244a6a47d781ea57da33bc69919d113d63e1940709ea23ac199816f070e0cc43f087430cee047c053823b0fae09dab73d5e1280d5b8610d8348adbf17f40cc56dd80c2034a434c86902d9512623f9448adb714a4b5956d78b0656d2b67c3b71db95b2e2848576ad8b160ca0356c185ca23224a7d3f12d65251e3bc8123056e229ca1790432d8115e62bc8947129e0364a1796c1a6d615342d656bf8d7a1162b59c57f0b5930c62948c3099f30d841af8cf8acb3054ca3ec36104c651f2aa6c4f32a991f5e3eb8216ac471de4172835f0246) (ReplayFast.packedGroup 6 0x191c294880682d72854294816b2d6616c423e85470c2e284c6ff8de52aba107cb188fb68c2f15e47034547822a22146e685791b9d05ae08a88850b2e36ec50a89011206241406c936511fe235ca28836507c605ac27ed439170d05ae08a827d0b2e15e42df84fd171a056408d94bb102e05ac1aa8367017e151a2dfcdab171515e6a3685732ab9151e61e8741287e141c282971b09da0efc28184af2d8203940359539090a343227ec5970afe1f0c3ee86932b7e3ce21f1c5971b7636721b2c90101b2363c174cb7d1a12205a15cc6c50fe5014e1748053027f04fc172852902460d7c4b083891ff24f1c3bc970104ca0ae42d685b10a9a1c0ca56936a85731de40918901120a036445188ff2ad205c415d879706a2015430c96d1116d04fe294857905ca0d7c4a38733024625841c493c70ef216846b285ad26d216c42a6854726d6219447f88a509fa1e5c15d83e30bda185c0eb85be80a70ba409f832f00a605cc57882b906ca4da4576436592020364ab4878d15bd0ae60848529285a221415c96b32e52373a15cd46f0e8204244428779120a23fc3c886371ba1014e174813f065e169c0bf805301ea04545c6852905d65284a13945106d224149b48d0e80a7165c6a88a8d06ca014c5c195c516e9014e2cb87790a520baca33805326d216c45078a0d1b9611f42448de102d250dc20f83d11cd6056c1dd9631004d014e3bc82eb28ce165c6a881230a521684480890501b2228c47f94512ad20ae4a5a8f35294227dc6ca84c511ea014c351815719f90d96294888506ca2dd45be956928065ca21b2c4d10ef2048c17587d71b1e55dc0ac886b06ca511c432945711fe51444528f3b1e6a0adc31a87ec951b1de409185292e822e1c6cc886501b20bac0ac886b06ca23fca2888a51202511c3cb85ed28ae3cd415b89efa6d21fb247cc45708b2138cab342e985d205cc09f8597065e14a465488f901ea059408a8cab195e2db4a438903120a191ca288cb316e22dac3628d7b0af611f4a9b84da91f332a41748173027e165c2948d512876054c47c8b69189e2a34a438901120624144f780d90c8e23fc2bd95631aaa13d43a482f12e9a32542548d4a96d350ec0a985970a52134444289ed151a27bcb5997291ad927be480890501b2547427a956293db1dc49e548f9995250ec0a982e90b2e35440b9813f065e2da46a488f91abe3efc9b448f996d227b44f78d612876165c3c488851ab21f5c16f973111f2066c9b882a699530ba40b9813f065e32a407a811519562db46bc94878a5216b49b4854d16d6046c178947d19e935e6655890528a22d44659c11b1d0132be2948d5505e243f25b6cb6d1af2046caf48e80995710ac2948d6116d2357c2bd93691202240c482864728a2137426d83e1074a1224a1b8d5c99530ba40b9813f0b2e0cbc2948d51196632bc65493692e5232aca998cac99530ba40b985971aa2521c654890101b20d6c40b8b50aa3b14a45b382f12dd9521e197813f05d205cc2cb8d51196614a46b0948726d25ca46af95331ab1521e19782e90b2e35446a4817316d205a40a98fbf92020364b9f94c89967331c5a88cb32cbe32a27d5c7c30afe5acc6c3c8e70fc135ee36285972b2e3d1c56bc5712a392ac61b08ac285d3169c197817f02121e3456b942d05d22ac4627c5970a521b149e5943b29821d043af81530ae6056c1d2828908b211f42d889011206241406c864711fe3fdc0b6954d05be0a7c0cd8c4f1aa715ec26c4ad9899e13341444ad7865e169c0bf878d15b22b6c27a8ad6951b354c27a8d86827f165c19785290b4e04fc35c8a8d1af615e43a087f30ae215d4a36817f021250ea6bdca8d027e0cbc56e817328da15cc5ab859702d23fdc07a8d5716e60bc4a224b57a8da15cc2b886b90b2e5aec3f982951cf52a3609f8597065e2d5c677817328da15c46bd86b90fe62e345468d9c9af71de435c85972d761fcc07a8b8d0e82521a677c32f15ed2d5e1978d6685d30cbc56c413f8dde165c1978529027e33bc0b982e916e22e2c7d5877905ca0d7c4b083891af62de4ab4886516ae23fc45286bd046a1e5c15d819b03ae2d326bdc5291b762e949b48d659202588c48242e98b2e0ba46aad3c70a525acc48186470afe13d45b38d511b7603d4ada8b6a85d314a4b59890101b2165c21585a116d2048c3bc82e92ad22e0c6dd8b7499df169c197817f0212165c2948cef15ea2b6c172835f0af2251c3a0827128de0a9455f86bd287606940d185732982116425383c699df0cbc6778d5509ea4f1c56b4d558a525acc48080d915b255a456f4cef8b4e0cbc0bf878d821250f216ac06b02a104fe19785a7026205fc16a81310b2e04fc3bc878d1aaa35941ad95f3288a03d46598cdd82d2332e35e95e68f1b04fc16a878c900f1d24ba6478d8a525acc482945112020364257811b1f7e597c441806b01ca02fc6778170827f0b542cb878d100e04c466595f3023614a43c495ad0b5a4da42a68db51af6558c1ad944710ca04fc66e55ad8262240448280d928a2558ca9295ac999735946f995c51b35201e3c682d50b2e0454442880702d204c4af9811b0a52054c2b98f390d7a558c43280d911fe51444808797028216c41f78ccaaac74dacb798d54900f14a46b28d9b1b9e55a443280d911fe51444808f3b1e6a0fbc2d8478d85aa)) (q (ReplayFast.packedGroup 6 0x1d049e58ac087c315ec4bb897b09ba354c1d2803b26ee03eca7c8b14877b0424b5d430582d60e6c0b9878d165a13d457242d5a6d22c62029c39b02e605ac029942d0a520b5418296b32e523972182d46f0e823b741d28905060a397427a975b1b810c16248958685ab5b3c5824053873650b41cd81730a52014cb598b2c80a705ac1cd817302165b3ca378edd073e014c582860d0b2e0b5418283bd083e125422984590d520bf43b084fd0bcd0c1676e83a502160c121decdaf09ea38f2182c90511ae14e42948485079613dc1f9863d00d60c1455642d582be241446b839b02e6042cb678edd073e014c58285970a520b5458a83bd031e06241dfc2fd053d0b5676e83a5021614e4094848507960fcc17e82d4873705ac19785290f12169c0bf83bf101e0e6c1f084e3175e2e9c9b489030c8e15e45bd8b592e7a21845a74579ad76512c07a87412c0d138e0b585a7065e05fc1df839b07c2014c294857909c64da4b948e4689c70cbc029816b0b4e05fc1df839b0f12203c1f0857909c60bc408d85971202241406c88ff28a223ac3568dc10aea513464a457985e2046c29485790b5a4da42a68e4728fa34d22bcc78909c6046c2948901120a0364a2888eb196636dc6d280f50b7d138e17885290af10f862cb86171206191c2718bb5174e15fc1f095b527322dea271c617120a514447f890101b2165c08d82f109c623ac65980f51aa21ad46db8dc10e92325230bc5290a8f5acc9b48e4c89c7046c480890301b223ac2a384e3095236922a3c90528a232cc270c0f528790e6e2a3839b022a27b45ac439b877e151c0b5859705e20e6c3eb811513da33a21cdc05302d6169c1978789077e203c2a384e10a520e6c2d6854d2a660bc408d8e1b28fa347a1cdc11b1202241406c945111d60e6c65944e18a525aec07a84e1196611f4a77454782d6165c2a38bb509ea36ec5bd4547877e05ac2cb852905e2151cb5985b11cba12243eb8e3d1592387a2a3c16b05e2046c1df85971202241406c945111d632cc07a88851aa237043eb8da4877f169c197817f02d6014c29483bf2d664da42a38e4d28da15cc5d382f10af236dc1ad96ef288915e6b9a96ba8a8f169c197817f0af214a41df96b30b4e0cbc0bf816b0b2e5d6c35a8855176a32cc07a8cdd19d90efe2d3832f02fe12bc0b585970a52240c482864728a20efc2a3946d0d7215c42b98457074a185c356d5231965185e30b8ba68a8f0efc48089030b4e0cbc0bf84af02d61ab4271c6b50a8e138cb2f8db68d5b0cbc2d3817f095e0efc482890328a205ac2cb8d5101ea32cc5da84e38a8e2e9a1dfc5a7065e05fc2bc890102d6165c3ae86ad120a169c197817f02d6014c2cb954f09c61214a288f11095e165c13e8dbb09ea2dec6d78a050236220ca1b841f2c6201ac1df8027019e0392356c7890b4e0cbc405890102d6165c356875d9b761ad606c8bb5023623ac6e246ad8b4e0cbc0bf816b095e4c3c1a58597022a36ec0b48ccb1985138e4829451172632ccb2f80f51aa23692270c15f0b2e05a4089810711f213243e6944b12161d7427184e108aa065c2b283a3004e32dc356878707b6146a25fc45b08ae107c25f4635a98205a230bc7f30e82354a0b5c16b02e633ba27bc8d711fe14e427b44fd831e4bc21f0c7c30afe240c9b28901098a1d2479f8e130fba0e94a1942db81064e0a0b5c05304fa0cbc29485a702fe05ac16d83e126d216c4b948a0d141e372c23e84891bc250dc20f83d12c6239ac1dd802687c30cbc1f08b8c87c71b1466343e192020f8406c832f12ba205a1f0c32f00a6169c0bf816b05b6165c1f083e309fa36721f1c491120a23fc29482e901ea35446ca8b750e9251821f0c90528a2240c3238901065e014c2d3817f02d60b6c377842b0a521e241f184fd1b2a363c5ba8d9b0af612a4ba685bf01ea1d2c1f0841f0912364a2dfc9030c8e15ec25485970b4e05a42ba880f2e9d13f648294511206191c48082db0dde165c21585290f12169c6a8880f01ea37d42bd84dd09b61d041d2944b286e2e2c6f4848907c10f8e481859705d203d46a88d951b1e12a42a342e98afe240c3238529290637d216dc529022a221416d96b30b625ca46e7847d0912282c504955d1f6e2b2c6e442db8b2e36ec08a85291202241406c88ff11ae0f8c174863709225ba427b82df0a0a141c27e82db171627b466342db9f3a04542cb881706aa0d9c16d8d170ee213b4aea82a689fb165c6dd82e9092215fc5c689531a310ba608a888505d10d9620f847682d7169c197817f00a605ac1b293691be90d9619780530b4e05fc0b5890101b20d9430b84fd095e16fa30bc16b1c020f7448294511206191c480842b0a5212bc30b80f5022237d40b0857b0a8e137426d83a508ae1ae45c58de9090a0f821b2c90101b20cbc02985a702fe05ac31a831906ca12a427e85bf9206191c2cb85290d6a15ec2a385bf0d7251b456b974c8b7f240406c85be8d6b240406c88cf170518d64818647065e014c2d3817f02d6165c29487890c6a36646e68def1aa212a42bd874b0a8e203c2b8974f1bfd18d648294511206191c2d3832f02fe014c29484af0c2e03d46fa857b0a8e137426d8741074a115c35c86b50d7a373c6cd8b8b1432585413d94a105be517a30bc4af0b2e35446ca85471b3656fca3645478af6) (q (ReplayFast.packedGroup 6 0x185c2ba85290cae15f42d6890528a2166435685108c2f14a432b857d0b5a240c46f890101b216643c485a70c2e1a9c354848b074e4eac3a087ef0fe6203c34986bb08761554a648b588d532e4c40b8da48d4f2e9c40b8db68c2f14a432b857d0b5a240c32387890b4e0d6c28897151b6e122c1d393ab10b21d04b9387ef0fe60bec40793950e3e1c6c30b46579c464da448080d90cae36a440b8b9a8caf0d6c6d445798b325d2408a953329021dc495e880f0a061414a9884ed054a0e7c0c7827f057e0af43f9876d0d4e1c4438d891489c70ba40db805309c605cc09f8adc89c73fdc294813f1ae615f42d689012a322dca174c16b077a169c197817f02d61f340af81b701ce166402985290f120ba477b84e32d7603d408895210cae15f42d68903120a191ca288cb30d521ad4294857d0b5a240c323815f0f9a242c7708599096a2e9c2bc960b0e824de4aa386bb0d4e1acc38d85e706860f4c27f840c8d53138c35446b5901e15e45d346a9974e55f45c9465789c6388c9b4890528a232cc5cd44e382be5572174c1b70b4e0cbc09f816b0b32014c29487891ae615f42d68903120a191ca2882e901ea04546598d7d0af2582c407874126f21aec5a844c7893a502a0dbc4c7065e05ac02981b702120af42714617aa364b5c3c7933489c750b46ef857d09c60bf40948a21143a04242cc86172706020c04493c489c714a427185ac8c2f37d42948742836f131c0b58053065e14a42d385a102fe377c2be85ad12022414a2881b70f7e15c42ba82bd2aba03d46fa957d098a374430b80dd011a3e0c6f5841b11ee05645ba97332941185e2d38ddf0a5215f42d689010aea55746fa89030c8e0af407a84db075e0e94abe8dd1098a1efc5108a1d0faa1e242d0861728d6203c2478657093a37ac20d88f702b2367232bc5a1261e44ec21688f702ae21c230bc4b50822195c32587ca836f169c197817f098e05ac2cc80530f121d1c0db875d010e16642d387890e8e1d7408885291bbe15f42d68df5120a23fc48186470c2e1ad4a35880f193e1d046a983a50096067c35446b58d6a0e94024951b0e821fbc3f982a7054a1c6c17d82bf125e31c23aec5291bbe37d43a1c7890eba37420dbc32f0a52169c0298ddf0afa16b43c4816b0e8e37d45108a1d1206191c0bf85990eba37440db8081278a03d43a1960a836f0cbc26387890a5205ac2cc85a700a6377c2be85ad0e8e37d4a90875d1ba2288450e890511fe185c0bf86b528d6203c2478c9f0e823d1c07a8775278a038409681b70d5331c431c86a88eeb1e244078411218e18bc278813517191ad625a86b508211d762be85a727561d0e3a087430fdd1d1e2cc97490ee21d0e40787f30d76331a2dfc6570b7d1ad631796150d521d04a4f87ee8d5313c4b998b8c8c2f377c5c691ad09c7240406c8d9d2ad2359a263c16b077a05ac19780530b4e05fc174811501ea2e3429487890b4e375416f82f31bbe46b44818df50c8e55f463885791ba23a1440742e9ad7605ae197816b05d2381c07a8109022a185c482945119662ed2174c16b05d203d429496b3120a5144659857f1206191ca418109022a2e9a174c16b0a525acc19780f5022a0ba20b5c16b0eba131c271817300a62ed471886b512025cba34dc36102e105ae27184c70eba05cc09f85291a8e36341b0827b02d61fb464d8ced0d2f0bec27ac19b053d138e27184c70eba05cc19784f489ef0bec10644f58a525acc480890d118e13d43c485a7101613dc5bd82f114b60dcc68392d50fda0becba144e3898e14a4b59890d118e1d740b98053065e1e242d3880b0d5209ec2718b6514b21fb45a782fb053e066c5ac44e380a605cc35493c70a525acc48688c709c658cc34b87410e9235dc69a8c8906c21fb234bc5292d662414a288cb30236220c01682f104f6240448688c711fe240c9b280d90afe1e5427887770eea1d0c6a8948506aa0e2464194c902e207bc3ee815702aa013c34986970d3608d40cd89c1137e53ea3a1c5292d6624344638ca719be0d84b8087ed1eba33a461b8ccd05f65d1a354d3c70a525acc48688c71202138c482945101b22dcc67d89f113e658cc08d8cb306c235f444187ed299205c47ae815701861a8a271cd731a4e09ec1b087ed18fe1aa417d829e898f0cbc703832f00a61d740b9852909c6240c46f890101b22414263874312ba3672263cb8d1bbe0364263963304f6046c6a8855f290a0d540b88d191bea02fc0638f5d1bd63e0c6e844c7a8a223fc6ef84c71acd1d0e5c688171b39131e3bc8123171a287c50d82eb26da3ceca7a87410e8e1d0c6fa93c1098e37423aec053065e169c0bf8af70eba2b4c1b08529161a15f42d6890d118e1fb455589030c8e0c3c09f8adb255e2c0c9cf8b192bb61d04b238abe8ebb2bdc27a8ad506c21d7429496b3121a231c17e879115c91fb617797188f2309ec14f879107120bbc3b0479184be1d86556819b15811d769e38adc8d5333540cd8c7e8b7f192c2f344f7a78e355a271d6b30b5a15f46ee43e1884602c21cdc38125150c1608d82f11fad05ae4628961285e046cb598bb480a70c141cd81730b2e0cbc3c485a70212014c4078ac10d8a3ba4a1d405387360c140b583bd0212014c0b981310b2e14a435c8b1b15ca4da40ac835b1202240c06c864711d605bc090811f07c2) (ReplayFast.packedGroup 6 0x4de4362957905fe1e0c13d8ef70d7e517c1a1865106011a6e28495548caf14ac171835f284d05862cb85a7016a0de40bf8d5101ea36ec1d687d50afe203432b816114b22ebc5b28ba704c6147c9b48903121a241c32388c7126e136cb039701070e0e943a082df0fb250dc3da8b9f0c5e1b64383457985fe15e20b0c5a706f21f54406857f0b2e354408880f51b76046c295854f21fa240448182df05c60364323816109b6581c1d28741286e1a6c353ccfb1b1235d41b0855082c3391c69a83610aa205c471980bf02c11a6e13d857882c3107c7c181608caf165c2d380b506f205fc6a880f51b760eb40298bb30afe046c295854f1206191c72d8e4b1a8a136c1b08551074a50dc71d4617818e1a6a1d6c3ad0169151ea1796b28a2314ac17195f0875b169c1bc817f02be165c0738d51075a1f3435c946d16ae4de42b5827b053a0d24b7f8342875b169c1bc817f0b2e36ec2578547075a185c5d2857b0a21185e2d3837902fe151c1d686168a23147c2889368875b165c6a88111020a03d46dd8f11095e0de40af811b0a560eb4353827b0cae0bfc3c193e71a7e15c4211890b068a009c65b835505b2509c02d82ed0d51195e29585971b76014c2a68e490a9e14469bf8510875b14ac08d85971aa203d46dd84af06f2014c2bf96b321fa2404481890505be0bb417180d90c8e514409d806b0a221ab435a83ad0cae0d8462046b58b2e36ec6be45118b2e354407a80e702be1442356c5971b76392a2a3c5970b4e0de40bf8d5101ea36ec07384af02be151c3568ba50a3e15ec9b489030c8e1442356c5a706f205fc2a386178b2e36ec30b851f174d185e2bf85970b4e05fc6a880f51b76039c257815f2d66240c3238511174d151e1bc85a71016165c6a880f51b76046c29586170d4e151c09e813b05da01ac3544547a8a224142a341b790aa514406c8905036d1aa62cb8dbb0d5224042a346a985fe03641d68c9a8d4f14ac2cb8d5101ea33e4a1382e31b19185e295811b06f2169c40585971aa203d4257857f2d6643f44808903120a0b7c17682e301b2191ca28813b00d6185c1d6865706c2312232bc1710cab02fc07246178b2e36ec6a88379095e0dd430b85711e721d2c35e8cac8c2f165c6a880e702be3bdc1a2829505225bfc1a184ff0a1615ac3dc871b1e711196ab684648aa3122406386d908ce05c22a6c57f0af639221f1d42f208606de2a7854d299102d605a859700a606dc0bc8e050ece0f8c9bc430189fe1ee20dbc0b50b2e014c2d3817f2b922caa05ac1b701690b5629b943e836f05e42cb80531aa203d416a8301171a09ec2cb8d5101ea36ec0bc80530b4e14ac0db89030c8e15444068df51c0a581c3a085798f060a843da87b70c0a141c29f82d92832518a2a8c1790b2e36ec29581b71206191c6a880f501ce057c2578e071bea15fc288c4db0e960e942b5857108ae3bdc35e834289c7197c20843ad9e2212bc330964101ca5d548ab430185be0bfc5c48e030a5643f216ac5971aa203d46dd8179171a046c29581b71202240c06c86471c0e34646fa8d670afe0da426d8171074a031ca1b8dea836f4da4b598df2816b02d40298b2b12fa169c0bf836b280a3cb417c827b291a057c1a2856d0f06146c09683412e0e09f4a1e8111004e086cae340b594f6014c59584e9036e0c6408d852b05aa240448280d90a22514458a8b2d15ba2c6c4bb897b15aa2ca42bf836911b205c40ab8155017e030c9be8b05092201bc05a8aad00e24e4a037c06f01f204ea05ac1c90856208c4098875117620ec05a95c7069a064c0cd90e285ab5acc16a41b7836e169c0bf836b02be014c17c8f2d04f60d1416987d10f9e2cac17c88030f06517418087bb0ed23da20dbc5a702fe057c2cb80531656200c18684e9036e24049b48b1905d229da0dbc511162a107c24a81b709c625e41d6451181b22b74091855115a906de3e886df036d138e00e80230742034c23a43ad88a65d5ca0a86550f690cbe08d817085d314acb5941b78b4a107c24a96cb2a110486088816881834b7c1f692ea80a70ba40db816b0b32014c27180c102e6042409482fd09fa04849c18083011225f49e2412185fa50b42948b0f0afa16b4480890501b2235c58d8ae511d613e458293ab0e820a9c24583a707e218f43b040c189c60ba40db816b00a60cbc29487890b4e16840bf85790cae15f42d68901120a0364a2885112e061a9c26280c10f7e1aa40ac881702de23dc05f86ac818306dc17485a70f120cbc029816b09c605fc2bc85290cae15f42d6890101b21444b8186a7120a5144481864711be039c2cc86a902b2205c0b780bf0d5a030426d861701ea123c2408169175e2e7c2b9945a818314a432b857d0b5a240406c890528a25c0c35385990d5216842628159102e05bc05f86ad11ee1f143e38993131e23ac08f812109f2240c323827d0f120e941d783ad01822e7c1e8849d1f065aa473585730d1605a407a81112c0e009cb4d87411ef63cbc3f940c1931a2644294857d0b5a240447180c12ad653ec30a86d51f2e2ebc1779615169d1ab620c841b1f062e7a354c59916f653240a986ac8c2f546c811843a8a2314a402981b705d2169c3c4832f02d6138c2bc86570afa16b448080d90c2e144435386a92afa03d415e4511865e014c0b581b705d2138c2d387890af2)))) (q (q (ReplayFast.packedGroup 6 0x255c19883330fc2501c9b485af0e6619e42f984810ea2170c34f536d94a6264a767c4b51d9d294e4d7942501b2240427492af14c64da452952f194c6294cae789f4a55f05ec4be524b873e2974b3a8a48a3ff0d644ce51c982b2573a616cc2d13c146f617695fa86e3057c1b84e97a6ca5b1212cc2591d2d37562948dd489d714e427545678ada159c28d519d8a4e531a774c5631dd134666f586d91a31455e1ad8dc0a1fb1adca7f50e3917a223240ac5ed07da2052837c6792cf5408e14c87b28ecb1d941cf96748ecb14dc3b24ff9a952517a48bc1830c36245a7fbd21b04a24c727f8c1df24192d5617182e516a9297e52f81409227105420883bb12253f8e0e6926a9bdf1d7c6f746578f060c1c32b4fbf8f06198418387ba9f6f05f466344eb821e13aa7cbc4f311d5195e29e88010cad3dee29b93be957b003455e4f5d8a2a1dfcaa14ab5956e122c55a4f558f06146a7a3c1fb1dd93cfe3c0877f0e5a56e43954f39a0e641840e59054922b00c448a4f2da422078c8fd4aab86d22aaa27ec10909f93c7e25484589e3301c4a5e4f13a3fa458c12692309dc7078c8de4ee1858209423b2d6750eca1644b3194949dbb01ac7e74e9fa8a62afa03cc135005a01e240ac03b102906ce028861903ba06ca0a4c05902920242744c0432b3d3a1628a87b29d0300ac21889149cff10c457c48cd919a19120b5c7d502d539ae7358e2b00a6303a735c17b161d1e3608e878c9c9b430c1f693369c933e1c1e14e3b8a7e1e0c18395ae929f0d2c4a783869c673dbc7b582ad1e3d37fe7b987d91f1537be3e495469bcb16543628ee29bab1d24a8a433d867a55026e7c2f12a9a3a0216ac76b05a937369b78f129b97150c18981509b9358243354dc58ece134c64f8b192b9a1ed2345c115277d10a6345842894bf514452f4dbb89e65aca6d7c15928ad36ae2ca86c52aad366629f84149b2b063c0c582d2922b17bc48a4ac98c3619ec1278ac89b27503c9e493a70b8224ca6c7d19d23260fb48224d8da19a4d6c1f693429aff492c1f6906e9afb014c0064d7b8bfe1b1a6bcc34b185935b6a5f85ac9acb4ec43438e8b044d35863b38d5f862256821f8c43b0de20fc2568c26315a135661f693bc9aab47248ff4d53824e0172650d38508d610a2557caaf1941352e0af833b06852abe0bd8aae9a7f187cb0483f9078e14dc3374d098cd619a43c18e8899fb4c7c3c793148d671accaf74cef8b2a1b149bc42f78bce19a420b875b0506560a13bc2f727aa09da48ec8ab1239337601796e518664d82657c21b004d32b624785ae8a8f151c4af4cab82b25d62654c6bb0fee3c4a64ec34b06b20e1264dc3110336196c1034c958ff2162c9f14c4f8f064f3a620c0670385233e2bf852b2b1e233a616c26306b20e1a5c3d5690f860d2c06c895696fb1fdc9f14b738a7a1fe4a154b718a4e1244386893b285e5ca25b6c7ef0f6a1edc30f87ca96d704c40bf4b198ed217fc3da4afd8c46508a551c5f9163129de53b8aa300e22bf25b4c603078d2d5e1ff83c09633135c40a93d70ea92c5e094854129312c3635e84569607101c52d4af18c36072cb404aed8456117256fc6f51fdd2b6e3798fee829f053c205809895af17e40cc84d715a758f443942778e6609da506c031141a01da565c881111a2b260d88005042d233e17188ce957f0b8cafe4aab818e2a36091817094b7180c3364a51818e0d840b7966f1fc5287e07480fa9437073c0f0920c943342ac1f69306942b109423d4a138df21bfc9af4a0faa5e09a2506ce9f0301282e50592a50dee4a7a505c6fb0df24d3224ac597083e1254b5f4a09809e27de015807687eb13cc27c83f493e74b2415692b493e34a7c97381df23e116de29e858d0b6d270e00b81c29383150c3db49bf83c65a2a4c8c055048206c24c7c05b03ea025a4c6d1c723ae075c8dd495d8b323b8a4a3c35d282524561f683b091b30cdc37548cf86ae51fa45dc687194922960ac835b02dd2216094878311090ae62cb82b8910b0c247ce446982e205bc279975288cf219c23388e509de11a2441c57f0b5d006e00d802101a521c6a76881690d7120c7f844718ae611c242ac51f1aa5201e3c295728f8f14a458b47c5889256220d4c52103511e5638a8f548d231a44b02479185960cdc6168c9d04511e3617594c287ef14bc1fb47778a5a53523bac1891cfd1db62cc95508ec30474a82475d8b0a3c623a5c5370ff61d94a2e47478a06552a3a1c6270d911c1e05496dc8217042ca2c46df89d2391236ac6bd08b51afe390871b08ad02d63c680b48d6b1af425384588d5b0d7c1b08cfa8d5335fc6b346a79202592c47189c28d3751542d84287850e196a32bc6610f75154631d8f20875b196c1064301a8a604ea0b0c2e1071102d62d380b506f205fc2cb8dbb1aa2039c1d6815f00a605841808baf176a2ecc5b28ba704c61f343b393790d8a147c2bd93691dee1a4c1a18903120e15ac32389370e9611f424b87090db22e7a180c5971aa203d46dd837901ce057c2d3811b0a56195c180857b26d2240c482864728a2136cb0394a1074a1d0416f94370dd21a9c13d82a103121aa42a887cd1dc2512c9bc86c52af23bdc40786bf28be0d0c328869a8aa339746a385511c791aa61aa83612b7a351a180c0e702be165c7268a531c9629446be87cd0ece) (q (ReplayFast.packedGroup 6 0x25d629594a092e3045476b496982b215fc1a5972a900f1f3c40349678b2e164c1e449658bee4d820dac23b014e06d24b1c96312ca47340eb91e892cb07440e5929692c7488c90181e32381076e0ed896326ea07b40f5906492c7076c83091fb03de48420edc1db12c607540eb909692c7076c83981dd24d5076e0e981db03b241f20f3c1e712c626340e981db239d079e4b28f2d03be079c9024965a37646e40f691c292c7072c0e88fe28f8f1204589478b8bee5a423a6c2430482469236ac6d5245209248aa46d5848609048d04695a1da442c12d90d28ccf481c953825b22d518c660b8c210e92307a2f1cc0117f61d245ff4215847a19ec191821482df031c1b0816e872f4d349a886f126a5005600a92af14c500564d78053002909663bc811d11e900569578a63002a28fc12c8a6b148612042be89af0b5e2404471969d13cd09664d78a43072e00544be817904b2288400a839712fa3b3c5128a43147e28d44fa857d0a4e048c2f185aa84b30964295811b144228fc9b985e39202036430b89e68ba707b40f3905284b3288412c89928b87149ca2488e324b913ae29f841289630d74a0d401592fa05e4258801513f212c400a817313023c4477889fb1b3e59c448084eb0236267a275c0d9002a290c4cf861713ad139e31d94ae896302d44d7439793560e5c4ba801513fe05ec05a8a56872f25d40b98a3d148625d40bd8a57131214ac0bc9373142e26ac480811b01b2185c4f2413389ae46ba00ac133002a170c0bc8974826704cc0298397002a05e44b8439782fa0052099c01502f2259a00ac4b1002a0e5c09989a10b86139c4d38f0712cd139e1cf83a1001a139c29d8f0712de12940bb840f1dba2592273c9711de228e2258c4b102e625f2258c4e712ca0e5c29489a11486005427585b1120203641789425096113ae2448972896300544d483970a5226845218489096216c2273c3970a52268400a813300a625fc1788ef113522694b2284b1921a231c4ce8359282500564d08397002a290c099897d073e3c44768961500a625fc4d2852926e647fc48688c71202036417894250712266412f899c802b0e5c09984b1002a139c788854c89cf12c4099801512e112c609981771da225c200ac17b073e00541d0801d0a76272c2588a10872f170c4d0839714ae290c09984eb1312139c526936912020364a1289aa89d7139c52684eb14ca3b444ba44eb89d6295a276c35723910e5e2e1817b12e904ce1cb84ed026515364d3800d147113b608a8591073e1dc42764133a55e1b542e98a41096e26842a687c70b86199c521859f073e178c5158a55149628ec1e584c52ba215ecabe83a72756240448293350f161e3c46b863d11ea4b5c1f989bb02660c3c4c345e3a55e1b542e98a41096e26842a685c30cce290c2f186d913ba0e7c31b933513be0e9c4f045e38b86290425b86670bc618dca7b93488bc729045148a271446574448088e314862774b4e89a28ba7268436a92af072e15342e980531e121b144cd45d3872e4abc78486c5139115362e18a4314ae299452684eb8912574448080d909d50fc624495d1120a235c48188df0af6149c1e5841b074e0fc4b9144eb9356229406389e4872f4abc2e186d50cce26845218397102213ac4b485d314ae258c516854d14da2934244963f0f860d2c4819365280e1f843a687450d2a27344c2863b0c621bc44de85cb033621b40ca94f723e9174e2f185d3255e170c4d086d5102213ac3b9866713063b6c52e8f051491260e2f185d3255e290c2e189a10daa204427589690ee6199c1cf8489130628bc52786372ba24cfc9ae890509ae46dc084898b05e257da4c1ca430b86268436a92af102213ac4b484890f8e0d2c2bf85ab120624349b288c7280e1d2461649699456299452a8a6714961214ae887491d2e240a275c5c314860e7c4b48a2b14ca295453384850afe58fc481890d26ca231ca03874109d6261c1788c9d13c525a62e18a4312d2295c5168a6d091258fc3e1834b0afe240c9b2875d0fc228f4349858f1df525a62c989690b86199c77e8983131626161a5931492d313442e18667073e0bc42c989850f860d2c08a84ed0e8229444b492ea94a342e476d498585e229743eb8a2e92d325a41cf933f0bc6174ca87828f053246dc95f91f3007603a4569819892d30e7c99f85f90bfa4d7414c91f28dab1b540bd858d073e0e8c4b484ab08a925a62e1897512de169c00689668dab170c36a8a2d1452014c4d146d5930a1b54521857d083612144d085c312d226ac0ac8a5113c925a66be89ae8dab290c4c289a11cc625bc52189a1130a398c36a89689cc712142938f1113be53641ac80d9134a05647314a93822a2a4a4c2d36d130a28e2586c4af16194db62e18a57001a269a508c091081d26864b689a102f628424d0c5c31341139e29a84e69343285c02989a08dab165c1cf83a30da9272e1cf83a10a7612c44e552f18a3e4eaa2e1c97d02f2170c5104ef1873e0e8c2cb8ef0a4bb24049b9524b8b0a16049254a71a4f60c8c92e4a5383d6076490645c38b86294c538817b12c929c60bb85c2930b3c444b845c38b86294c4c2817312e1170e4d78a4326da170c0ac835b0b4e0e7c538967504b24bc22e1c789135e170c091825913e9170e2bf834b0f860d6c0ac88eb10c6036445793651202) (ReplayFast.packedGroup 6 0xf1a524c58f29a1290e0fb96a094833d0cb06851f0a4a2ea2195d0a120d60cac843416d9b7605b251ed2fd256e0cac9224a3b831218449e694990bcd28e669f866a945f01c4a694a2d82b2368a473c8e70fb9004e009809493f355d490d424d849a095490c4809901227e48034a2b86324e6a514c60316ad289e124826a944b507c1354a2385e22d545a849278dea19d421c869e8997063426684cb124d285e3ec901093db15ac264855d2ae24f341ff8458924f1a1ca51459b83ae166a2e2c0550306503c40985c5132124860f98ee091a7075c7d4859a917b005c37548a99b2620ea42fc4c90a1213fcb9c939500861052418c5eb0d3d202621889ec8fb718542f681ed0f1e217a3b0c5fb03311cbe0fa96548d731704b3d45cb8cf60aac37c8615111a22f436d43258fb239f2185c7db055708f4764419f847a19ec9d78216826f234c42280bc807300e477f856f0aba5af4155819f1e8a3d34192813703a63bb478d41378ade15740b480391dfe06240cf82ab1e9a0c2c1188325051e3d8415580391dfe067c0208137031204240bc893912423b4c78d825b152d0c967a682ab00723bfc09b8f450a1613fc7ad81ed04b20a741928f6486173d1401c8eff08ba30dc0f68f5a8557067c09b80391dfe15bc2ae819b061607d410081691eb63c6c7a680391dfe142c28684ff053a0a447b287b91e920b643c782ad1961067e09b837900723bfc0cf819b2b8d067e7508e7100563d1409b837900723bfc28584ff033e08c435c8f4d03d6096414e82911eca3d241558f5b064b1ee43c7817915510aae7a281eb00723bfc0d2818905561e241478f61064a3c6c31180391dfe06241478f611e8a07ac15587890e66133426584c90bce43f433986b10cd655c41ee8f57073217e42e58831115201dc17a804d0552249a2e5c18710a6001c2e58077106e225413386d704dd0c967a28325281e0c3a192c0511e8a07ac01c8eff106222a403982f5026a0ab43b08ef485573d1401c8eff03123cbc1558f611e360c3c121872e85f30c3c12181d50e5d0aae26684cb0c4643f4334419f9e8a00e477f8c3703de07540f58f5b1e363d34302862305f2569c0d341379e8a3d3c01c8eff026e003c0d18041033e30dc6638e7103de07541c0837d1eb63c6c7a68f530582249a09bcf451e9e00e477f81890ade15b4264880904b20a4414b8f4906923d341c082ab198e0d540cd8a17124239c40f58b4518aa2a6c6348137064a05ec6358bbb0af6547ca6449218ade15ac26584cf1241285e7a68f491e8a142c2868f1b05b228460e982ad189924e606e938a9243016c013809101ba02c2404c10904b11d861488f488d7300e477f829704b11a7638f86c68b3718644c8452d80865ce21f2c5f103a218643204039832208b401c436f8bfe1c74335430f84865c22147c61d142d09662b7855d02d107e6a39936880733d145088f4d03f23d6c0f18c3706223d3c5088f4d03f23d6c0f18c3706163d9c2b6855d00723d8412c8f65051e1fcc6808711101d0a3e7b38ced10121f643888f5e84b33d3c7b384c914223d340fc8f5b03c630dc1858cc7007217c40ca887711fa20a4439885110da214c72f856f0ada133428484ff0e820964676877310160d2c306829b051e16d47ab964d1dea3d241a4803d19720dbc66042599ec23d3461b830b1ece1f543f38d011ebe203c37f869d0d4a1c642e08f590c82122c672403983f23d6c0f185f11e9e28447a68c370616331c0ca887711fa20a4439885110da214c7b38e5f0df2185475a863f05f60c3c12c874105360a3c77a8f49007224e41b7c0e919da0d2c50f80ff12421d841b742599e9e3d342b7856d099215747b2825919da0d2c3a48cbb0b360d2212cc52d1ece397c2b684c3099215743f98d010d722d4c66d8d8919c204749b494d312020f9412c46b987ba132435c871f272a3d641f38f5692731f543f389391ebd07e67b38a111e9a1eb40fc8f1b039630dc101830b1ce200bc5118f610327090cb84887b10de064a511c7151a02203a0fccf4f14223d340fc8c3703c239c412582c11ea60df417c8cc6942f133426585ff2b6d28467a28f4f0702064411695c685573d4c1bd82df0a1614347a482d706360aac6a4450189fe14024ffd6d513f721fc42580cc93f310e47fd49f58b9a173c37249ed886a3ffa069cffb07da4012011c4c92965007600e802301a527962909476910751cc44149e38a82023c9c649dd93ba44cc99c8435268127861f48e7e93bf15ac23949dd93ba4d44218913e93bb10bc21c913a93af39ac71749c9a22a272488b49cd883e272e2cb8458939310bc88949bd8c3633724ddc3dd2b3d26ae19c8ec2934f19ec12789a693531e0c1ba49a7ade24fbc10b433986760ce24d2c80f101a1e843f949a38f0a2aca4d0cacd04c62c724b6c49f0b1a549a4b5c96d12e6098c4b5499f87da0eca01dc03b1545267601c8ad6933700ac78b49998152596a3b2c7f70ec9263ea9992bc931b15f497840218046008240cc22b1031262e2be924a829f080c0a749898082263a4c3c1f919452616777801488e315ac23840af815e395a221c3ad0885260e6ca93f891f31a34b4a477789221dda2c8c59111f120ae241882a8eeb0bec3ba406f8a4a01ba477c52b284d23862c088e0804300844774981822a27b24bfc5272e51))) (q (ReplayFast.packedGroup 6 0x462c4c28acd048208ec124921b248a3b7498e4acda4fe26841c6859f2bf234e45298307261e038caec96f5033631742e8844294f3095c0bc831494a734dc69c8703091a3bd498a49a19c4a375a4a1c46f272123a683282631c9d1db660e8bd504c62ff21c6c8e918d637dc1308d10862b0dd418142578726095c93f89a115dd0c0e97e8fef1bf9095e2cf817524fe2a3c58f8257062a0e541b5830323162b344fc92451332250c115931b12ba2c82181d27f159a09044fc8249243649143a1931c84af49fc53c853f04ae462c7f6893921560e341ca8c9106060754737921a871b0d541b5838d1cde294c5524257a4fe1db497e83950606095a3b6cfe71fd60d541b5838d2c36486c12081d31885095e69e825d04ae3fda2cfcfe71fd61db42cf5155a81e4fda88bcf63243522f645e94fca22b090c90d50ed94324c527d7d3071f5e449a862c48d161136161ab8d8495d738e436c8d3c958f2a1456380c715d5421e18b92ca9ff31e0c17f92cb27ce07ac0e981df1ff141aeb908c8ca0cb375c0068df89ff73fec72a4a79813242ac53c8aff00e22a92808c3a717a5401e00689d6a00b2dfc0068b889fff00345874ffb9afa38aa4fcc237047608f44fc4e8b8d0e1a447458228963f2c7c57dcd7d1611167e366859f26352b9e3ae95e1284912ee57d84bb261d0e4e1c9817b15cd338698d9395260d2b9e6708ffb069f0d3c57b4a75813242ac5738a749c03309c8ab8e009ff70dcc97e4ff9a15647744c4921a99c305f41c9ca8707252076348881c96432c8458486991639167e2cf8cec86171b2c30592452cf2028c185931c97532e5459c800d1751167e670869919a10e4e1b9859e872307548e2438d87220e341c94391a5960e44961459f8b3e4bf2573ca9b00e22b9a1c9c39325f93c9620b8f249fe3200c1ca4a819502098c5484fefad5e308a712ce2504c634824fcd31d13f2462a7f1c293074539d613d8e749f971af49ed4faf88724c6a746cf1716510b963bc82e51d1911fe23f88669e4b57d41a3496986b625a2579cad115e532862b58ca09e230e847924a6d8bd629b25a0c3791681267e2f7899e8dbb1bdc36e49c5abf2271252ec02f14b929ae21c8a6a96af1f3c5ab4a4f8efe293a4ccc0dd133126fe2f889be8043005c01044718aca11c269fc5cd1a7d0eb678883ac9ebb1e047ae4dc586223712650c55f19411b7612a86dc9f5306e4169447f91ca11fa7b3c11d028111fe20d847e9ecb037412547ff8ffe1b8a51cd0c52c06110a1fcc3f91471358629385ac88ff11fca954be797ce0d745ee47f78fee35827b0c78305fe1ee27afc4c92dee50021c5c2ed04be0e2a7adc4b519993bc634c8ef091bb1ac4b3445898b12237262ec2fb18b90d8e2b1857506c53cb679682a09eb3087410d85e7004e1e1cb7c4f578a8252727a9c10d03460a7a7a7c48b294d3d363c0877f21f91ace3fb8767195209ec3598ff89e931914b14807a8f67141c28c87b29ccf197c29f8e669e8b0c1cad04f439e360b6279fc1a3054d0ee6592845708b20ee4aa44e75833639d4796d367053d3c6e28d8c41900a310278bc26315a93c460c581890409040e0b1812904f6040c16c80272caa086c315856706913c260968cb702c65b82103c1b9040d2c9636196c282c30d7412f816095a32b4459248d5879611fc46a4f07a5fa0dfc9654ec9890e3b22782d163288248c277fd3872d653bf60c58189040d3bee1318265176d3bd63328d1c9587098c561470b8c761c2a231c6d908c53bc6247870891bb12acb5f4443845a087422144e789ce01c4417c82f11b93bbe1e986ec9dc358847234edd83721b2276dc5710ae60d1276bc55f0ae21fba769c6f724ed2706184878313813b462b0857108a907360e681e69d93031ca83460f8c0a183c3dc4eb59e7e1ed2750c15906ce532ca964e97a52a0fb48414e85815e0ce2273c52f00e2139a73fce3d0db2351a738c48b2ce139ae21a89c89cc73ebc9334d6d8a5635b272fc5630691395e02886192c5538be28185050c59336e921824922b90e8e3e6834884970e8c66d41e58abe158c05841cd9c5e079412581cd24de072c90941cd839a3fc2717d1d923aa07ac0e9905d049647126ddc1e523b247540f5905c83cb079484f81df210507960f295a49b47212c44a43a187420e8c2398014913f0a0444f4d9f8d1a1bb26c9c5031d09089611281a693cb16044f24cdd8e5218743964cdb874232e400a4a738236534a2cfca73184501f62cf807c998309048fb4cbb83c24a9265cc4a308e932c624683a7087d16ae29485aa99471734a9e4c6d8c0a19a2628c15f068d31364029654985b2a9c2478a9e85b7049c16d4b6f8ef23f2a5abc2830e7d2d565aa81e503d6473a5aad26b03c2475a5a9c57f0eba123cac24b5189ae1f725a5d2c724d60df49684b4194ce2d045a54a2394462d546584b4b85da0b845b7495b82b20d6c4ad8384962716649bc4ad78ede1f2c64f4ad3a8a2230c4a38ad49567150c18994c4955314bc46b94512ab20fca551c05708de037c06a4a6d8de23fba535c5f5006e0ec206ac0a901a9299e5338b4516822d2a533ca67189a0bac6364a6785c62d046284a659a3e0d84603485d80e62174b784a5d8be207a49b04a55991627da528c1dd049e207a527c7570e7d29362ca8458903f00ac40f4a4b8a6e) (q (ReplayFast.packedGroup 6 0x32c93f801b0b4e3f9c7f591dd0bfa066443a887710de210c47e8891185e195c8c5930f01be1c7438984b9262a4c7423681e31d5202f4135968f074e091c9228b1b27364bf42c98338833347742fe8037033110961da9127019649fc00d85a7084a1b2c92286a9261e038c26046a9814600dc32b858710764c549e481b505564c72212d127006e49fc00d85a723ba109443a8843185e462c32b9677261d195e1c980bc884b06044df81c903964c5490d85ff28c50ed689380cb076a4c3c212865701c61bbc98d85f524fe00dc00d85a709721aa48c58c2f108a20a4493931d0e2e1b8498a872f222d1aa602080572c86080404a4657876a4c3c89380cb046a038c98d8439156d10961da930f224e4c6c21c85f524fe00dc065801b0b4e130406f80bd231620fc42293b51052249c98e8425036a4c5437f8f632436127e0fa8ec4836b18740da4425833247721dad127263610e42fa927f006e032c00d8fe71fd61c042db80bd263a20fc41d93b52776211c535848507ce4c5430e83b5084a127c020820102e6262404b921b009a015c8c5809f0a230904066449fa4fe47740c081c90396595490d442588fa271455a896f160e08d402082010c0a026433680950a863d746a943b599a608d40dac2011211032e93f9127215600ac24f8425261e032c98393d123ba0784070918b2e1a195a065c425261e42ac93f912701964c6c0da86ef0e3a1c4c98a86a9263906d6893927f21561094065931b261e127c015801b0b4e12dc22f81b50d96491405180b310764f2442382ab263a11bc8c5804f047603320dad127215600ac93f91dd03c217f49b08875108630bc070918a81970e64987802b0036169c2fa8439017a20fc41d8845277620d49e48847105224541da8927262a574498e89010e2e036425b845f08de462c027809f036a032c06692450482091490d92fd130e1e4496592b703d6061c4cd881301da5322212c49f224e42ac015927f003605e40b984250a224c1c9e891dd03c2195c43a8843106e02f4059848b000a27da32bd69f23b91446377927f07d210c46e38c05171e014c2888e0d1ad2195c98a81ef119a3a0232bc6611ff231ca212c17924fe449c7f38feb084a195c98393d1272a18242c993f3057a05a40af8e8b045a51a4366465787d210c46e38d1b04c6382a212d27f224e4c6c380843519a61094705449fa4fe449c855801b0b4e3f9c7f5849f0cae4c3c260871d0e261bbc98a931d03de5a3c92286a9260e4e54304859327e60af40b4815f1d151aa60f7968f248a1a1c1f685ef1d52246448f886f106e26fc50491dd231608ac6524657a24e3f9c7f589e1260e4f449ca86090b264fcc55a8d51057a3a2c11644998932123c580449fa24e42ac015927f0036169c7f38feb2636127c32b930f09721aa498393d123ba08d40f0878b10ea210c61780b3231602740519643248a4e9451446a9803642ac24f802b074a10e42fa8af9017a2864422931510521c5c493931c8caf449c98d8435156a2be4212c23507d210922c3c3e70b0d16de05e93c315b5161e21885ef277912ee2f584391ab1127e2d384c1261e10d424ccb0b09222be21c9c43508624c6c7449306862b0c5441d4287886a10e4987825788024c1a126d31d1546462a080c1350201006e12b817b04ae05dc00d858d050e4e3c04c90ab049a49fc24c8c36849b095c0bb801b0b1a0e4c143938f013242ac0af927f0932093411696b527a2161c9838a77153e0e9c54e424d8b1a4e3c0bb8099215612640be8a97153629f4126836125f912667f38feb03c207540f581ef23ba486c96593151cd2188c30282c7059219b429e8f1a850f05dc543828702fa29d2143c58d02fa26a200dc25707260a1c00d4425a7a24c1a143c2871f6e0a1c93f858d1fce3fac2128d4b09311096143927f248a2abc4fc8a7f156e195c55e4287884a49fc2c6938f0dde07240be89a1093e5bd46679395260e0a1c11591dd0bfa00f48604425a4fe109424ccf0705f61ab2212c24d050f066c116424d8b1a4e3c7f38feb1d0a127c8938ccf261e16dc47489d68037095c0be927f04ae163400d849901ae462c5638a81049a38ec8038ad0849b163424c80d723161ab4563401ba4fe25ac1c9825702ee16340af8fe71fd612ec3548a8700365c1c5428a530a7a1e0c18387b70f76180432884170aee0d142128286803712ec4b581770b1a057c7f38feb14f214f42db8783060e1edc3dd86010ca209348c5801b08da390a126c60102be3f9c7f58acd0aee0ce43e88417248a1b940c5824d13b12b360af8feb0ae210942138ca12e6e1d8c98e8d7b04924c6c37a8d12950f3a3493f4a79950a294e57990050ffa2ba251cd3f302d11aa635686a8935312644d0c0d7158e462a354c37525fa1aa460146ad86f20dd497e83038d5a2f9a12bc39304ae2a1c1814315a792243a181cb2306060c543b689a9134238ec7df83071e8a198477e85070a6e56549838a530cc20c1c13d875b05b206e451c4a53999233441d38cd894735bd40cd90fd1eca08324d0d27f02e63fe464848e9886a10c4670476d9ff6308a2cfcd21001a34e20a1c22b0285095e12b83930b3e57e493f912702f20e343b689a1001a29e456680e1261e10c421a8a53260e4c6c474839f0c120c1c71d83c1078a164c29b93fd0eb228e2566d27f071a) (ReplayFast.packedGroup 6 0x49fc8558079224e00ac21580bd107e21f441d93c90192088492282470b82084490d805103aa08dc0d842118e1e18743408a4303ee08449be86e68443001c00d81e124fe42ac03c9127005610ac98780bd10764f24064870f108e08aca9d918b01ca1ab4027809f243634040ea82411576109424280cc8193449c93f931d08da4c74987822b1176462c072836508c22ae203cc01b085611349839127006202f441f883b108621f49dd88352792225448a931500f2486c02881d5061e4c740649245048e08dc2e081b080f31c74893844d260e0624215862303ee0dbc13483dd09260ec400a85bb0bf2091c98f92450d0e5052003c1e1215649fc00d842b2636449c01580bd107e20ec4228843113a246c43e93bb106a4f24414889508de4914225930f08ae1c0430885b9000e01e498a85eb03de5b8a03cd1270056006c21580bd108a20a441d883f123621f49dd8835108622549e4846f248a112c98787010b723f9c7f58079243601440ea899100ee462c1ee8ec32c664f3203cc1890c220e7c346861d0bce01240fb8e69138632dc4d182291e3608843d38b56800f4c3c98d927f263a1ca456d830f14da16f42f9921b262a4c7c31181f705320a74149866b259646c495b83dd03d6001c03c446f8cf2091c98a86ff1061112e2158657263a3f9c7f580c9262a1bfc2f581ef122a16e4135826f260e18fc222844b08de486c4c8823f231626ac97e446f88de462c4cd824505e24bf449092ca88df189c346846f0dd90326423802b0e2e18744a1918b009e027c356921b03aa09040d685c500e6099c064811d02aa0b8c1af89588d5b187430294e503ee4df4335465795be0c3c53685f50be6486c98a9307263e188c0fb804907fe296c3b5957e8c2b49fc7838395198d0786855927f003610ac8ee802f03c2449c2c3c0bd1e1a20fa164c02f2e162972143c3ff27a1085e38b81b48287599cb224137806217bc4db96291d510406164851a81271f1c585401ba24e024c1ee801b260e0a1c30481010a5a1004b36930f262a161c0a19245014649fc38181372d0e4c742e5826b1126223c48d93c9042e16ec2e08640826f07b409b45cb847608dc8c5921b03ea5a822c3d1dd00364c1c080966d262a17c489380350126100498782870a5a164c0218609073e0f747f5927f03c61c0c4df968d10ea21dc98e884311fa1a0461780b307ca19048c5809d0146486c309805708e249140c586eb270251920a1c687045654cc367413792e24b2a080d0ab224e006c98381372ae200ac1438101016602740518143248904de89390ab0056024c1ee91dd24fe078409b91dd2d3e449a212c02b061730bc64589b6850f006c983839f0126449c98d830b0802010cb368287261e4c5437e842503121844ab889670e5a2c2c04085ca884b4c5498d930f0dfa08d43968cd286174c6c00d9307073e024c1ee9127215600ac185818900921844ab8896724fe161c8c58425261e0ffc98a81ef0dfe17ac72b8614884b42ac893809300364c1c98d830b084a55c230ad21b00c2172e08a93c48b0f006c9839571224e00ac0808c2e884b00ac21a80bd020320fc42784d112e20454965810123610c2e855802b07ba477493f81e10f1604de43a8843106e3a64059401b812604dc1ee830b224e49fc260931b0b0e102498a801b0b4e185492280a30cae462c06f8425263a08f42e54657814600dc617883f107621f49e4859b0556486c24f931c8c2b10241fd860b0082062434386cb04561b3c24d8713034e1fdc00a808f03fa2b5c96595551446571a2c3d27f224e4c3c2188037076a02f42dd85ef10764c549e48aed048e4912260c3dd019512f604f8586861704dc893803701260f7400d85a723ba17f4185931b24fe0ed49878409262a26fc0f1887510ee210c47e8c2f1d52462c98e80df084b1c4c25e43b5806e0e4e21895b301790c2e8ee85fd006e0f74ad18a6a826f449c04983dd24fe42ac065931b026e00dc1c9830b262a07bc2f783b5107e30bc059918b000a028c03b9245107208aca9d88fd1d524c721dac1ef123620d47548077136e4c74028918b2886486a185d127012649fc1ee90ab026e0e4c23e80cb2636182c0c4803700363f9c7f28fe91fd618bc38e86cb061649142cc80a3016620fc41d93bb2792091c15585bb0cfa19fc98e83b1076618742be851f2ba22404481890711ee191c49b81530e0a05a407a84dd0e821fbc3e586e3093a25ca1c9c3dd01964c6c3058189006e0e949878411086202f441f883b27764f241d885bb0bf24c7c12392450d0e1b2c11586cf0c96271c3b74247814659ec10b921b0476188c0fb94232315032e01b80ca826f449c93f803723ba07840c08a0d10ea00147ef40cb887204dc5354093a24e49fc0658247260e4f44a9480432cda47747c39315006a26fc43a8843185e195c8c5930f01be024a123c0cb24fe449c1da84250726091a25cc09f0b3601544fd439380821bbc1c9930f0e3a1c4c98a931d097220ec42193c9112a13048c580570c2a1aa606f80948c2b07240fa911504d513063058c3504924914135822b0392069a25cc615008200dc617918b00ae037c04a81c903ea486c12180b32cfe09aa1c9c0370726195c41f883b27764f2425c93150bde0f9c1d844b98e1e2bb498e846da48a028c1554247884a1bbc1da9127006e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x233629882f32cd513ce3a084f2917704a4627489b9806014c70245478c4e1caa0f3c71b03cd13ce4018d5e866313a459b42778b06587a08fc33109e6047c13b854682db50bc821816c90ef15fc77f45478afe151a418c2e7145d20963b585371ec11d6e3ad95468fff165c3ff45478a8e2092417cd872db51ec688687b12551208694f810da52a10c4886408985fa04a4086808902a12066173966a8fa7046c1d382ed00e21f4a3fad003203210e476547d38a5e20bcb7e47c7a17a40d421c90ca8f6310e494a47a78f0604a418482d88f3f3b24aa995c08f173e74b6981fa8edf04c449882e71ac51d663bc94cc8e7f5c0449486168baf175c2ec87d28e5b108c2c446e39262299a36ec3ef07da4b5a368c51718811b3e01781e907de3ae452e466d87ba19b2352c22b277112ee25d86a48d9b08ac45d42c78d024132080c2c70201024e0498b1c8d9700c44cf46ad813e0b22354c59902b615da352d309214a0fb497f46a18f961cfc9b746798b2e5d2a32bc599146d19162cb94e284db17d412486f5124e2494136461583ee1814263c4c71cd1035606a8f04826f04dc93b926303e241d22fbc1f7081201049f044c78c463af403384c68be7010402d8211162e02522e5d0e30db9053e38b814e8b771a842dd86a4829f18744a1405d80b201720a4c14f0292582211ec23d1e2517163cf87b102924eb404c45c180a227da2dec5370a7e4f322dbc5610fe916562b195808357342c0d58d5a8b1f14fc6cc938d1ddd131e0328d0889831814a1040d781ae51eca6844bb89764c041f790a289770f9c1f490a689270bfc3da446f8f925774344446d8d1a5592227c09f0975112e3469391098e08a21e2c61d0d910dbe9e88a4927990d963ac889a867f30cc2cd42d5a0461eea134c60527d5078630881e084af0084a1e8228849b13a4ab842478c4a1bb211ec23d22ba08dc8a8423d84763302113c3ed136d088619f873d05110846020882083f732dc16c4079813e01e205ec1271aa6372a05cc83d000702e400180bc83c3012427483c68133025404c85431aa5071643e80c8834f3f847e684d71df106669e48ac8826f04dc85381eb258d04de0f781ed211d035666d823d04764622064c2432d9902ee1ee83c4816f0fb409b4079805602da00dc04f0199001e93f80bb261e035498a87030332032403c8007003610ac89381a7248a172c05180b91076210c9e48895121e09ac0e481d703da486c965805b038a248415f8a3c834f182c020822b2a76069c8c581f5222d06668ee927f01aa4c5400d842b04210356064893d00f1032693f931d003610ac0649245224e028c06a82aa819302ec98e80c903321cac03c860b000e01040c4930f24fe1bec1d0801b1fce3fac1158819034e16546e281fd19ce4b2c67e87e5053a5aec6b2419980f2001c93f801b08562bb4922867b224e091c05180d584d2222a064d27f003610ac8ee822123ba02ec987927f263a1bec06a918b01922bc490d40d581764c3c93f931d0df6006c21580d52436072c1219127006a289405e40d581aa001a05bc0b72da902ee03c8199000e006c893844d260e00dc93f842b03c24c7410b931503f6491405180bb107e21f424f921b0b36462c06f947a83f7001c0cc81e1263a085c98a80790c16010400d9127089a4c1c01b927f04562a8c0d3918b03ea30bc469921a83c301e40cc860b000e010400d9127089a4c1c01b844f088e49fc2158fe71fd6067c922868715da08ac98a81a70df207240fa81fd243618541218339044e0274b42419f8146067a0ccc0790036449c2269307006e001c215819910ea210c61780bb2316028c4cc924481ab07ec57e4079800e49fc00d842b263601e412693150dfe17ac12b930f224e0b5498e849f2436075c30c8f6303c2462c922805701ba273406a42d58bd629b42db892b000609a642180b884af4c6c12693150bd649fc37f8079000e006c2158257263a127c90d81d70c3207849228aa31ec6462a12bd31b0036001c03c824d224e095c93f93150dfe10ac536892b1052210c44b82692436075c121826a84d3010400d842b03ea09a48c5809f0171095e00384c104ad093603c8189000e006c302845d040208c4126861d042e1a3422b839f2ce62c0c2f3875905aa14dca2782970f6d093603c800704021814020801b1fce3fac98e824d0e52115cb3984070cd619bc69f966105a9093698d927f0dea449c003807904021814020801b08561024126921b0c3609a48c5809f2d0202e40e98845259620a414c8adf0be64c7a134c0570d510936204805b0c460254257866a842f102410b4079a4fe006c21591dd00f2088698a8211a24e00d49d989be83c319e411b95ed159501e698d927f00f24c3c38091dd0bee001c00d842b224e08d422b80352ce602f42db858f108a4c7422c882908461a7c33c86d1248901e698d927f23ba006c2159127046a00d403c921b01924c5437f81e3137e4edc43a86750cf2210c98e9245017602743684079806a49fc2fb8007003610ac0e5896510da21d443b93c9108620a4837807881933d1c0034079985e2b7c1269244800f001c0f090ab24fe006c2158079261e449c01580bd107e20ec421891b106a4f2444a80c904224c540f783ef0e06191413789f7084a01ec178805123164b2c90d81f32d41084600d81e1000e) (ReplayFast.packedGroup 6 0x37423bac3ed103d024e04987930eea122458447758f262c1a35dc6bb01f11af6afc80f88cef47ac8f787e723e1162eae7890102ae03642a6c2bb2e3d152e00a818d2bbd125600a84d31632162c29e8b6c836f14ac08d835f05c606dc0a042eb823a0bac47443958d7a03e20a1c1431de10a2624a80f8802b25f41ca817b051226bc00a805314dd0a2600a854d14ad00564be80150511092e83f83ed2521005600a896d049625f40bc8a20849725f47678a3512fa092c0b98992849725f44f3824b017e298c4d7839506c20cbc51f80d91316122ca7344c5995203e223dc3e7216108c611880f886d71d9c6774343862604243b382a2803b007407c4233846603e607c8ac102e62d62112c7690c1e0a9a07ccac10a9613140af80f914762f24675811b016a33548d689011206036432384e919be089413d941106920d541b5857102e219dc663422599be1dec07c84c5179228ec05a8cd5235a240c323890101b215f43c1811b13a6057c295827b05fe3cb41a1834528f21dd43e8860f04490d0e13d8bc902be0d541b5833b02e2039cae18343194e02fc063850d0a12335c16c847b19721d0a3bdc0f9098a2f2451d80b519aa46b448186471202036408d855f0b26337caf5827b198e52141aa81710cef329c05f80c719ae3e0c6668a2f13ca55f461b874101ea35da262d5c7198628ec5e4811b11d6014c06c8ceb09d228b2258d3e92d6510fe07a8d6c879f230c25842b39d3e4da20c1c183030e0aca15dc04f01ee00b445184c5023a24c4411884911420f3c120843f05750f3e43f804f114603343bd88f505760f3c33b477b914221fc3bd877d04f20acc33bc1d5036110fe159877b04f103e6ad58cc7147614ac65a82e30a9633ac56080f90b2e10fc9b496b319be33b4a2c8bc901ea0d7c477443f947614ac480890501b2514455f80f502d2054c9b58bc881f30b8c08e89d1139e28ec2958cd50afa16b44808903120a036446f936528a22afc0a080f5005a01ac5e4956926d65c7c66181530aaa055c0aa80bf009e5aec0b4881b19da164c41f80e519be30bc07c843f10623d6a271c4b509c5152e51d8053179110fe51d857f19d219dc247843f0a962d42351c1a10bb510f624594dc81f3147c2bd85ad120a514448188df12ea0e8407c804f0d46206c24583a7107e02cc21e4a2f85da28ba473c51f0af6239a51dcd0119c90dde18c8376946f0bb41c44a2d92024da466f495b8afe0d2c4ad46b3816a1a9e2cc815f0f9a1acc13d82ff0ece3bdc7fa937887970f2c242852702361a9cb384a1b9436288a514cd972d062ff2512c18d2be9282e50592ad26b61c0c9a9492192424a5c95086f32545248649086fd0dee4a9a490c9212531288e77986fb0e024d5a50dc6f90e064d3a50ccbf700a6376a4f0d03521d607a489e49ab8842116246ec0f50601206629788188ff7328c150474b839a404c6dd470b84c21c2a24cc8dd04690e7e5ce80c716c100760bc801c872b0e7ca1b8014861b126457f90c5163900760be89e1003a26ac186874b16362864591430d803a27844d587fb061a0ddc1ca4a19952a4da448080d929e228624f0c01d2b9626aa31ac7cb2c7100760be801c89e735ac65b401d952a2c8c59689a90afe13a458d851f061a28642a789030c8e177cbb084f304fa0c341b5815f1fe2313caf59411003a04b40908cae89b31d242c185970c8e4d94b6b84d90fba03d41d286930c6913ce0be84f29287250c595493181f203dc40d44f389e62b720adc15b1f1113ce59184f3152924664988d509007279448c957c89e72cb450c89a913c22b542798a2d15c913ce2748b1b063202d4587897912f625dc4be857b061a0de42a783e31906515c480890312be15540aa815701b2237c323832f1556030c58a8a1b1652200c582883113ca13cc5564a1b8af6123c34c87e108760d341d7955e943305d453d49fb83da4322418c11d106126a64d48b2a93f350ec35e859491cf1a644739644903b207411449ef9db611524f0cadd152a0da456a49d9854e03c415049cd924a37224e3d261064648e24e2c57d0af6388a4e1c053165526f657d8a8e861b05e418689ab965605f44d4ca9500a62c8a4d0cdb917de00346d3499fa8ea2c6a4c4d65125752616944927d0636497a1c8c989130a286c1c8499ba19e42f426b904e9313261482e81cb20cd26168418a1b23a925ce226823489bb149426e496f984238a40068e5292d741ac5e04965a0c625d24a1cfff1529007600e898488bb349c1b48d72874314ac08d94cf0a9d0c06295811b0602153a144c98501c20e82009c01900250096759876715661dfcb1a8781292e249c1518dcb051211740128dcc9007126c4014931852208b2495c041007e0a9a401c8032ba6197c75a45df831e062479645db8ed20a9a1d0c5db0bbe1b941d04929a6520c749294927831e52a2492c79d275916a62d484910c765c5a490c6f125350fe630183f8845f173c0d286b7045d247e89e911b0f1e450a48cc7411eed20be2bf882e8eb30bac3ac476f85da1dba354c4cf0d5124260158c2e816f07bc05b46b385fe1aca108c1f504210d963bf83648f931f245274443abf2110a47bc18d1eb11fde1cf8a3a89cf14bc27341dd83ba395a359c7f70d65207e0ee881e839f073c4de479f818e1e7a044c541011123a6b1d89ef1e69)) (q (ReplayFast.packedGroup 6 0x2d9a5a8c19b1683016c7a84b37870207b462a4b25964210e480087d91f992c8675787d91d8d24762b7856b099e020406f87db8162009a253c7db094a129c25481890ade15ac26685090a1614342ae84ff003a116c3628a4f2876066c0848297053a0a4459084130f72084448e4b218a161434311864f123b0b6440884ab1f891f6e2b5855d08a91e3e5d08b3700a62e8a2e9c78f0fb6247417a41f183e2174a179cbbd166a0bcc6054af987de2be496b4b1f985a2a9258ec5030a0e01a23cbc71d04690bae24094d685cb0dec94142b7823a0e2417288bf1186231445188ff28a250bc15b87972d6617b41754acb8a563a7c1744ac7815e4d8c1194a6785da3c6252dc2e328e513be20d848106c2031c277817108d213e42324a578afa32b23fcc5271e9d196e493865a817b551405e46518a1e296a24ac7f90929088e1118232840f194410349138df65a3a3c0c0310f01206608e88188973090425c4737807a5b7a31ac18d0c691a8e18886a2831f063c39b85e685fb264c2bb410385fa040a3ffd6d90ffd1fc617d8ac68d431b043504149840605222f9c1b90be5171610185c486c700741b1476fae0e295a273c48709cd1cb61be929e8e47031c23fc47f065d1b8e3e587f08b7f02bc19e45898ac2397a255c6e31682299c3b78b8888430e5422b4247848e14ec29984ab0b660a242c4839513f2108422b804716d20f1c39185cd0dd9151e3118546848f05f425585a3051216241ca872d13f215ac2b885730842115c5428189053a04540828b0d279a16fc489805d048e2b2a2dfc1890b7e08c4aa3822906ea250250bcf371e7a1f6479547938ada15ac3c98a171fa9004e9bd80131e212c660ce8234962f069411a47fd93ae2a543fe8b2a961b04440828026961709ec18b4b09820a04442a54b078d8a115a2e3d3c910a609cc13a800b0b8e0862472c05110f20c3a3c9d00f201a15da31ac61d0c691a5e13d8696877f09ec1df446b8f061e4a214c46b085120ce419883d121113be06c890110ce23949b984ef2a050c1e18386fb0e024d7a183d3510dea4d4a103c307040d007e00f801901b52c0e0eb8ee2812f0f7404b4b01a3ca0fb482d4aff8c5a28ea57dd29507ce4a7a57cc3ed07ce42520efc1df20f92ba62188ae903012bce1f385ef07692bc6b859360864f5b641934a1b96aa286c0f491c695df49b4917824f23f52ba6b0c800295770534071817e94d7479c8f983ed20b9288e070817e943707bc5aa48499092388a438c52b10e103ce079802688db1c3c23649cd8f9a3142490cc8b0b8116c638696670b61196e27f84cd0cb523de4908a1b0dfe288a3c0c5ef07da0772307d0bf10a907660ec91fc85af1e0c17f82d704f60cec3ad8a4911ed0d0e307876905410b5e13d82d72822086c4e843138b321d9c9bc41759cb2014c61240bdae9213a4407402582ea32f4012880f017a063c1a140bd877a009440785430b32039c1a181090ece0c4c07c82a7157606944e68ad90efe02f44d7477f8efe1e04523c7cb12fa1fca4e6c7670212150c2cc8129148e3d844e6856f02d100960bb80251ca229ac72d4a6da6d2388a535c05314d90096aec8109296e0c4c01240f994d603e234bc69701f10dae1b580f8944b289407c43b9877203e2279c4f301f1126624c80f88d6b1ad407c4919923203e24fcc9f901f12b6eb0b80f895af544407c497392e603e2117c22f01f12b4666580f88e5b1cb407c46a18d4203e2566cf7101f10d8e1b180f894af295c07c4acb9f9603e2564cf5301f12b1e73a80f89583556c07c48f791ee03e2081c10301f1294e52980f8949f293c07c4abd98ba03e2524ca4901f12aee79f80f88887110c07c45898b1203e255cd62d01f12adeb8780f8956b5bac07c4ab3ac8e03e251dca3b01f12abe58680f895475bd407c4a8f9b5603e2543cde501f1288651080f8950b5bfc07c4981930203e2540d3cb01f129feb9e80f894fb3eec07c4a79ac2603e253bd3a301f125f64be80f88d631ac407c46af8d5e03e20cec19d01f1068e0d180f8845708ac07c421d843a03e210fc21f01f1066e0cd80f88d571aac07c4235846a03e2361c6c301f11b0636080f88d6f1adc07c41a5834a03e2116c22d01f1086e10d80f885730ae407c46c58d8a03e200ac01501f113d627a80f894eb32f47284a6f9186514465943cf957e51441e74a6d82e62a4232dc65b147e1ee2535c1090ece556a532c27b0541298e3118c6c94b7140c28b85151e850666a0781988c6b1a342f34015802a18d2512c01514490ee600a83b889e70054279478b802a1e2a350c0150d4111be00a846e8c8b005432241fb802a07ea52bc0151e4923de00a88f6820700540814a53802a3d32527c0151649292600a8f08888700542214a3f802a513a4d1c015134528ee00a90fc946b00546e24a2d802a542a510c01519350bde00a82f68b7f00542df43ad802a0eb24f3c01528c9274e00a975693a3005465b4689802a1a2232dc0150cb5058e00a81628cbb005432e47cb802a1f2a4e7c01528291d8e00a8762822f005408b4983802a260a4d7c0152789264e00a9380882f005420b498b802a4e224bec01526dd179e00a85e6804f005401348f585220d02474cec10e4d212660b800d1c7d19ae1ee866a9063201416c47938a861ee23bed2572352135c927477b94ca) (q (ReplayFast.packedGroup 6 0x63411944cf86222aca266cdef12f9130e54e848b1549129e0298c00894b16643f943bf848e1ff453d43b39432375a1d8c2bd27b90dc61b88168864b226c6fe42e1a0ea43fc93c927722c6113c93941d9a0ea076493142b794f6046c08e8a82855b0454a1d428f803a05fa13ac56f00ba264a081c5430f0604a46e5888504f60efc3d381f50082016c08142398ece249c51a421582b216742bf8e130f86240441396b310c63e5a076c2f10a520d7415b40eb8336200a01cc039047203aa01cc0ed0faa03ac02484c92ae20624285850d09fe066c00e82150d4a00e4147840704ea0a7414887b9055a244c16c8916855b15bc267805b004e0f840a58938851f066c07582150d4a00e4264957103121334527844d0ade142427f8415051e188ca1d850b0a1a0a4416c82ac84a30b2c128421581d6007407687d5099255c4308856b0a16157427f89ed08b21ad42528275053a1ee440882e1042a001a13ac27501d50b8626684c90ee6408210ac7d9203103b607680eb09920a7410a427589920852076c0eb01da08e626495710ade0a5ca1d40ed81d603b42648291042b55c42b7943a81db132407595710ade15b407682b9042a1134115839500720d2411c827505c23ed47d38f931f620c8c3818dbe85c3085411c8275003a066c28584ff0f7212ac08482a284eb08ac01c84c901d655c40c484cd149e1ac4b39828f0cba188c15682a2847313240759571042a0e541158189099a293c226856d0572007407680490ade133c284850b0a1a13fc16c81bd0c46009c20a83e101ba2c9c57a42158472132407595710ada0ae400e84c901d655c42b5850b0aba13fc4f684590d6a1ee425282148473132407595710ada0ae400e80ed0ad6142c2ae84ff13da3c7c22c86b50f721294408800707022bd2076c0eb01da1324ab8856f0ada007415c8f6f1ee63dac7c2822b00720d241918d9b06a2066c4598c6105c2171a10ac8111f8903b6349801d0ada15743f984c901d655c42b5850b09fe3e3c4f684590d6a1ee4252881081d70f742538259052e0a7400e819b01d6085407682391ef237fc13a84391d4909d66ee8c7d05da04245cc423987ba096414b829d01d6085407686930ade157411c827503da07ac0e98793142e188c39783251d2509d611c80eb042a066c00e8259053a129c13a8b2518c909d611c83dd04b20a5c14e80eb042a03b41c08fcd01962c8211cc3dd094e096414b819b01d60854076801d07ba08e41c08fcd01963aba11cc6931bba31bc0f681eb04723adc7fe8e830812202211cc42f08723aec75f84091cc903b67d680cb1d5503ae12c8291053a0a5c1ee81890ada1334261855d0faa1fcc4be822b0c2600e40c282751f4e3dbc7d68fc11cc23e4c75583990bf21ccc19180a3006e0d4445b88b3113a4eec49f89112792171c13c83b30e9e19fc33e821301d603b426a87790ab208e411b94a484eb15b412c8291053a15743f98189099a25f40cd829704ea142c28682d9003a0ec432789168763007428584ff0f72245a13ac56d04b20a742ae87f304560624266897d008a142427f8623134d08560cd801d04b20a4414e82970992142c286888d05b2085401c822b1fb2405c7c28fb9070209d4a708c3903da07ac8068eed1d1d09d610a803904563e1412c82971f723f641c0829d202e142c2868291111a0b640cd801d09921d0c80a8275187207b4531900c84eb085401c822b1f0a096414b8fb91fb20e04148888d0a16143416c819b003a0a7427f87b90c9e2bf43978eeb1d1e09240f58c3c842b142c2868259052e0a4444682d9055206940cd829d008a129c1ee8189041e0ec433d8fa71f823ee47c987330646247413a828f27be3ef4444821487633e2c7bc8f731ed63e1439985f90646171c13a8ea511964f7c05180370762222421882191f1e3df4339869c8cf70964148820f0a16143414b888d05b2066c14e804507ba062428484ff0cf63f644d3820f0a16143416c856f0ad6133c1478623284602c43c589da8cf7142c154801d008a062426484ff070228447d18f9f0cf61ee47cd81ed187119ee107850b0a1a0b642b7856b099e0a3c3118fa1284619ec058878b16a128461c083230b8e4f92446ca11111a00e2508c19b003a0964148829704563f647c28fb91f3e0e045a08a111e6d2d0628484ff1cd2404c209491d8a1213fc209840d123a2d02446c189094e09640228297053a0a440cd888d041e142427f8e69134d2d4673b8ed903d64fb24edcfcd1d5e39f47ee8edf006e028c0f582ab13b626da4d3c413081a24745a8488d803a142c27f888d0f72244c48bc1090955244e28584ff0f7215b42b7820f069213247d38f6f1f823ed47c98f270646075c62d8c610e92317a446c20f0462007414782ad0812244c7558f6f1f5a3f047c98f271f7a028c1cc85f90e6619ec48b888d0555244e4898b59134e2d9c74e4b598ada15bc10783491ed638cc1918b5896cf15b42b7820f06920e044d38f231e623ccc19184311b21269e1c0823703a630f2489cf731f4e3abc7958fdd1fa2074c48942ad96ce0ab47b98eaf1e5639f44d38fdc96cf3aac7b78f271cf23ef44d3c0a303aa269a156c01d16ce15b42b7820f06920c8c15683811c662d62156cc551a9238cc15681eb1cd92d9e7b58e771e463e841c082f896b3312c6a482ed0212) (ReplayFast.packedGroup 6 0x2560e480952152244c93c4095846a0714891802d039201049c58057012a15047ec8fdb24f208c42a58125189a485c0eb81d326224b240a485c5080e31b498184570265071601681c9046a01049c58057012a15047ec8fdb08120fec988927903da075c9649217020239ba0dac14d2591004e0098aa0819b015412d89fe816f30d4442888a805b02dc90b802d0392033205bc02d039202dc8c39279036a4c5c0e290a904820afe891809f005602cca0f8a26848300b40da87a7047f07dc11a41c5805a07d411a402d816e461c93c81b5262e092401681c526221e9c62281e303ae07bc0f691db242e42a49649013057e0b0400e829725f20ec411f41c5a4f200b40e29217019a072c0e991db25920a6400e829702f60af4252931b0f5a20420e2c02d1fb23f6c30a8234819b02dc8c3805524f206d498b96d510f621fc41e88371096071437d930b01c642a498580b7230e49e40da9317049200b4891809f005628247e980cd07ba117ca0484b6838b02dc8c381b5262e186cb409278836b00b47ec8fdb036a485c0e28615038a06d490b9279016e461c0169311093e42a402781ef2246039411894e5093a125c9e8930307da20cc4fb41c5836a485c119802d0e8506d60da912301c642a4015927903aa02dc8c38235038a00b441989b707ba066c26041b5838a187426a80b7005a039411a8231036a0804302868d05ee112a0c7c601031d077693c931103ae09aa0e2d311038a42a493c80b7230e166ca07888f03ae0904071930b0e0609aa0e2d279016e461c2cd887f106e21ec41e81d70482448c11a802b013e28243ba83dd260650249e840b781c202da0bcc1d500a2090c42e40b7a6364c2c89180b7260610c406e90a907d2115c1189279005a05e46918d1b0df610443f9931682f34c2c89180b701ba115c0bc8231046a49e40e286fb0ee64c5c3f99310838b4c2c981843121520fa40168fd91fb6382c6ec841104be18540018921242d02de06e90a9224600ac118823524f2135402481c507ba077498b80b7242e01842a586110092259c08289ae847f344c681835b17ad07760e2817b04620374016868d003a22642c7880e838b08d4016836f038a1ba498b41c5846208d49e8842b06de448c06e90a9261649e40e29699242d071637d802b03aa06ca05bc1d511c900b605b823f005a2a8c75e88e8816f077498181c52152269c98d93110e3249e498b80b701c2461a11fc1dd26060714854802d00c2461c11f89a726364c4438c881f24f108fe0e2802d00c203920eec1c5005a2a8c11f81dd26222bf4072423f847e12d41f241dd8c5e00b455181dd230e5a8439341dd8caa071607181c5005a016c5518ebd0e4d0716016805b15463b02016c23f242e00b485481c5260659b4988927903ae186437796811239071690b81c5262200b48549279123a075c2f78619005a42a4377859b110223f432083e701c64c2a0e2c235134e485c11f9279224604ce98583a50dde10c401b931b0e2a4c5c0d981d325920a640998a931c4506ce121968504d600140e2889282670a6414b8133263100b601681d524f100b611f802d03660f740ee930307cb4f4411a41dd8dde1e041f49311134e4c2a016c031005e00b498191db235e0454ab841b380a21bbc03b883911fa245c98883e503ba06cc8ed85ed26320a6414989f2922f49e44728916934f1c8498d491d81ba461a48bd3170e2a4c6a40fc0b7262d08fe5428aaf15a2066c11f881f26220ab4b39481f847e49e425786ef0c5e1c9c06e91871ec63b1490b423fa4f2448c00e84af26164c6c85495e30056244c48b93110e4e0fbcb509217103e06cc11f82a906ea4be248bc9130dde1c5457e9317242e090c8aa830e922707540f7921715fa4c42488c38120f1232e34385e68987130c54f46b999fe343c6998b5f19ea233c697469f94361a7a11bd099212610e481541b180a208dc35c81b08cf7028c33d45cb8b9630d245bc09f11391bc6378935b26b21bd4952489d806a2bc2378ca1325521bc437f92ac911b4074b04488985fe273c13f82a08bc349d4769927a8bab17542f086c709a92216421890890f31414ac6482796ae179a404d09707d24b623fed3410dfe4cfa3a7c74f23bd11ee23d90af26420fb4993447b88f642b41f7932288f70fa423d46d5a50a0f9c94046678daa199a3f9c68d11311e9e93c93110df24c5a3c9c15f13151dce37e870324f1129e2538dfa8ea7087c2f3474fa43a072c94246f398aa2d146378c3d19562eea352c9c9086239ac96d469b8a561a6a34fd0971e9641522ddc6a50b7511ae184846a8367014443c81b28beb17d421c869f0d4b4f0c001469d97522e5c0298b348cff1994b89467d805a00c486f4073805601ca33dc02b016519762cb845a89eb2c9c32e84f502e62d8a27ac65d164e05ec69d8c9317b6014c6a1867b01ea19f427a8d05102e036448084e926d234ca27ac0f502be02d40cd8aa3062213d4351822d2a5e174419b876e8cfb324c1ad8cf90d2e1d4a33dc65d164e05ec5ed8d3b0cf623bc4b2835b0afa1d4c05a8d248cf72c9c1bc817b07022034003465d84c639722aed26724d60fb483941ab83563192183c30725524ab4379929e85bb274416e429586ea0a549ee4559845a3a2c11a450b800a283227fc5fb0bfa4cf2033c06700ca3d54b0d44d58312)))) (q (q (ReplayFast.packedGroup 6 0x2e4a1b6c4bf06da12de1318d1e86db007425f836d1c3e17cc70785f71c32301c52b8907126e05ac70e848f0d321bbc40685871b4a1c3431794b92c6612da2f9c5f71c32161c6d280b5180d0db6582817b0b0e36945828c07097e38641b682bf1c39161e6038b05097e17dc70c835b0be6387c0b98b9310e2123c24485871c1d17de0bd8b048be7301c25f835b160a05cc5c98daf0bdb05ec70c45c58d32000208fc96906b605641a587c312b609946d7895701b222b408f88ea8b1f0d6c4384587956a3842272c17b02ee29ea261c5250b061fc2260c8890bcd12fe00e8dd0892b1d9c188849487f71b1452643bf877e386427483fb020612de70f8e15096e2e4a081c109020512de25f8c7705da12da25fc57f0a3e16b448186470fe112de00e857f0a3e16b448688c71206191c3f88c770ef65c6468f43fb877e0fec70c44618cc2112e1888423833608321fdc3e51ade301c274831906be16745c98a311466387c70a852b05d206dc1718acb04d6515c480815701b20aec54643e582e62c121dfc3830b322df470e43839c32014c603437986961d74131838286df4c3c8938431260d0db60298173001a2e4470482f10b2e0db46d0815f02d2347407a8a6f2e010db61788ff310c2385c53f8c74861f1cb4994430d803a204400342bf803a1aca135c1230a560b8c2ad42478a121942120c2632b39075e38d871d03ad08e6851843920590846020823483e70a943d2829e837700740dd81bd062d07860af964e83bb489c1f6922083af4c1c85583e9261d03ce4c980f2838b007461d8c47069630f20dacba5183250946da41b3803a359a0c3c2ed29a505fe9cc88ee82fb0d8469e835b06c2341c0af836106be0d546a28cfb02d652246a34179a50a41dc1f6928082bb0c4411c414b8f961fba0a4c01d06d904ce96b92e308722722092d44b02be3f8a07ccaeb1ca103b6211969281d31de407640d782ba0f82066c2c105960a7a05cc3db0a360194316409586aa0d041574093a98250ea048ce95069901ee0be817700f605dc53d858d048e169c9c78af7160a2c3c54a894312da2c5456a83610e45023e3e5880a80e702e443d402d8956421a009d5530c2d0006009807306f205dc000802d263601ee40083be8003004c016817d15ee000497c8db115290006009817d06e6000498b8fd91fb6004c2c6815f270a169c53a86e50c3a4c443b98fd280e700b4019c01d15ed004e00e80132636000498b802d02fe00cc38a927901224c42019c02d02fe004c98d8af7101a009413292788027004c98d8001262e00b4019930b0e3201cc54d8aa5153e2a9c52b8907126e04cc3844073805a000498b931b00664c2c38c817f101a03e44074033805a05fc009931b08fa00cc1868b1f012619fc4f14033805a05fc009931b00024c5c38a93110066130c58c8e4926060f9c582403380024c5c98d871526221bbc016817f02620f740198073154a26f40478f49215101ce1ee8131005a5a9c04790a91e92014c5458481151100ce0bf8f571559004e016842b002601cc2cb9123000620fc9da8835012a00cc8ed817f03120f74098807b2152052c0208083135d0256039802d02fe49e4048c1ef03da06d4854407380e6000498b931b2622004c01685970cfe1c545538aa50f2a139458d9369120e24dc382847d09125344550407380024c5c98d93110e2a187400981c90f2a165c03987ad0cb2249c40687cb134901ce3ca871510224fac3018a8e8027004c93c4033806a540200dc0350b0d004e98d8001262e00b400993110e2a165c407823503c212fa009c013230e000498b802d0b2e035a009c42b00024c5c89182350462000c346883f10fa4eec2cd92170c4e095c39781652152245498182ad279900060098235005a3f647ed801b21520104000921703ea08449f094230a8217ccb0d4001a24601cc985803324f21bec121826b1126224443e883d0192000465f401ba24601cc9858033046a00ac00d921724f21bec47281b307ba0fa421593d12605006e009802d0249004e8918073261600cc11a86d3005a461c04f8461019a485c00990a924f21bec124826b1b46006a009c189008207d40094073a4f200cc01680730122485c0928094812349e407492c90066007401680731536052404890a9224600ac121805102f20b8c9fd4149a4f200cc00e802d00e62a6c099c263152d01ce00e8091215249e423e8033046a1b4c7e981330f4e07dc90b830f00a221fc41b9123005a2dac0394133a4f24c6c11a802d02661c840fb921704862b3a099d27901d202448548033005a082c09282bf230d0496383823081d302448549279046a1b4c07481ff03e61e9c90b8243061e503c44781dc81d300cc0168aac812308c40748091242d03a611a804124f200cc369802d1fb23f6c0fa805b04224f842fb854107ba100498887a7260617bc75488fd112e289c8c3854b024a3132048d12301d221ec41e8999230e027c04840e980665b544cc9186812b461c1248a96812308d40598003006e10acb449302806749e40e48133215200cc96481ed03a64c447769216806708d409990a9008202548c39123039200b414b828b235e4ad40748187006625ec04f8c2f107e213c40d8a1f009a04c40484133a4f208d40f581ef03aa4b249889217130e0a5c97c8235005a007414583b1069d) (q (ReplayFast.packedGroup 6 0x3ec3a081031636160c0c18857164603d4671410389d20ab45958d7d13ad03ee062813102063dd414740c5813200cc5968a7b04ee0aec56e8a95024604fc1af8b2b021213a405a8b1b161e147c9b495cf12c224042ab815502ae0364b8f80c50e822b04556816115a903162748b1b12ee25ec473860f129a263459483a5075e0db407d8e67109a2c540628812857729ec0bb8b2284ef29ec0bb8b2314f602640198add152a2b9409f84ed16561dac58d41a7846a55ec116413d86963eaa081c09915ba00cc58d8b2d02060d2c09e897b03062c8c2c68ae505c6046c5698a1e827b00cc596897b034e060c09e41a7813228a46c4418385c60d7c29285a12b9e4da413583e3159606dc0ab8901114e03640c1854c82072c6c09880990066069c081827705c6362403d828e84ef0aec01993f5027b29d403d8b2282070aec292811b165a160c019813d10d20e1c0a9855711824d943f086990206526c07a943b161d040e04c8103006504f615d827702790aee04c803306be2ac209ec5250236168404c803312f60e144ac88bf1186055c06c9451065e04f40a08add12ee0aea13bc03301320b8c56141a7813200cca49810385c62b7204cc033165a136404c84e502060c643e1834b069e2a54a12815910c622bc9b28333041e13a458d82770461040e26c809909ca040c03d8cbd0a7a1e0c019897915ca09f417f8f6114ee09ec55e8ad51e2e0d0c55682d7034e0bb4311861d15dd069e13e827b05ae1e4a094c2ff124e29dc7b08129074a2da426d864f01ea0ee413f82a282533b4422b819708aa1d6c52789d10ad65822081cb2d09b213a458d85830e8200cc04c84e50b1a25e454a810302522b9413d815f0b061da413e8741287a048407a829d05ae13741a4823311da1efc349959a82535b9ca12410389b2026454a897909ca13a458d85250ed20bfc13e8741006601ec65e853d0b1a168c3c18b2d161e2b9c34c8ae502be09ec09082d706921e4c2b687bf106223c409680f5135d026626c828f00662cb4274810302122c6c591812901320d2c572412980662cb426c84e916364da4481936502061d04b628ae4813304a46e580e70612150c3c1846b138224acb398ac1034e249404c44d989b229ec0bb89a889b300cc5968b2b02620bc414785a7133e1364a1e894289b301ec595803305e22cb426c8ae31fe62a423a2c7c10e8a239a51acf0724fd28ce3e58006933f03d408a899e94630d147d48416945301ec50e476b8ed651ba513d4732a19288e08d852b05da156a1e8c3d106d9136654a8b2b02ee29ec2d3965f001a2b8408d82f10a622b14a3e97011446155c46084d91635288e178800d0236597c5708ac52cb20ab229dc53b06d9287e6a8963301ea50a458d44b788fa12342d44089821202240b4411f896e047a50ec131051d286607c8f291dc11a9657c92e0862b0c5433d41338d4a04ca161c2c314921ae601f829e803b007435c408f803a023a016c01d0059025600e80948de7007437944a7803a129a0d5c01d0355285e00e8b3686e300741b8434f803a0d3a14ac01d05290ece00e83b2864b007419244ab803a12aa509c01d1615284600e8aba817b007405e4a09803a288a129c01d04a527fe00e8a9893ef007451446a7803a1a9a44dc01d113527ce00e8d1893db0074b5548b5803a22d24f1c01d1c010e3600e838c8bc700742f142af803a0aba4edc01d1cf5039e00e80e69393007463549bd803a377a4dbc01d18c9269e00e8dd2934b00745fb4999803a375a4b6c01d1bcd25a600e8de092af00746f54921803a343248ec01d1701245e00e8c66922b00745fc4913803a357247ec01d1bc523a600e8df491cb00745c14897803a37b2449c01d1be1204600e8810911f00746f44885803a37ea440c01d1be521ee00e8e0290e300746ee4861803a2eea42ec01d18d1213e00e8c6e90970074638483d803a2dfa41cc01d171120ce00e8b8a903f00745c2480f803a2e32406c01d1689202e00e8c54900300745ba47ef803a202a3e5c01d10191e9e00e880e8f4b007450e4795803a381a1b9c01d06e51dee00e8d168eeb00746854773803a30f23b8c01d1a1d1d8e00e8d108ebb0074678472d803a2d6a391c01d17fd1c5600e8bfc8e1700745f04707803a2fea363c01d17d11ad600e8bce8d670074600468d803a300a33fc01d16650c5e00e831686eb00741ba4661803a381232ac01d1bf1190600e8d9c8c37080410182a70cc2080c100939d053d180600e8ef68bef0724a11892e8a0b141414d8b568be756ec9aa45638a7e292a27ec4c900724f32045c08b06d911a60cd82fb054d119e14c96fa85b710441b64089821213f416d89930112078456444598ae6158c35a85730ac6116c22c93cd12e50d8e2c995330ee22a4c1b18a3888cb1d8c3f7416f86c2031c24486d908ce05c40b7846909f2155423245ed883e16a6ac5836c8027004c7644549a1da1c7c25d44bfa4aa0c8c95f4463803a34521f2c231045a0efe30586c686bb0d74a0e43838db2121438585a9126a1524471846286db0db42fb8e1886db0f941b68da5180e056425f971528ae509470f80d912024da48d68e151302383a1b6c5f706da386c25f8383077e38722c3ca5b2a1912de1af8b8686db2c142f68b05180e0db40b98b9286db12fc1b68d6f06be12dc13543e587ca) (ReplayFast.packedGroup 6 0x174a13ac56904e9186630c88608cbf200440f426b86be09aa22cc39508b10e0e1308382836307540d845e58bca222232cc9c724fd08fe11f8ebc89771b1425d434386be0d0a329c51f0ec903b62cb80ec85d715f41754545805619f227fc5f109fd0f761ee854487830f741e043c787ba0f1a1e1c3dd078510561ee866e86db10541b6440d881a0db2207c40f06d9126e24d836c87ff0ffc1b6440188020db21dbc3b706d90eee1dd836c895312a41b6449d893a0db2201c40306d9021e043836c8c9f198c1b6464b8cbe0db2046c08d06d9177e329836c8af3192c1b6453f8c9e0db21fec3fd06d9102e205836c8a6b19641b64407880e0db2204c40906d91016202836c810302041b6408381060db2279c53506d90f561ea836c87a70f4c1b644ed8a7e0db226ac4d509e50f8ea4289ee82eb0d7c565952528ad009665e80251ca20f8c613816b1cb500961f1802502ea39421f1cc2728d613a4728802502e62ebc1f18d8905c629a472e8e4709da060a1f1c173175e13a4728802507c6278c2bc8e451b5e36ca2bcce5102e62ebca35936907c6240406c94251b810f8e17f8e5102e62ebc29584e9004a1f2c05a827b138a153c481864707c63cb42ef82ff04f615e4151876904fa35442c486a783460b5a2bcc29d0af10f8e2748e4686d73f147c783811fcd0096a358c270b3200945d7836b0d4e362417183e31a8105fe171835f02fd1a9e1b58025175e16646138d4107c60bc41428e5a87c70d840bf8a7486d7309c53a8025175e3704a1280d9120202f49b48e46850b0dac35341c1909a431a0dfc3dd038206fc73783172c3617340079633052e0a6c3d7856313c216441f18a6a82fb05f45f3412b82560a12332c5092cb912ce332836c83870db4259803280cf019c0e144ed92b613b436f417382e600ca453cba913422f543b18fcf1a7121ee09689ae81cb03940194879896a08d429695331d1121a6148834890af35fc1f383ef20d9150e928924d07d241c2208c41106da215c434854320f521a61f383ef20f1215e208836d252e41f41f4928e909b4d341f6933890734d6486583ed268120c624884871c7102668969031226a104404c4827a2a6090c8b3474b89164a7a0cfc71d0e36490488d92df24de4bbc97380370862067a0f3c1e70e95204e4b58bbd00a631ea400cbab06962dda2a0c54106d9129e253887a8ff31c8c4a988388fef323c7388c7c8f7f1a94863474f8e9e2c0c6aa479b831218143cd47bb8bfe1e6e324869f939e28fc41345cb8c76432465d91f2898348bc8b0926b24da172c93441f18c46062c11682350d0e17fc26041df8d3e07c45aa81df20b11dae310861d08f113ae140829e8073142401c8f148693057c1a4447b88f60b6a271c4170c01094e491825313fd0d0e1b4971c830f248c17f83551b2a13a43c1827b1176057ca088c4f282e56f49ee948d28f23fbc08c868f0f9e0d0c5188f691ec21eec3a087cb030e01ac2718c1b167e2f1c3078a2f074a13ac1b644e380d60d8452c8d35189228bc307836d00660e9427141878ed60d8452c8d35030e31223b5cc1b167e061c5e347658af6545a39cc901120a243406c9451118e20645d794ab100255a433f4651968e2d242768b428c332f141a58bb88b4707ac1c089c910ba203409a8f288b43046c7eb424b84964a822c8d049232a0fb48cf41dd83ba419a2c6d2ad234a450491680731321160e3c388308a9b2c344d7454981ce15b415e8291052e19447a180690e721e1c7b640c18182427a2a1d28d07da4a5a29ec53700c6045a298c4fd2a8e57943fb44e5a21a420c52a800285970b2c73744df8056000c41f883509be47e40cf922c89bf07542e044dd81ce012430884fd031231b451f89cf00c61edc14b89ae89b74c3c90d918b24fe4c543818f6289b32f145978acb10c112ee2c985950b2205a2209c41306d90386070803285fb166417e44b5a7a254ccab8449584864554064409b80924f44ab8896710f214d408a80e7013626ba235c2350c0e069a234c149055e12ac96a43e39d2217a42fd85fd078e4d121deca2d00650ee638f87ca875f1ccc048434f83d627ea184c9f326650c168a091a5116e47d20bdc17b0065074630c81d12c5d0aee1bf877285731e6c3f741d783ae152215bd05f07da480204ac291052e0b4c04a42b5882212ec1b64277896a0db20bbd3050862449204cc3ed06d901eeac8957c806700cc2d38276806700cc595809900f632545914033813201ec3e6815f04ee05dc53d80330a620ad454386c528760ae42da845701ea16443a083a51636137c4798647105a25246e742b584ee1e242d38942851f512c58986bb0f4d09de1478099077a01ea0add43b0336056a085c19b062d040ea0191ac818b54cc1b6408981ea1d04234407b952a01ec59189c300f62b9450e8a7b018a2b740198b230132042c58d93691202241406c88d711d613e404c810b16360c242a18b230b3204246f787671ec20224540862f06da1fe458740c580662c8c4bc8099286a04fc06c8b2b12024da458d8765017901ee01980990b4e01ec0bb8a7514f62a5415a897915ca509406c88bf018a2b74a558aad092a066c4a180fb8d8a08d2062c17714f600cc2d3807b14ea02645b98b2b1e2e0c1204cc09915ba00cc06282e3165a2a544648ae502be026409882b712f6))) (q (ReplayFast.packedGroup 6 0x16f44a68855131a03d41d28259043e20040b7421f85fe039c3c18f610826162c3b3851708d60a4c7a1416f8512315c08e817b1b7a202c2f28bb9035a16f44c69369120e24dc317864b004a05bc3b387a118c2001c34c88e70e1a0df4641416f823a05ec6de81ad10162ee42de894d01ea0a2462b898d0c9600940b7821e8b7b0a2462b81af0bca04740d689b3027e314c0bd880b1b7a4da448294510af614945dc89b513621d047b0862f100216f407a816712ea0c04abe80310a6a192c29f80250b621a646308def148d16f608e813f18a61e0c0bd8dbd0512315c0d787411ec2200427482ff14ee2c4431787b70bca06b44059369120a514446b8bb9136a26c410f80e10e4200942de816f893a05ba2ded57d074e207c1fb421f823a04fc62982ff054609c40bd8dbd0512315c0d78f61100213a40988a77162206b42f2821f2afa0e9c2de48018916123c3a9c64b004916f6400908a843f047409f8c5302620bfc0d78a771ec20a240bd8dbd09d22ee4405866f0c960f442de416f82de3162098c28918ae06bc2f2811d035a26cc09f8c530f0605ec6de93691206191c2bd82ff04fa039c5dc813100d6038c06e830101ea089415e82590eb6017410f87411ec229dc04b89af004e14fc3a981e4843f21544c683a5010e26bc01381e5043e179c25dc53f09750a260d785e5023a06b409f8c5302f636f49b489030c8e15ec29282890253165c27480e702510a260bd880b1b7a208c5dc41af82f6202c6de8bb9035e0a24411c497095e16f662c802502df05bc61d4289835e038414485bd023a13b42f281ad027e314c0bd8dbd26d22414a2888d71206191c17f8bb9023626d44d88c572afa0e9c4c68803049a207ca6983f720f2285c851481f80da04d4889917d1212027c498883e835f0a242de811d09da17940d6813f18a605ec6de93691206191c17f81af18ae55f41d38803049a0024400c13525ad06be14485bd023a13b42f281ad027e314c0bd880b1b7a4da448294511206191c2bd852505fe2ee44da89b12e9a0a9c3a080f5035e25d432983ed00620e9421084572e4a0092144c11d09da05ec6de848b0922121462b8025051231622dec11d09da17940d6813f18a605ec6de93691206191c2bd852505fe2ee403580e3060203d41538c5709162002153d74d0cf21d042de82a6900304740bd8dbd0bca2ee408d81ad101601aca6980e309d2315c02183a72a7e4bfa3ebc13f0bca353c5398bde8f1b13a408e4769827e04746a689fd0ae504fe0bd813f0c811d962af95be8dbf0e542db411d8dbe04723acc40d10f20db236fcdc300a62fd2363c07112fe124431d890511ae51441fa8a668d4b107c254404380860f0a351d26b0df64b822f2c17316f5176eab885db079104a609487412e9909ce188815a836b29dc13e82a7034a0efc0108982835b13a462d403180d600c4012846118c500c69b4890101b201ac1c0837f0b4e04fc13181ad29920cbc9ec80bf02ae039423e8030835b06d40f88bb8806304d40278f290062208c40d887f1116228441f81ad042609cc61790fb221e44743c890ee8b3b118401243bd892e0ef4072458b84ee0b6a2c3c2770049147e962908f258e0fb420941b78dde124431d866b252d06d63638bdf027f05cc0da8dbd0b3a2fd41af813f09d2147c5bc8a03140236d4171852b036e09ac477858b26d1147e5fa813f1b7a131400e8b7a827f36f409f8dc2836b05cc6de81b516f50ace28f82b28ae7066c103822d046a1a1c2f28a3a89770f4c206435781c6065a0f8c19b09ee07c453e417587a211e20a9c19b0d46069a08ec17b1b79007608e87d50039047601280e90a560b8c08e817506ae0d7c13588ef12c25c0407a84f50b3205a40a995cf19fd0d5e1718bed26d224344638947179905d601280e905c604742c9817517e60d5c5f584bb08fa00cc34d87d701ea51645f843578a560474b22848f120a1a6c07a945917e21de4a3384f30f1905d62c9802501d214ac171835f11de03d40b4815326d60364480964512fe13cc75683b71b510076074801d0d4a2fca00ec02501d20b8c174890d118e251c2d382a9026227545e6818302ea164c00e41b597ea281c0ba81830b2636da074c52b06ae0094171811d01d206dc52f814104c65144416890512a254343818f3b0eb22f62074c1b5004a01ac1ab82e30b3203a4a22826b0b1e03d4132826308fa123c0b480e50ae62b6c1fd819b187d03a62cc852b05c61d6436f8587071211f424788c328a22afc07a81690ae60fec5e880e918151b7e3ac852b04c63bec5ec819b01f61b7cb228bd08eb30b8c274875904c62f723acc38927e2306a36fc901120a228c47f87592a262dba0dac8cf036a1a9627a826a836b009446784f5119e0d5c17181310b0e0e2423e84910912123c45f88c51826303406c942f083e165c22a9369076e06d233ec4ed07a20db2337c36d1622103a0e7c5fb039d12a61e88474806712a4019449d893a00ca043c087006509de13b8032811b02340194081810200ca045c08b006512be2578032895b12b40194497892e00ca251c4a300651286250803281bf037c01940e381c600ca042c085006501fe03f803281a3034401940cf819e00ca06ec0dd006502561aa809482b750f40ad46638d4a0b6a01cc56b007106d60da888086f30d641bc45d383da) (q (ReplayFast.packedGroup 6 0x13b429d9571072a1b1401288111415023e03280e500b63b04776822b02710196b5086cd15fa04e202cd23524ea49643c9816e805b1af4077808f005a00fc02c821b004d00b604786bd02ca0d143e785190a26143428380e5043600b411a879714761c4c05c8b0c805b086c0728277095e051435e8165068a03bc022822b09aa009c03281a5082e00b405d8100805b192414b87210e2e193401684ab25aa427c977921324de0df417c410180ca013407282770dde1464289850d0a0e02e438c859103ba0404097932f257e43249528245056207549fd412f8f023d8c8414101a52a3d8c99f408f8a2614340b28167011e004440e408f8a1a06340b285e50a26072c07181670aee1a3c13b84af08fa128c080822b04461c8438c81a502ce051401886ef01de1464289850d0a0e02ec0cd8297053a1ee4a18808f017204bc154823f026e05e4125826d215a168c966426d87da40bc85a837f2165092e85083ed25e504de28c85070f7200c428b811904da092c12282e1026e0aec28f42e180620df415381c50e5a0fdc231424b930a0b84125855d0fb20dec253426d9b1e174c18d826d22bd174e00090d523060dfe33a85f484db0c6c1be91790ba645ca11fc23f06fe09b48bb831b23090dfe92d831b05c109b607a824504da0dfc5a5426d87661dc446a8920847f05e499592d1265a4c8c97b9129231a0e0413642238d1e088c14b86050e6a175ca4b819b0cd9088e115863d0e4904060a28277095e1bbc28b85130a1a141c3cb82350e3e1adc05d873505421ecc0809611062e019410441018b22040412981dd02f23d8c99741cb8bca128c28c85130a1a141c0c680e5007e09d40b385770dbe1a3c02c81470a2e144c2868507044608ac35b82530e6a0a84080811505fe583c3f7912b23c24a2c9929329243e072c57442238d1e088c11f87270c7b175c6cf423f852e08fc16944a38946179676d86908947145c25184748bb728f4230c461026116fe08a83c68b7b178498486f9261915ee16d847b056a0c7418d8857247514e6388871b14a62bfa299c8f50459126e325849b0cf914863e487a688c311844c440f99dc2194c07c44f98df20092230c31d063648f222cc0a90b7e2072039c025102210540e48831253e489489d935300e603220e7d355244a431c9a981cf23e1112e29d8533078d10f62a08539078d0fee1578149223a4bcc21892f487ef01c4297863d10b623321b6c90b0d3d0d5e374813885671c74311866a854f24841a58d2c85130f4c1b6427386322b6a112c19b04590886389860b089a12d4b3c421f8de21c9401241e58c3a19aa0d7c3fb0ae22ae20d6c3191989068618e8030830f193c012416f864600c20adc05d012d04fe2518024827323dc09ac727004904c61a0803081d708d43cb85ff0cd503a601880e9056655f40758be305fe07c45de82ed027d03ae0748653074a25343a09369120a514448186470a4204c409c8071026a0c440754135929a1d0432983a5151e0acc9b4890d118e169c6298619030e0e12098c031151e039c16f82ed0b2e03ac5e2813d0d26024c32e959302ca15ac40e823081d7165c073819b03e22764796822d046a088456c8e8a81d34da4481864701ea03a416f82ed05c604d40758bc703e2056a075c2df01d604c40f88bbc82630b7c26883a7100655c448890a281d303d409893691206191c482803101d20bfc0f8813f132e26545de848b074e200c554824d25ae038440f413fa6d2241446b852100e21b1c517908f004a13e4262834b087a3032074d369120a514446b852101d201c4517881909f210f45f140e9a6d2240c32380e918a60c4407540e9806203a42308bc681d72f8c0758c52826300c408e802501d21b1c098827318a504c60f88bc6823b12bc4fc40318bca00c43c6817b1b7a14ac09881a10af64da448288d70c82047403886c7145e0e846b6802509f203d421e8beb08b250ea08ec11d17e904a61e8849d081d04760bd81a10bca36f4018813102de4da42bd896501ea0474276813f0f060bfc1128259140a0e8448688c71206191c29581292962192c13b82db1436026c072413f827e355a094c4ed006604a20d0c78d1b6d05be3c68db7023a04c43c6817b1b7a01ac3eb87830d7a037407185e50a5615ec9b494d31ada0e844818905023213e407a864711ae0af412c80e704fa0bfc3ad816f17d610f427680870102089428d85db135e009c1e98133119607920b7c0e704b21914153805c8263179401882ed0c81010e0358043131a122c1d383f703da4a32018c131023a039c18880310b321d9c0ae819b045a08d434386c10fc6196c2ac4031823a13a4098816f035a165c018808500fe068435e82350a9a1b0c0d741a180fe02142cb8189034215340d7c3c706ad00c609881ad023a1904098831109d205ec6de816f027e179421181f10336118431789e913d6353c5ef815b046a00942bd80f50d26259418080311e4106b608e831109d205ec6de85e502de14bc09f89c50b5a240c32381ad03e2066c6a788031a9906b635e806b02f636f42f2816f0a5e047427489c50b5a240c3238311027e066c0d6880317da353c180857301ea054a0d6c06b023a13a40bd8dbd138a17943b48beb11ba054a0b7c11d096602342254131827e047462981ad02f636f49b489030c8e06bc1448c570262) (ReplayFast.packedGroup 6 0x15f40bd847d04ee16bc012830d1206186446f93651afa558464b419184a61bcc1b992d5073628d2096c0652ae204540bd86110092259c6a88031017613cc345829312e212d40cd87ef08d204b493f926106360dcc945412d80ca55c44b88611009202ec279868b0526259c08a8d51006206244d7808109fa039c1ea812d0a3606442c1819b03a607ac1a7906707fe508c072419180524acc965926f03aa0c6c90982d125a901960bd8213072a1b143e58213089a0624024819b02e618444b3822b036a088c0728395004a1ac4032803101ce001c0ed8191052e0a2c18b89af0bb61e6432c82c500be1c0c0e584be83b7184402489670312158c51f82d50a7e13720c8c213072a0624024819b02e618444b3822b036a088c00383b7089a1b140328031044206440ed8658844724e404080d70a99076e0c48025006211a41c6827d09120ef4153826104c61bca0c8c19b00ca05cc10981b5072a009436286110092259c21580e709fa062414889af009a02040c8830d08d2018402f827f149e34fc0ed81c509ca098c11142378702088e379838c84431844024896703120e9494f879925ce4c3c2d18291095624a40048169059a101413a41b584260e5422686c50d6208ac0b980650062066c0248611078e0454274881104420a2c149846904fe0dcc0da4221804a1e6432c84910719084e308804912ce01940cd80e709fa08c410984af006600941e382ad130213a42ba8811082a23e437842138462019434889ca84171f2c2ed41cb809213f41fc41a186e6176a0c8c03301c9063e76180e482a328fc3f74145a42a49c40ea90a0823b21a4a1e40658092063c0c883950462086c0c48065004e041408e4065833605140c78191095e0e541188151076e019410e859501ce017c08e8297053a0a444a0853106e9054602486112c660f1a093c0490c2210f40939471021e0a640a8418f828a039c024861109fa259c0af818f0aee11140724191828a039c024861109fa06244b3815f02e605ec0768a0908a215340cd80e70092184427e818900be0344300821d06ae34fc17b418f81ce012430884fd0312259cb1980ed078e062e040854c828b05ec0c580330b6e051411586110312105c1e983b70f9e1f342b8842b074a1f2c0c786890c46101c239819109c203e20c8d2ad219a137c8a0418f8f9a05143e5818b006616dc1158025031215d42b080491416063ca1e8105077a1ba20c7c189010203741f0854c831715d40248611055a0f1a0a2c4af0dbd04de01482db0dba4b62084c20f068200c4191831d2561040632b80308157040416d4029805241a48158109004a41cc09b909904564154055909703be1c0c2f8889d212a038404f903c815740ac0149069026e4264115905520e6042401280ab21361bec84a909f028a42742fd8e9101c240f20a2c5ff0fce1e840d384ad102104de8398109004a1bd437f909b0156425a084d02b005241a484786ef021208ac84c81370b76000c3ec883f108a427448d88290b7205140c5909703b6082c2f5863f053a1e240bd811d1025062e0a290610dde04dc0149069021208ac84c902b0006211441485b9107623ec83980ab213619d412186da828b00a48348109213e051439081f700ca03920a2d02b026e000c4228829005241a4084822b2132427c83990970bd62b7c84d871901ca108c0324137805241a4084822b213240ac2158435046e42543088049017609da084d02b005241a40c69055046a00d41ca8145026e0a7c150810901fa21d484988431a5602cc81e809d02df01845864145846a415483986ef2056418479c909f0e361c4484b909b0be21254002889c826f00a483482350d0e40ac82a803520e61bbc847879121220df409b887510de210c4488c2f04de40f40e48afd03bd04de8158035137e1d8484b909d0c46063a084d05505421cdc07e90928053083c01480ab045a40ac11881090846028c0559073211e5a8404d903d044208ec8498d2b10764f24109831d0646424412890848213083c118902b005202ac116909720e6076c830909f0e220094381909504420384849903d115234aa05cc793006100a601490952136083c83986fb004a40ac11880a3072a0aac445884301660ca401b904b21260454a064029a13641cc107902b045a08c4051860b0556222c42180b3000600a401b842b21260a1c05d909704ee13e2055c0ab04621fcc84f40aba13e1a0444c409b8316026c20881370a06023c07280612d4202e40849423028a264c05581690b120dca0a2c04512aa1d9423940b981ca023c04d816f011e08c430580e5026e026c208818b0d060af439e80450156179a04dc61109fa01240c580e5026e0184b50809b0896158c21e8993055a0f7405c4137811e08c430580e500c2062c09b804912ce26bc08a83c70512508a09bc08f01ca051415e813702df0b2c16d8101056a11ec62881a0826f04dc0844145852e0a4408494231cde091c31482cf0ace04de1a4837282130d042bd80308157189c315818b0b9a018458680ab08e604e4148816702ca0a7414b8109022a064428080b9078e065c0bd8101056a0f743da87e30bae0c6473782a9025e415c33181eb0b460e044db83a710b904be09783ef07ce424c84490bb07020eba097c809070227b41a681eb1166171c846410190ae150a05cc13905b6))))) (q (q (q (ReplayFast.packedGroup 6 0x74c25780330b2e004c54786c50ece1d7c0499593082a038c14d829d08861262009c0eb033603ac03c82310b2e003c0e9845b0d220c642b284af0ad61854049829701ea564c07080e302e618140c48025092e00cc256842b082a0a740f2866b020a2c3431086a700d2004c08c80d70106199c34a8003108222e405a88d103b102d6955916f04b6482a041c00f095e009424b8033095a020c05a8d2916c20bb427340b5801e12b404184af004a00cc05a86c71661020e041876281af003c2578025095a0e3416a8261010702d435a4079801e0384071817301d618140c48597092e12bc01984ad085608ac35880d7010605a4022829700f2066c12282b305220d04076c1fb06e901e60cd8031052e011411586930c0a0624012847d0522091415981e5012a0dcc0fd8079023a04241c68237070259c413087390eb901e68c0814506564bec90a80792239020e00784af01d608ac07080e30c0a06242cb84ad006615bc2b4857502be059430a819b0cd617643108ab701da01a443d81e1010503ae007822d046a1a1c12b80f5092e11b434981d301c6038413f800701d6072412181c5022a18bc00784af004a12b424b803315d639fc4f98ee116e23754131834b00620c4405a8bd8838b003c25681d3092e08b411a846d0392090c25780070bfe1a4c35e862f006611f410286232cca293c1b281c4848747d418285fd268507160128aeb13e628647708b7107020eac8ec911b1d2245fa075c00f01c609fc00380e1092e08b411a846d0bfe00cc21580eb0566184c1c8858d0492090c824908304b60712124d20d22b209240e24243851a45c412181c4851b10ac12d8079221a071600784af095a071416a877284ff003c25684af0f950876a08803084031b5494141cda23a4bdc97a8af325e506be19c8e8a832f0874018418b8a82022c207411d823a121c248805f11f90476018811d0696062c47e87150f3e1d8a0c5c57f0aa21bca08ec031023a017c4bf85270b62240431d80d90c32205c5a6411d8ef622144478383109d043e01287cb06e60c22039c34b2d6d017e018834b191e197c61082ed0b4100460188c53041655a4091886528a204ec328880c801f00442cb8455083e003c15386e88027314c1058123016a310c4e480131901013657d92a48043463c997912b265212f4992401f8c3a08043354011801e00443408049045a095c00782a700221b0c0b28047031658941e34011855a115a007c05f00420b3c012800f060e00440cb86c30b7e007a007c05f00420094183800f009208ac08e400f8d7a008424c8b0d00be08b400f817b024e06bc35e842b001e0064026810f00fe03941de9699040a0c44039410f80be08b400f86bd02f6009418386c304fe043c0108127048a105433583db0c4654240e684c90a6e01720e6c019001e0f1c16b837507c60a340e6884b10624ea2122ca3f0c3e19a2010c59702d2008433c815f0092126207cc07f1619018e15c82bb0981017e0bd805f160e10843e5405d80ba018c07240ef89da12ea06dd33b25261c0c99b405f82f6012411a80fb0589007e0bd82cb059a00942f686bd0b2e0c1c08785ff04fe0b44115825701ea059406d83a507760edc22484070806039400f854b15b603e402f888d13cd036e0bd82cb059a009418385ff04fe0b4412b822b021e17b435e8597085611540cb856b0d22091426380ef01ca0e4406d884b009a139416ac025071a02d477d40ef8102021c1fe840b004e03c407783e32c1234241ba424585a2165c22a8691032e0b2c1668025060e09fc12b822b0bda1af404682450bbe036cb4c8a4f07aa0814282840e85a308b40248679023b3b4408e829103410b3616682cf872a1ca2166c71b055a1afa165c17b02720b2c093421b843600c2165c6c5058b0e543e540ed8d7a165c076854c85771c0c97242b98d464ba2158c3d901a211d2153c4af08420e54156418b8066165c35e82a70cf211540cb8ed102ca15ac3ff861d05b600fc0c542a7855a1a0401982a7127a1ba437286a501ba0a22153c2b102be0a9a158c405006650ec024822d01ca1ba40688b08855b012411a42a7809200cc56d86a50dd106860d08030853f011c2df428786464ae213fc5970d6226aa13bd633006109d63e594590f4d09be0b187da84db1cac01242518af20092093c72b024d0936409848b12d5091604680e4847f1824301813884271824109422986961712111c681142908867c08f0103d239ca105c4d91781074e0e98277093a012411682350066052410587e90fc61824057821301ce195c74542138992583c12c420b83a600cc02482770292082c07083ff08020dcc12981ca84171664a488d5083d7449c1be910c83b747541be91dc83a701244b98235045a182434380bb0782004402385931aa208a20e5d1e12256463c99786ad216d06d602483c10d6e08d20a4c2350c12069a096c5bd0bc21c0c37d9312824f282c012410fa0163e4437d901e810700c40a4820a80cb00943e586e90de1012609680652ae2184402480bb01060194ab8812d021e1844024818912ce049c4d740838312020c4c994de825b0194126812c832316240184109821248fa096c0652ae2184402480bb09e612d40cd80e709fa06241d289670d1604544b887411aa226bc0bd8081025a204c4b581b501ca018c15c8190836b) (ReplayFast.packedGroup 6 0x5cc0bd821517521f0c02f842d02b20d9c40b8ea110c609c44578333041e08c424c81450341085607487c300be05ec216817304a612f40eb82350462083c10a8159066622c4821952d2b8202fc1cf813f01c9085600781d7000230240cd8b39047201c45e040e98f86017c21681730afe107c1298215078e12f4293894f10ee097c3a08f0b0b3a2cbc0748bbe897b1d4c2254215885a0f1c1298daf042a10aa216c1d30092128a215c00f173508561298093223a4bcc7e4842d0429107e02f817305de014c0ac836728ae2eca177c41f06b204f61778b3b0a5604f4258869305da08d40cd8bc285df1f0c41785290d2612c411a82ef05e2066c597441f8f861f54391882f21721a4c3a085e3046a0124549405f82f605cc02f834b00f20f1e129868d03f336bc4074079801e0d2c3e187d5083e266438a83c7001a056440b865510c616742748079112e01f447e845b004a01c41d380932159017e007817b02e607e4117800f12de22142ce96c900bd0d8e007822f86121db20fcc00f02f605cc255822f095a15f40fc830907c60d8c0cd8a410b5a240448680d9118e10ac61484af86b21fb45e3442b80a650945d941f982e605ec25584ad0afa0d640fc8c2b00a605645d88103820653220fcc3590b3a13a42578b3d0856306412f82ed03f112be257890101b250945da44af8a9e522a256c00f095a2e64606952d00a60364716890109d229b2256c00f0612275a255c00f09560ecc1848870895712ac1848324895720cc35981032a59129e9159221087243da251c27301c9126e2cc86e28933112c0eb8230889f4b3422792d2849b003c126414d829a0c5a24bc173095512260a6810a881b483c8bd92651ec64b4218cc0490632104c0cd850f0a121b4218cc0490e5e038c07742758b661eacad4426f8a76103202fc31900bd079637781e480230c64008401f8dde007a0d0c319034106d63778274806309bc0184025836a00920a4c6ef0291063e18c818e805b00b401244878dde1482236c6ef0cd511ae377894a88d313ac01844618ae600921b6c36d0061116e24d802482a71bbc0a943fb86320fea074c31901d105fe0bf8030803b0c64377801c88af138c01844558a720092229c6a7006111463779664882b1bbc20a444d8a6600c2225c58b0049112618c88a6888f00943cd8030888b1a7c0184349869200c2161c2c30061110e01887bb004910f6377846a83cf079c012407b80f600c2215c3190c310a3e147803088430c64a47441f8632197a0d3c6ef034d0cf619e803087cb1bbc1f244178dde28ca01cc6ef0071067e0cf8024857f0afc01841d783ae0092207c4c30061102e30d802485af0b5c01843bf8dde0efa092c1250061101e37784f4880b1bbc2ea440386321562200ca6500610ec61d88030852b0a5401843ffa7ba00c21e2c6ef07890ff63cb802487f31a5c018412b825600c21fbc54700490fbe5098030817b1bbc05e43e394f200921f0cabd00610c4e189803087b3273401843d58d760092129c31904a50f1e18c89f6850b0a1401843bd944a00c21ddc4d500610ede48c8030875f227c018422f804a0c6411743ab8dde131a163c6ef058d0e8e377874287370c6445e438d8dde0e321cac3191d1509a6377826887071dbc018437f8fe200c21b9c6ef1ebd0d5e1d18030869f3a14018434799ba00921a2cb5700610d0637793ea86771bbc4fa42af86320aba19ccb1300610cde18c8ec286571bbca004327900e00c218ec33900610c6e18c9634861b1bbc6bd4309898a0092182cc4f00610be6b9b803085ef257401842e18dde283a16ac9db00610b464f38030859f00944e98030859b180401842cb8dde54ba162cd5100610aeeb5d803085731bbc3e242b386321a42153c6ef0ba10a363778f8c8507114c012416382c600c2140d637006109fea25803084f71bbc3644257882e00c2125c98b0061092618c86ea848b1f4401842438f9e00c211bc7cd0061088619d8030841b1aac01242098e3e0092102c71300490786388802483b31c3c01241c98dc200920e2c64d004906fe3248024835f1bbc37341898e5200920afc6b70049051638d8024823b0d1c018410f82be00c2084c283006103ee19b803081d709ec01840d78dde1f2a05ac6ef0f4d024e18c837280cb0a04018404ba07645941f691688067068c02540138b6a0ee2007c00f012603ea007c00f016a08d403280e101c6004c25680330772072a019c00f016a038c0098033041222d41064033801e02d411a86b1045a095c0b980e3002600cc07581df125e19c41608945037e035c11040eb86e6003c05a8235045a03ac22381d30b2e038c00984af004a12b424b803306761f2c1938d8d035e27cc16a8f8e81d7003c25784970dd102d605a800f03a6038c00984af004a12b424b80330dd21f2c6c689f301d64a5484183ed254903ae00784af095a066c16a40b580ca003c2568497095e00c437487cb14660dcc087928b069613d2041c24b25ed01a658e846700d215241ed95470bcd019600785970026125c25784ad0106024c1aa80650f9628cc129822b12321182049c00f03a62a3c362829d0125020e00781d301c6004c24b84af006612b421580fb045a02d449786e9010502d601294e50f96172c041c0250f9636344f981db003607aa03cc861139236bc4064013801e)) (q (ReplayFast.packedGroup 6 0x19b4040808701e500ce00780eb04fa0374071806b01ce05cc07a8167007e2c340fd8f1105ba020416f8355069e46741c48d6d1e821d345ae402581f2102a00bc1a1002209dc07380e90d7a043c0b9802d0b4e005c11580250b3a00cc0728055038a061c1de825709960f7408482d513460fe402e8b0880ab13dc566969900c22c240e38765050500ce01280170456161c07081d3041208141fe8d8d0b2213dc04d4025801e005c11580110436068435e802d004a11f409f858701c2074c104820507fa59c45638d8d0b2224344638055013609f416b81110065026e1ba81cb17ce0d7c12e8cfa80ab1644008821b034204ec13b80e701d21af4087809b077a095c168810907fe059c1aa8375019a3c7449781dd05be015424a8388813705cc0088ca301360c5c1f782a502222c344e881bb2e59026e0608401092d009600780170456004410d81a1027609dc07380e90d7a043c07280250886051404d956f06d6059c58480d1158e11643fd82d08137003c016801104ee27142d381730d7a03a40128443148216b448288ff002e08ac0728afd028a0e44797862f034204ec16f83170552026c12883bd064e1d042788c98813719b41268ca3039d009607280170456004401685a702e604ec13b809b004a0ad4225841106fa11ec05582ff06e902ae18b82c10fde24bc12681c0804b003c13b83a5004a5ce4a0689550eca116c14183ef0bee0a943a0860f1911026e00780e50342026c0129739281a255422d8f1c81370ad42258411070200a404d8136802f004408780170ac20b3204dc3e90cc5005e007822d0336068c024802d002209dc4e281a10b4e05cc09d80e90d7a043c16283b7052e0a74082813101720d241aa857106ea0aa41238787006202fc07082cf028e005c04d82d92bca0464337852703ae16b448080d902e205b47b080ab08221fbc1c0812f0f7d05b600786bd08860514797819f07021d2c179409b9d7a026a0a3d69703f500c63c380b1006206f40fd402d82f6308c007802d0ed904ee08783d506725ae414e83e282070344586402d805a04fc00886bd01d2068451f8445037e072414183d70eca109c23c816f0c5900b6007817300f2004407384e9027615842b682450d7a0af40888fef02da03740a3802d069e0684230823104ae040c221813c805b03ac1848305005a08720a3c00f02760af403c817309d2004412281110ac215c41218fef02da051c1ba80dd01c61af42b680e70342095c51f83c9037e03bc0fc802102061ebc3d1844d03360cf415041f98d7a039c402805d1442025a0d0c15f162d05b6007859d0206161c2768753097a0a241e486ed047d04ee274813b002203a417c8443021e057c1b6813d02e601e47f782cd0436040c2ce8461010a01fc1ba83af004d04f6007858709da03bc29682888277004407484e9021e05cc03c8235033601240d28fef06da040c2c380ee820738e400781031a422d8462187d31a5d040e00780c7175a11fc71540e9832e083411840d5801e040c4cc407982f65ada039c4c90b4a033c29e405f81ea04ec03580e4802305ec0b9801101d2017c25580d51109017e007801102f605cc03c805f17560c245d4405f80f201cc0b9817b0d7a0044074805f00d654b408d8fcf10ca514406a8e5309d23904292814105da0b8c64784611b0503560bd836280f301cc0b9817b002203a403c952d01b224048d684ac80f301cc0298173002208e41848bb280e705cc59f817302f6004407481a109560d6402f852b095a15f42d6890d118e01cc12f8a3680e714ac2be85ad121a231c4818647120a1af4039830907c6066c2578c9880e701ac5e2808d010a01fc0cd848b1326589460c83a710060b7c5544011801e017c071806b0d7a05ec0b987c300f201cc008871518122ce41a583590b0a035446093650fc21a4c11a819b1782097c87f843524e9035638a838507160d741788bc117ca118460f401180e605cc06a8901285e22b400840d5adb65acc9b4852b06622cea008c07302e605ec02f806b01c601e4462895f04a600441a5868c802315fc3e187d505de1f843ef86930e8208d41188049041e3c2c196827101aa0e141c382df04be066c1518b2f011e03d4295801101260b4a06ac00f009226940cd809307f6023c17f82d280e705cc0bd805f00d601e43e180dd02b20d9c039816d116203541a581f880e72eb43e1952d10c622bc03980d48207003432a40d586ce0564199820f045a08f424f80d480f3003c35e813d00f22d843b184490696524c17682e31886118467b407982b2040a02fc17b02e6017c0748079027b2f541298b310d6a233c5e5834b0a561af425882ed027a11845db4079801e05cc0bd805f01d208546908b6100f21d8c00694931a720bb42ce8c42842b05640b9817b00be03a4081c25328ae2d92074c00f17ba056412980e916c634940818d3a81d3003c184859f00a6351202fc00f02f610b402f80e9045e0d9c10a8239102e036445f8901073e22144b7838b097a16743fb439f801e0d9c40b80d91202014c2a791ad138a13a4716423982e62ed2117c0e900be05ec0b981a109560d642168c2b042b0f540008093223a4bcc21c85ba8343003c1178c2081d3003c0bd842d02e61f5407482151752068438a8c09183e16141788c9d11824d94a038741152618c20d0c00f01d2) (q (ReplayFast.packedGroup 6 0x420a0c6f5002104fe34c8010827b003c3de80108277003c6074137801e26f209ac00f172904c60078e26825f003c715412b801e388a090c00f181104660078d7082231c04008410b8df60042084c48300210416246801081f71c0c00840f98dfa0042079c6f7002103b6247801081d3003c71040d7835e004206ac705002103363848010818318ec00840b98c6e004205ac491002102c600788708157003c718409b801e31e2047c00f18fd022e0078b3481071b64008406984c20042032c2630021018606b801080bf02d4008405d8e1a004202ac00f19e501360078d208087003c5e84015abba1d5c29f8014806716640904031801e349a016c00f1375006608782cc802f035438a4011802e1a34007802d002e05cc00c803101ca02fc008880f137a46b448080d906862a32008c011002e06ca018c011002e06cc2c3802d08fa59c448080d9027e005c4ab8aab2e3900a61b48a8c8023004400b889b005900460078029002203ac0d0801901d21af400b802d03e2111417f84bd037e149c41289c50b5a240c32380330346010c0b9810f04fa114c16681910ae20af401880f501c255f4167804c8087005c474403383be3cb442e4029801e00440d080e90d7a005c0168049046a226c2218445104a0f0409e401980220064014804302e603740718017005a169c19280eb04fa057c07486bd088600cc11586b905ad010e0148017005a169c17f83248053003c0b9801902be038c00880e90d7a005c01683750052404c425804303ce0c5c221844509d2258c3a7813d091611744d2404384560a041db813080531af4008807f010a00a40cd822d0436009c586846880530dd435e81fd045a086c0138065161a0ec200cc173001e010c01482350092084406e80e30d7a005c01685a700222a8c04b801905623c443b281c9053a0ce402a87ef13ba0eca02ac0e90d7a06842224043805208d402481730336005c016804d008624147384043801e00b400b804d0afa149c06e80e300d6235ca288055123a245c48a885902360e844b6805f1d62010c4b440558b864674369862f02690136007883d134a1dd44d380c7079500a600882310436084411a80dd01c601ac35e8017005a022c040808d02c6009c0268029011e09f40078055035626943ba89a7018e454a02ac57d0b5e240406c88e300aa017448b886115561dca02ec5af120203649c9867f123a2aac39640558e161d7448980c7104e589a026c081002208c410d821101ba038c35e84a90abe1532014c00f00d6005c01685a7002227b44de857d0902247448a8301074203d4173812b122500960688116802f003c00880e904ee068400b8ad7046a0f24012804d00520174223830306ea11ea014c00f009a009400b82350336004413b81a115ae0f2401685a702e604ec2c380e100aa08d4074844706060dd4041817900420e048bd80292222113c5a5405d802e013411a819b002200b42d381730276015608584970fde0c0c1ba92d4809b009400880170462086c11a819b15ae068401685a7027603a435e827d0776114c01387ef009a04fc2c380e100aa1e1c0de806880ab367c336821e809b03941a3818901a21bb2012c00f002e08d40cd801104ee068456b83c9046200b44e280e90d7a05cc2d380e3011e00941de844504ae042452083ff0b5a0d5448688c7009a0eec3c28467064d013600780e300d605cc2d38489092e04cc1c4869d1026097c1d08bd0804b03740718017046a004456b8231005a169c0b9813b068e1fbc007819b011e09dc0d083c901d21af422380ef012e0064229837500420c0c0e6840d07020802010c29705160ec200bc00f0342004401685a702e604ec13b80e90d7a005c07180dd0a5a0094019822b00aa09b402e83f70c4a136c03080ef009a0df4010822101f60dd41618ed480c3003c00b80e3005a169c06e802500aa00440b986bd01d204ec0d0803304da01741fb84db0456086c0e48ac704ee14b44e28ca300c200841be81db03d645c404ac4ff1d21018600780e300d6039c008810f02e600b42d3822101f60a9415080f502ce2c3416f8d6d0aee020434e848b20110176115821b00d609dc37683bd088a095c08483ff06ea09f43c2832705860174530803f0f15017600787410b4e29044e282df05361d9423a83d100ba16b4482945111fe0e840a0954d1851017634e898d0f1d01560078011005a169c0b9801701c6037401280330456086c13b852d00d627140d0813b01d21af43f7844501de149c2d6890528a20154042803f0eca07cc14180fb01d6404c0308c5300ba0b8c5a7406192c61d3c2428be706be35d202ecc531ece2d3a02ac05500b62c34013806503e501562ec8a2108aa0f6c04b4033801e09dc29681a10276039c07486bd021e08b40d1819b006605440f087ef08ae0b34077856d012e056c02d8e2e806709b411681a303421af40878457059a0fdc31285610ae20af404a83b701620a5c0768020804b005c0d0801104ee039c07486bd021e05cc01685a7088605140ec802515da068c0cd8457059a094430f856d07ba056a012c0110d7a00b42d3813b04ee08b410d80250066053424b837502fa4b52019c00f0d7a004413b802d0b4e05cc09d822d0436009477689c5148216b448688c7120a235c31781a101d203ac4d18033057a0a941d882c31946) (ReplayFast.packedGroup 6 0x21d441b8e9102be44dc0e9912f007a038c11390328007000c071800303a6012c02b81e30be2057c31780e1001600142c885b500260fb452e90d710e6227445c809d0492460c1a887d500c1004e001800501c2074c025862f0b2208ac07d80b900ae078c2f890252082411c4df887300364f4c1d387550faa004a002c04b02be015c0f1800303a6038400585f1093a5ab40169025207e40e44df8035113a21cc04e8005117207440328249069900b62f88a5d005e21d441b814b00ee0144868400b8c5e41148c98d8f21b6142c16440038096015c0f185f102be1a1c079862f0006039401f89bf006a21d441b800b02960b6c74380af2185002e025815f01ca1a1c079862f001639340168101058500b60698e868017012c02b815f01ca00fc4df887310a217c40f1889d001600d434380f30c5e07c4304802d058e04f402384d1020203fc8d9403f8d0e03cc3178ebb226e02bc04c40038096015c115868701e60634170803f00fe023404280dd0172078c2f8869321b2466c8c889bf113a03ec4398875013a002c052919927a6210c013899d0006451447080f10ea21ccc8ba403f8d0e0b84025805703c617c4115869301e603740bd81731dce43648cd8ee5232226fc44e80fb10da21cc43a809d000a002c05280a12332503c9e98843133a000c8a28437007e02a405c809707be0fac470805b0ea21d548a987c10e621f54a7596530246082a054c18d01022c3202bc68700ae0b84025815f045603cc07c91ed21ce478c11c91c103d202a48a541e981ba015a0e1c1fb063a1fa409e40f981c6015a06fc3a70ea1015e025815f0456015c06f81d31602038411c817b05a2117c07c83ed206e409c25c905081f346fc87284b92291037e02b804b02be08ac34380f320ae039478791ed07da040416e91e280af012c0af822b0d0e03cc317805701ca3c3c8f682db015f040416e4057809608ac0e9849d01c2076402b40a9806e234c617405782be479482d914d21d200dc0f7830a809708ac079804b239a074c8e5805720a60fb424e80af01c2074c8e5905307da070c8ea80fb23a643847808f03228e242441f93bb102a469c05481672cad02a68ea87e30771015e025822b01e6038c8e6404b809603cc882805701c640a202bc04b01e644140e9910307da07a4506804f01c2434a025c22b0d0e03cc3178057009649d4208907b0c12297409e88730faa22e42518350809702a402b81d3013e037c02580e122c9037e0f480de8097027c002862f00ae074c07c80e1009503e650680df81c240ea02bc22b00ae03ec93f822b00ae0a8c3ea868705c203cc054809d013e03e439b8873117210841a840a98be236b202bc5f11d2203cc34382e101f217c402b80e322cd015e01a822b031a037c054929d0ec236b4436800b10a6015a07dc7e70545015e02b899d235600fc01380f124b21ccc139827881f34a3406f916481e703ec13780f90d0e08ac07982e12206472c2f88e9101ba4592079c0f904561a1c07d80f308fa18bc20881f10c1204f407281012216474484082ad85920014367410182e20cdc0fc810081f303ec13780f9055a4a42137c26f01f203ec2f783e7076a4422137c3e70bde03ec07983b5221603ec11585ef07ce0b9c1d2847d0c5e09bc17242e7a21a475401a839285cb1a1c161c1fb027909be17282c304de13b402f42e587a60f449cb42e1854a0b76304813c82973a6444e4015802a14d429f814a837718240dd81870b5109d693482e524e9004613a801085b32dc400841e583ca004200fc01f0021018e031801081b7036c00841b5836a0042109c3970021003e0078212845308a40084149801e052400842d7860e004216ac48700210b4e23680108177003c05d42d18022003c235412d825a00420a9c00f02a600420dbc1b700210b3e3638010803b007400842cb801e0f0a163c00f07810b0e00787588573114400842b5882a0042153c00f09690a96007887885470044007843c85431d14008429d896e00420d3c011001e069a146c00f07ca0042144c417002100e600780390021047e08f801084830904008428386f20042140c011001e0efa13ec7fd002109ee007869c84e3101c008426d8022003c2024269801e5c12132c00f1091098e1e2801084c3295c008425f8b62004205ec0bd0021097647380108287050c0084257801e25ba129c00f0ed90946007896a849b003c5d4424787560042121c2c7002108fe39f8010847b27cc008423987460042117caeb002108861c68010843f09a4008421d95ce004210ad1bd00210846008800f06e5083677d8010841332c400842059cfe0042100c341002107ee19d801083f35a9400841f396a600420f8c00f10bd07ae00789d683cf0044007832a83c30fc400841df801e50320eecd790021076e007830d00210766b518010815f003c05741d7801e10a20e7c011001e0b820e6c00f2e710726b808010838f004400782ca838b5a7400841bf801e25c20dec00f131d06ee15c80108367003c1538010835f003c14680108357177400841a3905600420d0c86b0021067e79080108323003cb364189a9b600420c3c011001e5b1a0bcc00f2c1d05c6007847082df1ddc008416d84f6004207ec00f01f9058e36b801082bf1be4008415b8c7200420a8c00f137105361328010828f003c6b941458dfe)))) (q (q (ReplayFast.packedGroup 6 0x427c53b92e70e8203b421982ad04ca3e5472a4029a23610c401492e680674b2c115812524820c8c959829305225662014c5fd1d2203848bf4023ae923ba401982691f65005e009801704ae3ecc07681d325cd005e009801723b2095c88d80ed25ce074c07080e325be36ec8bf80218bfa22da00bc1a50336061c0e781aa80271f5409f87ef0042004c00b80291f8e3f1496592ed0696071c011810f223609dc71f81af14ee073496f8f9908620e9c0b3805725ce4ffc2ff849d01ae06aa011c7d50042004c00b80290fde04fc97692cb069600f47e28fc70336016c0ed85ff048a1a1408780570046298202dc7d50042004c01487ef027e4bb401e92eb01720234211403d8fde073c975815b04a100a6014801700261f5460f8173049a087417182ed1b0232340cd82a307c100a600b801305e200340b98b38802f005c009c01303e6004c0768585007a05cc3fc84628027004c6be8661005200f46a24029807a004c13089030c8e161402d80291b1605cc13b8bb31482392c176837f193100a609f80ed04c2241c49b8065019a058c02e8361121a231c481936511be240406c858529d200a40b085550aae055c0aa80c3087611043ee8399006e17e4059883f123624fc40d86430b92037a01ec16b00272f7461480210faa1fbc03b813f01da16142d58907126e024401087d50fde001443080130da60354317842280271f543f780ed000a04fc2c285ab120e24dc04888610042004c00f84230106071c01e409180d2056c02e40839206237c48088e3093a245420d80830342110421290cc80ef161407685ab120e24dc294813f00ca050c02e86d30c5e06ac178805382e62cfa010c585027e1f5416f80530042019403b825301da05ac2d5890d120e231c49b805d02b60e245e382fb02f901de12980530faa008416f8c2900b701941b0805a80a71f543f78077002e025c01782df0cc223a42c280ed0b56241447f82a10e92148c98f877901224b0402980eb0e15025e3ea802f152606fc0a440778faa00bc2c28077012e005c076809d0132224ca3787f881331f5403b8097013a005c076802f0b0a0264383895302e6239204ec0170f8602743a4825c813b161432a80ed02e61fe204bc7d500ee00bc04b809d0e92118a04ec7d5005e01dc23187710133161416f868b0b2604542798105002e16ac0b78904812f1f0c2c2813f0fba257ca17876301da54d4ae885ab0a3a1a2c449407785be0a0c010c06100420d2c11481f300ee36141bb92fc80ef018417f82fb039e4c54648815b1ca9008669e813f01da01dc0b9806106060dd499480212662282450881a70bfe072a03bc2ff17ba05ac6a2405b81da220a023c0470595015e0b2816703cd014606d815f266900fe24e85a8807b17fc15c402f85320a8a016c607027900ae2ff8681030e18742cc846f08ca0ae200fc231046a01243d889dd003e09f489993410c0a05049a1814f042e3a8c8ca87c708be127404f8909009e079441d81f7108e1444253401f846a01247d789dd0f6208c435e801f227e05140a0813f227a4504302861d0c6a126c751849d074e079415c81ff1f660d941c08880803f08d402487f513ba1ec401b84391546038407191a30f8e2424027883f10fa20d400f9359107207bc03b401fa036181400f82472455007e0ea80c90b8207949af4013800a039489d90c7253e00ac009801f23e208b40018687269a076c3ea802d267209cc15d80fd04fd00b61a9930e803f431c024822b24a6028c33d883f107621f49e481b1055648949a98a4303820b6a009d29f26a208c416b814504c64d32002c0e30026001411a8299009217cc26989dd0161004e071913b000a03748cd800b269a064499c80371a5620fc41d93b52792004c11596df23e1004e94f913b045a494c11d890f05161e62005c62f0006049c1168681052e0a64acc8280800b4a7c89d8005046a0b5c9a88049028a4ce49a680cb0c0a007a002c6bd000a03748cd4005a5ce44ec00291f113e25c42002d13b013e4a7c024822b0c164ce49298d2b047620ec42193c9112a0aac487826726a61e640f6818705264d342378c9e800703cc025815f00ae17c40f18003116e001489d914103a644cc0c0886d281e166c11c90f6800b000c02b804b01e6001400981d30015004e079822b0096015c00180fb000a17c40f188b722721cec436940f0b36004a005c22b01f600bc016821b00ae17c402581e3000622dc34381d703f208e401e818110da21bca0788910b36002c74e81c321e100f60f1913121e60cfc39d402f80ae17c402581e3000622dc0af80f3224a44840e9911f030221b4a07859b21de5ab424e83ed01c640b2016c0570be2012c0f18003116e057c079803d005e4494890912703a6447c0c0886d281e166c016403d80ae17c402581e3000622dc11582a30fca1fac07d8ecb1d9a100a017c0570be2012c0f18003116e08ac317803d05be0e04b008195005e1f54439891f036622ac17a82a9063500f601e80570be2012c0f18003116e03cc39d8005005e21b4437911b281e22442cd800b21ee44ac160839a807b015c2f8804b03c6000c45b9143005f000c025805703c617c40798e91032a21b4a07859b000a004c016c1d9049207e415984a1048601840568e9d0fc61fa42bb4013847243d2005c37d125900160f185f1032a) (q (ReplayFast.packedGroup 6 0x140828235045a1a1c00181db04e24a5a015c001046a08b4001803d006a00ac02d801b046a1b04082822d00060394152801923d244d404a91968057006c0028001046a08b4001803d006a00ac3f18599020a1a4c35e805b01ca01ac042807f135e01a436980d5126a24ec06c88db07ea23ac01840698b4a01cc9d084790a2a009c07883d70d41016e0688a2b16120aea015c01b020a08d435e934d1dae09fc015827308ed00d600d8005020a08d434986bd0e8203ec1518677261e4a7c89d934d061e05341c0803500564b9c9a987a9130e0ad491282030326431a01ec6bd007a03942548081010e157c02ac4270a99010e11a86bd00c20b544be80ef00bd00f60008009046a08b434386bd01ba033c068827305b6043c0ed8b0d2d71003e410801a801308d411686870d7a169400782e10376039406780d100aa045c0ef40018092004c002801b00021af42d28259057a1d941588009007e12a406e812905b613b4302821f033a0bf41388011030e1ec2004c005003605ec6be80010eca0ac415e82590d7a1694082819b00860aec17e80410012039405f88a510ce036449b890104c20884946910507da00f2021c01b000a004c082805b074e010c0a68c971d62321a021c01b0026041494f91050fde010c758860b038e321c0db8e4080b7004c00282712519011600d8005020a0534060929680331dac1694001800a006c022806902ca0a5c00c8111021600041be8381026601c421892cd00b64b72038d11100b64462000c005003605940bd800102ee08ac030805b07b20d6c97984312239006600d8045052e01dc038801880ef398c00d4071800a006c022810502ca1af41bd807722064a0421a8071252101de002801b06f6011408281650d7a10bc2189109220201c602d829d02ea109c0814069800a006c1b7829700d20e040864069948a006a022c01b000a011494f836f07020a5c9734045806608ac305817b02ce059402286bd0b4a01a403880610fc601cc2bb8427020611e478883d701e2024c12540738a12277a038c061000a08ac1ec835b25ea491c148828680d300142d2816502ce00cc034822b0c16061c02d83d900e20d6c97a4071800a0df41c08297259d016e30581870456016a034c0050456182c7be81e7052e09d402dc09305220d5a019c05b000a006c0198381052e04ca019c0330001016e021910480ab166415e8403057500f621c805c8063086c2a6401382f6004a00cd273086243fa009c0130faa0a22009c7d500c2001402387d5002604f4341834b038e06cc1de8018802700c400d8013008e17fc30384928063006c002834b027e1f541ba83032662071c0d9810f070644ac2f485ff0c164cbc8f080031b5a028c924400582f65adc0b9801b01da15f400280312e3900ce00d912108724bfa018c80f12a61a32017c261003500a6127825b22b5005600d80c70345001603c801b007a1a4c2d380ed0066005401880551d6223a4ae88907126e016c03880610f2a00bc2e78683032e0d24002862f081212cc02e884b00d200a40d38957052618cc3be831513350016030803309da0012017c01b0b4e018401984ed01da076c002c005005d01c600a82ba80b70154019803109da00f408784bb00b608dc36086af06d9016e00d85a701da005401980551d6223a4018803d00c246d499c84d726aa00b4340868526a616a411e4055803600c400a803d0d26169c076810f074a074c02a88e92ba20aec48181bb11be0bac4ab405583a6182400780330b2651640da900b03cd00c600d801501da169c087805503a658740184055803615f42d38d611206237c00a803d0d2603b40198eb111d255f410482bb074e0184983843b083a0d341c78328802b006c01e810f006603d40b3805504c216944818647002a06a447485372dee084408980bb2ce9005600d868d01ea15f40b9880f060201ac02a87a5007a00cc276849d025200540dd40558036255c34682611202238c0e2971c807b00f42d3804d80c2011e00f801a8087006c7e19298807b0c4c019c01b0cc235f4346401589da0aec2cc867d025214d400a879d02f201cc072403180920b1c02385cd0c06182430682bd046612940b68061042500be2098d93005e1d1a014c01b09da127409481bb0311006e09b817b025e006c055813b007a00a42c79425016a0364062890126d204aa014c59902fe051c15f81ea804703d415d401b827600c401e813702f600a413b812b0a4a046c00d814d05da00cc02696b10046072411f8a5f01ea22fc07480710eca036424e832f017e12a2019c03d026e006c176814d006200a413b812b0a4a046c135855b06c2015200dc031026e05ec01e802904ee04ac00d8c53013605440c1401b82f61f540cd8235034e08b40e380030bfe4d1c18887ef227a006c8f94031826e00f40148277025600cc01882e900ca0d844818a230c8e103c047403d82e610aa019c17b025d00a6019813702e600f40bd812105d224344638028807b022c019c173026e0d2c01e80430f1200cc08f949305da05ec04d403d807a010e021817b04f5010e09b835b1b5e597c0bd8130807b056409b835b06961f0c01994c910c6066c4578333041e08b2019c1370f12047c0bd8134805307740214023826e013408c8065079d005e00b97490046446c01991d900524b7c152826903a6) (ReplayFast.packedGroup 6 0x2f4004401180120044142805e80230024142800900160bdc349827f0e820aec07a810f046e003400880131caa14ac12f80030599004e00680911846002c031806b186213ec34d4011803e2f740488d39129a5894698400d88fa00f402080011822003471a400f80a20194040400b80a605cc5b28011021e589400480110016003c000849d00f605cc5d340118012003c000849d03a6002c0b9802f121a231c04382df003e00940de8093174e01dc940400f801605cc0578b9e801705cc0bd8bac801305ec00480e300c2004c00481d3001601ac01380471d2e1a4c0cf4009801200440008009004e0064050809880170044004c0090d26002a004c009001705ec02640098012007c0bd8015004e00c42d2800103a6002c0568173141200b4116828d0c161a0433280571d6200cc03b916524660954949400b803e009c01f806b1ac2241c49b80cd033e002400a80310da6007c025800103a616940e3817b004e05cc50480e3045a0a3474b86650052182c11187ef056e015c281815300cd00260bd8027007e003c0358d61120e24dc01a800b0d2602e4004400b800205ec0078027003e074c0b9802b000a002c5048035005a089201ac17b004e003c0b9802b000a2a8c005402782f6004c0b9804d0d26006c06080370c5e017449a893b01b250bc017800f006a009c08d809b002100de026803b03a60384071802d045a0a3434080390c16012401b8ea721a6440c81490f900ae029c1cc8545009e061402c90dd110e4eec41a881b0d9603dc03a403780760384071804d03a600b41468681009208b401b917122da40ec8ad87ef14a213b418c914e806f013401d81d301c2038c016828d0d02027c01b883b27920164030923880b319cc4998c351d3608649048a71035a4a1a01bc09f121202cc01b9078809348dc8b4910720fa02dc951402d8d0e08ac02581db005a45a48838095239d00ee026801b01824a7c3f7803b0d0e012c0ed929680771e247bf8f7d038e09b411680490c164a3402b805923560a4c01d929c818300f40208034803712740004017802e006a002c2cf0009007600e8004817f289c002407b80f6006a05dc58f000902e61208004816b0c3c0024013800a004c13840b194ce0012057c01b09de0012056c01304ad02ae181800481533fbc00240a5842a0012051c209003501f603e801a8143004c102409d93ca006a04dc617000902662e1801a812f078400d40919afa006a047d425000900ee009803a81172afc002408783920012006c00d003502160d4801a8107263400d40819fae001203cd57d003501de1d3801a80e7107400d40718b02006a035c57d003501a61c0800480cb0bb4002406385e2001202dc2e3000901561be800480a30534002404586b60012021c43b00350106084801a807f041400d403d81da006a01ac0131c6d00ce0098e408063004c71e402b80262cf2013c013175500961b08004803f01940024019802634b2008c0131a75003e0098c208017004c5e240098026304a000c01b00260014005817b000200640078c2101da08d41168009034e000c00885ff011a4a5c0a68bc4801f001400c86bd001605ec00085990012007c0468081010e03744d784a901ea109c08b802701e2010c0078ed7029a1d045e0894d177d007e00c8235045a1af407280cf01a228ac58682ba80331af400580190b320a9c00f80e505b604a406780d10c0a13b45868765135e00fc0ce8200803f166400580410102037402a84a88033006c0098005001605ec1e88001184215f4024818b167a0044035808d01ba2f1425482ed087e1d92008c01b00260014005800102f6308407682db02520044138929e8017006c0098005020a00640058139046208d4024801f0822063c01982bb04e1007e000800b046a00640228041004a166400f402580360414005823500921af40198765056226ba00fc01303362f12005c01b00320004082802b0016007c01282c7007a014401880fb0069014600d8045020a08ac028929b220a4a3491a83a9074e028c5df80b303ea20ec0cc920280a3001400d812d008a04141c08051074e03745df81fd00c500f6002801b020a0004208806520220142005c005253e4c3c9a6838100164b9a00fc005000200ac0c380190d7a16943f187e7006a012400f80cf01a205c43548027008206741068410803f006c00081050056061c3f38035045601243498019008a03947d2801f00fe0ac420c8765152603d44708bbe806b006c00c8105045a000c89a934b23d217ec02d8e91232d00ae360860b0061007e00d8681020a00640bd86bd030e166400f82d50bce0f5c01a8474803f039435e802b003e08b2015c00500062364984929706fa4c9a00fc041052226ba00cc019127a006c00c82310fe6007a00cc019004b1af4015810702263c4406780248057164c03986bd0b4a0af43b28169058a0ac423989930a06580c20140198026001401e8073003200ac35e85a5058e01a415e8765056211dc06e82712b620bf2034c005007a01940bd800101ea006c5ea957d17a500f600d817b020a00ac000929f220a017c00d8105253e18bc3d587a1007a53cc14f8f7a807b006c08282c7251a0e9c21c82d9182d006601586bd05a600640f283d7019e03442398035961a1d92015c5ff0c0a08d2000c001007a00ac018c01b0026))) (q (ReplayFast.packedGroup 4 0x24017852b120a5144008801d0046022a008c009001600f4006800100220aec07a80ab11de02fc00f8bca8023001400082af0032314c003c311000d0036005800500020b7c02d806518a6001e00486bd0b32039c3b3815d0336133c551822d0d821abc3f1877f0cb64e84586807f075a0e541a24005801a00040028375001200040038237051e0a5415d400780be0004157928a800b05cc00281d300a2017c00080e1000e01a402a8017062e00242cc805f0002005c0cd801106e20ddc14d828e802344ac8c791e100424c92002c05f00024c3c1ba80b48003002c0048011002a003c0478867126e00140008c911546066c35e8693099a08b41038003045e003406a400f8016046c00740018012002c0088015011e2194a2888d710c6191c46f88af02b2011408d8001003611f429780b101c61af4009802500e201dc042809d00de03d43a082bd094a1a4c05180430aa60e740398335016620fc498806d079a0fca012c005004a321200acc23000b002c00a803d002202ec013801b000a01e40418089178d009e0058015005e24344638903007a004405d8c15004e2f1c052801906420c7c03e40278016005401e80110176305404b89ad011a00960048def154629f40dc897c8033002c01e805100ca02fa00ac00b007a004405d8c1b0027) (q (ReplayFast.packedGroup 1 0x400580051846003c0038c9080030024005800d000a000411b810f05760a540548375067209fc08e80030022007c69e4011a4ca1eb4942400b8016) (ReplayFast.packedGroup 0 0x2f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38058 : (runProg 6 (evenMask 217) (s38058,get4 s38058 0) p38058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4283 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [40, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 39] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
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
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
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
  intro h8 h16 h22 h63 h64 h70 h78 h79 h80 h87 h88 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38058 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3307,Z6646,(R u1 Z3 1)⟩,⟨Z1031,Z4545,(R Z7505 u88 88),Z1031⟩,⟨Z1876,(R Z5275 u79 79),Z1876,Z1876⟩,⟨(R u113 Z2550 113),(R (R Z5785 u63 63) u127 127),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z174,Z3506,(R Z6826 u88 88),Z174⟩,⟨(R u90 Z1286 90),(R (R (R Z4770 u8 8) u79 79) u87 87),(R Z7660 u88 88),(R u90 Z1286 90)⟩,⟨Z2051,Z5398,Z2051,Z2051⟩,⟨(R u113 Z2708 113),Z6000,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3758,(R (R Z6974 u70 70) u88 88),(R (R Z485 u14 14) u26 26)⟩,⟨Z1444,(R Z4872 u8 8),(R Z7777 u94 94),Z1444⟩,⟨(R u107 Z2227 107),(R Z5537 u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2856,(R Z6302 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4080,(R Z7137 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1636,Z5014,Z1636,Z1636⟩,⟨(R u45 Z2334 45),Z5699,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3033 107),(R Z6474 u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3324,(R Z6710 u64 64),(R u65 Z29 65)⟩,⟨(R Z1089 u87 87),(R (R Z4588 u63 63) u127 127),(R Z7551 u64 64),(R Z1089 u87 87)⟩,⟨(R u109 Z1924 109),(R Z5305 u79 79),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2604 113),Z5818,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3560,(R Z6848 u94 94),(R u1 Z199 1)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4792 u8 8),(R Z7678 u88 88),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2084,(R (R Z5426 u22 22) u87 87),Z2084,Z2084⟩,⟨(R Z2758 u22 22),(R Z6050 u70 70),(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R u43 Z530 43),Z3800,(R (R Z7003 u70 70) u94 94),(R u43 Z530 43)⟩,⟨Z1470,(R Z4896 u8 8),Z7797,Z1470⟩,⟨(R u43 Z2244 43),(R Z5561 u87 87),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2883,(R Z6356 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u90 Z924 90),(R Z4216 u79 79),Z7167,(R u90 Z924 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5042,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5720,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3089,Z6522,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3376,Z6741,(R u65 Z64 65)⟩,⟨Z1154,Z4656,(R Z7596 u64 64),Z1154⟩,⟨Z1967,(R Z5334 u87 87),Z1967,Z1967⟩,⟨Z2651,Z5855,Z2651,Z2651⟩⟩,⟨⟨Z315,Z3615,Z6870,Z315⟩,⟨Z1391,(R (R (R (R Z4812 u8 8) u22 22) u63 63) u127 127),(R Z7732 u64 64),Z1391⟩,⟨Z2101,(R Z5461 u22 22),Z2101,Z2101⟩,⟨Z2778,(R Z6084 u70 70),Z2778,Z2778⟩⟩,⟨⟨(R Z590 u16 16),Z3847,(R (R Z7035 u64 64) u70 70),(R Z590 u16 16)⟩,⟨(R Z1513 u94 94),Z4940,(R Z7829 u64 64),(R Z1513 u94 94)⟩,⟨(R u107 Z2277 107),(R (R (R Z5583 u63 63) u87 87) u127 127),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2946,(R Z6398 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z4311 u63 63) u127 127),Z7405,(R Z984 u87 87)⟩,⟨Z1778,(R Z5203 u79 79),Z1778,Z1778⟩,⟨(R u49 Z2495 49),(R (R Z5749 u63 63) u127 127),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u45 Z3111 45),Z6562,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,Z6796,(R u65 Z126 65)⟩,⟨Z1208,(R (R Z4707 u63 63) u127 127),(R (R Z7642 u64 64) u88 88),Z1208⟩,⟨Z2006,Z5371,Z2006,Z2006⟩,⟨Z2672,Z5915,Z2672,Z2672⟩⟩,⟨⟨(R u80 Z388 80),Z3675,(R (R Z6934 u70 70) u88 88),(R u80 Z388 80)⟩,⟨Z1418,(R Z4851 u8 8),Z7754,Z1418⟩,⟨Z2197,(R Z5499 u22 22),Z2197,Z2197⟩,⟨Z2819,(R Z6136 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u109 Z663 109),Z3881,(R Z7108 u88 88),(R u109 Z663 109)⟩,⟨Z1580,(R Z4974 u87 87),Z1580,Z1580⟩,⟨(R u109 Z2316 109),Z5668,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u90 Z2982 90),Z6438,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z1001,(R Z4400 u87 87),(R Z7467 u64 64),Z1001⟩,⟨Z1841,(R Z5248 u79 79),Z1841,Z1841⟩,⟨(R u113 Z2517 113),Z5768,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3182 u64 64),(R Z6594 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3312 u127 127),(R Z6670 u64 64),(R u1 Z11 1)⟩,⟨(R Z1038 u88 88),Z4554,(R Z7509 u88 88),(R Z1038 u88 88)⟩,⟨Z1882,(R Z5287 u79 79),Z1882,Z1882⟩,⟨(R u113 Z2554 113),Z5791,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z182,Z3522,Z6832,Z182⟩,⟨Z1306,(R (R Z4776 u8 8) u79 79),(R Z7665 u88 88),Z1306⟩,⟨Z2057,(R (R Z5407 u63 63) u127 127),Z2057,Z2057⟩,⟨(R u113 Z2718 113),Z6007,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3762,(R (R Z6978 u70 70) u88 88),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1449,(R Z4878 u8 8),(R Z7782 u94 94),Z1449⟩,⟨(R u107 Z2232 107),(R Z5542 u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2864 u64 64),(R Z6316 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4112,(R Z7142 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5018,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),(R (R Z5704 u63 63) u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3052,(R Z6484 u88 88),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z35,Z3328,(R (R Z6719 u70 70) u88 88),Z35⟩,⟨(R Z1094 u87 87),Z4604,Z7561,(R Z1094 u87 87)⟩,⟨Z1939,(R (R (R Z5311 u63 63) u79 79) u127 127),Z1939,Z1939⟩,⟨(R u113 Z2616 113),Z5830,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3581,(R Z6852 u94 94),(R u65 Z232 65)⟩,⟨Z1360,(R Z4796 u8 8),(R (R Z7684 u64 64) u88 88),Z1360⟩,⟨Z2088,(R Z5443 u22 22),Z2088,Z2088⟩,⟨Z2763,(R Z6060 u70 70),Z2763,Z2763⟩⟩,⟨⟨(R u107 Z548 107),Z3814,(R Z7011 u70 70),(R u107 Z548 107)⟩,⟨Z1474,(R (R (R Z4900 u8 8) u63 63) u127 127),(R Z7807 u64 64),Z1474⟩,⟨(R u43 Z2248 43),(R Z5567 u87 87),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2890 u88 88),Z6364,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z936,(R Z4240 u79 79),(R Z7226 u64 64),Z936⟩,⟨Z1744,Z5048,Z1744,Z1744⟩,⟨(R Z2456 u64 64),(R (R Z5731 u63 63) u127 127),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3093,(R Z6536 u94 94),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3385,(R Z6747 u64 64),(R u65 Z71 65)⟩,⟨Z1158,Z4676,(R Z7611 u64 64),Z1158⟩,⟨Z1975,(R (R (R Z5339 u63 63) u87 87) u127 127),Z1975,Z1975⟩,⟨Z2659,Z5860,Z2659,Z2659⟩⟩,⟨⟨(R Z321 u8 8),Z3620,(R Z6877 u64 64),(R Z321 u8 8)⟩,⟨Z1395,(R (R Z4819 u8 8) u87 87),(R Z7737 u94 94),Z1395⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5476 u22 22),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2782,(R Z6096 u70 70),Z2782,Z2782⟩⟩,⟨⟨Z599,Z3859,Z7075,Z599⟩,⟨(R Z1517 u94 94),Z4947,Z7834,(R Z1517 u94 94)⟩,⟨(R u45 Z2299 45),Z5653,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2958,Z6406,Z2958,Z2958⟩⟩,⟨⟨Z989,(R Z4352 u22 22),(R Z7426 u88 88),Z989⟩,⟨Z1782,(R (R (R (R Z5221 u22 22) u63 63) u79 79) u127 127),Z1782,Z1782⟩,⟨(R u49 Z2503 49),Z5754,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R u109 Z3137 109),(R Z6569 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z139,Z3465,Z6808,Z139⟩,⟨(R Z1223 u22 22),(R (R Z4719 u63 63) u127 127),(R Z7646 u88 88),(R Z1223 u22 22)⟩,⟨Z2021,Z5376,Z2021,Z2021⟩,⟨Z2676,Z5960,Z2676,Z2676⟩⟩,⟨⟨(R u1 Z414 1),Z3707,(R Z6943 u70 70),(R u1 Z414 1)⟩,⟨Z1422,(R Z4860 u8 8),Z7760,Z1422⟩,⟨Z2204,(R (R (R Z5505 u22 22) u63 63) u127 127),Z2204,Z2204⟩,⟨(R (R Z2837 u87 87) u127 127),Z6152,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R Z3992 u8 8) u22 22),(R Z7113 u88 88),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1589,Z4992,Z1589,Z1589⟩,⟨(R u109 Z2321 109),Z5672,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u90 Z2987 90),(R Z6448 u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z1005,Z4469,Z7474,Z1005⟩,⟨Z1850,(R Z5258 u79 79),Z1850,Z1850⟩,⟨Z2522,Z5772,Z2522,Z2522⟩,⟨Z3198,(R (R Z6599 u64 64) u94 94),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3316,Z6682,(R u65 Z20 65)⟩,⟨Z1057,Z4572,Z7526,Z1057⟩,⟨Z1886,(R Z5293 u79 79),Z1886,Z1886⟩,⟨(R u113 Z2558 113),(R (R Z5801 u63 63) u127 127),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z188,Z3546,Z6840,Z188⟩,⟨(R u90 Z1341 90),(R (R Z4780 u8 8) u79 79),(R Z7669 u88 88),(R u90 Z1341 90)⟩,⟨Z2066,(R (R Z5411 u63 63) u127 127),Z2066,Z2066⟩,⟨(R u113 Z2726 113),Z6016,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3769,(R Z6993 u70 70),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1454 90),(R Z4884 u8 8),(R Z7787 u94 94),(R u90 Z1454 90)⟩,⟨(R u107 Z2236 107),(R Z5546 u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2868,Z6328,Z2868,Z2868⟩⟩,⟨⟨Z883,(R (R Z4119 u63 63) u127 127),Z7152,Z883⟩,⟨(R u80 Z1661 80),Z5024,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u109 Z2361 109),Z5709,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3073 u64 64),(R (R Z6492 u64 64) u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,(R Z6725 u70 70),(R u1 Z39 1)⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R Z4617 u63 63) u127 127),(R (R Z7569 u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z1956,(R Z5323 u22 22),Z1956,Z1956⟩,⟨Z2634,(R (R Z5837 u63 63) u127 127),Z2634,Z2634⟩⟩,⟨⟨(R Z244 u70 70),Z3595,Z6858,(R Z244 u70 70)⟩,⟨Z1371,(R (R Z4801 u8 8) u22 22),Z7689,Z1371⟩,⟨Z2092,(R Z5451 u22 22),Z2092,Z2092⟩,⟨Z2770,(R (R Z6068 u70 70) u94 94),Z2770,Z2770⟩⟩,⟨⟨Z565,Z3823,(R Z7020 u70 70),Z565⟩,⟨Z1489,(R (R Z4923 u79 79) u87 87),(R Z7814 u64 64),Z1489⟩,⟨(R u43 Z2252 43),(R Z5574 u87 87),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u49 Z2895 49),Z6374,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z959,Z4269,(R (R Z7264 u64 64) u94 94),Z959⟩,⟨Z1754,Z5054,Z1754,Z1754⟩,⟨(R (R Z2460 u16 16) u64 64),Z5738,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3098,Z6546,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,Z6779,(R u1 Z91 1)⟩,⟨Z1162,(R (R Z4690 u63 63) u127 127),Z7618,Z1162⟩,⟨Z1986,Z5360,Z1986,Z1986⟩,⟨Z2663,(R (R Z5865 u63 63) u127 127),Z2663,Z2663⟩⟩,⟨⟨Z333,Z3637,(R Z6887 u70 70),Z333⟩,⟨Z1404,(R (R Z4823 u8 8) u87 87),Z7743,Z1404⟩,⟨Z2155,(R Z5483 u22 22),Z2155,Z2155⟩,⟨Z2786,Z6116,Z2786,Z2786⟩⟩,⟨⟨Z615,Z3864,(R Z7086 u94 94),Z615⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z4954 u22 22),(R Z7839 u64 64),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2308 45),Z5658,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z2970 u26 26),(R Z6416 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z993,(R (R (R Z4367 u22 22) u63 63) u127 127),(R Z7431 u88 88),Z993⟩,⟨(R u107 Z1815 107),(R (R Z5227 u79 79) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2508 113),(R (R Z5760 u63 63) u127 127),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 Z3151 109),(R Z6578 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z161,Z3491,Z6813,Z161⟩,⟨Z1254,(R (R Z4732 u63 63) u127 127),(R (R Z7652 u88 88) u94 94),Z1254⟩,⟨Z2038,(R (R Z5381 u63 63) u127 127),Z2038,Z2038⟩,⟨Z2680,Z5978,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z440 65),Z3713,(R Z6951 u70 70),(R u65 Z440 65)⟩,⟨Z1432,(R Z4864 u8 8),(R Z7768 u64 64),Z1432⟩,⟨(R u43 Z2213 43),(R Z5522 u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2841,(R Z6168 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R Z749 u16 16),(R Z4032 u8 8),(R (R Z7117 u64 64) u88 88),(R Z749 u16 16)⟩,⟨(R (R Z1621 u79 79) u127 127),Z5000,(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨(R u109 Z2325 109),Z5682,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u90 Z2991 90),(R Z6456 u88 88),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z1009,(R (R Z4509 u63 63) u127 127),(R Z7478 u64 64),Z1009⟩,⟨Z1858,(R Z5265 u79 79),Z1858,Z1858⟩,⟨(R u49 Z2526 49),Z5776,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3208 u94 94),Z6612,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,(R Z6698 u64 64),(R u65 Z25 65)⟩,⟨(R Z1067 u22 22),Z4582,(R Z7536 u94 94),(R Z1067 u22 22)⟩,⟨Z1890,(R Z5301 u79 79),Z1890,Z1890⟩,⟨(R u49 Z2579 49),(R (R Z5810 u63 63) u127 127),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z192,Z3553,Z6844,Z192⟩,⟨(R u90 Z1348 90),(R Z4788 u8 8),(R Z7674 u88 88),(R u90 Z1348 90)⟩,⟨Z2080,(R (R Z5416 u63 63) u127 127),Z2080,Z2080⟩,⟨Z2748,(R Z6036 u70 70),Z2748,Z2748⟩⟩,⟨⟨Z512,Z3794,(R Z6998 u70 70),Z512⟩,⟨Z1466,(R Z4892 u8 8),(R Z7792 u94 94),Z1466⟩,⟨(R u107 Z2240 107),(R (R (R Z5550 u63 63) u87 87) u127 127),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2874,(R Z6348 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4192 u79 79),Z7161,(R (R Z908 u22 22) u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5034,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5713,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3078 u64 64),Z6504,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3359,Z6734,(R u1 Z43 1)⟩,⟨Z1150,Z4632,(R (R Z7577 u64 64) u88 88),Z1150⟩,⟨Z1962,(R Z5328 u87 87),Z1962,Z1962⟩,⟨Z2646,(R (R Z5846 u63 63) u127 127),Z2646,Z2646⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3602,Z6863,(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1384,(R (R Z4806 u8 8) u22 22),Z7706,Z1384⟩,⟨Z2097,(R Z5455 u22 22),Z2097,Z2097⟩,⟨Z2774,(R Z6076 u70 70),Z2774,Z2774⟩⟩,⟨⟨(R Z586 u16 16),Z3830,(R Z7025 u70 70),(R Z586 u16 16)⟩,⟨Z1506,(R Z4932 u79 79),(R Z7822 u64 64),Z1506⟩,⟨(R u107 Z2272 107),(R Z5578 u87 87),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u113 Z2930 113),Z6388,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z971,Z4283,(R Z7399 u88 88),Z971⟩,⟨Z1769,(R Z5197 u79 79),Z1769,Z1769⟩,⟨(R u49 Z2490 49),Z5744,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3102,Z6554,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3434,Z6788,(R u65 Z116 65)⟩,⟨Z1166,Z4701,(R Z7637 u88 88),Z1166⟩,⟨(R Z1993 u70 70),Z5366,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2668,Z5869,Z2668,Z2668⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z3656,(R Z6895 u70 70),(R (R Z351 u79 79) u87 87)⟩,⟨Z1410,(R Z4839 u8 8),Z7749,Z1410⟩,⟨Z2176,(R Z5494 u22 22),Z2176,Z2176⟩,⟨Z2797,Z6126,Z2797,Z2797⟩⟩,⟨⟨(R u45 Z634 45),Z3874,(R Z7094 u64 64),(R u45 Z634 45)⟩,⟨Z1574,(R (R (R Z4965 u22 22) u63 63) u127 127),(R Z7845 u64 64),Z1574⟩,⟨(R u45 Z2312 45),Z5663,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2975,Z6426,Z2975,Z2975⟩⟩,⟨⟨Z997,(R Z4382 u87 87),(R Z7452 u64 64),Z997⟩,⟨(R u107 Z1828 107),(R (R Z5232 u79 79) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2512 113),Z5764,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3176,(R Z6586 u94 94),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z165,Z3498,(R Z6822 u88 88),Z165⟩,⟨(R Z1279 u26 26),(R Z4746 u8 8),(R (R Z7656 u88 88) u94 94),(R Z1279 u26 26)⟩,⟨Z2047,Z5392,Z2047,Z2047⟩,⟨(R u49 Z2688 49),Z5990,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z474,Z3733,(R (R Z6959 u70 70) u88 88),Z474⟩,⟨(R u90 Z1440 90),(R Z4868 u8 8),(R Z7772 u94 94),(R u90 Z1440 90)⟩,⟨(R u43 Z2223 43),(R Z5530 u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2847,(R Z6198 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R (R (R Z4046 u8 8) u63 63) u127 127),Z7126,(R u80 (R u78 Z817 78) 80)⟩,⟨Z1625,Z5010,Z1625,Z1625⟩,⟨Z2329,Z5694,Z2329,Z2329⟩,⟨(R u43 Z3009 43),(R Z6466 u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z1024,Z4516,(R Z7500 u64 64),Z1024⟩,⟨Z1866,(R Z5270 u79 79),Z1866,Z1866⟩,⟨(R u49 Z2530 49),Z5780,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3302,(R Z6628 u64 64),Z3302,Z3302⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3308,(R Z6650 u64 64),(R u1 Z4 1)⟩,⟨Z1035,Z4547,(R Z7506 u88 88),Z1035⟩,⟨Z1877,(R (R (R Z5276 u63 63) u79 79) u127 127),Z1877,Z1877⟩,⟨(R u113 Z2551 113),Z5786,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z176,Z3517,(R (R Z6828 u64 64) u88 88),Z176⟩,⟨(R u90 Z1287 90),(R (R Z4772 u8 8) u79 79),(R Z7661 u88 88),(R u90 Z1287 90)⟩,⟨Z2052,(R (R Z5402 u63 63) u127 127),Z2052,Z2052⟩,⟨(R u113 Z2712 113),Z6002,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3759,(R (R Z6975 u70 70) u88 88),(R u90 Z488 90)⟩,⟨Z1446,(R Z4874 u8 8),(R Z7778 u94 94),Z1446⟩,⟨(R u107 Z2228 107),(R Z5538 u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2859,(R Z6304 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4088,(R Z7138 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1647 u64 64),Z5015,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 Z2335 45),Z5700,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3035 107),(R Z6476 u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3325,(R Z6712 u64 64),(R u65 Z30 65)⟩,⟨(R Z1090 u87 87),Z4592,Z7552,(R Z1090 u87 87)⟩,⟨(R u109 Z1925 109),(R (R (R Z5306 u63 63) u79 79) u127 127),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2605 113),(R (R Z5827 u63 63) u127 127),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3572,(R Z6849 u94 94),(R u1 Z200 1)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z4793 u8 8),(R Z7679 u88 88),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2085,(R (R Z5427 u22 22) u87 87),Z2085,Z2085⟩,⟨(R Z2759 u22 22),(R Z6052 u70 70),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u43 Z531 43),Z3810,(R (R Z7005 u70 70) u94 94),(R u43 Z531 43)⟩,⟨Z1471,(R (R (R Z4897 u8 8) u63 63) u127 127),Z7798,Z1471⟩,⟨(R u43 Z2245 43),(R Z5562 u87 87),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2887,Z6358,Z2887,Z2887⟩⟩,⟨⟨(R u90 Z926 90),(R Z4220 u79 79),(R Z7169 u64 64),(R u90 Z926 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5044,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5721,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3090,Z6526,Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3378,Z6742,(R u65 Z65 65)⟩,⟨Z1155,(R (R Z4672 u63 63) u127 127),(R Z7602 u94 94),Z1155⟩,⟨Z1969,(R Z5335 u87 87),Z1969,Z1969⟩,⟨Z2652,(R (R Z5856 u63 63) u127 127),Z2652,Z2652⟩⟩,⟨⟨Z317,Z3616,Z6871,Z317⟩,⟨Z1392,(R (R Z4814 u8 8) u87 87),(R Z7733 u94 94),Z1392⟩,⟨Z2102,(R (R (R Z5463 u22 22) u63 63) u127 127),Z2102,Z2102⟩,⟨Z2779,(R Z6088 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R Z591 u16 16),Z3848,(R (R Z7036 u64 64) u70 70),(R Z591 u16 16)⟩,⟨(R Z1514 u94 94),Z4941,(R Z7831 u64 64),(R Z1514 u94 94)⟩,⟨(R u107 Z2278 107),(R Z5584 u87 87),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2947,(R Z6400 u64 64),Z2947,Z2947⟩⟩,⟨⟨(R Z985 u87 87),(R Z4332 u22 22),Z7406,(R Z985 u87 87)⟩,⟨Z1779,(R Z5205 u79 79),Z1779,Z1779⟩,⟨(R u49 Z2496 49),(R (R Z5751 u63 63) u127 127),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u45 Z3115 45),Z6564,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,Z6800,(R u65 Z127 65)⟩,⟨Z1210,(R (R Z4708 u63 63) u127 127),(R (R Z7643 u88 88) u94 94),Z1210⟩,⟨Z2017,(R (R Z5372 u63 63) u127 127),Z2017,Z2017⟩,⟨Z2673,(R Z5950 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u80 Z397 80),Z3680,(R (R Z6937 u70 70) u94 94),(R u80 Z397 80)⟩,⟨Z1419,(R Z4855 u8 8),Z7755,Z1419⟩,⟨Z2201,(R Z5501 u22 22),Z2201,Z2201⟩,⟨(R Z2834 u127 127),Z6140,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u109 Z664 109),Z3962,(R (R Z7109 u88 88) u94 94),(R u109 Z664 109)⟩,⟨Z1583,(R Z4977 u87 87),Z1583,Z1583⟩,⟨(R u109 Z2317 109),Z5669,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2983,Z6440,Z2983,Z2983⟩⟩,⟨⟨Z1002,(R Z4408 u87 87),Z7468,Z1002⟩,⟨Z1843,(R Z5250 u79 79),Z1843,Z1843⟩,⟨(R u113 Z2518 113),Z5769,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3186,(R Z6596 u94 94),Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3313 u127 127),(R Z6672 u64 64),(R u1 Z12 1)⟩,⟨(R Z1040 u88 88),Z4556,(R Z7510 u88 88),(R Z1040 u88 88)⟩,⟨Z1883,(R Z5289 u79 79),Z1883,Z1883⟩,⟨(R u113 Z2555 113),Z5792,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z185,Z3524,Z6833,Z185⟩,⟨(R u90 Z1335 90),(R (R Z4777 u8 8) u79 79),(R (R Z7666 u64 64) u88 88),(R u90 Z1335 90)⟩,⟨Z2060,Z5408,Z2060,Z2060⟩,⟨(R u113 Z2719 113),Z6008,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3763,(R (R Z6979 u70 70) u88 88),(R u78 Z498 78)⟩,⟨(R u90 Z1450 90),(R Z4879 u8 8),(R Z7783 u94 94),(R u90 Z1450 90)⟩,⟨(R u107 Z2233 107),(R Z5543 u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2865 u64 64),Z6320,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4116,(R (R Z7144 u64 64) u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5019,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 Z2358 109),(R (R Z5706 u63 63) u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3054,(R Z6486 u88 88),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,(R Z6721 u70 70),(R u1 Z36 1)⟩,⟨Z1128,Z4608,(R Z7563 u64 64),Z1128⟩,⟨Z1943,(R (R (R Z5312 u63 63) u79 79) u127 127),Z1943,Z1943⟩,⟨(R u113 Z2617 113),(R (R Z5831 u63 63) u127 127),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3585,(R (R Z6855 u64 64) u94 94),(R u65 Z233 65)⟩,⟨Z1361,(R Z4797 u8 8),(R Z7685 u88 88),Z1361⟩,⟨Z2089,(R Z5445 u22 22),Z2089,Z2089⟩,⟨Z2764,(R Z6062 u70 70),Z2764,Z2764⟩⟩,⟨⟨(R u107 Z554 107),Z3816,(R (R Z7015 u64 64) u70 70),(R u107 Z554 107)⟩,⟨Z1477,(R (R (R Z4902 u8 8) u63 63) u127 127),Z7808,Z1477⟩,⟨(R u43 Z2249 43),(R Z5568 u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2891 u88 88),(R Z6366 u94 94),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z941,(R Z4244 u79 79),(R Z7232 u88 88),Z941⟩,⟨Z1745,Z5049,Z1745,Z1745⟩,⟨(R Z2457 u16 16),Z5734,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3095,Z6540,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3388,Z6754,(R Z87 u70 70)⟩,⟨Z1159,Z4680,Z7612,Z1159⟩,⟨Z1980,Z5352,Z1980,Z1980⟩,⟨Z2660,(R (R Z5861 u63 63) u127 127),Z2660,Z2660⟩⟩,⟨⟨(R Z322 u8 8),Z3632,(R Z6880 u64 64),(R Z322 u8 8)⟩,⟨Z1397,(R (R Z4820 u8 8) u87 87),(R (R Z7740 u64 64) u94 94),Z1397⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5479 u22 22),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2783,(R (R Z6098 u64 64) u70 70),Z2783,Z2783⟩⟩,⟨⟨(R u80 Z602 80),Z3860,Z7076,(R u80 Z602 80)⟩,⟨Z1523,Z4949,Z7835,Z1523⟩,⟨(R u45 Z2300 45),Z5654,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2960,Z6408,Z2960,Z2960⟩⟩,⟨⟨Z990,(R Z4355 u22 22),(R Z7427 u88 88),Z990⟩,⟨(R u43 Z1789 43),(R (R Z5223 u79 79) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2505 49),Z5755,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3139 109),(R Z6572 u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z141,Z3467,(R Z6809 u94 94),Z141⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z4720 u63 63) u127 127),(R Z7647 u88 88),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2025,Z5377,Z2025,Z2025⟩,⟨Z2677,Z5972,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z420 1),Z3708,(R (R Z6945 u64 64) u70 70),(R u1 Z420 1)⟩,⟨Z1423,(R Z4861 u8 8),(R Z7762 u64 64),Z1423⟩,⟨Z2205,(R (R (R Z5507 u22 22) u63 63) u127 127),Z2205,Z2205⟩,⟨(R (R Z2838 u87 87) u127 127),Z6154,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z3996 u8 8) u87 87),(R Z7114 u88 88),(R Z746 u16 16)⟩,⟨Z1599,Z4996,Z1599,Z1599⟩,⟨(R u109 Z2322 109),Z5675,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u90 Z2988 90),(R Z6450 u88 88),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z1006,Z4471,Z7475,Z1006⟩,⟨Z1851,(R Z5260 u79 79),Z1851,Z1851⟩,⟨(R u49 Z2523 49),(R (R Z5773 u63 63) u127 127),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3201,(R (R Z6600 u64 64) u94 94),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R Z6688 u64 64),(R u65 Z21 65)⟩,⟨(R Z1063 u22 22),Z4574,(R Z7530 u64 64),(R Z1063 u22 22)⟩,⟨Z1887,(R Z5296 u79 79),Z1887,Z1887⟩,⟨Z2575,Z5802,Z2575,Z2575⟩⟩,⟨⟨Z189,Z3547,Z6841,Z189⟩,⟨(R u90 Z1342 90),(R (R Z4782 u8 8) u79 79),(R Z7670 u88 88),(R u90 Z1342 90)⟩,⟨Z2076,Z5413,Z2076,Z2076⟩,⟨Z2734,Z6022,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z503 78),Z3771,(R Z6994 u70 70),(R u78 Z503 78)⟩,⟨(R u90 Z1455 90),(R Z4885 u8 8),(R Z7788 u94 94),(R u90 Z1455 90)⟩,⟨(R u107 Z2237 107),(R Z5547 u87 87),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2869,Z6332,Z2869,Z2869⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R Z4120 u63 63) u127 127),Z7155,(R (R Z904 u22 22) u26 26)⟩,⟨(R u80 Z1670 80),(R (R Z5028 u63 63) u127 127),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5710,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3074 u64 64),Z6494,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,(R Z6728 u70 70),(R u1 Z40 1)⟩,⟨(R (R Z1146 u70 70) u94 94),(R (R Z4619 u63 63) u127 127),(R Z7571 u88 88),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1958,(R Z5324 u22 22),Z1958,Z1958⟩,⟨Z2636,(R (R Z5842 u63 63) u127 127),Z2636,Z2636⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3598,Z6859,(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1381,(R (R Z4803 u8 8) u22 22),(R Z7696 u64 64),Z1381⟩,⟨Z2093,(R Z5452 u22 22),Z2093,Z2093⟩,⟨Z2771,(R Z6070 u70 70),Z2771,Z2771⟩⟩,⟨⟨Z567,Z3825,(R (R Z7021 u64 64) u70 70),Z567⟩,⟨Z1490,(R Z4927 u79 79),(R Z7816 u64 64),Z1490⟩,⟨(R u107 Z2269 107),(R Z5575 u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u49 Z2902 49),Z6378,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z960,Z4270,Z7280,Z960⟩,⟨Z1755,(R (R Z5055 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u80 Z2480 80),Z5739,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3099,Z6548,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3418,(R Z6781 u88 88),(R u1 Z92 1)⟩,⟨Z1163,(R (R Z4692 u63 63) u127 127),(R Z7622 u64 64),Z1163⟩,⟨Z1990,(R (R Z5362 u63 63) u127 127),Z1990,Z1990⟩,⟨Z2664,Z5866,Z2664,Z2664⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z3641,(R (R Z6889 u70 70) u88 88),(R (R Z347 u79 79) u87 87)⟩,⟨Z1407,(R (R Z4824 u8 8) u87 87),Z7744,Z1407⟩,⟨Z2171,(R Z5484 u22 22),Z2171,Z2171⟩,⟨Z2787,Z6118,Z2787,Z2787⟩⟩,⟨⟨Z618,Z3866,Z7089,Z618⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z4962 u22 22),(R Z7841 u64 64),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2309 45),Z5659,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2971 u26 26),Z6418,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z994,(R (R (R Z4368 u22 22) u63 63) u127 127),(R Z7432 u88 88),Z994⟩,⟨(R u107 Z1818 107),(R (R Z5229 u79 79) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2509 113),Z5761,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3153 u127 127),(R Z6580 u94 94),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3493,(R Z6819 u88 88),(R Z162 u8 8)⟩,⟨(R Z1275 u26 26),(R (R Z4734 u8 8) u79 79),(R (R Z7653 u88 88) u94 94),(R Z1275 u26 26)⟩,⟨Z2043,Z5382,Z2043,Z2043⟩,⟨Z2681,(R Z5982 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z455,Z3715,(R Z6952 u70 70),Z455⟩,⟨Z1433,(R Z4865 u8 8),(R Z7769 u94 94),Z1433⟩,⟨(R u43 Z2214 43),(R Z5524 u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2843,Z6180,Z2843,Z2843⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R Z4036 u8 8),Z7118,(R u80 (R u78 Z814 78) 80)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R Z5001 u63 63) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,⟨(R u109 Z2326 109),(R (R Z5686 u63 63) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2993,(R (R Z6458 u88 88) u94 94),Z2993,Z2993⟩⟩,⟨⟨Z1017,(R (R Z4511 u63 63) u127 127),(R Z7482 u64 64),Z1017⟩,⟨Z1859,(R Z5266 u79 79),Z1859,Z1859⟩,⟨(R u49 Z2527 49),Z5777,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3209 u94 94),Z6616,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,(R Z6700 u64 64),(R u65 Z26 65)⟩,⟨Z1076,(R (R Z4585 u63 63) u127 127),(R (R Z7538 u64 64) u94 94),Z1076⟩,⟨(R u45 Z1892 45),(R (R (R Z5302 u63 63) u79 79) u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2588 49),(R (R Z5813 u63 63) u127 127),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z193,Z3555,Z6845,Z193⟩,⟨(R u90 Z1349 90),(R Z4789 u8 8),(R Z7675 u88 88),(R u90 Z1349 90)⟩,⟨Z2081,(R (R Z5417 u63 63) u127 127),Z2081,Z2081⟩,⟨Z2751,(R Z6044 u70 70),Z2751,Z2751⟩⟩,⟨⟨(R u43 Z519 43),Z3795,(R (R Z7000 u64 64) u70 70),(R u43 Z519 43)⟩,⟨Z1467,(R (R (R Z4893 u8 8) u63 63) u127 127),(R (R Z7793 u64 64) u94 94),Z1467⟩,⟨(R u107 Z2241 107),(R Z5551 u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2877,Z6350,Z2877,Z2877⟩⟩,⟨⟨(R u90 Z920 90),(R (R Z4196 u22 22) u79 79),(R Z7162 u64 64),(R u90 Z920 90)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5035 u63 63) u127 127),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2382,Z5715,Z2382,Z2382⟩,⟨Z3079,Z6514,Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3372,(R Z6736 u88 88),(R u1 Z44 1)⟩,⟨Z1151,Z4636,Z7583,Z1151⟩,⟨Z1964,(R Z5329 u87 87),Z1964,Z1964⟩,⟨Z2647,(R (R Z5851 u63 63) u127 127),Z2647,Z2647⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3603,Z6867,(R (R Z272 u14 14) u22 22)⟩,⟨Z1385,(R (R Z4808 u8 8) u22 22),(R Z7711 u64 64),Z1385⟩,⟨Z2098,(R Z5458 u22 22),Z2098,Z2098⟩,⟨Z2775,(R Z6078 u70 70),Z2775,Z2775⟩⟩,⟨⟨(R Z587 u16 16),Z3831,(R (R Z7026 u64 64) u70 70),(R Z587 u16 16)⟩,⟨Z1507,(R Z4934 u79 79),Z7824,Z1507⟩,⟨(R u107 Z2273 107),(R Z5579 u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u113 Z2934 113),Z6392,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z972,Z4300,Z7401,Z972⟩,⟨Z1770,(R Z5198 u79 79),Z1770,Z1770⟩,⟨(R u49 Z2491 49),Z5745,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3103,Z6556,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3436,Z6790,(R u65 Z117 65)⟩,⟨Z1167,Z4703,(R Z7638 u88 88),Z1167⟩,⟨(R Z1994 u70 70),Z5367,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2669,(R (R Z5870 u63 63) u127 127),Z2669,Z2669⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3658,(R Z6898 u70 70),(R (R Z352 u79 79) u87 87)⟩,⟨Z1411,(R Z4847 u8 8),Z7750,Z1411⟩,⟨Z2177,(R Z5495 u22 22),Z2177,Z2177⟩,⟨(R Z2809 u63 63),Z6128,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3875,(R Z7095 u88 88),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1575,(R Z4969 u87 87),(R Z7847 u64 64),Z1575⟩,⟨(R u109 Z2313 109),Z5664,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u90 Z2976 90),Z6430,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z998,(R Z4384 u87 87),(R Z7457 u94 94),Z998⟩,⟨(R u107 Z1830 107),(R (R Z5233 u79 79) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2513 113),Z5765,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3177,(R Z6588 u94 94),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3500,(R Z6823 u88 88),(R Z166 u8 8)⟩,⟨(R u90 Z1281 90),(R (R (R Z4750 u8 8) u63 63) u127 127),(R (R Z7657 u88 88) u94 94),(R u90 Z1281 90)⟩,⟨Z2048,Z5394,Z2048,Z2048⟩,⟨(R u49 Z2694 49),Z5992,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3735,(R (R Z6962 u70 70) u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1441 90),(R Z4869 u8 8),(R Z7773 u94 94),(R u90 Z1441 90)⟩,⟨(R u43 Z2224 43),(R (R (R Z5531 u63 63) u87 87) u127 127),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2850,Z6204,Z2850,Z2850⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R (R (R Z4047 u8 8) u63 63) u127 127),Z7129,(R u80 (R u78 Z818 78) 80)⟩,⟨Z1626,(R (R Z5011 u63 63) u127 127),Z1626,Z1626⟩,⟨(R u45 Z2330 45),Z5696,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u43 Z3015 43),(R Z6468 u88 88),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z1025,Z4520,(R Z7502 u88 88),Z1025⟩,⟨Z1870,(R Z5271 u79 79),Z1870,Z1870⟩,⟨(R u49 Z2531 49),Z5781,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3303,Z6630,Z3303,Z3303⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3309,Z6654,(R u1 Z8 1)⟩,⟨(R Z1036 u88 88),(R (R Z4550 u63 63) u127 127),(R Z7507 u88 88),(R Z1036 u88 88)⟩,⟨Z1878,(R Z5277 u79 79),Z1878,Z1878⟩,⟨(R u113 Z2552 113),(R (R Z5787 u63 63) u127 127),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z179,Z3519,Z6829,Z179⟩,⟨Z1292,(R (R Z4774 u8 8) u79 79),(R Z7662 u88 88),Z1292⟩,⟨Z2054,Z5403,Z2054,Z2054⟩,⟨(R u113 Z2713 113),Z6005,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3760,(R (R Z6976 u70 70) u88 88),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1447,(R (R (R Z4875 u8 8) u63 63) u127 127),(R Z7779 u94 94),Z1447⟩,⟨(R u107 Z2229 107),(R Z5540 u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2861 u64 64),Z6308,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4104,(R Z7140 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5016,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 Z2337 45),(R (R Z5701 u63 63) u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3041 107),(R Z6478 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,(R Z6713 u70 70),(R u65 Z32 65)⟩,⟨(R Z1091 u87 87),Z4596,(R Z7556 u64 64),(R Z1091 u87 87)⟩,⟨(R u109 Z1930 109),(R Z5308 u79 79),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2612 113),Z5828,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3575,(R Z6850 u94 94),(R u1 Z201 1)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4794 u8 8),(R (R Z7681 u64 64) u88 88),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2086,(R (R Z5428 u22 22) u87 87),Z2086,Z2086⟩,⟨(R Z2760 u22 22),(R (R Z6054 u70 70) u88 88),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u107 Z542 107),Z3811,(R (R Z7006 u70 70) u94 94),(R u107 Z542 107)⟩,⟨Z1472,(R Z4898 u8 8),(R Z7802 u64 64),Z1472⟩,⟨(R u43 Z2246 43),(R Z5564 u87 87),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2888 u88 88),Z6360,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u90 Z927 90),(R Z4224 u79 79),(R Z7171 u64 64),(R u90 Z927 90)⟩,⟨Z1731,Z5045,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5724 u63 63) u127 127),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3091,(R Z6532 u64 64),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3380,Z6745,(R u65 Z69 65)⟩,⟨Z1156,Z4673,(R (R Z7604 u64 64) u94 94),Z1156⟩,⟨Z1970,(R Z5336 u87 87),Z1970,Z1970⟩,⟨Z2653,Z5858,Z2653,Z2653⟩⟩,⟨⟨Z318,Z3618,Z6872,Z318⟩,⟨Z1393,(R (R Z4815 u8 8) u87 87),(R Z7734 u94 94),Z1393⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5469 u22 22),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2780,(R Z6092 u70 70),Z2780,Z2780⟩⟩,⟨⟨(R u80 Z592 80),Z3854,Z7047,(R u80 Z592 80)⟩,⟨(R Z1515 u94 94),Z4942,(R Z7832 u64 64),(R Z1515 u94 94)⟩,⟨Z2294,(R (R (R Z5585 u63 63) u87 87) u127 127),Z2294,Z2294⟩,⟨Z2952,(R Z6402 u88 88),Z2952,Z2952⟩⟩,⟨⟨Z986,(R Z4338 u22 22),(R Z7410 u64 64),Z986⟩,⟨Z1780,(R Z5206 u79 79),Z1780,Z1780⟩,⟨(R u49 Z2497 49),(R (R Z5752 u63 63) u127 127),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u45 Z3124 45),(R Z6566 u64 64),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,Z6801,(R u65 Z128 65)⟩,⟨Z1219,Z4712,(R Z7644 u88 88),Z1219⟩,⟨Z2018,Z5374,Z2018,Z2018⟩,⟨Z2674,(R Z5954 u70 70),Z2674,Z2674⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3684,(R Z6939 u70 70),(R (R Z402 u70 70) u88 88)⟩,⟨Z1420,(R (R (R Z4858 u8 8) u63 63) u127 127),Z7756,Z1420⟩,⟨Z2202,(R (R (R Z5502 u22 22) u63 63) u127 127),Z2202,Z2202⟩,⟨(R (R Z2835 u87 87) u127 127),Z6145,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z3976 u8 8),(R Z7111 u88 88),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1584,(R (R (R Z4978 u63 63) u87 87) u127 127),Z1584,Z1584⟩,⟨(R u109 Z2319 109),Z5670,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2984,Z6442,Z2984,Z2984⟩⟩,⟨⟨Z1003,(R Z4412 u87 87),Z7471,Z1003⟩,⟨Z1847,(R Z5253 u79 79),Z1847,Z1847⟩,⟨(R u113 Z2519 113),Z5770,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3189,(R (R Z6597 u64 64) u94 94),Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3314 u127 127),Z6674,(R u1 Z18 1)⟩,⟨(R Z1041 u88 88),Z4566,(R (R Z7511 u64 64) u88 88),(R Z1041 u88 88)⟩,⟨Z1884,(R Z5290 u79 79),Z1884,Z1884⟩,⟨(R u113 Z2556 113),Z5793,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z186,Z3525,Z6834,Z186⟩,⟨(R u90 Z1336 90),(R (R Z4778 u8 8) u79 79),(R Z7667 u88 88),(R u90 Z1336 90)⟩,⟨Z2061,Z5409,Z2061,Z2061⟩,⟨(R u113 Z2720 113),Z6012,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3764,(R (R (R Z6981 u64 64) u70 70) u88 88),(R u90 Z499 90)⟩,⟨(R u90 Z1452 90),(R Z4881 u8 8),(R Z7784 u94 94),(R u90 Z1452 90)⟩,⟨(R u107 Z2234 107),(R Z5544 u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2866 u64 64),Z6324,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4117 u63 63) u127 127),Z7147,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1657 80),(R (R Z5020 u63 63) u127 127),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z5707 u63 63) u127 127),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3056,(R Z6488 u88 88),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,(R (R Z6722 u70 70) u94 94),(R u1 Z37 1)⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),Z4612,(R Z7565 u64 64),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨Z1950,(R Z5317 u22 22),Z1950,Z1950⟩,⟨Z2626,Z5835,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z237 65),Z3589,Z6856,(R u65 Z237 65)⟩,⟨Z1362,(R (R (R Z4798 u8 8) u63 63) u127 127),(R (R Z7686 u64 64) u88 88),Z1362⟩,⟨Z2090,(R Z5448 u22 22),Z2090,Z2090⟩,⟨Z2768,(R Z6064 u70 70),Z2768,Z2768⟩⟩,⟨⟨(R u107 Z558 107),Z3817,(R Z7016 u70 70),(R u107 Z558 107)⟩,⟨Z1487,(R (R (R Z4903 u8 8) u63 63) u127 127),Z7809,Z1487⟩,⟨(R u43 Z2250 43),(R Z5570 u87 87),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2892 u88 88),(R Z6368 u94 94),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z957,(R (R (R Z4250 u63 63) u79 79) u127 127),(R Z7256 u64 64),Z957⟩,⟨Z1748,(R (R Z5050 u63 63) u127 127),Z1748,Z1748⟩,⟨(R (R Z2458 u16 16) u64 64),Z5736,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3096,Z6542,Z3096,Z3096⟩⟩⟩,⟨⟨⟨Z88,Z3412,Z6758,Z88⟩,⟨Z1160,Z4684,Z7613,Z1160⟩,⟨Z1981,Z5353,Z1981,Z1981⟩,⟨Z2661,(R (R Z5862 u63 63) u127 127),Z2661,Z2661⟩⟩,⟨⟨(R Z323 u8 8),Z3633,(R Z6882 u64 64),(R Z323 u8 8)⟩,⟨Z1399,(R (R Z4821 u8 8) u87 87),Z7741,Z1399⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z5480 u22 22) u63 63) u127 127),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2784,(R (R Z6100 u64 64) u70 70),Z2784,Z2784⟩⟩,⟨⟨(R u80 Z608 80),Z3861,Z7079,(R u80 Z608 80)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z4950,(R Z7836 u64 64),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2301 45),Z5655,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2963,Z6410,Z2963,Z2963⟩⟩,⟨⟨Z991,(R Z4360 u22 22),(R Z7428 u88 88),Z991⟩,⟨(R u43 Z1793 43),(R (R Z5224 u79 79) u87 87),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2506 113),Z5757,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 Z3141 109),(R Z6574 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z150,Z3488,Z6811,Z150⟩,⟨(R (R Z1225 u8 8) u22 22),Z4724,(R Z7649 u88 88),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2026,Z5379,Z2026,Z2026⟩,⟨Z2678,Z5974,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z423 1),Z3710,(R (R Z6947 u70 70) u88 88),(R u1 Z423 1)⟩,⟨Z1430,(R Z4862 u8 8),(R Z7765 u64 64),Z1430⟩,⟨Z2206,(R (R (R Z5508 u22 22) u63 63) u127 127),Z2206,Z2206⟩,⟨(R (R Z2839 u87 87) u127 127),Z6160,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4012 u8 8),(R Z7115 u88 88),(R Z747 u16 16)⟩,⟨(R (R Z1619 u79 79) u87 87),Z4998,(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u109 Z2323 109),Z5678,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2989,(R Z6452 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z1007,Z4474,Z7476,Z1007⟩,⟨Z1853,(R Z5262 u79 79),Z1853,Z1853⟩,⟨(R u49 Z2524 49),Z5774,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3206 u94 94),Z6604,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3318,Z6690,(R u65 Z23 65)⟩,⟨(R Z1064 u22 22),Z4576,(R Z7531 u94 94),(R Z1064 u22 22)⟩,⟨Z1888,(R (R (R Z5297 u63 63) u79 79) u127 127),Z1888,Z1888⟩,⟨(R u49 Z2576 49),(R (R Z5806 u63 63) u127 127),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z190,Z3550,Z6842,Z190⟩,⟨(R u90 Z1343 90),(R (R (R (R Z4783 u8 8) u63 63) u79 79) u127 127),(R (R Z7672 u64 64) u88 88),(R u90 Z1343 90)⟩,⟨Z2078,(R (R Z5414 u63 63) u127 127),Z2078,Z2078⟩,⟨Z2736,(R Z6028 u64 64),Z2736,Z2736⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3773,(R Z6995 u70 70),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1457,(R (R (R Z4888 u8 8) u63 63) u127 127),(R (R Z7790 u64 64) u94 94),Z1457⟩,⟨(R u107 Z2238 107),(R Z5548 u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2871,Z6340,Z2871,Z2871⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4189 u79 79),(R Z7157 u64 64),(R (R Z905 u22 22) u26 26)⟩,⟨(R (R Z1673 u88 88) u94 94),Z5031,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u109 Z2363 109),Z5711,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3075 u64 64),Z6496,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3353,(R (R Z6730 u64 64) u70 70),(R u1 Z41 1)⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R Z4620 u63 63) u127 127),(R Z7572 u88 88),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨Z1959,(R Z5325 u22 22),Z1959,Z1959⟩,⟨Z2639,Z5844,Z2639,Z2639⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3599,Z6860,(R (R Z269 u8 8) u14 14)⟩,⟨Z1382,(R (R Z4804 u8 8) u22 22),(R Z7701 u94 94),Z1382⟩,⟨Z2094,(R (R (R Z5453 u22 22) u63 63) u127 127),Z2094,Z2094⟩,⟨Z2772,(R Z6072 u70 70),Z2772,Z2772⟩⟩,⟨⟨Z579,Z3826,(R Z7022 u70 70),Z579⟩,⟨Z1492,(R Z4929 u79 79),Z7818,Z1492⟩,⟨(R u107 Z2270 107),(R (R (R Z5576 u63 63) u87 87) u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2924 113),Z6384,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z962,Z4271,(R Z7282 u64 64),Z962⟩,⟨Z1756,(R (R Z5056 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u80 Z2481 80),Z5741,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3100,Z6550,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3432,Z6783,(R u1 Z100 1)⟩,⟨Z1164,Z4696,(R Z7626 u64 64),Z1164⟩,⟨(R Z1991 u70 70),Z5363,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2665,(R (R Z5867 u63 63) u127 127),Z2665,Z2665⟩⟩,⟨⟨(R Z349 u87 87),Z3653,(R (R Z6892 u70 70) u94 94),(R Z349 u87 87)⟩,⟨Z1408,(R (R (R (R Z4825 u8 8) u63 63) u87 87) u127 127),(R Z7747 u64 64),Z1408⟩,⟨Z2172,(R (R (R Z5487 u22 22) u63 63) u127 127),Z2172,Z2172⟩,⟨Z2793,Z6120,Z2793,Z2793⟩⟩,⟨⟨(R u45 Z631 45),Z3868,Z7091,(R u45 Z631 45)⟩,⟨Z1572,(R Z4963 u22 22),(R Z7842 u64 64),Z1572⟩,⟨(R u45 Z2310 45),Z5661,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2972 u26 26),Z6420,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z995,(R Z4379 u87 87),(R (R Z7433 u64 64) u88 88),Z995⟩,⟨(R u107 Z1819 107),(R (R Z5230 u79 79) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2510 113),Z5762,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3158,(R Z6582 u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3495,(R (R Z6820 u88 88) u94 94),(R Z163 u8 8)⟩,⟨(R Z1276 u26 26),(R Z4741 u8 8),(R (R Z7654 u88 88) u94 94),(R Z1276 u26 26)⟩,⟨Z2044,Z5385,Z2044,Z2044⟩,⟨(R u49 Z2682 49),(R Z5984 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z459,Z3716,(R Z6953 u70 70),Z459⟩,⟨(R Z1435 u26 26),(R Z4866 u8 8),(R Z7770 u94 94),(R Z1435 u26 26)⟩,⟨(R u43 Z2218 43),(R Z5526 u87 87),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2844,Z6182,Z2844,Z2844⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4040 u8 8),Z7122,(R u80 (R u78 Z815 78) 80)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),Z5002,(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R u109 Z2327 109),(R (R Z5692 u63 63) u127 127),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u43 Z3002 43),(R (R Z6460 u88 88) u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z1018,(R (R Z4512 u63 63) u127 127),(R Z7487 u64 64),Z1018⟩,⟨Z1862,(R (R (R Z5267 u63 63) u79 79) u127 127),Z1862,Z1862⟩,⟨(R u49 Z2528 49),(R (R Z5778 u63 63) u127 127),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3210 u94 94),Z6620,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3322,(R Z6706 u64 64),(R u65 Z27 65)⟩,⟨Z1077,(R (R Z4586 u63 63) u127 127),Z7541,Z1077⟩,⟨(R u45 Z1899 45),(R Z5303 u79 79),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2602 113),(R (R Z5815 u63 63) u127 127),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z194,Z3557,Z6846,Z194⟩,⟨(R u90 Z1353 90),(R Z4790 u8 8),(R Z7676 u88 88),(R u90 Z1353 90)⟩,⟨Z2082,(R (R Z5419 u22 22) u87 87),Z2082,Z2082⟩,⟨(R Z2756 u22 22),(R Z6046 u70 70),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u43 Z522 43),Z3797,(R (R Z7001 u70 70) u94 94),(R u43 Z522 43)⟩,⟨Z1468,(R Z4894 u8 8),(R (R Z7795 u64 64) u94 94),Z1468⟩,⟨Z2242,(R Z5554 u87 87),Z2242,Z2242⟩,⟨Z2878,Z6352,Z2878,Z2878⟩⟩,⟨⟨Z921,(R (R Z4200 u79 79) u87 87),Z7164,Z921⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5037,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5716 u63 63) u127 127),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3083,Z6516,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3373,Z6738,(R u1 Z45 1)⟩,⟨Z1152,Z4640,(R Z7587 u64 64),Z1152⟩,⟨Z1965,(R Z5330 u87 87),Z1965,Z1965⟩,⟨Z2648,(R (R Z5852 u63 63) u127 127),Z2648,Z2648⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3613,(R Z6868 u64 64),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1387,(R (R Z4810 u8 8) u22 22),(R Z7722 u64 64),Z1387⟩,⟨Z2099,(R Z5459 u22 22),Z2099,Z2099⟩,⟨Z2776,(R Z6080 u70 70),Z2776,Z2776⟩⟩,⟨⟨(R Z588 u16 16),Z3843,(R (R Z7030 u64 64) u70 70),(R Z588 u16 16)⟩,⟨Z1509,(R Z4935 u79 79),Z7825,Z1509⟩,⟨(R u107 Z2274 107),(R (R (R Z5580 u63 63) u87 87) u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u113 Z2937 113),Z6394,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z982,Z4304,Z7403,Z982⟩,⟨Z1774,(R Z5200 u79 79),Z1774,Z1774⟩,⟨(R u49 Z2492 49),(R (R Z5746 u63 63) u127 127),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3104,Z6558,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3437,(R Z6792 u64 64),(R u65 Z118 65)⟩,⟨Z1168,Z4704,(R Z7640 u88 88),Z1168⟩,⟨(R Z1995 u70 70),Z5368,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2670,(R (R Z5871 u63 63) u127 127),Z2670,Z2670⟩⟩,⟨⟨(R u80 Z384 80),Z3660,(R (R Z6905 u70 70) u88 88),(R u80 Z384 80)⟩,⟨Z1412,(R (R (R Z4848 u8 8) u63 63) u127 127),Z7751,Z1412⟩,⟨Z2178,(R Z5497 u22 22),Z2178,Z2178⟩,⟨Z2810,Z6132,Z2810,Z2810⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3876,(R Z7098 u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1577,(R Z4972 u87 87),(R Z7848 u64 64),Z1577⟩,⟨(R u109 Z2314 109),Z5665,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2978,Z6432,Z2978,Z2978⟩⟩,⟨⟨Z999,(R Z4388 u87 87),(R (R Z7460 u64 64) u94 94),Z999⟩,⟨Z1837,(R (R (R (R Z5234 u63 63) u79 79) u87 87) u127 127),Z1837,Z1837⟩,⟨(R u113 Z2515 113),Z5766,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3179 u64 64),(R Z6590 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3501,(R Z6824 u88 88),(R Z167 u8 8)⟩,⟨(R u90 Z1283 90),(R (R Z4768 u8 8) u79 79),(R (R Z7658 u88 88) u94 94),(R u90 Z1283 90)⟩,⟨Z2049,Z5395,Z2049,Z2049⟩,⟨(R u49 Z2699 49),(R Z5994 u94 94),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3737,(R (R Z6972 u70 70) u88 88),(R Z483 u26 26)⟩,⟨(R u90 Z1442 90),(R Z4870 u8 8),(R (R Z7775 u64 64) u94 94),(R u90 Z1442 90)⟩,⟨(R u43 Z2225 43),(R Z5532 u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2852,Z6296,Z2852,Z2852⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R (R Z4048 u8 8) u63 63) u127 127),Z7130,(R u80 (R u78 Z819 78) 80)⟩,⟨Z1627,Z5012,Z1627,Z1627⟩,⟨(R u45 Z2331 45),(R (R Z5697 u63 63) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u43 Z3019 43),(R Z6470 u88 88),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z1029,Z4522,(R (R Z7503 u88 88) u94 94),Z1029⟩,⟨Z1873,(R Z5272 u79 79),Z1873,Z1873⟩,⟨(R u49 Z2532 49),(R (R Z5782 u63 63) u127 127),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3304,Z6634,Z3304,Z3304⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3311 u127 127),Z6658,(R u1 Z9 1)⟩,⟨(R Z1037 u88 88),(R (R Z4551 u63 63) u127 127),(R Z7508 u88 88),(R Z1037 u88 88)⟩,⟨Z1879,(R (R (R Z5284 u63 63) u79 79) u127 127),Z1879,Z1879⟩,⟨(R u113 Z2553 113),(R (R Z5788 u63 63) u127 127),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z180,Z3521,(R Z6830 u94 94),Z180⟩,⟨Z1293,(R (R Z4775 u8 8) u79 79),(R Z7664 u88 88),Z1293⟩,⟨Z2055,Z5406,Z2055,Z2055⟩,⟨(R u113 Z2714 113),Z6006,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3761,(R (R Z6977 u70 70) u88 88),(R u78 Z492 78)⟩,⟨Z1448,(R Z4876 u8 8),(R (R Z7781 u64 64) u94 94),Z1448⟩,⟨(R u107 Z2230 107),(R (R (R Z5541 u63 63) u87 87) u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2862 u64 64),Z6312,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4108,(R Z7141 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5017,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2356 109),Z5703,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u107 Z3045 107),(R Z6480 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3327,(R Z6716 u70 70),(R u65 Z34 65)⟩,⟨Z1093,Z4600,(R Z7560 u64 64),Z1093⟩,⟨(R u109 Z1931 109),(R (R (R Z5309 u63 63) u79 79) u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2614 113),Z5829,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3578,(R Z6851 u94 94),(R u1 Z206 1)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z4795 u8 8),(R Z7682 u88 88),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2087,(R (R (R (R Z5430 u22 22) u63 63) u87 87) u127 127),Z2087,Z2087⟩,⟨Z2762,(R (R Z6056 u70 70) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u107 Z547 107),Z3813,(R (R (R Z7008 u64 64) u70 70) u94 94),(R u107 Z547 107)⟩,⟨Z1473,(R Z4899 u8 8),Z7803,Z1473⟩,⟨(R u43 Z2247 43),(R (R (R Z5565 u63 63) u87 87) u127 127),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2889 u88 88),Z6362,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z932,(R Z4236 u79 79),(R Z7190 u88 88),Z932⟩,⟨Z1742,(R (R Z5046 u63 63) u127 127),Z1742,Z1742⟩,⟨Z2435,Z5727,Z2435,Z2435⟩,⟨Z3092,(R Z6534 u94 94),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3382,Z6746,(R u65 Z70 65)⟩,⟨Z1157,Z4675,Z7606,Z1157⟩,⟨Z1972,(R Z5338 u87 87),Z1972,Z1972⟩,⟨Z2654,(R (R Z5859 u63 63) u127 127),Z2654,Z2654⟩⟩,⟨⟨Z320,Z3619,(R Z6873 u64 64),Z320⟩,⟨Z1394,(R (R Z4816 u8 8) u87 87),(R Z7736 u94 94),Z1394⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z5472 u22 22) u63 63) u127 127),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2781,(R Z6094 u70 70),Z2781,Z2781⟩⟩,⟨⟨Z593,Z3858,(R Z7070 u88 88),Z593⟩,⟨(R Z1516 u94 94),Z4946,Z7833,(R Z1516 u94 94)⟩,⟨(R u45 Z2298 45),(R (R (R Z5586 u63 63) u87 87) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2957,(R Z6404 u88 88),Z2957,Z2957⟩⟩,⟨⟨(R Z988 u87 87),(R Z4340 u22 22),(R Z7424 u88 88),(R Z988 u87 87)⟩,⟨Z1781,(R (R (R Z5207 u63 63) u79 79) u127 127),Z1781,Z1781⟩,⟨(R u49 Z2499 49),Z5753,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u45 Z3125 45),(R Z6568 u64 64),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3464,(R Z6805 u64 64),(R u65 Z130 65)⟩,⟨(R (R Z1222 u8 8) u22 22),Z4716,(R Z7645 u88 88),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2020,Z5375,Z2020,Z2020⟩,⟨Z2675,(R Z5956 u70 70),Z2675,Z2675⟩⟩,⟨⟨Z406,Z3686,(R Z6940 u70 70),Z406⟩,⟨Z1421,(R Z4859 u8 8),(R Z7758 u64 64),Z1421⟩,⟨Z2203,(R Z5503 u22 22),Z2203,Z2203⟩,⟨(R Z2836 u87 87),Z6147,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z3984 u8 8) u79 79),(R Z7112 u88 88),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1586,Z4991,Z1586,Z1586⟩,⟨(R u109 Z2320 109),(R (R Z5671 u63 63) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u90 Z2985 90),(R Z6446 u64 64),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z1004,(R (R (R Z4420 u63 63) u87 87) u127 127),(R Z7473 u64 64),Z1004⟩,⟨Z1849,(R (R (R Z5257 u63 63) u79 79) u127 127),Z1849,Z1849⟩,⟨(R u113 Z2521 113),Z5771,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3195,(R (R Z6598 u64 64) u94 94),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3315 u127 127),Z6676,(R u65 Z19 65)⟩,⟨Z1042,Z4568,Z7523,Z1042⟩,⟨Z1885,(R (R (R Z5291 u63 63) u79 79) u127 127),Z1885,Z1885⟩,⟨(R u113 Z2557 113),(R (R Z5795 u63 63) u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z187,Z3545,(R Z6839 u94 94),Z187⟩,⟨(R u90 Z1337 90),(R (R Z4779 u8 8) u79 79),(R Z7668 u88 88),(R u90 Z1337 90)⟩,⟨Z2063,Z5410,Z2063,Z2063⟩,⟨(R u113 Z2725 113),Z6014,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3765,(R (R Z6983 u70 70) u94 94),(R u90 Z501 90)⟩,⟨(R u90 Z1453 90),(R (R (R Z4882 u8 8) u63 63) u127 127),(R (R Z7786 u64 64) u94 94),(R u90 Z1453 90)⟩,⟨(R u107 Z2235 107),(R Z5545 u87 87),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2867,Z6326,Z2867,Z2867⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4118 u63 63) u127 127),(R Z7151 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1658,Z5021,Z1658,Z1658⟩,⟨(R u109 Z2360 109),Z5708,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3067,(R (R Z6490 u64 64) u88 88),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3341,(R Z6723 u70 70),(R u1 Z38 1)⟩,⟨(R (R Z1143 u88 88) u94 94),Z4616,(R Z7568 u88 88),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1955,(R Z5321 u22 22),Z1955,Z1955⟩,⟨Z2628,(R (R Z5836 u63 63) u127 127),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z239 65),Z3591,Z6857,(R u65 Z239 65)⟩,⟨Z1365,(R (R (R Z4799 u8 8) u22 22) u87 87),(R (R Z7687 u64 64) u88 88),Z1365⟩,⟨Z2091,(R Z5450 u22 22),Z2091,Z2091⟩,⟨Z2769,(R (R Z6066 u70 70) u94 94),Z2769,Z2769⟩⟩,⟨⟨(R Z559 u79 79),Z3818,(R Z7019 u70 70),(R Z559 u79 79)⟩,⟨Z1488,(R Z4921 u79 79),(R Z7811 u64 64),Z1488⟩,⟨(R u43 Z2251 43),(R Z5572 u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2893,Z6372,Z2893,Z2893⟩⟩,⟨⟨Z958,(R (R (R Z4252 u63 63) u79 79) u127 127),(R Z7261 u94 94),Z958⟩,⟨Z1749,(R (R Z5053 u63 63) u127 127),Z1749,Z1749⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5737 u63 63) u127 127),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3097,Z6544,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3415,(R Z6763 u64 64),(R u1 Z89 1)⟩,⟨Z1161,Z4688,(R Z7617 u64 64),Z1161⟩,⟨Z1983,Z5357,Z1983,Z1983⟩,⟨Z2662,Z5863,Z2662,Z2662⟩⟩,⟨⟨Z330,Z3635,(R Z6883 u64 64),Z330⟩,⟨Z1403,(R (R Z4822 u8 8) u87 87),Z7742,Z1403⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5482 u22 22),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2785,Z6112,Z2785,Z2785⟩⟩,⟨⟨Z611,Z3863,(R Z7083 u88 88),Z611⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R Z4951 u63 63) u127 127),Z7837,(R (R Z1541 u22 22) u26 26)⟩,⟨(R u45 Z2306 45),Z5657,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2968 u26 26),(R Z6414 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z992,(R (R (R Z4365 u22 22) u63 63) u127 127),(R Z7429 u88 88),Z992⟩,⟨(R u43 Z1801 43),(R (R Z5225 u79 79) u87 87),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2507 113),Z5759,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 Z3150 109),(R Z6576 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z156,Z3489,Z6812,Z156⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z4728 u63 63) u127 127),(R (R Z7651 u64 64) u88 88),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2032,Z5380,Z2032,Z2032⟩,⟨Z2679,Z5976,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z434 65),Z3712,(R (R Z6950 u70 70) u94 94),(R u65 Z434 65)⟩,⟨Z1431,(R Z4863 u8 8),(R Z7767 u64 64),Z1431⟩,⟨(R u43 Z2212 43),(R Z5521 u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2840,Z6164,Z2840,Z2840⟩⟩,⟨⟨(R Z748 u16 16),(R Z4020 u8 8),(R Z7116 u88 88),(R Z748 u16 16)⟩,⟨(R (R Z1620 u87 87) u127 127),Z4999,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 Z2324 109),(R (R Z5679 u63 63) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u90 Z2990 90),(R Z6454 u88 88),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z1008,Z4476,Z7477,Z1008⟩,⟨Z1856,(R Z5263 u79 79),Z1856,Z1856⟩,⟨(R u49 Z2525 49),Z5775,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3207 u94 94),Z6608,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,Z6694,(R u65 Z24 65)⟩,⟨(R Z1065 u22 22),Z4580,(R Z7535 u94 94),(R Z1065 u22 22)⟩,⟨Z1889,(R Z5298 u79 79),Z1889,Z1889⟩,⟨(R u49 Z2578 49),Z5809,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z191,Z3551,Z6843,Z191⟩,⟨(R u90 Z1347 90),(R (R Z4785 u8 8) u87 87),(R Z7673 u88 88),(R u90 Z1347 90)⟩,⟨Z2079,Z5415,Z2079,Z2079⟩,⟨Z2742,(R Z6032 u70 70),Z2742,Z2742⟩⟩,⟨⟨(R u90 Z505 90),Z3774,(R Z6997 u70 70),(R u90 Z505 90)⟩,⟨Z1464,(R Z4889 u8 8),(R Z7791 u94 94),Z1464⟩,⟨(R u107 Z2239 107),(R Z5549 u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2872,Z6344,Z2872,Z2872⟩⟩,⟨⟨(R Z906 u22 22),(R Z4191 u79 79),Z7158,(R Z906 u22 22)⟩,⟨Z1678,Z5033,Z1678,Z1678⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5712,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3077 u64 64),(R Z6500 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3357,Z6733,(R u1 Z42 1)⟩,⟨Z1149,Z4624,(R Z7573 u88 88),Z1149⟩,⟨Z1961,(R (R (R Z5326 u22 22) u63 63) u127 127),Z1961,Z1961⟩,⟨Z2645,Z5845,Z2645,Z2645⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3601,(R Z6862 u64 64),(R (R Z270 u8 8) u22 22)⟩,⟨Z1383,(R (R Z4805 u8 8) u22 22),(R (R Z7704 u64 64) u94 94),Z1383⟩,⟨Z2096,(R Z5454 u22 22),Z2096,Z2096⟩,⟨Z2773,(R Z6074 u70 70),Z2773,Z2773⟩⟩,⟨⟨Z585,Z3829,(R Z7024 u70 70),Z585⟩,⟨Z1503,(R Z4931 u79 79),Z7820,Z1503⟩,⟨(R u107 Z2271 107),(R Z5577 u87 87),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u113 Z2928 113),Z6386,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z970,Z4276,(R Z7286 u64 64),Z970⟩,⟨Z1768,(R (R Z5194 u79 79) u87 87),Z1768,Z1768⟩,⟨Z2482,(R (R Z5742 u63 63) u127 127),Z2482,Z2482⟩,⟨Z3101,Z6552,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3433,Z6787,(R u65 Z115 65)⟩,⟨Z1165,Z4700,(R Z7632 u64 64),Z1165⟩,⟨(R Z1992 u70 70),Z5365,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2666,(R (R Z5868 u63 63) u127 127),Z2666,Z2666⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z3654,(R Z6894 u70 70),(R (R Z350 u79 79) u87 87)⟩,⟨Z1409,(R Z4838 u8 8),Z7748,Z1409⟩,⟨Z2175,(R (R (R Z5493 u22 22) u63 63) u127 127),Z2175,Z2175⟩,⟨Z2794,(R Z6124 u88 88),Z2794,Z2794⟩⟩,⟨⟨(R u45 Z633 45),Z3873,Z7092,(R u45 Z633 45)⟩,⟨Z1573,(R Z4964 u22 22),Z7843,Z1573⟩,⟨(R u45 Z2311 45),(R (R Z5662 u63 63) u127 127),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2973,Z6422,Z2973,Z2973⟩⟩,⟨⟨Z996,(R Z4380 u87 87),Z7448,Z996⟩,⟨(R u107 Z1827 107),(R (R Z5231 u79 79) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2511 113),Z5763,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3165,(R Z6584 u94 94),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3496,(R Z6821 u88 88),(R Z164 u8 8)⟩,⟨(R Z1278 u26 26),(R Z4745 u8 8),(R (R Z7655 u88 88) u94 94),(R Z1278 u26 26)⟩,⟨Z2046,(R (R Z5389 u63 63) u127 127),Z2046,Z2046⟩,⟨(R u49 Z2687 49),Z5986,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z463,Z3719,(R (R Z6958 u64 64) u70 70),Z463⟩,⟨(R Z1437 u26 26),(R (R (R Z4867 u8 8) u63 63) u127 127),(R Z7771 u94 94),(R Z1437 u26 26)⟩,⟨(R u43 Z2222 43),(R Z5527 u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2846,(R Z6188 u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R (R Z4045 u8 8) u63 63) u127 127),Z7123,(R u80 (R u78 Z816 78) 80)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),Z5007,(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨(R u109 Z2328 109),Z5693,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u43 Z3007 43),(R Z6464 u88 88),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z1019,Z4515,(R Z7492 u94 94),Z1019⟩,⟨Z1863,(R Z5269 u79 79),Z1863,Z1863⟩,⟨(R u49 Z2529 49),Z5779,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3301,Z6624,Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3323,(R Z6708 u64 64),(R u65 Z28 65)⟩,⟨Z1078,(R (R Z4587 u63 63) u127 127),(R Z7545 u64 64),Z1078⟩,⟨(R u109 Z1918 109),(R Z5304 u79 79),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2603 113),(R (R Z5816 u63 63) u127 127),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3559,(R Z6847 u64 64),(R u1 Z195 1)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z4791 u8 8),(R (R Z7677 u64 64) u88 88),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2083,(R (R Z5421 u22 22) u87 87),Z2083,Z2083⟩,⟨(R Z2757 u22 22),(R Z6048 u70 70),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u43 Z525 43),Z3799,(R (R Z7002 u70 70) u94 94),(R u43 Z525 43)⟩,⟨Z1469,(R Z4895 u8 8),(R (R Z7796 u64 64) u94 94),Z1469⟩,⟨(R u43 Z2243 43),(R (R (R Z5558 u63 63) u87 87) u127 127),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2880,(R Z6354 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u90 Z923 90),(R Z4212 u79 79),(R Z7166 u64 64),(R u90 Z923 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5041 u63 63) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5718,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3087,Z6518,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,(R Z6739 u94 94),(R u65 Z63 65)⟩,⟨Z1153,(R (R Z4648 u63 63) u127 127),Z7589,Z1153⟩,⟨Z1966,(R Z5332 u87 87),Z1966,Z1966⟩,⟨Z2650,Z5854,Z2650,Z2650⟩⟩,⟨⟨Z300,Z3614,Z6869,Z300⟩,⟨Z1388,(R (R Z4811 u8 8) u22 22),(R Z7726 u64 64),Z1388⟩,⟨Z2100,(R Z5460 u22 22),Z2100,Z2100⟩,⟨Z2777,(R Z6082 u70 70),Z2777,Z2777⟩⟩,⟨⟨Z589,Z3845,(R (R Z7033 u64 64) u70 70),Z589⟩,⟨Z1510,(R (R (R Z4936 u63 63) u79 79) u127 127),(R Z7826 u64 64),Z1510⟩,⟨(R u107 Z2276 107),(R Z5582 u87 87),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2942,Z6396,Z2942,Z2942⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z4309 u63 63) u127 127),Z7404,(R Z983 u87 87)⟩,⟨Z1775,(R Z5202 u79 79),Z1775,Z1775⟩,⟨(R u49 Z2494 49),Z5748,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3105,Z6560,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3439,(R Z6794 u88 88),(R u65 Z125 65)⟩,⟨Z1206,(R (R Z4705 u63 63) u127 127),(R Z7641 u88 88),Z1206⟩,⟨Z1996,Z5370,Z1996,Z1996⟩,⟨Z2671,Z5903,Z2671,Z2671⟩⟩,⟨⟨Z386,Z3672,(R Z6910 u70 70),Z386⟩,⟨Z1413,(R Z4849 u8 8),(R Z7753 u64 64),Z1413⟩,⟨Z2179,(R (R (R Z5498 u22 22) u63 63) u127 127),Z2179,Z2179⟩,⟨Z2816,(R Z6134 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3878,(R Z7107 u88 88),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1578,(R Z4973 u87 87),(R Z7850 u64 64),Z1578⟩,⟨(R u109 Z2315 109),Z5666,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u90 Z2979 90),Z6434,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z1000,(R Z4392 u87 87),Z7463,Z1000⟩,⟨Z1840,(R Z5247 u79 79),Z1840,Z1840⟩,⟨(R u113 Z2516 113),(R (R Z5767 u63 63) u127 127),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3181 u64 64),(R Z6592 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z173,Z3505,(R Z6825 u88 88),Z173⟩,⟨(R u90 Z1284 90),(R (R (R Z4769 u8 8) u22 22) u79 79),(R (R (R Z7659 u64 64) u88 88) u94 94),(R u90 Z1284 90)⟩,⟨Z2050,(R (R Z5396 u63 63) u127 127),Z2050,Z2050⟩,⟨(R u49 Z2700 49),(R Z5996 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3756,(R (R (R Z6973 u70 70) u88 88) u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1443 90),(R Z4871 u8 8),(R Z7776 u94 94),(R u90 Z1443 90)⟩,⟨(R u107 Z2226 107),(R Z5536 u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2853,Z6298,Z2853,Z2853⟩⟩,⟨⟨(R u80 (R Z828 u79 79) 80),(R Z4056 u79 79),(R Z7136 u64 64),(R u80 (R Z828 u79 79) 80)⟩,⟨Z1630,Z5013,Z1630,Z1630⟩,⟨(R u45 Z2332 45),Z5698,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3028 107),(R Z6472 u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z1030,Z4544,(R Z7504 u88 88),Z1030⟩,⟨Z1875,(R Z5274 u79 79),Z1875,Z1875⟩,⟨(R u113 Z2549 113),Z5784,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3305,Z6638,Z3305,Z3305⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38058 ok38058)
